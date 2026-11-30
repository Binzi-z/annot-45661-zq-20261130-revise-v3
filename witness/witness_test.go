package witness

import (
	"encoding/json"
	"math/rand"
	"os"
	"reflect"
	"strings"
	"testing"
)

func mustAnalyze(t *testing.T, in Input) Analysis {
	t.Helper()
	res, err := Analyze(in)
	if err != nil {
		t.Fatalf("Analyze: %v", err)
	}
	return res
}

// Reference fixture case: alias h1~h2 forces events 0,1 (open, revoke) onto
// one object; the chain order makes them comparable, so the conflict is
// guaranteed in every consistent binding and {open, revoke} certifies it.
func TestReferenceCase(t *testing.T) {
	in := Input{
		Ops:     []string{"open", "revoke", "read"},
		Aliases: [][2]string{{"h1", "h2"}},
		Order:   [][2]int{{0, 1}, {1, 2}},
	}
	res := mustAnalyze(t, in)
	if !res.Verdict.Uniform || !res.Verdict.AlwaysConflict {
		t.Fatalf("verdict = %+v, want uniform conflict", res.Verdict)
	}
	if res.Certificate == nil {
		t.Fatal("no certificate")
	}
	if got, want := res.Certificate.Ops, []string{"open", "revoke"}; !reflect.DeepEqual(got, want) {
		t.Fatalf("certificate ops = %v, want %v", got, want)
	}
	if got, want := res.Certificate.Indices, []int{0, 1}; !reflect.DeepEqual(got, want) {
		t.Fatalf("certificate indices = %v, want %v", got, want)
	}
}

// Boundary fixture case: without aliases the minimal binding keeps every
// object distinct (no conflict) while the maximal binding merges them
// (conflict), so the property is not uniform and a counterexample pair is due.
func TestBoundaryCase(t *testing.T) {
	in := Input{
		Ops:   []string{"open", "revoke", "read"},
		Order: [][2]int{{0, 1}, {1, 2}},
	}
	res := mustAnalyze(t, in)
	if res.Verdict.Uniform {
		t.Fatalf("verdict = %+v, want non-uniform", res.Verdict)
	}
	if res.Certificate != nil {
		t.Fatalf("unexpected certificate %v", res.Certificate.Ops)
	}
	with, without := res.Verdict.With, res.Verdict.Without
	if with == nil || without == nil {
		t.Fatal("missing counterexample pair")
	}
	if len(with.Conflicts) == 0 {
		t.Fatal("counterexample 'with' binding shows no conflict")
	}
	if len(without.Conflicts) != 0 {
		t.Fatal("counterexample 'without' binding shows a conflict")
	}
	if !bindingConsistent(with.Classes, in.Aliases) || !bindingConsistent(without.Classes, in.Aliases) {
		t.Fatal("counterexample binding violates the aliases")
	}
	if !HasConflictDirect(in, with.Classes) {
		t.Fatal("independent model disagrees: 'with' binding has no conflict")
	}
	if HasConflictDirect(in, without.Classes) {
		t.Fatal("independent model disagrees: 'without' binding has a conflict")
	}
}

// Retrying the same action never conflicts, even on the same object.
func TestRetrySameAction(t *testing.T) {
	in := Input{
		Ops:     []string{"open", "open"},
		Aliases: [][2]string{{"h1", "h2"}},
		Order:   [][2]int{{0, 1}},
	}
	res := mustAnalyze(t, in)
	if !res.Verdict.Uniform || res.Verdict.AlwaysConflict {
		t.Fatalf("verdict = %+v, want uniform no-conflict", res.Verdict)
	}
	if res.Certificate != nil {
		t.Fatalf("unexpected certificate %v", res.Certificate.Ops)
	}
}

// Flipping one precedence edge can destroy the directed witness path: with
// 0<1<2 the pair (0,2) is comparable and certifiable; after flipping 1<2 to
// 2<1 the events 0 and 2 become incomparable and the guarantee collapses.
func TestConstraintFlip(t *testing.T) {
	base := Input{
		Ops:     []string{"open", "read", "revoke"},
		Aliases: [][2]string{{"h1", "h3"}},
		Order:   [][2]int{{0, 1}, {1, 2}},
	}
	res := mustAnalyze(t, base)
	if !res.Verdict.AlwaysConflict {
		t.Fatalf("base verdict = %+v, want uniform conflict", res.Verdict)
	}
	if got, want := res.Certificate.Indices, []int{0, 1, 2}; !reflect.DeepEqual(got, want) {
		t.Fatalf("certificate = %v, want %v (order path needs the middle event)", got, want)
	}

	flipped := base
	flipped.Order = [][2]int{{0, 1}, {2, 1}}
	resF := mustAnalyze(t, flipped)
	if resF.Verdict.Uniform {
		t.Fatalf("flipped verdict = %+v, want non-uniform", resF.Verdict)
	}
	if resF.Certificate != nil {
		t.Fatalf("unexpected certificate after flip: %v", resF.Certificate.Ops)
	}
	if resF.Verdict.With == nil || resF.Verdict.Without == nil {
		t.Fatal("flip should yield a counterexample pair")
	}
}

// Interaction edges are not transitive: conflicts (0,1) and (1,2) must not
// imply (0,2), even though alias equality chains h1~h2~h3 into one class.
func TestInteractionNotTransitive(t *testing.T) {
	in := Input{
		Ops:     []string{"open", "read", "revoke"},
		Aliases: [][2]string{{"h1", "h2"}, {"h2", "h3"}},
		Order:   [][2]int{{0, 1}, {1, 2}},
		Mutex:   [][2]string{{"open", "read"}, {"read", "revoke"}},
	}
	res := mustAnalyze(t, in)
	if !res.Verdict.AlwaysConflict {
		t.Fatalf("verdict = %+v, want uniform conflict", res.Verdict)
	}
	// Alias equality IS transitive: h1 and h3 share a class in the minimal
	// binding, yet (0,2) must not appear as a conflict (open vs revoke is
	// not a mutex pair).
	ids := in.ids()
	minB := minimalBinding(ids, in.Aliases)
	if minB.find("h1") != minB.find("h3") {
		t.Fatal("alias closure lost transitivity")
	}
	pairs := in.conflictsWith(minB.find, reachability(in.N(), in.Order))
	want := [][2]int{{0, 1}, {1, 2}}
	if !reflect.DeepEqual(pairs, want) {
		t.Fatalf("conflict pairs = %v, want %v (no transitive (0,2))", pairs, want)
	}
	if got := res.Certificate.Indices; !reflect.DeepEqual(got, []int{0, 1}) {
		t.Fatalf("certificate = %v, want [0 1]", got)
	}
}

// With zones present, only cross-zone pairs count as isolation breaches.
func TestZoneIsolation(t *testing.T) {
	in := Input{
		Ops:     []string{"open", "revoke", "read"},
		Zones:   []string{"A", "A", "B"},
		Aliases: [][2]string{{"h1", "h2"}, {"h2", "h3"}},
		Order:   [][2]int{{0, 1}, {1, 2}},
	}
	res := mustAnalyze(t, in)
	if !res.Verdict.AlwaysConflict {
		t.Fatalf("verdict = %+v, want uniform conflict", res.Verdict)
	}
	if got := res.Certificate.Indices; !reflect.DeepEqual(got, []int{1, 2}) {
		t.Fatalf("certificate = %v, want [1 2] (same-zone pair 0,1 excluded)", got)
	}
}

// The publishable form must not leak hidden identifiers or event positions.
func TestCertificateHidesHiddenObjects(t *testing.T) {
	in := Input{
		Ops:     []string{"open", "revoke", "read"},
		Aliases: [][2]string{{"h1", "h2"}},
		Order:   [][2]int{{0, 1}, {1, 2}},
	}
	res := mustAnalyze(t, in)
	data, err := json.Marshal(res.Certificate)
	if err != nil {
		t.Fatal(err)
	}
	var pub map[string]any
	if err := json.Unmarshal(data, &pub); err != nil {
		t.Fatal(err)
	}
	for k := range pub {
		if k != "ops" && k != "length" {
			t.Fatalf("publishable certificate leaks field %q", k)
		}
	}
	if strings.Contains(string(data), `"h`) {
		t.Fatalf("publishable certificate leaks a hidden id: %s", data)
	}
}

// Cyclic precedence constraints are not a partial order and must be rejected.
func TestCycleRejected(t *testing.T) {
	in := Input{
		Ops:   []string{"open", "revoke"},
		Order: [][2]int{{0, 1}, {1, 0}},
	}
	if _, err := Analyze(in); err == nil {
		t.Fatal("cyclic order accepted")
	}
}

// The fixture cases shipped with the repository must behave as specified.
func TestShippedFixture(t *testing.T) {
	data, err := os.ReadFile("../fixture.json")
	if err != nil {
		t.Fatal(err)
	}
	var fx struct {
		Cases []struct {
			ID    string `json:"id"`
			Input Input  `json:"input"`
		} `json:"cases"`
	}
	if err := json.Unmarshal(data, &fx); err != nil {
		t.Fatal(err)
	}
	if len(fx.Cases) != 2 {
		t.Fatalf("want 2 cases, got %d", len(fx.Cases))
	}
	ref := mustAnalyze(t, fx.Cases[0].Input)
	if !ref.Verdict.AlwaysConflict || ref.Certificate == nil {
		t.Fatalf("reference case: %+v", ref.Verdict)
	}
	if got := ref.Certificate.Ops; !reflect.DeepEqual(got, []string{"open", "revoke"}) {
		t.Fatalf("reference certificate = %v", got)
	}
	bnd := mustAnalyze(t, fx.Cases[1].Input)
	if bnd.Verdict.Uniform || bnd.Certificate != nil {
		t.Fatalf("boundary case: %+v", bnd.Verdict)
	}
	if bnd.Verdict.With == nil || bnd.Verdict.Without == nil {
		t.Fatal("boundary case: missing counterexample pair")
	}
}

// --- Cross-checks against the independent enumeration model ---

// genInstances enumerates small histories: every op assignment over the pool,
// every alias subset, and every precedence configuration where each unordered
// pair is independently unrelated, i->j, or j->i (covering constraint flips).
// Cyclic configurations are skipped.
func genInstances(n int, pool []string) []Input {
	pairs := [][2]int{}
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			pairs = append(pairs, [2]int{i, j})
		}
	}
	var out []Input
	nOps := 1
	for range n {
		nOps *= len(pool)
	}
	nAlias := 1 << uint(len(pairs))
	nOrder := 1
	for range pairs {
		nOrder *= 3
	}
	for opMask := 0; opMask < nOps; opMask++ {
		ops := make([]string, n)
		for i := 0; i < n; i++ {
			ops[i] = pool[(opMask/pow(len(pool), i))%len(pool)]
		}
		for aliasMask := 0; aliasMask < nAlias; aliasMask++ {
			var aliases [][2]string
			for p, pr := range pairs {
				if aliasMask&(1<<uint(p)) != 0 {
					aliases = append(aliases, [2]string{HiddenID(pr[0]), HiddenID(pr[1])})
				}
			}
			for orderMask := 0; orderMask < nOrder; orderMask++ {
				var order [][2]int
				m := orderMask
				for _, pr := range pairs {
					switch m % 3 {
					case 1:
						order = append(order, pr)
					case 2:
						order = append(order, [2]int{pr[1], pr[0]})
					}
					m /= 3
				}
				in := Input{Ops: ops, Aliases: aliases, Order: order}
				if in.Validate() != nil {
					continue // cyclic precedence is not a partial order
				}
				out = append(out, in)
			}
		}
	}
	return out
}

func pow(base, exp int) int {
	r := 1
	for ; exp > 0; exp-- {
		r *= base
	}
	return r
}

// checkAgainstEnumeration asserts that Decide agrees with the exhaustive
// enumeration of every consistent hidden binding.
func checkAgainstEnumeration(t *testing.T, in Input) {
	t.Helper()
	v := Decide(in)
	bindings := EnumerateBindings(in)
	if len(bindings) == 0 {
		t.Fatalf("no bindings enumerated for %+v", in)
	}
	anyConflict, anyClean := false, false
	for _, b := range bindings {
		if HasConflictDirect(in, b) {
			anyConflict = true
		} else {
			anyClean = true
		}
	}
	if want := !(anyConflict && anyClean); v.Uniform != want {
		t.Fatalf("Uniform = %v, want %v for %+v", v.Uniform, want, in)
	}
	if want := anyConflict && !anyClean; v.AlwaysConflict != want {
		t.Fatalf("AlwaysConflict = %v, want %v for %+v", v.AlwaysConflict, want, in)
	}
	if !v.Uniform {
		if v.With == nil || v.Without == nil {
			t.Fatalf("missing counterexample pair for %+v", in)
		}
		if !HasConflictDirect(in, v.With.Classes) {
			t.Fatalf("'with' counterexample has no conflict for %+v", in)
		}
		if HasConflictDirect(in, v.Without.Classes) {
			t.Fatalf("'without' counterexample has a conflict for %+v", in)
		}
		if !bindingConsistent(v.With.Classes, in.Aliases) || !bindingConsistent(v.Without.Classes, in.Aliases) {
			t.Fatalf("counterexample violates aliases for %+v", in)
		}
	}
}

// Small histories, n = 3, full sweep including both edge directions (flips),
// retries (duplicate ops in the pool assignments) and alias subsets.
func TestCrossCheckSmallHistories(t *testing.T) {
	instances := genInstances(3, []string{"open", "revoke"})
	if len(instances) == 0 {
		t.Fatal("no instances generated")
	}
	for _, in := range instances {
		checkAgainstEnumeration(t, in)
		exact, okExact := CertificateExact(in)
		brute, okBrute := BruteCertificate(in)
		if okExact != okBrute {
			t.Fatalf("certificate existence mismatch (%v vs %v) for %+v", okExact, okBrute, in)
		}
		if okExact && !reflect.DeepEqual(exact, brute) {
			t.Fatalf("certificate %v != independent %v for %+v", exact, brute, in)
		}
	}
	t.Logf("cross-checked %d instances of size 3", len(instances))
}

// Larger sweep, n = 4, forward edges only (keeps the space tractable); the
// n = 3 sweep already covers flips and cycles.
func TestCrossCheckForwardHistories(t *testing.T) {
	pairs := [][2]int{{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}}
	pool := []string{"open", "revoke"}
	checked := 0
	for opMask := 0; opMask < 1<<4; opMask++ {
		ops := make([]string, 4)
		for i := range ops {
			ops[i] = pool[(opMask>>uint(i))&1]
		}
		for aliasMask := 0; aliasMask < 1<<uint(len(pairs)); aliasMask++ {
			var aliases [][2]string
			for p, pr := range pairs {
				if aliasMask&(1<<uint(p)) != 0 {
					aliases = append(aliases, [2]string{HiddenID(pr[0]), HiddenID(pr[1])})
				}
			}
			for orderMask := 0; orderMask < 1<<uint(len(pairs)); orderMask++ {
				var order [][2]int
				for p, pr := range pairs {
					if orderMask&(1<<uint(p)) != 0 {
						order = append(order, pr)
					}
				}
				in := Input{Ops: ops, Aliases: aliases, Order: order}
				checkAgainstEnumeration(t, in)
				exact, okExact := CertificateExact(in)
				brute, okBrute := BruteCertificate(in)
				if okExact != okBrute {
					t.Fatalf("certificate existence mismatch for %+v", in)
				}
				if okExact && !reflect.DeepEqual(exact, brute) {
					t.Fatalf("certificate %v != independent %v for %+v", exact, brute, in)
				}
				checked++
			}
		}
	}
	t.Logf("cross-checked %d instances of size 4", checked)
}

// The greedy large-scale extractor must agree with exact search on existence
// and never produce a shorter (i.e. invalid-looking) or invalid certificate.
func TestGreedyConsistentWithExact(t *testing.T) {
	r := rand.New(rand.NewSource(99))
	pool := []string{"open", "read", "revoke"}
	for trial := 0; trial < 200; trial++ {
		n := 8
		in := Input{Ops: make([]string, n)}
		for i := range in.Ops {
			in.Ops[i] = pool[r.Intn(len(pool))]
		}
		for i := 0; i < n; i++ {
			for j := i + 1; j < n; j++ {
				if r.Float64() < 0.12 {
					in.Aliases = append(in.Aliases, [2]string{HiddenID(i), HiddenID(j)})
				}
				if r.Float64() < 0.18 {
					in.Order = append(in.Order, [2]int{i, j})
				}
			}
		}
		exact, okExact := CertificateExact(in)
		greedy, okGreedy := CertificateGreedy(in)
		if okExact != okGreedy {
			t.Fatalf("existence mismatch exact=%v greedy=%v for %+v", okExact, okGreedy, in)
		}
		if !okGreedy {
			continue
		}
		if len(greedy) < len(exact) {
			t.Fatalf("greedy %v shorter than exact %v for %+v", greedy, exact, in)
		}
		if !Decide(Restrict(in, greedy)).AlwaysConflict {
			t.Fatalf("greedy certificate %v invalid for %+v", greedy, in)
		}
	}
}
