// Package witness builds publishable, minimal-disclosure certificates that an
// operation conflict still exists between two isolated zones, without revealing
// which hidden object triggered the conflict.
//
// Model
//   - Each event i carries a public operation type Ops[i] and a hidden object
//     identifier (default "h1", "h2", ...; overridable via IDs).
//   - Aliases declare known identity facts between hidden identifiers
//     (opaque-identifier identity). Equality is transitive; the alias closure
//     is the *minimal* binding.
//   - A hidden binding is any partition of the hidden identifiers that
//     respects the aliases. Unknown identifiers may or may not coincide, so
//     many bindings are consistent with the public fields.
//   - Two events conflict when they are bound to the same hidden object,
//     their operation types are mutually exclusive (default: any two distinct
//     types; identical types are retries of the same action and never
//     conflict), they belong to different isolation zones (when Zones is
//     given), and they are comparable in the transitive closure of the
//     partial precedence constraints Order.
//   - Interaction (conflict) edges are NOT transitive: a conflict between
//     (a,b) and (b,c) never implies one between (a,c). Only alias equality
//     and the precedence order are closed transitively.
//
// Conflict presence is monotone under merging hidden classes, so the conflict
// property is uniform across all consistent bindings iff it already holds in
// the minimal (alias-closure) binding. When uniformity fails, Decide returns a
// pair of finite counterexample bindings (one with, one without a conflict).
package witness

import (
	"encoding/json"
	"errors"
	"fmt"
	"sort"
	"strconv"
)

// Input is one event batch: two isolated zones' traces already interleaved.
type Input struct {
	Ops     []string    `json:"ops"`             // public operation type per event
	IDs     []string    `json:"ids,omitempty"`   // hidden id per event (default h1..hn)
	Zones   []string    `json:"zones,omitempty"` // isolation zone per event (optional)
	Aliases [][2]string `json:"aliases"`         // known hidden-id identity facts
	Order   [][2]int    `json:"order"`           // precedence constraints i before j
	Mutex   [][2]string `json:"mutex,omitempty"` // conflicting op-type pairs (default: all distinct)
}

// HiddenID is the default hidden identifier of event i.
func HiddenID(i int) string { return "h" + strconv.Itoa(i+1) }

// N returns the number of events.
func (in Input) N() int { return len(in.Ops) }

func (in Input) ids() []string {
	if len(in.IDs) == len(in.Ops) && len(in.Ops) > 0 {
		return in.IDs
	}
	ids := make([]string, len(in.Ops))
	for i := range ids {
		ids[i] = HiddenID(i)
	}
	return ids
}

// Validate checks structural well-formedness, including acyclicity of the
// precedence constraints (a partial order admits no cycles).
func (in Input) Validate() error {
	n := in.N()
	if n == 0 {
		return errors.New("witness: empty event trace")
	}
	if len(in.IDs) != 0 && len(in.IDs) != n {
		return fmt.Errorf("witness: %d ids for %d events", len(in.IDs), n)
	}
	seen := map[string]bool{}
	for _, id := range in.ids() {
		if id == "" {
			return errors.New("witness: empty hidden id")
		}
		if seen[id] {
			return fmt.Errorf("witness: duplicate hidden id %q", id)
		}
		seen[id] = true
	}
	if len(in.Zones) != 0 && len(in.Zones) != n {
		return fmt.Errorf("witness: %d zones for %d events", len(in.Zones), n)
	}
	for _, e := range in.Order {
		if e[0] < 0 || e[0] >= n || e[1] < 0 || e[1] >= n {
			return fmt.Errorf("witness: order edge %v out of range", e)
		}
		if e[0] == e[1] {
			return fmt.Errorf("witness: self order edge %v", e)
		}
	}
	if hasCycle(n, in.Order) {
		return errors.New("witness: precedence constraints contain a cycle")
	}
	return nil
}

func hasCycle(n int, edges [][2]int) bool {
	adj := make([][]int, n)
	for _, e := range edges {
		adj[e[0]] = append(adj[e[0]], e[1])
	}
	const (
		white = 0
		gray  = 1
		black = 2
	)
	color := make([]int, n)
	var visit func(v int) bool
	visit = func(v int) bool {
		color[v] = gray
		for _, w := range adj[v] {
			if color[w] == gray {
				return true
			}
			if color[w] == white && visit(w) {
				return true
			}
		}
		color[v] = black
		return false
	}
	for v := 0; v < n; v++ {
		if color[v] == white && visit(v) {
			return true
		}
	}
	return false
}

// reachability computes the transitive closure of the precedence constraints.
func reachability(n int, edges [][2]int) [][]bool {
	adj := make([][]int, n)
	for _, e := range edges {
		adj[e[0]] = append(adj[e[0]], e[1])
	}
	reach := make([][]bool, n)
	for s := 0; s < n; s++ {
		r := make([]bool, n)
		stack := append([]int(nil), adj[s]...)
		for len(stack) > 0 {
			v := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if r[v] {
				continue
			}
			r[v] = true
			stack = append(stack, adj[v]...)
		}
		reach[s] = r
	}
	return reach
}

// mutexPair reports whether two public operation types are mutually exclusive
// on one object. Identical types are retries of the same action and never
// conflict; with no explicit table, any two distinct types conflict.
func (in Input) mutexPair(a, b string) bool {
	if len(in.Mutex) == 0 {
		return a != b
	}
	for _, p := range in.Mutex {
		if (p[0] == a && p[1] == b) || (p[0] == b && p[1] == a) {
			return true
		}
	}
	return false
}

// zoneEligible reports whether events i and j may interact. Without zone
// information every pair is eligible; otherwise only cross-zone pairs are
// (a conflict is an isolation breach between the two zones).
func (in Input) zoneEligible(i, j int) bool {
	if len(in.Zones) == 0 {
		return true
	}
	return in.Zones[i] != in.Zones[j]
}

// binding is a union-find over hidden identifiers: one hidden binding of the
// events to objects.
type binding struct{ parent map[string]string }

func newBinding(ids []string) *binding {
	b := &binding{parent: map[string]string{}}
	for _, id := range ids {
		b.parent[id] = id
	}
	return b
}

func (b *binding) find(x string) string {
	p, ok := b.parent[x]
	if !ok {
		return x
	}
	for p != b.parent[p] {
		b.parent[x] = b.parent[p]
		x, p = b.parent[p], b.parent[p]
	}
	return p
}

func (b *binding) union(x, y string) {
	rx, ry := b.find(x), b.find(y)
	if rx != ry {
		b.parent[rx] = ry
	}
}

// minimalBinding merges exactly what the aliases force (alias closure).
func minimalBinding(ids []string, aliases [][2]string) *binding {
	b := newBinding(ids)
	for _, a := range aliases {
		b.union(a[0], a[1])
	}
	return b
}

// maximalBinding merges every hidden identifier into one class.
func maximalBinding(ids []string) *binding {
	b := newBinding(ids)
	for _, id := range ids[1:] {
		b.union(ids[0], id)
	}
	return b
}

// conflictsWith lists the conflicting event pairs under a hidden binding
// given by classOf, using the precomputed precedence closure.
func (in Input) conflictsWith(classOf func(string) string, reach [][]bool) [][2]int {
	n := in.N()
	ids := in.ids()
	var pairs [][2]int
	for i := 0; i < n; i++ {
		for j := i + 1; j < n; j++ {
			if !in.mutexPair(in.Ops[i], in.Ops[j]) {
				continue
			}
			if !in.zoneEligible(i, j) {
				continue
			}
			if !reach[i][j] && !reach[j][i] {
				continue
			}
			if classOf(ids[i]) != classOf(ids[j]) {
				continue
			}
			pairs = append(pairs, [2]int{i, j})
		}
	}
	return pairs
}

// BindingSnapshot is a finite, inspectable hidden binding together with the
// conflicts it exhibits. It contains hidden-object information and is
// diagnostic only — never part of the publishable certificate.
type BindingSnapshot struct {
	Classes   map[string]string `json:"classes"`   // hidden id -> class representative
	Conflicts [][2]int          `json:"conflicts"` // conflicting event pairs under this binding
}

func snapshot(b *binding, ids []string, pairs [][2]int) *BindingSnapshot {
	classes := make(map[string]string, len(ids))
	for _, id := range ids {
		classes[id] = b.find(id)
	}
	return &BindingSnapshot{Classes: classes, Conflicts: pairs}
}

// Verdict is the outcome of checking the conflict property across all hidden
// bindings consistent with the public fields.
type Verdict struct {
	Uniform        bool             `json:"uniform"`                    // conflict property identical in every consistent binding
	AlwaysConflict bool             `json:"always_conflict"`            // meaningful only when Uniform
	With           *BindingSnapshot `json:"with_conflict,omitempty"`    // counterexample binding (Uniform == false)
	Without        *BindingSnapshot `json:"without_conflict,omitempty"` // counterexample binding (Uniform == false)
}

// Decide determines whether the conflict property is the same in every hidden
// binding consistent with the public fields. Conflict presence is monotone
// under merging hidden classes, so it suffices to inspect the minimal
// (alias-closure) and maximal bindings: if the minimal binding already
// conflicts, every consistent binding does; if even the maximal binding does
// not, none can. Otherwise the two bindings form a finite counterexample pair.
func Decide(in Input) Verdict {
	ids := in.ids()
	reach := reachability(in.N(), in.Order)

	minB := minimalBinding(ids, in.Aliases)
	minPairs := in.conflictsWith(minB.find, reach)
	if len(minPairs) > 0 {
		return Verdict{Uniform: true, AlwaysConflict: true}
	}
	maxB := maximalBinding(ids)
	maxPairs := in.conflictsWith(maxB.find, reach)
	if len(maxPairs) == 0 {
		return Verdict{Uniform: true, AlwaysConflict: false}
	}
	return Verdict{
		Uniform: false,
		With:    snapshot(maxB, ids, maxPairs),
		Without: snapshot(minB, ids, minPairs),
	}
}

// Restrict projects the instance onto the events sel (ascending indices),
// keeping their original hidden ids and only the alias facts and precedence
// edges with both endpoints inside sel. A certificate must be self-contained:
// connectivity may only use witnesses that are themselves part of the
// subsequence.
func Restrict(in Input, sel []int) Input {
	ids := in.ids()
	pos := make(map[int]int, len(sel))
	out := Input{Mutex: in.Mutex}
	inSel := make(map[string]bool, len(sel))
	for k, i := range sel {
		pos[i] = k
		out.Ops = append(out.Ops, in.Ops[i])
		out.IDs = append(out.IDs, ids[i])
		inSel[ids[i]] = true
		if len(in.Zones) != 0 {
			out.Zones = append(out.Zones, in.Zones[i])
		}
	}
	for _, a := range in.Aliases {
		if inSel[a[0]] && inSel[a[1]] {
			out.Aliases = append(out.Aliases, a)
		}
	}
	for _, e := range in.Order {
		p0, ok0 := pos[e[0]]
		p1, ok1 := pos[e[1]]
		if ok0 && ok1 {
			out.Order = append(out.Order, [2]int{p0, p1})
		}
	}
	return out
}

// Certificate is a shortest public operation subsequence proving that the
// conflict persists in every consistent hidden binding. Indices are internal
// evidence; the published form contains only operation types.
type Certificate struct {
	Indices []int    `json:"-"`
	Ops     []string `json:"ops"`
}

// MarshalJSON publishes only the operation types and their count — never the
// hidden identifiers or event positions.
func (c Certificate) MarshalJSON() ([]byte, error) {
	return json.Marshal(struct {
		Ops    []string `json:"ops"`
		Length int      `json:"length"`
	}{Ops: c.Ops, Length: len(c.Ops)})
}

func (in Input) certFrom(sel []int) *Certificate {
	ops := make([]string, len(sel))
	for k, i := range sel {
		ops[k] = in.Ops[i]
	}
	return &Certificate{Indices: append([]int(nil), sel...), Ops: ops}
}

// CertificateExact finds the shortest certifying subsequence by enumerating
// subsets in increasing size (lexicographic order as tie-break). Intended for
// small histories; use CertificateGreedy at scale.
func CertificateExact(in Input) ([]int, bool) {
	n := in.N()
	if n > 24 {
		return nil, false
	}
	for size := 2; size <= n; size++ {
		comb := make([]int, size)
		for i := range comb {
			comb[i] = i
		}
		for {
			if Decide(Restrict(in, comb)).AlwaysConflict {
				return append([]int(nil), comb...), true
			}
			if !nextComb(comb, n) {
				break
			}
		}
	}
	return nil, false
}

func nextComb(c []int, n int) bool {
	k := len(c)
	for i := k - 1; i >= 0; i-- {
		if c[i] < n-k+i {
			c[i]++
			for j := i + 1; j < k; j++ {
				c[j] = c[j-1] + 1
			}
			return true
		}
	}
	return false
}

// CertificateGreedy approximates the shortest certifying subsequence for
// large batches: for every potentially conflicting pair it takes a shortest
// alias path (identity chain) and a shortest precedence path, and keeps the
// smallest union. The result is always a valid certificate, though not
// necessarily the shortest one.
func CertificateGreedy(in Input) ([]int, bool) {
	n := in.N()
	ids := in.ids()
	idxOf := make(map[string]int, n)
	for i, id := range ids {
		idxOf[id] = i
	}
	adjAlias := make(map[string][]string, n)
	for _, a := range in.Aliases {
		if a[0] == a[1] {
			continue
		}
		if _, ok := idxOf[a[0]]; !ok {
			continue
		}
		if _, ok := idxOf[a[1]]; !ok {
			continue
		}
		adjAlias[a[0]] = append(adjAlias[a[0]], a[1])
		adjAlias[a[1]] = append(adjAlias[a[1]], a[0])
	}
	comp := make(map[string]int, n)
	ncomp := 0
	for _, id := range ids {
		if _, seen := comp[id]; seen {
			continue
		}
		stack := []string{id}
		comp[id] = ncomp
		for len(stack) > 0 {
			v := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			for _, w := range adjAlias[v] {
				if _, seen := comp[w]; !seen {
					comp[w] = ncomp
					stack = append(stack, w)
				}
			}
		}
		ncomp++
	}
	adjOrder := make([][]int, n)
	for _, e := range in.Order {
		adjOrder[e[0]] = append(adjOrder[e[0]], e[1])
	}
	reach := reachability(n, in.Order)

	var best []int
	consider := func(cand []int) {
		switch {
		case best == nil, len(cand) < len(best):
			best = cand
		case len(cand) == len(best) && lessInts(cand, best):
			best = cand
		}
	}
	for i := 0; i < n; i++ {
		if best != nil && len(best) == 2 {
			break // cannot do better than a pair
		}
		for j := i + 1; j < n; j++ {
			if !in.mutexPair(in.Ops[i], in.Ops[j]) || !in.zoneEligible(i, j) {
				continue
			}
			if comp[ids[i]] != comp[ids[j]] {
				continue
			}
			var opath []int
			switch {
			case reach[i][j]:
				opath = shortestDirPath(adjOrder, i, j)
			case reach[j][i]:
				opath = shortestDirPath(adjOrder, j, i)
			default:
				continue
			}
			apath := shortestAliasPath(adjAlias, ids[i], ids[j])
			if apath == nil {
				continue
			}
			set := make(map[int]bool, len(opath)+len(apath))
			for _, v := range opath {
				set[v] = true
			}
			for _, id := range apath {
				set[idxOf[id]] = true
			}
			cand := make([]int, 0, len(set))
			for v := range set {
				cand = append(cand, v)
			}
			sort.Ints(cand)
			consider(cand)
		}
	}
	if best == nil {
		return nil, false
	}
	if !Decide(Restrict(in, best)).AlwaysConflict {
		return nil, false
	}
	return best, true
}

func lessInts(a, b []int) bool {
	for k := 0; k < len(a) && k < len(b); k++ {
		if a[k] != b[k] {
			return a[k] < b[k]
		}
	}
	return len(a) < len(b)
}

func shortestDirPath(adj [][]int, src, dst int) []int {
	prev := make([]int, len(adj))
	for i := range prev {
		prev[i] = -1
	}
	prev[src] = src
	queue := []int{src}
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		if v == dst {
			path := []int{dst}
			for path[len(path)-1] != src {
				path = append(path, prev[path[len(path)-1]])
			}
			for l, r := 0, len(path)-1; l < r; l, r = l+1, r-1 {
				path[l], path[r] = path[r], path[l]
			}
			return path
		}
		for _, w := range adj[v] {
			if prev[w] == -1 {
				prev[w] = v
				queue = append(queue, w)
			}
		}
	}
	return nil
}

func shortestAliasPath(adj map[string][]string, src, dst string) []string {
	prev := map[string]string{src: ""}
	queue := []string{src}
	for len(queue) > 0 {
		v := queue[0]
		queue = queue[1:]
		if v == dst {
			path := []string{dst}
			for path[len(path)-1] != src {
				path = append(path, prev[path[len(path)-1]])
			}
			for l, r := 0, len(path)-1; l < r; l, r = l+1, r-1 {
				path[l], path[r] = path[r], path[l]
			}
			return path
		}
		for _, w := range adj[v] {
			if _, seen := prev[w]; !seen {
				prev[w] = v
				queue = append(queue, w)
			}
		}
	}
	return nil
}

// Analysis is the full result for one event batch.
type Analysis struct {
	Verdict     Verdict      `json:"verdict"`
	Certificate *Certificate `json:"publishable_certificate,omitempty"`
	Exact       bool         `json:"exact_search"`
}

// Analyze validates the input, decides uniformity, and — when the conflict is
// guaranteed in every consistent binding — extracts the shortest publishable
// certificate (exact search on small histories, greedy at scale).
func Analyze(in Input) (Analysis, error) {
	if err := in.Validate(); err != nil {
		return Analysis{}, err
	}
	res := Analysis{Verdict: Decide(in)}
	if !res.Verdict.AlwaysConflict {
		return res, nil
	}
	var (
		sel []int
		ok  bool
	)
	if res.Exact = in.N() <= 24; res.Exact {
		sel, ok = CertificateExact(in)
	} else {
		sel, ok = CertificateGreedy(in)
	}
	if !ok {
		return Analysis{}, errors.New("witness: conflict guaranteed but no certificate found")
	}
	res.Certificate = in.certFrom(sel)
	return res, nil
}
