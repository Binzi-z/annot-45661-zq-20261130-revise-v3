package witness

// This file is the independent model used to cross-check the closure-based
// decision procedure: it enumerates every hidden binding consistent with the
// aliases (restricted growth strings) and evaluates conflicts directly from
// the definitions, with its own Floyd-Warshall precedence closure. Nothing
// here shares code with Decide beyond the Input type.

// maxEnumerateEvents caps the exhaustive binding enumeration (Bell numbers).
const maxEnumerateEvents = 9

// EnumerateBindings lists every partition of the events' hidden identifiers
// that respects the alias facts, as id -> class-representative maps. It
// returns nil when the history is too large to enumerate.
func EnumerateBindings(in Input) []map[string]string {
	ids := in.ids()
	n := len(ids)
	if n == 0 || n > maxEnumerateEvents {
		return nil
	}
	var out []map[string]string
	assign := make([]string, n)
	var reps []string
	var rec func(k int)
	rec = func(k int) {
		if k == n {
			b := make(map[string]string, n)
			for i, id := range ids {
				b[id] = assign[i]
			}
			if bindingConsistent(b, in.Aliases) {
				out = append(out, b)
			}
			return
		}
		for _, r := range reps {
			assign[k] = r
			rec(k + 1)
		}
		assign[k] = ids[k]
		reps = append(reps, ids[k])
		rec(k + 1)
		reps = reps[:len(reps)-1]
	}
	rec(0)
	return out
}

// bindingConsistent reports whether every alias pair shares a class.
func bindingConsistent(b map[string]string, aliases [][2]string) bool {
	for _, a := range aliases {
		ra, okA := b[a[0]]
		rb, okB := b[a[1]]
		if !okA || !okB {
			// Aliases over unknown identifiers cannot be checked here; the
			// caller restricts aliases to the enumerated identifiers.
			continue
		}
		if ra != rb {
			return false
		}
	}
	return true
}

// HasConflictDirect evaluates the conflict definition under one explicit
// binding, using an independent (Floyd-Warshall) precedence closure.
func HasConflictDirect(in Input, b map[string]string) bool {
	n := in.N()
	ids := in.ids()
	reach := make([][]bool, n)
	for i := range reach {
		reach[i] = make([]bool, n)
	}
	for _, e := range in.Order {
		reach[e[0]][e[1]] = true
	}
	for k := 0; k < n; k++ {
		for i := 0; i < n; i++ {
			if !reach[i][k] {
				continue
			}
			for j := 0; j < n; j++ {
				if reach[k][j] {
					reach[i][j] = true
				}
			}
		}
	}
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
			ci, okI := b[ids[i]]
			cj, okJ := b[ids[j]]
			if !okI || !okJ {
				continue
			}
			if ci == cj {
				return true
			}
		}
	}
	return false
}

// BruteCertificate is the independent-model counterpart of CertificateExact:
// it scans subsets in increasing size and accepts the first whose every
// consistent binding (from EnumerateBindings) exhibits a conflict.
func BruteCertificate(in Input) ([]int, bool) {
	n := in.N()
	if n == 0 || n > maxEnumerateEvents {
		return nil, false
	}
	for size := 2; size <= n; size++ {
		comb := make([]int, size)
		for i := range comb {
			comb[i] = i
		}
		for {
			sub := Restrict(in, comb)
			bindings := EnumerateBindings(sub)
			all := len(bindings) > 0
			for _, b := range bindings {
				if !HasConflictDirect(sub, b) {
					all = false
					break
				}
			}
			if all {
				return append([]int(nil), comb...), true
			}
			if !nextComb(comb, n) {
				break
			}
		}
	}
	return nil, false
}
