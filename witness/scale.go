package witness

// SynthBatch builds a deterministic synthetic event batch of n events from
// two isolation zones (alternating A/B). Operation types cycle through a
// small pool, alias facts link events three positions apart with a phase
// chosen by seed, and precedence constraints form a chain with occasional
// skip edges (forward-only, so the order stays acyclic).
func SynthBatch(n int, seed int64) Input {
	pool := []string{"open", "read", "revoke", "write"}
	in := Input{Ops: make([]string, n), Zones: make([]string, n)}
	for i := 0; i < n; i++ {
		in.Ops[i] = pool[i%len(pool)]
		if i%2 == 0 {
			in.Zones[i] = "A"
		} else {
			in.Zones[i] = "B"
		}
	}
	off := int(seed % 7)
	if off < 0 {
		off = -off
	}
	for i := off; i+3 < n; i += 7 {
		in.Aliases = append(in.Aliases, [2]string{HiddenID(i), HiddenID(i + 3)})
	}
	for i := 0; i+1 < n; i++ {
		in.Order = append(in.Order, [2]int{i, i + 1})
	}
	for i := 0; i+2 < n; i += 5 {
		in.Order = append(in.Order, [2]int{i, i + 2})
	}
	return in
}

// DropConstraints returns a copy of the batch with every orderEvery-th
// precedence edge and every aliasEvery-th alias fact removed (1-based
// positions), modelling the retraction of constraints from a published batch.
// Zero or negative values keep the corresponding constraint set intact.
func DropConstraints(in Input, orderEvery, aliasEvery int) Input {
	out := in
	if orderEvery > 0 {
		var kept [][2]int
		for k, e := range in.Order {
			if (k+1)%orderEvery != 0 {
				kept = append(kept, e)
			}
		}
		out.Order = kept
	}
	if aliasEvery > 0 {
		var kept [][2]string
		for k, a := range in.Aliases {
			if (k+1)%aliasEvery != 0 {
				kept = append(kept, a)
			}
		}
		out.Aliases = kept
	}
	return out
}

// EvidenceReport describes how the affected evidence segment (the certifying
// subsequence) shifts when constraints are retracted.
type EvidenceReport struct {
	Before     []int  `json:"before"`      // certificate indices before retraction
	After      []int  `json:"after"`       // certificate indices after retraction
	Added      []int  `json:"added"`       // indices entering the evidence segment
	Removed    []int  `json:"removed"`     // indices leaving the evidence segment
	SpanBefore [2]int `json:"span_before"` // [min,max] of Before, [-1,-1] if empty
	SpanAfter  [2]int `json:"span_after"`
}

// DiffEvidence compares two evidence segments (certificate index sets).
func DiffEvidence(before, after []int) EvidenceReport {
	rep := EvidenceReport{
		Before:     append([]int(nil), before...),
		After:      append([]int(nil), after...),
		SpanBefore: spanOf(before),
		SpanAfter:  spanOf(after),
	}
	inBefore := make(map[int]bool, len(before))
	for _, v := range before {
		inBefore[v] = true
	}
	inAfter := make(map[int]bool, len(after))
	for _, v := range after {
		inAfter[v] = true
		if !inBefore[v] {
			rep.Added = append(rep.Added, v)
		}
	}
	for _, v := range before {
		if !inAfter[v] {
			rep.Removed = append(rep.Removed, v)
		}
	}
	return rep
}

func spanOf(s []int) [2]int {
	if len(s) == 0 {
		return [2]int{-1, -1}
	}
	lo, hi := s[0], s[0]
	for _, v := range s[1:] {
		if v < lo {
			lo = v
		}
		if v > hi {
			hi = v
		}
	}
	return [2]int{lo, hi}
}

// MeasureEvidenceSegment runs the certificate extraction on a batch and on
// the same batch after constraint retraction, returning the affected segment.
func MeasureEvidenceSegment(before, after Input) (EvidenceReport, error) {
	a, err := Analyze(before)
	if err != nil {
		return EvidenceReport{}, err
	}
	b, err := Analyze(after)
	if err != nil {
		return EvidenceReport{}, err
	}
	var bi, ai []int
	if a.Certificate != nil {
		bi = a.Certificate.Indices
	}
	if b.Certificate != nil {
		ai = b.Certificate.Indices
	}
	return DiffEvidence(bi, ai), nil
}
