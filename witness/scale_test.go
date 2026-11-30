package witness

import (
	"testing"
)

// Scale fixture: measure the affected evidence segment when constraints are
// retracted from a synthetic event batch. The synthetic batch is built so the
// certificate initially sits at the head of the trace; dropping every third
// precedence edge breaks its witness path and the evidence segment must move.
func TestScaleFixtureEvidenceShift(t *testing.T) {
	const n = 2000
	batch := SynthBatch(n, 7)
	retracted := DropConstraints(batch, 3, 0)

	rep, err := MeasureEvidenceSegment(batch, retracted)
	if err != nil {
		t.Fatal(err)
	}
	if len(rep.Before) == 0 {
		t.Fatal("no certificate before retraction")
	}
	if len(rep.After) == 0 {
		t.Fatal("no certificate after retraction")
	}
	if len(rep.Added) == 0 && len(rep.Removed) == 0 {
		t.Fatalf("evidence segment unaffected by retraction: before=%v after=%v",
			rep.Before, rep.After)
	}
	if rep.SpanBefore[0] < 0 || rep.SpanBefore[1] >= n ||
		rep.SpanAfter[0] < 0 || rep.SpanAfter[1] >= n {
		t.Fatalf("spans out of range: %+v", rep)
	}
	t.Logf("evidence segment before: %v (span %v)", rep.Before, rep.SpanBefore)
	t.Logf("evidence segment after:  %v (span %v)", rep.After, rep.SpanAfter)
	t.Logf("affected: +%v -%v", rep.Added, rep.Removed)
}

// Retracting alias facts as well must eventually destroy the guarantee
// entirely: with no identity facts left, no binding-independent conflict
// exists and counterexamples take over.
func TestScaleFixtureFullRetraction(t *testing.T) {
	batch := SynthBatch(500, 3)
	stripped := DropConstraints(batch, 0, 1) // drop every alias fact
	res, err := Analyze(stripped)
	if err != nil {
		t.Fatal(err)
	}
	if res.Verdict.AlwaysConflict || res.Certificate != nil {
		t.Fatalf("certificate survived full alias retraction: %+v", res.Verdict)
	}
	if res.Verdict.Uniform {
		t.Fatalf("want non-uniform verdict with counterexamples, got %+v", res.Verdict)
	}
	if res.Verdict.With == nil || res.Verdict.Without == nil {
		t.Fatal("missing counterexample pair after retraction")
	}
}

func BenchmarkScaleAnalyze(b *testing.B) {
	batch := SynthBatch(2000, 11)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := Analyze(batch); err != nil {
			b.Fatal(err)
		}
	}
}

func BenchmarkScaleEvidenceShift(b *testing.B) {
	batch := SynthBatch(2000, 13)
	retracted := DropConstraints(batch, 3, 0)
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		if _, err := MeasureEvidenceSegment(batch, retracted); err != nil {
			b.Fatal(err)
		}
	}
}
