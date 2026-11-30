// Command witness reads one event batch (JSON, see witness.Input) from a file
// argument or stdin and prints a publishable conflict certificate. The
// certificate contains only public operation types; hidden bindings appear
// solely in the clearly marked diagnostic section.
package main

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"

	"example.com/defensive/task45661/witness"
)

type diagnostics struct {
	Warning string                   `json:"warning"`
	With    *witness.BindingSnapshot `json:"with_conflict,omitempty"`
	Without *witness.BindingSnapshot `json:"without_conflict,omitempty"`
}

type report struct {
	PublishableCertificate *witness.Certificate `json:"publishable_certificate,omitempty"`
	UniformConflict        bool                 `json:"uniform_conflict_property"`
	AlwaysConflict         bool                 `json:"always_conflict"`
	ExactSearch            bool                 `json:"exact_search"`
	Diagnostics            *diagnostics         `json:"diagnostics_not_for_publication,omitempty"`
}

func main() {
	var (
		data []byte
		err  error
	)
	if len(os.Args) > 1 && os.Args[1] != "-" {
		data, err = os.ReadFile(os.Args[1])
	} else {
		data, err = io.ReadAll(os.Stdin)
	}
	if err != nil {
		fatal(err)
	}
	// Tolerate a UTF-8 BOM (Windows shells add one when piping).
	data = bytes.TrimPrefix(data, []byte{0xEF, 0xBB, 0xBF})
	var in witness.Input
	if err := json.Unmarshal(data, &in); err != nil {
		fatal(err)
	}
	res, err := witness.Analyze(in)
	if err != nil {
		fatal(err)
	}
	rep := report{
		PublishableCertificate: res.Certificate,
		UniformConflict:        res.Verdict.Uniform,
		AlwaysConflict:         res.Verdict.AlwaysConflict,
		ExactSearch:            res.Exact,
	}
	if !res.Verdict.Uniform {
		rep.Diagnostics = &diagnostics{
			Warning: "hidden bindings below are finite counterexamples; do not publish",
			With:    res.Verdict.With,
			Without: res.Verdict.Without,
		}
	}
	out, err := json.MarshalIndent(rep, "", "  ")
	if err != nil {
		fatal(err)
	}
	fmt.Println(string(out))
}

func fatal(err error) {
	fmt.Fprintln(os.Stderr, "witness:", err)
	os.Exit(2)
}
