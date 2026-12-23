# Optional CSLib two-work-tape adapter

This isolated experiment is not imported by the project or run by default CI.
It adds no project dependency. Verify it with Lean 4.37.0 and Mathlib
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`, exactly as in the main project.

`CSLibReciprocalAdapter.lean` puts every original Boolean tape, including
the serial input and output tapes, on a physical work-track interface.
It proves one-for-one original action matching. One actual extra no-op
transition signals live ready, so that the imported simulator can still
observe the exact represented output using its live invariant. The
imported simulator has a finite alphabet and finite head tuple at fixed
arity, and its rows for this source ignore external input and neither
move nor append through the streaming ports.

The imported `hennieStearns_recorded_prefix` starts with **pre-recorded**
balanced zones. From this start the two actual work tapes simulate the
old first-halt run and its extra ready tick within the imported
`(80*n+2)*(t+2)*(log₂(t+2)+1)` bound. The F7 theorem starts from the same
source configuration as the existing authenticated 181-bit serial
load/compute/serialize proof, and observes its exact 19-bit serial result
on the encoded track. This neither physically builds the initial
balanced zones from an ordinary two-tape input nor drains the final
encoded output track to a separate literal word on either tape.
Those boot/drain charges, ordinary two-tape end-to-end execution,
and the factoring tariff are not proved here.

## Independent check

Use an isolated checkout of
[CSLib Frontier v4.37.0](https://github.com/cslib-community/cslib-frontier/tree/f0eaf35eb76b91b54f5f62da8358e3f423a724d5),
commit `f0eaf35eb76b91b54f5f62da8358e3f423a724d5`, tree
`a952dc757c02212ee01f5d2bd991604eefb1843e`. Its manifest pins
[CSLib](https://github.com/leanprover/cslib/tree/563b555c8d96cd552e9943adf7bf560801c12603)
`563b555c8d96cd552e9943adf7bf560801c12603`, tree
`e9b5ee9b17de4afe299d512d60df7c42951cdd35`, and the same Mathlib.
Both upstream repositories are Apache-2.0 licensed; no upstream code is
copied here.

Build
`CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Correct`
in that independent compatible checkout. Keep its artifacts and those of
CSLib on the import path along with the exact current project artifacts
for `FactorizationAlgebra.MountedToomFixedSchedule` and
`MountedReciprocalBatchTrialSmoke`. In an isolated output directory with
these three Lean sources, prepend the directory to `LEAN_PATH`, then run:

```sh
lean -DwarningAsError=true -o CSLibReciprocalAdapter.olean CSLibReciprocalAdapter.lean
lean -DwarningAsError=true -o CSLibReciprocalAdapterF7.olean CSLibReciprocalAdapterF7.lean
lean -DwarningAsError=true ScopedAudit.lean
leanchecker CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Correct
leanchecker CSLibReciprocalAdapter
leanchecker CSLibReciprocalAdapterF7
```
