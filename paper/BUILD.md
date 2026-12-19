# Building the papers

Run these commands from the `paper/` directory.

- **Main paper:** run `pdflatex -no-shell-escape -halt-on-error main.tex` two or three times, or run `tectonic main.tex`.
- **Technical companion:** run `bash build_companion.sh`, or
  `TEX_ENGINE=tectonic bash build_companion.sh`. This builds
  `build/companion/technical-proofs.pdf` (Volume I, main proof) and
  `build/companion/technical-alternatives.pdf` (Volume II, alternatives
  and limitations). Keep these PDFs in the same directory if you want
  their cross-volume links to work.
- **Unsplit source:** `complete-companion.tex` is the original entry point
  for the shared chapters. The [last unsplit PDF](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/ed98347b1b572ff9fd8b989a2bcd1a1a64544cd4/paper/technical-proofs.pdf)
  remains available for citations by page number.

The split build requires Python 3 and a TeX installation with Latin Modern,
RSFS, AMS packages, mathtools, microtype, booktabs, longtable, xurl, hyperref,
and xr-hyper. The script generates two bodies from the shared chapters in
`companion/` according to `companion-selection.json`. It retains the required
proof references in Volume I and uses explicit cross-volume links for
comparisons and references from Volume II. It builds and imports the actual
auxiliary files of the two editions, rather than reusing the old PDF page
numbers. The generated selection report is in
`.companion-edition/selection-report.json`.

A build checks TeX syntax, cross-references, and citations. It is not a
formal verification or a run of the factoring algorithm. The theorem and
its assumptions are unchanged by this editorial split.
