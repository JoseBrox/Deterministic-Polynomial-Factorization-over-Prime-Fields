# Reproduce the checks and build the papers

Run these commands from the repository root. The test data are embedded in the scripts in `code/`; no network access or external data files are needed after installing the tools below.

## Finite computational checks

Use Python 3.12, SymPy 1.14.0, and Node.js 24. Install SymPy in your chosen Python environment if it is not already present:

```sh
python3 -m pip install 'sympy==1.14.0'
```

Check the distributed evidence files and replay their expected outputs:

```sh
sha256sum -c certificates/SHA256SUMS
python3 -B code/replay.py
python3 -B code/tiny_factor_demo.py
```

The replay checks identities for rational traces, scalar coefficient pooling, marked packets, finite-field observables, and scalar and field schedules. It also checks the primary construction’s cyclotomic extraction, frequency selection, and partial-support arithmetic. To run just these three primary checks:

```sh
node code/primary/check-primary-cyclotomic-frequency.js
node code/primary/check-ray-frequency-bsgs.js
node code/primary/check-ray-bsgs-support.js
```

The checks are finite examples and exact arithmetic comparisons. The demonstrator uses exhaustive trial division only to illustrate coefficient and multiplicity conventions on small inputs. None of these programs implements the complete algorithm analyzed in the paper, measures its asymptotic running time, proves the analytic assumptions, or provides an end-to-end formal verification.

## Build the PDFs

Use a TeX Live installation with pdfLaTeX, Latin Modern, and the LaTeX packages imported by the sources. Build into a separate directory so that the distributed PDFs are unchanged:

```sh
set -e
out="$PWD/build/reproduction"
mkdir -p "$out/paper" "$out/guide" "$out/variants"
for pass in 1 2 3; do
  (cd paper && pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$out/paper" main.tex)
  (cd paper && pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$out/paper" technical-proofs.tex)
  (cd guide && pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$out/guide" guide.tex)
  (cd Variants && pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory="$out/variants" variants.tex)
done
```

Different TeX installations can produce different PDF metadata or line breaks. The evidence manifest verifies the distributed files, not byte-for-byte reproduction of a PDF across installations.
