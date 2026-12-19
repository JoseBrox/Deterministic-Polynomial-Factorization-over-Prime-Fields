#!/usr/bin/env bash
# Run in paper/. Requires Python 3 and pdflatex, or set TEX_ENGINE=tectonic.
set -euo pipefail
python3 split_companion.py
mkdir -p build/companion
touch .companion-edition/technical-proofs.aux .companion-edition/technical-alternatives.aux
compile() {
    local volume=$1
    if [[ ${TEX_ENGINE:-pdflatex} == tectonic ]]; then
        tectonic -X compile -k --keep-logs --outdir build/companion "$volume.tex"
    else
        local pass
        for pass in 1 2; do
            pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode \
                -output-directory=build/companion "$volume.tex" > "build/companion/$volume-pass-$pass.log"
        done
    fi
    # Export only theorem/section/equation labels, not bibliography data.
    grep '^\\newlabel{' "build/companion/$volume.aux" > ".companion-edition/$volume.aux"
}
compile technical-proofs
compile technical-alternatives
compile technical-proofs
compile technical-alternatives
