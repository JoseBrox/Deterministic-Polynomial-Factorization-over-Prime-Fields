# Building the papers
Run from this directory. The two entry points are independent:
- `main.tex` (main theorem, proof roadmap, and revised primary setup).
- `technical-proofs.tex` (retained proofs and the CM and horizontal arithmetic appendices).

Both include only files in this directory. A full TeX Live installation with Latin Modern, RSFS, AMS packages, mathtools, microtype, booktabs, longtable, xurl, and hyperref suffices. For example:
    
    mkdir -p build
    for doc in main technical-proofs; do
      for pass in 1 2 3; do
        pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build "$doc.tex" || exit 1
      done
    done

A build checks TeX syntax, cross-references, and citations; it is not formal verification of the mathematics or a run of the factoring algorithm. The principal theorem and its technical companion retain the analytic and algorithmic inputs stated in the theorem.
