# Lean blueprint

**Work in progress. 11/20 proof pieces are kernel-checked.**

This tracks the conditional first milestone for the public prime-field factoring algorithm.
Named hypotheses are shown in blue and excluded from the count. A checked piece is not a
claim that its dependents or the whole algorithm have been verified. This is a count of
defined proof pieces, not a percentage of the labor or a projection of completion time.

![Dependency graph. Arrows run from prerequisites to dependents.](blueprint.svg)

## Dependency and status index

| ID | Piece | Status | Depends on | Scope |
| --- | --- | --- | --- | --- |
| A1 | Effective prime witnesses | Named hypothesis | None | Each prescribed search has a witness within its uniform cutoff. |
| A2 | Marked affine solver | Named hypothesis | None | Executable backend with local correctness, mark and resource guarantees. |
| A3 | Uniform arithmetic costs | Named hypothesis | None | Correctness and bit-cost interfaces for represented-field primitives. |
| P01 | [Coefficient-pool bookkeeping](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/2dd50b998c942355671c6abbe8b76ee2231849df/Lean/PrimeFieldFactorization/CoefficientPooling.lean) | Kernel checked ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/2dd50b998c942355671c6abbe8b76ee2231849df)) | None | Membership, size and separation under explicit coverage. |
| P02 | [Cost inequalities](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/2dd50b998c942355671c6abbe8b76ee2231849df/Lean/PrimeFieldFactorization/CostLedger.lean) | Kernel checked ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/2dd50b998c942355671c6abbe8b76ee2231849df)) | None | Integer exponent, sum and geometric-chain inequalities. |
| P03 | [Bounded witness scan](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/2dd50b998c942355671c6abbe8b76ee2231849df/Lean/PrimeFieldFactorization/WitnessScan.lean) | Kernel checked ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/2dd50b998c942355671c6abbe8b76ee2231849df)) | None | Deterministic first witness, soundness and number of tests. |
| P04 | [Split-quotient CRT](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/bb6dbb1064fc523e6352c1429b3f0f4149c66755/Lean/Algebra/FactorizationAlgebra/SplitQuotient.lean) | Kernel checked ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/bb6dbb1064fc523e6352c1429b3f0f4149c66755)) | None | Identify quotient coordinates with evaluation, without supplying roots to the algorithm. |
| P05 | [Squarefree decomposition](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/e40bb018ff535b42e88b0ec65b7fb5b679588e1b/Lean/Algebra/FactorizationAlgebra/SquarefreeOuter.lean) | Kernel checked ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/e40bb018ff535b42e88b0ec65b7fb5b679588e1b)) | None | Reconstruct all multiplicities in the polynomial recursion, including p-th roots. Dense execution and bit cost are separate. |
| P06 | [Distinct-degree decomposition](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/95b0512ddc1f9974293b6e4ef0f689a79dc12cbd/Lean/Algebra/FactorizationAlgebra/DistinctDegree.lean) | Kernel checked ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/95b0512ddc1f9974293b6e4ef0f689a79dc12cbd)) | P05 | Partition into squarefree blocks by irreducible degree, with a correct modular-power primitive. Dense execution and bit cost are separate. |
| P07 | [Frobenius orbit and scalars](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/ef06f6740087c1411bab4d898b400d9a69fe8444/Lean/Algebra/FactorizationAlgebra/FrobeniusOrbit.lean) | Kernel checked ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/ef06f6740087c1411bab4d898b400d9a69fe8444)) | None | Prove the orbit product and its specialization to each irreducible quotient, and identify Frobenius-fixed scalars. |
| P08 | [Trace and value polynomial](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/af8b65611ac915f890d692e33d072d8bc732d184/Lean/Algebra/FactorizationAlgebra/PoolingIntrinsic.lean) | Kernel checked ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/af8b65611ac915f890d692e33d072d8bc732d184)) | P07 | Verify the weighted moment stream and guarded reconstruction for prime-field blocks. Dense inversion and bit cost are separate. |
| P09 | [Gcd factor recovery](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/ef06f6740087c1411bab4d898b400d9a69fe8444/Lean/Algebra/FactorizationAlgebra/GcdRecovery.lean) | Kernel checked ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/ef06f6740087c1411bab4d898b400d9a69fe8444)) | P07 | Recover a monic irreducible factor from correct coefficient representatives and complete pools in Mathlib polynomials. |
| P10 | [Small-characteristic branch](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/0f06ff697e594b64e857aae4930532ec0530ba9b/Lean/Algebra/FactorizationAlgebra/PoolingExact.lean) | Kernel checked ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/0f06ff697e594b64e857aae4930532ec0530ba9b)) | P01, P08, P09, P06 | Verify direct enumeration and the guarded pooled branch with one certified root routine, then recover exactly the prime-field factors. |
| P11 | [Split quotient execution](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/21e52375a727e35bed7ead2cc087cfe47edcaf2a/Lean/Algebra/FactorizationAlgebra/NativeBerlekampFaddeev.lean) | Kernel checked ([build source](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/21e52375a727e35bed7ead2cc087cfe47edcaf2a)) | P04, P06 | Verify guarded arithmetic for supplied finite control and reduce the native fixed algebra to a split polynomial, then recover factors given the complete split-root solver. Geometry and bit costs are separate. |
| P12 | Marked curve construction | Open | P11, P16 | Construct the prescribed cover and certify all marks and solver inputs. |
| P13 | Solver calls and labels | Open | P12, A2 | Show that actual calls satisfy the contract and interpret their outputs. |
| P14 | Separation yields a split | Open | P13 | Prove the label separation and exact proper factor extraction. |
| P15 | Descent to the prime field | Open | P14 | Descend, verify and preserve the factorization contract. |
| P16 | Auxiliary prime tests and costs | Open | P03, A1, A3 | Instantiate the scan with each public predicate, bound and bit-cost ledger. |
| P17 | Full output and termination | Open | P10, P15 | Combine both branches, justify recursive decrease, and handle zero and constants. |
| P18 | Bit-cost model and composition | Open | P02, A3 | Connect encodings, arithmetic calls and cost composition to a deterministic bit model. |
| P19 | Public three-row cost bound | Open | P16, P17, P18 | Prove the complete scope and uniform cost of setup and both branches. |
| P20 | Conditional factoring theorem | Open | P17, P19 | Export and audit the end-to-end public theorem under the three named inputs. |

Update [the status manifest](blueprint.json) when a scoped theorem passes the
pinned build and axiom audit. Keep the piece IDs stable and explain any changes
to the denominator. Run `python3 Lean/render-blueprint.py` from the repository
root with Graphviz installed, then commit the regenerated SVG and index.
