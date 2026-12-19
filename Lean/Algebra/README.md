# Finite-field algebra proofs

This package uses Lean 4.37.0 and the Mathlib revision in `lake-manifest.json`.
It is separate from the dependency-free package one directory up.

```sh
cd Lean/Algebra
lake exe cache get Mathlib/FieldTheory/Finite/Basic.lean Mathlib/RingTheory/AdjoinRoot.lean Mathlib/Algebra/Polynomial/FieldDivision.lean Mathlib/Tactic/Ring.lean
./check.sh
```

The Frobenius modules prove the orbit-product identity, its specialization into
an irreducible quotient, and the characterization of Frobenius-fixed scalars.
The gcd module proves recovery of a monic irreducible factor from correct
coefficient representatives and complete pools. The representatives and pools
are explicit hypotheses; the trace algorithm that constructs them is not
verified here. The gcd traversal is a specification over Mathlib polynomials,
not a verified fast bit-level implementation.

`SplitQuotient.lean` proves that the split quotient's coordinates are evaluations
at the roots. It adapts OpenAI math's Chinese remainder proof and is licensed
under Apache-2.0 (see [LICENSE-APACHE](LICENSE-APACHE)). The roots index the
correctness proof; the algorithm is not supplied with them.
