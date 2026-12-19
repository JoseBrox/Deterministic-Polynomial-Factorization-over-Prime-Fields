# Lean formalization

The target is the deterministic prime-field factoring algorithm in the [main paper](../paper/main.pdf). No end-to-end Lean proof is claimed yet.

1. Formalize the algebraic reductions: squarefree and distinct-degree decomposition, Frobenius orbits, coefficient pooling, and recovery by gcd.
2. Formalize deterministic splitting and descent, then prove termination and the output specification: the leading coefficient, distinct monic irreducible factors, and positive multiplicities reconstruct every nonzero input. Treat zero and constants separately.
3. Formalize the sequential bit-cost theorem separately. Document which [analytic and algorithmic inputs](../docs/ASSUMPTIONS.md) are proved and which remain explicit hypotheses.

Build with a pinned Lean and Mathlib version. Check exported theorems with `#print axioms`; do not introduce axioms, admit proofs, or use native evaluation to justify proof terms. An interface theorem with unproved hypotheses is not an end-to-end proof.

## Build and audit

```sh
cd Lean
lake build
lake env lean -t0 -DwarningAsError=true Audit.lean
```

Lean 4.37.0 is pinned. The first modules check finite-list coefficient-pool membership and cardinality, separation once coefficient signatures are injective, and integer inequalities used in the cost proof. They do not prove that the algorithm computes the pooled values, that every split succeeds, or that its bit cost meets the paper's bound. The audit reports dependencies on standard Lean axioms only.
