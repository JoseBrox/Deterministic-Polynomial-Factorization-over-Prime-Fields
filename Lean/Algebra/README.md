
`SplitTests.lean` checks the single polynomial-gcd split, its exact complement,
the two endpoint cases, modular multiply-add, and the modular inverse guard.
`ProperSplit.lean` checks that supplied nonconstant labels yield a proper
factor with strict degree decrease, without enumerating the roots.
`PredictableDegree.lean` checks degree cutoffs and polynomial-row combinations
with supplied rightmost leading positions. It does not construct the
geometric ideal bases or the marked cover.

### Marked solver reply adapter (P13, closed scope)
`FactorizationAlgebra.MarkedReplyAdapter` takes the reduced polynomial rows
of a proposed fraction and a norm-root scalar. It builds putative inverses
by finite-field powering in the mark quotients and checks the identities.
For split squarefree nonconstant moduli, it proves that the global guard is
equivalent to nonvanishing of the given denominator at every original mark,
nonvanishing of each outer norm-root scalar, and the projected phase equation.
The accepted caller reads the actual constant Y rows at each point. A
cross-multiplication check including the norm-root scalars certifies that
two accepted replies give equal masks; rejection is not a factoring result.

The public representation is described in the companion's “Effective divisor
arithmetic and Riemann--Roch spaces” and “Selected-section postprocessing”;
the phase formula is in “Values at the ramification points.” A polynomial
ratio for a norm preimage is not by itself a regular presentation of the
principal function used in the phase formula. It remains a named premise
that the solver/divisor postprocessing delivers a normalized presentation
of that actual function, together with the correct norm-root scalar and
valuation data. The checked guard recognizes adequate supplied presentations
but does not construct one from an arbitrary fraction, prove global
principality, or certify any executable bit cost.
