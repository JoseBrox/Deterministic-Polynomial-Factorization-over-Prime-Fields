
`SplitTests.lean` checks the single polynomial-gcd split, its exact complement,
the two endpoint cases, modular multiply-add, and the modular inverse guard.
`ProperSplit.lean` checks that supplied nonconstant labels yield a proper
factor with strict degree decrease, without enumerating the roots.
`PredictableDegree.lean` checks degree cutoffs and polynomial-row combinations
with supplied rightmost leading positions. It does not construct the
geometric ideal bases or the marked cover.
