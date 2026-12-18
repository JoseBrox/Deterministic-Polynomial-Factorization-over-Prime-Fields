# Strategies tested

These are the major approaches we tested to lower the worst-case exponent for complete deterministic factorization over prime fields. Several improved a component of the algorithm or worked on a precisely defined family. None covered every case needed for a lower full-algorithm bound.

| Approach | What it does, and where it stops |
| --- | --- |
| **Character tests and short lists of shifts** | Evaluate characters of shifted roots and split whenever the values differ. Many shifts work, but proving they exist is not the same as constructing a short deterministic list that hits every hard input. |
| **Compact root sets and direct field searches** | Recognize roots that fit a short interval, progression, or low-degree pattern, then search the smaller set. The recognizers help on structured inputs, but general roots need not fit these descriptions, and a field scan costs too much when the characteristic is large. |
| **Root relations and tournament refinements** | Compare roots by directed relations and refine them by counting neighbors or overlaps. This can reveal a factor, but equal counts can persist; additional refinements are useful only if their full cost fits the bound. |
| **Auxiliary primes and two covers** | Compare choices of auxiliary prime or use two cyclic covers to try to avoid the expensive branch. Arithmetic restrictions rule out some configurations, but they do not ensure that an affordable cover works for every remaining input. |
| **Faster norm equations and sparse certificates** | Use structured linear algebra, sparse supports, or low-rank certificates to replace expensive calculations on a cover. Verifying or using a suitable certificate can be cheap; constructing one with the required local constraints is the unresolved part. |
| **Padding with known roots and changing local phases** | Add a known branch point or change phase choices to make the geometric calculation smaller. Exact tests sometimes find an original factor before a norm solve, but a quiet choice can leave all original roots indistinguishable, and there is no proved affordable rule for choosing a successful one. |
| **Matrix tensor products and quotient compression** | Combine smaller algebraic objects or project a large calculation onto lower-dimensional data. These operations can preserve the very symmetries that hide a split; the useful joint data do not follow from the separate pieces alone. |

The distinction throughout is between a faster successful test and a faster complete algorithm. A test lowers the worst-case exponent only if it can be selected and paid for on every input where the existing bound is largest.

[Back to the README](../README.md)
