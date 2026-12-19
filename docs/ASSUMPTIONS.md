# Analytic dependencies

The [main proof](../paper/main.pdf) relies on two results about the distribution of primes. Both are Riemann-hypothesis statements about zeros of complex functions. The difference is what each function tracks: prime ideals in a number field, or ordinary primes sorted by their remainders. These are results the proof cites, not extra data or promises about the input polynomial.

<a name="analytic-inputs"></a>
<a name="analytic-results-used"></a>

## Dedekind ERH for CM fields

A **Dedekind zeta function** is the number-field analogue of the Riemann zeta function. Instead of ordinary primes, it tracks **prime ideals** in the field’s ring of integers. A **CM field** is a number field with no real embeddings obtained by a quadratic extension of a totally real field, one whose embeddings are all real. For example, ℚ(i) is a quadratic extension of ℚ and is a CM field. CM stands for *complex multiplication*.

**What the result says.** The nontrivial zeros of the Dedekind zeta function of a CM field lie on the line Re(s) = 1/2. The proof uses the equivalent zero-free statement on the right of that line, with the pole at s = 1 removed: (s − 1)ζ<sub>K</sub>(s) is nonzero for Re(s) &gt; 1/2.

**Why it matters here.** The proof needs quantitative control over prime ideals in certain auxiliary CM fields. That control lets it bound the search for some of the data the algorithm constructs. This use does not require the same result for every number field or for arbitrary Hecke L-functions.

**Source:** [Axiom Math’s CM theorem](https://github.com/AxiomMath/erh-preprint/blob/529cccf451fbbf53b29e4b93b6ef904cb2327567/sections/introduction.tex).

## GRH for Dirichlet L-functions

A **Dirichlet character** assigns periodic, multiplicative weights to integers according to their remainders modulo a fixed integer. The associated **Dirichlet L-functions** let us distinguish how ordinary primes are distributed among those remainder classes.

**What the result says.** The nontrivial zeros of Dirichlet L-functions lie on the same line Re(s) = 1/2. The proof uses nonvanishing for Re(s) &gt; 1/2, apart from the pole at s = 1 for the principal character.

**Why it matters here.** The proof needs bounds on how far it must search for small ordinary primes with specified residue properties. The Dirichlet result supplies the prime-distribution estimates for those searches.

**Sources:** [Alpöge’s proof announcement](https://alpo.ge/remark.pdf) and [Andrew Sutherland’s Lean verification report](https://math.mit.edu/~drew/grh/). Verification of a cited analytic result is separate from verification of the factoring algorithm.
