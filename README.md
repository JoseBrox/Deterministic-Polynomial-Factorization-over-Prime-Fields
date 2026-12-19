# Deterministic Polynomial Factorization over Prime Fields

[What it computes](#what-the-algorithm-computes) · [Complexity and assumptions](#complexity-and-assumptions) · [How it works](#how-it-works) · [Improvements to OpenAI’s algorithm](#improvements-to-openais-algorithm) · [Comparison](#how-this-compares-with-other-factoring-algorithms)  
[Read and explore](#read-and-explore) · [Lean formalization](#lean-formalization) · [Open questions](#what-remains-open) · [Citation and contributors](#citation-and-contributors) · [License](#license)

**Complete deterministic factorization over every prime field.** Under the [stated hypotheses](#complexity-and-assumptions), the worst-case running time is

<p align="center">
  <img src="docs/figures/readme-headline-bound.svg" alt="O_ε((n log p)^(27/4 + ε)) sequential bit operations" width="264">
</p>

The bound counts sequential bit operations. Here <i>n</i> is the degree of the input polynomial, <i>p</i> is the field characteristic, and ε is any fixed positive constant.

<a name="sequential-bit-operations"></a>

**What is a sequential bit operation?** The cost model counts elementary steps of one machine with a fixed number of tapes. Each step reads or writes only a fixed number of symbols and moves the tape heads at most one cell. Adding two residues modulo <i>p</i> counts as one **field operation**, but at the bit level the machine must read and add their binary digits, handle carries, and reduce the sum if needed. That work grows with the bit length of <i>p</i>; it does not count as one step.

## What the algorithm computes

Given a prime <i>p</i> in binary and a polynomial <i>f</i> over 𝔽<sub>p</sub> as a dense coefficient list, the algorithm returns the leading coefficient, the distinct monic irreducible factors, and their multiplicities. For example, over 𝔽<sub>5</sub> it returns X − 1 with multiplicity two and X<sup>2</sup> + 2 with multiplicity one for 3(X − 1)<sup>2</sup>(X<sup>2</sup> + 2). Constants have an empty factor list; the zero polynomial is reported separately.

## Complexity and assumptions

For a nonconstant input (n ≥ 1), let L = log p. For every fixed ε &gt; 0, the worst-case bound in sequential bit operations is

<p align="center">
  <img src="docs/figures/readme-deterministic-bound.svg" alt="T(n, p) = O_ε((nL)^ε (n^(27/4) L + n^(519/92) L^2 + n^3 L^4))." width="440">
</p>

In decimal notation, the first two degree exponents are 27/4 = 6.75 and 519/92 ≈ 5.64.

The n<sup>3</sup>L<sup>4</sup> term accounts for the complete auxiliary setup. Any fixed 0 &lt; ε &lt; 1/4 gives an exponent strictly below seven in <i>nL</i>. The theorem is about worst-case bit complexity, not a practical speed comparison.

The proof relies on two analytic results: the extended Riemann hypothesis for Dedekind zeta functions of CM fields and the generalized Riemann hypothesis for Dirichlet L-functions. See [the precise statements used](docs/ASSUMPTIONS.md#analytic-results-used).

## How it works

1. **Separate multiplicities and factor degrees.** Derivatives, gcds, and Frobenius arithmetic separate repeated factors and group the irreducible factors by degree.
2. **For small characteristic, collect the coefficient values in one split polynomial.** In an equal-degree block <i>h</i>, let <i>x</i> be the class of <i>X</i> modulo <i>h</i>, and let <i>d</i> be the common factor degree. The Frobenius-orbit product ∏<sub>i = 0</sub><sup>d − 1</sup>(Y − x<sup>p<sup>i</sup></sup>) specializes to the corresponding irreducible factor on each component, without naming the factors. Pool the distinct nonleading coefficient values not already enumerated into one squarefree polynomial of degree at most <i>n</i> that splits over 𝔽<sub>p</sub>. Solving that root problem, if nonempty, supplies the remaining coefficient values; gcds recover the original factors.
3. **For large characteristic, use the Frobenius-fixed algebra.** Its elements have scalar values on the unknown factors. A choice with distinct values gives a split polynomial whose roots distinguish those factors. The [splitting routine](paper/main.pdf) represents the roots together in a quotient algebra rather than listing them. In difficult cases, it builds an auxiliary curve whose marked points correspond to the roots. A solver works with polynomial equations while keeping track of those points. Norm and divisor computations then distinguish some of the roots, and the algorithm converts that distinction into a factor over the original field and checks it.

Start with the [worked walkthrough](docs/WALKTHROUGH.md), or read the [short guide](guide/guide.pdf) for more of the algebra. The [main paper](paper/main.pdf) gives the proofs and accounts for the work in each branch.

## Improvements to OpenAI’s algorithm

**OpenAI’s breakthrough.** The [October 4, 2026 preprint](https://github.com/openai/math/blob/main/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/Deterministic-Polynomial-Factorization-over-Prime-Fields.pdf) gave a deterministic algorithm for complete factorization over every prime field, with a running time polynomial in the degree and in log p. The breakthrough was obtaining a polynomial bound at all. The key idea was to use the geometry of auxiliary curves to distinguish roots when simpler tests could not find a split.

**What we keep.** The hard cases still use OpenAI’s geometric strategy: work with cyclic covers, use norm computations to distinguish roots, then recover and verify a split over the original field.

**What we improve.** We sharpen the cost bounds for the norm computations and for how they add up across recursive calls. We also reduce the work of building auxiliary fields and subgroup generators by constructing only the entries needed and reusing them, and we pool the small-characteristic searches into one root problem. The [main paper](paper/main.pdf) and [technical proofs](paper/technical-proofs.pdf) give the details.

The stated worst-case bit exponent drops from 10<sup>12</sup> in OpenAI’s Theorem 1.1 to 27/4 + ε here. The proofs rely on different analytic results: OpenAI’s theorem invokes the uniform Hecke zero-free result in its companion paper; ours uses [Dedekind ERH for CM fields](docs/ASSUMPTIONS.md#dedekind-erh-for-cm-fields) and [GRH for Dirichlet L-functions](docs/ASSUMPTIONS.md#grh-for-dirichlet-l-functions).

## How this compares with other factoring algorithms

All rows concern complete factorization of a dense degree-<i>n</i> polynomial over a supplied prime field. As above, L = log p. The columns distinguish operations in the supplied prime field from [bit operations](#sequential-bit-operations). The notation Õ suppresses logarithmic factors. The arithmetic-only bit estimates charge Õ(L) bits per field operation using fast modular arithmetic; they do not include bookkeeping, data movement, or other work. See [Brent and Zimmermann, *Modern Computer Arithmetic*, Chapter 2](https://members.loria.fr/PZimmermann/mca/pub226.html).

### Deterministic: worst-case bounds

| Algorithm and hypotheses | Field operations | Bit cost | How it splits the polynomial |
| --- | --- | --- | --- |
| [von zur Gathen–Shoup (1992), §9](https://www.shoup.net/papers/frobenius.pdf#page=26)<br>Unconditional | Õ(n<sup>2</sup> + n<sup>3/2</sup>√p) | Õ(n<sup>2</sup>L + n<sup>3/2</sup>√p L) (arithmetic only) | Speeds up the Frobenius computations and the deterministic search that separates factors. The search cost still depends on √p, which is exponential in the bit length of <i>p</i>. |
| [Evdokimov (1994)](https://link.springer.com/chapter/10.1007/3-540-58691-1_58)<br>Under GRH | Not listed here | See the time bound below | Separates factors by working with algebras that represent tuples of roots. The bound is polynomial in <i>L</i>, but quasipolynomial in <i>n</i>. |
| [OpenAI (2026), Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/Deterministic-Polynomial-Factorization-over-Prime-Fields.pdf)<br>Uses the companion Hecke zero-free result, not GRH | Not reported separately | O((nL)<sup>10<sup>12</sup></sup>) | Reduces factoring to finding roots of a split polynomial. Relations on its roots and computations on cyclic covers supply deterministic splits where simpler tests do not. |
| **This repository**<br>Under the [stated inputs](docs/ASSUMPTIONS.md) | [O<sub>ε</sub>((nL)<sup>ε</sup>(n<sup>27/4</sup>L + n<sup>519/92</sup>L<sup>2</sup> + n<sup>3</sup>L<sup>3</sup>))](docs/BASE_FIELD_OPERATIONS.md) explicit 𝔽<sub>p</sub> operations in the mixed implementation; see scope below | O<sub>ε</sub>((nL)<sup>ε</sup>(n<sup>27/4</sup>L + n<sup>519/92</sup>L<sup>2</sup> + n<sup>3</sup>L<sup>4</sup>)) | Retains the geometric reduction. It sharpens the estimates for the norm computations, the recursion, and the construction of auxiliary fields and subgroup generators. |

Evdokimov states a deterministic **time** bound of 2<sup>O((log n)<sup>2</sup>)</sup>L<sup>O(1)</sup> over a presented field. It is polynomial in L but quasipolynomial in n. We report it in the source’s terms rather than relabel it as a sequential multitape bit count.

The two classical rows give useful reference points for different regimes, not a single fastest method for every (n, p). The gain over the OpenAI theorem is a smaller proved bit exponent under the inputs stated here. It is not a comparison under identical analytic assumptions or a measured speedup.

**Field-operation count for this algorithm.** The table gives a conservative upper bound on the explicit 𝔽<sub>p</sub> operations in our mixed arithmetic and bit implementation. It does **not** price integer and number-field work, operations modulo auxiliary primes, or the internal work of fixed-tape norm kernels in field operations. The bit column still includes all of those costs. The elementary small-characteristic branch has the separate direct count **Õ(n<sup>2</sup>L + √(np))** in 𝔽<sub>p</sub>; used alone, that branch works for all primes, but its √p term is exponential in L. See [the derivation and scope](docs/BASE_FIELD_OPERATIONS.md).

### Randomized: expected running times

These are **Las Vegas** algorithms. Randomness affects the running time, not the correctness of the returned factors. None needs GRH. See [Shoup, §2](https://shoup.net/papers/lille.pdf#page=2) for the classical approaches and [Shoup, §20.7](https://shoup.net/ntb/ntb-v2_2.pdf#page=564) for Berlekamp's fast linear algebra bound.

| Algorithm | Expected field operations | Expected bit cost | How it splits the polynomial |
| --- | --- | --- | --- |
| [Randomized Berlekamp](https://doi.org/10.1090/S0025-5718-1970-0276200-X) | Õ<sub>η</sub>(n<sup>9/4 + η</sup> + nL) | Õ<sub>η</sub>(n<sup>9/4 + η</sup>L + nL<sup>2</sup>) (arithmetic only) | Solve a linear system for polynomials fixed by Frobenius, then use randomly chosen elements of that space to separate factors. |
| [Cantor–Zassenhaus](https://doi.org/10.1090/S0025-5718-1981-0606517-5) | Õ(n<sup>2</sup>L) for the classical algorithm | Õ(n<sup>2</sup>L<sup>2</sup>) (arithmetic only) | Group the factors by degree, then split each group using random elements of its quotient algebra. |
| [Kedlaya–Umans](https://dspace.mit.edu/entities/publication/fd268b79-5301-4239-8ce3-4b964b6b72d6) | Not listed here | O(n<sup>3/2 + o(1)</sup>L<sup>1 + o(1)</sup> + n<sup>1 + o(1)</sup>L<sup>2 + o(1)</sup>) (complete factorization) | Uses fast modular composition to speed up the Frobenius computations in randomized factorization. |

For Berlekamp, η can be any fixed positive number.

The result in this repository addresses what can be guaranteed **without random choices**, not whether it runs faster than an established randomized implementation.

## Read and explore

| Material | Files |
| --- | --- |
| Worked walkthrough | [Read online](docs/WALKTHROUGH.md) |
| Short guide | [PDF](guide/guide.pdf) · [LaTeX](guide/guide.tex) |
| Main paper | [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) |
| Variants and their hypotheses | [PDF](Variants/variants.pdf) · [LaTeX](Variants/variants.tex) |
| Technical companion, Volume I: Main proof | [PDF](paper/technical-proofs.pdf) · [LaTeX](paper/technical-proofs.tex) |
| Technical companion, Volume II: Alternatives and limitations | [PDF](paper/technical-alternatives.pdf) · [LaTeX](paper/technical-alternatives.tex) |
| Analytic dependencies and reproduction | [Analytic dependencies](docs/ASSUMPTIONS.md) · [Reproduction guide](docs/REPRODUCE.md) |
| Computational material | [Code](code/) · [Data](data/) · [Certificates](certificates/) |

The code contains replayable controls and an educational demonstrator. It is not a production implementation of the algorithm that attains the headline bound.

## Lean formalization

**Work in progress.** The first milestone is a kernel-checked theorem for the public algorithm under the explicitly stated witness, marked-affine-solver, and arithmetic-cost hypotheses. The blueprint distinguishes checked proof pieces from drafts, open pieces, and named hypotheses.

[![Lean formalization dependency blueprint](Lean/blueprint.svg)](Lean/BLUEPRINT.md)

[Read the status and dependency index](Lean/BLUEPRINT.md) · [See the Lean code in draft PR #8](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/pull/8)

## What remains open

The faster randomized algorithms above suggest that a worst-case exponent in the range 2–3 may be possible for deterministic factoring. They do not establish that it is attainable without randomness.

Many strategies give useful shortcuts or rule out particular bottlenecks, but none has yielded a better bound for the complete algorithm on every input. See [Strategies tested](docs/STRATEGIES.md) for the major approaches and the gaps that remain.

## Citation and contributors

Algorithm developed by ChatGPT Astra under the direction of Jose Brox.

Cite this project as _A low worst-case exponent for deterministic polynomial factorization over prime fields_. Jose Brox. 2026. [https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields)

Please cite the [OpenAI preprint](https://github.com/openai/math/blob/main/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/Deterministic-Polynomial-Factorization-over-Prime-Fields.pdf) separately when referring to the original construction.

## License

[Creative Commons Attribution 4.0 International](LICENSE) (CC BY 4.0).
