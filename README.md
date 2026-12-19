# Deterministic Polynomial Factorization over Prime Fields

**Complete factorization in $O_\varepsilon((n\cdot\log p)^{27/4+\varepsilon})$ sequential bit operations**, under the hypotheses stated below. Here $n$ is the degree of the input polynomial and $p$ is the field characteristic. The algorithm is deterministic and covers all input degrees and prime characteristics within that scope.

## What the algorithm computes

Given a prime $p$ in binary and a polynomial $f$ over $\mathbb F_p$ as a dense coefficient list, the algorithm returns the leading coefficient, the distinct monic irreducible factors, and their multiplicities. For example, over $\mathbb F_5$ it returns $X-1$ with multiplicity two and $X^2+2$ with multiplicity one for $3(X-1)^2(X^2+2)$. Constants have an empty factor list; the zero polynomial is reported separately.

## Complexity and assumptions

For a nonconstant input ($n\ge 1$), let $L=\log p$. For every fixed $\varepsilon>0$, the worst-case bound in sequential bit operations is

$$
T(n,p) = O_\varepsilon\left(
(nL)^\varepsilon\left[n^{27/4} L + n^{519/92} L^2 + n^3 L^4\right]
\right).
$$

The $n^3L^4$ term accounts for the complete auxiliary setup. Any fixed $0<\varepsilon<1/4$ gives an exponent strictly below seven in $nL$. The theorem is about worst-case bit complexity, not a practical speed comparison.

The proof relies on two analytic results: the extended Riemann hypothesis for Dedekind zeta functions of CM fields and the generalized Riemann hypothesis for Dirichlet L-functions. A CM field (CM stands for complex multiplication) is a totally imaginary quadratic extension of a totally real number field. See [the precise statements used](docs/ASSUMPTIONS.md#analytic-inputs).

The starting point is [OpenAI’s October 4, 2026 preprint](https://github.com/openai/math/blob/main/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/Deterministic-Polynomial-Factorization-over-Prime-Fields.pdf), whose Theorem 1.1 gives an exponent of $10^{12}$. Its proof invokes the uniform Hecke zero-free theorem in its companion paper. This repository lowers the stated exponent to $27/4+\varepsilon$ under the hypotheses above, not under identical analytic inputs.

## How it works

1. **Separate multiplicities and factor degrees.** Derivatives, gcds, and Frobenius arithmetic separate repeated factors and group the irreducible factors by degree.
2. **For small characteristic, collect the coefficient values in one split polynomial.** In an equal-degree block $h$, let $x$ be the class of $X$ modulo $h$, and let $d$ be the common factor degree. The Frobenius-orbit product $\prod_{i=0}^{d-1}(Y-x^{p^i})$ specializes to the corresponding irreducible factor on each component, without naming the factors. Pool the distinct nonleading coefficient values not already enumerated into one squarefree polynomial of degree at most $n$ that splits over $\mathbb F_p$. Solving that root problem, if nonempty, supplies the remaining coefficient values; gcds recover the original factors.
3. **For large characteristic, use the Frobenius-fixed algebra.** Its elements have scalar values on the unknown factors. A choice with distinct values gives a split polynomial whose roots distinguish those factors. The [splitting routine](paper/main.pdf) represents the roots together in a quotient algebra rather than listing them. In difficult cases, it builds an auxiliary curve whose marked points correspond to the roots. A solver works with polynomial equations while keeping track of those points. Norm and divisor computations then distinguish some of the roots, and the algorithm converts that distinction into a factor over the original field and checks it.

Start with the [worked walkthrough](docs/WALKTHROUGH.md), or read the [short guide](guide/guide.pdf) for more of the algebra. The [main paper](paper/main.pdf) gives the proofs and accounts for the work in each branch.

## How this compares with other factoring algorithms

All rows concern complete factorization of a dense degree-$n$ polynomial over a supplied prime field. As above, $L=\log p$. A **field operation** is an operation on residues modulo $p$; a **bit operation** is finer-grained. The two counts should not be read as if they were the same unit. The notation $\widetilde O$ suppresses logarithmic factors.

### Deterministic: worst-case bounds

| Algorithm | Guarantee and cost | How it splits the polynomial |
| --- | --- | --- |
| [von zur Gathen–Shoup (1992), §9](https://www.shoup.net/papers/frobenius.pdf#page=26) | Unconditional. $\widetilde O(n^2+n^{3/2}\sqrt p)$ field operations over $\mathbb F_p$. | Speeds up the Frobenius computations and the deterministic search that separates factors. The search cost still depends on $\sqrt p$, which is exponential in the bit length of $p$. |
| [Evdokimov (1994)](https://link.springer.com/chapter/10.1007/3-540-58691-1_58) | Under GRH. $2^{O((\log n)^2)}L^{O(1)}$ time. | Separates factors by working with algebras that represent tuples of roots. The bound is polynomial in $L$, but quasipolynomial in $n$. |
| [OpenAI (2026), Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/Deterministic-Polynomial-Factorization-over-Prime-Fields.pdf) | Polynomial bit complexity in the binary input size. The preprint displays exponent $10^{12}$ and uses its companion Hecke zero-free result, not GRH. | Reduces factoring to finding roots of a split polynomial. Relations on its roots and computations on cyclic covers supply deterministic splits where simpler tests do not. |
| **This repository** | $O_\varepsilon((n\cdot\log p)^{27/4+\varepsilon})$ sequential bit operations under the [stated inputs](docs/ASSUMPTIONS.md). | Retains the geometric reduction. It sharpens the estimates for the norm computations, the recursion, and the construction of auxiliary fields and subgroup generators. |

The two classical rows give useful reference points for different regimes, not a single fastest method for every $(n,p)$. The gain over the OpenAI theorem is a smaller proved exponent under the inputs stated here. It is not a comparison under identical analytic assumptions or a measured speedup.

### Randomized: expected running times

These are **Las Vegas** algorithms. A successful split is exact; randomness affects how long it takes to find one, not whether the output is correct. Neither method needs GRH. The bounds below are for classical implementations with fast polynomial arithmetic, as given in [Shoup, §2](https://shoup.net/papers/lille.pdf#page=2).

| Algorithm | Expected field operations | Where the randomness enters |
| --- | --- | --- |
| [Randomized Berlekamp](https://doi.org/10.1090/S0025-5718-1970-0276200-X) | $\widetilde O(n^\omega+nL)$, with $\omega=3$ for ordinary Gaussian elimination. | Solve a linear system to find polynomials fixed by Frobenius modulo the input. Their scalar values on the irreducible factors can be compared using randomly chosen elements of that space. |
| [Cantor–Zassenhaus](https://doi.org/10.1090/S0025-5718-1981-0606517-5) | $\widetilde O(n^2L)$ for the classical algorithm. | First group the factors by degree using Frobenius and gcds. Then randomly choose elements in each equal-degree quotient algebra and use exponentiation or a trace to split the group. |

These are not the fastest bounds for modern randomized implementations. For example, [Kedlaya–Umans, Theorem 8.6](https://users.cms.caltech.edu/~umans/papers/KU08-final.pdf) uses fast modular composition to obtain the expected **bit** bound

$$
O\left(\left(n^{3/2+o(1)} + n^{1+o(1)}L\right)L^{1+o(1)}\right).
$$

The result in this repository addresses what can be guaranteed **without random choices**, not whether it runs faster than an established randomized implementation.

## Read and explore

| Material | Files |
| --- | --- |
| Main paper | [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) |
| Technical companion, Volume I: Main proof | [PDF](paper/technical-proofs.pdf) · [LaTeX](paper/technical-proofs.tex) |
| Technical companion, Volume II: Alternatives and limitations | [PDF](paper/technical-alternatives.pdf) · [LaTeX](paper/technical-alternatives.tex) |
| Worked walkthrough | [Read online](docs/WALKTHROUGH.md) |
| Short guide | [PDF](guide/guide.pdf) · [LaTeX](guide/guide.tex) |
| Variants and their hypotheses | [PDF](Variants/variants.pdf) · [LaTeX](Variants/variants.tex) |
| Computational material | [Code](code/) · [Data](data/) · [Certificates](certificates/) |
| Assumptions and reproduction | [Assumptions](docs/ASSUMPTIONS.md) · [Reproduction guide](docs/REPRODUCE.md) |

The code contains replayable controls and an educational demonstrator. It is not a production implementation of the algorithm that attains the headline bound.

## What remains open

Many strategies give useful shortcuts or rule out particular bottlenecks, but none has yielded a better bound for the complete algorithm on every input. See [Strategies tested](docs/STRATEGIES.md) for the major approaches and the gaps that remain.

## Credit and citation

Algorithm devised by ChatGPT Astra under Jose Brox lead.

To cite this project, use [CITATION.cff](CITATION.cff). Please cite the [OpenAI preprint](https://github.com/openai/math/blob/main/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/Deterministic-Polynomial-Factorization-over-Prime-Fields.pdf) separately when referring to the original construction.

## License

[Creative Commons Attribution 4.0 International](LICENSE) (CC BY 4.0).
