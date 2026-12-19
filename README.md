# Deterministic Polynomial Factorization over Prime Fields

**Complete factorization in $O_\varepsilon(B^{27/4+\varepsilon})$ sequential bit operations**, under the hypotheses stated below. The algorithm is deterministic and covers all input degrees and prime characteristics within that scope.

## What the algorithm computes

Given a prime $p$ in binary and a polynomial $f$ over $\mathbb F_p$ as a dense coefficient list, the algorithm returns the leading coefficient, the distinct monic irreducible factors, and their multiplicities. For example, over $\mathbb F_5$ it returns $X-1$ with multiplicity two and $X^2+2$ with multiplicity one for $3(X-1)^2(X^2+2)$. Constants have an empty factor list; the zero polynomial is reported separately.

## Complexity and assumptions

Let $n=\deg f$, $L=\lceil\log_2 p\rceil$, and $B=20+(n+1)(L+1)$ for a nonconstant input ($n\ge 1$). For every fixed $\varepsilon>0$, the refined worst-case bound is

$$
T(n,p) = O_\varepsilon\left(
B^\varepsilon\left[n^{27/4} L + n^{519/92} L^2 + n^3 L^4\right]
\right).
$$

The formula keeps the degree and field bit length separate. The $n^3L^4$ term accounts for the complete auxiliary setup; it does not make the entire algorithm cubic. Each fixed $0<\varepsilon<1/4$ gives a bound strictly below the seventh power of $B$.

This is a theorem under stated hypotheses, not an unconditional bound. It uses the stated CM Dedekind ERH and rational Dirichlet GRH inputs, together with the geometric construction, marked affine solver, descent and verified-output conditions, and arithmetic interfaces specified in the [main paper](paper/main.pdf). The refined bound uses the same hypotheses as the $27/4+\varepsilon$ headline. The theorem is about worst-case bit complexity, not a practical speed comparison.

The starting point is [OpenAI’s October 4, 2026 preprint](https://github.com/openai/math/blob/main/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026/Deterministic-Polynomial-Factorization-over-Prime-Fields.pdf), whose Theorem 1.1 gives an exponent of $10^{12}$. Its proof invokes the uniform Hecke zero-free theorem in its companion paper. This repository lowers the stated exponent to $27/4+\varepsilon$ under the hypotheses above, not under identical analytic inputs.

## How it works

1. **Separate multiplicities and factor degrees.** Derivatives, gcds, and Frobenius arithmetic separate repeated factors and group the irreducible factors by degree.
2. **For small characteristic, collect the coefficient values in one split polynomial.** In an equal-degree block $h$, let $x$ be the class of $X$ modulo $h$, and let $d$ be the common factor degree. The Frobenius-orbit product $\prod_{i=0}^{d-1}(Y-x^{p^i})$ specializes to the corresponding irreducible factor on each component, without naming the factors. Pool the distinct nonleading coefficient values not already enumerated into one squarefree polynomial of degree at most $n$ that splits over $\mathbb F_p$. Solving that root problem, if nonempty, supplies the remaining coefficient values; gcds recover the original factors.
3. **For large characteristic, use the Frobenius-fixed algebra.** Its elements have scalar values on the unknown factors. A choice with distinct values gives a split polynomial whose roots distinguish those factors. The [splitting routine](paper/main.pdf) represents the roots together in a quotient algebra rather than listing them. In difficult cases, auxiliary norm and divisor computations yield a function with different values on some roots. The algorithm uses these differences to split the polynomial.

Start with the [worked walkthrough](docs/WALKTHROUGH.md), or read the [short guide](guide/guide.pdf) for more of the algebra. The [main paper](paper/main.pdf) gives the proofs and accounts for the work in each branch.

## Read and explore

| Material | Files |
| --- | --- |
| Main paper | [PDF](paper/main.pdf) · [LaTeX](paper/main.tex) |
| Technical proofs | [PDF](paper/technical-proofs.pdf) · [LaTeX](paper/technical-proofs.tex) |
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
