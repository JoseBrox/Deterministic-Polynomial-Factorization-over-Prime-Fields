# What the factoring theorem uses

The main theorem concerns **complete deterministic factorization** of a dense polynomial over a prime field. The prime is supplied in binary. The algorithm returns the leading coefficient, all distinct monic irreducible factors and their multiplicities. It does not merely test irreducibility or split a polynomial already known to have linear factors. Constants have an empty factor list; zero is handled separately.

## Analytic inputs

- **CM Dedekind ERH.** The setup uses nonvanishing of the pole-removed Dedekind zeta function `(s−1)ζ_K(s)` for `Re(s)>1/2` on the CM fields arising in the norm-one construction. See the [Axiom Math report, CM theorem](https://github.com/AxiomMath/erh-preprint/blob/529cccf451fbbf53b29e4b93b6ef904cb2327567/sections/introduction.tex) and its [Lean source](https://github.com/AxiomMath/erh-totally-real/tree/c578e9b1b80b7d649bde82eb8f0ff02d176ae301). This is not a use of arbitrary Hecke GRH or Dedekind ERH for every number field.
- **Rational Dirichlet GRH.** The setup uses the right-half-plane nonvanishing for Dirichlet L-functions, including the small-prime witness estimates derived from it. See [Alpöge's announcement and proof pointer](https://alpo.ge/remark.pdf). The factoring proof uses the stated analytical endpoints; it does not reprove them.

## Algorithmic inputs

The proof retains the source geometric construction and the marked affine solver with its input conditions, bounded output, descent and exact verification. It uses fixed-depth polynomial arithmetic and the all-field matrix interface at limiting upper exponent 9/4, specialized to the represented coefficient fields. See the [main paper](../paper/main.pdf), its primary-setup section and technical companion; compare the [original prime-field factoring reduction](https://github.com/openai/math/tree/main/preprints/Deterministic-Polynomial-Factorization-over-Prime-Fields-October-4-2026) and [all-field matrix upper-bound exposition](https://arxiv.org/abs/2611.09716). No matrix lower bound is used.

## How to read the exponent

For degree $n\ge 1$, let $L=\lceil\log_2 p\rceil$ and $B=20+(n+1)(L+1)$. For every fixed $\varepsilon>0$, the theorem bounds sequential bit operations by

$$
O_\varepsilon\left(
B^\varepsilon\left[n^{27/4} L + n^{519/92} L^2 + n^3 L^4\right]
\right).
$$

Choosing $0<\varepsilon<1/4$ gives a strict seventh-power bound in $B$. This is a uniform upper bound across prime fields under the stated inputs, not an optimality claim, a speed benchmark, or an end-to-end Lean verification. A separate two-row result uses Dedekind ERH for the required pure fields; it does not change the main theorem's assumptions or the worst-case exponent.
