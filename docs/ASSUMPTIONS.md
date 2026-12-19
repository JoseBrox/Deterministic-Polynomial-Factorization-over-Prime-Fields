# What the factoring theorem uses

The main theorem concerns **complete deterministic factorization** of a dense polynomial over a prime field. The prime is supplied in binary. The algorithm returns the leading coefficient, all distinct monic irreducible factors and their multiplicities. It does not merely test irreducibility or split a polynomial already known to have linear factors. Constants have an empty factor list; zero is handled separately.

<a name="analytic-inputs"></a>

## Analytic results used

- **CM Dedekind ERH.** The setup uses nonvanishing of the pole-removed Dedekind zeta function `(s−1)ζ_K(s)` for `Re(s)>1/2` on the CM fields arising in the norm-one construction. See the [Axiom Math report, CM theorem](https://github.com/AxiomMath/erh-preprint/blob/529cccf451fbbf53b29e4b93b6ef904cb2327567/sections/introduction.tex) and its [Lean source](https://github.com/AxiomMath/erh-totally-real/tree/c578e9b1b80b7d649bde82eb8f0ff02d176ae301). This is not a use of arbitrary Hecke GRH or Dedekind ERH for every number field.
- **Rational Dirichlet GRH.** The setup uses the right-half-plane nonvanishing for Dirichlet L-functions, including the small-prime witness estimates derived from it. See [Alpöge's announcement and proof pointer](https://alpo.ge/remark.pdf). The factoring proof uses the stated analytical endpoints; it does not reprove them.

## Algorithm steps and cited results

The geometric construction and the marked affine solver are parts of the algorithm, not additional conjectures or data supplied by the caller. The [main paper](../paper/main.pdf) and [technical companion](../paper/technical-proofs.pdf) explain where the algorithm uses these procedures and how it prepares the data they need. The algorithm also returns to the original field and checks its output. The cost analysis uses results on polynomial arithmetic and the [all-field upper bound of 9/4 for the matrix multiplication exponent](https://arxiv.org/abs/2611.09716). It does not use a matrix multiplication lower bound.

## How to read the exponent

For degree n ≥ 1, let L = log p. For every fixed ε &gt; 0, the theorem bounds sequential bit operations by

<p align="center">
O<sub>ε</sub>((nL)<sup>ε</sup> (n<sup>27/4</sup>L + n<sup>519/92</sup>L<sup>2</sup> + n<sup>3</sup>L<sup>4</sup>)).
</p>

Choosing 0 &lt; ε &lt; 1/4 gives a strict seventh-power bound in <i>nL</i>. This is a uniform upper bound across prime fields under the stated hypotheses, not an optimality claim, a speed benchmark, or an end-to-end Lean verification. A separate two-row result uses Dedekind ERH for the required pure fields; it does not change the main theorem's assumptions or the worst-case exponent.
