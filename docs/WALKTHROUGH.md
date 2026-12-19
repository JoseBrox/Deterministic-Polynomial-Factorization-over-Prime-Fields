# Factoring over a prime field: a worked walkthrough

A polynomial can tell us something about **each** of its irreducible factors before we know **any** of them. This walkthrough calls a scalar value associated with a factor a **label**. The algorithm finds these values first, then uses greatest common divisors (gcds) to recover the factors themselves. A value can be shared by several factors; when that happens, use more than one coefficient to distinguish them.

## Start with an example

Work modulo 5 and take h = X<sup>4</sup> + 1. Suppose the degree-grouping step has told us that <i>h</i> is a product of two distinct irreducible quadratics, without telling us what they are.

Calculate with x = X mod h, so x<sup>4</sup> = −1. The Frobenius map raises a field element to the fifth power. Here x<sup>5</sup> = −x, so the polynomial of its two conjugates is

<p align="center">
(Y − x)(Y − x<sup>5</sup>) = Y<sup>2</sup> − x<sup>2</sup>.
</p>

On either hidden quadratic factor, this is that factor written in <i>Y</i>. Its coefficient of <i>Y</i> is zero on both factors, so it tells us nothing. But its constant coefficient, −x<sup>2</sup>, satisfies (−x<sup>2</sup>)<sup>2</sup> = −1. Over 𝔽<sub>5</sub> the only possibilities are 2 and 3. Test them without guessing which factor is which:

| Label <i>a</i> | Where −x<sup>2</sup> = a | Factor recovered |
| --- | --- | --- |
| 2 | gcd(h, −X<sup>2</sup> − 2) | X<sup>2</sup> + 2 |
| 3 | gcd(h, −X<sup>2</sup> − 3) | X<sup>2</sup> + 3 |

The gcds are taken monic, meaning with leading coefficient 1. The roots 2 and 3 belong to the **label polynomial**, not to <i>h</i>. In fact, <i>h</i> has no root in 𝔽<sub>5</sub>. That distinction is what makes the method useful for more than finding linear factors.

## From the example to the complete algorithm

The input is a supplied prime <i>p</i> and a dense list of coefficients, including zeros. The output is the leading coefficient, all distinct monic irreducible factors, and their multiplicities. Zero is reported separately; a nonzero constant has no factors to list.

1. **Separate multiplicities.** The derivative and gcds separate the square-free pieces. If the derivative vanishes, take the actual <i>p</i>th root of the polynomial and carry the multiplicities back. For example, (X + 1)<sup>4</sup> over 𝔽<sub>2</sub> must return one factor with multiplicity four.
2. **Build labels.** In the small-characteristic branch, first group the pieces by irreducible degree. As in the example, use the values of the Frobenius-orbit polynomial’s coefficients as labels. One coefficient need not suffice, but two distinct monic factors cannot have the same *whole* coefficient list. Pool the scalar values that need searching into one split polynomial. In the large-characteristic branch, construct an element of the Frobenius-fixed algebra that takes a different scalar value on every factor in the piece.
3. **Find the labels.** Use the pooled scalar search in the small-characteristic branch and the retained deterministic splitter in the large-characteristic branch. These are different routes to the same kind of information: the explicit field values that distinguish the factors.
4. **Recover and check the factors.** Take gcds as in the example. If a single coefficient only partially separates a block, refine it using the remaining coefficients. Restore the multiplicities and check the output.

Here is the complete algorithm at that level. Each named step refers to a procedure in the proof, not an oracle.

```text
factor(p, f):
    if f is zero: return ZERO
    c = leading coefficient of f
    if f is constant: return (c, [])

    pieces = square-free decomposition of f/c, with multiplicities

    if p <= C B^4:                      # the proved cutoff
        group the pieces by irreducible degree
        pool the coefficient labels that still need searching
        find their values and refine the pieces by gcds
    else:
        share a cache of auxiliary field data across all pieces
        for each piece:
            construct a separating element and its split polynomial
            find the roots of that label polynomial
            recover each original factor by a gcd

    restore multiplicities, verify the output, and return (c, factors)
```

Here <i>B</i> is the exact padded size defined in the [main paper](../paper/main.pdf), and <i>C</i> is the fixed constant from the proof. The cutoff is a **proof condition**, not a recommendation for switching between implementations on a real machine.

## Why finding one root can be enough

Knowing a label polynomial splits over 𝔽<sub>p</sub> does not tell us its roots. The large-characteristic algorithm gives every pair of hidden roots a direction. The result is a *tournament*: for each pair, exactly one root points to the other. The algorithm represents this relation by arithmetic in quotient algebras. It does not first list the roots or draw the graph.

- **If the outgoing counts differ, use the difference.** A threshold between two counts separates a proper group of roots, which the algorithm recovers by a gcd. Recurse on the resulting factors.
- **If the counts all agree, find one root.** In a regular tournament on <i>M</i> roots, each root points to exactly (M − 1)/2 others. Once a root is known, its outgoing and incoming neighbors give two equal-size factors of the remaining polynomial. Recurse on those two factors.

There are two different kinds of balance here. During the search for **one** root, an auxiliary procedure may return an uneven split. The search follows only a smaller factor. After that root is found, the regular tournament gives a **balanced** split of the remaining roots in the original call. The proof does not need the expensive procedure itself to return balanced factors.

## What the walkthrough leaves inside the proof

The hard cases of the one-root search use the retained geometric construction. The calculation can move to an auxiliary representation, but it must bring back a verified split or separation in the *original* problem. Merely finding structure in the auxiliary representation is not enough. The auxiliary fields and their generators are built and checked as needed; the analysis does not treat them as free.

If you want the exact one-root cases, the normalized thresholds, and the rules for constructing auxiliary data, read the [technical proofs](../paper/technical-proofs.pdf). The [main paper](../paper/main.pdf) explains how the recursion and the auxiliary computations enter the bound.

## What the bound says

For degree n ≥ 1, put L = log p. For every fixed ε &gt; 0, the worst-case bound in sequential bit operations is

<p align="center">
O<sub>ε</sub>((nL)<sup>ε</sup> (n<sup>27/4</sup>L + n<sup>519/92</sup>L<sup>2</sup> + n<sup>3</sup>L<sup>4</sup>)).
</p>

The first two terms are the retained arithmetic costs. The last is the shared auxiliary setup and also covers the small-characteristic branch. The first term determines the headline exponent 27/4 + ε; the cheaper setup does not change it.

The theorem uses the same stated analytic and algorithmic inputs, including CM Dedekind ERH, rational Dirichlet GRH, and the retained geometric and arithmetic procedures. See the [assumptions](ASSUMPTIONS.md) and [main paper](../paper/main.pdf) for the full conditions. The bound is worst-case, not a practical timing result, and it does not claim the endpoint O((nL)<sup>27/4</sup>).
