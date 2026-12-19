# Curve geometry: reuse and remaining work

The following declarations are in Axiom Math’s Stacks library at [`d759079eeb1f37f8ae49e7c725b6b6838ac64a9e`](https://github.com/AxiomMath/Stacks/tree/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e). The source contains proofs rather than admitted statements. The upstream project reports only Lean’s standard axioms. This is a source audit, not a local replay or transitive axiom audit.

| Need | Checked source and scope |
| --- | --- |
| Riemann–Roch | [`eulerCharacteristic_eq_curveChernDegreeDet_add`](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Variety/Curve/RiemannRochFull.lean#L143) gives the Euler-characteristic formula for locally free modules on proper schemes of dimension at most one. |
| Large-degree vanishing | [`isZero_cohomologyOverField_one_of_geometricallyIntegral`](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Curves/LargeDegreeVanishingField.lean#L80) gives vanishing of the first cohomology above the usual degree threshold for proper geometrically integral curves over an arbitrary field. |
| Divisor semantics | [Principal Weil divisors](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Divisors/RationalFunctionWeilDivisor.lean#L79) and [addition of effective divisor classes](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Divisors/DivisorPicardClass.lean#L184) provide a mathematical reference model. |
| Point counts | [`abs_natCard_fieldValuedPoints_sub_le`](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/AlgebraicGeometry/Curves/WeilBound/WeilBound.lean#L87) gives the Hasse–Weil bound for proper smooth geometrically irreducible curves. Prefer this narrow endpoint over importing the full Weil development merely for curve point counts. |

For the splitter, the remaining task is to verify the representation and operations on the explicit marked cyclic cover: identify the computed ideal and infinity data with these divisors; prove that the computed finite matrices characterize the required spaces of sections; show that functions and labels retain the intended values at marked points; and account for deterministic construction, sizes, and bit costs. The abstract dimension theorem neither outputs a basis nor certifies the marked affine solver.

Audit the exact dependency closure and toolchain of the selected modules before integrating them. The algebraic core should remain buildable without the geometric dependencies.
