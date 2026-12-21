# Lean proof obligations

**Current status: 71/88 scoped obligations checked; 11/20 full [blueprint pieces](BLUEPRINT.md) closed.**

This is a fixed checklist for the conditional theorem, not a forecast of the number of named Lean lemmas. One obligation can take one lemma or many, and several obligations can share a lemma. A check mark means that the stated subclaim is kernel-checked at its linked source or at [the baseline source revision](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/commit/959fc27a256c4197521f8b202074b3631831be11), including its stated inputs; it is not an implicit proof of remaining inputs. A1/A2/A3 remain named hypotheses, not entries counted as completed. Dense execution and bit costs are tracked separately from semantic correctness. The two build-and-audit scripts at the baseline report 586 declarations; declarations and audit counts are not used in this denominator.

Keep IDs stable and attach a checked source when closing an item. Explain any split, merge or addition before changing the denominator. This count is not a percentage of effort or a time estimate.

| Blueprint | Area | Checked / tracked |
| --- | --- | --- |
| P01 | Coefficient-pool bookkeeping | 3/3 |
| P02 | Cost inequalities | 3/3 |
| P03 | Bounded scan | 3/3 |
| P04 | Split quotient | 3/3 |
| P05 | Squarefree decomposition | 3/3 |
| P06 | Distinct-degree decomposition | 3/3 |
| P07 | Frobenius and scalars | 3/3 |
| P08 | Trace and the value polynomial | 3/3 |
| P09 | Gcd recovery | 3/3 |
| P10 | Small-characteristic branch | 3/3 |
| P11 | Split-quotient execution | 8/8 |
| P12 | Marked cover and input construction | 6/7 |
| P13 | Marked solver and labels | 6/8 |
| P14 | Forced separation and split | 5/5 |
| P15 | Prime-field descent | 2/4 |
| P16 | Auxiliary witnesses | 6/10 |
| P17 | Output and termination | 4/4 |
| P18 | Sequential bit model | 3/6 |
| P19 | Public uniform cost bound | 1/4 |
| P20 | Conditional theorem | 0/2 |
| **Total** | | **71/88** |

## Checklist

### P01: Coefficient-pool bookkeeping

- [x] P01.01 Coefficients of a block occur in the supplied pools.
- [x] P01.02 Pool cardinality respects the finite family bound.
- [x] P01.03 A distinguishing signature separates components under coverage.

### P02: Cost inequalities

- [x] P02.01 Exact integer-scaled exponents and rounding.
- [x] P02.02 Bounds for combining budget terms.
- [x] P02.03 Geometric-chain accounting.

### P03: Bounded scan

- [x] P03.01 Found witness satisfies the supplied predicate.
- [x] P03.02 First witness and exact count within the inclusive scan.
- [x] P03.03 No-hit result and bound when the scan is exhausted.

### P04: Split quotient

- [x] P04.01 Identify an authentic split squarefree quotient with evaluation coordinates.
- [x] P04.02 Transport the quotient operations to component evaluations.
- [x] P04.03 Use the correspondence proof-side without taking roots as executable input.

### P05: Squarefree decomposition

- [x] P05.01 Derivative-zero p-th-root recovery and strict degree decrease.
- [x] P05.02 Squarefree inner decomposition with multiplicity bookkeeping.
- [x] P05.03 Outer reconstruction from pairwise coprime powered factors.

### P06: Distinct-degree decomposition

- [x] P06.01 Frobenius criterion selects exactly the wanted irreducible degrees.
- [x] P06.02 Bounded loop returns ordered equal-degree blocks and reconstructs input.
- [x] P06.03 Repeated modular powering satisfies the polynomial-level remainder contract.

### P07: Frobenius and scalars

- [x] P07.01 Orbit polynomial specializes to each actual component.
- [x] P07.02 Frobenius-fixed coefficients are native scalars.
- [x] P07.03 Proof-side transport agrees with actual quotient evaluations.

### P08: Trace and the value polynomial

- [x] P08.01 Trace/interpolation identity in the actual components.
- [x] P08.02 Weighted moments over disjoint components under their evaluation contract.
- [x] P08.03 Guarded Newton reconstruction, including repeated labels.

### P09: Gcd recovery

- [x] P09.01 Correct representative isolates the desired component.
- [x] P09.02 The normalized gcd is an actual monic factor of the input.
- [x] P09.03 Complete coefficient pools recover the intended irreducible labels.

### P10: Small-characteristic branch

- [x] P10.01 Direct enumeration branch.
- [x] P10.02 Guarded pooling combines the non-enumerated slots into one root problem.
- [x] P10.03 Given the certified root routine, routing and native recovery return exactly the factors.

### P11: Split-quotient execution

- [x] P11.01 Componentwise arithmetic for supplied straight-line programs.
- [x] P11.02 Zero/unit/mixed tests and guarded inverses for supplied control trees.
- [x] P11.03 Construct the actual native Frobenius-minus-identity operator from polynomial coefficients.
- [x] P11.04 Emit a full native right-kernel basis on all positive matrix dimensions.
- [x] P11.05 Precompute and use moment tables from the same authenticated basis.
- [x] P11.06 Prove executable Faddeev–LeVerrier on actual represented moment matrices.
- [x] P11.07 First-pass caller and exact ordered native gcd recovery, given the named charpoly and complete solver ports.
- [x] P11.08 Use the checked Faddeev implementation on every actual candidate matrix, eliminating the wide charpoly port.

### P12: Marked cover and input construction

- [x] P12.01 Simple-root irreducibility and cyclic Galois function field of the actual affine chart.
- [x] P12.02 Actual affine/mark deck action and local parameter at a simple branch.
- [x] P12.03 Exact signed local orders and leading residues for authenticated cyclic rows.
- [x] P12.04 Normalized Hensel infinity series and distinct leading sheets.
- [x] P12.05 Executable nested quotient guard on bounded numeric rows.
- [x] P12.06 Embed the actual function field into Laurent series at each named infinity sheet and prove the exact order shift. This does not classify places or identify their abstract completions.
- [ ] P12.07 Construct and authenticate the finite and infinity divisor data and marks required by the solver inputs.

### P13: Marked solver and labels

- [x] P13.01 Finite/infinity jet meet reconstitutes a section under the supplied authenticated data and width conditions.
- [x] P13.02 Derive multiplier widths and the infinity numerator bound under authenticated chart/pole hypotheses.
- [x] P13.03 Correct principal function recovered by the signed circuit from authenticated reduction outputs.
- [x] P13.04 Read and check the phase/valuation label from authentic represented rows.
- [x] P13.05 Common scalar/Hilbert–90 and finite-place norm conclusion under the explicit upstairs divisor coefficient identity.
- [ ] P13.06 Produce and authenticate the actual finite Hermite columns and complete local-jet inputs.
- [ ] P13.07 Obtain the approached solution and reduction corrections from the named solver on the actual inputs, not an arbitrary valid certificate.
- [x] P13.08 Bind the actual retained principal function, correct norm root and valuation masks to every original mark. [The checked quotient caller](Algebra/FactorizationAlgebra/RetainedQuotientS2.lean), theorem `callFactorFreeQuotientScalar_selected_labels`, constructs the masks from the actual selected dense basis without a root list and binds all root specializations to the same returned correction and scalar norm root, or preserves a proper early split. This binding uses authenticated prepared levels, a successful selection, the correct field cardinality, and the certified scalar-root interface. It does not construct those inputs, perform native descent, or prove a bit tariff.

### P14: Forced separation and split

- [x] P14.01 Invariant finite divisor arrays decompose into integral pullback plus the correct branch residues.
- [x] P14.02 Last-success maximality plus the exact degree-corrected pullback identity forces nonconstant original labels.
- [x] P14.03 Distinct authenticated labels yield a proper native factor.
- [x] P14.04 Transfer actual cover divisors to the orbit, degree and divisor-class identities needed for separation. [Invariant pullback](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/a3f163efe73a1e55391b1cea27ca48e75b4beeea/Lean/Algebra/FactorizationAlgebra/RetainedInvariantPullback.lean) gives the actual decomposition and explicit base rational function; [the uniform-label argument](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/a3f163efe73a1e55391b1cea27ca48e75b4beeea/Lean/Algebra/FactorizationAlgebra/RetainedUniformLabel.lean) gives the needed principal-plus-infinity representative directly, without a general Picard-group presentation.
- [x] P14.05 Verify the actual prepared last-success search and its exact selected certificate. [The prepared caller](https://github.com/JoseBrox/Deterministic-Polynomial-Factorization-over-Prime-Fields/blob/a3f163efe73a1e55391b1cea27ca48e75b4beeea/Lean/Algebra/FactorizationAlgebra/RetainedUniformLabel.lean) uses the returned vector, rows, and scalar, and rules out the successor or terminal case under the supplied P13 inputs and a successful run. Existence of an initial successful test and construction of its inputs are not discharged here.

### P15: Prime-field descent

- [x] P15.01 An actual Frobenius-fixed monic factor descends, including its exact quotient.
- [x] P15.02 Boolean diagonal masks on the original split roots produce the selected proper native gcd.
- [ ] P15.03 Bind the solver-produced mask to the same original, unpadded chart in every required driver branch.
- [ ] P15.04 Compose the actual descent and factor verifications with the complete public solver output.

### P16: Auxiliary witnesses

- [x] P16.01 Binary rational nonsquare probe and bounded scan.
- [x] P16.02 Odd scalar nonresidue probe and bounded scan where e=1.
- [x] P16.03 Shared rational CM prime predicate, conductor guards and exact metering under operation tariffs.
- [x] P16.04 Authenticated cyclotomic degree/order and valuation-one generator.
- [x] P16.05 Quadratic symbol-power check and executable denominator-unit guard.
- [ ] P16.06 State and use uniform integer cutoffs separately for rational GRH and CM ERH witnesses.
- [ ] P16.07 Construct/authenticate the cyclotomic input and exact valuation dispatch, including the remaining higher-valuation route.
- [ ] P16.08 Choose and retain the authentic CM prime/ideal sites and prepare each fixed beta with its actual reductions.
- [x] P16.09 Verify the calibration and affine-conductor controller and its candidate record production. The [bounded reference controller](Algebra/FactorizationAlgebra/ConductorBetaFirst.lean) constructs the actual affine base and basis words, excludes their norm supports, and proves soundness and conditional completion for the same returned calibrated sites and fresh separator. Analytic witness existence and bit costs remain separate.
- [ ] P16.10 Connect the represented arithmetic and selected-prime finishing to the required sequential bit tariff.

### P17: Output and termination

- [x] P17.01 General exact recursion with degree-decreasing certified splits.
- [x] P17.02 Unique output and multiplicities, with zero and constants handled separately.
- [x] P17.03 Compose squarefree/distinct-degree and conditional equal-degree driver with reconstruction.
- [x] P17.04 Connect the public branches to the certified driver without an extra branch selector, conditional on the explicit balanced all-roots and primary-readiness inputs. P17 remains open as a full blueprint piece: the P15 dependency and the realization of these inputs are not discharged.

### P18: Sequential bit model

- [x] P18.01 Compose explicitly charged deterministic tape stages with the checked overhead.
- [x] P18.02 Concrete flag scan and binary index recovery on the same tape.
- [x] P18.03 Verify reference bounded quotient multiplication and exact acceptance predicates at the mathematical representation interface.
- [ ] P18.04 Specify and verify actual encoded input/output, loading and conversions.
- [ ] P18.05 Provide effective dense arithmetic and geometric primitive implementations under the allowed interfaces.
- [ ] P18.06 Lower and connect actual factoring stages on one fixed machine and prove the whole cost accounting.

### P19: Public uniform cost bound

- [x] P19.01 Exact arithmetic composition for three rows and charged-tape overhead.
- [ ] P19.02 Charge shared and per-input setup with the proved uniform bounds.
- [ ] P19.03 Charge the complete small and large characteristic branch implementations separately.
- [ ] P19.04 Apply all guards and assemble the three-row bound for the actual public driver.

### P20: Conditional theorem

- [ ] P20.01 Export the actual public factoring output theorem under exactly A1/A2/A3.
- [ ] P20.02 Join the uniform sequential cost guarantee and audit the final theorem’s dependencies.
