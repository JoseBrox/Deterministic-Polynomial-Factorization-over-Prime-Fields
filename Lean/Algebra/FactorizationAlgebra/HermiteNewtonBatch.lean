module

public import FactorizationAlgebra.InfinityNewtonRootPrefix

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial
open FactorizationAlgebra.CyclicCoverMarks

namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type*} [Field K] {m q : ℕ}

/-- A post-input field ledger. Each dense sum is charged one addition
per term (including its initial addition to zero). Subtractions are
included in additions. Reading or moving data is not a field operation. -/
structure HermitePrefixFieldLedger where
  muls : ℕ
  adds : ℕ
  invs : ℕ

def HermitePrefixFieldLedger.total (c : HermitePrefixFieldLedger) : ℕ :=
  c.muls + c.adds + c.invs

/-- Scalar updates matter in the composite ledger: at each doubled
precision M the root stage adds or subtracts three vectors of length M
in addition to the scheduled, zero-seeded convolution additions. -/
def infinityNewtonScalarSlots (stages : ℕ) : ℕ :=
  ∑ j ∈ Finset.range stages, 2^(j+1)

/-- The one common schedule bills the co-lift followed by root powers.
Root multiplication includes one scalar scaling per new output slot;
the retained powers do not redo the root, and need no field inverse. -/
def hermiteNewtonPrefixLedger (q N : ℕ) : HermitePrefixFieldLedger :=
  let s := infinityNewtonStages N
  let powers := recursiveInfinityPowerTerms q N
  let muls := infinityNewtonDenseTerms q s + powers
  let slots := infinityNewtonScalarSlots s
  ⟨muls, muls + 2*slots, if s = 0 then 0 else 1⟩

/-- Formal closed composite multiplication ledger at exactly N, not at
the rounded Newton precision for the final powers stage. -/
theorem hermiteNewtonPrefixLedger_muls_twice (q N : ℕ) :
    (hermiteNewtonPrefixLedger q N).muls * 2 =
      (∑ j ∈ Finset.range (infinityNewtonStages N),
        ((q+4) * ((2^(j+1)) * (2^(j+1)+1)) + 2 * 2^(j+1))) +
      (q-1) * (N*(N+1)) := by
  dsimp only [hermiteNewtonPrefixLedger]
  rw [Nat.add_mul, infinityNewtonDenseTerms_mul_two, recursiveInfinityPowerTerms_mul_two]

theorem hermiteNewtonPrefixLedger_muls_le (q N : ℕ) :
    (hermiteNewtonPrefixLedger q N).muls ≤ (8*(q+5)+(q-1))*(N*N) := by
  dsimp only [hermiteNewtonPrefixLedger]
  rw [Nat.add_mul]
  exact Nat.add_le_add (infinityNewtonDenseTerms_requested_le q N) (recursiveInfinityPowerTerms_le q N)

theorem infinityNewtonScalarSlots_succ (stages : ℕ) :
    infinityNewtonScalarSlots stages + 2 = 2*2^stages := by
  induction stages with
  | zero => rfl
  | succ j ih =>
    rw [infinityNewtonScalarSlots, Finset.sum_range_succ, ← infinityNewtonScalarSlots,
      add_right_comm, ih, pow_succ]
    ring

theorem hermiteNewtonPrefixLedger_adds_eq (q N : ℕ) :
    (hermiteNewtonPrefixLedger q N).adds + 4 =
      (hermiteNewtonPrefixLedger q N).muls + 4*2^infinityNewtonStages N := by
  dsimp only [hermiteNewtonPrefixLedger]
  have h := congrArg (2*·) (infinityNewtonScalarSlots_succ (infinityNewtonStages N))
  omega

theorem hermiteNewtonPrefixLedger_total_le (q N : ℕ) :
    (hermiteNewtonPrefixLedger q N).total ≤
      2*((8*(q+5)+(q-1))*(N*N)) + 8*N + 1 := by
  by_cases hn : N = 0
  · subst N
    simp [HermitePrefixFieldLedger.total, hermiteNewtonPrefixLedger, infinityNewtonStages,
      infinityNewtonDenseTerms, recursiveInfinityPowerTerms, infinityNewtonScalarSlots]
  have h := hermiteNewtonPrefixLedger_muls_le q N
  have ha := hermiteNewtonPrefixLedger_adds_eq q N
  have hr := infinityNewtonStages_overhead N (Nat.pos_of_ne_zero hn)
  have hi : (hermiteNewtonPrefixLedger q N).invs ≤ 1 := by
    change (if infinityNewtonStages N = 0 then 0 else 1) ≤ 1
    split_ifs <;> omega
  unfold HermitePrefixFieldLedger.total
  omega

/-- No inverse is evaluated if the Newton loop has zero stages.
Otherwise compute the existing authenticated Newton root array. -/
def hermiteNewtonBatchRoot (F : K[X]) (q N : ℕ) : Array K :=
  if infinityNewtonStages N = 0 then
    inftyArray N (fun t => (inftyArrayOne (K := K) 1).getD t 0)
  else infinityNewtonRootAt F q N

theorem hermiteNewtonBatchRoot_eq {F : K[X]} {d : ℕ}
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0) (N : ℕ) :
    hermiteNewtonBatchRoot F q N = buildInfinityRootPrefix q N (reverseCoeffRead F) := by
  rw [← infinityNewtonRootAt_eq_prefix D hq N]
  unfold hermiteNewtonBatchRoot
  split_ifs with h
  · simp only [infinityNewtonRootAt, infinityNewtonRoot, h, buildInfinityNewton]
  · rfl

/-- Preparation result used by the actual callback. The ledger is at
the same computed precision as the two arrays, not a caller budget. -/
structure HermiteNewtonBatchPreparation (K : Type*) where
  precision : ℕ
  powers : Array (Array K)
  fieldLedger : HermitePrefixFieldLedger

def prepareHermiteNewtonBatch [DecidableEq K] {b : ℕ} (F : K[X]) (d : ℕ) (ζ : K)
    (R : Fin b → HermiteInfinityRequest K m q) : HermiteNewtonBatchPreparation K :=
  let N := hermiteBatchPrecision F d ζ R
  let root := hermiteNewtonBatchRoot F q N
  ⟨N, buildRecursiveInfinityPowers N root q, hermiteNewtonPrefixLedger q N⟩

theorem prepareHermiteNewtonBatch_powers_eq [DecidableEq K]
    {F : K[X]} {d b : ℕ} (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0)
    (R : Fin b → HermiteInfinityRequest K m q) :
    let N := hermiteBatchPrecision F d D.zeta R
    (prepareHermiteNewtonBatch F d D.zeta R).powers =
      buildSharedInfinityPowers q N (reverseCoeffRead F) := by
  dsimp only [prepareHermiteNewtonBatch, buildSharedInfinityPowers]
  rw [hermiteNewtonBatchRoot_eq D hq]

/-- One lifted prefix, one recursive power table, and the same matrix
and Gaussian path used by the existing batch. No root construction
takes place in the request callback. -/
def solveHermiteBatchNewton [DecidableEq K] {b : ℕ} (F : K[X]) (d : ℕ) (ζ : K)
    (R : Fin b → HermiteInfinityRequest K m q) :
    (i : Fin b) → Option (CoeffIndex (R i).width → K) :=
  let prep := prepareHermiteNewtonBatch F d ζ R
  fun i => solveHermiteRequestWithPowers F d ζ prep.powers (R i)

theorem solveHermiteBatchNewton_eq [DecidableEq K] {F : K[X]} {d b : ℕ}
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0)
    (R : Fin b → HermiteInfinityRequest K m q) (i : Fin b) :
    solveHermiteBatchNewton F d D.zeta R i =
      solveHermitePrepared F d D.zeta (R i).B (R i).cDegree (R i).width (R i).req := by
  rw [← solveHermitePreparedBatch_eq F d D.zeta R i]
  dsimp only [solveHermiteBatchNewton, solveHermitePreparedBatch]
  rw [prepareHermiteNewtonBatch_powers_eq D hq R]

/-- Explicit receipt at the real shared precision and exact per-request
result equality in a single caller theorem. Finite-chart construction,
jet matrix fill, and the Gaussian backend are outside this receipt. -/
theorem solveHermiteBatchNewton_accounted [DecidableEq K] {F : K[X]} {d b : ℕ}
    (D : SplitKummerInfinityData F q d) (hq : (q : K) ≠ 0)
    (R : Fin b → HermiteInfinityRequest K m q) :
    let prep := prepareHermiteNewtonBatch F d D.zeta R
    let N := hermiteBatchPrecision F d D.zeta R
    prep.precision = N ∧
    prep.fieldLedger.total ≤ 2*((8*(q+5)+(q-1))*(N*N)) + 8*N + 1 ∧
    ∀ i, solveHermiteBatchNewton F d D.zeta R i =
      solveHermitePrepared F d D.zeta (R i).B (R i).cDegree (R i).width (R i).req :=
  ⟨rfl, hermiteNewtonPrefixLedger_total_le q _, solveHermiteBatchNewton_eq D hq R⟩

/-- The dense field-operation schedule for precomputation is no greater than the
sum of preparing the scheduled prefixes separately. The max belongs to
some request if the list is nonempty; an empty batch has no field charge. -/
theorem prepareHermiteNewtonBatch_shared_total_le [DecidableEq K] {b : ℕ}
    (F : K[X]) (d : ℕ) (ζ : K) (R : Fin b → HermiteInfinityRequest K m q) :
    (prepareHermiteNewtonBatch F d ζ R).fieldLedger.total ≤
      ∑ i, (hermiteNewtonPrefixLedger q (hermiteRequestPrecision F d ζ (R i))).total := by
  by_cases h : b = 0
  · subst b
    simp [prepareHermiteNewtonBatch, hermiteBatchPrecision, hermiteNewtonPrefixLedger,
      HermitePrefixFieldLedger.total, infinityNewtonStages, infinityNewtonDenseTerms,
      recursiveInfinityPowerTerms, infinityNewtonScalarSlots]
  · have hb : 0 < b := Nat.pos_of_ne_zero h
    obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin b))
      ⟨⟨0,hb⟩, Finset.mem_univ _⟩ (fun i => hermiteRequestPrecision F d ζ (R i))
    have hN : hermiteBatchPrecision F d ζ R = hermiteRequestPrecision F d ζ (R i) := he
    change (hermiteNewtonPrefixLedger q (hermiteBatchPrecision F d ζ R)).total ≤ _
    rw [hN]
    exact Finset.single_le_sum (f := fun i =>
      (hermiteNewtonPrefixLedger q (hermiteRequestPrecision F d ζ (R i))).total)
      (fun j _ => Nat.zero_le _) hi

end PrimeFieldFactorization.RiemannRoch
