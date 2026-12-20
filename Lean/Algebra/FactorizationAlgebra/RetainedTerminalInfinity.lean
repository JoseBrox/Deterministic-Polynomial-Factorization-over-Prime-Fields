module

public import FactorizationAlgebra.PrincipalNormDegree
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

open scoped Polynomial BigOperators Nat
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

section Sheets

variable (q : ℕ) [NeZero q]

/-- Coefficients at the named infinity places, in the same orientation
as the actual divisor deck pullback. -/
def terminalSheetShift (v : Fin q → ℤ) : Fin q → ℤ := fun i => v ((finRotate q).symm i)

private def sheetSum : (Fin q → ℤ) →+ ℤ where
  toFun v := ∑ i, v i
  map_zero' := by simp
  map_add' v w := Finset.sum_add_distrib

/-- The first moment modulo q. On degree-zero infinity coefficients
it is unchanged under a cyclic shift and kills every lambda image. -/
def terminalSheetMoment : (Fin q → ℤ) →+ ZMod q where
  toFun v := ∑ i, (i.val : ZMod q) * (v i : ZMod q)
  map_zero' := by simp
  map_add' v w := by simp only [Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]

private theorem sheetSum_shift (v : Fin q → ℤ) :
    sheetSum q (terminalSheetShift q v) = sheetSum q v := by
  change (∑ i, v ((finRotate q).symm i)) = ∑ i, v i
  exact (Fintype.sum_equiv (finRotate q) _ _ fun i => by simp).symm

private theorem terminalSheetMoment_shift (v : Fin q → ℤ) :
    terminalSheetMoment q (terminalSheetShift q v) =
      terminalSheetMoment q v + (sheetSum q v : ZMod q) := by
  change (∑ i, (i.val : ZMod q) * (v ((finRotate q).symm i) : ZMod q)) =
    (∑ i, (i.val : ZMod q) * (v i : ZMod q)) + (∑ i, v i : ℤ)
  have hw (i : Fin q) : ((finRotate q i).val : ZMod q) = (i.val : ZMod q) + 1 := by
    rw [finRotate_apply]
    change (((i.val + (1 : Fin q).val) % q : ℕ) : ZMod q) = _
    rw [ZMod.natCast_mod, Nat.cast_add, Fin.val_one', ZMod.natCast_mod, Nat.cast_one]
  calc
    _ = ∑ i : Fin q, ((finRotate q i).val : ZMod q) * (v i : ZMod q) := by
      exact (Fintype.sum_equiv (finRotate q) _ _ fun i => by simp).symm
    _ = _ := by simp only [hw,add_mul,one_mul,Finset.sum_add_distrib,Int.cast_sum]

omit [NeZero q] in
/-- S_j v computed in the order v + σ(S_(j−1) v). -/
def terminalSheetPrefix : ℕ → (Fin q → ℤ) → (Fin q → ℤ)
  | 0,_ => 0
  | j+1,v => v + terminalSheetShift q (terminalSheetPrefix j v)

omit [NeZero q] in
/-- Apply S₁ through S_k in increasing order. For k=q−1 this is
the literal product of the paper's cyclotomic sums on infinity. -/
def terminalSheetCyclotomic : ℕ → (Fin q → ℤ) → (Fin q → ℤ)
  | 0,v => v
  | k+1,v => terminalSheetPrefix q (k+1) (terminalSheetCyclotomic k v)

private theorem prefix_zero (j : ℕ) (v : Fin q → ℤ) (hv : sheetSum q v = 0) :
    sheetSum q (terminalSheetPrefix q j v) = 0 := by
  induction j with
  | zero => rw [terminalSheetPrefix,map_zero]
  | succ j ih => rw [terminalSheetPrefix,map_add,sheetSum_shift,hv,ih,zero_add]

private theorem prefix_moment (j : ℕ) (v : Fin q → ℤ) (hv : sheetSum q v = 0) :
    terminalSheetMoment q (terminalSheetPrefix q j v) = (j : ZMod q) * terminalSheetMoment q v := by
  induction j with
  | zero => simp [terminalSheetPrefix]
  | succ j ih =>
    rw [terminalSheetPrefix,map_add,terminalSheetMoment_shift,prefix_zero q j v hv,
      Int.cast_zero,add_zero,ih,Nat.cast_succ,add_mul,one_mul,add_comm]

private theorem cyclotomic_zero (k : ℕ) (v : Fin q → ℤ) (hv : sheetSum q v = 0) :
    sheetSum q (terminalSheetCyclotomic q k v) = 0 := by
  induction k with
  | zero => exact hv
  | succ k ih => exact prefix_zero q (k+1) _ ih

private theorem cyclotomic_moment (k : ℕ) (v : Fin q → ℤ) (hv : sheetSum q v = 0) :
    terminalSheetMoment q (terminalSheetCyclotomic q k v) = (k ! : ZMod q) * terminalSheetMoment q v := by
  induction k with
  | zero => simp [terminalSheetCyclotomic]
  | succ k ih =>
    rw [terminalSheetCyclotomic,prefix_moment q (k+1) _ (cyclotomic_zero q k v hv),ih,
      Nat.factorial_succ,Nat.cast_mul,mul_assoc]

/-- The selected origin among the named infinity sheets. -/
def originSheet : Fin q → ℤ := fun i => if i = 0 then 1 else 0

/-- The signed difference (σ−1)∞₀ in the literal sheet order. -/
def terminalCycleSeed : Fin q → ℤ :=
  terminalSheetShift q (originSheet q) - originSheet q

private theorem terminalSeed_zero : sheetSum q (terminalCycleSeed q) = 0 := by
  rw [terminalCycleSeed,map_sub,sheetSum_shift,sub_self]

private theorem terminalSeed_moment : terminalSheetMoment q (terminalCycleSeed q) = 1 := by
  rw [terminalCycleSeed,map_sub,terminalSheetMoment_shift]
  have h : sheetSum q (originSheet q) = 1 := by
    change (∑ i : Fin q, if i = 0 then (1 : ℤ) else 0) = 1
    simp
  rw [h,Int.cast_one,add_sub_cancel_left]

private theorem iterCyclotomic_moment (k r : ℕ) :
    let v := (terminalSheetCyclotomic q k)^[r] (terminalCycleSeed q)
    sheetSum q v = 0 ∧ terminalSheetMoment q v = (k ! : ZMod q) ^ r := by
  induction r with
  | zero => exact ⟨terminalSeed_zero q, by simpa using terminalSeed_moment q⟩
  | succ r ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    exact ⟨cyclotomic_zero q k _ ih.1,
      by rw [cyclotomic_moment q k _ ih.1, ih.2,pow_succ']⟩

/-- The terminal W_m vector of the retained construction. Here n is
the polynomial degree, independent of the number of binary-search levels. -/
def terminalSheetVector (n : ℕ) : Fin q → ℤ :=
  (n / q ^ n.factorization q) •
    (terminalSheetCyclotomic q (q-1))^[n.factorization q] (terminalCycleSeed q)

private theorem terminalSheetVector_exact (n : ℕ) :
    sheetSum q (terminalSheetVector q n) = 0 ∧
      terminalSheetMoment q (terminalSheetVector q n) =
        ((n / q ^ n.factorization q : ℕ) : ZMod q) *
          ((q-1)! : ZMod q) ^ n.factorization q := by
  obtain ⟨h0,hm⟩ := iterCyclotomic_moment q (q-1) (n.factorization q)
  constructor
  · rw [terminalSheetVector,map_nsmul,h0,nsmul_zero]
  · rw [terminalSheetVector,map_nsmul,hm,nsmul_eq_mul]

end Sheets

section Actual

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}
variable [Fact (Nat.Prime q)] [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Use the named infinity places of the actual split cover, with
no coefficient choice on the affine places. -/
def terminalInfinityDivisor (n : ℕ) : SplitCoverDivisor F q :=
  ∑ i : Fin q, Finsupp.single (Sum.inr i) (terminalSheetVector q n i)

omit [Fact (Nat.Prime q)] [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)]
  [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem terminalInfinityDivisor_inr (n : ℕ) (i : Fin q) :
    (terminalInfinityDivisor (F := F) (q := q) n) (Sum.inr i) = terminalSheetVector q n i := by
  classical
  rw [terminalInfinityDivisor,_root_.sum_apply]
  simp [Finsupp.single_apply]

omit [Fact (Nat.Prime q)] [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)]
  [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem terminalInfinityDivisor_affine_zero (n : ℕ)
    (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
    (terminalInfinityDivisor (F := F) (q := q) n) (Sum.inl p) = 0 := by
  classical
  rw [terminalInfinityDivisor,_root_.sum_apply]
  simp only [Finsupp.single_apply,reduceCtorEq,ite_false,Finset.sum_const_zero]

omit [Fact (Nat.Prime q)] [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
theorem terminalInfinityDivisor_degree_zero (n : ℕ) :
    splitCoverDivisorDegree (terminalInfinityDivisor (F := F) (q := q) n) = 0 := by
  classical
  rw [terminalInfinityDivisor,map_sum]
  have hone (i : Fin q) : splitCoverDivisorDegree
      (Finsupp.single (Sum.inr i) (terminalSheetVector q n i) : SplitCoverDivisor F q) =
      terminalSheetVector q n i := by
    change (Finsupp.single (Sum.inr i) (terminalSheetVector q n i) : SplitCoverDivisor F q).sum
      (fun p c => coverPlaceDegree p * c) = _
    rw [Finsupp.sum_single_index (mul_zero _)]
    exact one_mul _
  simp only [hone]
  exact (terminalSheetVector_exact q n).1

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)]
  [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- Exact first moment of the terminal divisor on its own named sheets. -/
theorem terminalInfinityDivisor_moment (n : ℕ) :
    terminalSheetMoment q
      (fun i => (terminalInfinityDivisor (F := F) (q := q) n) (Sum.inr i)) =
      ((n / q ^ n.factorization q : ℕ) : ZMod q) *
        ((q-1)! : ZMod q) ^ n.factorization q := by
  have he : (fun i => (terminalInfinityDivisor (F := F) (q := q) n) (Sum.inr i)) =
      terminalSheetVector q n := funext (terminalInfinityDivisor_inr n)
  rw [he,(terminalSheetVector_exact q n).2]

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)] in
/-- The actual terminal vector cannot be an integral lambda image of
an augmentation-zero infinity divisor. In particular its nonzero
residue is not another assumption at the last-success step. -/
theorem terminalInfinityDivisor_not_lambda
    (D : SplitKummerInfinityData F q d) (n : ℕ) (hn : n ≠ 0)
    (w : SplitCoverDivisor F q) (hw : ∑ i : Fin q, w (Sum.inr i) = 0) :
    principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom w ≠
      terminalInfinityDivisor (F := F) (q := q) n := by
  intro he
  let v : Fin q → ℤ := fun i => w (Sum.inr i)
  have hmoment : terminalSheetMoment q (v - terminalSheetShift q v) = 0 := by
    rw [map_sub,terminalSheetMoment_shift, show sheetSum q v = 0 from hw,Int.cast_zero,add_zero,sub_self]
  have hv : v - terminalSheetShift q v = terminalSheetVector q n := by
    funext i
    have H := congrArg (fun z : SplitCoverDivisor F q => z (Sum.inr i)) he
    rw [terminalInfinityDivisor_inr] at H
    change (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom w) (Sum.inr i) = _ at H
    rw [principalLambda,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_apply] at H
    change w (Sum.inr i) - (coverPrincipalFinsuppDeck D) w (Sum.inr i) = _ at H
    rw [coverPrincipalFinsuppDeck_apply] at H
    exact H
  rw [hv,(terminalSheetVector_exact q n).2] at hmoment
  have hp : q.Prime := Fact.out
  have hN0 : (((n / q ^ n.factorization q : ℕ) : ZMod q)) ≠ 0 :=
    fun h => (Nat.not_dvd_ordCompl hp hn) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hU (a : ℕ) (ha : a < q) : (a ! : ZMod q) ≠ 0 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.factorial_succ,Nat.cast_mul]
      refine mul_ne_zero (fun hz => ?_) (ih (by omega))
      exact (not_le.mpr ha) (Nat.le_of_dvd (Nat.succ_pos a)
        ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  exact mul_ne_zero hN0 (pow_ne_zero _ (hU (q-1) (by have := hp.pos; omega))) hmoment

end Actual
end
end PrimeFieldFactorization.RiemannRoch
