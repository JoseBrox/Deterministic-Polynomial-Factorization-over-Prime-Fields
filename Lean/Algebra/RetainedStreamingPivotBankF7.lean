module

public import FactorizationAlgebra.RetainedStreamingPivotBank
public import FactorizationAlgebra.AffinePrimeProductStage
public import FactorizationAlgebra.RetainedFirstAlternateF7Target

/-! The nine ordered products of the actual alternate F7 fixed vector
times its deck translate. Dense folding and multiplication supply the
input packets; the ideal reducer is the polynomial-reference controller. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.StreamingPivotBankF7
open FirstMarkPositiveF7 FirstAlternateF7 StreamingPivotBank

local instance streamingF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance streamingF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local notation "J" => Fin (2+1)

def fRows : Fin 4 → k := ![0,6,0,1]
def vRows : J → Fin 3 → k := ![![1,1,6], ![6,3,0], ![5,0,0]]
def conjugateRows : J → Fin 3 → k := ![![1,1,6], ![5,6,0], ![6,0,0]]

def left (i : J) : J → Fin 7 → k := denseAffineFoldColumn fRows vRows i
def right (j : J) : J → Fin 7 → k :=
  denseAffineFoldColumn fRows (fun i a => (2 : k)^j.val * conjugateRows i a) j
def packet (i j : J) : J → Fin 18 → k := denseAffinePacketMul fRows (left i) (right j)

noncomputable section

local notation "bs" => affineMonomialBasis (F := F) (q := (2+1)) (2 : k) hz h3 hsep.squarefree
local notation "value" => affinePresentationValue (F := F) (q := (2+1)) (2 : k) hz h3 hsep.squarefree
local notation "emb" => (algebraMap B Lf)

def column {n : ℕ} (a : J → Fin n → k) : Column k (2+1) :=
  fun i => denseCertificatePolynomial (a i)

def prepared : List (Column k (2+1)) :=
  (List.ofFn fun i : J => List.ofFn fun j : J => column (packet i j)).flatten

def weights : J → ℕ := fun i => i.val

private theorem fRows_exact : denseCertificatePolynomial fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows, F, ← C_mul_X_pow_eq_monomial, show (6 : k) = -1 by decide]
  ring

private theorem val_repr {n : ℕ} (a : J → Fin n → k) (i : J) :
    (bs).repr (value (denseAffineRawPolynomial a)) i = column a i := by
  rw [denseAffineRawPolynomial_value, (bs).repr_sum_self]
  rfl

private theorem col_value {n : ℕ} (a : J → Fin n → k) :
    coverNumerator F (2+1) (column a) = emb (value (denseAffineRawPolynomial a)) := by
  rw [← affineMonomialRows_value (2 : k) hz h3 hsep.squarefree]
  exact congrArg (coverNumerator F (2+1)) (funext fun i => (val_repr a i).symm)

private theorem basis_field (i : J) : emb (bs i) = y^i.val :=
  affineMonomialBasis_value (2 : k) hz h3 hsep.squarefree i

private theorem fold_val {n : ℕ} (a : J → Fin n → k) (i : J) (hn : n+4 ≤ 7) :
    value (denseAffineRawPolynomial (denseAffineFoldColumn (w := 7) fRows a i)) =
      bs i * value (denseAffineRawPolynomial a) := by
  apply (bs).equivFun.injective
  funext j
  change (bs).repr (value (denseAffineRawPolynomial (denseAffineFoldColumn (w := 7) fRows a i))) j = _
  rw [val_repr]
  exact denseAffineFoldColumn_repr (2 : k) hz h3 hsep.squarefree fRows fRows_exact hn a i j

private theorem read3 (a : Fin 3 → k) :
    denseCertificatePolynomial a = C (a 0) + C (a 1) * X + C (a 2) * X^2 := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_three]
  simp [← C_mul_X_pow_eq_monomial]

private theorem coverNum3 (a : Column k (2+1)) :
    coverNumerator F (2+1) a = Cpl (a 0) + Cpl (a 1) * y + Cpl (a 2) * y^2 := by
  unfold coverNumerator
  rw [Fin.sum_univ_three]
  change Cpl (a 0) * y^0 + Cpl (a 1) * y^1 + Cpl (a 2) * y^2 = _
  simp

private theorem Cpl_const (a : k) : Cpl (C a) = algebraMap k Lf a := by
  change algebraMap k[X] Lf (C a) = _
  exact (IsScalarTower.algebraMap_apply k k[X] Lf a).symm

private theorem v_value : coverNumerator F (2+1) (column vRows) = alternateVector := by
  rw [coverNum3]
  simp only [column, read3, vRows, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, map_add, map_mul, map_pow, Cpl_const]
  change (algebraMap k Lf 1 + algebraMap k Lf 1*x + algebraMap k Lf 6*x^2) +
      (algebraMap k Lf 6 + algebraMap k Lf 3*x + algebraMap k Lf 0*x^2)*y +
      (algebraMap k Lf 5 + algebraMap k Lf 0*x + algebraMap k Lf 0*x^2)*y^2 = _
  unfold alternateVector
  simp
  ring

private theorem deck_y : σ y = algebraMap k Lf 2 * y := by
  have H := coverKummerGenerator_y F (2+1) D.zeta D.zeta_pow_eq_one
  rw [coverChartMap_y] at H
  exact H

private theorem deck_x : σ x = x := by
  exact AlgEquiv.commutes σ (algebraMap k[X] Kb X)

private theorem deck_const (a : k) : σ (algebraMap k Lf a) = algebraMap k Lf a := by
  rw [IsScalarTower.algebraMap_apply k Kb Lf]
  exact AlgEquiv.commutes σ _

private theorem conjugate_value :
    coverNumerator F (2+1) (column conjugateRows) = σ alternateVector := by
  rw [coverNum3]
  simp only [column, read3, conjugateRows, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, map_add, map_mul, map_pow, Cpl_const]
  change (algebraMap k Lf 1 + algebraMap k Lf 1*x + algebraMap k Lf 6*x^2) +
      (algebraMap k Lf 5 + algebraMap k Lf 6*x + algebraMap k Lf 0*x^2)*y +
      (algebraMap k Lf 6 + algebraMap k Lf 0*x + algebraMap k Lf 0*x^2)*y^2 = _
  unfold alternateVector
  simp only [map_add, map_mul, map_pow, map_one, deck_y, deck_x, deck_const,
    map_zero, zero_mul, add_zero, map_one, one_mul]
  have h₁ : algebraMap k Lf 3 * algebraMap k Lf 2 = algebraMap k Lf 6 := by
    rw [← map_mul]; congr 1
  have h₂ : algebraMap k Lf 5 * algebraMap k Lf 2 ^ 2 = algebraMap k Lf 6 := by
    rw [← map_pow, ← map_mul]; congr 1
  have h₃ : algebraMap k Lf 6 * algebraMap k Lf 2 = algebraMap k Lf 5 := by
    rw [← map_mul]; congr 1
  linear_combination - (x*y)*h₁ - (y^2)*h₂ - y*h₃

private theorem scalePoly {n : ℕ} (a : Fin n → k) (z : k) :
    denseCertificatePolynomial (fun i => z * a i) = C z * denseCertificatePolynomial a := by
  ext d
  rw [coeff_C_mul, denseCertificatePolynomial_coeff, denseCertificatePolynomial_coeff]
  by_cases hd : d < n <;> simp [denseCertificateRead,hd]

private theorem scale_value {n : ℕ} (a : J → Fin n → k) (z : k) :
    coverNumerator F (2+1) (column (fun i h => z * a i h)) =
      algebraMap k Lf z * coverNumerator F (2+1) (column a) := by
  rw [coverNum3, coverNum3]
  simp only [column, scalePoly, map_mul, Cpl_const]
  ring

theorem packet_values (i j : J) :
    coverNumerator F (2+1) (column (packet i j)) =
      (alternateVector*y^i.val) * σ (alternateVector*y^j.val) := by
  rw [col_value]
  unfold packet
  rw [denseAffinePacketMul_value (2 : k) hz h3 hsep.squarefree fRows fRows_exact (by decide),
    map_mul]
  unfold left right
  rw [fold_val _ _ le_rfl, fold_val _ _ le_rfl, map_mul, map_mul, basis_field, basis_field,
    ← col_value, ← col_value, v_value, scale_value, conjugate_value, map_mul]
  rw [show σ (y^j.val) = (σ y)^j.val from map_pow σ y j.val, deck_y, mul_pow, map_pow (algebraMap k Lf)]
  ring

private theorem packet_degree {n : ℕ} (a : J → Fin (n+1) → k) (i : J) :
    (column a i).natDegree < n+1 := by
  apply Nat.lt_succ_of_le
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro d hd
  rw [column, denseCertificatePolynomial_coeff]
  have h : ¬ d < n+1 := by omega
  simp [denseCertificateRead,h]

theorem prepared_length : prepared.length = 9 := by
  rfl

theorem prepared_key_bound (a) (ha : a ∈ prepared) : shiftedColumnKey weights a ≤ 3*(18+2) := by
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp ha
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hl
  rw [← hi] at hm
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hm
  rw [← hj]
  apply rawWidth_bound weights 18 2
  · intro l
    exact Nat.le_of_lt_succ l.isLt
  · intro l _
    exact packet_degree (packet i j) l

/-- All nine true products traverse the real fixed-order controller at the
computed 559-step fuel bound. This is a symbolic kernel certificate, not a
native replay or a tariff. -/
theorem nine_products_finish :
    ∃ t, run weights (3*(18+2)) prepared = some t ∧ t.loaded = 9 ∧ t.cols none = 0 ∧
      Submodule.span k[X] (Set.range (output t)) = spanList prepared ∧
      ShiftDistinct weights (output t) := by
  obtain ⟨t,ht,hl,hzero,_,_,hspan,hd⟩ := run_exact weights (3*(18+2)) prepared prepared_key_bound
  exact ⟨t,ht,hl.trans prepared_length,hzero,hspan,hd⟩

def firstProduct : Column k (2+1) := column (packet 0 0)

theorem first_product_const : (firstProduct 0).coeff 0 = 1 := by
  rw [firstProduct, column, denseCertificatePolynomial_coeff]
  change packet 0 0 0 0 = 1
  decide

theorem first_load_deposit :
    ∃ i : J, ShiftPivot weights firstProduct i ∧
      next weights prepared start = some (load start firstProduct) ∧
      next weights prepared (load start firstProduct) =
        some (deposit (load start firstProduct) i) ∧
      (deposit (load start firstProduct) i).cols (some i) = firstProduct ∧
      (deposit (load start firstProduct) i).cols none = 0 := by
  have hn : firstProduct ≠ 0 := by
    intro h
    have H := first_product_const
    rw [h] at H
    exact (by decide : (0 : k) ≠ 1) H
  cases h : pivot weights firstProduct with
  | none => exact (hn ((pivot_none_iff weights _).mp h)).elim
  | some i =>
    have hstart : pivot weights ((start : State k (2+1)).cols none) = none :=
      (pivot_none_iff weights _).mpr rfl
    have hp : pivot weights ((load start firstProduct).cols none) = some i := by
      simpa [load] using h
    refine ⟨i,pivot_some weights _ h,?_,?_,?_,?_⟩
    · rw [next,hstart]
      rfl
    · rw [next,hp]
      simp [load,start]
    · simp [deposit,load]
    · simp [deposit,load,start]

end
end PrimeFieldFactorization.RiemannRoch.StreamingPivotBankF7
