module

public import FactorizationAlgebra.RetainedDenseRefreshMatrix
public import Mathlib.Algebra.Field.ZMod

/-! A small independent kernel matrix probe over F7. It deliberately
uses Y²=X and zero multiplier packets, not an issued N4 fixture. The
raw divisor 2X is normalized to X; the actual x-constant coordinate
gives Y, so no choice of multiplier variables can cancel that row. -/

@[expose] public section

open scoped Polynomial Matrix BigOperators
open Matrix Polynomial
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshMatrixF7
open DenseRefreshMatrix

local instance matrixF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "k" => ZMod 7
local notation "J" => Fin (1+1)

def raw : Fin 2 → k := ![0,2]
def monicWord : Fin 2 → k := normalizeWord raw
def fRows : Fin 2 → k := ![0,1]
def oneRows : J → Fin 1 → k := ![![1],![0]]
def packets : J → J → DenseReducedGrades.Entry k (1+1) :=
  fun _ _ => (⟨1,1,fun _ _ => 0,fun _ => 1⟩,0)

abbrev degree : ℕ := denseMaskDegree monicWord

theorem raw_poly : denseCertificatePolynomial raw = C (2 : k) * X := by
  simp [raw,denseCertificatePolynomial,Fin.sum_univ_two,← C_mul_X_pow_eq_monomial]

theorem monic_poly : denseCertificatePolynomial monicWord = (X : k[X]) := by
  have H : denseCertificatePolynomial raw ≠ 0 := by
    rw [raw_poly]
    exact mul_ne_zero (C_ne_zero.mpr (by decide)) X_ne_zero
  have hlead : denseNormLead raw = 2 := by
    rw [denseNormLead_exact,raw_poly,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X,mul_one]
  have hw : monicWord = (![0,1] : Fin 2 → k) := by
    funext j
    simp only [monicWord,normalizeWord,denseMaskFreeze_apply,hlead]
    fin_cases j <;> simp [raw,show (2 : k) ≠ 0 by decide]
  rw [hw]
  simp [denseCertificatePolynomial,Fin.sum_univ_two,monomial_one_one_eq_X]

theorem actual_degree : degree = 1 := by
  change denseMaskDegree monicWord = 1
  rw [denseMaskDegree_exact,monic_poly,natDegree_X]

def row : Eqns 1 degree := (0,1,⟨0,by rw [actual_degree]; decide⟩)
def column : Vars 1 degree := .inl (0,⟨0,by rw [actual_degree]; decide⟩)
def M : Matrix (Eqns 1 degree) (Vars 1 degree) k :=
  matrix (n := 1) monicWord (by decide) fRows (6 : k) oneRows oneRows packets


private theorem conv0 {u v : ℕ} (a : Fin u → k) (b : Fin v → k) :
    denseAffineConvolution a b 0 = denseCertificateRead a 0 * denseCertificateRead b 0 := by
  change (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (0 : ℕ), _) = _
  rw [Finset.Nat.antidiagonal_zero,Finset.sum_singleton]

private theorem rd0 {u : ℕ} (a : Fin u → k) (h : 0 < u) :
    denseCertificateRead a 0 = a ⟨0,h⟩ := by simp [denseCertificateRead,h]

local notation "φ" => denseCertificatePolynomial
local notation "P" => DenseRefreshMod.orbitRows fRows (6 : k) oneRows 1
local notation "hn" => (by decide : 1 < 1+1)
private theorem f0 : denseCertificateRead fRows 0 = (0 : k) := by
  rw [rd0 fRows (by decide)]
  rfl

private theorem prefix0 : denseCertificateRead (P 0) 0 = (1 : k) := by
  rw [rd0 _ (by decide)]
  rw [DenseRefreshMod.orbitRows,DenseRefreshMod.freezeRows_exact]
  change denseAffinePacketMul fRows oneRows _ (0 : J) (0 : Fin (1+(1+2))) = _
  rw [denseAffinePacketMul,Fin.val_zero,Fin.sum_univ_two,conv0,conv0]
  have ho : denseCertificateRead (oneRows 0) 0 = 1 := by rfl
  have hz : denseCertificateRead (oneRows 1) 0 = 0 := by rfl
  rw [ho,hz,zero_mul,add_zero,one_mul,rd0 _ (by decide)]
  simp only [denseAffineFoldColumn]
  simp only [Fin.val_zero,Nat.sub_zero,le_refl,dite_true]
  simp [DenseOrbitStage.deckRows,DenseRefreshMod.orbitRows,denseCertificateRead]

private theorem lhs0 (x : J → Fin degree → k) :
    denseCertificateRead (DenseRefreshMod.lhsRows hn fRows (6 : k) 1 P x 1) 0 =
      x 0 ⟨0,by rw [actual_degree]; decide⟩ := by
  rw [rd0 _ (by omega)]
  simp only [DenseRefreshMod.lhsRows,denseAffineFoldColumn]
  rw [dite_eq_left (show (1 : ℕ) ≤ (1 : J).val by decide)]
  change denseCertificateRead
    (DenseOrbitStage.deckRows ((6 : k)^1) (DenseRefreshMod.productRows fRows P x) 0) 0 = _
  rw [rd0 _ (by omega)]
  simp only [DenseOrbitStage.deckRows,Fin.val_zero,pow_zero,one_mul]
  change denseAffinePacketMul fRows P x 0 (0 : Fin (4+(degree+2))) = _
  rw [denseAffinePacketMul,Fin.val_zero,Fin.sum_univ_two,conv0,conv0,prefix0,one_mul]
  rw [rd0 (denseAffineFoldColumn (w := degree+2) fRows x (0 : J) 0) (by omega),
      rd0 (denseAffineFoldColumn (w := degree+2) fRows x (1 : J) 0) (by omega)]
  have he : denseAffineFoldColumn (w := degree+2) fRows x (0 : J) (0 : J) ⟨0,by omega⟩ =
      x 0 ⟨0,by rw [actual_degree]; decide⟩ := by
    simp only [denseAffineFoldColumn]
    simp only [Fin.val_zero,Nat.sub_zero,le_refl,dite_true]
    exact rd0 _ (by rw [actual_degree]; decide)
  have he' : denseAffineFoldColumn (w := degree+2) fRows x (1 : J) (0 : J) ⟨0,by omega⟩ = 0 := by
    simp only [denseAffineFoldColumn]
    simp only [Fin.val_zero,Fin.val_one]
    rw [dite_eq_right (show ¬ (1 : ℕ) ≤ 0 by decide),conv0,f0,mul_zero]
  rw [he,he',mul_zero,add_zero]

private theorem zeroProduct0 {u : ℕ} (p : J → Fin u → k) :
    denseCertificateRead (DenseRefreshMod.productRows fRows p (fun (_ : J) (_ : Fin 1) => (0 : k)) 1) 0 = 0 := by
  rw [rd0 _ (by omega)]
  change denseAffinePacketMul fRows p (fun (_ : J) (_ : Fin 1) => (0 : k)) 1 (0 : Fin (u+(1+2))) = _
  rw [denseAffinePacketMul,Fin.val_zero,Fin.sum_univ_two,conv0,conv0,
      rd0 (denseAffineFoldColumn (w := 1+2) fRows
        (fun (_ : J) (_ : Fin 1) => (0 : k)) (0 : J) 1) (by decide),
      rd0 (denseAffineFoldColumn (w := 1+2) fRows
        (fun (_ : J) (_ : Fin 1) => (0 : k)) (1 : J) 1) (by decide)]
  have h₀ : denseAffineFoldColumn (w := 1+2) fRows
      (fun (_ : J) (_ : Fin 1) => (0 : k)) (0 : J) 1 ⟨0,by decide⟩ = 0 := by
    simp [denseAffineFoldColumn,denseCertificateRead]
  have h₁ : denseAffineFoldColumn (w := 1+2) fRows
      (fun (_ : J) (_ : Fin 1) => (0 : k)) (1 : J) 1 ⟨0,by decide⟩ = 0 := by
    simp [denseAffineFoldColumn,denseCertificateRead]
  rw [h₀,h₁,mul_zero,mul_zero,add_zero]


set_option maxHeartbeats 800000 in
private theorem residual0 (x mu : J → Fin degree → k) :
    denseCertificateRead (DenseRefreshMod.residualRows hn fRows (6 : k) (1 : J) P P x
      (fun i => (packets i 1).1) mu 1) 0 = x 0 ⟨0,by rw [actual_degree]; decide⟩ := by
  have hw : 0 < DenseRefreshMod.residualWidth (K := k) (n := 1)
      4 4 degree 2 degree (fun i => (packets i 1).1) := by
    unfold DenseRefreshMod.residualWidth
    exact lt_of_lt_of_le (by omega) (le_max_left _ _)
  rw [rd0 _ hw]
  simp only [DenseRefreshMod.residualRows]
  simp_rw [conv0]
  have hp (i : J) : denseCertificateRead
      (DenseRefreshMod.productRows fRows (DenseOrbitStage.deckRows ((6 : k)^(1 : J).val) P)
        (packets i 1).1.num 1) 0 = 0 :=
    zeroProduct0 (DenseOrbitStage.deckRows ((6 : k)^(1 : J).val) P)
  simp only [hp,mul_zero,Finset.sum_const_zero,sub_zero,lhs0]

set_option maxHeartbeats 800000 in
private theorem actual_probe (z : Vars 1 degree → k) :
    probe monicWord hn fRows (6 : k) oneRows oneRows packets row z = z column := by
  have hm : (φ monicWord).Monic := monic_poly.symm ▸ monic_X
  unfold probe
  rw [remainder_coeff monicWord _ hm,monic_poly,modByMonic_X,
      show row.2.2.val = 0 by rfl,coeff_C_zero,← coeff_zero_eq_eval_zero,denseCertificatePolynomial_coeff]
  simp only [row]
  rw [show Fin.succ (0 : Fin 1) = (1 : J) by decide,
      show (1+1-(1 : J).val : ℕ) = 1 by decide]
  exact residual0 (xWord z) (wWord z 0)

theorem actual_row : ∀ j, M row j = if j = column then 1 else 0 := by
  intro j
  unfold M matrix
  rw [actual_probe]
  simp [Pi.single_apply,eq_comm]

theorem rejects_constant (x : Vars 1 degree → k) (hx : x column ≠ 0) : M.mulVec x ≠ 0 := by
  intro h
  have H := congrFun h row
  apply hx
  simpa only [Matrix.mulVec,dotProduct,actual_row,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Pi.zero_apply] using H

end PrimeFieldFactorization.RiemannRoch.DenseRefreshMatrixF7
