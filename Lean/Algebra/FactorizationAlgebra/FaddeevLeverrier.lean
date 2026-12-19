module

public import FactorizationAlgebra.PoolingNewton
public import FactorizationAlgebra.BerlekampSplitReduction
public import FactorizationAlgebra.BerlekampNativeMomentTables
public import FactorizationAlgebra.ExactMonic

@[expose] public section

namespace PrimeFieldFactorization
open Polynomial
open scoped BigOperators

section
variable {K : Type*} [Field K] {b : ℕ}

abbrev SqMat (b : ℕ) (K : Type*) := Matrix (Fin b) (Fin b) K

/-- Faddeev–LeVerrier, not factor enumeration: from B_k and coefficients
c_0,...,c_k compute M B_k, c_{k+1}=−trace(M B_k)/(k+1) and B_{k+1}.
Only finite matrix operations and scalar inverses are executable. -/
def flScalar (k : ℕ) (tr : K) : K := -(k : K)⁻¹ * tr

def faddeev (M : SqMat b K) : ℕ → SqMat b K × (ℕ → K)
  | 0 => (1, fun i => if i = 0 then 1 else 0)
  | k+1 =>
      let old := faddeev M k
      let D := M * old.1
      let c := flScalar (k+1) D.trace
      (D + c • (1 : SqMat b K), fun i => if i = k+1 then c else old.2 i)

/-- Ascending ordinary polynomial coefficient (zero for indices > b). -/
def faddeevCoeff (M : SqMat b K) (i : ℕ) : K :=
  if i ≤ b then (faddeev M b).2 (b-i) else 0

/-- Proof-only scalar sequence, with the sign appropriate for det(XI−M). -/
noncomputable def signedEsymm (w : Fin b → K) (k : ℕ) : K :=
  (-1)^k * (Finset.univ.val.map w).esymm k

theorem signedEsymm_zero (w : Fin b → K) : signedEsymm w 0 = 1 := by
  simp [signedEsymm, Multiset.esymm_zero]

theorem lowerNewton_sum (P : ℕ → K) (w : Fin b → K) (k : ℕ) :
    (∑ a ∈ newtonLower (k+1), signedEsymm w a.1 * P a.2) =
      ∑ i ∈ Finset.range (k+1), signedEsymm w i * P (k+1-i) := by
  unfold newtonLower
  rw [Finset.Nat.antidiagonal_eq_map, Finset.filter_map, Finset.sum_map]
  apply Finset.sum_congr _ (fun j _ => rfl)
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  change (j < k+1+1 ∧ j < k+1) ↔ j < k+1
  omega

theorem signedEsymm_traceIdentity (w : Fin b → K) (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), signedEsymm w i * poolingPowerSum w (k+1-i)) =
      - ((k+1 : ℕ) : K) * signedEsymm w (k+1) := by
  rw [← lowerNewton_sum]
  let S := ∑ a ∈ newtonLower (k+1), signedEsymm w a.1 * poolingPowerSum w a.2
  have E := pooling_newton_identity w (k+1)
  have he : (((k+1 : ℕ) : K) * (Finset.univ.val.map w).esymm (k+1)) =
      (-1 : K)^(k+1+1) * S := by
    simpa only [newtonRhs, S, signedEsymm, mul_assoc] using E
  have sq : ((-1 : K)^(k+1+1)) * (-1)^(k+1+1) = 1 := by
    rw [← mul_pow]
    simp
  change S = -((k+1 : ℕ) : K) * signedEsymm w (k+1)
  calc
    S = (-1 : K)^(k+1+1) * ((-1)^(k+1+1) * S) := by
      rw [← mul_assoc, sq, one_mul]
    _ = _ := by
      rw [← he, signedEsymm, pow_succ (-1 : K) (k+1)]
      ring

theorem conjugate_trace_power (M : SqMat b K) (P : (SqMat b K)ˣ)
    (w : Fin b → K) (hM : M = (P : SqMat b K) * Matrix.diagonal w * (↑P⁻¹ : SqMat b K))
    (k : ℕ) :
    (M^k).trace = poolingPowerSum w k := by
  rw [hM, Units.conj_pow, Matrix.trace_units_conj, Matrix.diagonal_pow,
    Matrix.trace_diagonal]
  rfl

noncomputable def faddeevMatrixModel (M : SqMat b K) (c : ℕ → K) (k : ℕ) : SqMat b K :=
  ∑ i ∈ Finset.range (k+1), c i • M^(k-i)

theorem faddeevMatrixModel_succ (M : SqMat b K) (c : ℕ → K) (k : ℕ) :
    faddeevMatrixModel M c (k+1) = M * faddeevMatrixModel M c k + c (k+1) • (1 : SqMat b K) := by
  unfold faddeevMatrixModel
  rw [Finset.sum_range_succ, Matrix.mul_sum, Nat.sub_self, pow_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mul_smul, ← pow_succ']
  congr 2
  have H := Finset.mem_range.mp hi
  omega

theorem faddeevMatrixModel_trace (M : SqMat b K) (c : ℕ → K) (k : ℕ) :
    (M * faddeevMatrixModel M c k).trace =
      ∑ i ∈ Finset.range (k+1), c i * (M^(k+1-i)).trace := by
  unfold faddeevMatrixModel
  rw [Matrix.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Matrix.mul_smul, ← pow_succ', Matrix.trace_smul, smul_eq_mul]
  congr 3
  have H := Finset.mem_range.mp hi
  omega

theorem faddeev_run_correct (M : SqMat b K) (P : (SqMat b K)ˣ)
    (w : Fin b → K) (hM : M = (P : SqMat b K) * Matrix.diagonal w * (↑P⁻¹ : SqMat b K))
    (hunit : ∀ i, 0 < i → i ≤ b → (i : K) ≠ 0) :
    ∀ k ≤ b, (faddeev M k).1 = faddeevMatrixModel M (signedEsymm w) k ∧
      ∀ i ≤ k, (faddeev M k).2 i = signedEsymm w i := by
  intro k
  induction k with
  | zero =>
    intro h
    refine ⟨?_,?_⟩
    · simp [faddeev,faddeevMatrixModel,signedEsymm_zero]
    · intro i hi
      have E : i = 0 := by omega
      simp [E, faddeev, signedEsymm_zero]
  | succ k ih =>
    intro hk
    obtain ⟨hB,hC⟩ := ih (by omega)
    have htrace : (M * (faddeev M k).1).trace =
        -((k+1 : ℕ) : K) * signedEsymm w (k+1) := by
      rw [hB, faddeevMatrixModel_trace]
      simp only [conjugate_trace_power M P w hM]
      exact signedEsymm_traceIdentity w k
    have hc : flScalar (k+1) (M * (faddeev M k).1).trace =
        signedEsymm w (k+1) := by
      rw [flScalar, htrace, ← mul_assoc, neg_mul_neg,
        inv_mul_cancel₀ (hunit _ (by omega) hk), one_mul]
    refine ⟨?_,?_⟩
    · change M * (faddeev M k).1 + flScalar (k+1) (M * (faddeev M k).1).trace • 1 = _
      rw [hc, hB, faddeevMatrixModel_succ]
    · intro i hi
      change (if i = k+1 then flScalar (k+1) (M * (faddeev M k).1).trace
        else (faddeev M k).2 i) = _
      by_cases e : i = k+1
      · rw [ite_eq_left e, e, hc]
      · rw [ite_eq_right e, hC i (by omega)]

theorem signedEsymm_product (w : Fin b → K) :
    (∑ j ∈ Finset.range (b+1), monomial (b-j) (signedEsymm w j)) =
      ∏ j : Fin b, (X - C (w j)) := by
  let roots := Finset.univ.val.map w
  have H := Multiset.prod_X_sub_X_eq_sum_esymm roots
  have hc : roots.card = b := by simp [roots]
  rw [hc] at H
  simp only [roots, Multiset.map_map, Function.comp_apply, Finset.prod_map_val] at H
  rw [H]
  apply Finset.sum_congr rfl
  intro j hj
  rw [signedEsymm, ← C_mul_X_pow_eq_monomial, map_mul, ← mul_assoc, map_pow, map_neg, map_one]

/-- Full output equality on the represented moment matrices for which P11
proves conjugacy. The diagonal labels and change of basis are proof-only. -/
theorem faddeev_charpoly_of_conj (M : SqMat b K) (P : (SqMat b K)ˣ)
    (w : Fin b → K) (hM : M = (P : SqMat b K) * Matrix.diagonal w * (↑P⁻¹ : SqMat b K))
    (hunit : ∀ i, 0 < i → i ≤ b → (i : K) ≠ 0) :
    ExactMonic.poly (b+1) (faddeevCoeff M) = M.charpoly := by
  have H := (faddeev_run_correct M P w hM hunit b le_rfl).2
  calc
    ExactMonic.poly (b+1) (faddeevCoeff M) =
        ∑ i ∈ Finset.range (b+1), monomial i (signedEsymm w (b-i)) := by
          unfold ExactMonic.poly
          apply Finset.sum_congr rfl
          intro i hi
          have h : i ≤ b := by have := Finset.mem_range.mp hi; omega
          simp [faddeevCoeff, h, H (b-i) (by omega)]
    _ = ∑ j ∈ Finset.range (b+1), monomial (b-j) (signedEsymm w j) := by
          rw [← Finset.sum_range_reflect (fun i => monomial i (signedEsymm w (b-i)))]
          apply Finset.sum_congr rfl
          intro j hj
          have hj' := Finset.mem_range.mp hj
          simp only [Nat.add_sub_cancel]
          rw [show b-(b-j)=j by omega]
    _ = M.charpoly := by
          rw [hM, Matrix.coe_units_inv, Matrix.charpoly_units_conj,
            Matrix.charpoly_diagonal, signedEsymm_product]

/-- The actual prime-field port arithmetic: for b<p every divisor used
by the runtime recurrence is nonzero. -/
theorem faddeev_charpoly_ZMod {p : ℕ} [Fact p.Prime] (M : SqMat b (ZMod p))
    (P : (SqMat b (ZMod p))ˣ) (w : Fin b → ZMod p) (hb : b < p)
    (hM : M = (P : SqMat b (ZMod p)) * Matrix.diagonal w * (P : SqMat b (ZMod p))⁻¹) :
    ExactMonic.poly (b+1) (faddeevCoeff M) = M.charpoly := by
  apply faddeev_charpoly_of_conj M P w _ (fun i hi hle => newton_index_ne_zero hb hle hi)
  simpa only [Matrix.coe_units_inv] using hM


end
/-- Source-shaped wrapper: the represented moment is the evaluation of
the same cached native basis product tables used in the public caller.
The module computes no eigenvalues or supplied transition charpoly. -/
theorem faddeev_charpoly_representedMoment {p b : ℕ} [Fact p.Prime] (hb : b < p)
    (h : (ZMod p)[X]) (hm : h.Monic)
    (A : Matrix (Fin h.natDegree) (Fin b) (ZMod p))
    (ρ : Fin b → Fin h.natDegree) (J : SqMat b (ZMod p))
    (hJ : J * pivotMinor A ρ = 1)
    (S : Subalgebra (ZMod p) (AdjoinRoot h))
    (B : Module.Basis (Fin b) (ZMod p) S)
    (hbind : ∀ j, berlekampNativeVec h (fun i => A i j) = (B j : AdjoinRoot h))
    (E : S ≃ₐ[ZMod p] (Fin b → ZMod p)) (t : ZMod p) :
    let M := evalBerlekampMomentTables (buildBerlekampMomentTables h.coeff A ρ J) t
    ExactMonic.poly (b+1) (faddeevCoeff M) = M.charpoly := by
  let M := evalBerlekampMomentTables (buildBerlekampMomentTables h.coeff A ρ J) t
  let w := berlekampMoment (fun j => E (B j)) t
  obtain ⟨V,Q,hV,hVQ,hQV⟩ := berlekampMoment_changeMatrices B E
  let U : (SqMat b (ZMod p))ˣ := ⟨Q,V,hQV,hVQ⟩
  have H : V * M = Matrix.diagonal w * V :=
    berlekampMomentTable_intertwines h hm A ρ J hJ S B hbind E V hV t
  apply faddeev_charpoly_ZMod M U w hb
  change M = Q * Matrix.diagonal w * Q⁻¹
  rw [Matrix.inv_eq_right_inv hQV]
  calc
    M = Q * (V*M) := by rw [← mul_assoc, hQV, one_mul]
    _ = _ := by rw [H, mul_assoc]


section Controls
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

private def mixedMat : SqMat 2 (ZMod 11) := !![2,1;0,3]
private def repeatedMat : SqMat 2 (ZMod 11) := !![2,0;0,2]
private def mixedRoots : Fin 2 → ZMod 11 := ![2,3]


private theorem mixedConj :
    ∃ P : (SqMat 2 (ZMod 11))ˣ,
      mixedMat = (P : SqMat 2 (ZMod 11)) * Matrix.diagonal mixedRoots *
        (↑P⁻¹ : SqMat 2 (ZMod 11)) := by
  let X : SqMat 2 (ZMod 11) := !![1,1;0,1]
  let Y : SqMat 2 (ZMod 11) := !![1,10;0,1]
  have XY : X * Y = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have YX : Y * X = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  refine ⟨⟨X,Y,XY,YX⟩, ?_⟩
  change mixedMat = X * Matrix.diagonal mixedRoots * Y
  ext i j
  fin_cases i <;> fin_cases j <;> decide

example : ExactMonic.poly 3 (faddeevCoeff mixedMat) = mixedMat.charpoly := by
  obtain ⟨P,hP⟩ := mixedConj
  exact faddeev_charpoly_of_conj mixedMat P mixedRoots hP
    (fun i hi hle => newton_index_ne_zero (show 2 < 11 by decide) hle hi)

/-- Empty matrix requires no division; it reconstructs the constant 1. -/
example : faddeevCoeff (1 : SqMat 0 (ZMod 11)) 0 = 1 := by decide

end Controls

end PrimeFieldFactorization
