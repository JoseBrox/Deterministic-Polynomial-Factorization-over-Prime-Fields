module

public import FactorizationAlgebra.RetainedDenseBranchSource

/-! Guarded dense interpolation of the branch residue table in the
original order of marks. The same dense weight formula is used
by all rows and columns. The basis and exactness proofs use no
polynomial division at runtime other than the existing dense loop. -/

@[expose] public section

open scoped Polynomial BigOperators Function
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {v : ℕ}

local notation "φ" => denseCertificatePolynomial

def denseBranchCRTLinear (t : K) : DenseMaskRow K v :=
  denseMaskFreeze fun i => if i.val = 1 then 1 else if i.val = 0 then -t else 0

def denseBranchCRTQuotient (f : DenseMaskRow K v) (t : K) : DenseMaskRow K v :=
  (denseMaskDiv f (denseBranchCRTLinear t)).1

def denseBranchCRTWeight (f : DenseMaskRow K v) (t : K) : DenseMaskRow K v :=
  let d := (denseMarkedHasse f t 1)⁻¹
  let c := denseBranchCRTQuotient f t
  denseMaskFreeze fun i => d * c i

variable {Marks R I : Type} [Fintype Marks] [Fintype R] [Fintype I]

/-- Numerical interpolation, entered only after every requested residue
slot is present. The failure test ranges over exactly the marked rows
and columns, not over field elements. -/
def denseBranchCRTAssemble (f : DenseMaskRow K v) (tp : Marks → K)
    (read : Marks → R → I → Option K) : Option (R → I → DenseMaskRow K v) :=
  if ∀ a : Marks × R × I, (read a.1 a.2.1 a.2.2).isSome then
    let weights := denseBranchCRTWeight f ∘ tp
    some fun r i => denseMaskFreeze fun k =>
      ∑ j : Marks, (read j r i).getD 0 * weights j k
  else none

omit [DecidableEq K] in
theorem denseBranchCRTLinear_exact (hv : 1 < v) (t : K) :
    φ (denseBranchCRTLinear (v := v) t) = X-C t := by
  ext j
  rw [denseCertificatePolynomial_coeff,coeff_sub,coeff_X,coeff_C]
  by_cases hj : j < v
  · rcases eq_or_ne j 1 with rfl | hj1
    · simp [denseCertificateRead,hj,denseBranchCRTLinear]
    · rcases eq_or_ne j 0 with rfl | hj0
      · simp [denseCertificateRead,hj,denseBranchCRTLinear]
      · simp [denseCertificateRead,hj,hj1,hj0,denseBranchCRTLinear]
  · have h1 : j ≠ 1 := by omega
    have h0 : j ≠ 0 := by omega
    simp [denseCertificateRead,hj,h1,h0]

theorem denseBranchCRTQuotient_exact (hv : 1 < v) (f : DenseMaskRow K v) (t : K) :
    φ (denseBranchCRTQuotient f t) = φ f /ₘ (X-C t) := by
  have hm : (φ (denseBranchCRTLinear (K := K) (v := v) t)).Monic := by
    rw [denseBranchCRTLinear_exact hv]; exact monic_X_sub_C t
  have he := (denseMaskDiv_exact f _ hm).1
  rwa [denseBranchCRTLinear_exact hv] at he

theorem denseBranchCRTWeight_exact (hv : 1 < v) (f : DenseMaskRow K v) (t : K) :
    φ (denseBranchCRTWeight f t) = C (((φ f).derivative.eval t)⁻¹) * (φ f /ₘ (X-C t)) := by
  have hd : denseMarkedHasse f t 1 = (φ f).derivative.eval t := by
    rw [denseMarkedHasse_exact,Polynomial.taylor_coeff_one]
  rw [← denseBranchCRTQuotient_exact hv]
  ext n
  rw [coeff_C_mul,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases hn : n < v
  · simp [denseCertificateRead,hn,denseBranchCRTWeight,hd]
  · simp [denseCertificateRead,hn]

theorem denseBranchCRTAssemble_none_iff (f : DenseMaskRow K v) (tp : Marks → K)
    (read : Marks → R → I → Option K) :
    denseBranchCRTAssemble f tp read = none ↔ ∃ j r i, read j r i = none := by
  classical
  unfold denseBranchCRTAssemble
  split_ifs with h
  · simp only [false_iff,not_exists]
    intro j r i
    have hj := h (j,r,i)
    cases he : read j r i <;> simp_all
  · simp only [true_iff]
    push Not at h
    obtain ⟨⟨j,r,i⟩,hj⟩ := h
    exact ⟨j,r,i,by cases he : read j r i <;> simp_all⟩

omit [DecidableEq K] in
private theorem slotPoly (a : Marks → DenseMaskRow K v) (b : Marks → K) :
    φ (denseMaskFreeze fun k => ∑ j, b j * a j k) =
      ∑ j : Marks, C (b j) * φ (a j) := by
  ext k
  rw [denseCertificatePolynomial_coeff,finsetSum_coeff]
  simp only [coeff_C_mul,denseCertificatePolynomial_coeff]
  by_cases hk : k < v
  · simp [denseCertificateRead,hk]
  · simp [denseCertificateRead,hk]

omit [Fintype Marks] in
private theorem weight_eval {F : K[X]} (f : DenseMaskRow K v) (he : φ f = F)
    (hv : 1 < v) (hs : F.Separable) (tp : Marks → K)
    (hroot : ∀ j, F.IsRoot (tp j)) (hinj : Function.Injective tp) (j k : Marks)
    [DecidableEq Marks] :
    (φ (denseBranchCRTWeight f (tp j))).eval (tp k) = if j = k then 1 else 0 := by
  rw [denseBranchCRTWeight_exact hv,he,eval_mul,eval_C]
  by_cases hjk : j = k
  · subst k
    rw [ite_eq_left (rfl : j = j)]
    have Q := congrArg (eval (tp j))
      (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative F (tp j))
    simp only [eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero] at Q
    rw [Q]
    apply inv_mul_cancel₀
    intro H
    obtain ⟨a,b,hab⟩ := hs
    have HH := congrArg (eval (tp j)) hab
    have hj : eval (tp j) F = 0 := hroot j
    simp [eval_add,eval_mul,hj,H] at HH
  · rw [ite_eq_right hjk]
    have Q := congrArg (eval (tp k)) (X_sub_C_mul_divByMonic_eq_sub_modByMonic F (tp j))
    rw [modByMonic_X_sub_C_eq_C_eval] at Q
    have hj : eval (tp j) F = 0 := hroot j
    have hk : eval (tp k) F = 0 := hroot k
    simp only [eval_mul,eval_sub,eval_C,eval_X,hj,hk,sub_self] at Q
    rw [(mul_eq_zero.mp Q).resolve_left (sub_ne_zero.mpr (fun h => hjk (hinj h.symm))),mul_zero]

omit [Fintype R] [Fintype I] in
private theorem slotCRT {F : K[X]} (f : DenseMaskRow K v) (he : φ f = F)
    (hv : 1 < v) (hm : F.Monic) (hs : F.Separable) [DecidableEq Marks]
    (tp : Marks → K) (hprod : F = ∏ j, (X-C (tp j))) (b : Marks → K) :
    φ (denseMaskFreeze fun k => ∑ j, b j * denseBranchCRTWeight f (tp j) k) =
      branchCRTJoin F (fun j => X-C (tp j)) (fun j => C (b j)) := by
  have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  have hroot (j : Marks) : F.IsRoot (tp j) := (dvd_iff_isRoot).mp
    (hprod.symm ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  rw [slotPoly]
  symm
  apply branchCRTJoin_unique _ _ _ _ hprod hm (pairwise_coprime_X_sub_C hinj)
  · rw [degree_eq_natDegree hm.ne_zero,degree_lt_iff_coeff_zero]
    intro k hk
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j _
    rw [denseBranchCRTWeight_exact hv,he,← mul_assoc,← C_mul,coeff_C_mul]
    rw [Polynomial.coeff_eq_zero_of_degree_lt ((degree_divByMonic_lt _ _ hm.ne_zero
      (by rw [degree_X_sub_C]; decide)).trans_le
      (by rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast hk)),mul_zero]
  · intro j
    apply AdjoinRoot.mk_eq_mk.mpr
    apply (dvd_iff_isRoot).mpr
    change eval (tp j) (_ - C (b j)) = 0
    rw [eval_sub,eval_C,eval_finsetSum]
    simp only [eval_mul,eval_C,weight_eval f he hv hs tp hroot hinj]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · simp

theorem denseBranchCRTAssemble_exact {F : K[X]} (f : DenseMaskRow K v)
    (he : φ f = F) (hv : 1 < v) (hm : F.Monic) (hs : F.Separable)
    [DecidableEq Marks] (tp : Marks → K) (hprod : F = ∏ j, (X-C (tp j)))
    (read : Marks → R → I → Option K) (res : Marks → R → I → K)
    (hread : ∀ j r i, read j r i = some (res j r i)) :
    ∃ a : R → I → DenseMaskRow K v,
      denseBranchCRTAssemble f tp read = some a ∧
      ∀ r i, φ (a r i) = branchCRTFrame F (fun j => X-C (tp j))
        (fun j s k => C (res j s k)) r i := by
  have h (a : Marks × R × I) : (read a.1 a.2.1 a.2.2).isSome := by simp [hread]
  unfold denseBranchCRTAssemble
  rw [ite_eq_left h]
  refine ⟨_,rfl,fun r i => ?_⟩
  simpa only [Function.comp_apply,hread,Option.getD_some,branchCRTFrame,branchCRTJoin] using
    slotCRT f he hv hm hs tp hprod (fun j => res j r i)

end PrimeFieldFactorization.RiemannRoch
