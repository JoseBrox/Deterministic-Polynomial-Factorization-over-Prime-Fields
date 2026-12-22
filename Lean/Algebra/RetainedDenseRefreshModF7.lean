module

public import FactorizationAlgebra.RetainedDenseRefreshMod
public import RetainedDenseReducedGradesF7
public import RetainedDenseN4RefreshF7
public import Mathlib.Algebra.Field.ZMod

/-! A bounded kernel fixture at the exact issued F7 second return.
The selected wrap is not re-solved or replaced. Its two affine words
are encoded proof-side, and a nonzero scalar multiple of the shared
modulus is accepted with zero multiplier columns. The independent
small checker rejection is not an output of the issued run. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshModF7
open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseComplementaryPacketF7 (gRows)
open DenseReducedSeedF7 (monicRows monicRows_exact)
open DenseReducedGradesF7 (alphaWords)
open DensePivotIdealF7 (I)
open DenseRefreshMod

local notation "J" => Fin (2+1)
local notation "Q" => (2+1)
local notation "W" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial
local notation "β" => affineMonomialBasis (F := F) (q := Q) D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
local notation "ι" => algebraMap B Lf
local notation "base" => algebraMap k[X] B
local notation "ρ" => galRestrict k[X] Kb Lf B (coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one)
local instance modF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance modF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance modF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance modF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance modF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf

theorem nonzero_row_rejects :
    modCheck (n := 2) (fun i : J => if i = 0 then (![1,0] : Fin 2 → k) else ![0,1])
      (![0,1] : Fin 2 → k) = false := by
  let M : Fin 2 → k := ![0,1]
  let a : J → Fin 2 → k := fun i => if i = 0 then ![1,0] else ![0,1]
  change modCheck a M = false
  have hM : φ M = X := by simp [M,denseCertificatePolynomial,Fin.sum_univ_two,monomial_one_one_eq_X]
  have ha : φ (a 0) = 1 := by simp [a,denseCertificatePolynomial,Fin.sum_univ_two]
  have hR : ¬ modCheck a M = true := by
    intro ht
    have H := (modCheck_exact a M (hM.symm ▸ X_ne_zero)).mp ht 0
    rw [hM,ha,X_dvd_iff] at H
    simp at H
  cases h : modCheck a M <;> simp_all

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

def encode (a : B) : DenseMarkedBranchColumn k Q := denseBranchFractionOfPolys ((β).equivFun a) 1

theorem read_encode (a : B) : read D hsep h3 (encode a).num = a := by
  apply (β).equivFun.injective
  simp only [DenseRefreshMod.read,LinearEquiv.apply_symm_apply]
  funext i
  exact (denseBranchFractionOfPolys_exact ((β).equivFun a) 1).1 i

def scalarWord {w : ℕ} (a : Fin w → k) : J → Fin w → k := fun i j => if i = 0 then a j else 0

theorem read_scalar {w : ℕ} (a : Fin w → k) : read D hsep h3 (scalarWord a) = base (φ a) := by
  have h0 : (β) (0 : J) = 1 := by
    apply IsIntegralClosure.algebraMap_injective B k[X] Lf
    rw [affineMonomialBasis_value,map_one]
    rfl
  rw [show base (φ a) = φ a • (β) (0 : J) by rw [h0,Algebra.smul_def,mul_one]]
  apply (β).equivFun.injective
  simp only [DenseRefreshMod.read,LinearEquiv.apply_symm_apply,map_smul]
  funext i
  rw [Pi.smul_apply,Module.Basis.equivFun_apply,Module.Basis.repr_self,Finsupp.single_apply]
  by_cases hi : i = 0 <;> simp [DensePivotCancel.reveal,scalarWord,hi,denseCertificatePolynomial]

/-- Same authentic issued table, not a separately supplied ideal basis. -/
theorem issued_den :
    ∃ rows, DenseReducedGrades.build (n := 2) (by decide) fRows monicRows (2 : k) 1 1 left 2 =
        some (rows,2) ∧
      ∀ i b : J, φ (rows i b).1.den = C (3 : k) * (φ fRows * φ monicRows) := by
  obtain ⟨_,_,_,rows,h,_,_⟩ := DenseReducedGradesF7.issued_all_grade_semantics
  exact ⟨rows,h,fun i b => gradeDen (n := 2) (by decide) fRows monicRows (2 : k) 1 1 left 2 rows 2 h i b⟩

set_option maxHeartbeats 1500000 in
theorem issued_accepts_nonzero_word :
    ∃ (out : DenseReducedN4Frame.Output k Q 3 4)
      (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp W)
      (o : DenseN4Refresh.Output B Lf V),
      DenseReducedN4Frame.run alternatePort (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some out ∧
      out.roots = #v[1,1,6] ∧
      DenseReducedN4Leading.mount fRows gRows 1 1 alphaWords out = some input ∧
      DenseN4Refresh.run D hsep h3 tp row alternateMarkedRoot input = some o ∧
      let a := (encode o.numerator).num
      let br := (encode o.denominator).num
      let x := scalarWord (convolution fRows (modulusRows fRows monicRows (2 : k) br))
      read D hsep h3 x ≠ 0 ∧
      ∀ b : J, checkRefreshAt (n := 2) (e := 1) (by decide) fRows monicRows
        (2 : k) b a br x out.rows (fun _ _ => 0) = true := by
  obtain ⟨out,input,row,o,_,hout,hroot,hinput,horun,_,_,_,hb,_,_⟩ := DenseN4RefreshF7.issued_refresh
  refine ⟨out,input,row,o,hout,hroot,hinput,horun,?_⟩
  let a := (encode o.numerator).num
  let br := (encode o.denominator).num
  let H := modulus fRows monicRows (2 : k) br
  let x := scalarWord (convolution fRows (modulusRows fRows monicRows (2 : k) br))
  have hg : (φ monicRows).Monic := by
    rw [monicRows_exact]
    exact Polynomial.monic_normalize alternateNextNormPolynomial_ne_zero
  have hgd : postNormPrefix D W Q = divD
      (Units.mk0 (coverPolynomial F Q (φ monicRows)) (basePolynomial_map_ne_zero hg.ne_zero)) := by
    simpa only [monicRows_exact,uniformOrbit_normalize_divisor D _ alternateNextNormPolynomial_ne_zero]
      using alternateRounded_fullOrbit
  have hzeta : D.zeta = (2 : k) := rfl
  have hH : H ≠ 0 := by
    obtain ⟨hnz,_⟩ := modulus_mem D hsep h3 fRows fRows_exact monicRows hg.ne_zero br
      ((read_encode o.denominator).symm ▸ hb) W wAffine I rfl hgd
    change modulus fRows monicRows (2 : k) br ≠ 0
    simpa only [hzeta] using hnz
  have hx : read D hsep h3 x = base (F*H) := by
    unfold x
    rw [read_scalar,convolution_exact,fRows_exact]
    rfl
  refine ⟨?_,fun b => ?_⟩
  · intro h
    rw [hx] at h
    have h' := congrArg (algebraMap B Lf) h
    rw [← IsScalarTower.algebraMap_apply k[X] B Lf,map_zero] at h'
    exact basePolynomial_map_ne_zero (mul_ne_zero D.monic.ne_zero hH) h'
  · unfold checkRefreshAt
    rw [checkPrefix_exact _ _ _ _ _ _ _ _ _ _ _ (fRows_exact.symm ▸ D.monic.ne_zero) hH,
      fRows_exact]
    rw [read_dvd D hsep h3]
    change base (F*H) ∣ read D hsep h3 (residualRows (n := 2) (e := 1) (by decide)
      fRows (2 : k) b (orbitRows fRows (2 : k) a (Q-b.val)) (orbitRows fRows (2 : k) br (Q-b.val))
      x (fun i => (out.rows i b).1) (fun _ _ => 0))
    rw [← hzeta,residual_read D hsep h3 (by decide) fRows fRows_exact,hx]
    have hsum : (∑ i : J, φ (fun _ : Fin 1 => (0 : k)) •
        read D hsep h3 (out.rows i b).1.num) = 0 := by simp [denseCertificatePolynomial]
    rw [hsum,mul_zero,sub_zero,map_mul (ρ^b.val),AlgEquiv.commutes,← mul_assoc]
    exact dvd_mul_left _ _

end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshModF7
