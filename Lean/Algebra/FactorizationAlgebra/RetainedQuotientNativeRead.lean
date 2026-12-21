module

public import FactorizationAlgebra.RetainedQuotientS2

/-! Read the actual reduced mask and selected pair on the identical
original native polynomial. Root values prove descent but are not
enumerated or supplied to the reader. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

/-- Literal coefficient-zero read on the represented working word.
Reading a native scalar needs neither a discrete search nor an
additional polynomial normalization. -/
def executableWorkingPrimeFieldReader {p e : ℕ} [Fact (Nat.Prime p)]
    (M : ExecutableWorking.Modulus p e) : PrimeFieldScalarReader (K := ExecutableWorking.E M) p where
  read x := x.coeffs ⟨0,M.positive⟩
  onNative x := by
    change (ExecutableWorking.const (M := M) x).coeffs ⟨0,M.positive⟩ = x
    simp [ExecutableWorking.const, ExecutableWorking.E.coeffs]

variable {K : Type} [Field K]
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X])
local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map (algebraMap (ZMod p) K))

omit [CharP K p] in
theorem nativeRoot_in_originalChart (t : ZMod p) (ht : h.IsRoot t) :
    (HF).IsRoot (φ t) := by
  change (HF).eval (φ t) = 0
  rw [eval_map,eval₂_at_apply,IsRoot.def.mp ht,map_zero]

/-- Recover precisely the native coefficients of the actual reduced
representative in the original chart, rather than interpolating
from a list of roots. -/
def readOriginalQuotientMask (hm : h.Monic) (R : PrimeFieldScalarReader (K := K) p)
    (M : MarkAlgebra HF) : (ZMod p)[X] :=
  readPrimeFieldPolynomial p R (AdjoinRoot.modByMonicHom (hm.map φ) M)

omit [CharP K p] in
theorem originalQuotientRemainder_eval (hm : h.Monic) (M : MarkAlgebra HF)
    (t : K) (ht : (HF).IsRoot t) :
    (AdjoinRoot.modByMonicHom (hm.map φ) M).eval t = markSpecialization HF t ht M := by
  let r := AdjoinRoot.modByMonicHom (hm.map φ) M
  calc
    r.eval t = markSpecialization HF t ht (AdjoinRoot.mk HF r) :=
      (mark_specialization_mk _ _ _ _).symm
    _ = _ := congrArg (markSpecialization HF t ht) (AdjoinRoot.mk_leftInverse _ _)

theorem readOriginalQuotientMask_exact (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable)
    (hne : h ≠ 1) (R : PrimeFieldScalarReader (K := K) p) (M : MarkAlgebra HF)
    (hbool : ∀ t (ht : (HF).IsRoot t),
      markSpecialization HF t ht M = 0 ∨ markSpecialization HF t ht M = 1) :
    let a := readOriginalQuotientMask p h hm R M
    a.map φ = AdjoinRoot.modByMonicHom (hm.map φ) M ∧
    ∀ x (hx : h.IsRoot x),
      φ (a.eval x) = markSpecialization HF (φ x) (nativeRoot_in_originalChart p h x hx) M := by
  dsimp only
  let r := AdjoinRoot.modByMonicHom (hm.map φ) M
  have H1 : HF ≠ 1 := by
    intro H
    apply hne (hm.natDegree_eq_zero.mp ?_)
    rw [← natDegree_map φ (p := h),H,natDegree_one]
  have hdeg : r.natDegree < h.natDegree := by
    rw [← natDegree_map φ (p := h)]
    obtain ⟨b,hb⟩ := AdjoinRoot.mk_surjective M
    change (AdjoinRoot.modByMonicHom (hm.map φ) M).natDegree < (HF).natDegree
    rw [← hb,AdjoinRoot.modByMonicHom_mk]
    exact natDegree_modByMonic_lt _ (hm.map φ) H1
  have hfix := reduced_boolean_mask_fixed p h hm hs hsep r hdeg (fun x hx => by
    rw [originalQuotientRemainder_eval p h hm M (φ x) (nativeRoot_in_originalChart p h x hx)]
    exact hbool _ _)
  obtain ⟨a,ha⟩ := (existsUnique_primeField_polynomial_of_frobenius_fixed p K r hfix).exists
  have hread : readOriginalQuotientMask p h hm R M = a := by
    change readPrimeFieldPolynomial p R r = a
    rw [← ha, readPrimeFieldPolynomial_map]
  refine ⟨hread ▸ ha,?_⟩
  intro x hx
  rw [hread, ← eval₂_at_apply,← eval_map,ha]
  exact originalQuotientRemainder_eval p h hm M (φ x) (nativeRoot_in_originalChart p h x hx)

end
end PrimeFieldFactorization.RiemannRoch
