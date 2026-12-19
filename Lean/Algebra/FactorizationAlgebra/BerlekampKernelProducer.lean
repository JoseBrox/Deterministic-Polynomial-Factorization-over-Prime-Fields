module
public import FactorizationAlgebra.FrobeniusScalars
public import FactorizationAlgebra.SplitQuotient
public import FactorizationAlgebra.ModularPower
public import FactorizationAlgebra.BerlekampSplitReduction
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace PrimeFieldFactorization
open Polynomial
open scoped BigOperators

section CRT
variable {F I : Type*} [Field F] [Fintype I]

/-- The actual quotient by a product of coprime factors. The factor list
occurs in this correctness theorem, not in an input-side CRT algorithm. -/
noncomputable def berlekampCrt (h : F[X]) (f : I → F[X])
    (hprod : (∏ i, f i) = h) (hpair : Pairwise fun i j => IsCoprime (f i) (f j)) :
    AdjoinRoot h ≃ₐ[F] (∀ i, AdjoinRoot (f i)) := by
  classical
  have he : (⨅ i, Ideal.span {f i}) = Ideal.span {h} := by
    rw [Ideal.iInf_span_singleton hpair, hprod]
  have hi : Pairwise (Function.onFun IsCoprime (fun i : I => Ideal.span {f i})) :=
    fun i j hij => (Ideal.isCoprime_span_singleton_iff _ _).mpr (hpair hij)
  let e := (Ideal.quotEquivOfEq he.symm).trans
    (Ideal.quotientInfRingEquivPiQuotient _ hi)
  exact AlgEquiv.ofCommutes e fun _ => rfl

theorem berlekampCrt_apply_mk (h : F[X]) (f : I → F[X])
    (hprod : (∏ i, f i) = h) (hpair : Pairwise fun i j => IsCoprime (f i) (f j))
    (a : F[X]) (i : I) :
    berlekampCrt h f hprod hpair (AdjoinRoot.mk h a) i = AdjoinRoot.mk (f i) a := rfl
end CRT

section Fixed
variable (p : ℕ) [Fact p.Prime] {A : Type*} [CommRing A] [CharP A p] [Algebra (ZMod p) A]

/-- Scalar Frobenius fixes the supplied base-field embedding, so this is a
linear endomorphism as well as a ring homomorphism. -/
def primeFieldFrobenius : A →ₐ[ZMod p] A where
  toRingHom := frobenius A p
  commutes' c := by
    change (algebraMap (ZMod p) A c)^p = _
    rw [← map_pow, ZMod.pow_card]

def berlekampFixed : Subalgebra (ZMod p) A :=
  (primeFieldFrobenius p).equalizer (AlgHom.id _ _)

def berlekampKernel : Submodule (ZMod p) A :=
  LinearMap.ker ((primeFieldFrobenius (A := A) p).toLinearMap - LinearMap.id)

theorem berlekampFixed_mem_iff (a : A) :
    a ∈ berlekampFixed p ↔ a ^ p = a := by
  rw [berlekampFixed, AlgHom.mem_equalizer]
  rfl

theorem berlekampKernel_eq_fixed :
    (berlekampKernel p : Submodule (ZMod p) A) = (berlekampFixed p).toSubmodule := by
  ext a
  show a ∈ berlekampKernel p ↔ a ∈ berlekampFixed p
  rw [berlekampKernel, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero, berlekampFixed_mem_iff]
  rfl

end Fixed

section Coordinates
variable (p : ℕ) [Fact p.Prime] {A I : Type*} [CommRing A] [CharP A p]
  [Algebra (ZMod p) A] {K : I → Type*} [∀ i, Field (K i)]
  [∀ i, Algebra (ZMod p) (K i)]

/-- Use only the verifier's CRT map to describe the fixed coordinates.
The algorithm still represents every element in the original quotient. -/
noncomputable def berlekampEmbedding (e : A ≃ₐ[ZMod p] (∀ i, K i)) :
    (I → ZMod p) →ₐ[ZMod p] berlekampFixed (A := A) p := by
  let c : (I → ZMod p) →ₐ[ZMod p] (∀ i, K i) :=
    AlgHom.pi (fun i => (Algebra.ofId (ZMod p) (K i)).comp (Pi.evalAlgHom _ _ i))
  refine (e.symm.toAlgHom.comp c).codRestrict (berlekampFixed p) ?_
  intro a
  rw [berlekampFixed_mem_iff]
  apply e.injective
  change e ((e.symm (c a)) ^ p) = e (e.symm (c a))
  rw [map_pow, e.apply_symm_apply]
  funext i
  change (algebraMap (ZMod p) (K i) (a i)) ^ p = algebraMap (ZMod p) (K i) (a i)
  rw [← map_pow, ZMod.pow_card]

theorem berlekampEmbedding_coordinate (e : A ≃ₐ[ZMod p] (∀ i, K i))
    (a : I → ZMod p) (i : I) :
    e (berlekampEmbedding p e a : A) i = algebraMap (ZMod p) (K i) (a i) := by
  change e (e.symm (fun j => algebraMap (ZMod p) (K j) (a j))) i = _
  rw [e.apply_symm_apply]

variable [∀ i, CharP (K i) p]

theorem berlekampEmbedding_bijective (e : A ≃ₐ[ZMod p] (∀ i, K i)) :
    Function.Bijective (berlekampEmbedding p e) := by
  constructor
  · intro a b hab
    funext i
    apply (algebraMap (ZMod p) (K i)).injective
    rw [← berlekampEmbedding_coordinate p e a i, ← berlekampEmbedding_coordinate p e b i, hab]
  · intro a
    have ha := (berlekampFixed_mem_iff p (a : A)).mp a.property
    have hc (i : I) : (e (a : A) i) ^ p = e (a : A) i := by
      exact (congrFun (map_pow e (a : A) p) i).symm.trans
        (congrArg (fun z : A => e z i) ha)
    choose c h using fun i => (pow_prime_eq_self_iff_scalar p (K i) _).mp (hc i)
    refine ⟨c, Subtype.ext (e.injective ?_)⟩
    funext i
    exact (berlekampEmbedding_coordinate p e c i).trans (h i)

noncomputable def berlekampKernelProduct (e : A ≃ₐ[ZMod p] (∀ i, K i)) :
    (I → ZMod p) ≃ₐ[ZMod p] berlekampFixed (A := A) p :=
  AlgEquiv.ofBijective _ (berlekampEmbedding_bijective p e)

end Coordinates


section ActualQuotient
variable (p : ℕ) [Fact p.Prime] {I : Type*} [Fintype I]

/-- The nonconstant monic input is essential for the quotient's characteristic
instance; the unit polynomial has already been handled by the public entry. -/
theorem berlekampQuotientCharP (h : (ZMod p)[X]) (hm : h.Monic) (hpos : 0 < h.natDegree) :
    CharP (AdjoinRoot h) p := by
  let _ : Nontrivial (AdjoinRoot h) := AdjoinRoot.nontrivial h (by
    rw [degree_eq_natDegree hm.ne_zero]
    simpa using Nat.ne_of_gt hpos)
  exact CharP.of_ringHom_of_ne_zero (AdjoinRoot.of h) p (Fact.out : p.Prime).ne_zero

/-- The input-side Frobenius-matrix rule: compute Z=X^p mod h once,
then evaluate every register/monomial in Z, not in any exposed factor. -/
theorem berlekamp_frobenius_quotient_comp
    (h a : (ZMod p)[X]) (hm : h.Monic) (hpos : 0 < h.natDegree) :
    letI := berlekampQuotientCharP p h hm hpos
    primeFieldFrobenius p (AdjoinRoot.mk h a) =
      AdjoinRoot.mk h ((a.comp (polyModPow h X p)) %ₘ h) := by
  let _ := berlekampQuotientCharP p h hm hpos
  let z := polyModPow h X p
  let mk := AdjoinRoot.mk h
  have hz : mk z = mk X ^ p := by
    rw [← map_pow]
    exact AdjoinRoot.mk_eq_mk.mpr (polyModPow_correct h X p)
  let g := Polynomial.eval₂RingHom (AdjoinRoot.of h) (mk z)
  have he : (primeFieldFrobenius (A := AdjoinRoot h) p).toRingHom.comp mk = g := by
    apply Polynomial.ringHom_ext
    · intro c
      change primeFieldFrobenius p (mk (C c)) = (C c).eval₂ (AdjoinRoot.of h) (mk z)
      rw [eval₂_C]
      change primeFieldFrobenius p (AdjoinRoot.of h c) = AdjoinRoot.of h c
      exact (primeFieldFrobenius p).commutes c
    · change (mk X)^p = X.eval₂ (AdjoinRoot.of h) (mk z)
      rw [eval₂_X, hz]
  calc
    _ = g a := congrArg (fun r : (ZMod p)[X] →+* AdjoinRoot h => r a) he
    _ = mk (a.comp z) := by
      change a.eval₂ (AdjoinRoot.of h) (mk z) = mk (a.eval₂ C z)
      rw [hom_eval₂]
      rfl
    _ = _ := by
      apply AdjoinRoot.mk_eq_mk.mpr
      rw [← dvd_neg, neg_sub]
      exact dvd_modByMonic_sub _ _

noncomputable def berlekampActualCoordinates (h : (ZMod p)[X]) (hm : h.Monic) (hpos : 0 < h.natDegree)
    (f : I → (ZMod p)[X]) (hprod : (∏ i, f i) = h)
    (hpair : Pairwise fun i j => IsCoprime (f i) (f j))
    (hf : ∀ i, Irreducible (f i)) :
    letI := berlekampQuotientCharP p h hm hpos
    (I → ZMod p) ≃ₐ[ZMod p] berlekampFixed (A := AdjoinRoot h) p := by
  letI := berlekampQuotientCharP p h hm hpos
  letI (i : I) : Fact (Irreducible (f i)) := ⟨hf i⟩
  letI (i : I) : CharP (AdjoinRoot (f i)) p :=
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of (f i)) p (Fact.out : p.Prime).ne_zero
  exact berlekampKernelProduct p (berlekampCrt h f hprod hpair)

noncomputable def berlekampActualKernelEquiv (h : (ZMod p)[X]) (hm : h.Monic) (hpos : 0 < h.natDegree)
    (f : I → (ZMod p)[X]) (hprod : (∏ i, f i) = h)
    (hpair : Pairwise fun i j => IsCoprime (f i) (f j))
    (hf : ∀ i, Irreducible (f i)) :
    letI := berlekampQuotientCharP p h hm hpos
    (I → ZMod p) ≃ₗ[ZMod p] berlekampKernel (A := AdjoinRoot h) p := by
  letI := berlekampQuotientCharP p h hm hpos
  exact (berlekampActualCoordinates p h hm hpos f hprod hpair hf).toLinearEquiv.trans
    (LinearEquiv.ofEq _ _ (berlekampKernel_eq_fixed p).symm)

theorem berlekampActualKernel_finrank (h : (ZMod p)[X]) (hm : h.Monic) (hpos : 0 < h.natDegree)
    (f : I → (ZMod p)[X]) (hprod : (∏ i, f i) = h)
    (hpair : Pairwise fun i j => IsCoprime (f i) (f j))
    (hf : ∀ i, Irreducible (f i)) :
    letI := berlekampQuotientCharP p h hm hpos
    Module.finrank (ZMod p) (berlekampKernel (A := AdjoinRoot h) p) = Fintype.card I := by
  exact (berlekampActualKernelEquiv p h hm hpos f hprod hpair hf).finrank_eq.symm.trans
    (Module.finrank_pi _)


/-- Computing the kernel on polynomial representatives via the actual
modular composition is precisely the intrinsic fixed-subalgebra test. -/
theorem berlekamp_frobenius_kernel_comp_iff
    (h a : (ZMod p)[X]) (hm : h.Monic) (hpos : 0 < h.natDegree) :
    letI := berlekampQuotientCharP p h hm hpos
    AdjoinRoot.mk h a ∈ berlekampKernel p ↔
      h ∣ (a.comp (polyModPow h X p)) %ₘ h - a := by
  let _ := berlekampQuotientCharP p h hm hpos
  change AdjoinRoot.mk h a ∈ berlekampKernel p ↔ _
  rw [berlekampKernel_eq_fixed]
  change AdjoinRoot.mk h a ∈ berlekampFixed p ↔ _
  rw [berlekampFixed, AlgHom.mem_equalizer, AlgHom.id_apply,
    berlekamp_frobenius_quotient_comp p h a hm hpos, AdjoinRoot.mk_eq_mk]

/-- The canonical component basis is a semantic certificate (not a basis
finder): each basis vector is mapped from an actual coordinate delta. -/
noncomputable def berlekampActualKernelBasis (h : (ZMod p)[X]) (hm : h.Monic)
    (hpos : 0 < h.natDegree) (f : I → (ZMod p)[X]) (hprod : (∏ i, f i) = h)
    (hpair : Pairwise fun i j => IsCoprime (f i) (f j))
    (hf : ∀ i, Irreducible (f i)) :
    letI := berlekampQuotientCharP p h hm hpos
    Module.Basis I (ZMod p) (berlekampKernel (A := AdjoinRoot h) p) :=
  (Pi.basisFun (ZMod p) I).map (berlekampActualKernelEquiv p h hm hpos f hprod hpair hf)

/-- The real interface to the previous table/candidate packet: every
independently supplied full kernel basis, not just the canonical hidden
coordinate basis, spans the base-product coordinates used by the verifier. -/
theorem supplied_kernel_basis_coordinate_spans {b : ℕ} {S : Type*}
    [AddCommGroup S] [Module (ZMod p) S]
    (e : (Fin b → ZMod p) ≃ₗ[ZMod p] S) (B : Module.Basis (Fin b) (ZMod p) S) :
    Function.Surjective (fun c : Fin b → ZMod p =>
      fun i : Fin b => ∑ j, c j * (e.symm (B j)) i) := by
  intro w
  refine ⟨fun j => B.repr (e w) j, ?_⟩
  have hh := congrArg e.symm (B.sum_repr (e w))
  funext i
  have hi := congrFun hh i
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e.symm_apply_apply] using hi

/-- Fixed multiplication is diagonal in the verifier's product coordinates.
It is not the diagonalization of multiplication on the whole input quotient. -/
theorem berlekamp_fixed_multiplication_coordinates
    {A J : Type*} [CommRing A] [CharP A p] [Algebra (ZMod p) A]
    {K : J → Type*} [∀ i, Field (K i)] [∀ i, CharP (K i) p]
    [∀ i, Algebra (ZMod p) (K i)]
    (e : A ≃ₐ[ZMod p] (∀ i, K i)) (x y : berlekampFixed (A := A) p) (i : J) :
    (berlekampKernelProduct p e).symm (x*y) i =
      (berlekampKernelProduct p e).symm x i * (berlekampKernelProduct p e).symm y i := by
  rw [map_mul]
  rfl


/-- Actual supplied field-kernel basis plugged into the accepted fixed-basis
matrix search. Proof-side coordinate columns are derived from that basis,
not from any separately supplied array of factor labels. The matrix/table
identity remains a separate certificate. -/
theorem berlekampFirstSplitParameter_from_native_basis {b : ℕ} (hb : 0 < b) (hp : b^3 < p)
    (h : (ZMod p)[X]) (hm : h.Monic) (hpos : 0 < h.natDegree)
    (f : Fin b → (ZMod p)[X]) (hprod : (∏ i, f i) = h)
    (hpair : Pairwise fun i j => IsCoprime (f i) (f j))
    (hf : ∀ i, Irreducible (f i))
    (B : letI := berlekampQuotientCharP p h hm hpos
      Module.Basis (Fin b) (ZMod p) (berlekampKernel (A := AdjoinRoot h) p))
    (M : ℕ → Matrix (Fin b) (Fin b) (ZMod p))
    (P : (Matrix (Fin b) (Fin b) (ZMod p))ˣ)
    (hM : let e := berlekampActualKernelEquiv p h hm hpos f hprod hpair hf
      let v := fun j => e.symm (B j)
      ∀ t, t ≤ b^3 → M t =
        (P : Matrix _ _ (ZMod p)) * Matrix.diagonal (berlekampMoment v (t : ZMod p)) *
          (P : Matrix _ _ (ZMod p))⁻¹) :
    ∃ t, berlekampFirstSplitParameter b M = some t ∧ t ≤ b^3 ∧
      (M t).charpoly.Splits ∧ (M t).charpoly.Separable := by
  let e := berlekampActualKernelEquiv p h hm hpos f hprod hpair hf
  let v := fun j => e.symm (B j)
  obtain ⟨t,h1,h2,h3,h4,_⟩ :=
    berlekampFirstSplitParameter_correct hb hp v
      (supplied_kernel_basis_coordinate_spans p e B) M P hM
  exact ⟨t,h1,h2,h3,h4⟩

omit [Fintype I] in
/-- Distinct monic irreducibles provide the CRT hypotheses without an
additional coprimality oracle. -/
theorem berlekamp_pairwise_coprime_of_distinct_monic
    (f : I → (ZMod p)[X]) (hm : ∀ i, (f i).Monic) (hi : ∀ i, Irreducible (f i))
    (hd : Function.Injective f) : Pairwise fun i j => IsCoprime (f i) (f j) := by
  intro i j hij
  apply (hi i).coprime_iff_not_dvd.mpr
  intro h
  exact hij (hd (eq_of_monic_of_associated (hm i) (hm j)
    (((hi i).dvd_irreducible_iff_associated (hi j)).mp h)))

end ActualQuotient


section MixedControl

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def mixedFactor (i : Bool) : (ZMod 5)[X] :=
  if i then X^2+C 2 else X

private theorem mixedFactor_monic (i : Bool) : (mixedFactor i).Monic := by
  cases i
  · exact monic_X
  · exact monic_X_pow_add_C 2 (by decide)

private theorem mixedQuadratic_irreducible : Irreducible ((X : (ZMod 5)[X])^2+C 2) := by
  let G := ((X : (ZMod 5)[X])^2+C 2)
  have hn : G.natDegree = 2 := natDegree_X_pow_add_C
  have hm : G.Monic := monic_X_pow_add_C _ (by decide)
  have h1 : G ≠ 1 := fun hh => by rw [hh, natDegree_one] at hn; omega
  apply (hm.irreducible_iff_lt_natDegree_lt h1).mpr
  intro a ham ha hdiv
  have hdeg : a.natDegree = 1 := by rw [hn, Finset.mem_Ioc] at ha; omega
  have hd' : X + C (a.coeff 0) ∣ G := (ham.eq_X_add_C hdeg) ▸ hdiv
  have hd : X - C (-(a.coeff 0)) ∣ G := by simpa only [C_neg, sub_neg_eq_add] using hd'
  have ht := (dvd_iff_isRoot.mp hd)
  have hnr : ∀ x : ZMod 5, x^2 + 2 ≠ 0 := by decide
  exact hnr _ (by simpa [IsRoot.def, G, eval_add, eval_pow, eval_C, eval_X] using ht)

private theorem mixedFactor_irred (i : Bool) : Irreducible (mixedFactor i) := by
  cases i
  · exact irreducible_X
  · exact mixedQuadratic_irreducible

private theorem mixedFactor_injective : Function.Injective mixedFactor := by
  intro a b hab
  cases a <;> cases b <;> first | rfl |
    (have hh := congrArg natDegree hab
     simp [mixedFactor] at hh)

/-- Genuine nonlinear control: degree-three native quotient with one
linear and one irreducible quadratic factor has a rank-two fixed kernel. -/
example :
    let h := ∏ i : Bool, mixedFactor i
    let hm : h.Monic := monic_prod_of_monic _ _ fun i _ => mixedFactor_monic i
    let hp : 0 < h.natDegree := by
      have hh : mixedFactor false ∣ h := Finset.dvd_prod_of_mem _ (by simp)
      have hh' := natDegree_le_of_dvd hh hm.ne_zero
      have hf : (mixedFactor false).natDegree = 1 := natDegree_X
      rw [hf] at hh'
      omega
    letI := berlekampQuotientCharP 5 h hm hp
    Module.finrank (ZMod 5) (berlekampKernel (A := AdjoinRoot h) 5) = 2 := by
  intro h hm hp
  exact berlekampActualKernel_finrank 5 h hm hp mixedFactor rfl
    (berlekamp_pairwise_coprime_of_distinct_monic 5 mixedFactor mixedFactor_monic
      mixedFactor_irred mixedFactor_injective) mixedFactor_irred

end MixedControl

end PrimeFieldFactorization
