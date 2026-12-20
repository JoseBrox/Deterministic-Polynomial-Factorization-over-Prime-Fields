module

public import FactorizationAlgebra.RetainedCorrectedExponents

/-! A certified monic factorization of one actual specialized fibre
exhausts its actual finite places. The tame binomial fibre determines
all ramification indices. No residue factorization is found here. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q m : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
variable (π : K[X]) [Fact (Irreducible π)]

local notation "S" => AdjoinRoot π
local notation "θ" => AdjoinRoot.mk π
local notation "Q" => Ideal.primesOver (affineBaseIdeal π) B
local notation "fibre" => Polynomial.map θ (equation F q)

/-- All supplied fibre factors are monic, irreducible, and genuinely
distinct; the checked product includes the exact positive multiplicities. -/
structure CertifiedRetainedFibre (F : K[X]) (q : ℕ) (π : K[X]) (m : ℕ) where
  factor : Fin m → (AdjoinRoot π)[X]
  multiplicity : Fin m → ℕ
  monic : ∀ i, (factor i).Monic
  irreducible : ∀ i, Irreducible (factor i)
  distinct : Function.Injective factor
  positive : ∀ i, 0 < multiplicity i
  product : (∏ i, factor i ^ multiplicity i) = (equation F q).map (AdjoinRoot.mk π)

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] [Fact (Irreducible π)] in
variable {π} in
theorem CertifiedRetainedFibre.factor_dvd (C : CertifiedRetainedFibre F q π m) (i : Fin m) :
    C.factor i ∣ fibre := by
  rw [← C.product]
  exact (dvd_pow_self _ (Nat.ne_of_gt (C.positive i))).trans
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem retainedFibreKernel_assoc (a b : S[X]) (da : a ∣ fibre) (db : b ∣ fibre)
    (h : Associated a b) :
    RingHom.ker (affineFiberResidue ζ hz hq hF θ a da) =
      RingHom.ker (affineFiberResidue ζ hz hq hF θ b db) := by
  ext x
  obtain ⟨p,rfl⟩ := affinePrimeRawHom_surjective ζ hz hq hF x
  simp only [RingHom.mem_ker,affineFiberResidue_value,AdjoinRoot.mk_eq_zero]
  exact h.dvd_iff_dvd_left

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem retainedFibreFactor_dvd_of_kernel_le (a b : S[X]) (da : a ∣ fibre) (db : b ∣ fibre)
    (h : RingHom.ker (affineFiberResidue ζ hz hq hF θ a da) ≤
      RingHom.ker (affineFiberResidue ζ hz hq hF θ b db)) : b ∣ a := by
  obtain ⟨r,hr⟩ := map_surjective θ AdjoinRoot.mk_surjective a
  have H := h (show affinePrimeRawHom ζ hz hq hF r ∈
      RingHom.ker (affineFiberResidue ζ hz hq hF θ a da) from by
    rw [RingHom.mem_ker,affineFiberResidue_value,hr,AdjoinRoot.mk_self])
  rw [RingHom.mem_ker,affineFiberResidue_value,hr,AdjoinRoot.mk_eq_zero] at H
  exact H

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem retainedFibre_hasPlace (a : S[X]) (ha : Irreducible a) (da : a ∣ fibre) :
    ∃ r : Q, r.val = RingHom.ker (affineFiberResidue ζ hz hq hF θ a da) := by
  obtain ⟨lift,hlift⟩ := map_surjective θ AdjoinRoot.mk_surjective a
  obtain ⟨p,hp,hunder⟩ := affineFiberFactor_actualPlace ζ hz hq hF π a ha da lift hlift
  refine ⟨⟨p.asIdeal,p.isPrime,⟨hunder.symm⟩⟩, hp.trans ?_⟩
  exact (affineFiberPrimeGenerators_ker ζ hz hq hF π a da lift hlift).symm

/-- A proof-side indexing of the actual places by their literal residue
kernels. Runtime carries already represented parts, not these choices. -/
def retainedFibrePlace (C : CertifiedRetainedFibre F q π m) (i : Fin m) : Q :=
  (retainedFibre_hasPlace ζ hz hq hF π (C.factor i) (C.irreducible i) (C.factor_dvd i)).choose

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem retainedFibrePlace_ideal (C : CertifiedRetainedFibre F q π m) (i : Fin m) :
    (retainedFibrePlace ζ hz hq hF π C i).val =
      RingHom.ker (affineFiberResidue ζ hz hq hF θ (C.factor i) (C.factor_dvd i)) :=
  (retainedFibre_hasPlace ζ hz hq hF π (C.factor i) (C.irreducible i) (C.factor_dvd i)).choose_spec

/-- Exactly the supplied factors, neither missing nor duplicating actual
places above π, including the repeated/ramified case. -/
def retainedFibrePlaceEquiv (C : CertifiedRetainedFibre F q π m) : Fin m ≃ Q := by
  refine Equiv.ofBijective (retainedFibrePlace ζ hz hq hF π C) ⟨?_,?_⟩
  · intro i j h
    apply C.distinct
    have H := congrArg Subtype.val h
    rw [retainedFibrePlace_ideal,retainedFibrePlace_ideal] at H
    exact eq_of_monic_of_associated (C.monic i) (C.monic j)
      ((C.irreducible j).associated_of_dvd (C.irreducible i)
        (retainedFibreFactor_dvd_of_kernel_le ζ hz hq hF π _ _ (C.factor_dvd i)
          (C.factor_dvd j) (le_of_eq H))).symm
  · intro r
    let p : P := affinePrimeOverBase π r
    have hp : Ideal.span {π} = p.asIdeal.under K[X] := Ideal.over_def r.val (affineBaseIdeal π)
    obtain ⟨a,lift,ha,da,hlift,hp₀⟩ := affineActualPrimeGenerators ζ hz hq hF p π hp
    have da₀ : a ∣ ∏ i, C.factor i ^ C.multiplicity i := by rw [C.product]; exact da
    obtain ⟨i,_,hai⟩ := (ha.prime.dvd_finsetProd_iff _).mp da₀
    have H := ha.associated_of_dvd (C.irreducible i) (ha.prime.dvd_of_dvd_pow hai)
    refine ⟨i,Subtype.ext ?_⟩
    rw [retainedFibrePlace_ideal, ← retainedFibreKernel_assoc ζ hz hq hF π a
      (C.factor i) da (C.factor_dvd i) H,
      affineFiberPrimeGenerators_ker ζ hz hq hF π a da lift hlift,hp₀]
    rfl

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem retainedFibre_residue_finrank (a : S[X]) (da : a ∣ fibre) :
    Module.finrank K (B ⧸ RingHom.ker (affineFiberResidue ζ hz hq hF θ a da)) =
      π.natDegree * a.natDegree := by
  let ρ := affineFiberResidue ζ hz hq hF θ a da
  have hs := affineFiberResidue_surjective ζ hz hq hF θ AdjoinRoot.mk_surjective a da
  let e := ρ.quotientKerEquivOfSurjective hs
  have hK (k : K) : e (algebraMap K (B ⧸ RingHom.ker ρ) k) = algebraMap K (AdjoinRoot a) k := by
    change e (Ideal.Quotient.mk _ (algebraMap K B k)) = _
    rw [RingHom.quotientKerEquivOfSurjective_apply_mk,
      IsScalarTower.algebraMap_apply K K[X] B, ← affinePrimeRawHom_C ζ hz hq hF]
    change affineFiberResidue ζ hz hq hF θ a da (affinePrimeRawHom ζ hz hq hF (C (C k))) = _
    rw [affineFiberResidue_value,Polynomial.map_C,AdjoinRoot.mk_C,AdjoinRoot.mk_C]
    rfl
  let eK : (B ⧸ RingHom.ker ρ) ≃ₐ[K] AdjoinRoot a := {
    toRingEquiv := e
    map_smul' := fun k x => by
      change e (k • x) = k • e x
      rw [Algebra.smul_def,map_mul,hK,Algebra.smul_def] }
  rw [eK.toLinearEquiv.finrank_eq,← Module.finrank_mul_finrank K S (AdjoinRoot a)]
  change Module.finrank K (K[X] ⧸ Ideal.span {π}) *
    Module.finrank S (S[X] ⧸ Ideal.span {a}) = _
  rw [finrank_quotient_span_eq_natDegree,finrank_quotient_span_eq_natDegree]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- At every represented prime, the residue-field dimension is the
downstairs degree times the literal residue factor's degree. -/
theorem retainedFibrePlace_residueDegree (C : CertifiedRetainedFibre F q π m) (i : Fin m) :
    Module.finrank K (B ⧸ (retainedFibrePlace ζ hz hq hF π C i).val) =
      π.natDegree * (C.factor i).natDegree := by
  rw [retainedFibrePlace_ideal]
  exact retainedFibre_residue_finrank ζ hz hq hF π _ _

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem retainedFibre_underlying_poly :
    fibre = (X ^ q - C (θ F) : S[X]) := by
  simp [equation]

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem CertifiedRetainedFibre.degree_sum (C : CertifiedRetainedFibre F q π m) :
    (∑ i, C.multiplicity i * (C.factor i).natDegree) = q := by
  have H := congrArg Polynomial.natDegree C.product
  rw [natDegree_prod_of_monic _ _ (fun i _ => (C.monic i).pow _),
    retainedFibre_underlying_poly (F := F) (q := q) π, natDegree_X_pow_sub_C] at H
  simpa only [natDegree_pow] using H

private theorem retainedFibre_weighted_ramification (C : CertifiedRetainedFibre F q π m) :
    (∑ i, (C.factor i).natDegree * (retainedFibrePlace ζ hz hq hF π C i).val.ramificationIdx K[X]) = q := by
  let : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L
  let : Module.Finite K[X] B := IsIntegralClosure.finite K[X] (RatFunc K) L B
  let : Module.IsTorsionFree K[X] L := .trans_faithfulSMul K[X] (RatFunc K) L
  let e := retainedFibrePlaceEquiv ζ hz hq hF π C
  let w := fun r : Q => (Module.finrank K (B ⧸ r.val) : ℤ) *
    coverAffinePrincipalCoeff F q (affineBaseValue (F := F) (q := q) π) (affinePrimeOverBase π r)
  have H : (∑ i, w (e i)) = (π.natDegree : ℤ) * (q : ℤ) :=
    (e.sum_comp w).trans (finitePart_base_irreducible_degree (F := F) (q := q) π)
  have HE (i : Fin m) : w (e i) = (π.natDegree : ℤ) *
      ((C.factor i).natDegree * (retainedFibrePlace ζ hz hq hF π C i).val.ramificationIdx K[X]) := by
    change (Module.finrank K (B ⧸ (retainedFibrePlace ζ hz hq hF π C i).val) : ℤ) *
      coverAffinePrincipalCoeff F q (affineBaseValue π)
        (affinePrimeOverBase π (retainedFibrePlace ζ hz hq hF π C i)) = _
    rw [retainedFibrePlace_residueDegree,affineBase_order_eq_ramification,Nat.cast_mul]
    ring
  simp_rw [HE,← Finset.mul_sum] at H
  have hπ : (π.natDegree : ℤ) ≠ 0 := by
    exact_mod_cast (Fact.out : Irreducible π).natDegree_pos.ne'
  exact_mod_cast (mul_left_cancel₀ hπ H)

private theorem retainedFibre_ram_pos (C : CertifiedRetainedFibre F q π m) (i : Fin m) :
    0 < (retainedFibrePlace ζ hz hq hF π C i).val.ramificationIdx K[X] := by
  let r := retainedFibrePlace ζ hz hq hF π C i
  have H := (affineBase_coeff_ne_zero_iff_under (F := F) (q := q) π (affinePrimeOverBase π r)).mpr
    (Ideal.over_def r.val (affineBaseIdeal π)).symm
  rw [affineBase_order_eq_ramification] at H
  apply Nat.pos_of_ne_zero
  intro h
  apply H
  exact_mod_cast h

omit [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem retainedFibre_multiplicity_one (htame : (q : K) ≠ 0) (C : CertifiedRetainedFibre F q π m)
    (hF₀ : θ F ≠ 0) (i : Fin m) : C.multiplicity i = 1 := by
  by_contra hn
  have hn₂ : 2 ≤ C.multiplicity i := by have := C.positive i; omega
  have hd : C.factor i ^ 2 ∣ fibre := by
    rw [← C.product]
    exact (pow_dvd_pow _ hn₂).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have hd' : C.factor i ∣ derivative fibre := by
    simpa using pow_sub_one_dvd_derivative_of_pow_dvd hd
  rw [retainedFibre_underlying_poly (F := F) (q := q) π,derivative_sub,derivative_X_pow,derivative_C,sub_zero] at hd'
  have hu : IsUnit (Polynomial.C (q : S) : S[X]) := by
    apply isUnit_C.mpr
    apply isUnit_iff_ne_zero.mpr
    rw [← map_natCast (AdjoinRoot.of π) q]
    exact (map_ne_zero (AdjoinRoot.of π)).mpr htame
  have hp := (C.irreducible i).prime
  have hconst := (hp.dvd_mul.mp hd').resolve_left
    (fun h => hp.not_isUnit (isUnit_of_dvd_unit h hu))
  have hX : C.factor i ∣ (X : S[X]) := hp.dvd_of_dvd_pow hconst
  have hD := C.factor_dvd i
  rw [retainedFibre_underlying_poly] at hD
  have H : C.factor i ∣ (Polynomial.C (θ F) : S[X]) := by
    rw [show (Polynomial.C (θ F) : S[X]) = X^q - (X^q - Polynomial.C (θ F)) by ring]
    exact dvd_sub (dvd_pow hX (NeZero.ne _)) hD
  exact hp.not_isUnit (isUnit_of_dvd_unit H (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hF₀)))

/-- Certified multiplicity is the actual ramification index. On these
tame binomial fibres both are q at a zero of F mod π and 1 elsewhere. -/
theorem retainedFibrePlace_ramification (C : CertifiedRetainedFibre F q π m) (i : Fin m) :
    (retainedFibrePlace ζ hz hq hF π C i).val.ramificationIdx K[X] = C.multiplicity i ∧
      C.multiplicity i = if θ F = 0 then q else 1 := by
  classical
  by_cases h : θ F = 0
  · have H (j : Fin m) : C.factor j = X := by
      have hd := C.factor_dvd j
      rw [retainedFibre_underlying_poly (F := F) (q := q) π,h,C_0,sub_zero] at hd
      exact eq_of_monic_of_associated (C.monic j) monic_X
        ((C.irreducible j).associated_of_dvd irreducible_X ((C.irreducible j).prime.dvd_of_dvd_pow hd))
    have E (j : Fin m) : j = i := C.distinct ((H j).trans (H i).symm)
    have H₀ := C.degree_sum
    rw [Finset.sum_eq_single i] at H₀
    · have h₀ : C.multiplicity i = q := by simpa [H i] using H₀
      have H₁ := retainedFibre_weighted_ramification ζ hz hq hF π C
      rw [Finset.sum_eq_single i] at H₁
      · have h₁ : (retainedFibrePlace ζ hz hq hF π C i).val.ramificationIdx K[X] = q := by
          simpa [H i] using H₁
        exact ⟨h₁.trans h₀.symm, by simp [h,h₀]⟩
      · intro j _ hj
        exact False.elim (hj (E j))
      · simp
    · intro j _ hj
      exact False.elim (hj (E j))
    · simp
  · have H₀ (j : Fin m) : C.multiplicity j = 1 := retainedFibre_multiplicity_one π hq C h j
    have H₁ : ∑ j, (C.factor j).natDegree = q := by
      simpa only [H₀,one_mul] using C.degree_sum
    let r := fun j => (retainedFibrePlace ζ hz hq hF π C j).val.ramificationIdx K[X]
    have HP (j : Fin m) : 0 < r j := retainedFibre_ram_pos ζ hz hq hF π C j
    have hZ : (∑ j, ((C.factor j).natDegree : ℤ) * (r j - 1 : ℤ)) = 0 := by
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
      have hsum : (∑ j, ((C.factor j).natDegree : ℤ) * (r j : ℤ)) = q := by
        exact_mod_cast retainedFibre_weighted_ramification ζ hz hq hF π C
      have hsum₀ : (∑ j, ((C.factor j).natDegree : ℤ)) = q := by exact_mod_cast H₁
      rw [hsum,hsum₀,sub_self]
    have hn (j : Fin m) (_ : j ∈ (Finset.univ : Finset (Fin m))) :
        0 ≤ ((C.factor j).natDegree : ℤ) * (r j - 1 : ℤ) := by
      have E : (1 : ℤ) ≤ r j := by exact_mod_cast HP j
      exact mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr E)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hZ i (Finset.mem_univ i)
    have hdi : ((C.factor i).natDegree : ℤ) ≠ 0 := by
      exact_mod_cast (C.irreducible i).natDegree_pos.ne'
    have hri : r i = 1 := by
      have H := (mul_eq_zero.mp hi).resolve_left hdi
      omega
    exact ⟨hri.trans (H₀ i).symm, by simp [h,H₀ i]⟩

end

section Packed

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}

/-- A dense polynomial representation of a certified residue factorization.
Its multiplicity fields, not independent ramification fields, feed the
signed compiler. Lower rows omit the monic leading coefficient. -/
structure RetainedFibreBlock (K : Type) where
  baseWidth : ℕ
  base : Fin baseWidth → K
  count : ℕ
  factorDegree : Fin count → ℕ
  lowerWidth : ℕ
  lower : (i : Fin count) → Fin (factorDegree i) → Fin lowerWidth → K
  power : Fin count → ℕ
  signed : Fin count → ℤ

def RetainedFibreBlock.signedPrime (q : ℕ) (A : RetainedFibreBlock K) (i : Fin A.count) :
    RetainedSignedPrime K q :=
  ⟨A.baseWidth,A.lowerWidth,A.factorDegree i,A.base,A.lower i,A.signed i,A.power i⟩

noncomputable def RetainedFibreBlock.basePolynomial (A : RetainedFibreBlock K) : K[X] :=
  denseCertificatePolynomial A.base

noncomputable def RetainedFibreBlock.factor (A : RetainedFibreBlock K) (i : Fin A.count) :
    (AdjoinRoot A.basePolynomial)[X] :=
  (affinePrimeMonicLift (A.lower i)).map (AdjoinRoot.mk A.basePolynomial)

/-- Intrinsic exact factorization evidence. Monicity of the residue
factors follows from the actual executable lower-row convention. -/
structure RetainedFibreBlock.Certified (F : K[X]) (q : ℕ) (A : RetainedFibreBlock K) : Prop where
  baseMonic : A.basePolynomial.Monic
  baseIrred : Irreducible A.basePolynomial
  irreducible : ∀ i, Irreducible (A.factor i)
  distinct : Function.Injective A.factor
  positive : ∀ i, 0 < A.power i
  product : (∏ i, A.factor i ^ A.power i) = (equation F q).map (AdjoinRoot.mk A.basePolynomial)

noncomputable def RetainedFibreBlock.Certified.factorization {A : RetainedFibreBlock K}
    (c : A.Certified F q) : CertifiedRetainedFibre F q A.basePolynomial A.count where
  factor := A.factor
  multiplicity := A.power
  monic := fun i => (affinePrimeMonicLift_monic_degree (A.lower i)).1.map _
  irreducible := c.irreducible
  distinct := c.distinct
  positive := c.positive
  product := c.product

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)

noncomputable def RetainedFibreBlock.Certified.place {A : RetainedFibreBlock K}
    (c : A.Certified F q) (i : Fin A.count) : P :=
  let _ : Fact (Irreducible A.basePolynomial) := ⟨c.baseIrred⟩
  affinePrimeOverBase A.basePolynomial
    (retainedFibrePlace D.zeta hz hq hF A.basePolynomial c.factorization i)

theorem RetainedFibreBlock.Certified.place_base {A : RetainedFibreBlock K}
    (c : A.Certified F q) (i : Fin A.count) :
    affinePrimeBasePolynomial (c.place D hz hq hF i) = A.basePolynomial := by
  let : Fact (Irreducible A.basePolynomial) := ⟨c.baseIrred⟩
  let r := retainedFibrePlace D.zeta hz hq hF A.basePolynomial c.factorization i
  let p := c.place D hz hq hF i
  apply eq_of_monic_of_associated (affinePrimeBasePolynomial_monic p) c.baseMonic
  apply Ideal.span_singleton_eq_span_singleton.mp
  rw [affinePrimeBasePolynomial_span]
  exact (Ideal.over_def r.val (affineBaseIdeal A.basePolynomial)).symm

theorem RetainedFibreBlock.Certified.place_injective {A : RetainedFibreBlock K}
    (c : A.Certified F q) : Function.Injective (c.place D hz hq hF) := by
  let : Fact (Irreducible A.basePolynomial) := ⟨c.baseIrred⟩
  intro i j h
  apply (retainedFibrePlaceEquiv D.zeta hz hq hF A.basePolynomial c.factorization).injective
  apply Subtype.ext
  exact congrArg HeightOneSpectrum.asIdeal h

theorem RetainedFibreBlock.Certified.place_complete {A : RetainedFibreBlock K}
    (c : A.Certified F q) (p : P) (hp : affinePrimeBasePolynomial p = A.basePolynomial) :
    ∃ i, c.place D hz hq hF i = p := by
  let : Fact (Irreducible A.basePolynomial) := ⟨c.baseIrred⟩
  have H := affinePrimeBasePolynomial_span p
  rw [hp] at H
  let r : (affineBaseIdeal A.basePolynomial).primesOver B := ⟨p.asIdeal,p.isPrime,⟨H⟩⟩
  obtain ⟨j,hj⟩ := (retainedFibrePlaceEquiv D.zeta hz hq hF A.basePolynomial c.factorization).surjective r
  exact ⟨j, HeightOneSpectrum.ext (congrArg Subtype.val hj)⟩

/-- Pass the computed ramification directly into the actual signed
packet certificate, without another provided ramification proof. -/
theorem RetainedFibreBlock.Certified.signedPrime_auth {A : RetainedFibreBlock K}
    (c : A.Certified F q) (W : SplitCoverDivisor F q) (i : Fin A.count)
    (hs : A.signed i = preparedPrincipalFinite W (c.place D hz hq hF i)) :
    RetainedSignedPrime.Authentic D hz hq hF (A.signedPrime q i) (c.place D hz hq hF i) W := by
  let : Fact (Irreducible A.basePolynomial) := ⟨c.baseIrred⟩
  refine ⟨(c.place_base D hz hq hF i).symm,c.irreducible i,c.factorization.factor_dvd i,?_,hs,?_⟩
  · exact (retainedFibrePlace_ideal D.zeta hz hq hF A.basePolynomial c.factorization i).symm
  · exact (retainedFibrePlace_ramification D.zeta hz hq hF A.basePolynomial c.factorization i).1.symm

/-- A finite collection of certified downstairs blocks. Runtime flattens
only their explicitly presented factors; it does not look for any. -/
structure RetainedFibreSuite (K : Type) (q : ℕ) where
  count : ℕ
  blocks : Fin count → RetainedFibreBlock K
  req : Fin q → ℤ

abbrev RetainedFibreSuite.Index (A : RetainedFibreSuite K q) :=
  Σ i : Fin A.count, Fin (A.blocks i).count

def RetainedFibreSuite.signedInput (A : RetainedFibreSuite K q) : RetainedSignedInput K q :=
  ⟨List.ofFn (fun j : Fin (∑ i, (A.blocks i).count) =>
      let ix := (finSigmaFinEquiv (n := fun i => (A.blocks i).count)).symm j
      (A.blocks ix.1).signedPrime q ix.2),
    A.req⟩

/-- Only the original signed support must be covered by downstairs
blocks. The precise full-active-fibre support condition for the signed
compiler follows from each block's certified product factorization.
No ramification indices are supplied apart from factor multiplicities. -/
theorem RetainedFibreSuite.signedInput_auth (A : RetainedFibreSuite K q)
    (cert : ∀ i, (A.blocks i).Certified F q)
    (distinct : Function.Injective (fun i => (A.blocks i).basePolynomial))
    (W : SplitCoverDivisor F q)
    (hcover : ∀ p ∈ (preparedPrincipalFinite W).support,
      ∃ i, affinePrimeBasePolynomial p = (A.blocks i).basePolynomial)
    (hreq : A.req = preparedPrincipalInfinity W)
    (hs : ∀ i j, (A.blocks i).signed j =
      preparedPrincipalFinite W ((cert i).place D hz hq hF j)) :
    RetainedSignedInput.Authentic D hz hq hF A.signedInput W := by
  classical
  let g := fun ix : A.Index => (cert ix.1).place D hz hq hF ix.2
  let e := finSigmaFinEquiv (n := fun i => (A.blocks i).count)
  let label := g ∘ e.symm
  let packet := fun j : Fin (∑ i, (A.blocks i).count) =>
    let ix := e.symm j
    (A.blocks ix.1).signedPrime q ix.2
  have g_inj : Function.Injective g := by
    rintro ⟨i,u⟩ ⟨j,v⟩ H
    change (cert i).place D hz hq hF u = (cert j).place D hz hq hF v at H
    have H₀ : (A.blocks i).basePolynomial = (A.blocks j).basePolynomial :=
      ((cert i).place_base D hz hq hF u).symm.trans
        ((congrArg affinePrimeBasePolynomial H).trans ((cert j).place_base D hz hq hF v))
    obtain rfl := distinct H₀
    obtain rfl := (cert i).place_injective D hz hq hF H
    rfl
  have hlabel : Function.Injective label := g_inj.comp e.symm.injective
  let ps := List.ofFn label
  let defaultRow : RetainedSignedPrime K q := ⟨0,0,0,Fin.elim0,fun j => Fin.elim0 j,0,0⟩
  let x := fun p : P => if hp : ∃ j, label j = p then packet hp.choose else defaultRow
  have hx (j : Fin (∑ i, (A.blocks i).count)) : x (label j) = packet j := by
    have H : ∃ k, label k = label j := ⟨j,rfl⟩
    change (if hp : ∃ k, label k = label j then packet hp.choose else defaultRow) = _
    rw [dite_eq_left H,hlabel H.choose_spec]
  have hcov (p : P) (hp : ∃ i, affinePrimeBasePolynomial p = (A.blocks i).basePolynomial) :
      p ∈ ps := by
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := (cert i).place_complete D hz hq hF p hi
    apply List.mem_ofFn.mpr
    refine ⟨e ⟨i,j⟩, ?_⟩
    change g (e.symm (e ⟨i,j⟩)) = p
    rw [Equiv.symm_apply_apply]
    exact hj
  refine ⟨hreq,ps,x,?_,List.nodup_ofFn_ofInjective hlabel,?_,?_,?_⟩
  · change List.ofFn packet = (List.ofFn label).map x
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (fun j => (hx j).symm))
  · intro p hp
    exact hcov p (hcover p hp)
  · intro p r hp hsame
    obtain ⟨i,hi⟩ := hcover p (Finsupp.mem_support_iff.mpr (ne_of_lt hp))
    exact hcov r ⟨i,hsame.symm.trans hi⟩
  · intro p hp
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
    rw [hx]
    let ix := e.symm j
    exact (cert ix.1).signedPrime_auth D hz hq hF W ix.2 (hs ix.1 ix.2)

variable [DecidableEq K]

/-- Every legal block sample feeds the already checked signed exponent
compiler and joint retained runner. -/
def runRetainedJointFromFibreBlocks {v : ℕ} (d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedFibreSuite K q) (N : ℕ) :
    Option (JointRetainedSelected (fun t => (A t).signedInput.compile.level f)) :=
  runRetainedJointFromSignedPrimes d ζ f (fun t => (A t).signedInput) N

/-- Compact proof interface for one legal level. It asks for original
signed support downstairs and a factorization certificate for every
supplied block, not active-fibre completeness or ramification evidence. -/
def RetainedFibreSuite.Authentic (A : RetainedFibreSuite K q) (W : SplitCoverDivisor F q) : Prop :=
  ∃ cert : ∀ i, (A.blocks i).Certified F q,
    Function.Injective (fun i => (A.blocks i).basePolynomial) ∧
    (∀ p ∈ (preparedPrincipalFinite W).support,
      ∃ i, affinePrimeBasePolynomial p = (A.blocks i).basePolynomial) ∧
    A.req = preparedPrincipalInfinity W ∧
    ∀ i j, (A.blocks i).signed j = preparedPrincipalFinite W ((cert i).place D hz hq hF j)

omit [DecidableEq K] in
theorem RetainedFibreSuite.Authentic.toSigned (A : RetainedFibreSuite K q) (W : SplitCoverDivisor F q)
    (hA : RetainedFibreSuite.Authentic D hz hq hF A W) :
    RetainedSignedInput.Authentic D hz hq hF A.signedInput W := by
  obtain ⟨cert,hd,hc,hr,hs⟩ := hA
  exact A.signedInput_auth D hz hq hF cert hd W hc hr hs

/-- Genuine signed retained binary search from complete factorization
blocks: no supplied upstairs completeness, ramification, corrected
exponents, generator families, or denominator packets. -/
theorem runRetainedJointFromFibreBlocks_exact {v : ℕ}
    (N : ℕ) (divisors : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q)
    (hW : splitCoverDivisorDegree Wlast = 0)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
       principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
         coverPrincipalFinsupp D (correction t))
    (Cval Bval : ℕ → Lˣ) (Crows Brows : ℕ → CorrectionRows K)
    (hC : ∀ t, correctionRowValue F q (Crows t) = (Cval t : L))
    (hB : ∀ t, correctionRowValue F q (Brows t) = (Bval t : L))
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : ℕ → RetainedFibreSuite K q)
    (auth : ∀ t < N, RetainedFibreSuite.Authentic D hz hq hF (A t)
      (preparedS2Target D (retainedPrincipalTarget D N divisors Wlast) Cval Bval t)) :
    let Z := retainedPrincipalTarget D N divisors Wlast
    let T := preparedS2Target D Z Cval Bval
    let out := runRetainedJointFromFibreBlocks d D.zeta f A N
    (out = none ↔ ∀ t < N, ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) ∧
    (∀ v, out = some v →
      let r := retainedJointRows Crows Brows v
      let p := retainedCircuitRows F q r
      v.1 < N ∧ p.num ≠ 0 ∧ p.den ≠ 0 ∧
        (∃ g h : Lˣ, correctionRowValue F q r.sectionFunction = (g : L) ∧
          coverPrincipalFinsupp D g = T v.1 ∧
          h = PrincipalCircuit.principalCorrection (Cval v.1) (Bval v.1) g ∧
          retainedCorrectionValue F q r = (h : L) ∧ coverPrincipalFinsupp D h = Z v.1) ∧
        ∀ t, v.1 < t → t < N → ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) :=
  runRetainedJointFromSignedPrimes_exact D hz hq hF N divisors Wlast hW correction hD Cval Bval
    Crows Brows hC hB f hf (fun t => (A t).signedInput)
    (fun t ht => RetainedFibreSuite.Authentic.toSigned D hz hq hF (A t) _ (auth t ht))

end Packed

end PrimeFieldFactorization.RiemannRoch
