module
public import FactorizationAlgebra.RetainedFirstRoundedColength
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.LocalRing.Length

@[expose] public section

open scoped BigOperators
open IsDedekindDomain IsLocalRing

namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

section Dedekind
variable {K B : Type} [Field K] [CommRing B] [IsDedekindDomain B] [Algebra K B]

/-- Every retained positive ideal power contributes its actual residue
dimension once per layer, including nonsplit residue fields. -/
theorem affinePrimePower_colength (p : HeightOneSpectrum B) (e : ℕ)
    (he : 0 < e) [Module.Finite K (B ⧸ p.asIdeal ^ e)] :
    Module.finrank K (B ⧸ p.asIdeal ^ e) =
      e * Module.finrank K (B ⧸ p.asIdeal) := by
  let S := Localization.AtPrime p.asIdeal
  let : IsDiscreteValuationRing S :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B p.ne_bot S
  let R := S ⧸ maximalIdeal S ^ e
  let kS := ResidueField S
  let E := (IsLocalization.AtPrime.equivQuotMaximalIdealPow p.asIdeal S e).restrictScalars K
  let E₁ := (IsLocalization.AtPrime.equivQuotMaximalIdeal p.asIdeal S).restrictScalars K
  have hle : p.asIdeal ^ e ≤ p.asIdeal := Ideal.pow_le_self (Nat.ne_of_gt he)
  let f := Ideal.Quotient.factorₐ K hle
  let : Module.Finite K (B ⧸ p.asIdeal) :=
    Module.Finite.of_surjective f.toLinearMap (Ideal.Quotient.factor_surjective hle)
  let : Module.Finite K R := Module.Finite.of_surjective E.toLinearEquiv.toLinearMap E.surjective
  let : Module.Finite K kS := Module.Finite.of_surjective E₁.toLinearEquiv.toLinearMap E₁.surjective
  have H := IsLocalRing.length_restrictScalars K S R
  rw [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, Module.length_eq_finrank] at H
  have hres : Module.length (ResidueField K) (ResidueField S) =
      Module.finrank K (ResidueField S) := by
    rw [← Module.length_eq_of_surjective (M := ResidueField S) (residue_surjective (R := K)),
      Module.length_eq_finrank]
  have Eres : Module.finrank K (B ⧸ p.asIdeal) = Module.finrank K (ResidueField S) :=
    E₁.toLinearEquiv.finrank_eq
  rw [hres,← E.toLinearEquiv.finrank_eq, ← Eres,← Nat.cast_mul] at H
  exact Nat.cast_inj.mp H

/-- Pairwise distinct prime-power factors give the weighted sum of their
true residue dimensions. No enumeration of global primes is involved. -/
theorem affinePrimeProduct_colength {ι : Type} [Fintype ι] (I : Ideal B)
    (P : ι → HeightOneSpectrum B) (e : ι → ℕ)
    (hd : Function.Injective P) (he : ∀ i, 0 < e i)
    (hprod : ∏ i, (P i).asIdeal ^ e i = I)
    [Module.Finite K (B ⧸ I)] :
    Module.finrank K (B ⧸ I) =
      ∑ i, e i * Module.finrank K (B ⧸ (P i).asIdeal) := by
  let R (i : ι) := B ⧸ (P i).asIdeal ^ e i
  let E := HeightOneSpectrum.quotientEquivPiOfProdEq I P e (fun _ _ h h' => h (hd h')) hprod
  have hmk (x : B) : E (Ideal.Quotient.mk I x) =
      fun i => Ideal.Quotient.mk ((P i).asIdeal ^ e i) x := by
    unfold E HeightOneSpectrum.quotientEquivPiOfProdEq
    rw [RingEquiv.trans_apply,Ideal.quotEquivOfEq_mk]
    exact Ideal.quotientInfRingEquivPiQuotient_mk_eq _ _
  let E' : (B ⧸ I) ≃ₐ[K] ∀ i, R i := AlgEquiv.ofCommutes E fun k => by
    change E (Ideal.Quotient.mk I (algebraMap K B k)) = _
    rw [hmk]
    rfl
  let : ∀ i, Module.Finite K (R i) := fun i => by
    have le : I ≤ (P i).asIdeal ^ e i := by
      rw [← hprod]
      exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))
    let f := Ideal.Quotient.factorₐ K le
    exact Module.Finite.of_surjective f.toLinearMap (Ideal.Quotient.factor_surjective le)
  calc
    _ = Module.finrank K (∀ i, R i) := E'.toLinearEquiv.finrank_eq
    _ = ∑ i, Module.finrank K (R i) := Module.finrank_pi_fintype K
    _ = _ := Finset.sum_congr rfl fun i _ => affinePrimePower_colength (P i) (e i) (he i)

end Dedekind

section Cover
open Polynomial FactorizationAlgebra.CyclicCoverMarks
variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F q
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L

omit [DecidableEq K] [NeZero q] in
/-- The actual weighted finite divisor degree is the colength of its
effective ideal. The zero infinity coefficients are explicit. -/
theorem effectiveAffineIdeal_colength_eq_degree
    (Z : V) (hZ : 0 ≤ Z) (hfin : ∀ i : Fin q, Z (.inr i) = 0)
    [Module.Finite K (B ⧸ effectiveAffineIdeal (roundedOrbitExponents Z))] :
    (Module.finrank K (B ⧸ effectiveAffineIdeal (roundedOrbitExponents Z)) : ℤ) =
      splitCoverDivisorDegree Z := by
  classical
  let e := roundedOrbitExponents Z
  let I := effectiveAffineIdeal e
  have hp : ∏ p : e.support, p.val.asIdeal ^ e p.val = I := by
    exact Finset.prod_attach e.support (fun p : P => p.asIdeal ^ e p)
  have he (p : e.support) : 0 < e p.val :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp p.property)
  have hcol := affinePrimeProduct_colength (K := K) I
    (fun p : e.support => p.val) (fun p => e p.val) Subtype.val_injective he hp
  change (Module.finrank K (B ⧸ I) : ℤ) = _
  rw [hcol,Nat.cast_sum]
  let g : P ↪ P ⊕ Fin q := ⟨Sum.inl,Sum.inl_injective⟩
  let eZ := e.mapRange (fun n : ℕ => (n : ℤ)) rfl
  let Zi := eZ.embDomain g
  have H : Zi = Z := by
    ext x
    cases x with
    | inl p =>
      change eZ.embDomain g (g p) = _
      rw [Finsupp.embDomain_apply_self]
      exact roundedOrbitExponents_apply Z hZ p
    | inr i =>
      rw [hfin i]
      apply Finsupp.embDomain_of_notMem_range
      rintro ⟨p,hp⟩
      change Sum.inl p = Sum.inr i at hp
      cases hp
  rw [← H]
  change _ = ∑ p ∈ (eZ.embDomain g).support, coverPlaceDegree p * (eZ.embDomain g) p
  rw [Finsupp.support_embDomain,Finset.sum_map]
  simp only [Finsupp.embDomain_apply_self]
  change _ = eZ.sum (fun p z => coverPlaceDegree (g p) * z)
  unfold eZ
  rw [Finsupp.sum_mapRange_index (fun p => mul_zero (coverPlaceDegree (g p)))]
  change _ = ∑ p ∈ e.support, coverPlaceDegree (Sum.inl p : P ⊕ Fin q) * (e p : ℤ)
  rw [← Finset.sum_attach e.support]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.cast_mul]
  change (e p.val : ℤ) * (Module.finrank K (B ⧸ p.val.asIdeal) : ℤ) = _
  rw [mul_comm]
  rfl

variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
variable (t : K) (ht : F.IsRoot t)

/-- Under the actual finite adapted-divisor observation the degree of the
orbit maximum is read from the same elimination's pivots. No new solve,
ideal factorization, divisor enumeration, or reduced basis runs here. -/
theorem firstRoundedIssuedKernel_pivots_degree (h : Lˣ)
    (out : NativeKernel.FirstPassKernel K (firstRoundedSize q
      ((firstRoundedCommonModulus (q := q) (firstRoundedReadDen (h : L)) t).natDegree)))
    (ok : runFirstRoundedIssuedKernel D hs hq t h = some out)
    (hfinite : ∀ j : Fin q, ((firstRamificationLift hs t ht-coverPrincipalFinsupp D h : V) (.inr j)) = 0) :
    (out.pivots : ℤ) =
      splitCoverDivisorDegree (postNormOrbitMaximum D
        (firstRamificationLift hs t ht-coverPrincipalFinsupp D h)) := by
  let U : V := firstRamificationLift hs t ht
  let Z := postNormOrbitMaximum D (U-coverPrincipalFinsupp D h)
  let I := effectiveAffineIdeal (roundedOrbitExponents Z)
  let c := firstRoundedReadDen (h : L)
  let f := firstRoundedQuotientColumn D hs hq t c I
  have hc : c.Monic := firstRoundedReadDen_monic _
  have fS : Function.Surjective f :=
    firstRoundedQuotientColumn_surjective D hs hq t c hc I
      (fun x => firstRoundedOrbit_contains_modulus D hs hq t ht _ x c hc.ne_zero h
        (firstRoundedReadNum_exact D hs hq _))
  let : Module.Finite K (B ⧸ I) := Module.Finite.of_surjective f fS
  have hz : 0 ≤ Z := postNormOrbitMaximum_nonnegative D _
  have hfi : ∀ j : Fin q, Z (.inr j) = 0 := postNormOrbitMaximum_finite D _ hfinite
  change (out.pivots : ℤ) = splitCoverDivisorDegree Z
  rw [firstRoundedIssuedKernel_pivots_colength D hs hq t ht h out ok]
  exact effectiveAffineIdeal_colength_eq_degree Z hz hfi

end Cover

end
end PrimeFieldFactorization.RiemannRoch
