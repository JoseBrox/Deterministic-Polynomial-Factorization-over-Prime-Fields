module

public import FactorizationAlgebra.PrincipalInfinityDeck
public import Mathlib.RingTheory.DedekindDomain.Factorization

@[expose] public section

open scoped Polynomial
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local instance : IsDedekindDomain (CoverAffineIntegral F q) :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) (CoverFunctionField F q)

local instance : IsFractionRing (CoverAffineIntegral F q) (CoverFunctionField F q) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) (CoverFunctionField F q)

omit [NeZero q] in
/-- Signed coefficient = multiplicity of the numerator ideal minus that of
the denominator ideal. No coprimality is presumed, so this also handles
cancellation and negative orders. -/
theorem finitePrincipalCoeff_div_factors (a b : CoverAffineIntegral F q)
    (ha : a ≠ 0) (hb : b ≠ 0) (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
    coverAffinePrincipalCoeff F q
      (algebraMap (CoverAffineIntegral F q) (CoverFunctionField F q) a /
        algebraMap (CoverAffineIntegral F q) (CoverFunctionField F q) b) p =
      ((Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ) -
      ((Associates.mk p.asIdeal).count (Associates.mk (Ideal.span {b})).factors : ℤ) := by
  classical
  unfold coverAffinePrincipalCoeff
  rw [map_div₀, p.valuation_of_algebraMap, p.valuation_of_algebraMap, p.intValuation_if_neg ha,
    p.intValuation_if_neg hb, ← exp_sub, log_exp]
  abel

omit [NeZero q] in
/-- All exceptional finite places occur in the two finite principal ideal
factorizations of a fraction in the actual affine integral closure. -/
theorem finitePrincipalCoeff_support (g : CoverFunctionField F q) (hg : g ≠ 0) :
    (Function.support (coverAffinePrincipalCoeff F q g)).Finite := by
  let B := CoverAffineIntegral F q
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective B g
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := by
    intro hz
    exact hg (he.symm.trans (by simp [hz]))
  have hIa : (Ideal.span {a} : Ideal B) ≠ 0 := by
    simpa only [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot] using ha
  have hIb : (Ideal.span {b} : Ideal B) ≠ 0 := by
    simpa only [Submodule.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot] using hb'
  refine ((Ideal.finite_factors hIa).union (Ideal.finite_factors hIb)).subset ?_
  intro p hp
  classical
  by_contra hn
  have hna : ¬ p.asIdeal ∣ Ideal.span {a} := fun h => hn (Or.inl h)
  have hnb : ¬ p.asIdeal ∣ Ideal.span {b} := fun h => hn (Or.inr h)
  have hza := not_ne_iff.mp
    (mt (Associates.count_ne_zero_iff_dvd hIa p.irreducible).mp hna)
  have hzb := not_ne_iff.mp
    (mt (Associates.count_ne_zero_iff_dvd hIb p.irreducible).mp hnb)
  apply hp
  rw [← he, finitePrincipalCoeff_div_factors a b ha hb' p, hza, hzb, sub_self]

omit [NeZero q] in
/-- Add the finite set of named Laurent infinity sheets to the proven finite
affine support. No assumption that these sheets exhaust infinity is used. -/
theorem coverPrincipalCoeff_support (D : SplitKummerInfinityData F q d)
    (g : (CoverFunctionField F q)ˣ) :
    (Function.support (coverPrincipalCoeff D g)).Finite := by
  refine ((finitePrincipalCoeff_support (g : CoverFunctionField F q) g.ne_zero).image
    (Sum.inl : HeightOneSpectrum (CoverAffineIntegral F q) → CoverPrincipalPlace F q) |>.union
    (Set.finite_range (Sum.inr : Fin q → CoverPrincipalPlace F q))).subset ?_
  intro p hp
  cases p with
  | inl p => exact Or.inl ⟨p,hp,rfl⟩
  | inr j => exact Or.inr ⟨j,rfl⟩

/-- The actual signed principal map into the existing SplitCoverDivisor
type, using the canonical support of the coefficient function. -/
def coverPrincipalFinsupp (D : SplitKummerInfinityData F q d)
    (g : (CoverFunctionField F q)ˣ) : SplitCoverDivisor F q :=
  Finsupp.ofSupportFinite _ (coverPrincipalCoeff_support D g)

omit [NeZero q] in
@[simp] theorem coverPrincipalFinsupp_apply (D : SplitKummerInfinityData F q d)
    (g : (CoverFunctionField F q)ˣ) (p : CoverPrincipalPlace F q) :
    coverPrincipalFinsupp D g p = coverPrincipalCoeff D g p := rfl

/-- Canonical support removes cancelled coordinates; there is no padded
support list and the unit has genuinely empty support. -/
def coverPrincipalFinsuppHom (D : SplitKummerInfinityData F q d) :
    (CoverFunctionField F q)ˣ →* Multiplicative (SplitCoverDivisor F q) where
  toFun g := Multiplicative.ofAdd (coverPrincipalFinsupp D g)
  map_one' := by
    change coverPrincipalFinsupp D 1 = 0
    ext p
    have H := congrFun (congrArg Multiplicative.toAdd
      (map_one (coverPrincipalDivisorCoordinates D))) p
    exact H
  map_mul' a b := by
    change coverPrincipalFinsupp D (a * b) =
      coverPrincipalFinsupp D a + coverPrincipalFinsupp D b
    ext p
    have H := congrFun (congrArg Multiplicative.toAdd
      (map_mul (coverPrincipalDivisorCoordinates D) a b)) p
    exact H

omit [NeZero q] in
theorem coverPrincipalFinsupp_cancel (D : SplitKummerInfinityData F q d)
    (g : (CoverFunctionField F q)ˣ) :
    coverPrincipalFinsupp D (g / g) = 0 := by
  rw [div_self']
  exact congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))



omit [NeZero q] in
theorem coverPrincipalFinsupp_mem_support (D : SplitKummerInfinityData F q d)
    (g : (CoverFunctionField F q)ˣ) (p : CoverPrincipalPlace F q) :
    p ∈ (coverPrincipalFinsupp D g).support ↔ coverPrincipalCoeff D g p ≠ 0 :=
  Finsupp.mem_support_iff

omit [NeZero q] in
theorem coverPrincipalFinsupp_cancel_empty (D : SplitKummerInfinityData F q d)
    (g : (CoverFunctionField F q)ˣ) :
    (coverPrincipalFinsupp D (g / g)).support = ∅ := by
  rw [coverPrincipalFinsupp_cancel, Finsupp.support_zero]

omit [NeZero q] in
/-- A real pole has negative coefficient and is not discarded by the
finite-support construction: X has coefficient −1 on every named sheet. -/
theorem coverPrincipalFinsupp_x_pole (D : SplitKummerInfinityData F q d) (j : Fin q) :
    ∃ x : (CoverFunctionField F q)ˣ,
      (x : CoverFunctionField F q) =
        AdjoinRoot.of (coverKummerPolynomial F q) (algebraMap K[X] (RatFunc K) X) ∧
      coverPrincipalFinsupp D x (.inr j) = -1 ∧
      Sum.inr j ∈ (coverPrincipalFinsupp D x).support := by
  let L := CoverFunctionField F q
  let x : L := AdjoinRoot.of (coverKummerPolynomial F q) (algebraMap K[X] (RatFunc K) X)
  have hn : x ≠ 0 := by
    change algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) X) ≠ 0
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) L).injective).mpr
      ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr X_ne_zero)
  let u := Units.mk0 x hn
  have H : coverPrincipalFinsupp D u (.inr j) = -1 := namedInfinity_x_order D j
  refine ⟨u,rfl,H,Finsupp.mem_support_iff.mpr ?_⟩
  rw [H]
  decide

section FinitePlacePermutation
variable {B : Type*} [CommRing B]
def affinePlacePullbackEquiv (e : B ≃+* B) :
    HeightOneSpectrum B ≃ HeightOneSpectrum B where
  toFun := coverPlacePullback e
  invFun := coverPlacePullback e.symm
  left_inv p := by
    apply HeightOneSpectrum.ext
    apply Ideal.ext
    intro x
    change e (e.symm x) ∈ p.asIdeal ↔ x ∈ p.asIdeal
    rw [RingEquiv.apply_symm_apply]
  right_inv p := by
    apply HeightOneSpectrum.ext
    apply Ideal.ext
    intro x
    change e.symm (e x) ∈ p.asIdeal ↔ x ∈ p.asIdeal
    rw [RingEquiv.symm_apply_apply]
end FinitePlacePermutation

/-- The actual index pullback is bijective; the affine prime part uses
the restriction of the same deck map on the canonical integral closure. -/
def coverPrincipalDeckEquiv (D : SplitKummerInfinityData F q d) :
    CoverPrincipalPlace F q ≃ CoverPrincipalPlace F q :=
  Equiv.sumCongr
    (affinePlacePullbackEquiv (galRestrict K[X] (RatFunc K) (CoverFunctionField F q)
      (CoverAffineIntegral F q) (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one)).toRingEquiv)
    (finRotate q).symm

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)] in
theorem coverPrincipalDeckEquiv_apply (D : SplitKummerInfinityData F q d)
    (p : CoverPrincipalPlace F q) :
    coverPrincipalDeckEquiv D p = coverPrincipalDeckIndex D p := by
  cases p <;> rfl

/-- Reindex by precomposition, hence domCongr of the inverse
permutation. This is the same sign as on the coordinate array. -/
def coverPrincipalFinsuppDeck (D : SplitKummerInfinityData F q d) :
    SplitCoverDivisor F q ≃+ SplitCoverDivisor F q :=
  Finsupp.domCongr (coverPrincipalDeckEquiv D).symm

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F q)] in
@[simp] theorem coverPrincipalFinsuppDeck_apply (D : SplitKummerInfinityData F q d)
    (x : SplitCoverDivisor F q) (p : CoverPrincipalPlace F q) :
    coverPrincipalFinsuppDeck D x p = x (coverPrincipalDeckIndex D p) := by
  rw [coverPrincipalFinsuppDeck, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_symm, coverPrincipalDeckEquiv_apply]

theorem coverPrincipalFinsupp_deck (D : SplitKummerInfinityData F q d)
    (g : (CoverFunctionField F q)ˣ) :
    coverPrincipalFinsupp D (coverPrincipalDeckUnits D g) =
      coverPrincipalFinsuppDeck D (coverPrincipalFinsupp D g) := by
  apply Finsupp.ext
  intro p
  simp only [coverPrincipalFinsupp_apply, coverPrincipalFinsuppDeck_apply]
  exact congrFun (coverPrincipalDivisorCoordinates_deck D g) p

section Consumer
variable [Fintype K] [DecidableEq K]
variable {m n : ℕ}
variable (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
variable (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)

set_option maxHeartbeats 1500000 in
/-- The binary controller consumes actual Finsupp principal/deck laws.
Its per-index reduction and RR-principality certificates remain inputs. -/
theorem callBinaryMeetS2_actualFinsupp
    (D : SplitKummerInfinityData F q d) (N : ℕ)
    (divisors : ℕ → SplitCoverDivisor F q)
    (Wlast : SplitCoverDivisor F q)
    (correction : ℕ → (CoverFunctionField F q)ˣ)
    (hD : ∀ t, t+1 < N → divisors t =
      principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
        coverPrincipalFinsupp D (correction t))
    (auth : ∀ t < N, meetTest width order jets t = none ↔
      ¬ ∃ g, coverPrincipalFinsupp D g =
        principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors t) -
          principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast t)
    (gamma : SelectedMeet (K := K) width → K)
    (masks : ℕ → Fin q → PrimeFieldFactorization.MarkAlgebra F)
    (C B : ℕ → CorrectionRows K) (den : ℕ → K[X]) (columns : ℕ → Fin m → K[X][X]) :
    callBinaryMeetS2 width order jets F q N D.zeta gamma masks C B den columns =
      callScannedMeetS2 width order jets F q N D.zeta gamma masks C B den columns :=
  callBinaryMeetS2_eq_scanned_of_principalChain width order jets F q N
    (coverPrincipalFinsuppHom D) (coverPrincipalDeckUnits D) (coverPrincipalFinsuppDeck D).toAddMonoidHom
    (coverPrincipalFinsupp_deck D) divisors Wlast correction hD auth
    D.zeta gamma masks C B den columns
end Consumer

end
end PrimeFieldFactorization.RiemannRoch
