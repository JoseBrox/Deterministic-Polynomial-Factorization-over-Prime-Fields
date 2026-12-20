module

public import FactorizationAlgebra.PrincipalBaseDegree

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q

local instance : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) L

omit [FiniteDimensional (RatFunc K) L] in
/-- The actual deck pullback preserves the weighted degree of every place. -/
theorem coverPlaceDegree_deck (D : SplitKummerInfinityData F q d)
    (p : CoverPrincipalPlace F q) :
    coverPlaceDegree (coverPrincipalDeckEquiv D p) = coverPlaceDegree p := by
  cases p with
  | inr j => rfl
  | inl v =>
    let e := galRestrict K[X] (RatFunc K) L B
      (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one)
    change (Module.finrank K (B ⧸ v.asIdeal.comap e.toRingHom) : ℤ) =
      Module.finrank K (B ⧸ v.asIdeal)
    let eqv := Ideal.quotientEquivAlg (v.asIdeal.comap e.toRingHom) v.asIdeal
      (e.restrictScalars K) (Ideal.map_comap_of_surjective _ e.surjective _).symm
    rw [eqv.toLinearEquiv.finrank_eq]

omit [FiniteDimensional (RatFunc K) L] in
theorem splitCoverDegree_deck (D : SplitKummerInfinityData F q d)
    (v : SplitCoverDivisor F q) :
    splitCoverDivisorDegree (coverPrincipalFinsuppDeck D v) = splitCoverDivisorDegree v := by
  classical
  induction v using Finsupp.induction with
  | zero => rw [map_zero, map_zero]
  | single_add p n w hp hn ih =>
      rw [map_add, map_add, map_add, ih]
      congr 1
      change splitCoverDivisorDegree
          ((Finsupp.domCongr (coverPrincipalDeckEquiv D).symm) (Finsupp.single p n)) =
        splitCoverDivisorDegree (Finsupp.single p n)
      rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
      simp only [splitCoverDivisorDegree, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Finsupp.sum_single_index, mul_zero]
      rw [← coverPlaceDegree_deck D ((coverPrincipalDeckEquiv D).symm p),
        Equiv.apply_symm_apply]

omit [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem splitInfinity_primitive (D : SplitKummerInfinityData F q d) :
    IsPrimitiveRoot D.zeta q := by
  have invRoot : IsPrimitiveRoot D.zeta⁻¹ q := by
    refine ⟨by rw [inv_pow,D.zeta_pow_eq_one,inv_one],?_⟩
    intro l hl
    have H := pow_eq_pow_mod l (show D.zeta⁻¹ ^ q = 1 by
      rw [inv_pow,D.zeta_pow_eq_one,inv_one])
    let j : Fin q := ⟨l % q, Nat.mod_lt _ (NeZero.pos q)⟩
    let j0 : Fin q := ⟨0, NeZero.pos q⟩
    have hj : D.alpha j = D.alpha j0 := by
      rw [D.sheet_eq, D.sheet_eq]
      exact H.symm.trans (hl.trans (pow_zero _).symm)
    exact Nat.dvd_of_mod_eq_zero (congrArg Fin.val (D.sheets_distinct hj))
  exact IsPrimitiveRoot.inv_iff.mp invRoot

/-- Every nonzero function on the split cover has principal divisor of degree zero.
The base-rational case is transported through the product of Galois conjugates. -/
theorem splitCoverDegree_principal (D : SplitKummerInfinityData F q d)
    (u : Lˣ) :
    splitCoverDivisorDegree (coverPrincipalFinsupp D u) = 0 := by
  classical
  let δ : Lˣ →* Multiplicative ℤ :=
    splitCoverDivisorDegree.toMultiplicative.comp (coverPrincipalFinsuppHom D)
  change Multiplicative.toAdd (δ u) = 0
  have hζ := splitInfinity_primitive D
  let σ := coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
  let act (τ : L ≃ₐ[RatFunc K] L) := Units.map τ.toRingHom.toMonoidHom
  have actMul (a b : L ≃ₐ[RatFunc K] L) (v : Lˣ) :
      act (a*b) v = act a (act b v) := by
    apply Units.ext
    rfl
  have hσ (v : Lˣ) : δ (act σ v) = δ v := by
    change splitCoverDivisorDegree (coverPrincipalFinsupp D (coverPrincipalDeckUnits D v)) =
      splitCoverDivisorDegree (coverPrincipalFinsupp D v)
    rw [coverPrincipalFinsupp_deck, splitCoverDegree_deck]
  have hInv (v : Lˣ) : δ (act σ⁻¹ v) = δ v := by
    rw [← hσ (act σ⁻¹ v), ← actMul, mul_inv_cancel]
    congr 1
  have hAll (τ : L ≃ₐ[RatFunc K] L) : ∀ v, δ (act τ v) = δ v := by
    obtain ⟨j,hj⟩ := coverKummer_selected_generator F (Fact.out) D.zeta hζ τ
    rw [← hj]
    exact zpow_induction_left (g := σ) (P := fun a => ∀ v, δ (act a v) = δ v)
      (by intro v; rfl)
      (by intro a ih v; rw [actMul,hσ,ih])
      (by intro a ih v; rw [actMul,hInv,ih]) j
  let prod : Lˣ := ∏ τ : L ≃ₐ[RatFunc K] L, act τ u
  have hn : (prod : L) = algebraMap (RatFunc K) L (Algebra.norm (RatFunc K) (u : L)) := by
    rw [Algebra.norm_eq_prod_automorphisms]
    exact map_prod (Units.coeHom L) _ _
  have hz : δ prod = 1 :=
    splitCoverDegree_principal_baseRational D _ prod hn
  change δ (∏ τ : L ≃ₐ[RatFunc K] L, act τ u) = 1 at hz
  simp only [map_prod, hAll, Finset.prod_const, Finset.card_univ] at hz
  have hCard : 0 < Fintype.card (L ≃ₐ[RatFunc K] L) := Fintype.card_pos
  have H := congrArg Multiplicative.toAdd hz
  change Fintype.card (L ≃ₐ[RatFunc K] L) • Multiplicative.toAdd (δ u) = 0 at H
  exact (smul_eq_zero.mp H).resolve_left (Nat.ne_of_gt hCard)

omit [FiniteDimensional (RatFunc K) L] in
theorem splitCoverDegree_lambda (D : SplitKummerInfinityData F q d)
    (v : SplitCoverDivisor F q) :
    splitCoverDivisorDegree
      (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom v) = 0 := by
  change splitCoverDivisorDegree (v - coverPrincipalFinsuppDeck D v) = 0
  rw [map_sub,splitCoverDegree_deck,sub_self]

section SelectedRun

variable [DecidableEq K] {m n : ℕ}
variable (width : ℕ → Fin m → ℕ) (order : ℕ → Fin n → ℕ)
variable (jets : (t : ℕ) → JetIndex (order t) → CoeffIndex (width t) → K)

/-- The degree calculation now applies at the level actually returned by
the binary controller. The geometric authentication of each meet is still
an input; nothing here asserts a realized jet/column builder. -/
theorem selectedMeet_infinityDegree_zero (D : SplitKummerInfinityData F q d)
    (N : ℕ) (divisors : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
      principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
        coverPrincipalFinsupp D (correction t))
    (auth : ∀ t < N, meetTest width order jets t = none ↔
      ¬ ∃ g, coverPrincipalFinsupp D g =
        principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors t) -
          principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast t)
    (v : SelectedMeet (K := K) width)
    (hv : runBinaryRetainedMeet width order jets N = some v) :
    splitCoverDivisorDegree
      (principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast v.1) = 0 := by
  have hUp := meetFailures_up_of_principalChain width order jets N
    (coverPrincipalFinsuppHom D) (coverPrincipalDeckUnits D)
    (coverPrincipalFinsuppDeck D).toAddMonoidHom
    (coverPrincipalFinsupp_deck D) divisors Wlast correction hD auth
  rw [runBinaryRetainedMeet_eq_scan width order jets N hUp] at hv
  obtain ⟨hi,hs,_⟩ := scanRetainedMeet_some width order jets N v hv
  have ex := not_not.mp (mt (auth v.1 hi).mpr (by change solveHermiteMeet (width v.1) (order v.1) (jets v.1) ≠ none; rw [hs]; simp))
  obtain ⟨g,hg⟩ := ex
  have h := splitCoverDegree_principal D g
  rw [hg,map_sub,splitCoverDegree_lambda,zero_sub,neg_eq_zero] at h
  exact h

end SelectedRun

end
end PrimeFieldFactorization.RiemannRoch
