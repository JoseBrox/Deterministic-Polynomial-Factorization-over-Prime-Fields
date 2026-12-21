module

public import FactorizationAlgebra.RetainedPostNormLift
public import FactorizationAlgebra.RetainedMarkedLevelPacket
public import FactorizationAlgebra.AffinePrimeProductStage

/-! Literal finite row congruences for the maximum of the first
ramified lift's deck prefixes. They use the actual common fraction of
the issued unit and do not enumerate closed places or factor a norm. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks IsDedekindDomain WithZero
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F q
local notation "ι" => algebraMap B L
local notation "ord" => coverAffinePrincipalCoeff F q

local instance roundedFirstDedekind : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) L
local instance roundedFirstFractionRing : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

variable (D : SplitKummerInfinityData F q d)
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "σf" => galRestrict K[X] (RatFunc K) L B σ
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "divisor" => coverPrincipalFinsupp D

def firstRoundedNumeratorPrefix (g : B) : ℕ → B
  | 0 => 1
  | j+1 => g * σf (firstRoundedNumeratorPrefix g j)

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem firstRoundedNumeratorPrefix_product (g : B) (j : ℕ) :
    firstRoundedNumeratorPrefix D g j = ∏ i ∈ Finset.range j, (σf^i) g := by
  induction j with
  | zero => simp [firstRoundedNumeratorPrefix]
  | succ j ih =>
    rw [firstRoundedNumeratorPrefix,ih,map_prod,Finset.prod_range_succ',pow_zero,
      AlgEquiv.one_apply,mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [pow_succ',AlgEquiv.mul_apply]

def firstRoundedUnitPrefix (h : Lˣ) : ℕ → Lˣ
  | 0 => 1
  | j+1 => h * coverPrincipalDeckUnits D (firstRoundedUnitPrefix h j)

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem firstRoundedPrefix_read (g : B) (c : K[X]) (h : Lˣ)
    (hr : ι g = algebraMap K[X] L c * (h : L)) (j : ℕ) :
    ι (firstRoundedNumeratorPrefix D g j) =
      algebraMap K[X] L (c^j) * (firstRoundedUnitPrefix D h j : L) := by
  have hc : σ (algebraMap K[X] L c) = algebraMap K[X] L c :=
    (AlgEquiv.restrictScalars K[X] σ).commutes c
  induction j with
  | zero => simp [firstRoundedNumeratorPrefix,firstRoundedUnitPrefix]
  | succ j ih =>
    rw [firstRoundedNumeratorPrefix,firstRoundedUnitPrefix,map_mul,
      algebraMap_galRestrict_apply K[X],ih,hr,pow_succ,map_mul,map_mul]
    simp only [map_pow,hc]
    change _ = _ * ((h : L) * σ (firstRoundedUnitPrefix D h j : L))
    ring

omit [DecidableEq K] [NeZero q] in
private theorem roundedPrincipal_mul (a b : Lˣ) : divisor (a*b) = divisor a + divisor b :=
  congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) a b)

omit [DecidableEq K] [NeZero q] in
private theorem roundedPrincipal_one : divisor (1 : Lˣ) = 0 :=
  congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
private theorem firstRoundedPrefix_sub (A C : V) (j : ℕ) :
    postNormPrefix D (A-C) j = postNormPrefix D A j - postNormPrefix D C j := by
  induction j with
  | zero => simp [postNormPrefix]
  | succ j ih => rw [postNormPrefix,ih,map_sub,postNormPrefix,postNormPrefix]; abel

omit [DecidableEq K] in
theorem firstRoundedPrefix_principal (h : Lˣ) (j : ℕ) :
    postNormPrefix D (divisor h) j = divisor (firstRoundedUnitPrefix D h j) := by
  induction j with
  | zero => rw [postNormPrefix,firstRoundedUnitPrefix,roundedPrincipal_one]
  | succ j ih =>
    rw [postNormPrefix,firstRoundedUnitPrefix,roundedPrincipal_mul,coverPrincipalFinsupp_deck,ih]

variable (hs : F.Separable) (t : K) (ht : F.IsRoot t)
local notation "p₀" => markedAffineCenter (q := q) hs t ht
local notation "U" => firstRamificationLift (q := q) hs t ht
local notation "mk" => postNormMark (q := q) hs t ht

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
private theorem firstRoundedPrefix_initial (j : ℕ) (p : P) :
    postNormPrefix D U j (.inl p) = (Finsupp.single p₀ j p : ℕ) := by
  have hf (a : ℕ) (p : P) :
      postNormPrefix D (Finsupp.single (.inr 0) 1) a (.inl p) = 0 := by
    induction a generalizing p with
    | zero => rfl
    | succ a ih =>
      change (Finsupp.single (.inr 0) 1 : V) (.inl p) + (deck _ : V) (.inl p) = _
      rw [coverPrincipalFinsuppDeck_apply]
      change (Finsupp.single (.inr 0) 1 : V) (.inl p) +
        postNormPrefix D (Finsupp.single (.inr 0) 1) a
          (.inl (coverGaloisPlacePullback (A := K[X]) σ p)) = _
      rw [ih]
      simp
  have hm (a : ℕ) : postNormPrefix D mk a = (a : ℤ) • mk := by
    induction a with
    | zero => simp [postNormPrefix]
    | succ a ih =>
      rw [postNormPrefix,ih,map_zsmul,postNormMark_deck D hs t ht,Nat.cast_succ,add_smul,one_smul,add_comm]
  change postNormPrefix D (mk - Finsupp.single (.inr 0) 1) j (.inl p) = _
  rw [firstRoundedPrefix_sub,sub_apply,hm,hf,sub_zero]
  by_cases h : p = p₀
  · subst p
    simp [postNormMark]
  · have H : (Sum.inl p₀ : CoverPrincipalPlace F q) ≠ .inl p := fun h' => h (Sum.inl_injective h').symm
    rw [Finsupp.single_eq_of_ne h]
    have he : mk (.inl p) = 0 := Finsupp.single_eq_of_ne (Ne.symm H)
    rw [smul_apply,he,smul_zero]
    rfl

omit [DecidableEq K] in
theorem firstRoundedPrefix_affine (h : Lˣ) (j : ℕ) (p : P) :
    postNormPrefix D (U-divisor h) j (.inl p) =
      (Finsupp.single p₀ j p : ℕ) - ord (firstRoundedUnitPrefix D h j : L) p := by
  rw [firstRoundedPrefix_sub,sub_apply,firstRoundedPrefix_initial D hs t ht,
    firstRoundedPrefix_principal,coverPrincipalFinsupp_apply,coverPrincipalCoeff]

def roundedOrbitExponents (Z : V) : P →₀ ℕ :=
  (Finsupp.comapDomain Sum.inl Z Sum.inl_injective.injOn).mapRange Int.toNat rfl

omit [DecidableEq K] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem roundedOrbitExponents_apply (Z : V) (hZ : 0 ≤ Z) (p : P) :
    (roundedOrbitExponents Z p : ℤ) = Z (.inl p) := by
  exact Int.toNat_of_nonneg (hZ (.inl p))

omit [DecidableEq K] [NeZero q] in
private theorem roundedOrder_mul (x y : L) (hx : x ≠ 0) (hy : y ≠ 0) (p : P) :
    ord (x*y) p = ord x p + ord y p := by
  unfold coverAffinePrincipalCoeff
  rw [map_mul,WithZero.log_mul ((_root_.map_ne_zero (p.valuation L)).mpr hx)
    ((_root_.map_ne_zero (p.valuation L)).mpr hy),neg_add]

omit [DecidableEq K] in
private theorem firstRoundedPrefix_order_iff (g x : B) (c : K[X]) (hc : c ≠ 0)
    (h : Lˣ) (hr : ι g = algebraMap K[X] L c * (h : L)) (hx : x ≠ 0) (j : ℕ) :
    firstRoundedNumeratorPrefix D g j * x ∈ (Ideal.span {algebraMap K[X] B (c^j)}) * (p₀).asIdeal^j ↔
      ∀ p : P, (Finsupp.single p₀ j p : ℤ) ≤
        ord (firstRoundedUnitPrefix D h j : L) p + ord (ι x) p := by
  let a := firstRoundedUnitPrefix D h j
  let b := firstRoundedNumeratorPrefix D g j
  let C := algebraMap K[X] L (c^j)
  have hcL : C ≠ 0 := basePolynomial_map_ne_zero (pow_ne_zero _ hc)
  have hxL : ι x ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).mpr hx
  have hz : (a : L) * ι x ≠ 0 := mul_ne_zero a.ne_zero hxL
  have Hb : ι b = C * a := firstRoundedPrefix_read D g c h hr j
  have H (y : B) : algebraMap K[X] B (c^j) * y = b*x ↔ ι y = (a : L) * ι x := by
    rw [← (IsFractionRing.injective B L).eq_iff,map_mul,map_mul,Hb,mul_assoc,
      ← IsScalarTower.algebraMap_apply K[X] B L]
    exact ⟨mul_left_cancel₀ hcL, congrArg (C * ·)⟩
  rw [Ideal.mem_span_singleton_mul]
  change (∃ y ∈ (p₀).asIdeal^j, _) ↔ _
  constructor
  · rintro ⟨y,hy,hy'⟩
    rw [H] at hy'
    have hyn : y ≠ 0 := by
      intro hh
      rw [hh,map_zero] at hy'
      exact hz hy'.symm
    rw [← effectiveAffineIdeal_single_exponent,effectiveAffineIdeal_mem_iff_orders] at hy
    intro p
    have H' := (hy.resolve_left hyn) p
    rwa [hy',roundedOrder_mul _ _ a.ne_zero hxL] at H'
  · intro hm
    have hi : IsIntegral K[X] ((a : L) * ι x) :=
      (coverAffine_integral_iff_nonnegative_orders _ hz).mpr (fun p => by
        rw [roundedOrder_mul _ _ a.ne_zero hxL]
        exact (Int.natCast_nonneg _).trans (hm p))
    obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp hi
    refine ⟨y,?_,(H y).mpr hy⟩
    rw [← effectiveAffineIdeal_single_exponent,effectiveAffineIdeal_mem_iff_orders]
    refine Or.inr fun p => ?_
    rw [hy,roundedOrder_mul _ _ a.ne_zero hxL]
    exact hm p

omit [DecidableEq K] in
theorem firstRoundedOrbitIdeal_membership (g x : B) (c : K[X]) (hc : c ≠ 0)
    (h : Lˣ) (hr : ι g = algebraMap K[X] L c * (h : L)) :
    x ∈ effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (U-divisor h))) ↔
      ∀ j : Fin q, firstRoundedNumeratorPrefix D g j.val * x ∈
        (Ideal.span {algebraMap K[X] B (c^j.val)}) * (p₀).asIdeal^j.val := by
  by_cases hx : x = 0
  · subst x
    simp
  have hZ := postNormOrbitMaximum_nonnegative D (U-divisor h)
  rw [effectiveAffineIdeal_mem_iff_orders,or_iff_right hx]
  simp_rw [firstRoundedPrefix_order_iff D hs t ht g x c hc h hr hx]
  simp only [roundedOrbitExponents_apply _ hZ,postNormOrbitMaximum_apply,firstRoundedPrefix_affine]
  constructor
  · intro H j p
    have H' := Finset.le_sup' (fun i => ((Finsupp.single p₀ i p : ℕ) : ℤ) -
      ord (firstRoundedUnitPrefix D h i : L) p) (Finset.mem_range.mpr j.isLt)
    linarith [H p]
  · intro H p
    apply Finset.sup'_le
    intro j hj
    have H' := H ⟨j,Finset.mem_range.mp hj⟩ p
    linarith

end
end PrimeFieldFactorization.RiemannRoch
