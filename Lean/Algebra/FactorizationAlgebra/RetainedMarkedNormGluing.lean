module

public import FactorizationAlgebra.RetainedFiniteNormLattice

/-! The proof-side split action and the branch solver's local scale
are related by actual Hilbert 90, using the genuinely transported
norm and deck. The local conjugator determines an integral order
shift at each marked point; changing the verifier divisor at these
deck-fixed points leaves its N0 identity and all away bounds intact. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

private theorem markedGluing_twist_norm {k L : Type} [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L] (σ : L ≃ₐ[k] L) (q : ℕ)
    (ho : orderOf σ = q) (hc : Nat.card (L ≃ₐ[k] L) = q) (x : L) :
    n4Twist σ x q = algebraMap k L (Algebra.norm k x) := by
  classical
  have hi : Function.Injective (fun j : Fin q => σ^j.val) := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
    · simp [ho]
    · simp [ho]
  have hb : Function.Bijective (fun j : Fin q => σ^j.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]⟩
  let e := Equiv.ofBijective _ hb
  rw [Algebra.norm_eq_prod_automorphisms]
  change (∏ i ∈ Finset.range q, (σ^i) x) = _
  rw [← Fin.prod_univ_eq_prod_range]
  exact Fintype.prod_equiv e _ _ fun _ => rfl

section Local

variable {K : Type} [Field K] (F : K[X]) (n : ℕ) (t ζ : K) (hp : IsPrimitiveRoot ζ (n+1))
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [Fact (Irreducible (branchLocalEquation F (n+1) t))]

local notation "L" => CoverFunctionField F (n+1)
local notation "Lₜ" => BranchLocalField F (n+1) t
local notation "Bₜ" => LaurentSeries K
local notation "ι" => branchCoverMap F (n+1) t
local notation "σ" => coverKummerGenerator F (n+1) ζ hp.pow_eq_one
local notation "τ" => branchLocalDeck F (n+1) t ζ hp.pow_eq_one
local notation "κₜ" => algebraMap Bₜ Lₜ

local instance : FiniteDimensional Bₜ Lₜ :=
  Module.Finite.of_basis (branchLocalPowerBasis F (n+1) t)

local instance : FiniteDimensional (RatFunc K) L :=
  (AdjoinRoot.powerBasis' (monic_X_pow_sub_C _ (Nat.succ_ne_zero n))).finite

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
/-- The selected normalized local deck actually generates the local
Galois group. Its primitive constant is the same one as globally. -/
theorem markedGluing_localGenerator : ∀ g : Lₜ ≃ₐ[Bₜ] Lₜ, g ∈ Subgroup.zpowers τ := by
  let η := infinityConst (K := K) ζ
  have hι : Function.Injective (infinityConst (K := K)) :=
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ)).comp PowerSeries.C_injective
  have hη : IsPrimitiveRoot η (n+1) := hp.map_of_injective (f := infinityConst) hι
  let E := autAdjoinRootXPowSubCEquiv
    ⟨η,(mem_primitiveRoots (Nat.succ_pos n)).mpr hη⟩ (Fact.out : Irreducible (branchLocalEquation F (n+1) t))
  intro g
  obtain ⟨u,rfl⟩ := E.surjective g
  obtain ⟨m,_,hu⟩ := hη.eq_pow_of_pow_eq_one ((mem_rootsOfUnity' _ _).mp u.property)
  let v : rootsOfUnity (n+1) Bₜ := rootsOfUnity.mkOfPowEq η hη.pow_eq_one
  have h : v ^ m = u := by
    apply Subtype.ext
    apply Units.ext
    simpa [v] using hu
  refine ⟨(m:ℤ),?_⟩
  change τ^(m:ℤ) = E u
  rw [zpow_natCast]
  change (E v)^m = E u
  rw [← map_pow,h]

private theorem markedGluing_twist_map (a : L) (j : ℕ) :
    ι (n4Twist σ a j) = n4Twist τ (ι a) j := by
  induction j with
  | zero => simp [n4Twist]
  | succ j ih =>
    rw [n4Twist_succ,n4Twist_succ,map_mul,branchCoverMap_deck,ih]

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [Fact (Irreducible (branchLocalEquation F (n+1) t))] in
private theorem markedGluing_deckPow_map (x : L) (j : ℕ) :
    ι ((σ^j) x) = (τ^j) (ι x) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,branchCoverMap_deck,ih]

include hp in
/-- Norm base change for this actual local field, embedding and
generator. Do not assume a comparison of the two norms. -/
theorem markedGluing_norm_map (x : L) :
    Algebra.norm Bₜ (ι x) = branchRatFuncMap t (Algebra.norm (RatFunc K) x) := by
  let _ : IsGalois (RatFunc K) L :=
    (coverKummer_galois_degree F (Nat.succ_ne_zero n) Fact.out ζ hp).1
  let _ : IsGalois Bₜ Lₜ := branchLocal_galois F (n+1) t ζ hp
  have hg : Nat.card (L ≃ₐ[RatFunc K] L) = n+1 :=
    (IsGalois.card_aut_eq_finrank (RatFunc K) L).trans
      (coverKummer_galois_degree F (Nat.succ_ne_zero n) Fact.out ζ hp).2
  have hl : Nat.card (Lₜ ≃ₐ[Bₜ] Lₜ) = n+1 :=
    (IsGalois.card_aut_eq_finrank Bₜ Lₜ).trans (branchLocal_degree F (n+1) t)
  have ho : orderOf σ = n+1 :=
    (orderOf_eq_card_of_forall_mem_zpowers (coverKummer_selected_generator F Fact.out ζ hp)).trans hg
  have ho' : orderOf τ = n+1 :=
    (orderOf_eq_card_of_forall_mem_zpowers (markedGluing_localGenerator F n t ζ hp)).trans hl
  apply (κₜ).injective
  rw [← markedGluing_twist_norm τ (n+1) ho' hl, ← markedGluing_twist_map F n t ζ hp,
    markedGluing_twist_norm σ (n+1) ho hg, AdjoinRoot.algebraMap_eq, branchCoverMap_of]

/-- The literal cyclic split action extends to the actual local
representation, term-by-term and at the same input x. -/
theorem markedGluing_split_map (a : L) (c : Fin (n+1) → L) (x : L) :
    ι (n4SplitAct σ a c x) =
      n4SplitAct τ (ι a) (fun j => ι (c j)) (ι x) := by
  rw [n4SplitAct_apply,n4SplitAct_apply,map_sum]
  simp only [map_mul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [markedGluing_twist_map F n t ζ hp, markedGluing_deckPow_map F n t ζ hp]

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] in
private theorem markedGluing_twist_conjugate (a r : Lₜ) (s : Lₜˣ)
    (h : a = (s : Lₜ) * r / τ (s : Lₜ)) (j : ℕ) :
    n4Twist τ a j = (s : Lₜ) * n4Twist τ r j / (τ^j) (s : Lₜ) := by
  induction j with
  | zero => simp [n4Twist,s.ne_zero]
  | succ j ih =>
    rw [n4Twist_succ,n4Twist_succ,ih,pow_succ',AlgEquiv.mul_apply,h,map_div₀,map_mul]
    have hs : τ (s : Lₜ) ≠ 0 := (map_ne_zero τ).mpr s.ne_zero
    field_simp [hs]

/-- Hilbert 90 supplies the conjugator from equality of the actual
norms; no local action agreement is an input. Sign is s/τ(s),
so the conjugated action preserves s times any invariant lattice. -/
theorem markedGluing_localConjugate (a : L) (r : Lₜ)
    (hr : Algebra.norm Bₜ r = branchRatFuncMap t (Algebra.norm (RatFunc K) a))
    (ha : a ≠ 0) :
    ∃ s : Lₜˣ, ∀ (c : Fin (n+1) → L) (x : L),
      ι (n4SplitAct σ a c x) = (s : Lₜ) *
        n4SplitAct τ r (fun j => ι (c j)) (ι x / (s : Lₜ)) := by
  let _ : IsGalois Bₜ Lₜ := branchLocal_galois F (n+1) t ζ hp
  have hg := markedGluing_localGenerator F n t ζ hp
  let _ : IsCyclic (Lₜ ≃ₐ[Bₜ] Lₜ) := ⟨⟨τ,hg⟩⟩
  have hna : Algebra.norm Bₜ (ι a) ≠ 0 := Algebra.norm_ne_zero_iff.mpr ((map_ne_zero ι).mpr ha)
  have hnorm : Algebra.norm Bₜ (ι a / r) = 1 := by
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,hr,← markedGluing_norm_map F n t ζ hp]
    exact mul_inv_cancel₀ hna
  obtain ⟨s,hs⟩ := groupCohomology.exists_div_of_norm_eq_one hg hnorm
  have hr0 : r ≠ 0 := Algebra.norm_ne_zero_iff.mp (by rwa [hr, ← markedGluing_norm_map F n t ζ hp])
  have he : ι a = (s : Lₜ) * r / τ (s : Lₜ) := by
    have hs0 : τ (s : Lₜ) ≠ 0 := (map_ne_zero τ).mpr s.ne_zero
    exact (eq_div_iff hs0).2 (by
      have hh := (div_eq_div_iff hs0 hr0).1 hs
      exact hh.symm)
  refine ⟨s,fun c x => ?_⟩
  rw [markedGluing_split_map F n t ζ hp,n4SplitAct_apply,n4SplitAct_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [markedGluing_twist_conjugate F n t ζ hp _ r s he,map_div₀]
  ring

end Local

section Adjust

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d)
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "P" => CoverPrincipalPlace F (n+1)

variable {T : Type} [Fintype T]
variable (hs : F.Separable) (t : T → K) (ht : ∀ j, F.IsRoot (t j))

/-- The correction is supported at precisely the named branch
positions where it changes the previous D₀ value. -/
def markedGluing_adjust (E₀ : V) (m : T → ℤ) : V :=
  E₀ + ∑ j : T, Finsupp.single (Sum.inl (markedAffineCenter hs (t j) (ht j)))
    (-m j - E₀ (.inl (markedAffineCenter hs (t j) (ht j))))

omit [DecidableEq K] in
/-- Finite marked changes are invariant under the genuine deck,
so the global N0 identity is unchanged, with the original split unit. -/
theorem markedGluing_adjust_N0 (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀)) (m : T → ℤ) :
    E = coverPrincipalFinsupp D a +
      (markedGluing_adjust hs t ht E₀ m - deck (markedGluing_adjust hs t ht E₀ m)) := by
  unfold markedGluing_adjust
  rw [map_add,map_sum]
  have h (j : T) : deck (Finsupp.single (Sum.inl (markedAffineCenter hs (t j) (ht j)))
      (-m j - E₀ (.inl (markedAffineCenter hs (t j) (ht j))))) =
      Finsupp.single (Sum.inl (markedAffineCenter hs (t j) (ht j)))
        (-m j - E₀ (.inl (markedAffineCenter hs (t j) (ht j)))) := by
    let p : P := Sum.inl (markedAffineCenter hs (t j) (ht j))
    have he : coverPrincipalDeckEquiv D p = p := by
      rw [coverPrincipalDeckEquiv_apply]
      exact congrArg Sum.inl (branchGlobalPlace_deck_fixed F (n+1) (t j) _ (ht j) _ D.zeta D.zeta_pow_eq_one)
    change Finsupp.domCongr (coverPrincipalDeckEquiv D).symm (Finsupp.single p _) = Finsupp.single p _
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single,(Equiv.symm_apply_eq _).mpr he.symm]
  simp_rw [h]
  rw [hN0]
  abel

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem markedGluing_adjust_off (E₀ : V) (m : T → ℤ) (p : P)
    (h : ∀ j : T, p ≠ Sum.inl (markedAffineCenter hs (t j) (ht j))) :
    markedGluing_adjust hs t ht E₀ m p = E₀ p := by
  classical
  simp [markedGluing_adjust,sum_apply,Finsupp.single_eq_of_ne,h]

omit [DecidableEq K] in
theorem markedGluing_adjust_at (E₀ : V) (m : T → ℤ)
    (hinj : Function.Injective t) (j : T) :
    markedGluing_adjust hs t ht E₀ m (.inl (markedAffineCenter hs (t j) (ht j))) = -m j := by
  classical
  let p (i : T) : P := Sum.inl (markedAffineCenter hs (t i) (ht i))
  have hi : Function.Injective p := by
    intro i k he
    have hh := congrArg (fun (v : HeightOneSpectrum (CoverAffineIntegral F (n+1))) =>
      v.asIdeal.under K[X]) (Sum.inl_injective he)
    rw [markedAffineCenter_under,markedAffineCenter_under] at hh
    have hp : (X-C (t i) : K[X]) ∣ X-C (t k) := by
      apply Ideal.mem_span_singleton.mp
      change X-C (t k) ∈ affineBaseIdeal (X-C (t i))
      rw [hh]
      exact Ideal.subset_span (by simp)
    apply hinj
    have H := (dvd_iff_isRoot.mp hp)
    simpa [Polynomial.IsRoot, sub_eq_zero] using H
  unfold markedGluing_adjust
  change (E₀ + ∑ i : T, Finsupp.single (p i) (-m i - E₀ (p i))) (p j) = -m j
  rw [add_apply,sum_apply,Finset.sum_eq_single j]
  · rw [Finsupp.single_eq_same]; abel
  · intro i _ h
    exact Finsupp.single_eq_of_ne (hi.ne h.symm)
  · simp

end Adjust

section Valuation

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "ord" => coverAffinePrincipalCoeff F (n+1)
local notation "κ" => algebraMap (RatFunc K) L

local instance : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) L

local instance : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

private theorem markedGluing_affineMul (p : HeightOneSpectrum B)
    {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord (x*y) p = ord x p + ord y p := by
  let v := p.valuation L
  change -log (v (x*y)) = -log (v x) + -log (v y)
  rw [map_mul, log_mul ((map_ne_zero v).mpr hx) ((map_ne_zero v).mpr hy), neg_add]

private theorem markedGluing_affinePow (p : HeightOneSpectrum B)
    {x : L} (hx : x ≠ 0) (m : ℕ) :
    ord (x^m) p = (m : ℤ) * ord x p := by
  induction m with
  | zero => simp [coverAffinePrincipalCoeff]
  | succ m ih => rw [pow_succ,markedGluing_affineMul p (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

private theorem markedGluing_affineInv (p : HeightOneSpectrum B) (x : L) :
    ord (x⁻¹) p = -ord x p := by
  unfold coverAffinePrincipalCoeff
  rw [map_inv₀,log_inv]

private theorem markedGluing_laurentInv {k : Type} [Field k]
    {x : LaurentSeries k} (hx : x ≠ 0) :
    (x⁻¹).order = -x.order := by
  have H := HahnSeries.order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,HahnSeries.order_one] at H
  omega

variable (hs : F.Separable) (t : K) (ht : F.IsRoot t)
local notation "p₀" => markedAffineCenter (q := (n+1)) hs t ht

private theorem markedGluing_basePolynomial (f : K[X]) (hf : f ≠ 0) :
    ord (coverPolynomial F (n+1) f) p₀ = ((n+1 : ℕ) : ℤ) * (branchPolynomialMap t f).order := by
  obtain ⟨g,hg,hndvd⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf t
  have hgt : g.eval t ≠ 0 := fun h => hndvd (dvd_iff_isRoot.mpr h)
  have he (f' : K[X]) : coverPolynomial F (n+1) f' =
      algebraMap B L (algebraMap K[X] B f') := by
    rw [← IsScalarTower.algebraMap_apply K[X] B L,
      IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
    rfl
  have hgm : algebraMap K[X] B g ∉ (p₀).asIdeal := by
    change g ∉ (p₀).asIdeal.under K[X]
    rw [markedAffineCenter_under]
    exact fun h => hndvd (Ideal.mem_span_singleton.mp h)
  have hgzero : ord (coverPolynomial F (n+1) g) p₀ = 0 := by
    unfold coverAffinePrincipalCoeff
    rw [he,((p₀).valuation_eq_one_iff_notMem (K := L)).mpr hgm,log_one,neg_zero]
  let gu := branchDenominatorUnit t g hgt
  have hgs : branchPolynomialMap t g ≠ 0 := by
    rw [branchPolynomialMap_apply,← branchDenominatorUnit_coe t g hgt]
    exact (gu.isUnit.map infinityPS).ne_zero
  have hgord : (branchPolynomialMap t g).order = 0 := by
    rw [branchPolynomialMap_apply,← branchDenominatorUnit_coe t g hgt,
      laurent_order_of_powerSeries _ gu.ne_zero, PowerSeries.order_zero_of_isUnit gu.isUnit]
    rfl
  have hlin : branchPolynomialMap t (X-C t) = infinityPS (PowerSeries.X : PowerSeries K) := by
    rw [branchPolynomialMap_apply]
    change infinityPS (↑((X-C t).taylor t) : PowerSeries K) = _
    rw [Polynomial.taylor_apply,Polynomial.sub_comp,X_comp,C_comp,add_sub_cancel_right,Polynomial.coe_X]
  have hlinord : (branchPolynomialMap t (X-C t)).order = 1 := by
    rw [hlin,laurent_order_of_powerSeries _ PowerSeries.X_ne_zero,PowerSeries.order_X]
    rfl
  have hcover (f' : K[X]) (hf' : f' ≠ 0) : coverPolynomial F (n+1) f' ≠ 0 :=
    (map_ne_zero κ).mpr (RatFunc.algebraMap_ne_zero hf')
  change f = (X-C t) ^ f.rootMultiplicity t * g at hg
  conv_lhs => rw [hg]
  conv_rhs => rw [hg]
  rw [show coverPolynomial F (n+1) ((X-C t) ^ f.rootMultiplicity t * g) =
      (coverPolynomial F (n+1) (X-C t)) ^ f.rootMultiplicity t * coverPolynomial F (n+1) g by
      exact map_mul ((κ).comp (algebraMap K[X] (RatFunc K))) _ _ |>.trans
        (congrArg (fun z => z * coverPolynomial F (n+1) g)
          (map_pow ((κ).comp (algebraMap K[X] (RatFunc K))) _ _)),
    markedGluing_affineMul p₀ (pow_ne_zero _ (hcover _ (X_sub_C_ne_zero t)))
      (hcover g (fun h => hgt (by simp [h]))),
    markedGluing_affinePow p₀ (hcover _ (X_sub_C_ne_zero t)), hgzero,add_zero]
  rw [map_mul,map_pow,HahnSeries.order_mul
      (pow_ne_zero _ ((map_ne_zero_iff _ (branchPolynomialMap_injective t)).mpr (X_sub_C_ne_zero t))) hgs,
    HahnSeries.order_pow,hlinord,hgord,add_zero, nsmul_eq_mul,mul_one]
  rw [show ord (coverPolynomial F (n+1) (X-C t)) p₀ = (↑(n+1) : ℤ) from markedLinear_global_order hs t ht]
  ring

/-- On the base rational functions the global marked ordinate is
exactly q times the Laurent order in X=t+z. Both numerator and
denominator are included, so the comparison applies to poles. -/
theorem markedGluing_baseOrder (x : RatFunc K) (hx : x ≠ 0) :
    ord (κ x) p₀ = ((n+1 : ℕ) : ℤ) * (branchRatFuncMap t x).order := by
  let a := x.num
  let b := x.denom
  have hn : a ≠ 0 := RatFunc.num_ne_zero hx
  have hd : b ≠ 0 := x.denom_ne_zero
  have hv : x = algebraMap K[X] (RatFunc K) a / algebraMap K[X] (RatFunc K) b :=
    x.num_div_denom.symm
  have hc (z : K[X]) (hz : z ≠ 0) : coverPolynomial F (n+1) z ≠ 0 :=
    (map_ne_zero κ).mpr (RatFunc.algebraMap_ne_zero hz)
  have hb (z : K[X]) (hz : z ≠ 0) : branchPolynomialMap t z ≠ 0 :=
    (map_ne_zero_iff _ (branchPolynomialMap_injective t)).mpr hz
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  rw [div_eq_mul_inv,map_mul,map_inv₀, map_mul,map_inv₀,branchRatFuncMap_poly,branchRatFuncMap_poly,
    HahnSeries.order_mul (hb a hn) (inv_ne_zero (hb b hd)), markedGluing_laurentInv (hb b hd)]
  change ord (coverPolynomial F (n+1) a * (coverPolynomial F (n+1) b)⁻¹) p₀ = _
  rw [markedGluing_affineMul p₀ (hc a hn) (inv_ne_zero (hc b hd)),
    markedGluing_affineInv,markedGluing_basePolynomial hs t ht a hn,markedGluing_basePolynomial hs t ht b hd]
  ring

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "divisor" => coverPrincipalFinsupp D

private theorem markedGluing_principal_fixed (a : Lˣ) :
    divisor (coverPrincipalDeckUnits D a) (.inl p₀) = divisor a (.inl p₀) := by
  rw [coverPrincipalFinsupp_deck,coverPrincipalFinsuppDeck_apply]
  have he : coverPrincipalDeckIndex D (Sum.inl p₀) = Sum.inl p₀ := by
    exact congrArg Sum.inl (branchGlobalPlace_deck_fixed F (n+1) t _ ht _ D.zeta D.zeta_pow_eq_one)
  rw [he]

private theorem markedGluing_twist_order (a : Lˣ) (j : ℕ) :
    ord (n4Twist σ (a : L) j) p₀ = (j : ℤ) * ord (a : L) p₀ := by
  induction j generalizing a with
  | zero => simp [n4Twist,coverAffinePrincipalCoeff]
  | succ j ih =>
    have H (x : L) : σ (n4Twist σ x j) = n4Twist σ (σ x) j := by
      unfold n4Twist
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      rw [← AlgEquiv.mul_apply,← AlgEquiv.mul_apply,← pow_succ,← pow_succ']
    rw [n4Twist_succ,H,markedGluing_affineMul p₀ a.ne_zero]
    · change ord (a : L) p₀ + ord (n4Twist σ (↑(coverPrincipalDeckUnits D a)) j) p₀ = _
      rw [ih]
      have he := markedGluing_principal_fixed hs t ht D a
      change ord (↑(coverPrincipalDeckUnits D a)) p₀ = ord (a : L) p₀ at he
      rw [he,Nat.cast_succ,add_mul,one_mul,add_comm]
    · exact n4Twist_ne_zero σ (coverPrincipalDeckUnits D a) j

include D in
/-- The order through the actual branch embedding is the Laurent
order of its local norm. The residue degree is one at this mark,
and cancellation of q comes from the proved ramification and
deck-fixed global valuation, not a local-order agreement input. -/
theorem markedGluing_order_map [Fact (Irreducible (branchLocalEquation F (n+1) t))]
    (a : Lˣ) :
    ord (a : L) p₀ =
      (Algebra.norm (LaurentSeries K) (branchCoverMap F (n+1) t (a : L))).order := by
  rw [markedGluing_norm_map F n t D.zeta (splitInfinity_primitive D)]
  have hn := markedGluing_baseOrder (n := n) hs t ht (Algebra.norm (RatFunc K) (a : L))
    (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
  rw [← markedGluing_twist_norm σ (n+1) (n4Cover_order D) (n4Cover_card D),
    markedGluing_twist_order hs t ht D] at hn
  exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n) hn


private theorem markedGluing_normOrderDiv {k M : Type} [Field k] [Field M]
    [Algebra (LaurentSeries k) M] [FiniteDimensional (LaurentSeries k) M]
    {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) :
    (Algebra.norm (LaurentSeries k) (x/y)).order =
      (Algebra.norm (LaurentSeries k) x).order - (Algebra.norm (LaurentSeries k) y).order := by
  have hx' := (Algebra.norm_ne_zero_iff (R := LaurentSeries k)).mpr hx
  have hy' := (Algebra.norm_ne_zero_iff (R := LaurentSeries k)).mpr hy
  rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,HahnSeries.order_mul hx' (inv_ne_zero hy'),
    markedGluing_laurentInv hy',sub_eq_add_neg]

/-- At one genuine mark, the verifier conjugator determines the
correct signed cutoff for the global action. The remaining local
input is stability of the normalized operator on its order-zero
lattice; no preservation in a postulated global frame is assumed. -/
theorem markedGluing_localCutoff [Fact (Irreducible (branchLocalEquation F (n+1) t))]
    (a : Lˣ) (r : BranchLocalField F (n+1) t)
    (hr : Algebra.norm (LaurentSeries K) r = branchRatFuncMap t (Algebra.norm (RatFunc K) (a : L)))
    (c : Fin (n+1) → L)
    (hlocal : ∀ z : BranchLocalField F (n+1) t,
      (z = 0 ∨ 0 ≤ (Algebra.norm (LaurentSeries K) z).order) →
      let u := n4SplitAct (branchLocalDeck F (n+1) t D.zeta D.zeta_pow_eq_one) r
        (fun j => branchCoverMap F (n+1) t (c j)) z
      u = 0 ∨ 0 ≤ (Algebra.norm (LaurentSeries K) u).order) :
    ∃ m : ℤ, ∀ x : L, (x = 0 ∨ m ≤ ord x p₀) →
      let y := n4SplitAct σ (a : L) c x
      y = 0 ∨ m ≤ ord y p₀ := by
  let L' := BranchLocalField F (n+1) t
  let _ : FiniteDimensional (LaurentSeries K) L' :=
    Module.Finite.of_basis (branchLocalPowerBasis F (n+1) t)
  let e := branchCoverMap F (n+1) t
  let A := n4SplitAct σ (a : L) c
  let A' := n4SplitAct (branchLocalDeck F (n+1) t D.zeta D.zeta_pow_eq_one) r (fun j => e (c j))
  obtain ⟨s,hconj⟩ := markedGluing_localConjugate F n t D.zeta (splitInfinity_primitive D)
    (a : L) r hr a.ne_zero
  let m := (Algebra.norm (LaurentSeries K) (s : L')).order
  refine ⟨m,fun x hx => ?_⟩
  by_cases hx0 : x = 0
  · exact Or.inl (by change A x = 0; simp [hx0])
  by_cases hy0 : A x = 0
  · exact Or.inl hy0
  have hcompare (v : L) (hv : v ≠ 0) :
      (Algebra.norm (LaurentSeries K) (e v / (s : L'))).order = ord v p₀ - m := by
    rw [markedGluing_normOrderDiv ((map_ne_zero e).mpr hv) s.ne_zero]
    have H := markedGluing_order_map hs t ht D (Units.mk0 v hv)
    change ord v p₀ = (Algebra.norm (LaurentSeries K) (e v)).order at H
    exact congrArg (fun z : ℤ => z - m) H.symm
  have hprior : 0 ≤ (Algebra.norm (LaurentSeries K) (e x / (s : L'))).order := by
    rw [hcompare x hx0,sub_nonneg]
    exact hx.resolve_left hx0
  have he : A' (e x / (s : L')) = e (A x) / (s : L') := by
    apply (eq_div_iff s.ne_zero).mpr
    rw [mul_comm]
    exact (hconj c x).symm
  have hpost : A' (e x / (s : L')) = 0 ∨
      0 ≤ (Algebra.norm (LaurentSeries K) (A' (e x / (s : L')))).order :=
    hlocal _ (Or.inr hprior)
  rw [he,or_iff_right (div_ne_zero ((map_ne_zero e).mpr hy0) s.ne_zero),
    hcompare (A x) hy0,sub_nonneg] at hpost
  exact Or.inr hpost


end Valuation

section GlobalGluing

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d)
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one

variable {T : Type} [Fintype T] (t : T → K) (G : RatFunc K)
variable (source : ∀ j, MarkedBranchSource F (n+1) G (t j))

omit [DecidableEq K] in
private theorem normFiniteMatchedBasis_membership (E₀ : V) (hs : F.Separable)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (j : Fin (n+1)) :
    let x := normFiniteMatchedBasis D E₀ hs hq j
    x = 0 ∨ ∀ p : HeightOneSpectrum (CoverAffineIntegral F (n+1)),
      -E₀ (.inl p) ≤ coverAffinePrincipalCoeff F (n+1) x p := by
  let req := normFiniteMatchedRequirement E₀
  let bs := affineIdealBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    (correctedAffineIdeal req) (effectiveAffineIdeal_ne_bot _)
  let cols := affineIdealFractionBasis bs (affineNegativeDenominator req)
  have he : ⇑(normFiniteMatchedBasis D E₀ hs hq) = cols := by
    unfold normFiniteMatchedBasis
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank']
    rfl
  change normFiniteMatchedBasis D E₀ hs hq j = 0 ∨ ∀ p, _
  rw [he]
  have H := (correctedAffineIdeal_fraction_iff req (cols j)).mpr
    ⟨(bs j).val,(bs j).property,rfl⟩
  simpa only [req,normFiniteMatchedRequirement_apply] using H

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem markedGluing_cover_marks (hs : F.Separable) (hprod : F = ∏ j, (X-C (t j)))
    (p : HeightOneSpectrum (CoverAffineIntegral F (n+1)))
    (hp : actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) ≠ 0) :
    ∃ j, p = markedAffineCenter hs (t j) (source j).isRoot := by
  classical
  by_contra hn
  push Not at hn
  apply hp
  unfold actualBranchDivisor
  rw [sum_apply]
  apply Finset.sum_eq_zero
  intro r _
  have hr : F.IsRoot r.val := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp r.property)
  have he : ∃ j, r.val = t j := by
    have H : (∏ j, (X-C (t j))).eval r.val = 0 :=
      (congrArg (Polynomial.eval r.val) hprod).symm.trans hr
    rw [eval_prod] at H
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp H
    exact ⟨j,by simpa [sub_eq_zero] using hj⟩
  obtain ⟨j,hj⟩ := he
  have eqCenter {u v : K} (h : u = v) (hu : F.IsRoot u) (hv : F.IsRoot v) :
      markedAffineCenter (q := (n+1)) hs u hu = markedAffineCenter hs v hv := by
    subst v
    rfl
  have H : p ≠ markedAffineCenter (q := (n+1)) hs r.val hr :=
    fun he => hn j (he.trans (eqCenter hj hr (source j).isRoot))
  exact Finsupp.single_eq_of_ne (Sum.inl_injective.ne H)

omit [DecidableEq K] in
/-- Glue all actual marked cutoffs with the proved affine away
bound to obtain a global polynomial matrix, for the same selected
cyclic coefficients and a permissible verifier-only change to D₀.
The remaining local hypothesis is norm-order stability of the
normalized solver action; neither global order equality nor marked
membership of the global action is a supplied premise. -/
theorem markedGluing_polynomialMatrix (E E₀ : V) (a : Lˣ)
    (hN0 : E = coverPrincipalFinsupp D a + (E₀ - deck E₀))
    (hG : Algebra.norm (RatFunc K) (a : L) = G)
    (hprime : (n+1).Prime) (hodd : Odd (n+1)) (hchar : ((n+1 : ℕ) : K) ≠ 0)
    (hs : F.Separable) (hprod : F = ∏ j, (X-C (t j))) (hinj : Function.Injective t)
    (c : Fin (n+1) → L)
    (hc : ∀ b : Fin (n+1), c b = 0 ∨ ∀ p : HeightOneSpectrum (CoverAffineIntegral F (n+1)),
      normFiniteRequirement D E hs b.val p ≤ coverAffinePrincipalCoeff F (n+1) (c b) p)
    (hlocal : ∀ j,
      letI : Fact (Irreducible (branchLocalEquation F (n+1) (t j))) :=
        ⟨branchLocal_irreducible F hprime (t j) hs (source j).isRoot⟩
      ∀ z : BranchLocalField F (n+1) (t j),
        (z = 0 ∨ 0 ≤ (Algebra.norm (LaurentSeries K) z).order) →
        let u := n4SplitAct (branchLocalDeck F (n+1) (t j) D.zeta D.zeta_pow_eq_one)
          (branchSourceScale hprime hs (source j)) (fun b => branchCoverMap F (n+1) (t j) (c b)) z
        u = 0 ∨ 0 ≤ (Algebra.norm (LaurentSeries K) u).order) :
    ∃ E₀' : V, E = coverPrincipalFinsupp D a + (E₀' - deck E₀') ∧
      (∀ j, E₀' (.inr j) = E₀ (.inr j)) ∧
      let basis := normFiniteMatchedBasis D E₀' hs hchar
      ∃ M : Matrix (Fin (n+1)) (Fin (n+1)) K[X],
        LinearMap.toMatrix basis basis (n4SplitAct σ (a : L) c) =
          M.map (algebraMap K[X] (RatFunc K)) := by
  let ht := fun j => (source j).isRoot
  have H (j : T) : ∃ m : ℤ, ∀ x : L,
      (x = 0 ∨ m ≤ coverAffinePrincipalCoeff F (n+1) x (markedAffineCenter hs (t j) (ht j))) →
      let y := n4SplitAct σ (a : L) c x
      y = 0 ∨ m ≤ coverAffinePrincipalCoeff F (n+1) y (markedAffineCenter hs (t j) (ht j)) := by
    let _ : Fact (Irreducible (branchLocalEquation F (n+1) (t j))) :=
      ⟨branchLocal_irreducible F hprime (t j) hs (ht j)⟩
    exact markedGluing_localCutoff hs (t j) (ht j) D a (branchSourceScale hprime hs (source j))
      ((branchSourceScale_norm hprime hs hodd hchar D.zeta D.zeta_pow_eq_one (source j)).trans (by rw [hG]))
      c (hlocal j)
  choose m hm using H
  let E₀' := markedGluing_adjust hs t ht E₀ m
  have hN0' : E = coverPrincipalFinsupp D a + (E₀' - deck E₀') :=
    markedGluing_adjust_N0 D hs t ht E E₀ a hN0 m
  refine ⟨E₀',hN0',fun j => markedGluing_adjust_off hs t ht E₀ m (.inr j) (by simp),?_⟩
  apply normFiniteSplitAct_matrix_of_marked D E E₀' hs hchar a hN0' c hc
  intro j p hp
  obtain ⟨i,rfl⟩ := markedGluing_cover_marks D t G source hs hprod p hp
  have he := markedGluing_adjust_at hs t ht E₀ m hinj i
  change E₀' (.inl (markedAffineCenter hs (t i) (ht i))) = -m i at he
  let x := normFiniteMatchedBasis D E₀' hs hchar j
  have hx : x = 0 ∨ ∀ p : HeightOneSpectrum (CoverAffineIntegral F (n+1)),
      -E₀' (.inl p) ≤ coverAffinePrincipalCoeff F (n+1) x p := by
    -- Basis columns belong to their exact finite affine fractional ideal.
    apply (normFiniteMatchedBasis_membership D E₀' hs hchar j)
  have hxc : x = 0 ∨ m i ≤ coverAffinePrincipalCoeff F (n+1) x (markedAffineCenter hs (t i) (ht i)) := by
    rcases hx with hzero | hx'
    · exact Or.inl hzero
    · exact Or.inr (by simpa [he] using hx' (markedAffineCenter hs (t i) (ht i)))
  simpa [he] using hm i x hxc

end GlobalGluing
end
end PrimeFieldFactorization.RiemannRoch
