module

public import FactorizationAlgebra.RetainedAffineFieldExtension
public import FactorizationAlgebra.RetainedFinitePlaceFrobenius
public import FactorizationAlgebra.AffineUnramifiedFiber

/-! Single-prime contraction on the literal scalar-extended Kummer
chart. This neither maps a sealed ideal nor constructs any support
for a divisor. -/

@[expose] public section

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ConstantPrimeComap
noncomputable section

open AffineFieldExtension (chartMap chartMap_base chartMap_y affineMap affineMap_base)

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {q : ℕ} [NeZero q]
local notation "φ" => algebraMap K E
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F q
local notation "L₀" => CoverFunctionField F₀ q
local notation "B" => CoverAffineIntegral F q
local notation "B₀" => CoverAffineIntegral F₀ q
local notation "A" => K[X]
local notation "A₀" => E[X]
local notation "Kx" => RatFunc K
local notation "Ex" => RatFunc E

variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]

omit [Fintype K] [Finite E] [NeZero q] in
theorem degree_ne_zero (hq : (q : K) ≠ 0) : (q : E) ≠ 0 := by
  rw [← map_natCast φ]
  exact (map_ne_zero φ).mpr hq

omit [Fintype K] [Finite E] [NeZero q] in
theorem mapped_primitive {z : K} (hz : IsPrimitiveRoot z q) :
    IsPrimitiveRoot (φ z) q := hz.map_of_injective (φ).injective

omit [Fintype K] [Finite E] [NeZero q] in
theorem mapped_squarefree (h : F.Separable) : Squarefree F₀ :=
  (h.map (f := φ)).squarefree

local instance oldFinite : FiniteDimensional Kx L :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial F q)).ne_zero).finite
local instance newFinite : FiniteDimensional Ex L₀ :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial F₀ q)).ne_zero).finite

variable (ζ : K) (hζ : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : F.Separable)
local notation "ζ₀" => φ ζ
local notation "hζ₀" => mapped_primitive (E := E) hζ
local notation "hq₀" => degree_ne_zero hq
local notation "sq₀" => mapped_squarefree (E := E) hF
local notation "e" => affineChartEquiv ζ hζ hq hF.squarefree
local notation "e₀" => affineChartEquiv ζ₀ hζ₀ hq₀ sq₀
local notation "ρ" => affineMap φ F q ζ hζ hq hF.squarefree ζ₀ hζ₀ hq₀ sq₀
local notation "fr" => FiniteField.frobeniusAlgHom K E
local notation "fB" => FinitePlaceFrobenius.integralEquiv E F q ζ₀ hζ₀ hq₀ sq₀
local notation "Ψ" => FinitePlaceFrobenius.pullback E F q ζ₀ hζ₀ hq₀ sq₀
local notation "σ" => coverKummerGenerator F q ζ hζ.pow_eq_one
local notation "σ₀" => coverKummerGenerator F₀ q ζ₀ (IsPrimitiveRoot.pow_eq_one hζ₀)
local notation "dB" => galRestrict A Kx L B
local notation "dB₀" => galRestrict A₀ Ex L₀ B₀
local notation "S" => HeightOneSpectrum B
local notation "S₀" => HeightOneSpectrum B₀

omit [Finite E] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
    [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))] in
private theorem chart_frobenius_fixed (x : Chart F q) :
    MarkedCoefficientFrobenius.chart E F q (chartMap φ F q x) = chartMap φ F q x := by
  have H : (MarkedCoefficientFrobenius.chart E F q).comp (chartMap φ F q) =
      chartMap φ F q := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro p
      change MarkedCoefficientFrobenius.chart E F q
        (chartMap φ F q (algebraMap A (Chart F q) p)) = _
      change _ = chartMap φ F q (algebraMap A (Chart F q) p)
      rw [chartMap_base]
      change MarkedCoefficientFrobenius.chart E F q (AdjoinRoot.of (equation F₀ q) (p.map φ)) = _
      have he : (fr).toRingHom.comp φ = φ := AlgHom.comp_algebraMap (fr)
      rw [MarkedCoefficientFrobenius.chart_of,Polynomial.map_map,he]
      rfl
    · change MarkedCoefficientFrobenius.chart E F q (chartMap φ F q (yCoord F q)) = _
      rw [chartMap_y,MarkedCoefficientFrobenius.chart_Y]
      exact (chartMap_y φ F q).symm
  exact DFunLike.congr_fun H x

omit [Fintype K] [Finite E] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
    [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))] in
private theorem chart_deck_commutes (x : Chart F q) :
    deckChart F₀ q ζ₀ (IsPrimitiveRoot.pow_eq_one hζ₀) (chartMap φ F q x) =
      chartMap φ F q (deckChart F q ζ hζ.pow_eq_one x) := by
  have H : (deckChart F₀ q ζ₀ (IsPrimitiveRoot.pow_eq_one hζ₀)).toRingHom.comp (chartMap φ F q) =
      (chartMap φ F q).comp (deckChart F q ζ hζ.pow_eq_one).toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro p
      change deckChart F₀ q ζ₀ (IsPrimitiveRoot.pow_eq_one hζ₀) (chartMap φ F q (AdjoinRoot.of (equation F q) p)) =
        chartMap φ F q (deckChart F q ζ hζ.pow_eq_one (AdjoinRoot.of (equation F q) p))
      rw [show deckChart F q ζ hζ.pow_eq_one (AdjoinRoot.of (equation F q) p) =
        AdjoinRoot.of (equation F q) p from by simp [deckChart]]
      change deckChart F₀ q ζ₀ (IsPrimitiveRoot.pow_eq_one hζ₀) (chartMap φ F q (algebraMap A (Chart F q) p)) = _
      rw [chartMap_base]
      change deckChart F₀ q ζ₀ (IsPrimitiveRoot.pow_eq_one hζ₀) (AdjoinRoot.of (equation F₀ q) (p.map φ)) = _
      rw [show deckChart F₀ q ζ₀ (IsPrimitiveRoot.pow_eq_one hζ₀) (AdjoinRoot.of (equation F₀ q) (p.map φ)) =
        AdjoinRoot.of (equation F₀ q) (p.map φ) from by simp [deckChart]]
      have H := chartMap_base φ F q p
      exact H.symm
    · change deckChart F₀ q ζ₀ (IsPrimitiveRoot.pow_eq_one hζ₀) (chartMap φ F q (yCoord F q)) =
        chartMap φ F q (deckChart F q ζ hζ.pow_eq_one (yCoord F q))
      rw [chartMap_y,deckChart_y,deckChart_y,map_mul,chartMap_y]
      change algebraMap E (Chart F₀ q) ζ₀ * yCoord F₀ q =
        chartMap φ F q (algebraMap A (Chart F q) (C ζ)) * yCoord F₀ q
      rw [chartMap_base,map_C]
      rfl
  exact DFunLike.congr_fun H x

private theorem affine_frobenius_fixed (x : B) : fB (ρ x) = ρ x := by
  change e₀ (MarkedCoefficientFrobenius.chart E F q ((e₀).symm (e₀ (chartMap φ F q ((e).symm x))))) =
    e₀ (chartMap φ F q ((e).symm x))
  rw [AlgEquiv.symm_apply_apply,chart_frobenius_fixed]

omit [Fintype K] [Finite E] in
private theorem deck_in_chart (x : Chart F q) :
    (dB σ) (e x) = e (deckChart F q ζ hζ.pow_eq_one x) := by
  apply IsIntegralClosure.algebraMap_injective B A L
  rw [algebraMap_galRestrict_apply A σ,affineChartEquiv_value,affineChartEquiv_value]
  exact DFunLike.congr_fun (coverKummerGenerator_agrees_chart F q ζ hζ.pow_eq_one) x

omit [Fintype K] [Finite E] [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem deck_in_chart₀ (x : Chart F₀ q) :
    (dB₀ σ₀) (e₀ x) = e₀ (deckChart F₀ q ζ₀ (IsPrimitiveRoot.pow_eq_one hζ₀) x) := by
  apply IsIntegralClosure.algebraMap_injective B₀ A₀ L₀
  rw [algebraMap_galRestrict_apply A₀ σ₀,affineChartEquiv_value,affineChartEquiv_value]
  exact DFunLike.congr_fun (coverKummerGenerator_agrees_chart F₀ q ζ₀ (IsPrimitiveRoot.pow_eq_one hζ₀)) x

omit [Fintype K] [Finite E] in
private theorem affine_deck_commutes (x : B) : dB₀ σ₀ (ρ x) = ρ (dB σ x) := by
  have H : dB σ x = e (deckChart F q ζ hζ.pow_eq_one ((e).symm x)) := by
    rw [← deck_in_chart ζ hζ hq hF,AlgEquiv.apply_symm_apply]
  change dB₀ σ₀ (e₀ (chartMap φ F q ((e).symm x))) = e₀ (chartMap φ F q ((e).symm (dB σ x)))
  rw [deck_in_chart₀ ζ hζ hq hF,H,AlgEquiv.symm_apply_apply,chart_deck_commutes ζ hζ]

/-- Pulling one actual upper prime back by coefficient Frobenius
does not change the contraction of that prime to the old chart. -/
theorem frobenius_comap (w : S₀) (r : ℕ) :
    Ideal.comap ρ (((Ψ : S₀ → S₀)^[r] w).asIdeal) = Ideal.comap ρ w.asIdeal := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    trans Ideal.comap ρ (((Ψ : S₀ → S₀)^[r] w).asIdeal)
    · apply Ideal.ext
      intro b
      change fB (ρ b) ∈ ((Ψ : S₀ → S₀)^[r] w).asIdeal ↔
        ρ b ∈ ((Ψ : S₀ → S₀)^[r] w).asIdeal
      rw [affine_frobenius_fixed ζ hζ hq hF]
    · exact ih

variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)]
local instance oldDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kx L
local instance oldFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kx L
local instance newDedekind : IsDedekindDomain B₀ := integralClosure.isDedekindDomain A₀ Ex L₀

omit [Fintype K] [Finite E] in
/-- Contraction of one upper prime commutes with the actual deck
pullback, including the same positive exponent on both charts. -/
theorem deck_comap (w : S₀) (k : ℕ) :
    Ideal.comap ρ (coverGaloisPlacePullback («A» := A₀) (σ₀^k) w).asIdeal =
      Ideal.comap (dB (σ^k)).toRingHom (Ideal.comap ρ w.asIdeal) := by
  have H (i : ℕ) (b : B) : ((dB₀ σ₀)^i) (ρ b) = ρ (((dB σ)^i) b) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ',pow_succ',AlgEquiv.mul_apply,AlgEquiv.mul_apply,ih,
        affine_deck_commutes ζ hζ hq hF]
  apply Ideal.ext
  intro b
  change dB₀ (σ₀^k) (ρ b) ∈ w.asIdeal ↔ ρ (dB (σ^k) b) ∈ w.asIdeal
  rw [map_pow,map_pow,H]

omit [Fintype K] [Finite E] [IsGalois (RatFunc K) (CoverFunctionField F q)]
    [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) q)] in
/-- Contract the given upper prime only. A supplied actual factor h
of g.map is enough to place the nonzero contraction over g. -/
theorem upper_comap (g : K[X]) (h : E[X]) (hg : Irreducible g)
    (hd : h ∣ g.map φ) (w : S₀) (hw : w.asIdeal.LiesOver (affineBaseIdeal h)) :
    ∃ p : S, p.asIdeal = Ideal.comap ρ w.asIdeal ∧ p.asIdeal.LiesOver (affineBaseIdeal g) := by
  let I := Ideal.comap ρ w.asIdeal
  have hm : algebraMap A B g ∈ I := by
    change ρ (algebraMap A B g) ∈ w.asIdeal
    rw [affineMap_base]
    change g.map φ ∈ w.asIdeal.under A₀
    rw [← hw.over]
    exact Ideal.mem_span_singleton.mpr hd
  have hi : Function.Injective (algebraMap A B) := by
    intro x y he
    apply RatFunc.algebraMap_injective K
    apply (algebraMap Kx L).injective
    rw [← IsScalarTower.algebraMap_apply A Kx L,← IsScalarTower.algebraMap_apply A Kx L,
      IsScalarTower.algebraMap_apply A B L,IsScalarTower.algebraMap_apply A B L,he]
  have hI : I ≠ ⊥ := by
    intro hz
    rw [hz,Ideal.mem_bot] at hm
    exact hg.ne_zero (hi (hm.trans (map_zero _).symm))
  let p : S := ⟨I,w.isPrime.comap ρ,hI⟩
  have hp : (affineBaseIdeal g).IsMaximal :=
    (coverPolynomialPlace ⟨g,hg⟩).isPrime.isMaximal
      (coverPolynomialPlace ⟨g,hg⟩).ne_bot
  have hp' : (I.under A).IsPrime := p.isPrime.comap (algebraMap A B)
  have he : affineBaseIdeal g = I.under A := by
    apply hp.eq_of_le hp'.ne_top
    apply Ideal.span_le.mpr
    intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact hm
  exact ⟨p,rfl,⟨he⟩⟩

omit [Fintype K] in
private theorem split_deck_free (g : K[X]) (p : S) (hp : p.asIdeal.LiesOver (affineBaseIdeal g))
    (hcard : Nat.card (Ideal.primesOver (affineBaseIdeal g) B) = q)
    (k : ℕ) (hpos : 0 < k) (hlt : k < q) :
    coverGaloisPlacePullback («A» := A) (σ^k) p ≠ p := by
  classical
  let Gal := L ≃ₐ[Kx] L
  let Fib := Ideal.primesOver (affineBaseIdeal g) B
  let _ : MulSemiringAction Gal B := IsIntegralClosure.MulSemiringAction A Kx L B
  let _ : IsGaloisGroup Gal A B := IsGaloisGroup.of_isFractionRing Gal A B Kx L
  let z : Fib := ⟨p.asIdeal,p.isPrime,hp⟩
  let f (δ : Gal) : Fib :=
    ⟨(coverGaloisPlacePullback («A» := A) δ p).asIdeal,
      (coverGaloisPlacePullback («A» := A) δ p).isPrime,
      ⟨hp.over.trans (coverGaloisPlacePullback_under δ p).symm⟩⟩
  have hf : Function.Surjective f := by
    intro x
    let _ := z.prop.1
    let _ := z.prop.2
    let _ := x.prop.1
    let _ := x.prop.2
    obtain ⟨δ,hδ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
      (affineBaseIdeal g) z.val x.val Gal
    refine ⟨δ⁻¹,Subtype.ext ?_⟩
    change p.asIdeal.comap (dB δ⁻¹).toRingHom = x.val
    rw [← hδ,Ideal.pointwise_smul_def]
    change p.asIdeal.comap (dB δ⁻¹).toRingHom = p.asIdeal.map (dB δ).toRingHom
    rw [map_inv]
    exact (Ideal.map_comap_of_equiv (I := p.asIdeal) ((dB δ).toRingEquiv)).symm
  let _ : Finite Fib := Finite.of_surjective f hf
  let _ : Fintype Fib := Fintype.ofFinite Fib
  have hG : Nat.card Gal = q := (IsGalois.card_aut_eq_finrank Kx L).trans
    (coverKummer_galois_degree F (NeZero.ne q) Fact.out ζ hζ).2
  have hcards : Fintype.card Gal = Fintype.card Fib := by
    rw [Fintype.card_eq_nat_card,Fintype.card_eq_nat_card,hG,hcard]
  have inj := (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hcards)).mpr hf
  have hOne : coverGaloisPlacePullback («A» := A) (1 : Gal) p = p := by
    apply HeightOneSpectrum.ext
    change p.asIdeal.comap (dB (1 : Gal)).toRingHom = p.asIdeal
    rw [map_one]
    exact Ideal.comap_id _
  intro hfixed
  have H : σ^k = 1 := inj (Subtype.ext (congrArg HeightOneSpectrum.asIdeal (hfixed.trans hOne.symm)))
  have hs : orderOf σ = q := (orderOf_eq_card_of_forall_mem_zpowers
    (coverKummer_selected_generator F Fact.out ζ hζ)).trans hG
  have hk : q ∣ k := hs ▸ orderOf_dvd_iff_pow_eq_one.mpr H
  exact (not_le_of_gt hlt) (Nat.le_of_dvd hpos hk)

/-- If a positive relative coefficient power at the given upper prime
is the literal nonidentity deck rotation, the old off-branch point
cannot lie in the split fibre. Its residue degree is the full prime q.
The contracted point is only this one point, not a transported divisor. -/
theorem inert_comap_of_nonidentity_rotation
    (g : K[X]) (h : E[X]) [Fact (Irreducible g)] (hgF : ¬ g ∣ F)
    (hprime : q.Prime) (hd : h ∣ g.map φ)
    (w : S₀) (hw : w.asIdeal.LiesOver (affineBaseIdeal h))
    (r k : ℕ) (hk : 0 < k) (hk' : k < q)
    (hrot : (Ψ : S₀ → S₀)^[r] w = coverGaloisPlacePullback («A» := A₀) (σ₀^k) w) :
    ∃ p : S, p.asIdeal = Ideal.comap ρ w.asIdeal ∧
      p.asIdeal.LiesOver (affineBaseIdeal g) ∧ p.asIdeal.inertiaDeg A = q := by
  obtain ⟨p,hp,hOver⟩ := upper_comap ζ hζ hq hF g h Fact.out hd w hw
  have hfix : coverGaloisPlacePullback («A» := A) (σ^k) p = p := by
    apply HeightOneSpectrum.ext
    have H := frobenius_comap ζ hζ hq hF w r
    rw [hrot,deck_comap ζ hζ hq hF,← hp] at H
    exact H
  rcases affineOffBranch_prime_fibre ζ hζ hq hF.squarefree hprime hgF with hf | hi
  · exact False.elim (split_deck_free ζ hζ g p hOver hf.1 k hk hk' hfix)
  · exact ⟨p,hp,hOver,hi.2 ⟨p.asIdeal,p.isPrime,hOver⟩⟩

end
end PrimeFieldFactorization.RiemannRoch.ConstantPrimeComap
