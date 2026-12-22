module

public import FactorizationAlgebra.RetainedMarkedCoefficientFrobenius
public import FactorizationAlgebra.RetainedPrincipalKernel
public import FactorizationAlgebra.RetainedFirstMarkSource

/-! A same-mark normalization of the coefficient-Frobenius
correction. The global divisor action and its fixedness inputs
are explicit; this module does not construct a global descent. -/

@[expose] public section

open scoped Polynomial
open Polynomial hiding map_div
open WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MarkedNormCocycle

noncomputable section

variable {K E : Type} [Field K] [Field E] [Algebra K E]
variable {F : K[X]} {n d : ℕ}
local notation "φ" => algebraMap K E
local notation "Q" => (n+1)
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ Q
local notation "A" => Chart F₀ Q
local notation "V" => SplitCoverDivisor F₀ Q
local notation "G" => coverKummerPolynomial F₀ Q

variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]

variable (D : SplitKummerInfinityData (F.map (algebraMap K E)) (n+1) d)
variable (t : K)
variable (ht : (F.map (algebraMap K E)).IsRoot (algebraMap K E t))
local notation "t₀" => φ t
local notation "hp" => branchRootProof F₀ Q t₀ ht
local notation "R" => BranchRing F₀ Q t₀ hp
local notation "j" => branchFieldMap F₀ Q t₀ hp
local notation "ρ" => localResidue (branchEval F₀ Q t₀ hp)
local notation "Y" => branchY F₀ Q t₀ hp
local notation "σ" => coverKummerGenerator F₀ Q D.zeta D.zeta_pow_eq_one
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "divD" => coverPrincipalFinsupp D
local notation "frobField" => CoefficientFrobenius.scheduled E F Q

def localConstant : E →+* R :=
  (algebraMap A R).comp (algebraMap E A)

omit [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] in
theorem localConstant_field (c : E) :
    j (localConstant t ht c) = algebraMap (RatFunc E) L (coverConstant c) := by
  change j (algebraMap A R (AdjoinRoot.of (equation F₀ Q) (C c))) = _
  rw [coverMarkFieldMap_on_chart,coverChartMap_of]
  rfl

omit [Fact (Irreducible G)] [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] in
theorem localConstant_residue (c : E) : ρ (localConstant t ht c) = c := by
  change ρ (algebraMap A R (algebraMap E A c)) = _
  rw [localResidue_map]
  exact (evalPoint F₀ Q t₀ 0 hp).commutes c

/-- Use the actual residue of this unit to set its marked value to 1. -/
def normalizeUnit (u : Rˣ) : Rˣ :=
  u / Units.map (localConstant t ht).toMonoidHom
    (Units.mk0 (ρ (u : R)) ((localResidue_ne_zero_iff_unit _ _).mpr u.isUnit))

omit [Fact (Irreducible G)] [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] in
theorem normalizeUnit_residue (u : Rˣ) : ρ (normalizeUnit t ht u : R) = 1 := by
  change (↑(Units.map (ρ).toMonoidHom (normalizeUnit t ht u)) : E) = _
  rw [normalizeUnit,map_div,Units.val_div_eq_div_val]
  change ρ (u : R) / ρ (localConstant t ht (ρ (u : R))) = _
  rw [localConstant_residue,div_self ((localResidue_ne_zero_iff_unit _ _).mpr u.isUnit)]

private theorem div_sub (a b : Lˣ) : divD (a/b) = divD a - divD b :=
  congrArg Multiplicative.toAdd (map_div (coverPrincipalFinsuppHom D) a b)

local instance : IsDedekindDomain (CoverAffineIntegral F₀ Q) :=
  integralClosure.isDedekindDomain E[X] (RatFunc E) L

local instance : IsFractionRing (CoverAffineIntegral F₀ Q) L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc E) L

private theorem div_constant (c : Eˣ) :
    divD (Units.map ((algebraMap (RatFunc E) L).comp coverConstant).toMonoidHom c) = 0 := by
  ext p
  rw [coverPrincipalFinsupp_apply]
  cases p with
  | inl p =>
    let B := CoverAffineIntegral F₀ Q
    let cb : Bˣ := Units.map (algebraMap E B).toMonoidHom c
    have hc : algebraMap B L (cb : B) = algebraMap (RatFunc E) L (coverConstant (c : E)) := by
      change algebraMap B L (algebraMap E B (c : E)) = _
      rw [← IsScalarTower.algebraMap_apply E B L, IsScalarTower.algebraMap_apply E (RatFunc E) L]
      rfl
    change coverAffinePrincipalCoeff F₀ Q
      (algebraMap (RatFunc E) L (coverConstant (c : E))) p = 0
    rw [← hc,coverAffinePrincipalCoeff,HeightOneSpectrum.valuation_of_algebraMap]
    have h : p.intValuation (cb : B) = 1 :=
      HeightOneSpectrum.intValuation_eq_one_iff.mpr (fun hm =>
        p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hm cb.isUnit))
    rw [h,WithZero.log_one,neg_zero]
  | inr i =>
    change coverInfinityOrder D i (algebraMap (RatFunc E) L (coverConstant (c : E))) = 0
    change (coverInfinityMap D i (AdjoinRoot.of G (coverConstant (c : E)))).order = 0
    rw [coverInfinityMap_of]
    change (infinityRatFuncMap (algebraMap E[X] (RatFunc E) (C (c : E)))).order = 0
    rw [infinityRatFuncMap_ofPolynomial]
    change (eval₂ infinityConst (infinityZ : LaurentSeries E)⁻¹ (C (c : E))).order = 0
    rw [eval₂_C]
    rw [show infinityConst (c : E) = HahnSeries.single (0 : ℤ) (c : E) from HahnSeries.ofPowerSeries_C _]
    exact HahnSeries.order_single c.ne_zero

theorem normalizeUnit_divisor (u : Rˣ) :
    divD (Units.map (j).toMonoidHom (normalizeUnit t ht u)) =
      divD (Units.map (j).toMonoidHom u) := by
  rw [normalizeUnit,map_div,div_sub]
  have hc : (Units.map (j).toMonoidHom)
      (Units.map (localConstant t ht).toMonoidHom (Units.mk0 (ρ (u : R))
        ((localResidue_ne_zero_iff_unit _ _).mpr u.isUnit))) =
      Units.map ((algebraMap (RatFunc E) L).comp coverConstant).toMonoidHom
        (Units.mk0 (ρ (u : R)) ((localResidue_ne_zero_iff_unit _ _).mpr u.isUnit)) := by
    apply Units.ext
    exact localConstant_field t ht _
  rw [hc,div_constant,sub_zero]

/-- At the same mark, equality of local unit residues detects the
global constant in two equal principal divisors. -/
theorem eq_of_divisor_and_residue (hd : 0 < d) (hq : ((Q : ℕ) : E) ≠ 0) (hF : Squarefree F₀)
    (a b : Rˣ)
    (hdiv : divD (Units.map (j).toMonoidHom a) = divD (Units.map (j).toMonoidHom b))
    (hres : ρ (a : R) = ρ (b : R)) : j (a : R) = j (b : R) := by
  let c := Units.map (j).toMonoidHom (a/b)
  have hc : divD c = 0 := by
    dsimp only [c]
    rw [map_div,div_sub,hdiv,sub_self]
  obtain ⟨z,hz,hzc⟩ := principalKernel_is_constant D hd hq hF c hc
  have he : j (↑(a/b) : R) = j (localConstant t ht z) :=
    hzc.trans (localConstant_field t ht z).symm
  have he' := branchFieldMap_injective F₀ Q t₀ hp he
  have hr := congrArg (localResidue (branchEval F₀ Q t₀ hp)) he'
  change (↑(Units.map (ρ).toMonoidHom (a/b)) : E) = ρ (localConstant t ht z) at hr
  rw [map_div,Units.val_div_eq_div_val,localConstant_residue] at hr
  change ρ (a : R) / ρ (b : R) = z at hr
  rw [hres,div_self ((localResidue_ne_zero_iff_unit _ _).mpr b.isUnit)] at hr
  change (↑(Units.map (j).toMonoidHom (a/b)) : L) = _ at hzc
  rw [map_div,Units.val_div_eq_div_val,← hr,map_one,map_one] at hzc
  exact (div_eq_one_iff_eq (by exact (Units.map (j).toMonoidHom b).ne_zero)).mp hzc

variable [Fintype K]

/-- A regularized norm value 1 forces the same marked leading unit
residue into μq. All qth roots of unity are already in the scheduled
base when its primitive root is the one used by the cover. -/
theorem norm_one_mark_fixes_residue (z₀ : K) (hz₀ : φ z₀ = D.zeta)
    (u : Rˣ) (N : RatFunc E) (hn : Algebra.norm (RatFunc E) (j (u : R)) = N)
    (hden : N.denom.eval t₀ ≠ 0) (hN : N.num.eval t₀ / N.denom.eval t₀ = 1) :
    (ρ (u : R))^Fintype.card K = ρ (u : R) := by
  have h := (firstMark_regularNorm_residue D.zeta (splitInfinity_primitive D) t₀ ht
    (j (u : R)) N hn hden u rfl).trans hN
  obtain ⟨i,_,he⟩ := (splitInfinity_primitive D).eq_pow_of_pow_eq_one h
  have hf : (FiniteField.frobeniusAlgHom K E) (ρ (u : R)) = ρ (u : R) := by
    rw [← he,← hz₀,map_pow,(FiniteField.frobeniusAlgHom K E).commutes]
  exact hf

/-- The actual normalized comparison, conditional only on the stated
global divisor transport on the selected data and the normalized norm
read of the retained unit part. The scalar in the equality is removed
at this same mark, not by an extra choice of global function. -/
theorem normalized_cocycle
    (hd : 0 < d) (hq : ((Q : ℕ) : E) ≠ 0) (hsep : (F₀).Separable)
    (z₀ : K) (hz₀ : φ z₀ = D.zeta) (Ψ : V →+ V)
    (U S : V) (a b : Lˣ) (w : ℤ) (u : Rˣ)
    (ha : (a : L) = j (u : R) * (j Y)^w)
    (hdiva : divD a = U + deck S - S)
    (hdivb : divD b = Ψ S - S)
    (hΦa : divD (Units.map (frobField).toMonoidHom a) = Ψ (divD a))
    (hfixU : Ψ U = U) (hdeckS : Ψ (deck S) = deck (Ψ S))
    (hmark : Ψ S (.inl (markedAffineCenter (q := Q) hsep t₀ ht)) =
      S (.inl (markedAffineCenter (q := Q) hsep t₀ ht)))
    (N : RatFunc E) (hn : Algebra.norm (RatFunc E) (j (u : R)) = N)
    (hden : N.denom.eval t₀ ≠ 0) (hN : N.num.eval t₀ / N.denom.eval t₀ = 1) :
    ∃ (v : Rˣ), ρ (v : R) = 1 ∧
      divD (Units.map (j).toMonoidHom v) = divD b ∧
      frobField (a : L) / (a : L) = σ (j (v : R)) / j (v : R) := by
  let p := markedAffineCenter (q := Q) hsep t₀ ht
  let hs := stripRootDerivative F₀ hsep t₀ ht
  have hb₀ : divD b (.inl p) = 0 := by
    rw [hdivb,sub_apply,hmark,sub_self]
  have hb₁ := coverAffinePrincipalCoeff_value F₀ Q (b : L) b.ne_zero p
  change divD b (.inl p) = 0 at hb₀
  change exp (-(divD b (.inl p))) = p.valuation L (b : L) at hb₁
  rw [hb₀,neg_zero,exp_zero] at hb₁
  have vb : branchValuation F₀ Q t₀ hp ht hs (b : L) = 1 :=
    branchValuation_one_of_global F₀ Q t₀ hp ht hs (b : L) b.ne_zero hb₁.symm
  obtain ⟨ub,hub,_⟩ := branchValue_of_valuation_one F₀ Q t₀ hp ht hs (b : L) b.ne_zero vb
  let v := normalizeUnit t ht ub
  let B := Units.map (j).toMonoidHom v
  have hv : ρ (v : R) = 1 := normalizeUnit_residue t ht ub
  have hB : divD B = divD b := by
    rw [show divD B = _ from normalizeUnit_divisor D t ht ub]
    congr 1
    apply Units.ext
    exact hub.symm
  let frobLocal := MarkedCoefficientFrobenius.localAction E F Q t hp
  let δ := deckMarkLocal F₀ Q D.zeta D.zeta_pow_eq_one t₀ hp
  let x := Units.map frobLocal.toMonoidHom u / u
  let y := Units.map δ.toMonoidHom v / v
  have hY : j Y ≠ 0 := fun h =>
    branchY_ne_zero F₀ Q t₀ hp hs
      (branchFieldMap_injective F₀ Q t₀ hp (h.trans (map_zero _).symm))
  have hx : frobField (a : L) / (a : L) = j (x : R) := by
    rw [ha,map_mul,map_zpow₀,MarkedCoefficientFrobenius.local_field,
      MarkedCoefficientFrobenius.local_field,MarkedCoefficientFrobenius.local_Y,
      mul_div_mul_right _ _ (zpow_ne_zero _ hY)]
    change _ = (↑(Units.map (j).toMonoidHom
      (Units.map frobLocal.toMonoidHom u / u)) : L)
    rw [map_div,Units.val_div_eq_div_val]
    rfl
  have hy : σ (j (v : R)) / j (v : R) = j (y : R) := by
    rw [coverKummerGenerator_agrees_mark]
    change _ = (↑(Units.map (j).toMonoidHom
      (Units.map δ.toMonoidHom v / v)) : L)
    rw [map_div,Units.val_div_eq_div_val]
    rfl
  have hxr : ρ (x : R) = 1 := by
    change (↑(Units.map (ρ).toMonoidHom
      (Units.map frobLocal.toMonoidHom u / u)) : E) = _
    rw [map_div,Units.val_div_eq_div_val]
    change ρ (frobLocal (u : R)) / ρ (u : R) = _
    rw [MarkedCoefficientFrobenius.local_residue,norm_one_mark_fixes_residue D t ht
      z₀ hz₀ u N hn hden hN,div_self ((localResidue_ne_zero_iff_unit _ _).mpr u.isUnit)]
  have hyr : ρ (y : R) = 1 := by
    change (↑(Units.map (ρ).toMonoidHom
      (Units.map δ.toMonoidHom v / v)) : E) = _
    rw [map_div,Units.val_div_eq_div_val]
    change ρ (δ (v : R)) / ρ (v : R) = _
    rw [deckMarkLocal_fixed_residue,hv,div_one]
  have hdx : divD (Units.map (j).toMonoidHom x) = Ψ (divD a) - divD a := by
    have H : Units.map (j).toMonoidHom x = Units.map (frobField).toMonoidHom a / a := by
      apply Units.ext
      rw [Units.val_div_eq_div_val]
      exact hx.symm
    rw [H,div_sub,hΦa]
  have hdy : divD (Units.map (j).toMonoidHom y) = deck (divD b) - divD b := by
    have H : Units.map (j).toMonoidHom y = coverPrincipalDeckUnits D B / B := by
      apply Units.ext
      rw [Units.val_div_eq_div_val]
      exact hy.symm
    rw [H,div_sub,coverPrincipalFinsupp_deck,hB]
  have hdiv : divD (Units.map (j).toMonoidHom x) = divD (Units.map (j).toMonoidHom y) := by
    rw [hdx,hdy,hdiva,map_sub,map_add,hfixU,hdeckS,hdivb,map_sub]
    abel
  refine ⟨v,hv,hB,?_⟩
  rw [hx,hy,eq_of_divisor_and_residue D t ht hd hq hsep.squarefree x y hdiv (hxr.trans hyr.symm)]

end
end PrimeFieldFactorization.RiemannRoch.MarkedNormCocycle
