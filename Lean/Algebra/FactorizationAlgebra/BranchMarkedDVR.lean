module

public import FactorizationAlgebra.CyclicCoverKummer
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

open Polynomial

namespace FactorizationAlgebra.CyclicCoverMarks

noncomputable section

variable {K : Type*} [Field K]
variable (F : K[X]) (q : ℕ) [NeZero q]
variable (t : K) (hp : (0 : K) ^ q = F.eval t)

abbrev branchEval : Chart F q →+* K := (evalPoint F q t 0 hp).toRingHom
abbrev BranchRing := MarkLocal (branchEval F q t hp)
abbrev branchY : BranchRing F q t hp := algebraMap (Chart F q) _ (yCoord F q)

variable [Fact (Irreducible (coverKummerPolynomial F q))]

theorem branchFieldMap_injective :
    Function.Injective (coverMarkFieldMap F (NeZero.ne q) t hp) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨a,b,rfl⟩ := IsLocalization.exists_mk'_eq (markDenominators (branchEval F q t hp)) z
  have he : coverChartMap F q a = 0 := by
    change IsLocalization.lift _ (IsLocalization.mk' (BranchRing F q t hp) a b) = 0 at hz
    have H := (IsLocalization.lift_mk'_spec _ a 0 b).mp hz
    simpa using H
  have ha := (coverChartMap_injective F (NeZero.ne q)) (he.trans (map_zero _).symm)
  rw [ha, IsLocalization.mk'_zero]

theorem branchRing_domain : IsDomain (BranchRing F q t hp) :=
  Function.Injective.isDomain _ (branchFieldMap_injective F q t hp)

theorem branchY_ne_zero (hs : F.derivative.eval t ≠ 0) : branchY F q t hp ≠ 0 := by
  intro hz
  have he := congrArg (coverMarkFieldMap F (NeZero.ne q) t hp) hz
  rw [coverMarkFieldMap_on_chart, coverChartMap_y, map_zero] at he
  have hF : F ≠ 0 := by intro hf; simp [hf] at hs
  have hn : coverRadicand F ≠ 0 := RatFunc.algebraMap_ne_zero hF
  have hr : AdjoinRoot.root (coverKummerPolynomial F q) ^ q =
      AdjoinRoot.of (coverKummerPolynomial F q) (coverRadicand F) :=
    sub_eq_zero.mp (by simpa [coverKummerPolynomial] using
      AdjoinRoot.eval₂_root (coverKummerPolynomial F q))
  rw [he, zero_pow (NeZero.ne q)] at hr
  exact hn ((algebraMap (RatFunc K) (CoverFunctionField F q)).injective
    (hr.symm.trans (map_zero _).symm))

theorem branchRing_local : IsLocalRing (BranchRing F q t hp) := by
  let : IsDomain (BranchRing F q t hp) := branchRing_domain F q t hp
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  change ¬ IsUnit a at ha
  change ¬ IsUnit b at hb
  change ¬ IsUnit (a+b)
  rw [← localResidue_ne_zero_iff_unit] at *
  push Not at ha hb
  rw [map_add, ha, hb, add_zero]
  exact fun h => h rfl

theorem branchRing_maximalIdeal (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0) :
    letI : IsLocalRing (BranchRing F q t hp) := branchRing_local F q t hp
    IsLocalRing.maximalIdeal (BranchRing F q t hp) = Ideal.span {branchY F q t hp} := by
  let : IsLocalRing (BranchRing F q t hp) := branchRing_local F q t hp
  ext a
  change ¬ IsUnit a ↔ a ∈ Ideal.span {branchY F q t hp}
  rw [← localResidue_ne_zero_iff_unit, Ideal.mem_span_singleton]
  simpa only [not_not] using localResidue_zero_iff_y_dvd F q t hp ht hs (NeZero.ne q) a

theorem branchRing_dvr (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0) :
    letI : IsDomain (BranchRing F q t hp) := branchRing_domain F q t hp
    IsDiscreteValuationRing (BranchRing F q t hp) := by
  let : IsDomain (BranchRing F q t hp) := branchRing_domain F q t hp
  change IsDiscreteValuationRing (BranchRing F q t hp)
  let : IsLocalRing (BranchRing F q t hp) := branchRing_local F q t hp
  let : IsNoetherianRing (BranchRing F q t hp) :=
    IsLocalization.isNoetherianRing (markDenominators (branchEval F q t hp))
      (BranchRing F q t hp) (by infer_instance : IsNoetherianRing (Chart F q))
  have hm := branchRing_maximalIdeal F q t hp ht hs
  have hnot : ¬ IsField (BranchRing F q t hp) := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hm, Ideal.span_singleton_eq_bot]
    exact branchY_ne_zero F q t hp hs
  apply ((IsDiscreteValuationRing.TFAE (BranchRing F q t hp) hnot).out 5 1).mp
  rw [hm]
  infer_instance

/-- An irreducible uniformizer in the actual mark localization. -/
theorem branchY_irreducible (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0) :
    Irreducible (branchY F q t hp) := by
  let : IsDomain (BranchRing F q t hp) := branchRing_domain F q t hp
  let : IsLocalRing (BranchRing F q t hp) := branchRing_local F q t hp
  apply IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal _
    (branchY_ne_zero F q t hp hs)
  exact branchRing_maximalIdeal F q t hp ht hs

abbrev branchFieldMap : BranchRing F q t hp →+* CoverFunctionField F q :=
  coverMarkFieldMap F (NeZero.ne q) t hp

/-- The marked DVR has the *same* prescribed Kummer fraction field. -/
theorem branchField_isFractionRing :
    letI : Algebra (BranchRing F q t hp) (CoverFunctionField F q) :=
      (branchFieldMap F q t hp).toAlgebra
    IsFractionRing (BranchRing F q t hp) (CoverFunctionField F q) := by
  let : Algebra (BranchRing F q t hp) (CoverFunctionField F q) :=
    (branchFieldMap F q t hp).toAlgebra
  have : FaithfulSMul (BranchRing F q t hp) (CoverFunctionField F q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (branchFieldMap_injective F q t hp)
  apply IsFractionRing.of_field
  intro g
  obtain ⟨a,b,_,hab⟩ := coverField_eq_chart_fraction F q g
  refine ⟨algebraMap (Chart F q) _ a, algebraMap (Chart F q) _ b, ?_⟩
  change g = branchFieldMap F q t hp _ / branchFieldMap F q t hp _
  rwa [coverMarkFieldMap_on_chart, coverMarkFieldMap_on_chart]

theorem branchSignedUnit_exists (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0)
    (g : CoverFunctionField F q) (hg : g ≠ 0) :
    ∃ (m : ℤ) (u : (BranchRing F q t hp)ˣ),
      g = branchFieldMap F q t hp u * branchFieldMap F q t hp (branchY F q t hp) ^ m := by
  let : IsDomain (BranchRing F q t hp) := branchRing_domain F q t hp
  let : IsDiscreteValuationRing (BranchRing F q t hp) := branchRing_dvr F q t hp ht hs
  let : Algebra (BranchRing F q t hp) (CoverFunctionField F q) :=
    (branchFieldMap F q t hp).toAlgebra
  let : IsFractionRing (BranchRing F q t hp) (CoverFunctionField F q) :=
    branchField_isFractionRing F q t hp
  obtain ⟨m,u,hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible
    (branchY_irreducible F q t hp ht hs) hg
  refine ⟨m,u,?_⟩
  change g = algebraMap (BranchRing F q t hp) _ (u : BranchRing F q t hp) *
    algebraMap (BranchRing F q t hp) _ (branchY F q t hp) ^ m
  simpa only [Units.smul_def, Algebra.smul_def] using hu

open IsDedekindDomain WithZero

/-- Genuine geometric coefficient at the marked affine place, represented
multiplicatively as the valuation of its nonzero height-one prime in the DVR. -/
def branchValuation (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0) :
    Valuation (CoverFunctionField F q) ℤᵐ⁰ := by
  let : IsDomain (BranchRing F q t hp) := branchRing_domain F q t hp
  let : IsLocalRing (BranchRing F q t hp) := branchRing_local F q t hp
  let : IsDiscreteValuationRing (BranchRing F q t hp) := branchRing_dvr F q t hp ht hs
  let : IsDedekindDomain (BranchRing F q t hp) := inferInstance
  let : Algebra (BranchRing F q t hp) (CoverFunctionField F q) :=
    (branchFieldMap F q t hp).toAlgebra
  let : IsFractionRing (BranchRing F q t hp) (CoverFunctionField F q) :=
    branchField_isFractionRing F q t hp
  let p : HeightOneSpectrum (BranchRing F q t hp) :=
    ⟨IsLocalRing.maximalIdeal _, inferInstance, by
      rw [branchRing_maximalIdeal F q t hp ht hs]
      intro hz
      exact branchY_ne_zero F q t hp hs (Ideal.span_singleton_eq_bot.mp hz)⟩
  exact p.valuation (CoverFunctionField F q)

/-- Match the signed exponent and unit of the *same* function to the
normalized actual marked valuation and to a nonzero leading residue. -/
theorem branchValuation_of_signedUnit (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0)
    (g : CoverFunctionField F q) (m : ℤ) (u : (BranchRing F q t hp)ˣ)
    (hu : g = branchFieldMap F q t hp u * branchFieldMap F q t hp (branchY F q t hp) ^ m) :
    branchValuation F q t hp ht hs g = exp (-m) ∧
      localResidue (branchEval F q t hp) (u : BranchRing F q t hp) ≠ 0 := by
  let : IsDomain (BranchRing F q t hp) := branchRing_domain F q t hp
  let : IsLocalRing (BranchRing F q t hp) := branchRing_local F q t hp
  let : IsDiscreteValuationRing (BranchRing F q t hp) := branchRing_dvr F q t hp ht hs
  let : IsDedekindDomain (BranchRing F q t hp) := inferInstance
  let : Algebra (BranchRing F q t hp) (CoverFunctionField F q) :=
    (branchFieldMap F q t hp).toAlgebra
  let : IsFractionRing (BranchRing F q t hp) (CoverFunctionField F q) :=
    branchField_isFractionRing F q t hp
  refine ⟨?_, (localResidue_ne_zero_iff_unit _ _).mpr u.isUnit⟩
  unfold branchValuation
  dsimp only
  rw [hu, map_mul, map_zpow₀]
  change ((HeightOneSpectrum.valuation _ _) (algebraMap (BranchRing F q t hp) _ u)) *
      ((HeightOneSpectrum.valuation _ _) (algebraMap (BranchRing F q t hp) _
        (branchY F q t hp))) ^ m = _
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
  rw [HeightOneSpectrum.intValuation_singleton _ (branchY_ne_zero F q t hp hs)
    (branchRing_maximalIdeal F q t hp ht hs)]
  have he (p : HeightOneSpectrum (BranchRing F q t hp)) :
      p.intValuation (u : BranchRing F q t hp) = 1 :=
    HeightOneSpectrum.intValuation_eq_one_iff.mpr (fun hn =>
      p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hn u.isUnit))
  rw [he, one_mul, ← exp_zsmul]
  congr 1
  simp

/-- Final readout at the branch when the *actual* valuation is zero:
the leading unit is then the function itself, not just a rescaled pole. -/
theorem branchValue_of_valuation_one (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0)
    (g : CoverFunctionField F q) (hg : g ≠ 0)
    (hz : branchValuation F q t hp ht hs g = 1) :
    ∃ (u : (BranchRing F q t hp)ˣ), g = branchFieldMap F q t hp u ∧
      localResidue (branchEval F q t hp) (u : BranchRing F q t hp) ≠ 0 := by
  obtain ⟨m,u,hu⟩ := branchSignedUnit_exists F q t hp ht hs g hg
  obtain ⟨hv,hr⟩ := branchValuation_of_signedUnit F q t hp ht hs g m u hu
  rw [hz, ← exp_zero] at hv
  have hem : 0 = -m := exp_inj.mp hv
  have hm : m = 0 := by omega
  exact ⟨u, by simpa [hm] using hu, hr⟩

private theorem map_unit_zpow_branch {A L : Type*} [CommRing A] [Field L]
    (e : A →+* L) (u : Aˣ) (m : ℤ) :
    e (↑(u ^ m) : A) = (e (u : A)) ^ m := by
  change (↑(Units.map e.toMonoidHom (u ^ m)) : L) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

/-- Transport the signed local unit of the same function under the actual
selected Kummer deck map. The branch valuation is fixed; the leading
residue is multiplied by ζ^m, with its sign retained. -/
theorem branchSignedUnit_deck (ht : F.eval t = 0) (hs : F.derivative.eval t ≠ 0)
    (ζ : K) (hζ : ζ ^ q = 1) (g : CoverFunctionField F q) (m : ℤ)
    (u : (BranchRing F q t hp)ˣ)
    (hu : g = branchFieldMap F q t hp u * branchFieldMap F q t hp (branchY F q t hp) ^ m) :
    let σ := coverKummerGenerator F q ζ hζ
    ∃ (v : (BranchRing F q t hp)ˣ),
      σ g = branchFieldMap F q t hp v * branchFieldMap F q t hp (branchY F q t hp) ^ m ∧
      branchValuation F q t hp ht hs (σ g) = branchValuation F q t hp ht hs g ∧
      localResidue (branchEval F q t hp) (v : BranchRing F q t hp) =
        ζ ^ m * localResidue (branchEval F q t hp) (u : BranchRing F q t hp) := by
  let R := BranchRing F q t hp
  let e := branchFieldMap F q t hp
  let ρ := localResidue (branchEval F q t hp)
  let y := branchY F q t hp
  let σ := coverKummerGenerator F q ζ hζ
  let δ := deckMarkLocal F q ζ hζ t hp
  let c : K →+* R := (algebraMap (Chart F q) R).comp (algebraMap K (Chart F q))
  have hζn : ζ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (NeZero.ne q)] at hζ
    exact zero_ne_one hζ
  let β := Units.map c.toMonoidHom (Units.mk0 ζ hζn)
  let v := β ^ m * Units.map δ.toMonoidHom u
  have hσ (a : R) : σ (e a) = e (δ a) :=
    coverKummerGenerator_agrees_mark F q ζ hζ t hp a
  have hy : δ y = (β : R) * y := deckMarkLocal_y F q ζ hζ t hp
  have hv : σ g = e v * e y ^ m := by
    change g = e u * e y ^ m at hu
    rw [hu, map_mul, map_zpow₀, hσ, hσ, hy, map_mul, mul_zpow]
    simp only [v, Units.val_mul, map_mul, map_unit_zpow_branch, Units.coe_map, RingHom.coe_toMonoidHom]
    ring
  change ∃ v : Rˣ, σ g = e v * e y ^ m ∧ _ ∧ _
  refine ⟨v,hv,?_,?_⟩
  · rw [(branchValuation_of_signedUnit F q t hp ht hs (σ g) m v hv).1,
      (branchValuation_of_signedUnit F q t hp ht hs g m u hu).1]
  · have hβ : ρ (β : R) = ζ := by
      change localResidue _ (algebraMap (Chart F q) R (algebraMap K (Chart F q) ζ)) = ζ
      rw [localResidue_map]
      exact (evalPoint F q t 0 hp).commutes ζ
    change ρ (v : R) = ζ ^ m * ρ (u : R)
    simp only [v, Units.val_mul, map_mul, map_unit_zpow_branch, Units.coe_map, RingHom.coe_toMonoidHom, hβ]
    exact congrArg (ζ ^ m * ·) (deckMarkLocal_fixed_residue F q ζ hζ t hp (u : R))

end

end FactorizationAlgebra.CyclicCoverMarks
