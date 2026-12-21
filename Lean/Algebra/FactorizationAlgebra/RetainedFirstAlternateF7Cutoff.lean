module

public import FactorizationAlgebra.RetainedFirstAlternateF7Port
public import FactorizationAlgebra.RetainedCubicUnitConjugator

/-! The distinct F7 port chooses the residues of the proof-side
split unit itself. The ratio to each *actual* Hensel scale has
constant residue one and is regular, so its conjugator has exactly
zero norm order at every original mark, not just some cutoff. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateCutoffPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateCutoffIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateCutoffFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateCutoffGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "G" => firstMarkN4Target (F := F) (0 : k)
local notation "Bₗ" => LaurentSeries k
local notation "J" => Fin (2+1)

private def psUnit (g : PowerSeries k) (hg : g.constantCoeff ≠ 0) : (PowerSeries k)ˣ :=
  ((PowerSeries.isUnit_iff_constantCoeff (φ := g)).mpr (isUnit_iff_ne_zero.mpr hg)).unit

private theorem psUnit_value (g : PowerSeries k) (hg : g.constantCoeff ≠ 0) :
    (psUnit g hg : PowerSeries k) = g := IsUnit.unit_spec _

private def psInverse (g : PowerSeries k) (hg : g.constantCoeff ≠ 0) : PowerSeries k :=
  ↑((psUnit g hg)⁻¹)

private theorem psInverse_map (g : PowerSeries k) (hg : g.constantCoeff ≠ 0) :
    (infinityPS (psInverse g hg) : Bₗ) = (infinityPS g)⁻¹ := by
  rw [psInverse,map_units_inv,psUnit_value]

private theorem psInverse_const (g : PowerSeries k) (hg : g.constantCoeff ≠ 0) :
    (psInverse g hg).constantCoeff = (g.constantCoeff)⁻¹ := by
  rw [psInverse,map_units_inv,psUnit_value]

private theorem psDense_const (g : PowerSeries k) : (infinityPS g : Bₗ).coeff 0 = g.constantCoeff := by
  exact (HahnSeries.ofPowerSeries_apply_coeff g (0 : ℕ)).trans
    (PowerSeries.coeff_zero_eq_constantCoeff_apply g)

private theorem altSelectedRoot (j : Fin 3) (h : tp j = 0) :
    (alternateSource j).residueRoot = 1 := by
  rw [alternateSource_root]
  fin_cases j <;> first | exact rfl | exact False.elim ((by decide : tp _ ≠ 0) h)

private theorem altOffRoot (j : Fin 3) (h : tp j ≠ 0) :
    -(tp j)/(alternateSource j).residueRoot = 1 := by
  rw [alternateSource_root]
  fin_cases j
  · exact (h rfl).elim
  · change -(1 : k) / 6 = 1
    rw [show -(1 : k) = 6 by decide,div_self (by decide)]
  · change -(6 : k) / 1 = 1
    rw [div_one]
    decide

variable (j : Fin 3)
local notation "T" => tp j
local notation "Src" => alternateSource j
local notation "Lₗ" => BranchLocalField F (2+1) (tp j)
local notation "ι" => branchCoverMap F (2+1) (tp j)
local notation "κ" => algebraMap Bₗ Lₗ
local notation "Y" => AdjoinRoot.root (branchLocalEquation F (2+1) (tp j))

private def altGamma (j : Fin 3) : PowerSeries k :=
  let s := alternateSource j
  let U := branchNormUnitPart F G s.w
  branchHenselRoot (2+1) s.residueRoot (branchUnitRatio (tp j) U.num U.denom s.denominatorRegular)

private theorem altGamma_const (j : Fin 3) :
    (altGamma j).constantCoeff = (alternateSource j).residueRoot :=
  branchHenselRoot_const _ _ _

private theorem altGamma_const_ne (j : Fin 3) : (altGamma j).constantCoeff ≠ 0 := by
  rw [altGamma_const]
  exact (alternateSource j).rootNonzero

private theorem alt_map_a :
    ι (a : Lf) = Y - κ (infinityPS (branchTaylorSeries (tp j) X)) := by
  change ι (y-x) = _
  rw [map_sub]
  rw [show ι y = Y from branchCoverMap_y F (2+1) (tp j)]
  change Y - ι (AdjoinRoot.of (coverKummerPolynomial F (2+1)) (algebraMap k[X] Kb X)) = _
  rw [branchCoverMap_of,branchRatFuncMap_poly,branchPolynomialMap_apply]

set_option maxHeartbeats 650000 in
private theorem alt_ratio_selected [Fact (Irreducible (branchLocalEquation F (2+1) (tp j)))]
    (hj : tp j = 0) :
    let r := branchSourceScale hp hsep Src
    let x := ι (a : Lf)/r
    cubicLocalRegular x ∧ cubicLocalResidue x = 1 := by
  let g := altGamma j
  let gn : g.constantCoeff ≠ 0 := altGamma_const_ne j
  let Ginv := psInverse g gn
  let H := branchTaylorSeries (tp j) (X^2-(1 : k[X]))
  have hH : H.constantCoeff ≠ 0 := by
    change (branchTaylorSeries (tp j) _).constantCoeff ≠ 0
    rw [branchTaylorSeries_const,hj]
    simp
  let Hinv := psInverse H hH
  let r := branchSourceScale hp hsep Src
  have hr : r = κ (infinityPS g)*Y := by
    change κ (infinityPS g)*Y^(Src).w = _
    rw [alternateSource_description,ite_eq_left hj,zpow_one]
  have hrad : (branchRatFuncMap (tp j) (coverRadicand F)).order = 1 :=
    branchRadicand_order F (tp j) hsep (Src).isRoot
  have hYn : (Y : Lₗ) ≠ 0 := by
    intro hy
    have H0 := branchLocal_root_pow F (2+1) (tp j)
    rw [hy,zero_pow (by decide : (2+1 : ℕ) ≠ 0)] at H0
    have H1 := (map_eq_zero_iff κ (algebraMap Bₗ Lₗ).injective).mp H0.symm
    rw [H1,HahnSeries.order_zero] at hrad
    omega
  have hg : (κ (infinityPS g) : Lₗ) ≠ 0 := by
    have gg : g ≠ 0 := by intro H0; exact gn (by rw [H0,map_zero])
    exact (map_ne_zero κ).mpr ((map_ne_zero_iff infinityPS (HahnSeries.ofPowerSeries_injective (Γ := ℤ))).mpr gg)
  have hHn : (κ (infinityPS H) : Lₗ) ≠ 0 := by
    have hh : H ≠ 0 := by intro H0; exact hH (by rw [H0,map_zero])
    exact (map_ne_zero κ).mpr ((map_ne_zero_iff infinityPS (HahnSeries.ofPowerSeries_injective (Γ := ℤ))).mpr hh)
  have hY3 : (Y : Lₗ)^3 =
      κ (infinityPS (branchTaylorSeries (tp j) X))*κ (infinityPS H) := by
    rw [show 3 = 2+1 by decide,branchLocal_root_pow,coverRadicand,branchRatFuncMap_poly]
    have hF : F = X*(X^2-(1 : k[X])) := by unfold F; ring
    calc
      _ = κ (branchPolynomialMap (tp j) (X*(X^2-(1 : k[X])))) :=
        congrArg (fun P : k[X] => κ (branchPolynomialMap (tp j) P)) hF
      _ = _ := by rw [map_mul,map_mul,branchPolynomialMap_apply,branchPolynomialMap_apply]
  have hDecomp : ι (a : Lf)/r =
      κ (infinityPS Ginv) * (Y : Lₗ)^(0 : ℕ) +
      κ (infinityPS (-(Ginv*Hinv))) * (Y : Lₗ)^(2 : ℕ) := by
    rw [alt_map_a,hr,pow_zero,mul_one,map_neg,map_neg,map_mul,map_mul]
    rw [show infinityPS Ginv = (infinityPS g)⁻¹ from psInverse_map g gn,
      show infinityPS Hinv = (infinityPS H)⁻¹ from psInverse_map H hH,map_inv₀,map_inv₀]
    field_simp [hg,hHn,hYn]
    linear_combination hY3
  change cubicLocalRegular (ι (a : Lf)/r) ∧ cubicLocalResidue (ι (a : Lf)/r) = 1
  rw [hDecomp]
  constructor
  · exact cubicLocalRegular_add
      (cubicLocalRegular_monomial _ (0 : J) ⟨Ginv,rfl⟩)
      (cubicLocalRegular_monomial _ (2 : J) ⟨-(Ginv*Hinv),rfl⟩)
  · rw [cubicLocalResidue_add,
      show cubicLocalResidue (κ (infinityPS Ginv) * (Y : Lₗ)^0) =
        (infinityPS Ginv : Bₗ).coeff 0 from (cubicLocalResidue_monomial _ (0 : J)).trans (ite_eq_left rfl),
      show cubicLocalResidue (κ (infinityPS (-(Ginv*Hinv))) * (Y : Lₗ)^2) =
        0 from (cubicLocalResidue_monomial _ (2 : J)).trans (ite_eq_right (by decide)),
      add_zero,psDense_const]
    change (psInverse g gn).constantCoeff = 1
    rw [psInverse_const,altGamma_const,altSelectedRoot j hj,inv_one]

set_option maxHeartbeats 650000 in
private theorem alt_ratio_off [Fact (Irreducible (branchLocalEquation F (2+1) (tp j)))]
    (hj : tp j ≠ 0) :
    let r := branchSourceScale hp hsep Src
    let x := ι (a : Lf)/r
    cubicLocalRegular x ∧ cubicLocalResidue x = 1 := by
  let g := altGamma j
  let gn : g.constantCoeff ≠ 0 := altGamma_const_ne j
  let Ginv := psInverse g gn
  let A := -(branchTaylorSeries (tp j) X*Ginv)
  let r := branchSourceScale hp hsep Src
  have hr : r = κ (infinityPS g) := by
    change κ (infinityPS g)*Y^(Src).w = _
    rw [alternateSource_description,ite_eq_right hj,zpow_zero,mul_one]
  have hDecomp : ι (a : Lf)/r =
      κ (infinityPS A) * (Y : Lₗ)^(0 : ℕ) +
      κ (infinityPS Ginv) * (Y : Lₗ)^(1 : ℕ) := by
    rw [alt_map_a,hr,pow_zero,pow_one,mul_one]
    dsimp only [A]
    rw [map_neg,map_neg,map_mul,map_mul,
      show infinityPS Ginv = (infinityPS g)⁻¹ from psInverse_map g gn,map_inv₀,div_eq_mul_inv]
    ring
  change cubicLocalRegular (ι (a : Lf)/r) ∧ cubicLocalResidue (ι (a : Lf)/r) = 1
  rw [hDecomp]
  constructor
  · exact cubicLocalRegular_add
      (cubicLocalRegular_monomial _ (0 : J) ⟨A,rfl⟩)
      (cubicLocalRegular_monomial _ (1 : J) ⟨Ginv,rfl⟩)
  · rw [cubicLocalResidue_add,
      show cubicLocalResidue (κ (infinityPS A) * (Y : Lₗ)^0) =
        (infinityPS A : Bₗ).coeff 0 from (cubicLocalResidue_monomial _ (0 : J)).trans (ite_eq_left rfl),
      show cubicLocalResidue (κ (infinityPS Ginv) * (Y : Lₗ)^1) =
        0 from (cubicLocalResidue_monomial _ (1 : J)).trans (ite_eq_right (by decide)),
      add_zero,psDense_const]
    change (-(branchTaylorSeries (tp j) X*psInverse g gn)).constantCoeff = 1
    rw [map_neg,map_mul,psInverse_const,branchTaylorSeries_const,eval_X,altGamma_const,
      ← neg_mul,← div_eq_mul_inv]
    exact altOffRoot j hj

set_option maxHeartbeats 650000 in
theorem alternateActualScale_unitConjugator :
    let _ : Fact (Irreducible (branchLocalEquation F (2+1) (tp j))) :=
      ⟨branchLocal_irreducible F hp (tp j) hsep (Src).isRoot⟩
    let r := branchSourceScale hp hsep Src
    let τ := branchLocalDeck F (2+1) (tp j) D.zeta D.zeta_pow_eq_one
    let x := ι (a : Lf)/r
    ∃ S : Lₗˣ, (S : Lₗ) = 1+x+x*τ x ∧
      ι (a : Lf) = (S : Lₗ)*r/τ (S : Lₗ) ∧
      (Algebra.norm Bₗ (S : Lₗ)).order = 0 := by
  let _ : Fact (Irreducible (branchLocalEquation F (2+1) (tp j))) :=
    ⟨branchLocal_irreducible F hp (tp j) hsep (Src).isRoot⟩
  let _ : FiniteDimensional Bₗ Lₗ := Module.Finite.of_basis (branchLocalPowerBasis F (2+1) (tp j))
  let r := branchSourceScale hp hsep Src
  let τ := branchLocalDeck F (2+1) (tp j) D.zeta D.zeta_pow_eq_one
  let x := ι (a : Lf)/r
  have hRatio : cubicLocalRegular x ∧ cubicLocalResidue x = 1 := by
    by_cases h : tp j = 0
    · exact alt_ratio_selected j h
    · exact alt_ratio_off j h
  have hnr : Algebra.norm Bₗ r = Algebra.norm Bₗ (ι (a : Lf)) := by
    rw [markedGluing_norm_map F 2 (tp j) D.zeta (splitInfinity_primitive D),a_norm]
    exact branchSourceScale_norm hp hsep (by decide : Odd (2+1)) h3 D.zeta D.zeta_pow_eq_one Src
  have hN0 : Algebra.norm Bₗ (ι (a : Lf)) ≠ 0 :=
    Algebra.norm_ne_zero_iff.mpr ((map_ne_zero ι).mpr a.ne_zero)
  have hNx : Algebra.norm Bₗ x = 1 := by
    change Algebra.norm Bₗ (ι (a : Lf)/r) = _
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,hnr,mul_inv_cancel₀ hN0]
  have hThree : (3 : k) ≠ 0 := by decide
  obtain ⟨S,hS,hEq,hOrd⟩ := cubicLocalUnitConjugator D.zeta (splitInfinity_primitive D)
    hsep (Src).isRoot hThree x hNx hRatio.1 hRatio.2
  have hr : r ≠ 0 := by intro hr; exact hN0 (by rw [← hnr,hr,Algebra.norm_zero])
  have hs : τ (S : Lₗ) ≠ 0 := (map_ne_zero τ).mpr S.ne_zero
  have hh : ι (a : Lf) = (S : Lₗ)*r/τ (S : Lₗ) := by
    apply (eq_div_iff hs).mpr
    change ι (a : Lf)/r*τ (S : Lₗ) = S at hEq
    field_simp [hr] at hEq
    simpa only [mul_comm r (S : Lₗ)] using hEq
  exact ⟨S,hS,hh,hOrd⟩

end
end PrimeFieldFactorization.FirstAlternateF7
