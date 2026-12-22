module

public import FactorizationAlgebra.RetainedMarkedNormOrbit
public import RetainedMarkedCoefficientFrobeniusF7

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MarkedNormOrbitF7
open AffineFieldExtensionF7 MarkedCoefficientFrobeniusF7
noncomputable section

local notation "k" => ZMod 7
local instance orbitFrobPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance orbitFrobF49Irred : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local instance orbitFrobCoverIrred :
    Fact (Irreducible (coverKummerPolynomial (radicand.map (algebraMap k K49)) (1+1))) :=
  ⟨CoefficientFrobeniusF7.cover_irreducible⟩
local instance orbitFrobTwo : NeZero 2 := ⟨by decide⟩

local notation "Fext" => radicand.map (algebraMap k K49)
local notation "G" => coverKummerPolynomial Fext 2
local notation "t₀" => algebraMap k K49 (1:k)
local notation "R" => BranchRing Fext 2 t₀ hp
local notation "L" => CoverFunctionField Fext 2
local notation "ρ" => localResidue (branchEval Fext 2 t₀ hp)
local notation "j" => branchFieldMap Fext 2 t₀ hp
local notation "Y" => branchY Fext 2 t₀ hp
local notation "frob49" => CoefficientFrobenius.scheduled K49 radicand 2

def localWord : R := 1 + MarkedNormCocycle.localConstant (F := radicand) (n := 1)
  (1:k) actual_mark_root u * Y

theorem localWord_residue : ρ localWord = 1 := by
  have hy : ρ Y = 0 := by
    rw [localResidue_map]
    exact evalPoint_y _ _ _ _ _
  rw [localWord,map_add,map_mul,map_one,hy,mul_zero,add_zero]

theorem localWord_unit : IsUnit localWord :=
  (localResidue_ne_zero_iff_unit _ _).mp (by rw [localWord_residue]; exact one_ne_zero)

def fixtureV : Lˣ := Units.map (j).toMonoidHom localWord_unit.unit
def fixtureB : Lˣ := Units.map (frob49).toMonoidHom fixtureV / fixtureV

private theorem absV :
    (fixtureV : L) = 1 + AdjoinRoot.of G (coverConstant u) * AdjoinRoot.root G := by
  change j (localWord_unit.unit : R) = _
  rw [localWord_unit.unit_spec,localWord,map_add,map_mul,map_one,
    MarkedNormCocycle.localConstant_field (F := radicand) (n := 1) (1:k) actual_mark_root,
    coverMarkFieldMap_on_chart,coverChartMap_y]
  rfl

theorem fixtureB_ne_one : (fixtureB : L) ≠ 1 := by
  intro h
  change (↑(Units.map (frob49).toMonoidHom fixtureV / fixtureV) : L) = _ at h
  rw [Units.val_div_eq_div_val] at h
  change frob49 (fixtureV : L) / (fixtureV : L) = 1 at h
  have he := (div_eq_one_iff_eq fixtureV.ne_zero).mp h
  rw [absV,map_add,map_mul,map_one,CoefficientFrobeniusF7.generator_and_coordinates.1,
    CoefficientFrobeniusF7.generator_and_coordinates.2.2,map_neg (coverConstant : K49 →+* RatFunc K49),map_neg (AdjoinRoot.of G)] at he
  have h2 : (2 : L) ≠ 0 := by
    have hh : (2:k) ≠ 0 := by decide
    exact fun hz => hh
      ((algebraMap k L).injective ((map_ofNat (algebraMap k L) 2).trans (hz.trans (map_zero _).symm)))
  have hu : AdjoinRoot.of G (coverConstant u) ≠ 0 := by
    have hu' : u ≠ 0 := fun h => points_distinct (h.trans (by rw [h,neg_zero]))
    exact (map_ne_zero ((AdjoinRoot.of G).comp coverConstant)).mpr hu'
  have hy : AdjoinRoot.root G ≠ 0 := by
    have h := branchY_ne_zero Fext 2 t₀ hp actual_mark_simple
    intro hz
    have heY : j Y = AdjoinRoot.root G := by
      rw [coverMarkFieldMap_on_chart,coverChartMap_y]
    exact h (branchFieldMap_injective Fext 2 t₀ hp (heY.trans (hz.trans (map_zero _).symm)))
  have hm := mul_ne_zero hu hy
  have he' := add_left_cancel he
  apply mul_ne_zero h2 hm
  linear_combination -he'

/-- The nontrivial b from the actual marked function 1+uY has
exact order-two relative orbit product 1, and the cyclic theorem
returns its quotient witness on the same field. -/
theorem actual_cyclic_witness :
    (∏ i ∈ Finset.range 2, (frob49^i) (fixtureB : L)) = 1 ∧
      ∃ v : Lˣ, frob49 (v : L) / (v : L) = (fixtureB : L) := by
  have htwo : frob49^2 = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (CoefficientFrobeniusF7.exact_period_two.symm ▸ dvd_refl 2)
  have he : frob49 (frob49 (fixtureV : L)) = (fixtureV : L) :=
    DFunLike.congr_fun htwo (fixtureV : L)
  have hB : (fixtureB : L) = frob49 (fixtureV : L) / (fixtureV : L) :=
    Units.val_div_eq_div_val _ _
  have hP : (∏ i ∈ Finset.range 2, (frob49^i) (fixtureB : L)) = 1 := by
    rw [Finset.prod_range_succ,Finset.prod_range_succ,Finset.prod_range_zero,pow_zero,pow_one,
      RingHom.one_def,RingHom.id_apply,one_mul,hB,map_div₀,he]
    have hn : frob49 (fixtureV : L) ≠ 0 := (map_ne_zero frob49).mpr fixtureV.ne_zero
    field_simp [fixtureV.ne_zero,hn]
    exact div_self fixtureV.ne_zero
  exact ⟨hP,MarkedNormOrbit.exists_cyclic_div frob49 2 (by decide)
    CoefficientFrobeniusF7.exact_period_two fixtureB hP⟩

end
end PrimeFieldFactorization.RiemannRoch.MarkedNormOrbitF7
