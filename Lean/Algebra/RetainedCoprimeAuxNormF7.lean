module

public import FactorizationAlgebra.RetainedCoprimeAuxNorm
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7
public import RetainedAffineFieldExtensionF7

/-! A genuine quadratic coefficient extension and a cubic split cover.
The explicit auxiliary unit uses the F₄₉ coefficient in a deck ratio;
the coprime descent is tested without any divisor receipt. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.CoprimeAuxNormF7
noncomputable section

open FirstMarkPositiveF7 (F hm hI ht hder' hz)
open AffineFieldExtensionF7 (K49 constantModulus modulus_irreducible degree_two u)

local instance coprimeNormSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance coprimeNormFortyNine : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local notation "k" => ZMod 7
local notation "Q" => (2+1)
local notation "e" => algebraMap k K49
local notation "F'" => F.map e
local notation "L" => CoverFunctionField F Q
local notation "L'" => CoverFunctionField F' Q
local notation "Ex" => RatFunc K49

local instance coprimeNormFinite49 : Finite K49 := by
  let : Module.Finite k K49 := Module.finite_of_finrank_eq_succ degree_two
  exact Module.finite_of_finite (R := k)

local instance coprimeNormOrigCover : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance coprimeNormExtCover : Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap k K49)) (2+1))) :=
  ⟨cover_kummer_irreducible F' (by decide : Nat.Prime (2+1)) (e 0) (ht.map e) (by
    rw [derivative_map,eval_map_apply]
    exact (map_ne_zero e).mpr hder')⟩

local notation "Y" => coverBranchCoordinate (F := F') (q := Q)
local notation "σ" => coverKummerGenerator F' Q (e (2:k))
  (IsPrimitiveRoot.pow_eq_one (IsPrimitiveRoot.map_of_injective hz (RingHom.injective e)))

def auxiliaryTwist : L' := Y-coverPolynomial F' Q (C u)

theorem auxiliaryTwist_ne_zero : auxiliaryTwist ≠ 0 := by
  intro h
  have he : Y = coverPolynomial F' Q (C u) := sub_eq_zero.mp h
  have H := congrArg (·^Q) he
  rw [coverBranchCoordinate_pow] at H
  let ρ := (AdjoinRoot.of (coverKummerPolynomial F' Q)).comp (algebraMap K49[X] Ex)
  have H' : coverPolynomial F' Q F' = coverPolynomial F' Q ((C u)^Q) :=
    H.trans (map_pow ρ _ _).symm
  have hP := (RatFunc.algebraMap_injective K49)
    ((AdjoinRoot.of (coverKummerPolynomial F' Q)).injective H')
  have hd := congrArg Polynomial.natDegree hP
  rw [natDegree_map_eq_of_injective (e).injective,FirstMarkPositiveF7.hd,← C_pow,natDegree_C] at hd
  contradiction

def auxiliary : L'ˣ :=
  Units.mk0 Y (coverBranchCoordinate_ne_zero (hm.map e)) *
    (Units.mk0 auxiliaryTwist auxiliaryTwist_ne_zero /
      Units.mk0 (σ auxiliaryTwist) ((map_ne_zero σ).mpr auxiliaryTwist_ne_zero))

local instance coprimeNormCoverDim : FiniteDimensional Ex L' :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (coverKummerPolynomial F' Q)).ne_zero).finite

theorem auxiliary_norm :
    Algebra.norm Ex (auxiliary : L') = algebraMap K49[X] Ex F' := by
  change Algebra.norm Ex (Y * (auxiliaryTwist / σ auxiliaryTwist)) = _
  rw [div_eq_mul_inv,map_mul,map_mul,Algebra.norm_inv,Algebra.norm_eq_of_algEquiv σ,
    mul_inv_cancel₀ (Algebra.norm_ne_zero_iff.mpr auxiliaryTwist_ne_zero),mul_one]
  rw [show Algebra.norm Ex Y = (-1)^Q * -(coverRadicand F') from
    norm_root_X_pow_sub_C (by decide : Q ≠ 0), (by decide : Odd Q).neg_one_pow,
    neg_mul_neg,one_mul]

theorem descended_same_norm :
    ∃ b : Lˣ, Algebra.norm (RatFunc k) (b : L) = algebraMap k[X] (RatFunc k) F :=
  CoprimeAuxNorm.norm_of_coprime (2:k) hz F auxiliary auxiliary_norm (by rw [degree_two]; decide)

end
end PrimeFieldFactorization.RiemannRoch.CoprimeAuxNormF7
