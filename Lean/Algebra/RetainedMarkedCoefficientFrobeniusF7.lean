module

public import FactorizationAlgebra.RetainedMarkedCoefficientFrobenius
public import RetainedCoefficientFrobeniusF7

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MarkedCoefficientFrobeniusF7
open AffineFieldExtensionF7

noncomputable section

local notation "k" => ZMod 7
local instance markedFrobPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance markedFrobF49Irred : Fact (Irreducible constantModulus) := ⟨modulus_irreducible⟩
local instance markedFrobCoverIrred :
    Fact (Irreducible (coverKummerPolynomial (radicand.map (algebraMap k K49)) 2)) :=
  ⟨CoefficientFrobeniusF7.cover_irreducible⟩
local instance markedFrobTwo : NeZero 2 := ⟨by decide⟩

local notation "F" => radicand.map (algebraMap k K49)
local notation "A" => Chart F 2
local notation "H" => equation F 2
local notation "t₀" => algebraMap k K49 1

theorem actual_mark_root : (F).eval t₀ = 0 := by
  rw [eval_map_apply]
  have h : radicand.eval (1:k) = 0 := by simp [radicand]
  rw [h,map_zero]

theorem actual_mark_simple : (F).derivative.eval t₀ ≠ 0 := by
  rw [Polynomial.derivative_map,eval_map_apply]
  have h : radicand.derivative.eval (1:k) = (2:k) := by
    norm_num [radicand,derivative_pow]
  rw [h]
  exact fun hz => (by decide : (2:k) ≠ 0)
    ((algebraMap k K49).injective (hz.trans (map_zero _).symm))

theorem hp : (0 : K49)^2 = (F).eval t₀ := by rw [actual_mark_root,zero_pow (by decide)]

local notation "ev" => branchEval F 2 t₀ hp
local notation "R" => BranchRing F 2 t₀ hp
local notation "res" => localResidue ev
local notation "fr" => MarkedCoefficientFrobenius.localAction K49 radicand 2 1 hp
local notation "j" => branchFieldMap F 2 t₀ hp
local notation "σ" => CoefficientFrobenius.scheduled K49 radicand 2

def numerator : A := AdjoinRoot.of H (C u) + yCoord F 2

theorem denominator_value : ev (AdjoinRoot.of H (X+1)) = (2:K49) := by
  change evalPoint F 2 t₀ 0 hp (AdjoinRoot.of H (X+1)) = _
  rw [map_add (AdjoinRoot.of H),map_one (AdjoinRoot.of H),
    map_add (evalPoint F 2 t₀ 0 hp),map_one (evalPoint F 2 t₀ 0 hp)]
  change evalPoint F 2 t₀ 0 hp (xCoord F 2) + 1 = _
  rw [evalPoint_x,map_one]
  exact (one_add_one_eq_two : (1:K49) + 1 = 2)

theorem denominator_residue_ne : ev (AdjoinRoot.of H (X+1)) ≠ 0 := by
  rw [denominator_value]
  exact fun hz => (by decide : (2:k) ≠ 0)
    ((algebraMap k K49).injective ((map_ofNat (algebraMap k K49) 2).trans
      (hz.trans (map_zero _).symm)))

def regularFraction : R :=
  IsLocalization.mk' R numerator
    (⟨AdjoinRoot.of H (X+1),denominator_residue_ne⟩ : markDenominators ev)

private theorem u_frob : u^7 = -u := by
  calc
    u^7 = (u^2)^3 * u := by rw [← pow_mul]; exact pow_succ u 6
    _ = e ((3:k)^3) * u := by rw [square_u,map_pow]
    _ = e (-1) * u := by rfl
    _ = -u := by rw [map_neg,map_one,neg_one_mul]

/-- At the actual mark (1,0) on Y²=X²−1 over F49, the genuine
regular fraction (u+Y)/(X+1) has residue u/2. -/
theorem original_residue : res regularFraction = u / 2 := by
  rw [regularFraction,localResidue_fraction]
  change evalPoint F 2 t₀ 0 hp numerator / evalPoint F 2 t₀ 0 hp (AdjoinRoot.of H (X+1)) = _
  rw [numerator,map_add,evalPoint_y,add_zero]
  have h₁ : evalPoint F 2 t₀ 0 hp (AdjoinRoot.of H (C u)) = u := by
    exact (evalPoint F 2 t₀ 0 hp).commutes u
  rw [h₁]
  exact congrArg (u / ·) denominator_value


/-- The non-base residue really moves to -u/2. The same localized
fraction image agrees with the ambient automorphism in the function field. -/
theorem transported_residue :
    res (fr regularFraction) = -u / 2 ∧
      σ (j regularFraction) = j (fr regularFraction) := by
  refine ⟨?_,MarkedCoefficientFrobenius.local_field K49 radicand 2 1 hp _⟩
  rw [MarkedCoefficientFrobenius.local_residue,original_residue,div_pow,ZMod.card,u_frob]
  have he : (2:K49)^7 = 2 := by
    rw [← map_ofNat (algebraMap k K49) 2, ← map_pow]
    rfl
  rw [he]

end
end PrimeFieldFactorization.RiemannRoch.MarkedCoefficientFrobeniusF7
