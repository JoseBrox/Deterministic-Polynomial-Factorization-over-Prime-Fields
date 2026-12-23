module

public import FactorizationAlgebra.RetainedPrimaryCoefficientHandoff
public import RetainedPrimaryBinomialFieldF19

/-! The genuine F₁₉ plateau 2→3 and extension 3→4. The nonconstant
old row 1+2U+4U² lands without reduction at positions 0,3,6. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.PrimaryCoefficientHandoffF19
noncomputable section

open PrimaryCoefficientHandoff
local instance primaryHandoffNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local notation "k" => ZMod 19
local notation "ω₁₉" => (4:k)
local notation "pos" => (show (0:ℕ) < 3 by decide)
local notation "ord" => (show (1:ℕ) < 3 by decide)
local notation "Win" l => Window 19 3 l ω₁₉

theorem depths : depth 19 3 2 = 1 ∧ depth 19 3 3 = 1 ∧ depth 19 3 4 = 2 := by
  unfold depth
  rw [show ((19:ℕ):ZMod 3) = 1 by decide,orderOf_one]
  decide

theorem plateau (x : Win 2) :
    adjacent (p := 19) (ell := 2) ord ω₁₉ x =
      cast (congrArg (fun z => PrimaryBinomialField.At 3 z ω₁₉)
        (depths.2.1.trans depths.1.symm).symm) x :=
  adjacent_plateau ord ω₁₉ (depths.2.1.trans depths.1.symm) x

def oldRow : Fin (3 ^ depth 19 3 3) → k :=
  fun i => (![1,2,4] : Fin 3 → k) (Fin.cast (congrArg (3 ^ ·) depths.2.1) i)

def word : Win 3 := (basis pos (depth 19 3 3) ω₁₉).equivFun.symm oldRow

theorem stride_numeric (j : Fin 9) :
    (basis pos (depth 19 3 4) ω₁₉).equivFun (adjacent (p := 19) (ell := 3) ord ω₁₉ word)
      (Fin.cast (congrArg (3 ^ ·) depths.2.2.symm) j) =
       (![1,0,0,2,0,0,4,0,0] : Fin 9 → k) j := by
  have he : depth 19 3 4 = depth 19 3 3 + 1 := by rw [depths.2.1,depths.2.2]
  rw [adjacent_extension_coordinates ord ω₁₉ he,word,LinearEquiv.apply_symm_apply]
  unfold oldRow expandStride
  fin_cases j <;> norm_num [Fin.cast, Matrix.cons_val_zero', Matrix.cons_val_succ']

theorem same_original_labels :
    (fun j => adjacent (p := 19) (ell := 3) ord ω₁₉
        (algebraMap k (Win 3) ((![0,1,-1] : Fin 3 → k) j))) =
      fun j => algebraMap k (Win 4) ((![0,1,-1] : Fin 3 → k) j) :=
  adjacent_label_order ord ω₁₉ _

theorem same_deck_root :
    adjacent (p := 19) (ell := 3) ord ω₁₉ (algebraMap k (Win 3) 11) =
      algebraMap k (Win 4) 11 :=
  adjacent_scalar ord ω₁₉ 11

theorem injective_extension :
    Function.Injective (adjacent (p := 19) (ell := 3) ord ω₁₉) :=
  adjacent_injective (by decide : Nat.Prime 3) (by decide)
    (PrimaryBinomialField.exponent_pos (by decide) PrimaryBinomialFieldF19.original_deck_order)
    PrimaryBinomialFieldF19.radicand_order

end
end PrimeFieldFactorization.RiemannRoch.PrimaryCoefficientHandoffF19
