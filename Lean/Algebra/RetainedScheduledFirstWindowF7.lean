module

public import FactorizationAlgebra.RetainedScheduledFirstWindow
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7
public import RetainedFirstWindowNormF7

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ScheduledFirstWindowF7
noncomputable section

open FirstMarkPositiveF7
open ScheduledFirstWindow

local instance scheduledSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance scheduledThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 7
local notation "Next" => ScheduledField.At 7 3 2
local notation "φ" => algebraMap k Next

/-- The actual prime-field original is X³−X, with mark 0 and
primitive cube root 2. No chosen next field is an input. -/
def original : Original 7 2 1 k where
  source := F
  monic := hm
  separable := hsep
  splits := hsplit
  degree := hd
  degree_pos := by decide
  odd := by decide
  base_rank := by rw [Module.finrank_self,show ((7 : ℕ) : ZMod 3) = 1 by decide,orderOf_one]
  zeta := 2
  primitive := hz
  mark := 0
  root := by
    rw [Algebra.algebraMap_self,Polynomial.map_id]
    exact FirstMarkPositiveF7.ht

local notation "G" => liftedPolynomial original
local notation "L₂" => CoverFunctionField G (2+1)

theorem actual_rank : Module.finrank k Next = 3 :=
  (scheduled_rank original).trans FirstWindowNormF7.degree_two_window

theorem actual_values : (chart original).zeta = (2 : Next) ∧ liftedMark original = 0 := by
  rw [chart_zeta,liftedMark]
  change embedding original (2 : k) = (2 : Next) ∧ embedding original (0 : k) = 0
  exact ⟨map_natCast (embedding original) 2,map_zero _⟩

theorem actual_target :
    firstMarkN4Target (F := G) (liftedMark original) = algebraMap Next[X] (RatFunc Next) (-X) := by
  have hD : (G).derivative.eval 0 = -1 := by
    change (F.map φ).derivative.eval 0 = -1
    calc
      (F.map φ).derivative.eval 0 = (F.map φ).derivative.eval (φ (0:k)) := by rw [map_zero]
      _ = φ (F.derivative.eval 0) := by rw [derivative_map,eval_map_apply]
      _ = -1 := by rw [hder,map_neg,map_one]
  rw [actual_values.2,firstMarkN4Target,hD]
  simp

/-- The original marks are mounted in the actual F_(7³) field and
the unchanged first norm is −X. This is a kernel existence fixture,
not execution of a field representation or root search. -/
theorem actual_mounted_norm :
    let _ : Fact (Irreducible (coverKummerPolynomial G (2+1))) := ⟨irreducible original⟩
    ∃ a : L₂ˣ, Algebra.norm (RatFunc Next) (a : L₂) = algebraMap Next[X] (RatFunc Next) (-X) := by
  let _ : Fact (Irreducible (coverKummerPolynomial G (2+1))) := ⟨irreducible original⟩
  obtain ⟨_,a,_,hn⟩ := first_promise original
  exact ⟨a,hn.trans actual_target⟩

end
end PrimeFieldFactorization.RiemannRoch.ScheduledFirstWindowF7
