import FactorizationAlgebra.HermitePreparedInfinityJet

/-! Runtime regression for the Lake-built prepared Hermite solver. The
guards execute trusted-input examples but are not used in any proof. -/
namespace HermitePreparedSmoke
open Polynomial PrimeFieldFactorization.RiemannRoch
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Use a genuine Mathlib polynomial representation without invoking the
-- noncomputable Polynomial semiring operations to construct the input.
private def packed (a : Array (ZMod 7)) : (ZMod 7)[X] :=
  .ofCoeff {
    support := (Finset.range a.size).filter (fun k => a.getD k 0 ≠ 0)
    toFun := fun k => a.getD k 0
    mem_support_toFun := by
      intro k
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
      by_contra! h
      exact hz (by rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none_iff.mpr h]; rfl)
  }

private def F : (ZMod 7)[X] := packed #[0,1,1]
-- Numerators 1 and Y-X, with d=1 and denominator 1.
private def B (j i : Fin 2) : (ZMod 7)[X] :=
  if j = 0 then (if i = 0 then packed #[1] else packed #[])
  else (if i = 0 then packed #[0,-1] else packed #[1])

private def w : Fin 2 → ℕ := fun _ => 1
private def req (r : ℤ) : Fin 2 → ℤ := fun j => if j = 0 then r else -1
private def T := buildHermiteJetTables F 1 (-1) B
private def H := hermiteJetCap T w
private def powerTable := buildInfinityPowerTable 2 3 T.radicand
private def rows : Array (Array (ZMod 7)) := Array.ofFn fun r : Fin 3 =>
  Array.ofFn fun i : Fin 2 =>
    hermitePreparedJet T powerTable H w (hermiteCommonOrders (req 2) H 0)
      ⟨0,⟨r.val, have hr := r.isLt; by decide +revert⟩⟩ ⟨i,⟨0,Nat.zero_lt_succ 0⟩⟩
private def hit (r : ℤ) :=
  (solveHermitePrepared F 1 (-1) B 0 w (req r)).isSome

#guard H == 1
#guard powerTable.map (Array.map ZMod.val) == #[#[1,0,0], #[1,4,6]]
#guard rows.map (Array.map ZMod.val) == #[#[0,0], #[1,4], #[0,6]]
#guard hit 1 && !(hit 2)

end HermitePreparedSmoke
