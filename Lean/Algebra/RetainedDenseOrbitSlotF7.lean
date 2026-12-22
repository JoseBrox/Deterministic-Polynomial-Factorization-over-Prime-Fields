module

public import FactorizationAlgebra.RetainedDenseOrbitSlot
public import RetainedDenseOrbitCursorF7
meta import FactorizationAlgebra.RetainedDenseOrbitSlot
meta import RetainedDenseOrbitCursorF7
meta import RetainedDenseOrbitPrefixF7
meta import RetainedDenseOrbitStageF7
meta import RetainedDensePivotRunF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The two genuine F7 reductions use the slot-update runner. Test
widths, all bank cells, and the same malformed/zero-budget controls. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitSlotF7
open FirstMarkPositiveF7 DenseOrbitSlot
open StreamingPivotBankF7 (fRows left weights)

local instance denseSlotF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)

theorem same_issued_prefix (m : ℕ) :
    runPrefix fRows (2 : k) left weights 2 m = DenseOrbitPrefix.run fRows (2 : k) left weights 2 m :=
  (prefix_exact fRows 2 left weights 2 m).trans (DenseOrbitCursorF7.same_issued_prefix m)

def observed (stage : ℕ) : Option (List ℕ × Option ℕ × Bool × List (List (List ℕ))) := do
  let .done t remainder := runPrefix fRows (2 : k) left weights 2 stage | none
  let zs := (DenseOrbitPrefixF7.readCells t.carry).all (·.all (· == 0))
  pure ([stage+1,DenseOrbitPrefix.width 7 4 2 stage,t.loaded],remainder,zs,
    List.ofFn fun i : J => DenseOrbitPrefixF7.readCells t.bank[i])

def check (stage n loaded : ℕ) (credit : Option ℕ) (short : List (List (List ℕ))) : IO Unit := do
  let got := observed stage
  let allCells := short.map (·.map fun l => List.ofFn (fun j : Fin n => l[j.val]?.getD 0))
  if got ≠ some ([stage+1,n,loaded],credit,true,allCells) then
    throw (IO.userError ("indexed-slot orbit prefix differed: " ++ reprStr got))
  IO.println (repr ([stage+1,n,loaded],credit,short))

def guardProbe : Option ℕ :=
  match runFuel weights (fun _ => none) 1 DensePivotRunF7.malformed with
  | .guard _ i => some i.val
  | _ => none

def fuelProbe : Bool :=
  match runFuel weights (fun _ => none) 0 (DensePivotRun.start : DensePivotRun.State k (2+1) 20) with
  | .fuel _ => true
  | _ => false

#eval show IO Unit from do
  check 1 20 9 (some 514) DenseOrbitPrefixF7.exp2
  check 2 33 9 (some 862) DenseOrbitStageF7.shortBank
  if (guardProbe, fuelProbe) ≠ (some 2,true) then
    throw (IO.userError ("indexed failure result differed: " ++ reprStr (guardProbe,fuelProbe)))
  IO.println (repr (guardProbe,fuelProbe))

end PrimeFieldFactorization.RiemannRoch.DenseOrbitSlotF7
