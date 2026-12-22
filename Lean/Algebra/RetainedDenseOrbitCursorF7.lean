module

public import FactorizationAlgebra.RetainedDenseOrbitCursor
public import RetainedDenseOrbitPrefixF7
meta import FactorizationAlgebra.RetainedDenseOrbitCursor
meta import RetainedDenseOrbitPrefixF7
meta import RetainedDenseOrbitStageF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! Replay the genuine F7 prefix using computed product positions,
never passing the old resident product list to the cursor. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitCursorF7
open FirstMarkPositiveF7 DenseOrbitCursor
open StreamingPivotBankF7 (fRows left weights)

local instance denseCursorF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)

theorem same_issued_prefix (m : ℕ) :
    runPrefix fRows (2 : k) left weights 2 m = DenseOrbitPrefix.run fRows (2 : k) left weights 2 m :=
  prefix_exact (by decide) fRows 2 left weights 2 m

def itinerary : List (Option (ℕ × ℕ)) :=
  List.ofFn fun i : Fin 10 => (rectIndex 3 3 i.val).map (fun ij => (ij.1.val,ij.2.val))

def expectItinerary : List (Option (ℕ × ℕ)) :=
  [some (0,0),some (0,1),some (0,2),some (1,0),some (1,1),some (1,2),some (2,0),some (2,1),some (2,2),none]

theorem itinerary_exact : itinerary = expectItinerary := by decide

def observed (stage : ℕ) : Option (List ℕ × Option ℕ × Bool × List (List (List ℕ))) := do
  let .done t remainder := runPrefix fRows (2 : k) left weights 2 stage | none
  let zs := (DenseOrbitPrefixF7.readCells t.carry).all (·.all (· == 0))
  pure ([stage+1,DenseOrbitPrefix.width 7 4 2 stage,t.loaded],remainder,zs,
    List.ofFn fun i : J => DenseOrbitPrefixF7.readCells t.bank[i])

def check (stage n loaded : ℕ) (credit : Option ℕ) (short : List (List (List ℕ))) : IO Unit := do
  let got := observed stage
  let allCells := short.map (·.map fun l => List.ofFn (fun j : Fin n => l[j.val]?.getD 0))
  if got ≠ some ([stage+1,n,loaded],credit,true,allCells) then
    throw (IO.userError ("on-demand orbit prefix differed: " ++ reprStr got))
  IO.println (repr ([stage+1,n,loaded],credit,short))

#eval show IO Unit from do
  IO.println (repr itinerary)
  check 1 20 9 (some 514) DenseOrbitPrefixF7.exp2
  check 2 33 9 (some 862) DenseOrbitStageF7.shortBank

end PrimeFieldFactorization.RiemannRoch.DenseOrbitCursorF7
