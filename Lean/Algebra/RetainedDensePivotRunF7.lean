module

public import FactorizationAlgebra.RetainedDensePivotRun
public import RetainedDensePivotCancelF7
meta import FactorizationAlgebra.RetainedDensePivotRun
meta import RetainedDensePivotCancelF7
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! The terminal dense bank of the nine actual alternate F7 packets.
The native interpreter checks all 180 fixed-width bank cells, the
empty carry, and the final budget counter. -/

@[expose] public section

open scoped Polynomial
namespace PrimeFieldFactorization.RiemannRoch.DensePivotRunF7
open FirstMarkPositiveF7 DensePivotRun
open StreamingPivotBankF7 (prepared prepared_key_bound weights)

local instance denseRunF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)
local notation "S" => DensePivotRun.State k (2+1) 20
local notation "W" => DensePivotRun.Words k (2+1) 20

def inputs : List W := DensePivotCancelF7.inputs.map pack

theorem inputs_exact : revealInputs inputs = prepared := by
  have H : inputs.map unpack = DensePivotCancelF7.inputs := by
    simp [inputs,Function.comp_def,unpack_pack]
  simpa only [revealInputs,H] using DensePivotCancelF7.inputs_exact

theorem terminal_certificate :
    ∃ t f, run weights inputs = .done t f ∧ t.loaded = 9 ∧ (reveal t).cols none = 0 ∧
      StreamingPivotBank.SlotOK weights (reveal t) ∧ StreamingPivotBank.KeyBound weights (3*20) (reveal t) ∧
      Submodule.span k[X] (Set.range (StreamingPivotBank.output (reveal t))) =
        StreamingPivotBank.spanList prepared ∧ ShiftDistinct weights (StreamingPivotBank.output (reveal t)) := by
  have kv : ∀ a ∈ revealInputs inputs, shiftedColumnKey weights a ≤ 3*20 := by
    rw [inputs_exact]
    exact prepared_key_bound
  obtain ⟨t,f,hr,hl,hzero,hslot,hkey,hspan,hd⟩ := run_exact weights inputs kv
  have hlen : inputs.length = 9 := by
    rw [← StreamingPivotBankF7.prepared_length, ← inputs_exact]
    simp [revealInputs]
  exact ⟨t,f,hr,hl.trans hlen,hzero,hslot,hkey,by simpa only [inputs_exact] using hspan,hd⟩

def row (v : Vector k 20) : List ℕ := List.ofFn fun i : Fin 20 => v[i].val

def cols (v : W) : List (List ℕ) := List.ofFn fun i : J => row v[i]

def observed : Option (List ℕ × Bool × List (List (List ℕ))) :=
  match run weights inputs with
  | .guard _ _ | .fuel _ => none
  | .done t f =>
    some ([t.loaded, budget inputs-f-1, f], (cols t.carry).all (·.all (· == 0)),
      List.ofFn fun i : J => cols t.bank[i])

def shortBank : List (List (List ℕ)) :=
  [[[6,4,1,2],[],[]],[[5,4,0,6],[1,5,2],[3]],[[1,4,0,3],[4,4,5],[6,6]]]

def expected : List ℕ × Bool × List (List (List ℕ)) :=
  ([9,44,514], true, shortBank.map (·.map fun l => List.ofFn (fun i : Fin 20 => l[i.val]?.getD 0)))

def malformed : S :=
  let v : W := pack (fun i d => if i = 0 ∧ d = 0 then 1 else 0)
  let z : W := pack (fun _ _ => 0)
  ⟨1, (inputs.head?).getD z, Vector.ofFn fun j : J => if j = 2 then v else z⟩

def guardProbe : Option ℕ :=
  match runFuel weights inputs 1 malformed with
  | .guard _ i => some i.val
  | _ => none

def fuelProbe : Bool :=
  match runFuel weights inputs 0 (start : S) with
  | .fuel _ => true
  | _ => false

#eval show IO Unit from do
  let got := observed
  if got ≠ some expected then
    throw (IO.userError ("full authentic dense bank differed: " ++ reprStr got))
  if guardProbe ≠ some 2 || !fuelProbe then
    throw (IO.userError ("different guard/fuel outcomes: " ++ reprStr (guardProbe, fuelProbe)))
  IO.println (repr (expected.1, expected.2.1, shortBank, guardProbe, fuelProbe))

end PrimeFieldFactorization.RiemannRoch.DensePivotRunF7
