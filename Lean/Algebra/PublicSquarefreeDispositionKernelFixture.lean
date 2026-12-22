import FactorizationAlgebra.PublicSquarefreeDisposition

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicSquarefreeDisposition (State Result)

namespace PublicSquarefreeDispositionKernelFixture

set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def word (n k : Nat) : List Bool := (List.range n).map k.testBit
private def raw (xs : List Nat) : List Bool := xs.flatMap (word 3)
private def lane (q : PackedHead) (xs : List (ZMod 7)) : Bool :=
  decide (q.past=[] ∧ q.rest=paddedCoefficients xs)

private def replay {S : Type} (tick : S→S×List Bool) (s : S) : Nat → S
  | 0 => s
  | n+1 => replay tick (tick s).1 n

private def seekFirst (s : PublicSquarefreeFirst.State) : Nat → Option PublicSquarefreeFirst.State
  | 0 => none
  | n+1 =>
    match s with
    | .divide (.emit (.ready ..)) => some s
    | _ => seekFirst (PublicSquarefreeFirst.tick s).1 n

private def parsedTags (emitOne : Bool) (xs : List PackedCell) : Bool :=
  if emitOne then
    match readNat xs with
    | some (1,left) => decide (readNat left=some (2,[]))
    | _ => false
  else decide (readNat xs=some (2,[]))

private def observed (r : Result) (emitOne : Bool) (f c z : List (ZMod 7)) : Bool :=
  decide (r.emitOne=emitOne) && lane r.carry.z z && lane r.carry.nextW c &&
    lane r.carry.row.output f && lane r.nextC [1] &&
    decide (r.previousOne.past=[] ∧ r.previousOne.rest=word 4 1) &&
    decide (r.tags.past=[] ∧ r.tags.rest=PublicSquarefreeDisposition.tagCells emitOne) &&
    parsedTags emitOne r.tags.rest

private def receive (s : State) (emitOne : Bool) (f c z : List (ZMod 7)) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    match s with
    | .ready r => if observed r emitOne f c z then some i else none
    | _ => receive (PublicSquarefreeDisposition.tick s).1 emitOne f c z (i+1) n

private def positiveTrace : Option Nat :=
  let q := replay PublicQuotientLoop.tick (PublicQuotientLoop.fromRaw 7 (raw [3,3,6,2])) 20036
  let f := replay PublicSquarefreeFirst.tick (.prior q) 3489
  receive (.prior f) true [5,5,3,1] [6,1] [5,1] 0 64

private def suppressionTrace : Option Nat :=
  let q := replay PublicQuotientLoop.tick (PublicQuotientLoop.fromRaw 7 (raw [0,0,1])) 9341
  match seekFirst (.prior q) 7000 with
  | some f => receive (.prior f) false [0,0,1] [0,1] [1] 0 64
  | none => none

/-- Actual raw nonunit input, Ready at 20036 and first division
at its measured 3489-tick return: z and c remain on their lanes,
both canonical tags arrive, and the old blank x now reads as 1. -/
theorem actual_positive_tags7 : positiveTrace=some 43 := by
  decide +kernel

/-- The actual raw X² path starts with w=c=X. The physical first
division yields z=1, so only tag 2 is written and rewound; the
unchanged X lane and the separately framed next unit are observed. -/
theorem actual_unit_suppression7 : suppressionTrace=some 39 := by
  decide +kernel

end PublicSquarefreeDispositionKernelFixture
