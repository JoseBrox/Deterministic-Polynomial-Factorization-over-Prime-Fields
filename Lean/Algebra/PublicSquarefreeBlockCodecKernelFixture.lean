import FactorizationAlgebra.PublicSquarefreeBlockCodec

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicSquarefreeBlockCodec (State)

namespace PublicSquarefreeBlockCodecKernelFixture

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

private def expectedBlock (tag lo : Nat) : List PackedCell :=
  (if tag=1 then packet [true] else packet [false,true]) ++
    packet [false,true] ++ packet (word 3 lo) ++ packet [true,false,false]

private def linear (f : (ZMod 7)[X]) (c : ZMod 7) : Bool :=
  decide (f.coeff 0=c ∧ f.coeff 1=1 ∧ f.coeff 2=0)

private def checkedRead (emitOne : Bool) (s : List PackedCell) : Bool :=
  match readFactors (p := 7) (if emitOne then 2 else 1) (s++[.sep,.data true]) with
  | some ([(z,1),(c,2)],rest) =>
      emitOne && linear z 5 && linear c 6 && decide (rest=[.sep,.data true])
  | some ([(c,2)],rest) =>
      !emitOne && linear c 0 && decide (rest=[.sep,.data true])
  | _ => false

private def observed (r : PublicSquarefreeDisposition.Result) (emitOne : Bool) : Bool :=
  let out := r.carry.spareDivisor
  let f : List (ZMod 7) := if emitOne then [5,5,3,1] else [0,0,1]
  let c : List (ZMod 7) := if emitOne then [6,1] else [0,1]
  let z : List (ZMod 7) := if emitOne then [5,1] else [1]
  let expected := if emitOne then expectedBlock 1 5++expectedBlock 2 6 else expectedBlock 2 0
  decide (r.emitOne=emitOne) && lane r.carry.row.output f &&
    lane r.carry.nextW c && lane r.carry.z z && lane r.nextC [1] &&
    decide (r.previousOne.past=[] ∧ r.previousOne.rest=word 4 1) &&
    decide (r.tags.past=[] ∧ r.tags.rest=PublicSquarefreeDisposition.tagCells emitOne) &&
    decide (r.carry.spareCoefficient.past=[] ∧ r.carry.spareCoefficient.rest=[]) &&
    decide (out.past=[] ∧ out.rest=expected) && checkedRead emitOne out.rest

private def receive (s : State) (emitOne : Bool) (i : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 =>
    match s with
    | .ready r => if observed r emitOne then some i else none
    | _ => receive (PublicSquarefreeBlockCodec.tick s).1 emitOne (i+1) n

private def finish (s : PublicSquarefreeFirst.State) (emitOne : Bool) : Option Nat :=
  match replay PublicSquarefreeDisposition.tick (.prior s) (if emitOne then 43 else 39) with
  | .ready r => receive (.prior r) emitOne 0 200
  | _ => none

private def positiveTrace : Option Nat :=
  let q := replay PublicQuotientLoop.tick (PublicQuotientLoop.fromRaw 7 (raw [3,3,6,2])) 20036
  finish (replay PublicSquarefreeFirst.tick (.prior q) 3489) true

private def suppressionTrace : Option Nat :=
  let q := replay PublicQuotientLoop.tick (PublicQuotientLoop.fromRaw 7 (raw [0,0,1])) 9341
  match seekFirst (.prior q) 7000 with
  | some f => finish f false
  | none => none

/-- True raw c∣w return, two ordered records on the previously blank
lane, same original coefficients and untouched parse suffix. -/
theorem actual_positive_prefix7 : positiveTrace=some 160 := by
  decide +kernel

/-- True X² return: z=1 remains parked and is not serialized. The
canonical factor block is (X,2), read by the old codec itself. -/
theorem actual_suppression_prefix7 : suppressionTrace=some 83 := by
  decide +kernel

end PublicSquarefreeBlockCodecKernelFixture
