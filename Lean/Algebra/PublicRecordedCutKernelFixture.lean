import FactorizationAlgebra.PublicRecordedCut

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientLoop (State fromRaw)
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderSecond (HoldDiff Workspace)
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel (Align)
open PrimeFieldTapeLedger.ReducedAddTape.PublicHigherNormalizeRows (Row)

namespace PublicRecordedCutKernelFixture

set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def raw : List Bool :=
  [true,false,true,true,false,true,true,true,false,true,false,false]
private def zero := packet [false,false,false,false]
private def bitsOne := [true,false,false,false]
private def bitsTwo := [false,true,false,false]
private def bitsFour := [false,false,true,false]
private def bitsFive := [true,false,true,false]
private def one := packet bitsOne
private def two := packet bitsTwo
private def three := packet [true,true,false,false]
private def four := packet bitsFour
private def five := packet bitsFive
private def six := packet [false,true,true,false]
private def f := five++five++three++one
private def g := six++one
private def restTwo := five++two
private def oldQ := zero++four++one++zero
private def newQ := two++four++one++zero

private def packedEq (h : PackedHead) (past rest : List PackedCell) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def wordEq (h : WordHead) (past rest : List Bool) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def common (r : Row) (d x : PackedHead) (b : WordHead) (w : Workspace)
    (rem : List PackedCell) : Bool :=
  packedEq r.input [] f && packedEq r.output [] f && packedEq d [] g &&
  packedEq x [] rem && wordEq b [] bitsOne && wordEq r.frame.modulus [] [true,true,true,false] &&
  packedEq w.target [] [] && packedEq w.divisor [] [] && wordEq w.coefficient [] [] &&
  wordEq r.fixed.raw raw.reverse [] && wordEq r.fixed.spentExponent bitsFive []

private def cr (a : Align) (r k : WordHead) (h : HoldDiff) : Bool :=
  match a.mode with
  | .seekTarget =>
    packedEq a.target [] restTwo && packedEq a.divisor [] restTwo &&
    packedEq h.residue [] restTwo && packedEq h.divisor [] g &&
    packedEq h.parked.input [] f && packedEq h.parked.output [] f &&
    wordEq h.factor [] bitsOne && wordEq h.coefficient [] bitsTwo &&
    wordEq r [] [true,true,true,false] && wordEq k bitsFive [] &&
    wordEq h.parked.fixed.raw raw.reverse []
  | _ => false

/-- Observe the newly exposed physical split on the third cut, not
just the previous final quotient. The original clean boundary and
first CR must have exactly the same resident q. The old cleanup
must zero the real remainder and reclaim its original work bank. -/
private def receive (s : State) (i stage : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let next := (PublicQuotientLoop.tick s).1
    match stage,s with
    | 0,.run (.resume (.divide (.upstream (.ready .again r d x b w))) q) =>
      if x.rest.length=10 then
        decide (i=18451) && common r d x b w restTwo && packedEq q [] oldQ &&
        receive next (i+1) 1 n
      else receive next (i+1) 0 n
    | 1,.run (.looking (.divide (.running (.prior (.difference (.aligning a r k) h)))) q) =>
      decide (i=19750) && cr a r k h && packedEq q [] oldQ &&
      receive next (i+1) 2 n
    | 2,.run (.resume (.divide (.done (.zero r d x b w))) q) =>
      decide (i=19977) && common r d x b w [] && packedEq q [] newQ
    | _,_ => receive next (i+1) stage n

theorem actual_third_CR_cleanup7 : receive (fromRaw 7 raw) 0 0 19978=true := by
  decide +kernel

end PublicRecordedCutKernelFixture
