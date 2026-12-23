import CSLibReciprocalTwoTape
import MountedReciprocalBatchTrialSmoke

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private def f7TwoTapeFields : List (List Bool) :=
  [packFixedBlocks 14 [36,42,10],canonicalBits 7 18,packFixedBlocks 7 [36,42,10],
    canonicalBits 4 7,List.replicate 7 false,[true,true,true],List.replicate 3 false]

private def f7TwoTapeBits : List Bool :=
  [true,false,false,false,false,false,true,true,false]

private def f7LiteralWire : List Bool :=
  [true,true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,true,false,false]

set_option maxRecDepth 10000 in
/-- The actual F7 escaped 181-bit input on A and blank B reaches a
true first halt on the single compiled two-tape controller. Its original
19-bit answer is on the physical B tape, starting at its rewound head;
the formal output channel is unused. -/
theorem actual_f7_mounted_two_tape :
    let w := bootWire f7TwoTapeFields
    w.length=181 ∧ bootDepth w=8 ∧
    ∃ (M : FixedBitMultitape
          ((PrepackedControl 7 (ToomFixedBatchControl 2 (by decide))) ⊕ PrepackedDrainPhase) 658)
      (budget t b T U : Nat) (out : FixedBitMultitape.Config _ 658),
      let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 w)
      let P := serialTwoTape 6 1 0 M s.1
      let start := serialTwoTapeStart w
      let cost := (546+1)+(b+(1+T))+U+1
      let result := P.runFrom start cost
      M.runToHalt budget s=some (t,out) ∧
      b≤9774 ∧ T≤(80*658+2)*(t+2)*(Nat.log 2 (t+2)+1) ∧ U≤max (zs 8) (T+1)+24 ∧
      result.state=none ∧ result.workTapePos 1=1 ∧ result.output=[] ∧
      result.workTapes 1=drainTape false f7LiteralWire ∧
      ∀ j<cost, (P.runFrom start j).state≠none := by
  intro w
  obtain ⟨len,_,_,i,t,_,_,_,_,_,Run,Correct,_⟩ :=
    ReciprocalBatchTrialFixture.actual_f7_mounted_ordinary_output
  have L : w.length=181 := len
  have J : bootDepth w=8 := by simp only [bootDepth,L]; decide
  obtain ⟨b,T,U,_,_,B,C,_,D,Final,First⟩ :=
    mountedSerialTwoTape f7TwoTapeFields (m:=6) (by decide) _ (i+42) t _ f7TwoTapeBits Run (by
      change Tape.mk₁ _=Tape.mk₁ _
      rw [Correct]
      rfl)
  have Wire : prepackedField f7TwoTapeBits=f7LiteralWire := rfl
  change (bootWire f7TwoTapeFields).length=181 at L
  change bootDepth (bootWire f7TwoTapeFields)=8 at J
  rw [L,Wire] at Final
  rw [L] at First B
  rw [J,Wire] at D
  refine ⟨L,J,_,i+42,t,b,T,U,_,Run,B,C,D,?_,?_,?_,?_,First⟩ <;>
    rw [Final] <;> rfl

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
