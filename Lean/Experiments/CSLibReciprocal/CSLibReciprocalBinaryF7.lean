import CSLibReciprocalBinary
import CSLibReciprocalTwoTapeF7

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private def f7BinaryWire : List Bool :=
  [true,true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,true,false,false]

set_option maxRecDepth 10000 in
/-- The actual F7 two-head run from its block-encoded 181-bit input
and genuinely blank binary B. At the exact compiled clock the machine
has reached its first halt, with the original 19 bits represented in binary output
blocks and the same rewound logical head. No raw/block converter is
run or postulated here. -/
theorem actual_f7_mounted_binary :
    ∃ (M : FixedBitMultitape
          ((PrepackedControl 7 (ToomFixedBatchControl 2 (by decide))) ⊕ PrepackedDrainPhase) 658)
      (w : List Bool) (t : Nat),
      w.length=181 ∧
      let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial (n:=656) 0 w)
      let P := serialTwoTape 6 1 0 M s.1
      let C := standardBinaryCodec (DrainSymbol 658)
      let W := Fintype.card (DrainSymbol 658)+1
      let input := blockImage C (serialTwoTapeStart w)
      let result := (binaryBlockMachine C P).runFrom input (t*(5*W))
      input.workTapes 1=(fun _ => none) ∧ result.state=none ∧ result.workTapePos 1=(W:ℤ) ∧
      result.output=[] ∧
      (∀ k<t*(5*W), ((binaryBlockMachine C P).runFrom input k).state≠none) ∧
      ∀ z, C.decode (fun j => (result.workTapes 1 (z*(W:ℤ)+(j.val:ℤ))).isSome) =
        drainTape false f7BinaryWire z := by
  obtain ⟨L,_,M,_,_,b,T,U,_,_,_,_,_,H,At,_,Seen,Live⟩ := actual_f7_mounted_two_tape
  let C := standardBinaryCodec (DrainSymbol 658)
  refine ⟨M,_,(546+1)+(b+(1+T))+U+1,L,binaryBlock_blank C _ 1 rfl,?_,?_,?_,?_,?_⟩
  · exact (binaryBlock_firstHalt C _ _ _ H Live).1
  · rw [binaryBlock_run]
    change _ * _ + 0 = _
    rw [At,one_mul,add_zero]
  · rw [binaryBlock_run]
    rfl
  · exact (binaryBlock_firstHalt C _ _ _ H Live).2
  · intro z
    rw [binaryBlock_run,binaryBlock_symbol,Seen]
    rfl

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
