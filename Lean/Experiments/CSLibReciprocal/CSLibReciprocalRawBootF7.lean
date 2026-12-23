import CSLibReciprocalRawBoot
import CSLibReciprocalTwoTapeF7

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private def f7RawFields : List (List Bool) :=
  [packFixedBlocks 14 [36,42,10],canonicalBits 7 18,packFixedBlocks 7 [36,42,10],
    canonicalBits 4 7,List.replicate 7 false,[true,true,true],List.replicate 3 false]

private def f7RawExpected : List Bool :=
  [true,true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,true,false,false]

private abbrev F7OriginalControl :=
  (PrepackedControl 7 (ToomFixedBatchControl 2 (by decide))) ⊕ PrepackedDrainPhase

set_option maxRecDepth 10000 in
/-- The actual literal 181-bit F7 wire has the physical paid loader
receipt, and every binary continuation prefix from it is the fixed
address reversal of the previously verified macro-start run. The same
underlying source has its checked first halt and original 19-bit answer.
This statement intentionally leaves the fixed binary clock symbolic. -/
theorem actual_f7_mounted_raw_boot :
    let v := bootWire f7RawFields
    let C := standardBinaryCodec (DrainSymbol 658)
    let W := Fintype.card (DrainSymbol 658)+1
    let T₀ := 2*(181*(1+W))+2
    let source := serialTwoTapeStart (m:=6) (n:=658) (Q:=F7OriginalControl) v
    v.length=181 ∧
    (rawBlockMachine 6 C).runFrom (rawBlockStart v) T₀ =
      (reverseHeads (blockImage C source)).mapState (fun _ => some .ready) ∧
    ∃ (M : FixedBitMultitape F7OriginalControl 658) (t : Nat),
      let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial (n:=656) 0 v)
      let P₀ := serialTwoTape 6 1 0 M s.1
      let P := binaryBlockMachine C P₀
      let result := P₀.runFrom source t
      result.state=none ∧ (∀ j<t, (P₀.runFrom source j).state≠none) ∧
      result.workTapes 1=drainTape false f7RawExpected ∧
      ∀ u, (rawThenBinary 6 C (reverseTwoTape P)).runFrom
        ((rawBlockStart v).mapState (Option.map Sum.inl)) (T₀+1+u) =
          (reverseHeads (P.runFrom (blockImage C source) u)).mapState (Option.map Sum.inr) := by
  intro v C W T₀ source
  obtain ⟨Len,_,M,_,_,b,T,U,_,_,_,_,_,H,_,_,Seen,Live⟩ := actual_f7_mounted_two_tape
  have L : (bootWire f7RawFields).length=181 := Len
  refine ⟨L,?_,M,(546+1)+(b+(1+T))+U+1,H,Live,Seen,?_⟩
  · have F := mountedRawBlockBoot (Q:=F7OriginalControl) (m:=6) C f7RawFields (by decide)
    dsimp only at F
    rw [L] at F
    exact F
  · intro u
    have F := mountedRawThenBinary (m:=6) C f7RawFields (by decide) 1 0 M
      (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial (n:=656) 0 v)).1 u
    dsimp only at F
    rw [L] at F
    exact F

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
