import CSLibReciprocalDeblock
import CSLibReciprocalCost
import CSLibReciprocalTwoTapeF7

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private def f7Fields : List (List Bool) :=
  [packFixedBlocks 14 [36,42,10],canonicalBits 7 18,packFixedBlocks 7 [36,42,10],
    canonicalBits 4 7,List.replicate 7 false,[true,true,true],List.replicate 3 false]

private def f7RawBits : List Bool :=
  [true,false,false,false,false,false,true,true,false]

private def f7WireAnswer : List Bool :=
  [true,true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,true,false,false]

private abbrev F7OriginalControl :=
  (PrepackedControl 7 (ToomFixedBatchControl 2 (by decide))) ⊕ PrepackedDrainPhase

/-- An ordinary 181-bit physical input, ordinary 19-bit physical answer
on tape A at cell one, and true first halt. W is left symbolic instead
of reducing the enormous (but completely fixed) alphabet cardinality. -/
def F7DeblockClaim {w : Nat} (C : BinaryCodec (DrainSymbol 658) w) : Prop :=
  let v := bootWire f7Fields
  v.length=181 ∧
  ∃ (M : FixedBitMultitape F7OriginalControl 658) (t : Nat),
    let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial (n:=656) 0 v)
    let P := binaryBlockMachine C (serialTwoTape 6 1 0 M s.1)
    let N := deblockAfter C (rawThenBinary 6 C (reverseTwoTape P))
    let start := deblockInitial (w:=w) ((rawBlockStart v).mapState (Option.map Sum.inl))
    let cost := 2*(181*(1+(w+1)))+2+1+t*(5*(w+1))+deblockTime w 19
    let out := N.runFrom start cost
    out.state=none ∧ out.workTapePos 0=1 ∧ out.workTapes 0=ordinaryDeblockWord f7WireAnswer ∧
    out.output=[] ∧ ∀ j<cost, (N.runFrom start j).state≠none

set_option maxRecDepth 10000 in
theorem actual_f7_mounted_deblock_with {w : Nat} (C : BinaryCodec (DrainSymbol 658) w) :
    F7DeblockClaim C := by
  unfold F7DeblockClaim
  dsimp only
  obtain ⟨Len,_,M,_,_,b,T,U,_,_,_,_,_,H,At,_,Seen,Live⟩ := actual_f7_mounted_two_tape
  have L : (bootWire f7Fields).length=181 := Len
  let t := (546+1)+(b+(1+T))+U+1
  let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial (m:=7) (n:=656)
    (Q:=ToomFixedBatchControl 2 (by decide)) 0 (bootWire f7Fields))
  have A := mountedRawThenDeblock (m:=6) C f7Fields (by decide) 1 0 M s.1 t f7RawBits
    ⟨H,Seen,At⟩ Live
  dsimp only at A
  have W : prepackedField f7RawBits=f7WireAnswer := rfl
  rw [L,W] at A
  exact ⟨L,M,t,A⟩

/-- Specialization to the very same fixed binary block coding used by
the published raw loader, not a second output encoding. -/
theorem actual_f7_mounted_deblock : F7DeblockClaim (standardBinaryCodec (DrainSymbol 658)) :=
  actual_f7_mounted_deblock_with _

set_option maxRecDepth 10000 in
/-- The measured source steps of the genuine F7 mounted computation
bound the actual raw first halt; the original wire lengths are 181
and 19. No pre-encoded binary board or host answer is loaded. -/
theorem actual_f7_mounted_raw_clock {w : Nat} (C : BinaryCodec (DrainSymbol 658) w) :
    (bootWire f7Fields).length=181 ∧
    prepackedField f7RawBits=f7WireAnswer ∧ f7WireAnswer.length=19 ∧
    ∃ (M : FixedBitMultitape F7OriginalControl 658) (m t : Nat),
      (m:ℝ)≤(reciprocalBatchToomPowerCoefficient 2 : ℝ)*(43:ℝ)^(toomFullAmbientChildExponent 2) ∧
      t≤289+m+42 ∧ RawReciprocalResult C (m:=6) (n:=656) f7Fields M f7RawBits t := by
  obtain ⟨Len,_,m,i,t,_,Cap,I,_,J,Run,Correct,_⟩ :=
    ReciprocalBatchTrialFixture.actual_f7_mounted_ordinary_output
  have B := mountedRawReciprocal_of_source C (m:=6) (n:=656) f7Fields (by decide)
    _ (i+42) t _ f7RawBits Run (by
      change Tape.mk₁ _=Tape.mk₁ _
      rw [Correct]
      rfl)
  exact ⟨Len,rfl,rfl,_,m,t,Cap,by omega,B⟩

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
