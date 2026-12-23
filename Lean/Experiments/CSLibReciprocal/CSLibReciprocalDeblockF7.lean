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

private def f7DecodedPayload (i : Fin 7) := f7Fields.get (Fin.cast (by decide : 7=f7Fields.length) i)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 300000 in
/-- The actual literal F7 input, through the generic old physical
loader with no supplied loading proof. At tick 289 each original
digit has been read, the two zero-valued rulers still have occupied
cells, and every unselected work tape is still blank. -/
theorem actual_f7_mounted_decoded_input {n : Nat} {Q : Type}
    (M : FixedBitMultitape Q n) (start : Q) (a : Fin 7 × Bool ↪ Fin n) :
    let wire := bootWire f7Fields
    let L := prepackedMultitape M start (fun i v => a (i,v))
    wire.length=181 ∧
    ∃ payload : Fin 7 → List Bool,
      payload 4=List.replicate 7 false ∧ payload 6=List.replicate 3 false ∧
      prepackedTicks (staticPrepackedFields payload)=289 ∧
      let out := L.run (prepackedTicks (staticPrepackedFields payload)) (prepackedInitial 0 wire)
      out.1=.inr start ∧ out.2 0=Tape.mk₂ wire.reverse [] ∧
      (∀ i v, out.2 (a (i,v)).succ=prepackedWordTape [] (payload i) v) ∧
      ∀ j : Fin n, (∀ i v, a (i,v)≠j) → out.2 j.succ=Tape.mk₁ [] := by
  intro wire L
  have B := bootWire_read (m:=6) (⟨6,by decide⟩ : Fin 7) f7Fields (by decide)
  obtain ⟨payload,V,P,S,Bank,Blank⟩ := mountedEscapedStaticLoad (m:=6) M start a wire B
  have F : List.ofFn payload=f7Fields :=
    bootWire_injective (a₁:=List.ofFn payload) (a₂:=f7Fields) V
  have D : List.ofFn f7DecodedPayload=f7Fields :=
    (List.ofFn_congr (by decide : f7Fields.length=7) f7Fields.get).symm.trans (List.ofFn_get _)
  have K : payload=f7DecodedPayload := List.ofFn_injective (F.trans D.symm)
  have Clock : prepackedTicks (staticPrepackedFields payload)=289 := by rw [K]; decide
  exact ⟨by decide,payload,congrFun K 4,congrFun K 6,Clock,P,S,Bank,Blank⟩

/-- A false data cell is not a field delimiter. The literal two-bit
fragment is accepted neither as an empty nor as a complete field. -/
theorem actual_dangling_zero_rejected :
    ¬ BootRead (.scan (0 : Fin 1) false) [true,false] .fence := by
  intro H
  obtain ⟨fields,N,V⟩ := bootRead_decode H
  have D := congrArg List.length V
  rw [bootWireLength] at D
  simp only [Fin.val_zero,N,List.length_cons,List.length_nil] at D
  omega

private theorem f7NativePacket : ValidReciprocalPacket f7DecodedPayload [36,42,10] 7 := by
  refine ⟨rfl,rfl,by decide,by decide,?_,rfl,by decide,by decide,by decide,by decide,⟨by decide,by decide⟩⟩
  intro x H
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at H
  rcases H with E|E|E <;> subst x <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 300000 in
/-- The nontrivial original F7 arithmetic instance of the native packet
theorem (middle raw coefficient 42 corrects to 0). Only a compatible
fixed arity-two address layout is parametric; no source or arithmetic
execution or output evidence is supplied. -/
theorem actual_f7_native_packet {n w : Nat} {Lane : Type} [DecidableEq Lane]
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout 2}
    (W : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (distinct : Function.Injective (reciprocalPacketLane W))
    (number : Fin n ≃ ToomFixedScheduleAddr 2 Lane) (C : BinaryCodec (DrainSymbol (n+2)) w) :
    let root := staticPrepackedRoot a₁ ⟨reciprocalPacketLane W,distinct⟩ f7DecodedPayload
    let A := toomReciprocalMultitape (k:=2) (by decide) (by decide) W number
    let enter := toomFixedBatchAmbient (k:=2) (by decide) number (.products (.first (.product root)))
    let L := prepackedMultitape A enter.control (fun i v => number.symm (.inl (reciprocalPacketLane W i,v)))
    let M := prepackedOutputMultitape L (fun v => (number.symm (.inl (W.corr 9,v))).succ)
    (bootWire (List.ofFn f7DecodedPayload)).length=181 ∧ prepackedField f7RawBits=f7WireAnswer ∧
    ∃ t≤289+reciprocalBatchToomCorrectionBudget 2 42 7 3 7 4 0 9+42,
      RawReciprocalResult C (List.ofFn f7DecodedPayload) M f7RawBits t := by
  intro root A enter L M
  obtain ⟨t,Clock,Raw⟩ := mountedRawReciprocalPacket (k:=2) (by decide) (by decide)
    W distinct number C f7DecodedPayload [36,42,10] 7 f7NativePacket
  have K : prepackedTicks (staticPrepackedFields f7DecodedPayload)=289 := by decide
  have X : (f7DecodedPayload 0).length=42 := rfl
  have Y : (f7DecodedPayload 1).length=7 := rfl
  have Z : (f7DecodedPayload 4).length=7 := rfl
  have D : (f7DecodedPayload 3).length=4 := rfl
  have R : packFixedBlocks (f7DecodedPayload 6).length ([36,42,10].map (·%7))=f7RawBits := rfl
  have F : f7RawBits.length=9 := rfl
  change t≤prepackedTicks (staticPrepackedFields f7DecodedPayload)+
    reciprocalBatchToomCorrectionBudget 2 (f7DecodedPayload 0).length (f7DecodedPayload 1).length
      ([36,42,10] : List Nat).length (f7DecodedPayload 4).length (f7DecodedPayload 3).length 0
      (packFixedBlocks (f7DecodedPayload 6).length ([36,42,10].map (·%7))).length+
      (4*(packFixedBlocks (f7DecodedPayload 6).length ([36,42,10].map (·%7))).length+6) at Clock
  rw [K,X,Y,Z,D,R,F,show ([36,42,10] : List Nat).length=3 by rfl,show 4*9+6=42 by rfl] at Clock
  change RawReciprocalResult C (List.ofFn f7DecodedPayload) M
    (packFixedBlocks (f7DecodedPayload 6).length ([36,42,10].map (·%7))) t at Raw
  rw [R] at Raw
  exact ⟨by decide,rfl,t,Clock,Raw⟩

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
