import CSLibReciprocalBoot
import MountedReciprocalBatchTrialSmoke

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private def f7BootFields : List (List Bool) :=
  [packFixedBlocks 14 [36,42,10],canonicalBits 7 18,packFixedBlocks 7 [36,42,10],
    canonicalBits 4 7,List.replicate 7 false,[true,true,true],List.replicate 3 false]

set_option maxRecDepth 10000 in
/-- The very prepacked source of the original F7 ordinary-mode
first-halt run now physically reaches the fenced boot state in
546 ticks. Original source coordinate 0 is the selected track's true
centre; false and true left-mirrored tokens and the literal EOF are
all distinguished. No balanced zones are preloaded. -/
theorem actual_f7_mounted_boot_mirror :
    let w := bootWire f7BootFields
    let i : Fin 658 := 1
    w.length=181 ∧
    (∃ (M : FixedBitMultitape
          ((PrepackedControl 7 (ToomFixedBatchControl 2 (by decide))) ⊕ PrepackedDrainPhase) 658)
        (budget t : Nat) (out : FixedBitMultitape.Config _ 658),
      M.runToHalt budget (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 w))=some (t,out)) ∧
    (bootMachine 6 i).runFrom (bootStart (m:=6) w) 546 =
      bootBoard .ready (centreOnly (bootCentre i true)) (bootMirrorTape w 180 true) 0 1 ∧
    bootMirrorTape (n:=658) w 180 true (-1)=bootToken false ∧
    bootMirrorTape (n:=658) w 180 true (-2)=bootToken true ∧
    bootMirrorTape (n:=658) w 180 true (-181)=bootEOF ∧
    bootMirrorTape (n:=658) w 180 true (-182)=none := by
  intro w i
  obtain ⟨len,_,m,t,j,ready,_,_,_,_,Run,_,_⟩ :=
    ReciprocalBatchTrialFixture.actual_f7_mounted_ordinary_output
  have P : w.length=181 := len
  have W := mountedBootMirror i 6 f7BootFields (by decide)
  change (bootMachine 6 i).runFrom (bootStart (m:=6) w) (3*w.length+3) =
    bootBoard .ready (centreOnly (bootCentre i (w.getD 0 false)))
      (bootMirrorTape w (w.length-1) true) 0 1 at W
  have H : w.getD 0 false=true := rfl
  refine ⟨P,⟨_,t+42,j,_,Run⟩,?_,rfl,rfl,rfl,rfl⟩
  simpa only [P,H] using W

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
