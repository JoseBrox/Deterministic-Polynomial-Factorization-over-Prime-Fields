import CSLibReciprocalBootLoop
import CSLibReciprocalBootF7

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

set_option maxRecDepth 10000 in
/-- The actual F7 181-bit serial word is the same input of the
authenticated ordinary multiplication/reduction first halt and the
546-tick reached mirror. The finite alloc/fill loop physically
completes all eight balanced zones, including its partial final
level, and clears B back to native scratch. The control is the
loop's returned marker, not a simulator configuration. -/
theorem actual_f7_complete_repeated_boot :
    ∃ (w : List Bool), w.length = 181 ∧
      (∃ (M : FixedBitMultitape
            ((PrepackedControl 7 (ToomFixedBatchControl 2 (by decide))) ⊕ PrepackedDrainPhase) 658)
          (budget t : Nat) (out : FixedBitMultitape.Config _ 658),
        M.runToHalt budget (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 w))=some (t,out)) ∧
      let i : Fin 658 := 1
      let mirror := (bootMachine 6 i).runFrom (bootStart (m:=6) w) 546
      let recorded := recordedCfg (ordinaryBootSource i w ()) 8
      ∃ (T : Nat) (out : Cfg 2 (DrainSymbol 658) BootLoopPhase []),
        T≤9774 ∧
        (bootLoopMachine i).runFrom (bootLoopStart mirror) T = out ∧
        out.state = some (.inr (.returned true)) ∧ out.workTapes = recorded.workTapes ∧
        out.workTapePos = recorded.workTapePos := by
  obtain ⟨Size,Old,Run,First,Second,End,Last⟩ := actual_f7_mounted_boot_mirror
  refine ⟨_,Size,Old,?_⟩
  dsimp only
  rw [Run]
  have F (w : List Bool) (S : w.length=181) (B : w.getD 0 false=true) :
      ∃ T≤9774,
        (bootLoopMachine (1 : Fin 658)).runFrom
          (bootLoopStart (bootBoard (m:=6) .ready (centreOnly (bootCentre 1 true))
            (bootMirrorTape w 180 true) 0 1)) T = bootFinal (1 : Fin 658) w 8 ∧
          w.length≤2^8 := by
    have L : 0<w.length := by rw [S]; decide
    have K : bootDepth w=8 := by simp only [bootDepth,S]; decide
    have E := mountedRepeatedFenced (m:=6) (1 : Fin 658) w L
    dsimp only at E
    simpa only [S,K,B] using E
  obtain ⟨T,T_bound,E,W⟩ := F _ Size rfl
  have R := bootFinal_recordedTapes (1 : Fin 658) _ () 8 W
  exact ⟨T,_,T_bound,E,rfl,R⟩

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
