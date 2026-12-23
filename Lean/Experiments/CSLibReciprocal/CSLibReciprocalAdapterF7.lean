import CSLibReciprocalAdapter
import MountedReciprocalBatchTrialSmoke

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private def f7Serial : List Bool :=
  [true,true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,true,false,false]

set_option maxRecDepth 10000 in
/-- The original authenticated 181-bit serial input, the original
charged first-halt run and its true serial output track after the
recorded-start simulation. No F7 arithmetic or tape loading is rerun
or postulated by this proof. -/
theorem actual_f7_recorded_reciprocal :
    ∃ (M : FixedBitMultitape
          ((PrepackedControl 7 (ToomFixedBatchControl 2 (by decide))) ⊕ PrepackedDrainPhase) 658)
      (b : List Bool) (out : FixedBitMultitape.Config _ 658)
      (budget t J T J' : Nat) (Z : Fin 658 → ZTrack Unit) (p : Fin 658 → ℤ),
      b.length = 181 ∧
      let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 b)
      M.runToHalt budget s = some (t,out) ∧
      T ≤ (80*658+2)*(t+2)*(Nat.log 2 (t+2)+1) ∧
      let c₀ := image (some s.1) s.2 (fun _ => 0)
      let o := (machine M s.1).hennieStearns.runFrom (recordedCfg c₀ J) T
      Rep (image none out.2 p) Z J' o ∧ o.state = some (.apply none) ∧ o.output = [] ∧
      ∀ u, recordedBit (Z 0) J' u = (Tape.mk₁ f7Serial).nth u := by
  obtain ⟨Size,_,m,i,j,ready,_,_,_,_,Run,Correct,_⟩ :=
    ReciprocalBatchTrialFixture.actual_f7_mounted_ordinary_output
  obtain ⟨J,T,J',Z,p,Bound,R,S,_,O,V⟩ := recorded_ready _ _ _ _ _ Run
  refine ⟨_,_,_,i+42,j,J,T,J',Z,p,Size,Run,Bound,R,S,O,?_⟩
  intro u
  rw [V 0 u]
  change (Tape.mk₁ _).nth u=(Tape.mk₁ f7Serial).nth u
  rw [Correct]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
