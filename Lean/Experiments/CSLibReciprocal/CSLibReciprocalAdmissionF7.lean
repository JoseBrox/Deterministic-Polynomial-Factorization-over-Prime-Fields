import CSLibReciprocalAdmission
import CSLibReciprocalBootF7

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private def f7AdmittedOutput : List Bool :=
  [true,true,true,false,true,false,true,false,true,false,true,false,true,true,true,true,true,false,false]

set_option maxRecDepth 10000 in
/-- The actual escaped F7 input reaches the mirrored board in 546
steps and its exact native level-eight board in at most 9774 more.
One paid stationary gate on that same board begins the checked
simulator. Its live ready snapshot represents the genuine original
19-bit answer. This is not a physical output drain from that snapshot. -/
theorem actual_f7_mounted_admitted_ready :
    ∃ (M : FixedBitMultitape
          ((PrepackedControl 7 (ToomFixedBatchControl 2 (by decide))) ⊕ PrepackedDrainPhase) 658)
      (w : List Bool) (out : FixedBitMultitape.Config _ 658)
      (budget t b T J' : Nat) (Z : Fin 658 → ZTrack Unit) (p : Fin 658 → ℤ),
      w.length=181 ∧ b≤9774 ∧
      let i : Fin 658 := 1
      let s := prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 w)
      let mirror := (bootMachine 6 i).runFrom (bootStart (m:=6) w) 546
      let finish := (bootLoopMachine i).runFrom (bootLoopStart mirror) b
      let c₀ := image (some s.1) s.2 (fun _ => 0)
      let ready := (machine M s.1).hennieStearns.runFrom (recordedCfg c₀ 8) T
      M.runToHalt budget s=some (t,out) ∧ finish=bootFinal i w 8 ∧
      T≤(80*658+2)*(t+2)*(Nat.log 2 (t+2)+1) ∧
      (bootAdmissionMachine i M s.1).runFrom (finish.mapState (Option.map Sum.inl)) (1+T) =
        ready.mapState (Option.map Sum.inr) ∧
      Rep (image none out.2 p) Z J' ready ∧ ready.state=some (.apply none) ∧ ready.output=[] ∧
      ∀ z, recordedBit (Z 0) J' z=(Tape.mk₁ f7AdmittedOutput).nth z := by
  obtain ⟨Size,_,Mirror,_,_,_,_⟩ := actual_f7_mounted_boot_mirror
  obtain ⟨_,_,_,i,t,_,_,_,_,_,Run,Correct,_⟩ :=
    ReciprocalBatchTrialFixture.actual_f7_mounted_ordinary_output
  let lane := (1 : Fin 658)
  have Small (w : List Bool) (S : w.length=181) (B : w.getD 0 false=true) :
      ∃ b≤9774,
        (bootLoopMachine lane).runFrom
          (bootLoopStart (bootBoard (m:=6) .ready (centreOnly (bootCentre lane true))
            (bootMirrorTape w 180 true) 0 1)) b = bootFinal lane w 8 ∧ w.length≤2^8 := by
    have L : 0<w.length := by rw [S]; decide
    have J : bootDepth w=8 := by simp only [bootDepth,S]; decide
    have E := mountedRepeatedFenced (m:=6) lane w L
    dsimp only at E
    simpa only [S,J,B] using E
  obtain ⟨b,BC,Reached,W⟩ := Small _ Size rfl
  simp only [lane] at Reached
  obtain ⟨T,J',Z,p,C,Gate,R,Q,O,V⟩ := mountedBootAdmittedReady 0 _ 8 W _ (i+42) t _ Run
  refine ⟨_,_,_,i+42,t,b,T,J',Z,p,Size,BC,Run,?_,C,?_,R,Q,O,?_⟩
  · rw [Mirror]
    exact Reached
  · rw [Mirror,Reached]
    exact Gate
  · intro z
    rw [V 0 z]
    change (Tape.mk₁ _).nth z=(Tape.mk₁ f7AdmittedOutput).nth z
    rw [Correct]
    rfl

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
