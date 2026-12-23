import CSLibReciprocalZone
import CSLibReciprocalBootF7

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private def seedTracks {n : Nat} (i : Fin n) (b : Bool) (j : Fin n) : ZTrack Unit :=
  ⟨if j=i then letter b else none,fun _ J => List.replicate (2^J) none⟩

private theorem seedCentre {n : Nat} (i : Fin n) (b : Bool) :
    centreOnly (bootCentre i b) = encA (seedTracks i b) 0 none := by
  have C : bootCentre i b=centerCell (seedTracks i b) := rfl
  funext z
  by_cases Z : z=0
  · subst z; rw [C]; rfl
  · by_cases P : 0≤z
    · have R : z.toNat≠0 := by omega
      simp [centreOnly,Z,encA,P,aCell,R]
    · simp [centreOnly,Z,encA,P]

set_option maxRecDepth 10000 in
/-- The actual genuine 546-tick F7 mirror hands its exact current A/B
cells/cursors to the allocator. Fourteen paid ticks allocate its first
balanced blank zone, return A to the first inner cell and preserve
the entire original B mirror, including tagged bits and EOF. -/
theorem actual_f7_first_balanced_zone :
    ∃ (w : List Bool), w.length=181 ∧
      (∃ (M : FixedBitMultitape
            ((PrepackedControl 7 (ToomFixedBatchControl 2 (by decide))) ⊕ PrepackedDrainPhase) 658)
          (budget t : Nat) (out : FixedBitMultitape.Config _ 658),
        M.runToHalt budget (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 w))=some (t,out)) ∧
      let i : Fin 658 := 1
      let b := (bootMachine 6 i).runFrom (bootStart (m:=6) w) 546
      (zoneBootMachine 658).runFrom (zoneStart b) 14 =
        zoneBoard (some .allocated) (encA (seedTracks i true) 1 none)
          (bootMirrorTape w 180 true) 1 1 ∧
      bootMirrorTape (n:=658) w 180 true (-1)=bootToken false ∧
      bootMirrorTape (n:=658) w 180 true (-2)=bootToken true ∧
      bootMirrorTape (n:=658) w 180 true (-181)=bootEOF := by
  obtain ⟨Size,Old,Run,First,Second,End,_⟩ := actual_f7_mounted_boot_mirror
  refine ⟨_,Size,Old,?_,First,Second,End⟩
  rw [Run,seedCentre]
  have Pos (w : List Bool) (z : ℤ) (P : 0<z) : bootMirrorTape (n:=658) w 180 true z=none := by
    cases z with
    | ofNat z =>
      cases z with
      | zero => exact (lt_irrefl (0:ℤ) P).elim
      | succ z => rfl
    | negSucc z => omega
  exact mountedEncodedZone (seedTracks (1 : Fin 658) true) 0 (fun _ _ => rfl)
    _ (by rfl) (Pos _)

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
