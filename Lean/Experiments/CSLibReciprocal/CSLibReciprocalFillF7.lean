import CSLibReciprocalFill
import CSLibReciprocalZoneF7

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

private def fixtureTracks {n : Nat} (i : Fin n) (b : Bool) (j : Fin n) : ZTrack Unit :=
  ⟨if j=i then letter b else none,fun _ J => List.replicate (2^J) none⟩

private theorem fixtureCentre {n : Nat} (i : Fin n) (b : Bool) :
    centreOnly (bootCentre i b) = encA (fixtureTracks i b) 0 none := by
  have C : bootCentre i b=centerCell (fixtureTracks i b) := rfl
  funext z
  by_cases Z : z=0
  · subst z; rw [C]; rfl
  · by_cases P : 0≤z
    · have R : z.toNat≠0 := by omega
      simp [centreOnly,Z,encA,P,aCell,R]
    · simp [centreOnly,Z,encA,P]

private theorem mirrorPositive {n : Nat} (w : List Bool) (stored : Nat) (z : ℤ) (P : 0<z) :
    bootMirrorTape (n:=n) w stored true z=none := by
  cases z with
  | ofNat z =>
    cases z with
    | zero => exact (lt_irrefl (0:ℤ) P).elim
    | succ z => rfl
  | negSucc z => omega

set_option maxRecDepth 10000 in
/-- Genuine original F7 ordinary source and original first-halt
witness, then 546 mirror ticks, 14 actual same-bank allocation
ticks, and 11 actual fill/return ticks from the reached first zone.
The source's false token was occupied, is now consumed, and its right
track cell still contains the occupied physical blank; the next true
token and EOF were not consumed. -/
theorem actual_f7_first_zone_fill :
    ∃ (w : List Bool), w.length=181 ∧
      (∃ (M : FixedBitMultitape
            ((PrepackedControl 7 (ToomFixedBatchControl 2 (by decide))) ⊕ PrepackedDrainPhase) 658)
          (budget t : Nat) (out : FixedBitMultitape.Config _ 658),
        M.runToHalt budget (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 w))=some (t,out)) ∧
      let i : Fin 658 := 1
      let b := (bootMachine 6 i).runFrom (bootStart (m:=6) w) 546
      let a := (zoneBootMachine 658).runFrom (zoneStart b) 14
      (fillMachine i).runFrom (fillStart a) 11 =
        fillBoard (some (.returned false)) (encA (filledTracks i (fixtureTracks i true) 0 w 0 1) 1 none)
          (fillMirror w 180 1 true) 0 1 ∧
      (readA (encA (filledTracks i (fixtureTracks i true) 0 w 0 1) 1 none 1)).bind (fun c => c.r i)
        = some none ∧
      fillMirror (n:=658) w 180 1 true (-1)=none ∧
      fillMirror (n:=658) w 180 1 true (-2)=bootToken true ∧
      fillMirror (n:=658) w 180 1 true (-181)=bootEOF := by
  obtain ⟨w,Size,Old,Run,First,Second,End⟩ := actual_f7_first_balanced_zone
  have Bit : w.getD 1 false=false := by
    have V := congrArg (fun z : Option (DrainSymbol 658) =>
      ((readB z).s.getD none).isSome) First
    change (letter (w.getD 1 false)).isSome=(letter false).isSome at V
    simpa only [letter_read] using V
  refine ⟨w,Size,Old,?_,?_,rfl,Second,End⟩
  · rw [Run]
    have E := mountedEncodedFill (1 : Fin 658) (fixtureTracks 1 true) 0 w 180 0 (by decide) rfl
    dsimp only at E
    rw [fillMirror_initial] at E
    exact E
  · change some (letter (w.getD 1 false)) = some none
    rw [Bit]
    rfl

/-- Two empty tagged fields form the actual two-bit ordinary wire.
The only negative token exactly fills the first inner half; the EOF
then under B is actually erased, rather than misclassified as an
unread token at the first outer cell. -/
theorem actual_full_boundary_eof_fill :
    let w := bootWire [[],[]]
    let i : Fin 1 := 0
    let b := (bootMachine 1 i).runFrom (bootStart (m:=1) w) 9
    let a := (zoneBootMachine 1).runFrom (zoneStart b) 14
    (fillMachine i).runFrom (fillStart a) 11 =
      fillBoard (some (.returned true)) (encA (filledTracks i (fixtureTracks i false) 0 w 0 1) 1 none)
        (fillMirror w 1 1 false) 0 1 ∧
    fillMirror (n:=1) w 1 1 false (-1)=none ∧ fillMirror (n:=1) w 1 1 false (-2)=none := by
  intro w i b a
  have V := mountedBootMirror i 1 [[],[]] (by decide)
  have B : b=bootBoard .ready (centreOnly (bootCentre i false)) (bootMirrorTape w 1 true) 0 1 := V
  have C := mountedEncodedZone (fixtureTracks i false) 0 (fun _ _ => rfl)
    (bootMirrorTape w 1 true) rfl (mirrorPositive w 1)
  have A : a=zoneBoard (some .allocated) (encA (fixtureTracks i false) 1 none)
      (bootMirrorTape w 1 true) 1 1 := by
    dsimp only [a]
    rw [B,fixtureCentre]
    exact C
  refine ⟨?_,rfl,rfl⟩
  rw [A]
  have E := mountedEncodedFill i (fixtureTracks i false) 0 w 1 0 (by decide) rfl
  dsimp only at E
  rw [fillMirror_initial] at E
  exact E

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
