import FactorizationAlgebra.MountedToomFixedSchedule
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Correct
import CslibFrontier.Computability.Machines.Turing.MultiTape.HennieStearns.Simulate

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

/-- CSLib's absent work symbol is exactly Boolean false, not a third
physical value. Occupancy of a mounted word is still its separate tape. -/
def letter : Bool → Option Unit
  | false => none
  | true => some ()

@[simp] theorem letter_read (b : Bool) : (letter b).isSome = b := by cases b <;> rfl

def delta : Option Turing.Dir → SignType
  | none => 0
  | some .left => -1
  | some .right => 1

/-- All original tapes, including ordinary serial input and output,
are work tapes here. The CSLib stream ports are not used. At the old
halt, a stationary transition enters a distinguishable live observation
state. Only the subsequent transition actually halts. -/
def row {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) :
    Option Q → Option Unit → (Fin n → Option Unit) → Action n Unit (Option Q)
  | none, _, _ => ⟨0,fun _ => (none,0),none,none⟩
  | some q, _, cells =>
    match M.transition q (fun i => (cells i).isSome) with
    | none => ⟨0,fun _ => (none,0),none,some none⟩
    | some (p,acts) => ⟨0,fun i => (some (letter (acts i).1),delta (acts i).2),none,some (some p)⟩

def machine {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) (start : Q) :
    MultiTapeTM n Unit (Option Q) :=
  MultiTapeTM.ofTr (some start) (row M)

theorem row_ports {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (q : Option Q) (inp : Option Unit) (r : Fin n → Option Unit) :
    (row M q inp r).inputTape = 0 ∧ (row M q inp r).output = none := by
  cases q with
  | none => exact ⟨rfl,rfl⟩
  | some q =>
    cases E : M.transition q (fun i => (r i).isSome) with
    | none => simp [row,E]
    | some a => rcases a with ⟨p,acts⟩; simp [row,E]

private theorem op_ports {n : Nat} {Q : Type}
    (q : Option Q) (mv : Fin n → SignType) (i : Fin n)
    (ph : Phase) (a : Option (ACell n Unit)) (b : BCell Unit) :
    (opTr q mv i ph a b).inputTape = 0 ∧ (opTr q mv i ph a b).output = none := by
  cases ph <;> cases a <;> simp only [opTr] <;>
    repeat' first | exact ⟨rfl,rfl⟩ | split

/-- Even on arbitrary scanned tuples, the imported simulator for this
particular source has no external input or output action; the two work
tapes carry the original serial tapes as numbered virtual tracks. -/
theorem simulator_ports {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) (start : Q)
    (q : HState n (Option Q)) (inp : Option (HSym n Unit)) (w : Fin 2 → Option (HSym n Unit)) :
    let a := hsTr (machine M start) q inp w
    a = hsTr (machine M start) q none w ∧ a.inputTape = 0 ∧ a.output = none := by
  dsimp only
  cases q with
  | init => exact ⟨rfl,rfl,rfl⟩
  | op q mv i ph => exact ⟨rfl,op_ports q mv i ph (readA (w 0)) (readB (w 1))⟩
  | apply q =>
    simp only [hsTr]
    split
    · rename_i c E
      simp only [machine,MultiTapeTM.tr_ofTr]
      have U : row M q (readIn inp) (fun i => (c.r i).getD none) =
          row M q (readIn (none : Option (HSym n Unit))) (fun i => (c.r i).getD none) := by cases q <;> rfl
      exact ⟨by rw [U],(row_ports M q (readIn inp) (fun i => (c.r i).getD none)).1,
        by rw [(row_ports M q (readIn inp) (fun i => (c.r i).getD none)).2]; rfl⟩
    · exact ⟨rfl,rfl,rfl⟩

theorem simulator_finite_heads {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) :
    Finite (HState n (Option Q) × (Fin 2 → Option (HSym n Unit))) := by
  let : Finite Q := M.controlFinite
  infer_instance

/-- Proof representation of the same relative-head tapes, at the shown
absolute head positions. This definition is not a two-tape input loader. -/
def image {Q : Type} {n : Nat} (control : Option Q)
    (bank : Fin n → Tape Bool) (p : Fin n → ℤ) : Cfg n Unit (Option Q) [] :=
  ⟨some control,0,fun i z => letter ((bank i).nth (z-p i)),p,[]⟩

private def taped (t : Tape Bool) (a : Bool × Option Turing.Dir) : Tape Bool :=
  let w := t.write a.1
  match a.2 with | none => w | some d => w.move d

private theorem write_move_image (t : Tape Bool) (a : Bool × Option Turing.Dir) (p z : ℤ) :
    Function.update (fun j => letter (t.nth (j-p))) p (letter a.1) z =
      letter ((taped t a).nth (z-(p+(delta a.2 : ℤ)))) := by
  have W : Function.update (fun j => letter (t.nth (j-p))) p (letter a.1) z =
      letter ((t.write a.1).nth (z-p)) := by
    by_cases E : z = p
    · subst z; simp [Tape.write]
    · rw [Function.update_of_ne E,Tape.write_nth,ite_eq_right (by omega)]
  rw [W]
  rcases a with ⟨b,_|d⟩
  · simp [taped,delta]
  · cases d
    · have h : (delta (some .left) : ℤ) = -1 := rfl
      simp only [taped,h,Tape.move_left_nth]
      rw [show z-p=z-(p+(-1 : ℤ))-1 by omega]
    · have h : (delta (some .right) : ℤ) = 1 := rfl
      simp only [taped,h,Tape.move_right_nth]
      rw [show z-p=z-(p+1)+1 by omega]

/-- A genuine physical source transition takes one CSLib step, with
identical write/move action and the full same bank and relative cursors. -/
theorem step_live {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (start q r : Q) (bank : Fin n → Tape Bool) (p : Fin n → ℤ)
    (acts : Fin n → Bool × Option Turing.Dir)
    (E : M.transition q (fun i => (bank i).head) = some (r,acts)) :
    (machine M start).step (image (some q) bank p) =
      image (some r) (fun i => taped (bank i) (acts i)) (fun i => p i + delta (acts i).2) := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [machine,MultiTapeTM.tr_ofTr,Cfg.workTapeSymbols,image,sub_self,Tape.nth_zero,letter_read,row,E]
  apply Cfg.ext
  · rfl
  · simp only [Action.apply,moveInputPos_zero]
  · funext i z
    exact write_move_image (bank i) (acts i) (p i) z
  · rfl
  · rfl

theorem step_ready {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (start q : Q) (bank : Fin n → Tape Bool) (p : Fin n → ℤ)
    (E : M.transition q (fun i => (bank i).head) = none) :
    (machine M start).step (image (some q) bank p) = (image none bank p) := by
  rw [MultiTapeTM.step_of_state rfl]
  simp [machine,Cfg.workTapeSymbols,image,row,E,Action.apply]

/-- Every checked first-halt run of the actual original machine enters
the live readback marker in one more transition, without modifying its
serial output or any of its original physical tapes. -/
theorem run_ready {Q : Type} {n : Nat} (M : FixedBitMultitape Q n) (start : Q)
    (s out : FixedBitMultitape.Config Q n) (p : Fin n → ℤ) (budget t : Nat)
    (E : M.runToHalt budget s = some (t,out)) :
    ∃ pos,
      (machine M start).runFrom (image (some s.1) s.2 p) (t+1) = image (Q:=Q) none out.2 pos ∧
      ∀ j < t+1, ((machine M start).runFrom (image (some s.1) s.2 p) j).state ≠ none := by
  induction budget generalizing s p t out with
  | zero =>
    rcases s with ⟨q,b⟩
    cases A : M.transition q (fun i => (b i).head) with
    | none =>
      simp only [FixedBitMultitape.runToHalt,FixedBitMultitape.step,A,Option.map_none] at E
      cases E
      exact ⟨p,step_ready M start q b p A,fun j J => by
        have : j=0 := by omega
        subst j; exact Option.some_ne_none _⟩
    | some a => simp [FixedBitMultitape.runToHalt,FixedBitMultitape.step,A] at E
  | succ budget IH =>
    rcases s with ⟨q,b⟩
    cases A : M.transition q (fun i => (b i).head) with
    | none =>
      simp only [FixedBitMultitape.runToHalt,FixedBitMultitape.step,A,Option.map_none] at E
      cases E
      exact ⟨p,step_ready M start q b p A,fun j J => by
        have : j=0 := by omega
        subst j; exact Option.some_ne_none _⟩
    | some a =>
      rcases a with ⟨r,acts⟩
      let s' : FixedBitMultitape.Config Q n := (r,fun i => taped (b i) (acts i))
      let p' : Fin n → ℤ := fun i => p i + delta (acts i).2
      have K := step_live M start q r b p acts A
      simp only [FixedBitMultitape.runToHalt,FixedBitMultitape.step,A,Option.map_some] at E
      change ((M.runToHalt budget s').map (fun c => (c.1+1,c.2))) = some (t,out) at E
      cases U : M.runToHalt budget s' with
      | none => simp [U] at E
      | some a =>
        rcases a with ⟨h,c⟩
        simp only [U,Option.map_some,Option.some.injEq,Prod.mk.injEq] at E
        rcases E with ⟨rfl,rfl⟩
        obtain ⟨pos,R,L⟩ := IH s' c p' h U
        refine ⟨pos,?_,?_⟩
        · rw [show h+1+1 = 1+(h+1) by omega,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,K]
          exact R
        · intro j J
          cases j with
          | zero => exact Option.some_ne_none _
          | succ j =>
            rw [show j+1 = 1+j by omega,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,K]
            exact L j (by omega)

private theorem finite_letter_tape (t : Tape Bool) (p : ℤ) :
    {z | letter (t.nth (z-p)) ≠ none}.Finite := by
  rcases t with ⟨b,l,r⟩
  induction l using ListBlank.induction_on with
  | h l =>
    induction r using ListBlank.induction_on with
    | h r =>
      refine (Set.finite_Icc (p-(l.length:ℤ)) (p+(r.length:ℤ))).subset ?_
      intro z N
      change letter ((Tape.mk b (ListBlank.mk l) (ListBlank.mk r)).nth (z-p)) ≠ none at N
      simp only [Set.mem_Icc]
      cases E : z-p with
      | ofNat m =>
        cases m with
        | zero => change z-p=0 at E; omega
        | succ m =>
          change z-p=((m+1:Nat):ℤ) at E
          rw [Int.natCast_succ] at E
          refine ⟨by omega,?_⟩
          by_contra C
          have B : r.length ≤ m := by omega
          apply N
          rw [E]
          change letter (r.getI m) = none
          rw [List.getI_eq_default _ B]
          rfl
      | negSucc m =>
        refine ⟨?_,by omega⟩
        by_contra C
        have B : l.length ≤ m := by omega
        apply N
        rw [E]
        change letter (l.getI m) = none
        rw [List.getI_eq_default _ B]
        rfl

/-- A proof observer on a recorded track at a live apply boundary. The
subsequent physical extraction of a standalone output word is separate. -/
def recordedBit (Z : ZTrack Unit) (J : Nat) : ℤ → Bool
  | .ofNat 0 => Z.center.isSome
  | .ofNat (m+1) => (Z.decode J .R m).isSome
  | .negSucc m => (Z.decode J .L m).isSome

theorem recordedBit_eq {Q : Type} {n : Nat} {b : Fin n → Tape Bool}
    {p : Fin n → ℤ} {Z : Fin n → ZTrack Unit} {J : Nat}
    {o : Cfg 2 (HSym n Unit) (HState n (Option Q)) []}
    (R : Rep (image (Q:=Q) none b p) Z J o) (i : Fin n) (u : ℤ) :
    recordedBit (Z i) J u = (b i).nth u := by
  have B := R.agree i
  cases u with
  | ofNat m =>
    cases m with
    | zero =>
      change (Z i).center.isSome = _
      rw [B.1]
      simp [image]
    | succ m =>
      change ((Z i).decode J .R m).isSome = _
      rw [(B.2 m).1]
      simp only [image,letter_read]
      congr 1
      change p i + 1 + (m:ℤ) - p i = ((m+1:Nat):ℤ)
      rw [Int.natCast_succ]
      omega
  | negSucc m =>
    change ((Z i).decode J .L m).isSome = _
    rw [(B.2 m).2]
    simp only [image,letter_read]
    congr 1
    omega

/-- Exact imported simulator from its supported pre-recorded start.
The bounded time is for the genuine simulated original run and one
live ready transition, not for packing the initial zones or draining
the final encoded tapes to a standalone word. -/
theorem recorded_ready {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (s out : FixedBitMultitape.Config Q n) (budget t : Nat)
    (E : M.runToHalt budget s = some (t,out)) :
    let c₀ := image (some s.1) s.2 (fun _ => 0)
    let H := (machine M s.1).hennieStearns
    ∃ (J T J' : Nat) (Z : Fin n → ZTrack Unit) (pos : Fin n → ℤ),
      T ≤ (80*n+2)*(t+2)*(Nat.log 2 (t+2)+1) ∧
      let o := H.runFrom (recordedCfg c₀ J) T
      Rep (image (Q:=Q) none out.2 pos) Z J' o ∧ o.state = some (.apply none) ∧
      o.workTapePos = ![0,1] ∧ o.output = [] ∧
      ∀ i u, recordedBit (Z i) J' u = (out.2 i).nth u := by
  intro c₀ H
  obtain ⟨p,R,L⟩ := run_ready M s.1 s out (fun _ => 0) budget t E
  obtain ⟨J,_,All⟩ := (machine M s.1).hennieStearns_recorded_prefix c₀
    (fun i => finite_letter_tape (s.2 i) 0)
  obtain ⟨T,Bound⟩ := All (t+1) L
  have live : ((machine M s.1).runFrom c₀ (t+1)).state ≠ none := by
    change ((machine M s.1).runFrom (image _ _ _) (t+1)).state ≠ none
    rw [R]
    exact Option.some_ne_none _
  obtain ⟨Z,J',Rep0⟩ := Bound.rep live
  have Rep1 : Rep (image (Q:=Q) none out.2 p) Z J' (H.runFrom (recordedCfg c₀ J) T) := R ▸ Rep0
  refine ⟨J,T,J',Z,p,Bound.time_le,Rep1,?_,Rep1.workTapePos,?_,recordedBit_eq Rep1⟩
  · exact congrArg Cfg.state Rep1.eq
  · exact congrArg Cfg.output Rep1.eq

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
