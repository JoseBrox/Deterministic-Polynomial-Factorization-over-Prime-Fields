import CSLibDenseColdFirstRelay
import FactorizationAlgebra.NumberedOccupiedOverwrite

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.ColdFinalRelay

open Turing ColdSecondRelay

inductive WarmSweep₃ where
  | start | seekLeft | eraseFirst | eraseLast | resetReady
  deriving DecidableEq, Fintype

private inductive WarmSweepAction
  | stay | left | right | eraseLeft | eraseRight | erase

private def warmSweepCell (a : WarmSweepAction) (h : Bool) : Bool × Option Dir :=
  match a with
  | .stay => (h,none)
  | .left => (h,some .left)
  | .right => (h,some .right)
  | .eraseLeft => (false,some .left)
  | .eraseRight => (false,some .right)
  | .erase => (false,none)

private def warmSweepEffect (a : WarmSweepAction) (t : Tape Bool) : Tape Bool :=
  match a with
  | .stay => t
  | .left => t.move .left
  | .right => t.move .right
  | .eraseLeft => (t.write false).move .left
  | .eraseRight => (t.write false).move .right
  | .erase => t.write false

private def warmResetApply (a : Bool × Option Dir) (t : Tape Bool) : Tape Bool :=
  let w := t.write a.1
  match a.2 with | none => w | some d => w.move d

private theorem warmSweep_apply (a : WarmSweepAction) (t : Tape Bool) :
    warmResetApply (warmSweepCell a t.head) t=warmSweepEffect a t := by
  cases a <;> simp only [warmResetApply,warmSweepCell,warmSweepEffect,Tape.write_self]

def warmResetBank {N : Nat} (b : Fin N → Tape Bool) (m : Tape Bool) :
    Fin (N+1) → Tape Bool := Fin.lastCases m b

private def warmSweepRow {N : Nat} (D : Fin N → Bool)
    (a m : WarmSweepAction) (h : Fin (N+1) → Bool) : Row (N+1) :=
  Fin.lastCases (warmSweepCell m (h (Fin.last N)))
    (fun j => warmSweepCell (if D j then a else .stay) (h j.castSucc))

private def warmSweepTransition {N : Nat} (D : Fin N → Bool) (q : WarmSweep₃)
    (h : Fin (N+1) → Bool) : Option (WarmSweep₃ × Row (N+1)) :=
  let mark := h (Fin.last N)
  let row := fun a m => warmSweepRow D a m h
  match q with
  | .start => if mark then none else some (.seekLeft,row .stay .left)
  | .seekLeft =>
    if mark then some (.seekLeft,row .left .left)
    else some (.eraseFirst,row .stay .right)
  | .eraseFirst =>
    if mark then some (.eraseFirst,row .eraseRight .right)
    else some (.eraseLast,row .stay .left)
  | .eraseLast =>
    if mark then some (.eraseLast,row .eraseRight .eraseLeft)
    else some (.resetReady,row .erase .stay)
  | .resetReady => none

def warmSweepMachine {N : Nat} (D : Fin N → Bool) :
    FixedBitMultitape WarmSweep₃ (N+1) :=
  ⟨inferInstance,warmSweepTransition D⟩

/-- All addresses still have their original numbering. Only one new
    Boolean track, at the end, starts blank for the whole call. -/
private def warmResetExtend {Q : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (admit : Q → Bool) (D : Fin N → Bool) :
    FixedBitMultitape (Q ⊕ WarmSweep₃) (N+1) where
  controlFinite := by
    let : Finite Q := A.controlFinite
    infer_instance
  transition q h :=
    let sweep := fun r => (warmSweepTransition D r h).map fun (r',a) => (.inr r',a)
    match q with
    | .inr r => sweep r
    | .inl r =>
      match A.transition r (fun j => h j.castSucc) with
      | some (r',a) => some (.inl r',Fin.lastCases (true,some .right) a)
      | none => if admit r then sweep .start else none

/-- Static disposables: engines, A/tmp, escaped-wire mask, the old Q,
    and both old packed returns. All eight original loans, the real
    high count, F, the C2 count and raw carry role 6 are excluded. -/
def warmResetDisposable₃ (k : Nat) (i : Fin (tapes₃ k)) : Bool :=
  let a := 3*engineSpan k
  decide (i.val < a ∨ (a + 16 ≤ i.val ∧ i.val < a + 20) ∨ i.val = a + 22 ∨
    (a + 27 ≤ i.val ∧ i.val < a + 33))

abbrev WarmResetPhase₃ (k : Nat) (hk : 0<k) :=
  (Phase₃ k hk ⊕ WarmCarry₃) ⊕ WarmSweep₃

def warmResetMachine₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :
    FixedBitMultitape (WarmResetPhase₃ k hk) (tapes₃ k+1) :=
  warmResetExtend (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe)
    (fun q => match q with | .inr .ready => true | _ => false)
    (warmResetDisposable₃ k)

def warmResetStart₃ {k : Nat} (hk : 0<k) (s : Fin (tapes k) → Tape Bool) :
    FixedBitMultitape.Config (WarmResetPhase₃ k hk) (tapes₃ k+1) :=
  (.inl (.inl (start₃ k hk)),warmResetBank (initialBank₃ k s) (Tape.mk₁ []))

/-- The proof-side radius is measured from each actual head. It is not
    a field of the finite control or read by a transition. -/
def WarmSweepWithin (T : Nat) (t : Tape Bool) : Prop :=
  ∀ j : Int, j < -(T : Int) ∨ (T : Int) < j → t.nth j=false

private def warmSweepMarks (n : Nat) : Tape Bool :=
  Tape.mk₂ (List.replicate n true) []

private def warmSweepLeftMeter (n : Nat) (r : List Bool) : Tape Bool :=
  (Tape.mk₂ (List.replicate n true) r).move .left

private def warmSweepMove : Nat → Tape Bool → Tape Bool
  | 0,t => t
  | n+1,t => warmSweepMove n (t.move .left)

private def warmSweepErase : Nat → Tape Bool → Tape Bool
  | 0,t => t
  | n+1,t => warmSweepErase n ((t.write false).move .right)

private theorem warmSweepMove_nth (n : Nat) (t : Tape Bool) (i : Int) :
    (warmSweepMove n t).nth i=t.nth (i-(n : Int)) := by
  induction n generalizing t with
  | zero => simp [warmSweepMove]
  | succ n ih =>
    rw [warmSweepMove,ih,Tape.move_left_nth]
    congr 1
    omega

private theorem warmSweepErase_nth (n : Nat) (t : Tape Bool) (i : Int) :
    (warmSweepErase n t).nth i =
      (if -(n : Int) ≤ i ∧ i < 0 then false else t.nth (i + (n : Int))) := by
  induction n generalizing t with
  | zero =>
    change t.nth i = (if -(0 : Int) ≤ i ∧ i < 0 then false else t.nth (i + 0))
    rw [ite_eq_right (show ¬ (-(0 : Int) ≤ i ∧ i < 0) by omega),Int.add_zero]
  | succ n ih =>
    rw [warmSweepErase,ih,Tape.move_right_nth,Tape.write_nth,Int.natCast_succ]
    by_cases H : -(n : Int) ≤ i ∧ i < 0
    · have J : -((n : Int) + 1) ≤ i ∧ i < 0 := by omega
      rw [ite_eq_left H,ite_eq_left J]
    · rw [ite_eq_right H]
      by_cases Z : i + (n : Int) + 1 = 0
      · have J : -((n : Int) + 1) ≤ i ∧ i < 0 := by omega
        rw [ite_eq_left Z,ite_eq_left J]
      · have J : ¬ (-((n : Int) + 1) ≤ i ∧ i < 0) := by omega
        rw [ite_eq_right Z,ite_eq_right J]
        congr 1
        omega

private theorem warmSweepErase_add (m n : Nat) (t : Tape Bool) :
    warmSweepErase (m+n) t=warmSweepErase n (warmSweepErase m t) := by
  induction m generalizing t with
  | zero => simp only [Nat.zero_add,warmSweepErase]
  | succ m ih =>
    rw [Nat.succ_add]
    change warmSweepErase (m+n) ((t.write false).move .right)=
      warmSweepErase n (warmSweepErase m ((t.write false).move .right))
    exact ih _

private theorem warmSweep_blank_of_nth (t : Tape Bool)
    (H : ∀ i : Int, t.nth i=false) : t=Tape.mk₁ [] := by
  rcases t with ⟨h,l,r⟩
  have B : h=false := H 0
  have L : l=ListBlank.mk [] := ListBlank.ext fun j => by
    rw [ListBlank.nth_mk,List.getI_nil]
    exact H (Int.negSucc j)
  have R : r=ListBlank.mk [] := ListBlank.ext fun j => by
    rw [ListBlank.nth_mk,List.getI_nil]
    exact H (Int.ofNat (j+1))
  subst h l r
  rfl

private theorem warmSweep_clear (T : Nat) (t : Tape Bool) (W : WarmSweepWithin T t) :
    (warmSweepErase T (warmSweepErase T (warmSweepMove T t))).write false=Tape.mk₁ [] := by
  apply warmSweep_blank_of_nth
  intro i
  rw [←warmSweepErase_add,Tape.write_nth]
  by_cases Z : i = 0
  · rw [ite_eq_left Z]
  rw [ite_eq_right Z,warmSweepErase_nth,Int.natCast_add]
  by_cases B : -((T : Int) + (T : Int)) ≤ i ∧ i < 0
  · rw [ite_eq_left B]
  rw [ite_eq_right B,warmSweepMove_nth]
  apply W
  omega

private def warmSweepBlock {N : Nat} (D : Fin N → Bool)
    (F : Tape Bool → Tape Bool) (b : Fin N → Tape Bool) : Fin N → Tape Bool :=
  fun i => if D i then F (b i) else b i

private theorem warmSweepBlock_id {N : Nat} (D : Fin N → Bool)
    (b : Fin N → Tape Bool) : warmSweepBlock D (fun t => t) b=b := by
  funext i
  exact ite_self (b i)

private theorem warmSweepEffect_eraseRight :
    warmSweepEffect .eraseRight = (fun t => (t.write false).move .right) := rfl

private theorem warmSweepEffect_erase :
    warmSweepEffect .erase = Tape.write false := rfl

private theorem warmSweep_rawLeft (p r : List Bool) (x : Bool) :
    (Tape.mk₂ (x::p) r).move .left=Tape.mk₂ p (x::r) := by
  simp only [Tape.mk₂,Tape.move_left_mk',ListBlank.tail_mk,ListBlank.head_mk,
    List.tail_cons,List.headI_cons,ListBlank.cons_mk]

private theorem warmSweep_rawRight (p r : List Bool) (x : Bool) :
    (Tape.mk₂ p (x::r)).move .right=Tape.mk₂ (x::p) r := by
  simp only [Tape.mk₂,Tape.move_right_mk',ListBlank.tail_mk,ListBlank.head_mk,
    List.tail_cons,List.headI_cons,ListBlank.cons_mk]

private theorem warmSweep_rawErase (p r : List Bool) (x : Bool) :
    (Tape.mk₂ p (x::r)).write false=Tape.mk₂ p (false::r) := rfl

private theorem warmSweep_rawAppend (p : List Bool) :
    ((Tape.mk₂ p []).write true).move .right=Tape.mk₂ (true::p) [] := by
  simp only [Tape.mk₂,Tape.mk',Tape.write,Tape.move,ListBlank.cons_mk]
  rfl

private theorem warmSweep_empty_nth (i : Int) :
    (Tape.mk₁ ([] : List Bool)).nth i=false := by
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl

private theorem warmSweep_falseLeftBlank (n : Nat) :
    (Tape.mk₂ [] (List.replicate n false)).move .left=Tape.mk₁ [] := by
  have E : ListBlank.mk (List.replicate n false)=ListBlank.mk ([] : List Bool) :=
    Quotient.sound' (Or.inr ⟨n,rfl⟩)
  change (Tape.mk' (ListBlank.mk []) (ListBlank.mk (List.replicate n false))).move .left=_
  rw [E]
  apply warmSweep_blank_of_nth
  intro i
  rw [Tape.move_left_nth]
  exact warmSweep_empty_nth (i-1)

private theorem warmSweep_headLeftCons (p r : List Bool) :
    ((Tape.mk₂ (true::p) r).move .left).head=true := by
  rw [warmSweep_rawLeft]
  rfl

private theorem warmSweep_drive {N : Nat} (D : Fin N → Bool)
    (b : Fin N → Tape Bool) (m : Tape Bool) {q r : WarmSweep₃}
    (a am : WarmSweepAction)
    (E : let h := fun j => (warmResetBank b m j).head
         warmSweepTransition D q h=some (r,warmSweepRow D a am h)) :
    (warmSweepMachine D).step (q,warmResetBank b m)=
      some (r,warmResetBank (warmSweepBlock D (warmSweepEffect a) b)
        (warmSweepEffect am m)) := by
  unfold FixedBitMultitape.step
  change (warmSweepTransition D q (fun j => (warmResetBank b m j).head)).map _=_
  rw [E]
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [warmResetBank,warmSweepRow,Fin.lastCases_last]
    exact warmSweep_apply am m
  · simp only [warmResetBank,warmSweepRow,Fin.lastCases_castSucc,warmSweepBlock]
    change warmResetApply (warmSweepCell (if D i then a else .stay) (b i).head) (b i) =
      (if D i then warmSweepEffect a (b i) else b i)
    by_cases H : D i = true
    · rw [ite_eq_left H,ite_eq_left H]; exact warmSweep_apply a (b i)
    · rw [ite_eq_right H,ite_eq_right H]; exact warmSweep_apply .stay (b i)

private theorem warmSweep_step_start {N : Nat} (D : Fin N → Bool)
    (b : Fin N → Tape Bool) (T : Nat) :
    (warmSweepMachine D).step (.start,warmResetBank b (warmSweepMarks T)) =
      some (.seekLeft,warmResetBank b (warmSweepLeftMeter T [])) := by
  have E := warmSweep_drive D b (warmSweepMarks T) (q:=.start) (r:=.seekLeft)
    .stay .left (by simp only [warmSweepTransition,warmResetBank,Fin.lastCases_last]; rfl)
  rw [show warmSweepBlock D (warmSweepEffect .stay) b=b from warmSweepBlock_id D b] at E
  exact E

private theorem warmSweep_step_seek {N : Nat} (D : Fin N → Bool)
    (b : Fin N → Tape Bool) (n : Nat) (r : List Bool) :
    (warmSweepMachine D).step (.seekLeft,warmResetBank b (warmSweepLeftMeter (n+1) r)) =
      some (.seekLeft,warmResetBank (warmSweepBlock D (fun t => t.move .left) b)
        (warmSweepLeftMeter n (true::r))) := by
  rw [show warmSweepLeftMeter (n+1) r=Tape.mk₂ (List.replicate n true) (true::r) from
    by rw [warmSweepLeftMeter,List.replicate_succ,warmSweep_rawLeft]]
  exact warmSweep_drive D b _ .left .left
    (by simp only [warmSweepTransition,warmResetBank,Fin.lastCases_last]; rfl)

private theorem warmSweep_step_first {N : Nat} (D : Fin N → Bool)
    (b : Fin N → Tape Bool) (p r : List Bool) (n : Nat) :
    (warmSweepMachine D).step (.eraseFirst,
      warmResetBank b (Tape.mk₂ p (List.replicate (n+1) true++r))) =
      some (.eraseFirst,warmResetBank (warmSweepBlock D (fun t => (t.write false).move .right) b)
        (Tape.mk₂ (true::p) (List.replicate n true++r))) := by
  simp only [List.replicate_succ,List.cons_append]
  have E := warmSweep_drive D b (Tape.mk₂ p (true::(List.replicate n true++r)))
    (q:=.eraseFirst) (r:=.eraseFirst) .eraseRight .right
    (by simp only [warmSweepTransition,warmResetBank,Fin.lastCases_last]; rfl)
  rw [warmSweepEffect_eraseRight] at E
  simpa only [warmSweepEffect,warmSweep_rawRight] using E

private theorem warmSweep_step_last {N : Nat} (D : Fin N → Bool)
    (b : Fin N → Tape Bool) (n : Nat) (r : List Bool) :
    (warmSweepMachine D).step (.eraseLast,warmResetBank b (warmSweepLeftMeter (n+1) r)) =
      some (.eraseLast,warmResetBank
        (warmSweepBlock D (fun t => (t.write false).move .right) b)
        (warmSweepLeftMeter n (false::r))) := by
  rw [show warmSweepLeftMeter (n+1) r=Tape.mk₂ (List.replicate n true) (true::r) from
    by rw [warmSweepLeftMeter,List.replicate_succ,warmSweep_rawLeft]]
  have E := warmSweep_drive D b (Tape.mk₂ (List.replicate n true) (true::r))
    (q:=.eraseLast) (r:=.eraseLast) .eraseRight .eraseLeft
    (by simp only [warmSweepTransition,warmResetBank,Fin.lastCases_last]; rfl)
  rw [warmSweepEffect_eraseRight] at E
  simpa only [warmSweepEffect,warmSweep_rawErase,warmSweepLeftMeter] using E

private theorem warmSweep_step_turnFirst {N : Nat} (D : Fin N → Bool)
    (b : Fin N → Tape Bool) (r : List Bool) :
    (warmSweepMachine D).step (.seekLeft,warmResetBank b (warmSweepLeftMeter 0 r)) =
      some (.eraseFirst,warmResetBank b (Tape.mk₂ [] r)) := by
  have E := warmSweep_drive D b (warmSweepLeftMeter 0 r) (q:=.seekLeft) (r:=.eraseFirst)
    .stay .right (by simp only [warmSweepTransition,warmResetBank,Fin.lastCases_last]; rfl)
  rw [show warmSweepBlock D (warmSweepEffect .stay) b=b from warmSweepBlock_id D b] at E
  simpa only [warmSweepEffect,warmSweepLeftMeter,List.replicate_zero,Tape.move_left_right] using E

private theorem warmSweep_step_turnLast {N : Nat} (D : Fin N → Bool)
    (b : Fin N → Tape Bool) (n : Nat) :
    (warmSweepMachine D).step (.eraseFirst,warmResetBank b (warmSweepMarks n)) =
      some (.eraseLast,warmResetBank b (warmSweepLeftMeter n [])) := by
  have E := warmSweep_drive D b (warmSweepMarks n) (q:=.eraseFirst) (r:=.eraseLast)
    .stay .left (by simp only [warmSweepTransition,warmResetBank,Fin.lastCases_last]; rfl)
  rw [show warmSweepBlock D (warmSweepEffect .stay) b=b from warmSweepBlock_id D b] at E
  exact E

private theorem warmSweep_step_final {N : Nat} (D : Fin N → Bool)
    (b : Fin N → Tape Bool) (n : Nat) :
    (warmSweepMachine D).step (.eraseLast,
      warmResetBank b (warmSweepLeftMeter 0 (List.replicate n false))) =
      some (.resetReady,warmResetBank (warmSweepBlock D (Tape.write false) b) (Tape.mk₁ [])) := by
  have E := warmSweep_drive D b (warmSweepLeftMeter 0 (List.replicate n false))
    (q:=.eraseLast) (r:=.resetReady) .erase .stay
    (by simp only [warmSweepTransition,warmResetBank,Fin.lastCases_last]; rfl)
  rw [warmSweepEffect_erase] at E
  simpa only [warmSweepEffect,warmSweepLeftMeter,List.replicate_zero,warmSweep_falseLeftBlank]
    using E

private def warmSweepLive {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (t : Nat) (b c : FixedBitMultitape.Config Q N) : Prop :=
  A.run t b=c ∧ ∀ j<t, A.step (A.run j b)≠none

private theorem warmSweep_join {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    {t u : Nat} {b c d : FixedBitMultitape.Config Q N}
    (B : warmSweepLive A t b c) (C : warmSweepLive A u c d) :
    warmSweepLive A (t+u) b d := by
  constructor
  · rw [FixedBitMultitape.run_add,B.1,C.1]
  · intro j J
    by_cases H : j<t
    · exact B.2 j H
    · have E : j=t+(j-t) := by omega
      rw [E,FixedBitMultitape.run_add,B.1]
      exact C.2 _ (by omega)

private theorem warmSweep_one {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    {b c : FixedBitMultitape.Config Q N} (E : A.step b=some c) :
    warmSweepLive A 1 b c := by
  constructor
  · change (A.step b).getD b=c
    rw [E]
    rfl
  · intro j J
    have H : j=0 := by omega
    subst j
    change A.step b≠none
    rw [E]
    exact Option.some_ne_none _

private theorem warmSweep_firstHalt {Q : Type} {N : Nat} (M : FixedBitMultitape Q N)
    (s out : FixedBitMultitape.Config Q N) (n : Nat)
    (H : warmSweepLive M n s out) (Stop : M.step out=none) :
    M.runToHalt n s=some (n,out) := by
  obtain ⟨i,B,J⟩ := M.runToHalt_of_run s n (by rw [H.1]; exact Stop)
  obtain ⟨At,Idle,_⟩ := M.runToHalt_spec s n i (M.run n s) J
  have E : i=n := by
    by_contra NE
    exact H.2 i (lt_of_le_of_ne B NE) (by rw [At]; exact Idle)
  simpa only [E,H.1] using J

/- All three loops below share the actual paid row above. Their list
   arguments are proof-side descriptions of the real one-bit ruler. -/
private theorem warmSweep_seekLive {N : Nat} (D : Fin N → Bool) (n : Nat)
    (r : List Bool) (b : Fin N → Tape Bool) :
    warmSweepLive (warmSweepMachine D) n (.seekLeft,warmResetBank b (warmSweepLeftMeter n r))
      (.seekLeft,warmResetBank (warmSweepBlock D (warmSweepMove n) b)
        (warmSweepLeftMeter 0 (List.replicate n true++r))) := by
  induction n generalizing r b with
  | zero =>
    constructor
    · change (WarmSweep₃.seekLeft,warmResetBank b (warmSweepLeftMeter 0 r)) =
        (WarmSweep₃.seekLeft,warmResetBank (warmSweepBlock D (fun t => t) b) (warmSweepLeftMeter 0 r))
      rw [warmSweepBlock_id]
    · intro i I; omega
  | succ n ih =>
    have E := warmSweep_join (warmSweepMachine D)
      (warmSweep_one _ (warmSweep_step_seek D b n r))
      (ih (true::r) (warmSweepBlock D (fun t => t.move .left) b))
    have M : warmSweepBlock D (warmSweepMove n)
        (warmSweepBlock D (fun t => t.move .left) b)=
        warmSweepBlock D (warmSweepMove (n+1)) b := by
      funext i
      unfold warmSweepBlock
      cases D i <;> rfl
    simpa only [Nat.one_add,M,List.replicate_succ' (n:=n),List.append_assoc,
      List.singleton_append] using E

private theorem warmSweep_firstLive {N : Nat} (D : Fin N → Bool) (n : Nat)
    (p r : List Bool) (b : Fin N → Tape Bool) :
    warmSweepLive (warmSweepMachine D) n
      (.eraseFirst,warmResetBank b (Tape.mk₂ p (List.replicate n true++r)))
      (.eraseFirst,warmResetBank (warmSweepBlock D (warmSweepErase n) b)
        (Tape.mk₂ (List.replicate n true++p) r)) := by
  induction n generalizing p b with
  | zero =>
    constructor
    · change (WarmSweep₃.eraseFirst,warmResetBank b (Tape.mk₂ p r)) =
        (WarmSweep₃.eraseFirst,warmResetBank (warmSweepBlock D (fun t => t) b) (Tape.mk₂ p r))
      rw [warmSweepBlock_id]
    · intro i I; omega
  | succ n ih =>
    have E := warmSweep_join (warmSweepMachine D)
      (warmSweep_one _ (warmSweep_step_first D b p r n))
      (ih (true::p) (warmSweepBlock D (fun t => (t.write false).move .right) b))
    have M : warmSweepBlock D (warmSweepErase n)
        (warmSweepBlock D (fun t => (t.write false).move .right) b)=
        warmSweepBlock D (warmSweepErase (n+1)) b := by
      funext i
      unfold warmSweepBlock
      cases D i <;> rfl
    simpa only [Nat.one_add,M,List.replicate_succ' (n:=n),List.append_assoc,
      List.singleton_append] using E

private theorem warmSweep_lastLive {N : Nat} (D : Fin N → Bool) (n : Nat)
    (r : List Bool) (b : Fin N → Tape Bool) :
    warmSweepLive (warmSweepMachine D) n (.eraseLast,warmResetBank b (warmSweepLeftMeter n r))
      (.eraseLast,warmResetBank (warmSweepBlock D (warmSweepErase n) b)
        (warmSweepLeftMeter 0 (List.replicate n false++r))) := by
  induction n generalizing r b with
  | zero =>
    constructor
    · change (WarmSweep₃.eraseLast,warmResetBank b (warmSweepLeftMeter 0 r)) =
        (WarmSweep₃.eraseLast,warmResetBank (warmSweepBlock D (fun t => t) b) (warmSweepLeftMeter 0 r))
      rw [warmSweepBlock_id]
    · intro i I; omega
  | succ n ih =>
    have E := warmSweep_join (warmSweepMachine D)
      (warmSweep_one _ (warmSweep_step_last D b n r))
      (ih (false::r) (warmSweepBlock D (fun t => (t.write false).move .right) b))
    have M : warmSweepBlock D (warmSweepErase n)
        (warmSweepBlock D (fun t => (t.write false).move .right) b)=
        warmSweepBlock D (warmSweepErase (n+1)) b := by
      funext i
      unfold warmSweepBlock
      cases D i <;> rfl
    simpa only [Nat.one_add,M,List.replicate_succ' (n:=n),List.append_assoc,
      List.singleton_append] using E

private def warmResetCleared {N : Nat} (D : Fin N → Bool) (b : Fin N → Tape Bool) :
    Fin N → Tape Bool := warmSweepBlock D (fun _ => Tape.mk₁ []) b

/-- Paid sweep only, under a positive provenance for both the physical
    ruler (literal shape) and the geometric coverage (not a head oracle).
    This is also the zero-mark case: a single final erase covers radius 0. -/
private theorem warmSweep_exact {N : Nat} (D : Fin N → Bool) (T : Nat)
    (b : Fin N → Tape Bool) (R : ∀ i, D i=true → WarmSweepWithin T (b i)) :
    warmSweepLive (warmSweepMachine D) (3*T+4)
      (.start,warmResetBank b (warmSweepMarks T))
      (.resetReady,warmResetBank (warmResetCleared D b) (Tape.mk₁ [])) := by
  let A := warmSweepMachine D
  let b₁ := warmSweepBlock D (warmSweepMove T) b
  let b₂ := warmSweepBlock D (warmSweepErase T) b₁
  let b₃ := warmSweepBlock D (warmSweepErase T) b₂
  have Q₁ := warmSweep_join A (warmSweep_one A (warmSweep_step_start D b T))
    (warmSweep_seekLive D T [] b)
  rw [List.append_nil] at Q₁
  have Q₂ := warmSweep_join A Q₁
    (warmSweep_one A (warmSweep_step_turnFirst D b₁ (List.replicate T true)))
  have S₂ := warmSweep_firstLive D T [] [] b₁
  simp only [List.append_nil] at S₂
  have Q₃ := warmSweep_join A Q₂ S₂
  have Q₄ := warmSweep_join A Q₃ (warmSweep_one A (warmSweep_step_turnLast D b₂ T))
  have Q₅ := warmSweep_join A Q₄ (warmSweep_lastLive D T [] b₂)
  rw [List.append_nil] at Q₅
  have Q₆ := warmSweep_join A Q₅ (warmSweep_one A (warmSweep_step_final D b₃ T))
  have E : warmSweepBlock D (Tape.write false) b₃=warmResetCleared D b := by
    funext j
    by_cases H : D j=true
    · simpa only [b₃,b₂,b₁,warmResetCleared,warmSweepBlock,H,ite_true] using
        warmSweep_clear T (b j) (R j H)
    · have K : D j=false := Bool.eq_false_of_not_eq_true H
      simp only [b₃,b₂,b₁,warmResetCleared,warmSweepBlock,K,Bool.false_eq_true,ite_false]
  rw [E] at Q₆
  have Clock : ((((1+T)+1)+T)+1)+T+1=3*T+4 := by omega
  rwa [Clock] at Q₆

private def warmOldImage {Q : Type} {N : Nat}
    (c : FixedBitMultitape.Config Q N) (n : Nat) :
    FixedBitMultitape.Config (Q ⊕ WarmSweep₃) (N+1) :=
  (.inl c.1,warmResetBank c.2 (warmSweepMarks n))

private def warmSweepImage {Q : Type} {N : Nat}
    (c : FixedBitMultitape.Config WarmSweep₃ (N+1)) :
    FixedBitMultitape.Config (Q ⊕ WarmSweep₃) (N+1) :=
  (.inr c.1,c.2)

private theorem warmReset_liveRow {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (admit : Q → Bool) (D : Fin N → Bool)
    {s u : FixedBitMultitape.Config Q N} (E : A.step s=some u) (n : Nat) :
    (warmResetExtend A admit D).step (warmOldImage s n)=some (warmOldImage u (n+1)) := by
  rcases s with ⟨q,b⟩
  let h := fun j => (b j).head
  change (A.transition q h).map _=some u at E
  cases X : A.transition q h with
  | none => rw [X] at E; cases E
  | some z =>
    rcases z with ⟨q',row⟩
    rw [X] at E
    have U : (q',fun j => warmResetApply (row j) (b j))=u := Option.some.inj E
    subst u
    unfold FixedBitMultitape.step
    change ((warmResetExtend A admit D).transition (.inl q)
      (fun j => (warmResetBank b (warmSweepMarks n) j).head)).map _=_
    have H : (fun j : Fin N => (warmResetBank b (warmSweepMarks n) j.castSucc).head)=h := by
      funext j
      simp only [warmResetBank,Fin.lastCases_castSucc,h]
    simp only [warmResetExtend,H,X,Option.map_some]
    apply congrArg some
    refine Prod.ext rfl (funext fun j => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change warmResetApply (Fin.lastCases (true,some Dir.right) row (Fin.last N))
          (warmResetBank b (warmSweepMarks n) (Fin.last N))=
        warmResetBank _ (warmSweepMarks (n+1)) (Fin.last N)
      simp only [Fin.lastCases_last,warmResetBank,warmResetApply,warmSweepMarks,List.replicate_succ]
      exact warmSweep_rawAppend _
    · change warmResetApply (Fin.lastCases (true,some Dir.right) row i.castSucc)
          (warmResetBank b (warmSweepMarks n) i.castSucc)=
        warmResetBank _ (warmSweepMarks (n+1)) i.castSucc
      simp only [Fin.lastCases_castSucc,warmResetBank]

private theorem warmReset_run_succ {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (t : Nat) (s : FixedBitMultitape.Config Q N) :
    A.run (t+1) s=A.advance (A.run t s) := by
  rw [FixedBitMultitape.run_add]
  rfl

private theorem warmReset_meterPrefixFrom {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (admit : Q → Bool) (D : Fin N → Bool)
    (s : FixedBitMultitape.Config Q N) (base T : Nat)
    (Live : ∀ i<T, A.step (A.run i s)≠none) :
    let G := warmResetExtend A admit D
    G.run T (warmOldImage s base)=warmOldImage (A.run T s) (base+T) ∧
      ∀ i<T, G.step (G.run i (warmOldImage s base))≠none := by
  intro G
  have Run (n : Nat) (H : n≤T) :
      G.run n (warmOldImage s base)=warmOldImage (A.run n s) (base+n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have P := ih (by omega)
      cases Y : A.step (A.run n s) with
      | none => exact (Live n (by omega) Y).elim
      | some u =>
        rw [warmReset_run_succ G,warmReset_run_succ A,P]
        unfold FixedBitMultitape.advance
        rw [warmReset_liveRow A admit D Y (base+n),Y]
        rfl
  refine ⟨Run T le_rfl,?_⟩
  intro j J
  rw [Run j (Nat.le_of_lt J)]
  cases X : A.step (A.run j s) with
  | none => exact (Live j J X).elim
  | some u =>
    rw [warmReset_liveRow A admit D X (base+j)]
    exact Option.some_ne_none _

private theorem warmReset_meterPrefix {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (admit : Q → Bool) (D : Fin N → Bool)
    (s : FixedBitMultitape.Config Q N) (T : Nat)
    (Live : ∀ i<T, A.step (A.run i s)≠none) :
    let G := warmResetExtend A admit D
    G.run T (warmOldImage s 0)=warmOldImage (A.run T s) T ∧
      ∀ i<T, G.step (G.run i (warmOldImage s 0))≠none := by
  simpa only [Nat.zero_add] using warmReset_meterPrefixFrom A admit D s 0 T Live

/-- This is the first reset row, not a second stationary gate. An old
    genuine halt at the authenticated carry tag falls into it. -/
private theorem warmReset_switch {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (admit : Q → Bool) (D : Fin N → Bool) (q : Q) (b : Fin N → Tape Bool) (T : Nat)
    (Stop : A.step (q,b)=none) (Gate : admit q=true) :
    (warmResetExtend A admit D).step (warmOldImage (q,b) T) =
      some (warmSweepImage (.seekLeft,warmResetBank b (warmSweepLeftMeter T []))) := by
  have E : A.transition q (fun j => (b j).head)=none := by
    change (A.transition q (fun j => (b j).head)).map _=none at Stop
    exact Option.map_eq_none_iff.mp Stop
  have H := warmSweep_step_start D b T
  have W : (warmResetExtend A admit D).step (warmOldImage (q,b) T)=
      ((warmSweepMachine D).step (.start,warmResetBank b (warmSweepMarks T))).map
        (warmSweepImage (Q:=Q)) := by
    simp only [warmOldImage,FixedBitMultitape.step,warmResetExtend,warmResetBank,
      Fin.lastCases_castSucc,E,Gate,ite_true,warmSweepMachine,Option.map_map]
    rfl
  rw [W,H]
  rfl

private theorem warmReset_sweepStep {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (admit : Q → Bool) (D : Fin N → Bool)
    (s : FixedBitMultitape.Config WarmSweep₃ (N+1)) :
    (warmResetExtend A admit D).step (warmSweepImage s)=
      ((warmSweepMachine D).step s).map (warmSweepImage (Q:=Q)) := by
  rcases s with ⟨q,b⟩
  simp only [warmSweepImage,FixedBitMultitape.step,warmResetExtend,warmSweepMachine,Option.map_map]
  rfl

private theorem warmReset_sweepHaltMap {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (admit : Q → Bool) (D : Fin N → Bool)
    (fuel : Nat) (s : FixedBitMultitape.Config WarmSweep₃ (N+1)) :
    (warmResetExtend A admit D).runToHalt fuel (warmSweepImage (Q:=Q) s)=
      ((warmSweepMachine D).runToHalt fuel s).map
        (fun c => (c.1,warmSweepImage (Q:=Q) c.2)) := by
  induction fuel generalizing s with
  | zero =>
    simp only [FixedBitMultitape.runToHalt,warmReset_sweepStep]
    cases (warmSweepMachine D).step s <;> rfl
  | succ fuel ih =>
    simp only [FixedBitMultitape.runToHalt,warmReset_sweepStep]
    cases (warmSweepMachine D).step s with
    | none => rfl
    | some t => simp only [Option.map_some,ih,Option.map_map,Function.comp_def]

private theorem warmReset_sweepHalt {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (admit : Q → Bool) (D : Fin N → Bool)
    (q : Q) (b : Fin N → Tape Bool) (T : Nat)
    (Stop : A.step (q,b)=none) (Gate : admit q=true)
    (Radius : ∀ j, D j=true → WarmSweepWithin T (b j)) :
    (warmResetExtend A admit D).runToHalt (3*T+4) (warmOldImage (q,b) T)=
      some (3*T+4,warmSweepImage
        (.resetReady,warmResetBank (warmResetCleared D b) (Tape.mk₁ []))) := by
  let G := warmResetExtend A admit D
  let S := warmSweepMachine D
  let K := 3*T+3
  let start : FixedBitMultitape.Config WarmSweep₃ (N+1) :=
    (.start,warmResetBank b (warmSweepMarks T))
  let left : FixedBitMultitape.Config WarmSweep₃ (N+1) :=
    (.seekLeft,warmResetBank b (warmSweepLeftMeter T []))
  let out : FixedBitMultitape.Config WarmSweep₃ (N+1) :=
    (.resetReady,warmResetBank (warmResetCleared D b) (Tape.mk₁ []))
  have L : S.step start=some left := warmSweep_step_start D b T
  have Initial : G.step (warmOldImage (q,b) T)=some (warmSweepImage left) :=
    warmReset_switch A admit D q b T Stop Gate
  have Exact : S.runToHalt (K+1) start=some (K+1,out) :=
    warmSweep_firstHalt S start out (K+1) (warmSweep_exact D T b Radius) rfl
  have FirstG : G.runToHalt (K+1) (warmOldImage (q,b) T)=
      (G.runToHalt K (warmSweepImage left)).map (fun c => (c.1+1,c.2)) := by
    rw [FixedBitMultitape.runToHalt,Initial]
  have FirstS : S.runToHalt (K+1) start=
      (S.runToHalt K left).map (fun c => (c.1+1,c.2)) := by
    rw [FixedBitMultitape.runToHalt,L]
  have Image : G.runToHalt (K+1) (warmOldImage (q,b) T)=
      (S.runToHalt (K+1) start).map (fun c => (c.1,warmSweepImage (Q:=Q) c.2)) := by
    rw [FirstG,FirstS,warmReset_sweepHaltMap A admit D K left]
    simp only [Option.map_map,Function.comp_def]
    rfl
  simpa only [Exact,Option.map_some] using Image


/-- Continue the one physical meter through an observed live prefix, then use
the existing sweep on the very same board. The starting meter can already
be occupied: only these live rows append marks. -/
private theorem warmReset_observedSweep {Q : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (admit : Q → Bool) (D : Fin N → Bool)
    (init : FixedBitMultitape.Config Q N) (q : Q) (b : Fin N → Tape Bool) (base t : Nat)
    (Seen : A.runToHalt t init=some (t,(q,b))) (Gate : admit q=true)
    (Radius : ∀ j, D j=true → WarmSweepWithin (base+t) (b j)) :
    let G := warmResetExtend A admit D
    let final := warmResetBank (warmResetCleared D b) (Tape.mk₁ [])
    G.run t (warmOldImage init base)=warmOldImage (q,b) (base+t) ∧
    G.runToHalt (t+(3*(base+t)+4)) (warmOldImage init base)=
      some (t+(3*(base+t)+4),(.inr .resetReady,final)) ∧
    (∀ j, D j=true → final j.castSucc=Tape.mk₁ []) ∧
    (∀ j, D j=false → final j.castSucc=b j) ∧ final (Fin.last N)=Tape.mk₁ [] := by
  intro G final
  obtain ⟨Run,Stop,Live⟩ := A.runToHalt_spec init t t (q,b) Seen
  obtain ⟨M,ML⟩ := warmReset_meterPrefixFrom A admit D init base t Live
  rw [Run] at M
  have Tail := warmReset_sweepHalt A admit D q b (base+t) Stop Gate Radius
  obtain ⟨TR,TH,TL⟩ := G.runToHalt_spec (warmOldImage (q,b) (base+t))
    (3*(base+t)+4) (3*(base+t)+4) (.inr .resetReady,final) Tail
  have Whole : warmSweepLive G (t+(3*(base+t)+4)) (warmOldImage init base)
      (.inr .resetReady,final) :=
    warmSweep_join G ⟨M,ML⟩ ⟨TR,TL⟩
  refine ⟨M,warmSweep_firstHalt G _ _ _ Whole TH,?_,?_,?_⟩
  · intro j J
    simp only [final,warmResetBank,Fin.lastCases_castSucc,warmResetCleared,warmSweepBlock,J,ite_true]
  · intro j J
    simp only [final,warmResetBank,Fin.lastCases_castSucc,warmResetCleared,warmSweepBlock,J]; rfl
  · simp only [final,warmResetBank,Fin.lastCases_last]

/-- Same complete actual carry prefix with one startup blank meter,
    followed by the physical reset only. The geometric premise is an
    explicit obligation on the original reached board. -/
theorem mountedWarmReset₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : Fin (tapes k) → Tape Bool) (b : Fin (tapes₃ k) → Tape Bool) (T : Nat)
    (Carry : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt T
      (.inl (start₃ k hk),initialBank₃ k s)=some (T,(.inr .ready,b)))
    (Radius : ∀ j, warmResetDisposable₃ k j=true → WarmSweepWithin T (b j)) :
    let D := warmResetDisposable₃ k
    let final := warmResetBank (warmResetCleared D b) (Tape.mk₁ [])
    (warmResetMachine₃ hk Hk).runToHalt (T+(3*T+4)) (warmResetStart₃ hk s)=
      some (T+(3*T+4),(.inr .resetReady,final)) ∧
    (∀ j, D j=true → final j.castSucc=Tape.mk₁ []) ∧
    (∀ j, D j=false → final j.castSucc=b j) ∧ final (Fin.last _)=Tape.mk₁ [] := by
  intro D final
  let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
  let admit : (Phase₃ k hk ⊕ WarmCarry₃) → Bool :=
    fun q => match q with | .inr .ready => true | _ => false
  let init : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (start₃ k hk),initialBank₃ k s)
  have Cover : ∀ j, D j=true → WarmSweepWithin (0+T) (b j) := by
    simpa only [Nat.zero_add] using Radius
  have H := warmReset_observedSweep A admit D init (.inr .ready) b 0 T Carry rfl Cover
  have Done := H.2
  simp only [Nat.zero_add] at Done
  exact Done

private theorem warmSweepWithin_apply (a : Bool × Option Dir) (t : Tape Bool) (R : Nat)
    (H : WarmSweepWithin R t) : WarmSweepWithin (R+1) (warmResetApply a t) := by
  rcases a with ⟨x,d⟩
  intro i I
  cases d with
  | none =>
    change (t.write x).nth i=false
    rw [Tape.write_nth,ite_eq_right (show i≠0 by omega)]
    exact H i (by omega)
  | some d =>
    cases d with
    | left =>
      change ((t.write x).move .left).nth i=false
      rw [Tape.move_left_nth,Tape.write_nth,ite_eq_right (show i-1≠0 by omega)]
      exact H (i-1) (by omega)
    | right =>
      change ((t.write x).move .right).nth i=false
      rw [Tape.move_right_nth,Tape.write_nth,ite_eq_right (show i+1≠0 by omega)]
      exact H (i+1) (by omega)

private theorem warmSweepWithin_runVirgin {Q : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (s : FixedBitMultitape.Config Q N)
    (j : Fin N) (Blank : s.2 j=Tape.mk₁ []) (T : Nat) :
    WarmSweepWithin T ((A.run T s).2 j) := by
  induction T with
  | zero =>
    intro i _
    change (s.2 j).nth i=false
    rw [Blank]
    exact warmSweep_empty_nth i
  | succ t ih =>
    rw [warmReset_run_succ]
    rcases ERun : A.run t s with ⟨q,b⟩
    have IHold : WarmSweepWithin t (b j) := by simpa only [ERun] using ih
    unfold FixedBitMultitape.advance FixedBitMultitape.step
    cases E : A.transition q (fun i => (b i).head) with
    | none =>
      change WarmSweepWithin (t+1) (b j)
      intro i I
      exact IHold i (by omega)
    | some row =>
      rcases row with ⟨_,r⟩
      change WarmSweepWithin (t+1) (warmResetApply (r j) (b j))
      exact warmSweepWithin_apply (r j) (b j) t IHold

private theorem warmSweepWithin_leftWire (wire : List Bool) (T : Nat) (E : wire.length≤T) :
    WarmSweepWithin T (Tape.mk₂ wire.reverse []) := by
  intro i H
  cases i with
  | ofNat n => cases n <;> rfl
  | negSucc n =>
    change (-((n+1 : Nat) : Int) < -(T : Int) ∨ (T : Int) < -((n+1 : Nat) : Int)) at H
    push_cast at H
    change (ListBlank.mk wire.reverse).nth n=false
    rw [ListBlank.nth_mk]
    apply List.getI_eq_default
    simp only [List.length_reverse]
    omega

/-- All other disposable tapes start blank. The one exceptional
    ordinary input is already observed at its real right fence; it is
    not reread or remounted to manufacture this witness. -/
private theorem warmReset_radius_of_spentInput {Q : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (D : Fin N → Bool)
    (s : FixedBitMultitape.Config Q N) (T : Nat) (src : Fin N)
    (wire : List Bool) (E : wire.length≤T)
    (Spent : (A.run T s).2 src=Tape.mk₂ wire.reverse [])
    (Virgin : ∀ j, D j=true → j≠src → s.2 j=Tape.mk₁ []) :
    ∀ j, D j=true → WarmSweepWithin T ((A.run T s).2 j) := by
  intro j J
  by_cases H : j=src
  · subst j
    rw [Spent]
    exact warmSweepWithin_leftWire wire T E
  · exact warmSweepWithin_runVirgin A s j (Virgin j J H) T

/-- Reset the actual metered warm result, not a second cold inlet.
    The preceding live interval is the native product after its literal
    markerReady cut. Its meter and consumed C0 packet refer to the same
    carry-ready board. The proof derives the sweep coverage internally. -/
theorem mountedWarmReset_fromWarmReady₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (M : FixedBitMultitape (WarmResetPhase₃ k hk ⊕ WarmSerialPhase₃) (tapes₃ k+1))
    (marker ready : Fin (tapes₃ k+1) → Tape Bool) (T : Nat) (pay : Fin 9 → List Bool)
    (Run : M.run T (.inr .markerReady,marker) = (.inl (.inl (.inr .ready)),ready))
    (Meter : ready (Fin.last (tapes₃ k)) = Tape.mk₂ (List.replicate T true) [])
    (Spent : ready (warmSerialC0Input₃ k) = Tape.mk₂ (bootWire (List.ofFn pay)).reverse [])
    (Loaded : 3*denseFieldSize pay+36 ≤ T)
    (Virgin : ∀ l : Fin (tapes₃ k), warmResetDisposable₃ k l=true →
       l ≠ oldAddress (oldAddress (engineAddress k 0 1)) → marker l.castSucc=Tape.mk₁ []) :
    let final := warmResetBank
      (fun l => if warmResetDisposable₃ k l then Tape.mk₁ [] else ready l.castSucc)
      (Tape.mk₁ [])
    (warmResetMachine₃ hk Hk).runToHalt (3*T+4) (.inl (.inr .ready),ready) =
      some (3*T+4,(.inr .resetReady,final)) ∧
    (∀ l, warmResetDisposable₃ k l=true → final l.castSucc=Tape.mk₁ []) ∧
    (∀ l, warmResetDisposable₃ k l=false → final l.castSucc=ready l.castSucc) ∧
    final (Fin.last (tapes₃ k))=Tape.mk₁ [] := by
  intro final
  let D := warmResetDisposable₃ k
  let Dm : Fin (tapes₃ k+1) → Bool := Fin.lastCases false D
  let src₀ : Fin (tapes₃ k) := oldAddress (oldAddress (engineAddress k 0 1))
  let wire := bootWire (List.ofFn pay)
  let s : FixedBitMultitape.Config (WarmResetPhase₃ k hk ⊕ WarmSerialPhase₃) (tapes₃ k+1) :=
    (.inr .markerReady,marker)
  let core : Fin (tapes₃ k) → Tape Bool := fun l => ready l.castSucc
  have Run' : M.run T s = (.inl (.inl (.inr .ready)),ready) := Run
  have Fits : wire.length≤T := by
    change (bootWire (List.ofFn pay)).length≤T
    rw [denseFieldWireLength pay]
    omega
  have AtSpent : (M.run T s).2 src₀.castSucc = Tape.mk₂ wire.reverse [] := by
    rw [Run']
    exact Spent
  have VirginM : ∀ l, Dm l=true → l≠src₀.castSucc → s.2 l=Tape.mk₁ [] := by
    intro l
    refine Fin.lastCases ?_ (fun u => ?_) l
    · intro H _
      simp [Dm] at H
    · intro H Away
      have Hd : D u=true := by simpa only [Dm,Fin.lastCases_castSucc] using H
      exact Virgin u Hd (fun E => Away (congrArg Fin.castSucc E))
  have Bound := warmReset_radius_of_spentInput M Dm s T src₀.castSucc wire
    Fits AtSpent VirginM
  rw [Run'] at Bound
  have Radius (l : Fin (tapes₃ k)) (H : D l=true) : WarmSweepWithin T (core l) :=
    Bound l.castSucc (by simpa only [Dm,Fin.lastCases_castSucc] using H)
  let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
  let admit : (Phase₃ k hk ⊕ WarmCarry₃) → Bool :=
    fun q => match q with | .inr .ready => true | _ => false
  let q : Phase₃ k hk ⊕ WarmCarry₃ := .inr .ready
  have Tail := warmReset_sweepHalt A admit D q core T (by rfl) rfl Radius
  have Actual :
      (warmOldImage (q,core) T : FixedBitMultitape.Config (WarmResetPhase₃ k hk) (tapes₃ k+1)) =
        (.inl (.inr .ready),ready) := by
    refine Prod.ext rfl (funext fun l => ?_)
    refine Fin.lastCases ?_ (fun u => ?_) l
    · simpa only [warmOldImage,warmResetBank,warmSweepMarks,Fin.lastCases_last] using Meter.symm
    · simp only [warmOldImage,warmResetBank,Fin.lastCases_castSucc,core]
  change (warmResetMachine₃ hk Hk).runToHalt (3*T+4) (warmOldImage (q,core) T) =
    some (3*T+4,(.inr .resetReady,final)) at Tail
  rw [Actual] at Tail
  refine ⟨Tail,?_,?_,?_⟩
  · intro l H
    simp only [final,warmResetBank,Fin.lastCases_castSucc,H,ite_true]
  · intro l H
    simp only [final,warmResetBank,Fin.lastCases_castSucc,H,Bool.false_eq_true,ite_false]
  · simp only [final,warmResetBank,Fin.lastCases_last]

private theorem warmReset_keeperOffset₃ (k : Nat) (j : Fin (tapes₃ k))
    (K : let a := 3*engineSpan k
      (a≤j.val ∧ j.val<a+16) ∨ (a+20≤j.val ∧ j.val<a+22) ∨
      (a+23≤j.val ∧ j.val<a+27) ∨ a+33≤j.val) :
    warmResetDisposable₃ k j=false := by
  simp only [warmResetDisposable₃,decide_eq_false_iff_not]
  dsimp only at K
  omega

theorem warmReset_keepsCarry₃ (k : Nat) (v : Bool) :
    warmResetDisposable₃ k (address₃ k 6 v)=false := by
  apply warmReset_keeperOffset₃
  right; right; right
  cases v
  · change 3*engineSpan k+33 ≤ 3*engineSpan k+33
    omega
  · change 3*engineSpan k+33 ≤ 3*engineSpan k+34
    omega

theorem warmReset_keepsHighCount₃ (k : Nat) (v : Bool) :
    warmResetDisposable₃ k (oldAddress (oldAddress (highMarksAddress k v)))=false := by
  apply warmReset_keeperOffset₃
  right; left
  cases v
  · change 3*engineSpan k+20≤3*engineSpan k+20 ∧ 3*engineSpan k+20<3*engineSpan k+22
    omega
  · change 3*engineSpan k+20≤3*engineSpan k+21 ∧ 3*engineSpan k+21<3*engineSpan k+22
    omega

theorem warmReset_keepsLoans₃ (k : Nat) (i : Fin 8) (v : Bool) :
    warmResetDisposable₃ k (oldAddress (oldAddress (loanAtIndex k i v)))=false := by
  apply warmReset_keeperOffset₃
  left
  have H := i.isLt
  cases v
  · change 3*engineSpan k≤3*engineSpan k+(2*i.val+0) ∧
      3*engineSpan k+(2*i.val+0)<3*engineSpan k+16
    omega
  · change 3*engineSpan k≤3*engineSpan k+(2*i.val+1) ∧
      3*engineSpan k+(2*i.val+1)<3*engineSpan k+16
    omega

theorem warmReset_keepsSecondInputs₃ (k : Nat) (v : Bool) :
    warmResetDisposable₃ k (oldAddress (divisorAddress k v))=false ∧
      warmResetDisposable₃ k (oldAddress (c2CountAddress k v))=false := by
  constructor
  · apply warmReset_keeperOffset₃
    right; right; left
    cases v
    · change 3*engineSpan k+23≤3*engineSpan k+23 ∧ 3*engineSpan k+23<3*engineSpan k+27
      omega
    · change 3*engineSpan k+23≤3*engineSpan k+24 ∧ 3*engineSpan k+24<3*engineSpan k+27
      omega
  · apply warmReset_keeperOffset₃
    right; right; left
    cases v
    · change 3*engineSpan k+23≤3*engineSpan k+25 ∧ 3*engineSpan k+25<3*engineSpan k+27
      omega
    · change 3*engineSpan k+23≤3*engineSpan k+26 ∧ 3*engineSpan k+26<3*engineSpan k+27
      omega

/- Add immediately before the final namespace end of the exact standalone
   CSLibDenseWarmReset source ab1067ae3c27f2f092866c649570df00afee2bf0b8bf86275dd1a30c5b1b7e6b.
   This is an uncompiled, additive proof fragment, not a second controller. -/

/-- Discharge sweep coverage from the literal old C0 keeper receipt.
The warm trace, the spent tape and the loader lower bound refer to the
same mounted result. The remaining initially virgin lanes are exactly
those of the original warm caller's static disposable bank. -/
theorem mountedWarmReset_ofSpentC0₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : Fin (tapes k) → Tape Bool) (b : Fin (tapes₃ k) → Tape Bool)
    (payload : Fin 9 → List Bool) (t₀ T : Nat)
    (Carry : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt T
      (.inl (start₃ k hk),initialBank₃ k s)=some (T,(.inr .ready,b)))
    (Spent : b (oldAddress (oldAddress (engineAddress k 0 1)))=
      Tape.mk₂ (bootWire (List.ofFn payload)).reverse [])
    (PaidLoad : 3*denseFieldSize payload+36≤t₀) (Clock : t₀≤T)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (Peers : ∀ (r : Fin 3), r≠0 → ∀ i : Fin (engineSpan k),
      s (oldAddress (engineAddress k r i))=Tape.mk₁ [])
    (StartA : ∀ v, s (oldAddress (dividendAddress k v))=prepackedWordTape [] [] v)
    (Tmp : ∀ v, s (oldAddress (temporaryAddress k v))=prepackedWordTape [] [] v)
    (Mark : s (oldAddress (wireMarksAddress k))=Tape.mk₁ [])
    (QTail : ∀ v, s (quotientAddress k v)=prepackedWordTape [] [] v) :
    let D := warmResetDisposable₃ k
    let final := warmResetBank (warmResetCleared D b) (Tape.mk₁ [])
    (warmResetMachine₃ hk Hk).runToHalt (T+(3*T+4)) (warmResetStart₃ hk s)=
      some (T+(3*T+4),(.inr .resetReady,final)) ∧
    (∀ j, D j=true → final j.castSucc=Tape.mk₁ []) ∧
    (∀ j, D j=false → final j.castSucc=b j) ∧ final (Fin.last _)=Tape.mk₁ [] := by
  let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
  let init : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k) :=
    (.inl (start₃ k hk),initialBank₃ k s)
  let src : Fin (tapes₃ k) := oldAddress (oldAddress (engineAddress k 0 1))
  let wire := bootWire (List.ofFn payload)
  obtain ⟨Run,_,_⟩ := A.runToHalt_spec init T T (.inr .ready,b) Carry
  have WireLen : wire.length=2*denseFieldSize payload+9 := denseFieldWireLength payload
  have Fits : wire.length≤T := by omega
  have AtSpent : (A.run T init).2 src=Tape.mk₂ wire.reverse [] := by
    rw [Run]
    exact Spent
  have Boot (j : Fin (tapes k)) : initialBank₃ k s (oldAddress j)=s j := by
    have H : (oldAddress j).val<tapes k := j.isLt
    simp only [initialBank₃,dite_eq_left H]
    rfl
  have Old (j : Fin (tapeCount k)) :
      initialBank₃ k s (oldAddress (oldAddress j))=s (oldAddress j) := Boot (oldAddress j)
  let a := 3*engineSpan k
  have Virgin : ∀ l, warmResetDisposable₃ k l=true → l≠src → init.2 l=Tape.mk₁ [] := by
    intro l DL Other
    change initialBank₃ k s l=Tape.mk₁ []
    have M : l.val<a ∨ (a+16≤l.val ∧ l.val<a+20) ∨ l.val=a+22 ∨
        (a+27≤l.val ∧ l.val<a+33) := by
      simpa only [warmResetDisposable₃,decide_eq_true_eq,a] using DL
    by_cases E : l.val<a
    · let f : Fin (tapeCount k) := ⟨l.val,by
        change l.val<a+23
        omega⟩
      have Cover : Function.Surjective (canonicalAddress k) :=
        ((Fintype.bijective_iff_injective_and_card _).2
          ⟨canonicalAddress_injective k,by
            simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,tapeCount]⟩).2
      obtain ⟨port,J⟩ := Cover f
      rcases port with ⟨r,q⟩ | o
      · change engineAddress k r q=f at J
        have L : l=oldAddress (oldAddress (engineAddress k r q)) :=
          Fin.ext (congrArg Fin.val J).symm
        rw [L,Old]
        by_cases R : r=0
        · subst r
          exact Work0 q (fun Q => Other (by simpa only [src,Q] using L))
        · exact Peers r R q
      · have K : a+o.val=l.val := congrArg Fin.val J
        exact False.elim (by omega)
    · have K : l.val=a+16 ∨ l.val=a+17 ∨ l.val=a+18 ∨ l.val=a+19 ∨
          l.val=a+22 ∨ l.val=a+27 ∨ l.val=a+28 ∨ a+29≤l.val := by omega
      rcases K with V | V | V | V | V | V | V | V
      · rw [show l=oldAddress (oldAddress (dividendAddress k false)) from Fin.ext V,Old]
        exact StartA false
      · rw [show l=oldAddress (oldAddress (dividendAddress k true)) from Fin.ext V,Old]
        exact StartA true
      · rw [show l=oldAddress (oldAddress (temporaryAddress k false)) from Fin.ext V,Old]
        exact Tmp false
      · rw [show l=oldAddress (oldAddress (temporaryAddress k true)) from Fin.ext V,Old]
        exact Tmp true
      · rw [show l=oldAddress (oldAddress (wireMarksAddress k)) from Fin.ext V,Old]
        exact Mark
      · rw [show l=oldAddress (quotientAddress k false) from Fin.ext V,Boot]
        exact QTail false
      · rw [show l=oldAddress (quotientAddress k true) from Fin.ext V,Boot]
        exact QTail true
      · have NL : ¬ l.val<tapes k := by
          change ¬ l.val<a+29
          omega
        simp only [initialBank₃,dite_eq_right NL]
  have Radius : ∀ l, warmResetDisposable₃ k l=true → WarmSweepWithin T (b l) := by
    simpa only [Run] using
      (warmReset_radius_of_spentInput A (warmResetDisposable₃ k) init T src wire Fits AtSpent Virgin)
  exact mountedWarmReset₃ hk Hk s b T Carry Radius

/-- Meter any genuine live prefix of the original warm-entry machine
    starting with its existing blank meter. A later reset is not taken. -/
theorem mountedWarmEntry_meterLivePrefix₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k)) (n : Nat) :
    let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
    (∀ i < n, A.step (A.run i s)≠none) →
    let G := warmResetMachine₃ hk Hk
    let src : FixedBitMultitape.Config (WarmResetPhase₃ k hk) (tapes₃ k+1) :=
      (.inl s.1,warmResetBank s.2 (Tape.mk₁ []))
    let out := A.run n s
    G.run n src=(.inl out.1,warmResetBank out.2 (Tape.mk₂ (List.replicate n true) [])) ∧
      ∀ i < n, G.step (G.run i src)≠none := by
  intro A Live
  exact warmReset_meterPrefix A (fun q => match q with | .inr .ready => true | _ => false)
    (warmResetDisposable₃ k) s n Live


/-- Continue the original meter at its actual occupied right fence.
    Each existing live transition appends exactly one mark. -/
theorem mountedWarmEntry_meterLiveFrom₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (Phase₃ k hk ⊕ WarmCarry₃) (tapes₃ k)) (base n : Nat) :
    let A := warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe
    (∀ i < n, A.step (A.run i s)≠none) →
    let G := warmResetMachine₃ hk Hk
    let src : FixedBitMultitape.Config (WarmResetPhase₃ k hk) (tapes₃ k+1) :=
      (.inl s.1,warmResetBank s.2 (Tape.mk₂ (List.replicate base true) []))
    let out := A.run n s
    G.run n src=(.inl out.1,warmResetBank out.2 (Tape.mk₂ (List.replicate (base+n) true) [])) ∧
      ∀ i < n, G.step (G.run i src)≠none := by
  intro A Live
  exact warmReset_meterPrefixFrom A (fun q => match q with | .inr .ready => true | _ => false)
    (warmResetDisposable₃ k) s base n Live


/-- Just the bare C0 arithmetic engine. Its ordinary output and input wires
have local numbers 0 and 1 and are *not* lent or cleared here. -/
def warmDdfC0WorkDisposable₃ (k : Nat) (a : Fin (tapesR₀ k)) : Bool :=
  decide (2≤a.val ∧ a.val<engineSpan k)

/-- Static numbering of the bare C0 engine after the paid sweep. The extra
last track is the current meter; these addresses never select it. -/
def warmDdfC0WorkAddress₃ (k : Nat) (i : Fin (residentDenseTapeCount k)) :
    Fin (tapesR₀ k+1) :=
  ((ddfR0Core₃ k).address (oldAddress (oldAddress (engineAddress k 0 i.succ.succ)))).castSucc

private theorem warmDdfC0WorkAddress_value₃ (k : Nat) (i : Fin (residentDenseTapeCount k)) :
    (warmDdfC0WorkAddress₃ k i).val=i.val+2 := by
  change 0*engineSpan k+(i.val+1+1)=i.val+2
  omega

def warmDdfC0LoanPorts₃ (k : Nat) : ResidentTapeLanes (residentDenseTapeCount k) (tapesR₀ k+1) :=
  macStaticLanes (warmDdfC0WorkAddress₃ k) (by
    intro i j E
    have H := congrArg Fin.val E
    rw [warmDdfC0WorkAddress_value₃,warmDdfC0WorkAddress_value₃] at H
    exact Fin.ext (by omega))

/-- The selected positive comparison is the original comparator's
`.done true`: the trimmed nonzero test is smaller than the parked R.
The zero branch does not reach that gate and `.done false` does not clear
anything. The one ordinary meter remains at the last address. -/
def warmDdfFirstResidualLoan₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  warmResetExtend (warmDdfFirstResidualCompare₃ hk Hk)
    (fun q => match q with | .inr (.inr (.done true)) => true | _ => false)
    (warmDdfC0WorkDisposable₃ k)

private theorem warmDdfC0WorkVirgin₃ (k : Nat) (s : Fin (tapes k) → Tape Bool)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (a : Fin (tapesR₀ k)) (A : warmDdfC0WorkDisposable₃ k a=true) :
    ddfR0InitialBank₃ k s a=Tape.mk₁ [] := by
  have H : 2≤a.val ∧ a.val<engineSpan k := by
    simpa only [warmDdfC0WorkDisposable₃,decide_eq_true_eq] using A
  let i : Fin (engineSpan k) := ⟨a.val,H.2⟩
  have I : i≠1 := by
    intro E
    have K := congrArg Fin.val E
    change a.val=1 at K
    omega
  let j := oldAddress (engineAddress k 0 i)
  let l := oldAddress j
  have V : a.val=l.val := by
    change a.val=0*engineSpan k+a.val
    simp
  have B : a.val<tapes₃ k := V.symm ▸ l.isLt
  have L : (⟨a.val,B⟩ : Fin (tapes₃ k))=l := Fin.ext V
  rw [ddfR0InitialBank₃,dite_eq_left B,L]
  change initialBank₃ k s (oldAddress j)=Tape.mk₁ []
  have J : (oldAddress j).val<tapes k := j.isLt
  simp only [initialBank₃,dite_eq_left J]
  exact Work0 i I

private theorem warmDdfC0Work_disabled_above₃ (k : Nat) (a : Fin (tapesR₀ k))
    (H : engineSpan k≤a.val) : warmDdfC0WorkDisposable₃ k a=false := by
  simp only [warmDdfC0WorkDisposable₃,decide_eq_false_iff_not]
  omega

/-- Use the very first actual positive comparison from
`mountedWarmDdfFirstResidualCompare₃`. Exact physical blankness concerns
the native arithmetic inlet only; the two ordinary C0 wire tapes are
kept. The same meter counts every live row to the comparison stop, then
the first sweep row is fused at that stop. It is not a second run of
the prefix, a metering pass, or a scalar multiplication. -/
theorem mountedWarmDdfFirstResidualLoan₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : Fin (tapes k) → Tape Bool)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (t : Nat) (b : Fin (tapesR₀ k) → Tape Bool)
    (Compare : (warmDdfFirstResidualCompare₃ hk Hk).runToHalt t
        (.inl (.inl (.inl .start)),ddfR0InitialBank₃ k s)=
      some (t,(.inr (.inr (.done true)),b))) :
    let M := warmDdfFirstResidualLoan₃ hk Hk
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    ∃ final : Fin (tapesR₀ k+1) → Tape Bool,
      M.run t (.inl (.inl (.inl (.inl .start))),input)=(.inl (.inr (.inr (.done true))),
        warmResetBank b (Tape.mk₂ (List.replicate t true) [])) ∧
      M.runToHalt (t+(3*t+4)) (.inl (.inl (.inl (.inl .start))),input)=
        some (t+(3*t+4),(.inr .resetReady,final)) ∧
      (∀ i, final ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ []) ∧
      (∀ a, warmDdfC0WorkDisposable₃ k a=false → final a.castSucc=b a) ∧
      (∀ v, let a := (ddfR0Cmp₃ k).address (macComparePort true v)
        final a.castSucc=b a) ∧
      (∀ v, let a := (ddfR0Core₃ k).address (address₃ k 4 v)
        let z := (ddfR0Core₃ k).address (address₃ k 5 v)
        final a.castSucc=b a ∧ final z.castSucc=b z) ∧
      final (Fin.last (tapesR₀ k))=Tape.mk₁ [] := by
  intro M input
  let A := warmDdfFirstResidualCompare₃ hk Hk
  let D := warmDdfC0WorkDisposable₃ k
  have End := (A.runToHalt_spec _ _ _ _ Compare).1
  have Cover : ∀ a, D a=true → WarmSweepWithin (0+t) (b a) := by
    intro a H
    simpa only [End,Nat.zero_add] using warmSweepWithin_runVirgin A
      (.inl (.inl (.inl .start)),ddfR0InitialBank₃ k s) a
      (warmDdfC0WorkVirgin₃ k s Work0 a H) t
  obtain ⟨At,Done,Clear,Keep,Meter⟩ := warmReset_observedSweep A
    (fun q => match q with | .inr (.inr (.done true)) => true | _ => false)
    D (.inl (.inl (.inl .start)),ddfR0InitialBank₃ k s)
    (.inr (.inr (.done true))) b 0 t Compare rfl Cover
  refine ⟨_,?_,?_,?_,Keep,?_,?_,Meter⟩
  · simp only [Nat.zero_add] at At
    exact At
  · simp only [Nat.zero_add] at Done
    exact Done
  · intro i
    let a := (ddfR0Core₃ k).address (oldAddress (oldAddress (engineAddress k 0 i.succ.succ)))
    change (warmResetBank (warmResetCleared D b) (Tape.mk₁ [])) a.castSucc=Tape.mk₁ []
    apply Clear
    have I : i.val<residentDenseTapeCount k := i.isLt
    have E : a.val=i.val+2 := warmDdfC0WorkAddress_value₃ k i
    simp only [D,warmDdfC0WorkDisposable₃,decide_eq_true_eq,E,engineSpan]
    omega
  · intro v
    apply Keep
    apply warmDdfC0Work_disabled_above₃
    simp only [ddfR0Cmp_at₃,ite_true]
    cases v
    · change engineSpan k≤tapes₃ k+0
      simp only [tapes₃,tapes,tapeCount]
      omega
    · change engineSpan k≤tapes₃ k+1
      simp only [tapes₃,tapes,tapeCount]
      omega
  · intro v
    constructor <;> apply Keep <;> apply warmDdfC0Work_disabled_above₃
    · cases v
      · change engineSpan k≤3*engineSpan k+29
        omega
      · change engineSpan k≤3*engineSpan k+30
        omega
    · cases v
      · change engineSpan k≤3*engineSpan k+31
        omega
      · change engineSpan k≤3*engineSpan k+32
        omega

private def ddfBRWorkPair₃ (k : Nat) (x : Fin 21 × Bool) : Fin (tapesR₀ k+1) :=
  (warmDdfC0LoanPorts₃ k).address ((residentDenseNumber k).symm (.inl (.inl x.1,x.2)))

private theorem ddfBRWorkPair_low₃ (k : Nat) (x : Fin 21 × Bool) :
    (ddfBRWorkPair₃ k x).val<engineSpan k := by
  let i := (residentDenseNumber k).symm (.inl (.inl x.1,x.2))
  have I := i.isLt
  have E : (ddfBRWorkPair₃ k x).val=i.val+2 := warmDdfC0WorkAddress_value₃ k i
  rw [E]
  unfold engineSpan
  omega

private theorem ddfBRWorkPair_inj₃ (k : Nat) : Function.Injective (ddfBRWorkPair₃ k) := by
  intro x y H
  let i := (residentDenseNumber k).symm (.inl (.inl x.1,x.2))
  let j := (residentDenseNumber k).symm (.inl (.inl y.1,y.2))
  have I := (warmDdfC0LoanPorts₃ k).selected i
  have E : (warmDdfC0LoanPorts₃ k).address i=(warmDdfC0LoanPorts₃ k).address j := H
  rw [E,(warmDdfC0LoanPorts₃ k).selected j] at I
  have P := Sum.inl.inj ((residentDenseNumber k).symm.injective (Option.some.inj I.symm))
  have S := congrArg Prod.snd P
  exact Prod.ext (Sum.inl.inj (congrArg Prod.fst P)) S

private def ddfBRSourcePair₃ (k : Nat) (x : Bool × Bool) : Fin (tapesR₀ k+1) :=
  ((ddfR0Cmp₃ k).address (macComparePort x.1 x.2)).castSucc

private theorem ddfBRSourcePair_high₃ (k : Nat) (x : Bool × Bool) :
    engineSpan k≤(ddfBRSourcePair₃ k x).val := by
  rcases x with ⟨side,v⟩
  simp only [ddfBRSourcePair₃,ddfR0Cmp_at₃]
  cases side <;> cases v
  · change engineSpan k≤3*engineSpan k+29; omega
  · change engineSpan k≤3*engineSpan k+30; omega
  · change engineSpan k≤tapes₃ k+0; simp only [tapes₃,tapes,tapeCount]; omega
  · change engineSpan k≤tapes₃ k+1; simp only [tapes₃,tapes,tapeCount]; omega

private theorem ddfBRSourcePair_inj₃ (k : Nat) : Function.Injective (ddfBRSourcePair₃ k) := by
  intro x y H
  have E : (ddfR0Cmp₃ k).address (macComparePort x.1 x.2)=
      (ddfR0Cmp₃ k).address (macComparePort y.1 y.2) :=
    Fin.ext (congrArg (fun z : Fin (tapesR₀ k+1) => z.val) H)
  have I := (ddfR0Cmp₃ k).selected (macComparePort x.1 x.2)
  rw [E,(ddfR0Cmp₃ k).selected (macComparePort y.1 y.2)] at I
  exact (by decide : Function.Injective (fun q : Bool × Bool => macComparePort q.1 q.2))
    (Option.some.inj I.symm)

private def ddfBROwner₃ (k : Nat) (x : (Bool × Bool) ⊕ (Fin 21 × Bool)) :
    Fin (tapesR₀ k+1) :=
  x.elim (ddfBRSourcePair₃ k) (ddfBRWorkPair₃ k)

private theorem ddfBROwner_inj₃ (k : Nat) : Function.Injective (ddfBROwner₃ k) := by
  intro x y H
  cases x with
  | inl x =>
    cases y with
    | inl y => exact congrArg Sum.inl (ddfBRSourcePair_inj₃ k H)
    | inr y =>
      change ddfBRSourcePair₃ k x = ddfBRWorkPair₃ k y at H
      have K := ddfBRWorkPair_low₃ k y
      rw [← H] at K
      exact ((not_lt_of_ge (ddfBRSourcePair_high₃ k x)) K).elim
  | inr x =>
    cases y with
    | inl y =>
      change ddfBRWorkPair₃ k x = ddfBRSourcePair₃ k y at H
      have K := ddfBRWorkPair_low₃ k x
      rw [H] at K
      exact ((not_lt_of_ge (ddfBRSourcePair_high₃ k y)) K).elim
    | inr y => exact congrArg Sum.inr (ddfBRWorkPair_inj₃ k H)

private def ddfBRUnframeNumber : Fin 6 ≃ (Fin 3 × Bool) :=
  (finProdFinEquiv (m:=3) (n:=2)).symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

private def ddfBRLeadNumber : Fin 4 ≃ (Bool × Bool) :=
  (finProdFinEquiv (m:=2) (n:=2)).symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)

private def ddfBRUnframeRole (i : Fin 3) (v : Bool) : (Bool × Bool) ⊕ (Fin 21 × Bool) :=
  ![.inl (true,v),.inr (17,v),.inr (6,v)] i

private def ddfBRLeadRole (side v : Bool) : (Bool × Bool) ⊕ (Fin 21 × Bool) :=
  if side then .inr (18,v) else .inl (false,v)

private def ddfBRUnframePorts₃ (k : Nat) : ResidentTapeLanes 6 (tapesR₀ k+1) :=
  macStaticLanes (fun j => ddfBROwner₃ k (ddfBRUnframeRole (ddfBRUnframeNumber j).1
    (ddfBRUnframeNumber j).2))
    (by
      intro i j E
      apply ddfBRUnframeNumber.injective
      exact (by decide : Function.Injective
        (fun q : Fin 3 × Bool => ddfBRUnframeRole q.1 q.2)) (ddfBROwner_inj₃ k E))

private def ddfBRLeadPorts₃ (k : Nat) : ResidentTapeLanes 4 (tapesR₀ k+1) :=
  macStaticLanes (fun j => ddfBROwner₃ k (ddfBRLeadRole (ddfBRLeadNumber j).1 (ddfBRLeadNumber j).2))
    (by
      intro i j E
      apply ddfBRLeadNumber.injective
      exact (by decide : Function.Injective
        (fun q : Bool × Bool => ddfBRLeadRole q.1 q.2)) (ddfBROwner_inj₃ k E))

private theorem ddfBRUnframeAt₃ (k : Nat) (i : Fin 3) (v : Bool) :
    (ddfBRUnframePorts₃ k).address (seedPort i v)=ddfBROwner₃ k (ddfBRUnframeRole i v) := by
  change ddfBROwner₃ k (ddfBRUnframeRole
    (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).1
    (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).2)=_
  rw [Equiv.apply_symm_apply]

private theorem ddfBRLeadAt₃ (k : Nat) (side v : Bool) :
    (ddfBRLeadPorts₃ k).address (macComparePort side v)=ddfBROwner₃ k (ddfBRLeadRole side v) := by
  change ddfBROwner₃ k (ddfBRLeadRole
    (ddfBRLeadNumber (ddfBRLeadNumber.symm (side,v))).1
    (ddfBRLeadNumber (ddfBRLeadNumber.symm (side,v))).2)=_
  rw [Equiv.apply_symm_apply]

private theorem ddfBRPortsApart₃ (k : Nat) :
    (∀ side v, (ddfBRUnframePorts₃ k).select ((ddfBRLeadPorts₃ k).address (macComparePort side v))=none) ∧
    ∀ i v, (ddfBRLeadPorts₃ k).select ((ddfBRUnframePorts₃ k).address (seedPort i v))=none := by
  have H (i : Fin 3) (v side u : Bool) : ddfBRUnframeRole i v≠ddfBRLeadRole side u := by
    revert i v side u
    decide
  constructor
  · intro side v
    cases E : (ddfBRUnframePorts₃ k).select ((ddfBRLeadPorts₃ k).address (macComparePort side v)) with
    | none => rfl
    | some j =>
      have K := (ddfBRUnframePorts₃ k).exactSelect _ _ E
      have J : seedPort (ddfBRUnframeNumber j).1 (ddfBRUnframeNumber j).2=j :=
        ddfBRUnframeNumber.symm_apply_apply j
      rw [←J,ddfBRUnframeAt₃,ddfBRLeadAt₃] at K
      exact (H _ _ _ _ (ddfBROwner_inj₃ k K)).elim
  · intro i v
    cases E : (ddfBRLeadPorts₃ k).select ((ddfBRUnframePorts₃ k).address (seedPort i v)) with
    | none => rfl
    | some j =>
      have K := (ddfBRLeadPorts₃ k).exactSelect _ _ E
      have J : macComparePort (ddfBRLeadNumber j).1 (ddfBRLeadNumber j).2=j :=
        ddfBRLeadNumber.symm_apply_apply j
      rw [←J,ddfBRUnframeAt₃,ddfBRLeadAt₃] at K
      exact (H _ _ _ _ (ddfBROwner_inj₃ k K.symm)).elim

local macro "ddf_hgcd_origin " m:ident x:ident : term =>
  pure ⟨Lean.mkIdent ((Lean.Name.num (`_private ++ m.getId) 0) ++ x.getId)⟩

private def ddfHGCDFirstRightRole (i : Fin 3) (v : Bool) :
    (Bool × Bool) ⊕ (Fin 21 × Bool) :=
  ![.inl (false,v),.inr (18,v),.inr (0,v)] i

private def ddfHGCDFirstRightPorts₃ (k : Nat) : ResidentTapeLanes 6 (tapesR₀ k+1) :=
  macStaticLanes (fun j => ddfBROwner₃ k (ddfHGCDFirstRightRole (ddfBRUnframeNumber j).1
    (ddfBRUnframeNumber j).2))
    (by
      intro i j E
      apply ddfBRUnframeNumber.injective
      exact (by decide : Function.Injective
        (fun q : Fin 3 × Bool => ddfHGCDFirstRightRole q.1 q.2)) (ddfBROwner_inj₃ k E))

private theorem ddfHGCDFirstRightAt₃ (k : Nat) (i : Fin 3) (v : Bool) :
    (ddfHGCDFirstRightPorts₃ k).address (seedPort i v)=ddfBROwner₃ k (ddfHGCDFirstRightRole i v) := by
  change ddfBROwner₃ k (ddfHGCDFirstRightRole
    (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).1
    (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).2)=_
  rw [Equiv.apply_symm_apply]

private abbrev DdfHGCDFirstPhase :=
  DenseMACUnframePhase ⊕ ((Bool × DenseMACUnframePhase) ⊕ FlatBaseWipeLanePhase)

private def ddfHGCDFirstMark₃ (k : Nat) (v : Bool) : Fin (tapesR₀ k+1) :=
  ddfBRWorkPair₃ k (6,v)

private def ddfHGCDFirstOnMark₃ (k : Nat) (j : Fin (tapesR₀ k+1)) : Prop :=
  j=ddfHGCDFirstMark₃ k false ∨ j=ddfHGCDFirstMark₃ k true

private instance ddfHGCDFirstDecideMark₃ (k : Nat) (j : Fin (tapesR₀ k+1)) :
    Decidable (ddfHGCDFirstOnMark₃ k j) := by
  unfold ddfHGCDFirstOnMark₃
  infer_instance

private def ddfHGCDFirstHit (q r : DenseMACUnframePhase) (d : Option Dir) : Bool :=
  match q,r,d with | .back,.back,some .left => true | _,_,_ => false

private def ddfHGCDFirstFinish (q r : DenseMACUnframePhase) : Bool :=
  match q,r with | .back,.ready => true | _,_ => false

private def ddfHGCDFirstWipeRow₃ (k : Nat) (q : FlatBaseWipeLanePhase)
    (h : Fin (tapesR₀ k+1) → Bool) : FlatBaseWipeLanePhase × Row (tapesR₀ k+1) :=
  let p := fun v => ddfBRWorkPair₃ k (0,v)
  let plan := correctionWipeHeadPlan (h (p false)) q
  (plan.1,fun j =>
    let lane := if j=p false then some false else if j=p true then some true else none
    (ddf_hgcd_origin FactorizationAlgebra.MountedToomFixedSchedule
      PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction)
      (h j) (lane.bind (reciprocalHighHeadInstruction plan.2 (fun v => h (p v)))))

/-- Both source passes are the original unframer. The right backward
    pass alone prepends to the already live count, excluding its first
    separator. The first cleanup row is the original gather row. -/
private def ddfHGCDFirstRaw₃ (k : Nat) :
    FixedBitMultitape DdfHGCDFirstPhase (tapesR₀ k+1) where
  controlFinite := by
    let : Finite FlatBaseWipeLanePhase :=
      ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macCountFinite
    infer_instance
  transition q h :=
    let L := residentTapeMachine (ddfBRUnframePorts₃ k) denseMACUnframe
    let P := ddfHGCDFirstRightPorts₃ k
    let R := residentTapeMachine P denseMACUnframe
    match q with
    | .inl q =>
      match L.transition q h with
      | some (r,row) => some (.inl r,row)
      | none =>
        match q with
        | .ready => some (.inr (.inl (false,.copy)),fun j =>
            (h j,if ddfHGCDFirstOnMark₃ k j then some .left else none))
        | _ => none
    | .inr (.inl (seen,.ready)) =>
      if seen then
        let z := ddfHGCDFirstWipeRow₃ k .gather h
        some (.inr (.inr z.1),z.2)
      else none
    | .inr (.inl (seen,q)) =>
      (R.transition q h).map fun (r,row) =>
        let sep := ddfHGCDFirstHit q r (row (P.address (seedPort 2 false))).2
        let finish := ddfHGCDFirstFinish q r
        (.inr (.inl (seen || sep,r)),fun j =>
          if ddfHGCDFirstOnMark₃ k j then
            if finish then (h j,some .right)
            else if seen && sep then (true,some .left) else (h j,none)
          else row j)
    | .inr (.inr .ready) => none
    | .inr (.inr q) =>
      let z := ddfHGCDFirstWipeRow₃ k q h
      some (.inr (.inr z.1),z.2)

private def ddfHGCDFirstRightBank₃ (k : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool) :
    Fin (tapesR₀ k+1) → Tape Bool :=
  fun j => if ddfHGCDFirstOnMark₃ k j then (b j).move .left else b j

private theorem ddfHGCDFirstRightGate₃ (k : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool) :
    (ddfHGCDFirstRaw₃ k).step (.inl .ready,b) =
      some (.inr (.inl (false,.copy)),ddfHGCDFirstRightBank₃ k b) := by
  change some ((.inr (.inl (false,.copy)) : DdfHGCDFirstPhase),fun j =>
    warmResetApply ((b j).head,if ddfHGCDFirstOnMark₃ k j then some .left else none) (b j)) = _
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  by_cases J : ddfHGCDFirstOnMark₃ k j <;>
    simp only [ddfHGCDFirstRightBank₃,J,ite_true,ite_false,warmResetApply,Tape.write_self]

private theorem ddfHGCDFirstMarkOffWork₃ (k : Nat) (i : Fin 21) (H : i≠6) (v : Bool) :
    ¬ddfHGCDFirstOnMark₃ k (ddfBRWorkPair₃ k (i,v)) := by
  have E (u : Bool) : ddfBRWorkPair₃ k (i,v)≠ddfHGCDFirstMark₃ k u := by
    intro K
    exact H (congrArg (fun q : Fin 21 × Bool => q.1) (ddfBRWorkPair_inj₃ k K))
  exact fun H' => H'.elim (E false) (E true)

private theorem ddfHGCDFirstMarkOffSource₃ (k : Nat) (side v : Bool) :
    ¬ddfHGCDFirstOnMark₃ k (ddfBRSourcePair₃ k (side,v)) := by
  have E (u : Bool) : ddfBRSourcePair₃ k (side,v)≠ddfHGCDFirstMark₃ k u := by
    intro K
    have H := ddfBRWorkPair_low₃ k (6,u)
    change (ddfHGCDFirstMark₃ k u).val<engineSpan k at H
    rw [←K] at H
    exact (not_lt_of_ge (ddfBRSourcePair_high₃ k (side,v))) H
  exact fun H' => H'.elim (E false) (E true)

open PrimeFieldFactorization in
/-- Reach the real right COPY after the old paid left unframe and one
    moving successor row. The original source returns to its literal
    suffix head, including any earlier packed history. -/
private theorem mountedDdfHGCDFirstRightStartAt₃ {k p : Nat} [Fact p.Prime]
    (bank : Fin (tapesR₀ k+1) → Tape Bool) (pre : List PackedCell) (rs : List (ZMod p))
    (Blank : ∀ i, bank ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ [])
    (R : ∀ v, bank (ddfBRSourcePair₃ k (true,v))=macPackedTape
      ⟨pre,PublicFactorInputCodec.paddedCoefficients rs⟩ v) :
    let W := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      j≤2*(rs.length*(W+1)+1)+1 ∧
      (ddfHGCDFirstRaw₃ k).run j (.inl .copy,bank)=(.inr (.inl (false,.copy)),out) ∧
      (∀ v, out (ddfBRWorkPair₃ k (17,v))=seedPlace
        ⟨[],rs.flatMap (fun x => canonicalBits W x.val)⟩ v) ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=
        (seedPlace ⟨[],List.replicate rs.length true⟩ v).move .left) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=bank (ddfBRSourcePair₃ k (true,v))) ∧
      ∀ a, (ddfBRUnframePorts₃ k).select a=none → ¬ddfHGCDFirstOnMark₃ k a → out a=bank a := by
  intro W
  let P := ddfBRUnframePorts₃ k
  let A := residentTapeMachine P denseMACUnframe
  let M := ddfHGCDFirstRaw₃ k
  let n := 2*(rs.length*(W+1)+1)
  let z := A.run n (.copy,bank)
  let out := ddfHGCDFirstRightBank₃ k z.2
  have H (v : Bool) : bank (P.address (seedPort 0 v)) =
      macPackedTape ⟨pre,PublicFactorInputCodec.paddedCoefficients rs⟩ v := by
    rw [ddfBRUnframeAt₃]
    exact R v
  have B (i : Fin 3) (I : i≠0) (v : Bool) :
      bank (P.address (seedPort i v))=seedPlace ⟨[],[]⟩ v := by
    rw [ddfBRUnframeAt₃]
    fin_cases i
    · exact (I rfl).elim
    · exact Blank _
    · exact Blank _
  obtain ⟨Tag,Stop,Owner,Raw,Count,Frame⟩ := mountedDenseMACUnframe P bank pre rs H B
  have E (u v : FixedBitMultitape.Config DenseMACUnframePhase (tapesR₀ k+1))
      (S : A.step u=some v) : M.advance (.inl u.1,u.2)=(.inl v.1,v.2) := by
    exact (ddf_hgcd_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macMonicEmbedStep) A M Sum.inl
      (by
        intro q h r row Step
        simp only [A,P,M,ddfHGCDFirstRaw₃,Step]) u v S
  have Gate : M.advance (.inl z.1,z.2)=(.inr (.inl (false,.copy)),out) := by
    change z.1=.ready at Tag
    rw [Tag]
    change ((ddfHGCDFirstRaw₃ k).step (.inl .ready,z.2)).getD _=_
    rw [ddfHGCDFirstRightGate₃]
    rfl
  obtain ⟨j,J,Run⟩ := (ddf_hgcd_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.foldRouteRun) A M Sum.inl E
      (.copy,bank) n z rfl Stop (.inr (.inl (false,.copy)),out) Gate
  refine ⟨j,out,J,Run,?_,?_,?_,?_⟩
  · intro v
    have H := Raw v
    rw [ddfBRUnframeAt₃] at H
    simp only [out,ddfHGCDFirstRightBank₃,
      ddfHGCDFirstMarkOffWork₃ k 17 (by decide) v,ite_false]
    exact H
  · intro v
    have H := Count v
    rw [ddfBRUnframeAt₃] at H
    have I : ddfHGCDFirstOnMark₃ k (ddfHGCDFirstMark₃ k v) := by
      cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    simp only [out,ddfHGCDFirstRightBank₃,I,ite_true]
    exact congrArg (fun t : Tape Bool => t.move .left) H
  · intro v
    have H := Owner v
    rw [ddfBRUnframeAt₃] at H
    simp only [out,ddfHGCDFirstRightBank₃,ddfHGCDFirstMarkOffSource₃ k true v,ite_false]
    exact H
  · intro a A' M'
    simpa only [out,ddfHGCDFirstRightBank₃,M',ite_false] using Frame a A'

open PrimeFieldFactorization in
private theorem mountedDdfHGCDFirstRightStart₃ {k p : Nat} [Fact p.Prime]
    (bank : Fin (tapesR₀ k+1) → Tape Bool) (rs : List (ZMod p))
    (Blank : ∀ i, bank ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ [])
    (R : ∀ v, bank (ddfBRSourcePair₃ k (true,v))=macPackedTape
      ⟨[],PublicFactorInputCodec.paddedCoefficients rs⟩ v) :
    let W := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      j≤2*(rs.length*(W+1)+1)+1 ∧
      (ddfHGCDFirstRaw₃ k).run j (.inl .copy,bank)=(.inr (.inl (false,.copy)),out) ∧
      (∀ v, out (ddfBRWorkPair₃ k (17,v))=seedPlace
        ⟨[],rs.flatMap (fun x => canonicalBits W x.val)⟩ v) ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=
        (seedPlace ⟨[],List.replicate rs.length true⟩ v).move .left) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=bank (ddfBRSourcePair₃ k (true,v))) ∧
      ∀ a, (ddfBRUnframePorts₃ k).select a=none → ¬ddfHGCDFirstOnMark₃ k a → out a=bank a :=
  mountedDdfHGCDFirstRightStartAt₃ bank [] rs Blank R


private theorem ddfHGCDFirstSelectOffMark₃ (k : Nat) (v : Bool) :
    (ddfHGCDFirstRightPorts₃ k).select (ddfHGCDFirstMark₃ k v)=none := by
  let P := ddfHGCDFirstRightPorts₃ k
  change P.select (ddfHGCDFirstMark₃ k v)=none
  cases E : P.select (ddfHGCDFirstMark₃ k v) with
  | none => rfl
  | some j =>
    have H := P.exactSelect _ _ E
    let u := ddfBRUnframeNumber j
    have Hport : seedPort u.1 u.2=j := ddfBRUnframeNumber.symm_apply_apply j
    rw [←Hport] at H
    change (ddfHGCDFirstRightPorts₃ k).address (seedPort u.1 u.2)=_ at H
    rw [ddfHGCDFirstRightAt₃] at H
    change ddfBROwner₃ k (ddfHGCDFirstRightRole u.1 u.2)=ddfBROwner₃ k (.inr (6,v)) at H
    have Apart (i : Fin 3) (a b : Bool) :
        ddfHGCDFirstRightRole i a≠.inr (6,b) := by
      revert i a b
      decide
    exact (Apart u.1 u.2 v (ddfBROwner_inj₃ k H)).elim

private theorem ddfHGCDFirstMarkOffRight₃ (k : Nat) (j : Fin 6) :
    ¬ddfHGCDFirstOnMark₃ k ((ddfHGCDFirstRightPorts₃ k).address j) := by
  have H (v : Bool) : (ddfHGCDFirstRightPorts₃ k).address j≠ddfHGCDFirstMark₃ k v := by
    intro E
    have S := (ddfHGCDFirstRightPorts₃ k).selected j
    rw [E,ddfHGCDFirstSelectOffMark₃] at S
    cases S
  exact fun E => E.elim (H false) (H true)

/-- One actual right-unframer row in the upper controller. The six old
    projected tapes execute exactly the old row; the extra pair follows
    only the count-bearing rows and the real final turn. -/
private theorem ddfHGCDFirstRight_commute₃ (k : Nat)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (seen : Bool)
    (q r : DenseMACUnframePhase) (a : Row 6)
    (LiveQ : q≠.ready)
    (E : denseMACUnframe.transition q
      (fun i => (b ((ddfHGCDFirstRightPorts₃ k).address i)).head)=some (r,a)) :
    let P := ddfHGCDFirstRightPorts₃ k
    let hit := ddfHGCDFirstHit q r (a (seedPort 2 false)).2
    let finish := ddfHGCDFirstFinish q r
    ∃ out : Fin (tapesR₀ k+1) → Tape Bool,
      (ddfHGCDFirstRaw₃ k).step (.inr (.inl (seen,q)),b)=
        some (.inr (.inl (seen || hit,r)),out) ∧
      residentTapeView P (r,out)=denseMACUnframe.advance (residentTapeView P (q,b)) ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=
        if finish then (b (ddfHGCDFirstMark₃ k v)).move .right
        else if seen && hit then ((b (ddfHGCDFirstMark₃ k v)).write true).move .left
        else b (ddfHGCDFirstMark₃ k v)) ∧
      ∀ j, P.select j=none → ¬ddfHGCDFirstOnMark₃ k j → out j=b j := by
  intro P hit finish
  let h := fun j : Fin (tapesR₀ k+1) => (b j).head
  let a₀ : Row (tapesR₀ k+1) := fun j =>
    match P.select j with | some i => a i | none => (h j,none)
  let a₁ : Row (tapesR₀ k+1) := fun j =>
    if ddfHGCDFirstOnMark₃ k j then
      if finish then (h j,some .right)
      else if seen && hit then (true,some .left) else (h j,none)
    else a₀ j
  let out := fun j => warmResetApply (a₁ j) (b j)
  have On (i : Fin 6) : a₀ (P.address i)=a i := by
    simp only [a₀,P.selected]
  have EL : denseMACUnframe.transition q (fun i => (b (P.address i)).head)=some (r,a) := E
  have Low : (residentTapeMachine P denseMACUnframe).transition q h=some (r,a₀) := by
    change (denseMACUnframe.transition q
      (fun i => (b (P.address i)).head)).map _=_
    simp only [EL,Option.map_some]
    refine congrArg (fun row : Row (tapesR₀ k+1) => some (r,row)) (funext fun j => ?_)
    unfold a₀
    cases P.select j <;> rfl
  have High : (ddfHGCDFirstRaw₃ k).transition (.inr (.inl (seen,q))) h=
      some (.inr (.inl (seen || hit,r)),a₁) := by
    cases q with
    | ready => exact (LiveQ rfl).elim
    | copy =>
      change ((residentTapeMachine P denseMACUnframe).transition .copy h).map _=_
      rw [Low]; rfl
    | back =>
      change ((residentTapeMachine P denseMACUnframe).transition .back h).map _=_
      have A : a₀ ((ddfHGCDFirstRightPorts₃ k).address (seedPort 2 false))=a (seedPort 2 false) := On _
      simp only [Low,Option.map_some,A,a₁,hit,finish]
  refine ⟨out,?_,?_,?_,?_⟩
  · change ((ddfHGCDFirstRaw₃ k).transition (.inr (.inl (seen,q))) h).map _=_
    rw [High]; rfl
  · have H (i : Fin 6) : a₁ (P.address i)=a i := by
      have K : ¬ddfHGCDFirstOnMark₃ k (P.address i) := ddfHGCDFirstMarkOffRight₃ k i
      simpa only [a₁,K,ite_false] using On i
    have Step : denseMACUnframe.step (q,fun i => b (P.address i))=
        some (r,fun i => warmResetApply (a i) (b (P.address i))) := by
      change (denseMACUnframe.transition q (fun i => (b (P.address i)).head)).map _=_
      rw [EL]; rfl
    change (r,fun i => out (P.address i))=
      (denseMACUnframe.step (q,fun i => b (P.address i))).getD _
    rw [Step]
    refine Prod.ext rfl (funext fun i => ?_)
    change warmResetApply (a₁ (P.address i)) (b (P.address i))=_
    simp only [H i,Option.getD_some]
  · intro v
    have J : ddfHGCDFirstOnMark₃ k (ddfHGCDFirstMark₃ k v) := by
      cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    by_cases F : finish
    · simp [out,a₁,J,F,warmResetApply,h]
    · by_cases C : seen && hit
      · simp [out,a₁,J,F,C,warmResetApply]
      · simp [out,a₁,J,F,C,warmResetApply,h]
  · intro j J M
    simp only [out,a₁,M,ite_false,a₀,J,warmResetApply,h,Tape.write_self]

private theorem ddfHGCDFirstMarkPrepend (bits : List Bool) (v : Bool) :
    (((seedPlace ⟨[],bits⟩ v).move .left).write true).move .left =
      (seedPlace ⟨[],true::bits⟩ v).move .left := by
  have Code : wordBitCode true v=true := by cases v <;> rfl
  have H : ((seedPlace ⟨[],bits⟩ v).move .left).write true =
      seedPlace ⟨[],true::bits⟩ v := by
    simp only [(ddf_hgcd_origin CSLibReciprocalSeedTransfer
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedPlace_mk),Tape.mk₂,List.map_nil,
      List.map_cons,Code,Tape.move_left_mk',ListBlank.tail_mk,List.tail_nil,
      ListBlank.head_mk,List.headI_nil,Tape.write_mk',ListBlank.cons_mk]
    rfl
  exact congrArg (fun t : Tape Bool => t.move .left) H

private abbrev ddfHGCDFirstOldRow :=
  ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeRow

/-- A separator is detected by the old live backward row, not by a
    Boolean data digit or a charged reread. The first such row only
    sets the latch; later such rows prepend one real count cell. -/
private theorem ddfHGCDFirstRight_sep₃ (k : Nat)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (seen : Bool) (bits : List Bool)
    (S : macPackedRead (fun v =>
      (b ((ddfHGCDFirstRightPorts₃ k).address (seedPort 0 v))).head)=some .sep)
    (C : (b ((ddfHGCDFirstRightPorts₃ k).address (seedPort 2 false))).head=true)
    (On : ∀ v, b (ddfHGCDFirstMark₃ k v)=(seedPlace ⟨[],bits⟩ v).move .left) :
    let P := ddfHGCDFirstRightPorts₃ k
    ∃ out : Fin (tapesR₀ k+1) → Tape Bool,
      (ddfHGCDFirstRaw₃ k).step (.inr (.inl (seen,.back)),b)=some (.inr (.inl (true,.back)),out) ∧
      residentTapeView P (.back,out)=denseMACUnframe.advance (residentTapeView P (.back,b)) ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=
        (seedPlace ⟨[],if seen then true::bits else bits⟩ v).move .left) ∧
      ∀ j, P.select j=none → ¬ddfHGCDFirstOnMark₃ k j → out j=b j := by
  intro P
  let h := fun j : Fin 6 => (b (P.address j)).head
  let a := ddfHGCDFirstOldRow h (some .left) none (some .left) none none
  have E : denseMACUnframe.transition .back h=some (.back,a) := by
    change macPackedRead (fun v => h (seedPort 0 v))=some .sep at S
    change h (seedPort 2 false)=true at C
    cases L : h (seedPort 1 false) <;> simp [denseMACUnframe,a,S,C,L]
  have L : (a (seedPort 2 false)).2=some .left := rfl
  obtain ⟨out,Run,Old,Mark,Keep⟩ :=
    ddfHGCDFirstRight_commute₃ k b seen .back .back a (by decide) E
  refine ⟨out,?_,Old,?_,Keep⟩
  · cases seen <;> simpa [ddfHGCDFirstHit,L] using Run
  · intro v
    have H := Mark v
    cases seen with
    | false => simpa [ddfHGCDFirstHit,ddfHGCDFirstFinish,L,On v] using H
    | true => simpa [ddfHGCDFirstHit,ddfHGCDFirstFinish,L,On v,ddfHGCDFirstMarkPrepend] using H

/-- The original return row with both scratch probes empty restores
    count6’s left fence simultaneously. It is not a top-level halt. -/
private theorem ddfHGCDFirstRight_turn₃ (k : Nat)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (bits : List Bool)
    (R : (b ((ddfHGCDFirstRightPorts₃ k).address (seedPort 1 false))).head=false)
    (C : (b ((ddfHGCDFirstRightPorts₃ k).address (seedPort 2 false))).head=false)
    (On : ∀ v, b (ddfHGCDFirstMark₃ k v)=(seedPlace ⟨[],bits⟩ v).move .left) :
    let P := ddfHGCDFirstRightPorts₃ k
    ∃ out : Fin (tapesR₀ k+1) → Tape Bool,
      (ddfHGCDFirstRaw₃ k).step (.inr (.inl (true,.back)),b)=some (.inr (.inl (true,.ready)),out) ∧
      residentTapeView P (.ready,out)=denseMACUnframe.advance (residentTapeView P (.back,b)) ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=seedPlace ⟨[],bits⟩ v) ∧
      ∀ j, P.select j=none → ¬ddfHGCDFirstOnMark₃ k j → out j=b j := by
  intro P
  let h := fun j : Fin 6 => (b (P.address j)).head
  let a := ddfHGCDFirstOldRow h (some .right) (some .right) (some .right) none none
  have E : denseMACUnframe.transition .back h=some (.ready,a) := by
    change h (seedPort 1 false)=false at R
    change h (seedPort 2 false)=false at C
    simp [denseMACUnframe,a,R,C]
  obtain ⟨out,Run,Old,Mark,Keep⟩ :=
    ddfHGCDFirstRight_commute₃ k b true .back .ready a (by decide) E
  refine ⟨out,by simpa using Run,Old,?_,Keep⟩
  intro v
  simpa [ddfHGCDFirstFinish,On v] using Mark v


private abbrev ddfHGCDFirstImage :=
  ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeImg

private abbrev ddfHGCDFirstRawCells :=
  ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macRawCells

private abbrev ddfHGCDFirstMarkCells :=
  ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macRecordCells

private abbrev ddfHGCDFirstRead :=
  ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeRead

private abbrev ddfHGCDFirstOcc :=
  ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeOcc

private abbrev ddfHGCDFirstOldBack :=
  ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeBack

private abbrev ddfHGCDFirstOldDone :=
  ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeDone

/-- The actual right backward pass. The literal preceding packed history
    stays in place. Count6 gains all encountered separator marks except
    the first one if it was not already seen. The final row restores the
    two stream fences and the joined count. This is a live cut, not halt. -/
private theorem ddfHGCDFirstRight_backs₃ (k : Nat) (e l : List PackedCell) :
    ∀ (t : List PackedCell) (rp cp bits : List Bool) (seen : Bool)
      (b : Fin (tapesR₀ k+1) → Tape Bool),
    let P := ddfHGCDFirstRightPorts₃ k
    (seen=true ∨ ddfHGCDFirstMarkCells l≠[]) →
    residentTapeView P (.back,b)=ddfHGCDFirstImage .back true ⟨l++e,t⟩
      ⟨ddfHGCDFirstRawCells l,rp⟩ ⟨ddfHGCDFirstMarkCells l,cp⟩ →
    (∀ v, b (ddfHGCDFirstMark₃ k v)=(seedPlace ⟨[],bits⟩ v).move .left) →
    ∃ out : Fin (tapesR₀ k+1) → Tape Bool,
      warmSweepLive (ddfHGCDFirstRaw₃ k) (l.length+1)
        (.inr (.inl (seen,.back)),b) (.inr (.inl (true,.ready)),out) ∧
      residentTapeView P (.ready,out)=ddfHGCDFirstImage .ready false ⟨e,l.reverse++t⟩
        ⟨[],(ddfHGCDFirstRawCells l).reverse++rp⟩
        ⟨[],(ddfHGCDFirstMarkCells l).reverse++cp⟩ ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=seedPlace
        ⟨[],((ddfHGCDFirstMarkCells l).drop (if seen then 0 else 1)).reverse++bits⟩ v) ∧
      ∀ j, P.select j=none → ¬ddfHGCDFirstOnMark₃ k j → out j=b j := by
  let M := ddfHGCDFirstRaw₃ k
  have One {u v : FixedBitMultitape.Config DdfHGCDFirstPhase (tapesR₀ k+1)}
      (H : M.step u=some v) : warmSweepLive M 1 u v := by
    refine ⟨?_,?_⟩
    · change (M.step u).getD u=v
      rw [H]
      rfl
    · intro i I
      have E : i=0 := by omega
      subst i
      change M.step u≠none
      rw [H]
      exact Option.some_ne_none _
  induction l with
  | nil =>
    intro t rp cp bits seen b P Hit View On
    have Hit' : seen=true := by
      rcases Hit with F | F
      · exact F
      · exact (F rfl).elim
    subst seen
    change residentTapeView P (.back,b)=ddfHGCDFirstImage .back true
      ⟨e,t⟩ ⟨[],rp⟩ ⟨[],cp⟩ at View
    have R : (b (P.address (seedPort 1 false))).head=false := by
      exact (congrArg (fun z : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
        (z.2 (seedPort 1 false)).head) View).trans
          (ddfHGCDFirstOcc .back ⟨e,t⟩ ⟨[],rp⟩ ⟨[],cp⟩ false)
    have C : (b (P.address (seedPort 2 false))).head=false := by
      exact (congrArg (fun z : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
        (z.2 (seedPort 2 false)).head) View).trans
          (ddfHGCDFirstOcc .back ⟨e,t⟩ ⟨[],rp⟩ ⟨[],cp⟩ true)
    obtain ⟨out,Row,Old,Mark,Keep⟩ := ddfHGCDFirstRight_turn₃ k b bits R C On
    have O := (Old.trans (congrArg denseMACUnframe.advance View)).trans
      (ddfHGCDFirstOldDone ⟨e,t⟩ rp cp)
    exact ⟨out,One Row,O,Mark,Keep⟩
  | cons x l ih =>
    intro t rp cp bits seen b P Hit View On
    cases x with
    | data d =>
      change residentTapeView P (.back,b)=ddfHGCDFirstImage .back true
        ⟨.data d::(l++e),t⟩ ⟨d::ddfHGCDFirstRawCells l,rp⟩ ⟨ddfHGCDFirstMarkCells l,cp⟩ at View
      let h := fun j : Fin 6 => (b (P.address j)).head
      let a := ddfHGCDFirstOldRow h (some .left) (some .left) none none none
      have Read : macPackedRead (fun v => h (seedPort 0 v))=some (.data d) := by
        exact (congrArg (fun z : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
          macPackedRead (fun v => (z.2 (seedPort 0 v)).head)) View).trans
            (ddfHGCDFirstRead .back true ⟨.data d::(l++e),t⟩
              ⟨d::ddfHGCDFirstRawCells l,rp⟩ ⟨ddfHGCDFirstMarkCells l,cp⟩)
      have R : h (seedPort 1 false)=true := by
        exact (congrArg (fun z : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
          (z.2 (seedPort 1 false)).head) View).trans
            (ddfHGCDFirstOcc .back ⟨.data d::(l++e),t⟩
              ⟨d::ddfHGCDFirstRawCells l,rp⟩ ⟨ddfHGCDFirstMarkCells l,cp⟩ false)
      have E : denseMACUnframe.transition .back h=some (.back,a) := by
        simp [denseMACUnframe,a,Read,R]
      have L : (a (seedPort 2 false)).2=none := rfl
      obtain ⟨mid,A,D,C,K⟩ := ddfHGCDFirstRight_commute₃ k b seen .back .back a (by decide) E
      have Row : M.step (.inr (.inl (seen,.back)),b)=some (.inr (.inl (seen,.back)),mid) := by
        simpa [ddfHGCDFirstHit,L] using A
      have Mid : residentTapeView P (.back,mid)=ddfHGCDFirstImage .back true
          ⟨l++e,.data d::t⟩ ⟨ddfHGCDFirstRawCells l,d::rp⟩ ⟨ddfHGCDFirstMarkCells l,cp⟩ :=
        (D.trans (congrArg denseMACUnframe.advance View)).trans
          (ddfHGCDFirstOldBack (.data d) (l++e) t
            (ddfHGCDFirstRawCells l) (ddfHGCDFirstMarkCells l) rp cp)
      have Mark (v : Bool) : mid (ddfHGCDFirstMark₃ k v)=(seedPlace ⟨[],bits⟩ v).move .left := by
        simpa [ddfHGCDFirstHit,ddfHGCDFirstFinish,L,On v] using C v
      obtain ⟨out,Next,Old,Count,Keep⟩ := ih (.data d::t) (d::rp) cp bits seen mid Hit Mid Mark
      have Run := warmSweep_join M (One Row) Next
      have Time : 1+(l.length+1)=(.data d::l : List PackedCell).length+1 := by
        simp only [List.length_cons]
        omega
      refine ⟨out,Time ▸ Run,?_,Count,fun j J H => (Keep j J H).trans (K j J H)⟩
      change residentTapeView P (.ready,out)=ddfHGCDFirstImage .ready false
        ⟨e,(PackedCell.data d::l).reverse++t⟩
        ⟨[],(d::ddfHGCDFirstRawCells l).reverse++rp⟩
        ⟨[],(ddfHGCDFirstMarkCells l).reverse++cp⟩
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using Old
    | sep =>
      change residentTapeView P (.back,b)=ddfHGCDFirstImage .back true
        ⟨.sep::(l++e),t⟩ ⟨ddfHGCDFirstRawCells l,rp⟩ ⟨true::ddfHGCDFirstMarkCells l,cp⟩ at View
      have Read : macPackedRead (fun v => (b (P.address (seedPort 0 v))).head)=some .sep := by
        exact (congrArg (fun z : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
          macPackedRead (fun v => (z.2 (seedPort 0 v)).head)) View).trans
            (ddfHGCDFirstRead .back true ⟨.sep::(l++e),t⟩
              ⟨ddfHGCDFirstRawCells l,rp⟩ ⟨true::ddfHGCDFirstMarkCells l,cp⟩)
      have C : (b (P.address (seedPort 2 false))).head=true := by
        exact (congrArg (fun z : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
          (z.2 (seedPort 2 false)).head) View).trans
            (ddfHGCDFirstOcc .back ⟨.sep::(l++e),t⟩
              ⟨ddfHGCDFirstRawCells l,rp⟩ ⟨true::ddfHGCDFirstMarkCells l,cp⟩ true)
      obtain ⟨mid,Row,D,Mark,K⟩ := ddfHGCDFirstRight_sep₃ k b seen bits Read C On
      have Mid : residentTapeView P (.back,mid)=ddfHGCDFirstImage .back true
          ⟨l++e,.sep::t⟩ ⟨ddfHGCDFirstRawCells l,rp⟩ ⟨ddfHGCDFirstMarkCells l,true::cp⟩ :=
        (D.trans (congrArg denseMACUnframe.advance View)).trans
          (ddfHGCDFirstOldBack .sep (l++e) t
            (ddfHGCDFirstRawCells l) (ddfHGCDFirstMarkCells l) rp cp)
      obtain ⟨out,Next,Old,Count,Keep⟩ :=
        ih (.sep::t) rp (true::cp) (if seen then true::bits else bits) true mid (Or.inl rfl) Mid Mark
      have Run := warmSweep_join M (One Row) Next
      have Time : 1+(l.length+1)=(.sep::l : List PackedCell).length+1 := by
        simp only [List.length_cons]
        omega
      refine ⟨out,Time ▸ Run,?_,?_,fun j J H => (Keep j J H).trans (K j J H)⟩
      · change residentTapeView P (.ready,out)=ddfHGCDFirstImage .ready false
          ⟨e,(PackedCell.sep::l).reverse++t⟩
          ⟨[],(ddfHGCDFirstRawCells l).reverse++rp⟩
          ⟨[],(true::ddfHGCDFirstMarkCells l).reverse++cp⟩
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using Old
      · intro v
        change out (ddfHGCDFirstMark₃ k v)=seedPlace
          ⟨[],((true::ddfHGCDFirstMarkCells l).drop (if seen then 0 else 1)).reverse++bits⟩ v
        cases seen with
        | false => exact Count v
        | true => simpa [List.reverse_cons,List.append_assoc] using Count v


private abbrev ddfHGCDFirstOldCopies :=
  ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeCopies

private abbrev ddfHGCDFirstOldCopyTurn :=
  ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeTurn

private theorem ddfHGCDFirstCopyHasRow (h : Fin 6 → Bool) :
    ∃ (q : DenseMACUnframePhase) (a : Row 6),
      denseMACUnframe.transition .copy h=some (q,a) := by
  cases E : macPackedRead (fun v => h (seedPort 0 v)) with
  | none =>
    exact ⟨.back,ddfHGCDFirstOldRow h (some .left) (some .left) (some .left) none none,
      by simp only [denseMACUnframe,E]⟩
  | some c =>
    cases c with
    | data x =>
      exact ⟨.copy,ddfHGCDFirstOldRow h (some .right) (some .right) none (some x) none,
        by simp only [denseMACUnframe,E]⟩
    | sep =>
      exact ⟨.copy,ddfHGCDFirstOldRow h (some .right) none (some .right) none (some true),
        by simp only [denseMACUnframe,E]⟩

private theorem ddfHGCDFirstNoCopyRow (q : DenseMACUnframePhase) (h : Fin 6 → Bool)
    (Q : q≠.copy) (a : Row 6) : denseMACUnframe.transition q h≠some (.copy,a) := by
  intro E
  cases q with
  | copy => exact Q rfl
  | ready => cases E
  | back =>
    cases R : h (seedPort 1 false) <;> cases C : h (seedPort 2 false)
    all_goals
      cases S : macPackedRead (fun v => h (seedPort 0 v)) with
      | none => simp [denseMACUnframe, *] at E
      | some x => cases x <;> simp [denseMACUnframe, *] at E

/-- Neither the right return nor the stop can return to copy. Thus the
    old exact prefix ending in copy never left copy. No new scan of cells. -/
private theorem ddfHGCDFirstRunNoCopy (i : Nat)
    (u : FixedBitMultitape.Config DenseMACUnframePhase 6) (U : u.1≠.copy) :
    (denseMACUnframe.run i u).1≠.copy := by
  induction i generalizing u with
  | zero => exact U
  | succ i ih =>
    change (denseMACUnframe.run i (denseMACUnframe.advance u)).1≠.copy
    apply ih
    rcases u with ⟨q,b⟩
    cases E : denseMACUnframe.transition q (fun j => (b j).head) with
    | none => simpa only [FixedBitMultitape.advance,FixedBitMultitape.step,Prod.fst,Prod.snd,
        E,Option.map_none,Option.getD_none] using U
    | some z =>
      rcases z with ⟨r,a⟩
      simp only [FixedBitMultitape.advance,FixedBitMultitape.step,E,Option.map_some,Option.getD_some]
      intro V
      subst r
      exact ddfHGCDFirstNoCopyRow q _ U a E

private theorem ddfHGCDFirstOne₃ (k : Nat)
    {s u : FixedBitMultitape.Config DdfHGCDFirstPhase (tapesR₀ k+1)}
    (H : (ddfHGCDFirstRaw₃ k).step s=some u) :
    warmSweepLive (ddfHGCDFirstRaw₃ k) 1 s u := by
  refine ⟨?_,?_⟩
  · change ((ddfHGCDFirstRaw₃ k).step s).getD s=u
    rw [H]
    rfl
  · intro j J
    have E : j=0 := by omega
    subst j
    change (ddfHGCDFirstRaw₃ k).step s≠none
    rw [H]
    exact Option.some_ne_none _

/-- Transport the old live copy prefix rather than repeating the old
    packed-list copy proof. The pair6 mirror is stationary throughout. -/
private theorem ddfHGCDFirstRight_copyPrefix₃ (k i : Nat)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (seen : Bool) :
    let P := ddfHGCDFirstRightPorts₃ k
    (denseMACUnframe.run i (residentTapeView P (.copy,b))).1=.copy →
    ∃ out : Fin (tapesR₀ k+1) → Tape Bool,
      warmSweepLive (ddfHGCDFirstRaw₃ k) i
        (.inr (.inl (seen,.copy)),b) (.inr (.inl (seen,.copy)),out) ∧
      residentTapeView P (.copy,out)=denseMACUnframe.run i (residentTapeView P (.copy,b)) ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=b (ddfHGCDFirstMark₃ k v)) ∧
      ∀ j, P.select j=none → ¬ddfHGCDFirstOnMark₃ k j → out j=b j := by
  intro P Tag
  induction i generalizing b with
  | zero =>
    exact ⟨b,⟨rfl,fun _ H => (Nat.not_lt_zero _ H).elim⟩,rfl,fun _ => rfl,fun _ _ _ => rfl⟩
  | succ i ih =>
    obtain ⟨r,a,E⟩ := ddfHGCDFirstCopyHasRow (fun j => (b (P.address j)).head)
    obtain ⟨mid,A,D,C,K⟩ := ddfHGCDFirstRight_commute₃ k b seen .copy r a (by decide) E
    have T : (denseMACUnframe.run i (residentTapeView P (r,mid))).1=.copy := by
      rw [D]
      exact Tag
    have R : r=.copy := by
      by_contra Bad
      exact ddfHGCDFirstRunNoCopy i (residentTapeView P (r,mid)) Bad T
    subst r
    have Row : (ddfHGCDFirstRaw₃ k).step (.inr (.inl (seen,.copy)),b)=
        some (.inr (.inl (seen,.copy)),mid) := by
      simpa only [ddfHGCDFirstHit,Bool.or_false] using A
    obtain ⟨out,Next,View,Count,Keep⟩ := ih mid T
    have Live := warmSweep_join (ddfHGCDFirstRaw₃ k) (ddfHGCDFirstOne₃ k Row) Next
    refine ⟨out,?_,View.trans (congrArg (denseMACUnframe.run i) D),?_,?_⟩
    · simpa only [Nat.one_add] using Live
    · intro v
      exact (Count v).trans (by simpa [ddfHGCDFirstHit,ddfHGCDFirstFinish] using C v)
    · intro j J H
      exact (Keep j J H).trans (K j J H)

/-- The original occupied right packet advances through the old copy
    prefix and one real right-blank turn. The result is the literal
    backward image for ddfHGCDFirstRight_backs₃, not a phase-only claim. -/
private theorem ddfHGCDFirstRight_copyBack₃ (k : Nat)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (e t : List PackedCell)
    (On : residentTapeView (ddfHGCDFirstRightPorts₃ k) (.copy,b)=
      ddfHGCDFirstImage .copy false ⟨e,t⟩ ⟨[],[]⟩ ⟨[],[]⟩) :
    let P := ddfHGCDFirstRightPorts₃ k
    ∃ out : Fin (tapesR₀ k+1) → Tape Bool,
      warmSweepLive (ddfHGCDFirstRaw₃ k) (t.length+1)
        (.inr (.inl (false,.copy)),b) (.inr (.inl (false,.back)),out) ∧
      residentTapeView P (.back,out)=ddfHGCDFirstImage .back true ⟨t.reverse++e,[]⟩
        ⟨(ddfHGCDFirstRawCells t).reverse,[]⟩ ⟨(ddfHGCDFirstMarkCells t).reverse,[]⟩ ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=b (ddfHGCDFirstMark₃ k v)) ∧
      ∀ j, P.select j=none → ¬ddfHGCDFirstOnMark₃ k j → out j=b j := by
  intro P
  let z := ddfHGCDFirstImage .copy false ⟨t.reverse++e,[]⟩
    ⟨(ddfHGCDFirstRawCells t).reverse,[]⟩ ⟨(ddfHGCDFirstMarkCells t).reverse,[]⟩
  have Copied : denseMACUnframe.run t.length (residentTapeView P (.copy,b))=z := by
    rw [On]
    simpa only [z,List.append_nil] using ddfHGCDFirstOldCopies t e [] []
  obtain ⟨mid,Run,Old,Count,Keep⟩ := ddfHGCDFirstRight_copyPrefix₃ k t.length b false
    (congrArg Prod.fst Copied)
  have View : residentTapeView P (.copy,mid)=z := Old.trans Copied
  let h := fun j : Fin 6 => (mid (P.address j)).head
  let a := ddfHGCDFirstOldRow h (some .left) (some .left) (some .left) none none
  have Read : macPackedRead (fun v => h (seedPort 0 v))=none := by
    exact (congrArg (fun u : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
      macPackedRead (fun v => (u.2 (seedPort 0 v)).head)) View).trans
        (ddfHGCDFirstRead .copy false ⟨t.reverse++e,[]⟩
          ⟨(ddfHGCDFirstRawCells t).reverse,[]⟩ ⟨(ddfHGCDFirstMarkCells t).reverse,[]⟩)
  have Turn : denseMACUnframe.transition .copy h=some (.back,a) := by
    simp only [denseMACUnframe,Read,a]
  obtain ⟨out,Step,Turned,Park,Off⟩ :=
    ddfHGCDFirstRight_commute₃ k mid false .copy .back a (by decide) Turn
  have Final : residentTapeView P (.back,out)=ddfHGCDFirstImage .back true ⟨t.reverse++e,[]⟩
      ⟨(ddfHGCDFirstRawCells t).reverse,[]⟩ ⟨(ddfHGCDFirstMarkCells t).reverse,[]⟩ :=
    (Turned.trans (congrArg denseMACUnframe.advance View)).trans
      (ddfHGCDFirstOldCopyTurn (t.reverse++e) (ddfHGCDFirstRawCells t).reverse
        (ddfHGCDFirstMarkCells t).reverse)
  exact ⟨out,warmSweep_join (ddfHGCDFirstRaw₃ k) Run (ddfHGCDFirstOne₃ k Step),Final,
    fun v => (Park v).trans (Count v),fun j J H => (Off j J H).trans (Keep j J H)⟩


open PrimeFieldFactorization in
/-- From the literal occupied right input, run the old unframer, produce
    the joined count on its independent pair, then erase only the returned
    temporary count. The first erase-gather row is the ready successor.
    The original packed source returns with its literal earlier history. -/
private theorem mountedDdfHGCDFirstRightCleanAt₃ {k p : Nat} [Fact p.Prime]
    (b : Fin (tapesR₀ k+1) → Tape Bool) (s : Nat) (pre : List PackedCell)
    (gs : List (ZMod p)) (Nonempty : gs≠[])
    (On : residentTapeView (ddfHGCDFirstRightPorts₃ k) (.copy,b)=
      ddfHGCDFirstImage .copy false ⟨pre,PublicFactorInputCodec.paddedCoefficients gs⟩ ⟨[],[]⟩ ⟨[],[]⟩)
    (Mark : ∀ v, b (ddfHGCDFirstMark₃ k v)=(seedPlace ⟨[],List.replicate s true⟩ v).move .left) :
    let P := ddfHGCDFirstRightPorts₃ k
    let cells := PublicFactorInputCodec.paddedCoefficients gs
    ∃ (j : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      j≤2*(cells.length+1)+(2*gs.length+2) ∧
      (ddfHGCDFirstRaw₃ k).runToHalt j (.inr (.inl (false,.copy)),b)=
        some (j,(.inr (.inr .ready),out)) ∧
      residentTapeView P (.ready,out)=ddfHGCDFirstImage .ready false
        ⟨pre,cells⟩ ⟨[],ddfHGCDFirstRawCells cells⟩ ⟨[],[]⟩ ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=seedPlace ⟨[],List.replicate (s+gs.length-1) true⟩ v) ∧
      ∀ a, P.select a=none → ¬ddfHGCDFirstOnMark₃ k a → out a=b a := by
  intro P cells
  let M := ddfHGCDFirstRaw₃ k
  let tmp := fun v => ddfBRWorkPair₃ k (0,v)
  let marks := List.replicate gs.length true
  let s₀ : FixedBitMultitape.Config DdfHGCDFirstPhase (tapesR₀ k+1) := (.inr (.inl (false,.copy)),b)
  have RV : ddfHGCDFirstRawCells cells.reverse=(ddfHGCDFirstRawCells cells).reverse :=
    List.filterMap_reverse
  have CV : ddfHGCDFirstMarkCells cells.reverse=(ddfHGCDFirstMarkCells cells).reverse :=
    List.filterMap_reverse
  have CM : ddfHGCDFirstMarkCells cells=marks :=
    (ddf_hgcd_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macRecordPadded) gs
  have CRev : ddfHGCDFirstMarkCells cells.reverse=marks := by
    rw [CV,CM]
    exact List.reverse_replicate
  have L : 0<gs.length := List.length_pos_iff.mpr Nonempty
  have Hit : ddfHGCDFirstMarkCells cells.reverse≠[] := by
    rw [CRev]
    intro E
    have H := congrArg List.length E
    simp only [marks,List.length_replicate,List.length_nil] at H
    omega
  obtain ⟨mid,Copy,View,Count,Frame⟩ := ddfHGCDFirstRight_copyBack₃ k b pre cells On
  have BackView : residentTapeView P (.back,mid)=ddfHGCDFirstImage .back true
      ⟨cells.reverse++pre,[]⟩ ⟨ddfHGCDFirstRawCells cells.reverse,[]⟩
      ⟨ddfHGCDFirstMarkCells cells.reverse,[]⟩ := by
    rw [RV,CV]
    exact View
  obtain ⟨done,Back,Old,Joined,Keep⟩ := ddfHGCDFirstRight_backs₃ k pre cells.reverse [] [] []
    (List.replicate s true) false mid (Or.inr Hit) BackView (fun v => (Count v).trans (Mark v))
  have Right : residentTapeView P (.ready,done)=ddfHGCDFirstImage .ready false
      ⟨pre,cells⟩ ⟨[],ddfHGCDFirstRawCells cells⟩ ⟨[],marks⟩ := by
    simpa only [RV,CRev,marks,List.reverse_reverse,List.reverse_replicate,List.append_nil] using Old
  have J (v : Bool) : done (ddfHGCDFirstMark₃ k v)=
      seedPlace ⟨[],List.replicate (s+gs.length-1) true⟩ v := by
    have A := Joined v
    have H : ((ddfHGCDFirstMarkCells cells.reverse).drop 1).reverse++List.replicate s true=
        List.replicate (s+gs.length-1) true := by
      rw [CRev]
      cases E : gs.length with
      | zero => omega
      | succ n =>
        have N : s+(n+1)-1=n+s := by omega
        simp only [marks,E,List.replicate_succ,List.drop_succ_cons,List.drop_zero,
          List.reverse_replicate,N,List.replicate_add]
    change done (ddfHGCDFirstMark₃ k v)=
      seedPlace ⟨[],((ddfHGCDFirstMarkCells cells.reverse).drop 1).reverse++List.replicate s true⟩ v at A
    rw [H] at A
    exact A
  have TmpPort (v : Bool) : P.address (seedPort 2 v)=tmp v :=
    ddfHGCDFirstRightAt₃ k 2 v
  have T (v : Bool) : done (tmp v)=seedPlace ⟨[],marks⟩ v := by
    have R := congrArg (fun q : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
      q.2 (seedPort 2 v)) Right
    change done (P.address (seedPort 2 v))=_ at R
    rw [TmpPort,(ddf_hgcd_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeAt)] at R
    exact R
  -- The old wipe proof takes DenseMACFoldPorts, but uses only its count
  -- field. These existing high addresses are proof parameters, not read.
  let high := fun i : Fin 12 => (⟨engineSpan k+i.val,by
    have H := i.isLt
    change engineSpan k+i.val<3*engineSpan k+38
    omega⟩ : Fin (tapesR₀ k+1))
  let words := macStaticLanes high (by
    intro i j E
    apply Fin.ext
    have H := congrArg (fun a : Fin (tapesR₀ k+1) => a.val) E
    change engineSpan k+i.val=engineSpan k+j.val at H
    omega)
  let Q : DenseMACFoldPorts (tapesR₀ k+1) :=
    ⟨words,⟨tmp,fun _ _ H => congrArg (fun w : Fin 21 × Bool => w.2)
      (ddfBRWorkPair_inj₃ k H)⟩,by
      intro v
      change words.select (tmp v)=none
      cases E : words.select (tmp v) with
      | none => rfl
      | some a =>
        have H := congrArg (fun j : Fin (tapesR₀ k+1) => j.val) (words.exactSelect _ _ E)
        have L := ddfBRWorkPair_low₃ k (0,v)
        change engineSpan k+a.val=(tmp v).val at H
        change (tmp v).val<engineSpan k at L
        omega⟩
  let W := (ddf_hgcd_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macCountRewind) Q
  let image := (ddf_hgcd_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macCountImage) Q done
  let tag (q : FlatBaseWipeLanePhase) : DdfHGCDFirstPhase := .inr (.inr q)
  let lift (q : FixedBitMultitape.Config FlatBaseWipeLanePhase (tapesR₀ k+1)) :
      FixedBitMultitape.Config DdfHGCDFirstPhase (tapesR₀ k+1) := (tag q.1,q.2)
  have Map (q : FlatBaseWipeLanePhase) (h : Fin (tapesR₀ k+1) → Bool) :
      M.transition (tag q) h=(W.transition q h).map (fun r => (tag r.1,r.2)) := by
    cases q <;> rfl
  have First (h : Fin (tapesR₀ k+1) → Bool) :
      M.transition (.inr (.inl (true,.ready))) h=
        (W.transition .gather h).map (fun r => (tag r.1,r.2)) := rfl
  have Advance (z : FixedBitMultitape.Config FlatBaseWipeLanePhase (tapesR₀ k+1)) :
      M.advance (lift z)=lift (W.advance z) := by
    rcases z with ⟨q,d⟩
    cases E : W.transition q (fun a => (d a).head) <;>
      simp only [lift,FixedBitMultitape.advance,FixedBitMultitape.step,
        Map,E,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some]
  have Transfer (i : Nat) (z : FixedBitMultitape.Config FlatBaseWipeLanePhase (tapesR₀ k+1)) :
      M.run i (lift z)=lift (W.run i z) := by
    induction i generalizing z with
    | zero => rfl
    | succ i ih =>
      change M.run i (M.advance (lift z))=lift (W.run i (W.advance z))
      rw [Advance,ih]
  have Start : M.advance (.inr (.inl (true,.ready)),done)=lift (W.advance (.gather,done)) := by
    have E : W.transition .gather (fun a => (done a).head)=
        some (ddfHGCDFirstWipeRow₃ k .gather (fun a => (done a).head)) := rfl
    simp only [lift,FixedBitMultitape.advance,FixedBitMultitape.step,First,E,
      Option.map_some,Option.getD_some]
  let w : WordHead := ⟨[],marks⟩
  let I : Fin (tapesR₀ k+1) → Option Bool :=
    (ddf_hgcd_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macCountIndex) Q
  have ImageAt (z : FlatBaseWipeLane) (v : Bool) :
      (image z).2 (tmp v)=toomStandardBitTape (z.pair v) := by
    have H : I (tmp v)=some v := (ddf_hgcd_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macCountIndexAt) Q v
    change (match I (tmp v) with | none => done (tmp v) | some a => toomStandardBitTape (z.pair a))=_
    rw [H]
  have ImageOff (z : FlatBaseWipeLane) (j : Fin (tapesR₀ k+1))
      (H₀ : j≠tmp false) (H₁ : j≠tmp true) : (image z).2 j=done j := by
    change (match I j with | none => done j | some a => toomStandardBitTape (z.pair a))=_
    have H : I j=none := by
      change (if j=tmp false then some false else if j=tmp true then some true else none)=none
      rw [ite_eq_right H₀,ite_eq_right H₁]
    rw [H]
  have Init : image ⟨.gather,wordBitMount w⟩=(.gather,done) := by
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases H₀ : j=tmp false
    · rw [H₀,ImageAt]
      exact (T false).symm
    · by_cases H₁ : j=tmp true
      · rw [H₁,ImageAt]
        exact (T true).symm
      · exact ImageOff _ _ H₀ H₁
  obtain ⟨r,ER,Blank⟩ := flatBaseWipeEraseRun (wordBitMount w) [] marks (wordBitMount_view w)
  let cost := 2*gs.length+2
  have Cost : eraseCost ([] : List Bool) marks=cost := by
    simp [eraseCost,marks,cost]
  rw [Cost] at ER
  have Paid : W.run cost (.gather,done)=image ⟨.ready,r⟩ := by
    have E := (ddf_hgcd_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macCountRun) Q done ⟨.gather,wordBitMount w⟩ cost
    change W.run cost (image ⟨.gather,wordBitMount w⟩)=
      image (execute flatBaseWipeLaneTick cost ⟨.gather,wordBitMount w⟩).1 at E
    rw [Init,ER] at E
    exact E
  let out := (image ⟨.ready,r⟩).2
  have Clean : M.run cost (.inr (.inl (true,.ready)),done)=(.inr (.inr .ready),out) := by
    have K : cost=(2*gs.length+1)+1 := by dsimp [cost]
    rw [K] at Paid ⊢
    change M.run (2*gs.length+1) (M.advance (.inr (.inl (true,.ready)),done))=_
    rw [Start,Transfer]
    exact congrArg lift Paid
  have F := warmSweep_join M Copy Back
  have Whole : M.run (2*(cells.length+1)+cost) s₀=(.inr (.inr .ready),out) := by
    have N : 2*(cells.length+1)=(cells.length+1)+(cells.reverse.length+1) := by
      simp only [List.length_reverse]
      omega
    rw [N,FixedBitMultitape.run_add,F.1,Clean]
  have Stop : M.step (.inr (.inr .ready),out)=none := rfl
  obtain ⟨i,I,Run⟩ := M.runToHalt_of_run s₀ (2*(cells.length+1)+cost)
    (by rw [Whole]; exact Stop)
  have Actual := (ddf_hgcd_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M s₀ (M.run (2*(cells.length+1)+cost) s₀)
      (2*(cells.length+1)+cost) i Run
  rw [Whole] at Actual
  have Off (j : Fin (tapesR₀ k+1)) (A : j≠tmp false) (B : j≠tmp true) : out j=done j :=
    ImageOff _ _ A B
  have Other (i : Fin 3) (N : i≠2) (v u : Bool) : P.address (seedPort i v)≠tmp u := by
    intro E
    change (ddfHGCDFirstRightPorts₃ k).address (seedPort i v)=tmp u at E
    rw [ddfHGCDFirstRightAt₃] at E
    have A (a : Fin 3) (v u : Bool) (N : a≠2) :
        ddfHGCDFirstRightRole a v≠.inr (0,u) := by
      revert a v u
      decide
    exact A i v u N (ddfBROwner_inj₃ k E)
  refine ⟨i,out,I,Actual,?_,?_,?_⟩
  · have F (i : Fin 3) (v : Bool) :
        out (P.address (seedPort i v))=
          (ddfHGCDFirstImage .ready false ⟨pre,cells⟩ ⟨[],ddfHGCDFirstRawCells cells⟩ ⟨[],[]⟩).2
            (seedPort i v) := by
      fin_cases i
      · change out (P.address (seedPort 0 v)) =
          (ddfHGCDFirstImage .ready false ⟨pre,cells⟩ ⟨[],ddfHGCDFirstRawCells cells⟩ ⟨[],[]⟩).2
            (seedPort 0 v)
        rw [Off _ (Other 0 (by decide) v false) (Other 0 (by decide) v true)]
        have H := congrArg (fun z : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
          z.2 (seedPort 0 v)) Right
        change done (P.address (seedPort 0 v))=_ at H
        rw [(ddf_hgcd_origin CSLibDenseMACPrefix
          PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeAt)] at H ⊢
        exact H
      · change out (P.address (seedPort 1 v)) =
          (ddfHGCDFirstImage .ready false ⟨pre,cells⟩ ⟨[],ddfHGCDFirstRawCells cells⟩ ⟨[],[]⟩).2
            (seedPort 1 v)
        rw [Off _ (Other 1 (by decide) v false) (Other 1 (by decide) v true)]
        have H := congrArg (fun z : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
          z.2 (seedPort 1 v)) Right
        change done (P.address (seedPort 1 v))=_ at H
        rw [(ddf_hgcd_origin CSLibDenseMACPrefix
          PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeAt)] at H ⊢
        exact H
      · change (image ⟨.ready,r⟩).2 (P.address (seedPort 2 v))=_
        rw [TmpPort,ImageAt,(ddf_hgcd_origin CSLibDenseMACPrefix
          PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeAt)]
        exact toomStandardWordTape_eq Blank v
    refine Prod.ext rfl (funext fun i => ?_)
    let u := ddfBRUnframeNumber i
    have U : seedPort u.1 u.2=i := ddfBRUnframeNumber.symm_apply_apply i
    rw [←U]
    exact F u.1 u.2
  · intro v
    have A (u : Bool) : ddfHGCDFirstMark₃ k v≠tmp u := by
      intro E
      have N := ddfHGCDFirstMarkOffWork₃ k 0 (by decide) u
      exact N (by
        cases v
        · exact Or.inl E.symm
        · exact Or.inr E.symm)
    exact (Off _ (A false) (A true)).trans (J v)
  · intro a A B
    have E (v : Bool) : a≠tmp v := by
      intro H
      rw [H,←TmpPort v,P.selected] at A
      cases A
    exact (Off _ (E false) (E true)).trans ((Keep _ A B).trans (Frame _ A B))


open PrimeFieldFactorization in
private theorem mountedDdfHGCDFirstRightClean₃ {k p : Nat} [Fact p.Prime]
    (b : Fin (tapesR₀ k+1) → Tape Bool) (s : Nat) (gs : List (ZMod p)) (Nonempty : gs≠[])
    (On : residentTapeView (ddfHGCDFirstRightPorts₃ k) (.copy,b)=
      ddfHGCDFirstImage .copy false ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ ⟨[],[]⟩ ⟨[],[]⟩)
    (Mark : ∀ v, b (ddfHGCDFirstMark₃ k v)=(seedPlace ⟨[],List.replicate s true⟩ v).move .left) :
    let P := ddfHGCDFirstRightPorts₃ k
    let cells := PublicFactorInputCodec.paddedCoefficients gs
    ∃ (j : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      j≤2*(cells.length+1)+(2*gs.length+2) ∧
      (ddfHGCDFirstRaw₃ k).runToHalt j (.inr (.inl (false,.copy)),b)=
        some (j,(.inr (.inr .ready),out)) ∧
      residentTapeView P (.ready,out)=ddfHGCDFirstImage .ready false
        ⟨[],cells⟩ ⟨[],ddfHGCDFirstRawCells cells⟩ ⟨[],[]⟩ ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=seedPlace ⟨[],List.replicate (s+gs.length-1) true⟩ v) ∧
      ∀ a, P.select a=none → ¬ddfHGCDFirstOnMark₃ k a → out a=b a :=
  mountedDdfHGCDFirstRightCleanAt₃ b s [] gs Nonempty On Mark


open PrimeFieldFactorization in
/-- The left pass leaves all three right ports untouched: the parked
    source and two originally blank native work pairs. The joined count
    is outside their view and is obtained separately from the paid gate. -/
private theorem ddfHGCDFirstRightInputOfFrameAt₃ {k p : Nat} [Fact p.Prime]
    (bank mid : Fin (tapesR₀ k+1) → Tape Bool) (pre : List PackedCell) (gs : List (ZMod p))
    (Blank : ∀ i, bank ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ [])
    (G : ∀ v, bank (ddfBRSourcePair₃ k (false,v))=
      macPackedTape ⟨pre,PublicFactorInputCodec.paddedCoefficients gs⟩ v)
    (Frame : ∀ a, (ddfBRUnframePorts₃ k).select a=none →
      ¬ddfHGCDFirstOnMark₃ k a → mid a=bank a) :
    let target := ddfHGCDFirstImage .copy false
      ⟨pre,PublicFactorInputCodec.paddedCoefficients gs⟩ ⟨[],[]⟩ ⟨[],[]⟩
    residentTapeView (ddfHGCDFirstRightPorts₃ k) (.copy,mid)=target := by
  intro target
  have Apart (i j : Fin 3) (v u : Bool) : ddfBRUnframeRole i v≠ddfHGCDFirstRightRole j u := by
    revert i j v u
    decide
  have Off (i : Fin 3) (v : Bool) :
      (ddfBRUnframePorts₃ k).select ((ddfHGCDFirstRightPorts₃ k).address (seedPort i v))=none := by
    cases E : (ddfBRUnframePorts₃ k).select ((ddfHGCDFirstRightPorts₃ k).address (seedPort i v)) with
    | none => rfl
    | some j =>
      have A := (ddfBRUnframePorts₃ k).exactSelect _ _ E
      have J : seedPort (ddfBRUnframeNumber j).1 (ddfBRUnframeNumber j).2=j :=
        ddfBRUnframeNumber.symm_apply_apply j
      rw [←J,ddfBRUnframeAt₃,ddfHGCDFirstRightAt₃] at A
      exact (Apart _ _ _ _ (ddfBROwner_inj₃ k A)).elim
  have At (i : Fin 3) (v : Bool) :
      mid ((ddfHGCDFirstRightPorts₃ k).address (seedPort i v))=
        target.2 (seedPort i v) := by
    rw [Frame _ (Off i v) (ddfHGCDFirstMarkOffRight₃ k (seedPort i v)),ddfHGCDFirstRightAt₃]
    simp only [target,(ddf_hgcd_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeAt)]
    fin_cases i
    · exact G v
    · exact Blank _
    · exact Blank _
  refine Prod.ext rfl (funext fun j => ?_)
  let u := ddfBRUnframeNumber j
  have J : seedPort u.1 u.2=j := ddfBRUnframeNumber.symm_apply_apply j
  rw [←J]
  exact At u.1 u.2


/-- Raw R, the actual last test coefficient, and a real record count,
all in the already loaned C0 bank. No modulus, setup word, or FQ cell is
used for scratch. -/
def warmDdfBRRaw₃ (k : Nat) :=
  denseMACUnframeLead (ddfBRUnframePorts₃ k) (ddfBRLeadPorts₃ k)

open PrimeFieldFactorization in
/-- Consume precisely the clean C0 pair loan and the two readbacks at
the selected comparison. The scalar word is for the leading coefficient
of the same trimmed test; no scalar is supplied to the execution. -/
theorem mountedWarmDdfBRRaw₃ {k p : Nat} [Fact p.Prime]
    (bank : Fin (tapesR₀ k+1) → Tape Bool) (rs gs : List (ZMod p))
    (Blank : ∀ i, bank ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ [])
    (R : ∀ v, bank (ddfBRSourcePair₃ k (true,v))=macPackedTape
      ⟨[],PublicFactorInputCodec.paddedCoefficients rs⟩ v)
    (G : ∀ v, bank (ddfBRSourcePair₃ k (false,v))=macPackedTape
      ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v)
    (CanG : PublicFactorInputCodec.CanonicalDense gs) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (t : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      t≤2*(rs.length*(w+1)+1)+1+macLeadCost (PublicFactorInputCodec.paddedCoefficients gs.dropLast).length w ∧
      (warmDdfBRRaw₃ k).runToHalt t (.inl .copy,bank)=some (t,(.inr .done,out)) ∧
      (∀ v, out (ddfBRWorkPair₃ k (17,v))=seedPlace
        ⟨[],rs.flatMap (fun x => canonicalBits w x.val)⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (6,v))=seedPlace ⟨[],List.replicate rs.length true⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (18,v))=seedPlace
        ⟨[],canonicalBits w (PublicFactorOutputCodec.ofDense gs).leadingCoeff.val⟩ v) ∧
      (∀ side v, out (ddfBRSourcePair₃ k (side,v))=bank (ddfBRSourcePair₃ k (side,v))) ∧
      ∀ a, (ddfBRUnframePorts₃ k).select a=none → (ddfBRLeadPorts₃ k).select a=none →
        out a=bank a := by
  intro w
  rcases List.eq_nil_or_concat gs with E | ⟨pre,b,E⟩
  · subst gs
    rcases CanG with H | H <;> simp at H
  rw [List.concat_eq_append] at E
  subst gs
  have W : (PublicFactorOutputCodec.ofDense (pre++[b])).leadingCoeff=b := by
    have D : (PublicFactorOutputCodec.ofDense (pre++[b])).natDegree=pre.length := by
      simpa using PublicFactorInputCodec.ofDense_degree (pre++[b]) CanG
    change (PublicFactorOutputCodec.ofDense (pre++[b])).coeff
      (PublicFactorOutputCodec.ofDense (pre++[b])).natDegree=b
    rw [D]
    change ((pre++[b])[pre.length]?).getD 0=b
    simp only [List.getElem?_concat_length, Option.getD_some]
  have B (x : Fin 21 × Bool) : bank (ddfBRWorkPair₃ k x)=seedPlace ⟨[],[]⟩ x.2 :=
    Blank _
  have P (v : Bool) : bank ((ddfBRUnframePorts₃ k).address (seedPort 0 v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients rs⟩ v := by
    rw [ddfBRUnframeAt₃]
    exact R v
  have Q (v : Bool) : bank ((ddfBRLeadPorts₃ k).address (macComparePort false v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (pre++[b])⟩ v := by
    rw [ddfBRLeadAt₃]
    exact G v
  have U (i : Fin 3) (I : i≠0) (v : Bool) :
      bank ((ddfBRUnframePorts₃ k).address (seedPort i v))=seedPlace ⟨[],[]⟩ v := by
    rw [ddfBRUnframeAt₃]
    fin_cases i
    · exact (I rfl).elim
    · exact B (17,v)
    · exact B (6,v)
  have L (v : Bool) :
      bank ((ddfBRLeadPorts₃ k).address (macComparePort true v))=seedPlace ⟨[],[]⟩ v := by
    rw [ddfBRLeadAt₃]
    exact B (18,v)
  obtain ⟨t,out,J,Run,X,C,Y,R',G',Keep⟩ := mountedDenseMACUnframeLead
    (ddfBRUnframePorts₃ k) (ddfBRLeadPorts₃ k) bank rs pre b P Q U L
    (ddfBRPortsApart₃ k).1 (ddfBRPortsApart₃ k).2
  refine ⟨t,out,?_,Run,?_,?_,?_,?_,Keep⟩
  · simpa only [List.dropLast_concat] using J
  · intro v
    have P := X v
    rw [ddfBRUnframeAt₃] at P
    exact P
  · intro v
    have P := C v
    rw [ddfBRUnframeAt₃] at P
    exact P
  · intro v
    have P := Y v
    rw [ddfBRLeadAt₃] at P
    rw [W]
    exact P
  · intro side v
    cases side
    · have P := G' v
      rw [ddfBRLeadAt₃] at P
      exact P
    · have P := R' v
      rw [ddfBRUnframeAt₃] at P
      exact P

private def ddfBRSetupOldRole (i : Fin 5) : Fin 8 := ![1,3,2,5,7] i
private def ddfBRSetupNewRole (i : Fin 5) : Fin 21 := ![1,4,7,9,20] i

private def ddfBRSetupBorrow₃ (k : Nat) (i : Fin 8) (v : Bool) : Fin (tapesR₀ k+1) :=
  ((ddfR0Core₃ k).address (oldAddress (oldAddress (loanAtIndex k i v)))).castSucc

private theorem ddfBRSetupBorrowVal₃ (k : Nat) (i : Fin 8) (v : Bool) :
    (ddfBRSetupBorrow₃ k i v).val=3*engineSpan k+(2*i.val+(if v then 1 else 0)) := by
  cases v <;> rfl

private def ddfBRSetupPick₃ (k : Nat) (i : Fin 8) :
    Bool ⊕ (Fin 21 × Bool) → Fin (tapesR₀ k+1) :=
  fun x => x.elim (ddfBRSetupBorrow₃ k i) (ddfBRWorkPair₃ k)

private theorem ddfBRSetupPick_inj₃ (k : Nat) (i : Fin 8) :
    Function.Injective (ddfBRSetupPick₃ k i) := by
  have E (v : Bool) : engineSpan k≤(ddfBRSetupBorrow₃ k i v).val := by
    rw [ddfBRSetupBorrowVal₃]
    omega
  intro x y H
  cases x with
  | inl v =>
    cases y with
    | inl u =>
      apply congrArg Sum.inl
      have K : (ddfBRSetupBorrow₃ k i v).val=(ddfBRSetupBorrow₃ k i u).val :=
        congrArg Fin.val H
      rw [ddfBRSetupBorrowVal₃,ddfBRSetupBorrowVal₃] at K
      cases v <;> cases u
      · rfl
      · simp only [Bool.false_eq_true,ite_true,ite_false] at K
        omega
      · simp only [Bool.false_eq_true,ite_true,ite_false] at K
        omega
      · rfl
    | inr y =>
      change ddfBRSetupBorrow₃ k i v=ddfBRWorkPair₃ k y at H
      have Low := ddfBRWorkPair_low₃ k y
      rw [←H] at Low
      exact ((not_lt_of_ge (E v)) Low).elim
  | inr x =>
    cases y with
    | inl v =>
      change ddfBRWorkPair₃ k x=ddfBRSetupBorrow₃ k i v at H
      have Low := ddfBRWorkPair_low₃ k x
      rw [H] at Low
      exact ((not_lt_of_ge (E v)) Low).elim
    | inr y => exact congrArg Sum.inr (ddfBRWorkPair_inj₃ k H)

private def ddfBRSetupCopyRole (i : Fin 5) (q : Fin 3 × Bool) : Bool ⊕ (Fin 21 × Bool) :=
  ![.inl q.2,.inr (ddfBRSetupNewRole i,q.2),.inr (0,q.2)] q.1

private def ddfBRSetupCopyPorts₃ (k : Nat) (i : Fin 5) : ResidentTapeLanes 6 (tapesR₀ k+1) :=
  macStaticLanes (fun j => ddfBRSetupPick₃ k (ddfBRSetupOldRole i)
    (ddfBRSetupCopyRole i (ddfBRUnframeNumber j))) (by
    intro x y E
    apply ddfBRUnframeNumber.injective
    have H : Function.Injective (ddfBRSetupCopyRole i) := by fin_cases i <;> decide
    exact H (ddfBRSetupPick_inj₃ k (ddfBRSetupOldRole i) E))

private theorem ddfBRSetupCopyPorts_at₃ (k : Nat) (i : Fin 5) (j : Fin 3) (v : Bool) :
    (ddfBRSetupCopyPorts₃ k i).address (seedPort j v)=
      ddfBRSetupPick₃ k (ddfBRSetupOldRole i) (ddfBRSetupCopyRole i (j,v)) := by
  change ddfBRSetupPick₃ k (ddfBRSetupOldRole i) (ddfBRSetupCopyRole i
    (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (j,v))))=_
  rw [Equiv.apply_symm_apply]

private def ddfBRSetupWidthNumber : Fin 4 ≃ (Fin 2 × Bool) :=
  (finProdFinEquiv (m:=2) (n:=2)).symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

private def ddfBRSetupWidthRole (q : Fin 2 × Bool) : Bool ⊕ (Fin 21 × Bool) :=
  ![.inl q.2,.inr (19,q.2)] q.1

private def ddfBRSetupWidthPorts₃ (k : Nat) : ResidentTapeLanes 4 (tapesR₀ k+1) :=
  macStaticLanes (fun j => ddfBRSetupPick₃ k 2 (ddfBRSetupWidthRole (ddfBRSetupWidthNumber j)))
    (by
      intro x y E
      apply ddfBRSetupWidthNumber.injective
      exact (by decide : Function.Injective ddfBRSetupWidthRole) (ddfBRSetupPick_inj₃ k 2 E))

private theorem ddfBRSetupWidthPorts_at₃ (k : Nat) (i : Fin 2) (v : Bool) :
    (ddfBRSetupWidthPorts₃ k).address (macWidthFanPort 1 i v)=
      ddfBRSetupPick₃ k 2 (ddfBRSetupWidthRole (i,v)) := by
  change ddfBRSetupPick₃ k 2 (ddfBRSetupWidthRole
    (ddfBRSetupWidthNumber (ddfBRSetupWidthNumber.symm (i,v))))=_
  rw [Equiv.apply_symm_apply]

/-- Fixed three kinds of stages. Each occurrence of copy is the same
old unframing machine. Neither lengths nor coefficients are in control. -/
abbrev WarmDdfBRSetupPhase :=
  (Fin 5 × DenseMACUnframePhase) ⊕ (DenseMACUnframePhase ⊕ DenseInvokePhase Unit)

private def ddfBRSetupPadMove₃ (k : Nat) (d : Dir) (h : Fin (tapesR₀ k+1) → Bool) :
    Row (tapesR₀ k+1) := fun j =>
  (h j,if j=ddfBRSetupBorrow₃ k 7 false ∨ j=ddfBRSetupBorrow₃ k 7 true then some d else none)

/-- From the received raw operands: move/copy only the real old setup
words, then take the unchanged packer to its ready control. The radix is
unchanged. The fifth source begins after a checked occupied zero and
is restored to its original fence by the actual width-switch row. -/
def warmDdfBRSetup₃ (k : Nat) :
    FixedBitMultitape WarmDdfBRSetupPhase (tapesR₀ k+1) where
  controlFinite := by
    let : Finite (DenseInvokePhase Unit) := (denseMACPackEntryOnly k).controlFinite
    infer_instance
  transition q h :=
    match q with
    | .inl (i,.ready) =>
      if i=4 then some (.inr (.inl .copy),ddfBRSetupPadMove₃ k .left h)
      else if i=3 then
        if h (ddfBRSetupBorrow₃ k 7 false) && !(h (ddfBRSetupBorrow₃ k 7 true)) then
          some (.inl (4,.copy),ddfBRSetupPadMove₃ k .right h)
        else none
      else if hI : i.val+1<5 then some (.inl (⟨i.val+1,hI⟩,.copy),fun j => (h j,none))
      else none
    | .inl (i,q) =>
      ((residentTapeMachine (ddfBRSetupCopyPorts₃ k i) denseMACUnframe).transition q h).map
        (fun z => (.inl (i,z.1),z.2))
    | .inr (.inl .ready) => some (.inr (.inr (.pack (.left .choose))),fun j => (h j,none))
    | .inr (.inl q) =>
      ((residentTapeMachine (ddfBRSetupWidthPorts₃ k) (denseMACWidthFanout 1)).transition q h).map
        (fun z => (.inr (.inl z.1),z.2))
    | .inr (.inr q) =>
      ((residentTapeMachine (warmDdfC0LoanPorts₃ k) (denseMACPackEntryOnly k)).transition q h).map
        (fun z => (.inr (.inr z.1),z.2))

/-- The selected raw outcome enters setup without repeating either
operand producer. The one route row keeps its actual board. -/
def warmDdfBRPacked₃ (k : Nat) :=
  macPaidThen (warmDdfBRRaw₃ k) (warmDdfBRSetup₃ k)
    (fun q => match q with | .inr .done => true | _ => false) (.inl (0,.copy))

/-- Arithmetic-free paid schedule length before the old packer.
The first four copies take whole source words. The fifth takes the
suffix of the existing padding ruler. These are not new seed costs. -/
def warmDdfBRSetupRows (m a : Nat) : Nat :=
  let w := m+a
  let u := m+1
  2*(w+1)+2*(w+1)+2*(u+1)+2*(m+1)+2*((a-1)+1)+2*(u+1)+6

private def ddfBROnWord₃ (k : Nat) (i : Fin 21) (xs : List Bool)
    (b : Fin (tapesR₀ k+1) → Tape Bool) : Fin (tapesR₀ k+1) → Tape Bool :=
  fun j => if j=ddfBRWorkPair₃ k (i,false) then seedPlace ⟨[],xs⟩ false
    else if j=ddfBRWorkPair₃ k (i,true) then seedPlace ⟨[],xs⟩ true else b j

private theorem ddfBROnWord_here₃ (k : Nat) (i j : Fin 21) (v : Bool) (xs : List Bool)
    (b : Fin (tapesR₀ k+1) → Tape Bool) :
    ddfBROnWord₃ k i xs b (ddfBRWorkPair₃ k (j,v))=
      if j=i then seedPlace ⟨[],xs⟩ v else b (ddfBRWorkPair₃ k (j,v)) := by
  by_cases J : j=i
  · subst j
    cases v
    · simp [ddfBROnWord₃]
    · have N : ddfBRWorkPair₃ k (i,true)≠ddfBRWorkPair₃ k (i,false) := by
        intro h
        have E : true=false := congrArg (fun z : Fin 21 × Bool => z.2)
          (ddfBRWorkPair_inj₃ k h)
        cases E
      simp [ddfBROnWord₃,N]
  · have N (u : Bool) : ddfBRWorkPair₃ k (j,v)≠ddfBRWorkPair₃ k (i,u) := by
      intro h
      exact J (congrArg (fun z : Fin 21 × Bool => z.1) (ddfBRWorkPair_inj₃ k h))
    simp [ddfBROnWord₃,J,N]

private theorem ddfBROnWord_outer₃ (k : Nat) (i : Fin 21) (xs : List Bool)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (a : Fin (tapesR₀ k+1))
    (H : engineSpan k≤a.val) : ddfBROnWord₃ k i xs b a=b a := by
  have E (v : Bool) : a≠ddfBRWorkPair₃ k (i,v) := by
    intro Eq
    have Low := ddfBRWorkPair_low₃ k (i,v)
    rw [←Eq] at Low
    exact (not_lt_of_ge H) Low
  simp only [ddfBROnWord₃,E,ite_false]

private theorem ddfBRSetupCopy_effect₃ (k : Nat) (i : Fin 5)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (pre bits : List Bool)
    (Source : ∀ v, b (ddfBRSetupBorrow₃ k (ddfBRSetupOldRole i) v)=seedPlace ⟨pre,bits⟩ v)
    (Dest : ∀ v, b (ddfBRWorkPair₃ k (ddfBRSetupNewRole i,v))=seedPlace ⟨[],[]⟩ v)
    (Dummy : ∀ v, b (ddfBRWorkPair₃ k (0,v))=seedPlace ⟨[],[]⟩ v) :
    let M := residentTapeMachine (ddfBRSetupCopyPorts₃ k i) denseMACUnframe
    let out := M.run (2*(bits.length+1)) (.copy,b)
    out.1=.ready ∧ M.step out=none ∧ out.2=ddfBROnWord₃ k (ddfBRSetupNewRole i) bits b := by
  intro M out
  let P := ddfBRSetupCopyPorts₃ k i
  have S (v : Bool) : b (P.address (seedPort 0 v))=seedPlace ⟨pre,bits⟩ v := by
    dsimp only [P]
    rw [ddfBRSetupCopyPorts_at₃]
    exact Source v
  have B (j : Fin 3) (J : j≠0) (v : Bool) :
      b (P.address (seedPort j v))=seedPlace ⟨[],[]⟩ v := by
    dsimp only [P]
    rw [ddfBRSetupCopyPorts_at₃]
    fin_cases j
    · exact (J rfl).elim
    · exact Dest v
    · exact Dummy v
  obtain ⟨Tag,Stop,R,W,C,F⟩ := mountedDenseMACCopyRawSuffix P b pre bits S B
  refine ⟨Tag,Stop,funext fun a => ?_⟩
  have I : ddfBRSetupNewRole i≠0 := by fin_cases i <;> decide
  cases E : P.select a with
  | none =>
    have H (v : Bool) : a≠ddfBRWorkPair₃ k (ddfBRSetupNewRole i,v) := by
      intro Eq
      have N := P.selected (seedPort 1 v)
      have V : P.address (seedPort 1 v)=a := by
        dsimp only [P]
        rw [ddfBRSetupCopyPorts_at₃]
        exact Eq.symm
      rw [V,E] at N
      cases N
    simpa only [ddfBROnWord₃,H,ite_false] using F a E
  | some j =>
    have L := P.exactSelect a j E
    let q := ddfBRUnframeNumber j
    have Q : seedPort q.1 q.2=j := ddfBRUnframeNumber.symm_apply_apply j
    rw [←L,←Q]
    dsimp only [P]
    rw [ddfBRSetupCopyPorts_at₃]
    generalize q.2=v
    generalize q.1=l
    fin_cases l
    · have R' := R v
      dsimp only [P] at R'
      rw [ddfBRSetupCopyPorts_at₃] at R'
      exact R'.trans (ddfBROnWord_outer₃ k _ _ _ _
        (by change engineSpan k≤(ddfBRSetupBorrow₃ k (ddfBRSetupOldRole i) v).val
            rw [ddfBRSetupBorrowVal₃]; omega)).symm
    · have W' := W v
      dsimp only [P] at W'
      rw [ddfBRSetupCopyPorts_at₃] at W'
      exact W'.trans (by
        change seedPlace ⟨[],bits⟩ v=ddfBROnWord₃ k (ddfBRSetupNewRole i) bits b
          (ddfBRWorkPair₃ k (ddfBRSetupNewRole i,v))
        rw [ddfBROnWord_here₃,ite_eq_left rfl])
    · have C' := C v
      dsimp only [P] at C'
      rw [ddfBRSetupCopyPorts_at₃] at C'
      exact C'.trans (by
        change seedPlace ⟨[],[]⟩ v=ddfBROnWord₃ k (ddfBRSetupNewRole i) bits b
          (ddfBRWorkPair₃ k (0,v))
        rw [ddfBROnWord_here₃,ite_eq_right (Ne.symm I),Dummy])

private theorem ddfBRSetupWidth_effect₃ (k : Nat)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (pword : List Bool)
    (Source : ∀ v, b (ddfBRSetupBorrow₃ k 2 v)=seedPlace ⟨[],pword⟩ v)
    (Dest : ∀ v, b (ddfBRWorkPair₃ k (19,v))=seedPlace ⟨[],[]⟩ v) :
    let M := residentTapeMachine (ddfBRSetupWidthPorts₃ k) (denseMACWidthFanout 1)
    let out := M.run (2*(pword.length+1)) (.copy,b)
    out.1=.ready ∧ M.step out=none ∧
      out.2=ddfBROnWord₃ k 19 (List.replicate pword.length false) b := by
  intro M out
  let P := ddfBRSetupWidthPorts₃ k
  have S (v : Bool) : b (P.address (macWidthFanPort 1 0 v))=seedPlace ⟨[],pword⟩ v := by
    dsimp only [P]
    rw [ddfBRSetupWidthPorts_at₃]
    exact Source v
  have B (i : Fin 2) (I : i≠0) (v : Bool) :
      b (P.address (macWidthFanPort 1 i v))=seedPlace ⟨[],[]⟩ v := by
    dsimp only [P]
    rw [ddfBRSetupWidthPorts_at₃]
    fin_cases i
    · exact (I rfl).elim
    · exact Dest v
  obtain ⟨Tag,Stop,R,W,F⟩ := mountedDenseMACWidthFanout 1 P b pword S B
  refine ⟨Tag,Stop,funext fun a => ?_⟩
  cases E : P.select a with
  | none =>
    have H (v : Bool) : a≠ddfBRWorkPair₃ k (19,v) := by
      intro Eq
      have N := P.selected (macWidthFanPort 1 1 v)
      have V : P.address (macWidthFanPort 1 1 v)=a := by
        dsimp only [P]
        rw [ddfBRSetupWidthPorts_at₃]
        exact Eq.symm
      rw [V,E] at N
      cases N
    simpa only [ddfBROnWord₃,H,ite_false] using F a E
  | some j =>
    have L := P.exactSelect a j E
    let q := ddfBRSetupWidthNumber j
    have Q : macWidthFanPort 1 q.1 q.2=j := ddfBRSetupWidthNumber.symm_apply_apply j
    rw [←L,←Q]
    dsimp only [P]
    rw [ddfBRSetupWidthPorts_at₃]
    generalize q.2=v
    generalize q.1=l
    fin_cases l
    · have R' := R v
      dsimp only [P] at R'
      rw [ddfBRSetupWidthPorts_at₃] at R'
      exact R'.trans (ddfBROnWord_outer₃ k _ _ _ _
        (by change engineSpan k≤(ddfBRSetupBorrow₃ k 2 v).val
            rw [ddfBRSetupBorrowVal₃]; omega)).symm
    · have W' := W 1 (by decide) v
      dsimp only [P] at W'
      rw [ddfBRSetupWidthPorts_at₃] at W'
      exact W'.trans (by
        change seedPlace ⟨[],List.replicate pword.length false⟩ v=
          ddfBROnWord₃ k 19 (List.replicate pword.length false) b (ddfBRWorkPair₃ k (19,v))
        rw [ddfBROnWord_here₃,ite_eq_left rfl])

private def ddfBROnPrivate (m n : Lean.Name) : Lean.Name :=
  (Lean.Name.num (`_private ++ m) 0) ++ n

local macro "ddf_on_origin " m:ident x:ident : term =>
  pure ⟨Lean.mkIdent (ddfBROnPrivate m.getId x.getId)⟩

private def ddfBROnShape₃ (k : Nat) (seed prime : List Bool) (m a : Nat)
    (b : Fin (tapesR₀ k+1) → Tape Bool) : Fin (tapesR₀ k+1) → Tape Bool :=
  ddfBROnWord₃ k 19 (List.replicate (m+1) false)
    (ddfBROnWord₃ k 20 (List.replicate (a-1) false)
      (ddfBROnWord₃ k 9 (List.replicate m false)
        (ddfBROnWord₃ k 7 prime (ddfBROnWord₃ k 4 (List.replicate (m+a) false)
          (ddfBROnWord₃ k 1 seed b)))))

private theorem ddfBROnWord_nonregister₃ (k : Nat) (i : Fin 21) (xs : List Bool)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (j : Fin (residentDenseTapeCount k))
    (Away : ∀ v, residentDenseNumber k j≠.inl (.inl i,v)) :
    ddfBROnWord₃ k i xs b ((warmDdfC0LoanPorts₃ k).address j)=
      b ((warmDdfC0LoanPorts₃ k).address j) := by
  have E (v : Bool) : (warmDdfC0LoanPorts₃ k).address j≠ddfBRWorkPair₃ k (i,v) := by
    intro Eq
    let r := (residentDenseNumber k).symm (.inl (.inl i,v))
    have L := (warmDdfC0LoanPorts₃ k).selected j
    change (warmDdfC0LoanPorts₃ k).address j=(warmDdfC0LoanPorts₃ k).address r at Eq
    rw [Eq,(warmDdfC0LoanPorts₃ k).selected r] at L
    have H := congrArg (residentDenseNumber k) (Option.some.inj L.symm)
    exact Away v (H.trans ((residentDenseNumber k).apply_symm_apply _))
  simp only [ddfBROnWord₃,E,ite_false]

private theorem ddfBROnWord_nonregisterShape₃ (k : Nat) (seed prime : List Bool) (m a : Nat)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (j : Fin (residentDenseTapeCount k))
    (Away : ∀ i v, residentDenseNumber k j≠.inl (.inl i,v)) :
    ddfBROnShape₃ k seed prime m a b ((warmDdfC0LoanPorts₃ k).address j)=
      b ((warmDdfC0LoanPorts₃ k).address j) := by
  simp only [ddfBROnShape₃,ddfBROnWord_nonregister₃ _ _ _ _ _ (Away _)]

private def ddfBROnFieldWord₃ (payload : Fin 9 → List Bool) (i : Fin 21) : List Bool :=
  (![[],payload 2,[],[],payload 4,[],payload 5,payload 3,
    [],payload 6,[],[],[],[],[],[],[],payload 0,payload 1,payload 7,payload 8] : Fin 21 → List Bool) i

private theorem ddfBROnFieldLane₃ (k : Nat) (hk : 0<k)
    (payload : Fin 9 → List Bool) (i : Fin 21) (v : Bool) :
    (residentDenseLoadReadyAt k hk payload).2
      ((residentDenseNumber k).symm (.inl (.inl i,v))).succ.succ=
      seedPlace ⟨[],ddfBROnFieldWord₃ payload i⟩ v := by
  change (ddf_on_origin CSLibDenseOperandPack
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldBankAt) k payload
      ((residentDenseNumber k).symm (.inl (.inl i,v)))=_
  rw [(ddf_on_origin CSLibDenseOperandPack
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldAddress)]
  rfl

private def ddfBROnBeforeIndex₃ : Fin 21 → Fin 10 :=
  ![0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,1,2,0,0]

private def ddfBROnAfterIndex₃ : Fin 21 → Fin 10 :=
  ![0,3,0,0,5,0,6,4,0,7,0,0,0,0,0,0,0,1,2,8,9]

/-- Only indices are inspected by the finite decision. -/
private theorem ddfBROnShape_index₃ : ∀ i : Fin 21,
    (if i=19 then 8 else if i=20 then 9 else if i=9 then 7
      else if i=7 then 4 else if i=4 then 5 else if i=1 then 3
      else ddfBROnBeforeIndex₃ i)=ddfBROnAfterIndex₃ i := by
  decide

private theorem ddfBROnShape_eval₃ {α : Type} (word : Fin 10 → α) (i : Fin 21) :
    (if i=19 then word 8 else if i=20 then word 9 else if i=9 then word 7
      else if i=7 then word 4 else if i=4 then word 5 else if i=1 then word 3
      else word (ddfBROnBeforeIndex₃ i))=word (ddfBROnAfterIndex₃ i) := by
  have E := congrArg word (ddfBROnShape_index₃ i)
  by_cases h19 : i=19
  · rw [ite_eq_left h19] at E ⊢
    exact E
  rw [ite_eq_right h19] at E ⊢
  by_cases h20 : i=20
  · rw [ite_eq_left h20] at E ⊢
    exact E
  rw [ite_eq_right h20] at E ⊢
  by_cases h9 : i=9
  · rw [ite_eq_left h9] at E ⊢
    exact E
  rw [ite_eq_right h9] at E ⊢
  by_cases h7 : i=7
  · rw [ite_eq_left h7] at E ⊢
    exact E
  rw [ite_eq_right h7] at E ⊢
  by_cases h4 : i=4
  · rw [ite_eq_left h4] at E ⊢
    exact E
  rw [ite_eq_right h4] at E ⊢
  by_cases h1 : i=1
  · rw [ite_eq_left h1] at E ⊢
    exact E
  rw [ite_eq_right h1] at E ⊢
  exact E

private def ddfBROnSlotValues₃ (rawR rawB seed prime : List Bool) (m a L : Nat) :
    Fin 10 → List Bool :=
  ![[],rawR,rawB,seed,prime,List.replicate (m+a) false,List.replicate L true,
    List.replicate m false,List.replicate (m+1) false,List.replicate (a-1) false]

private theorem ddfBROnVecCons₃ {α β : Type} {n : Nat}
    (f : α → β) (x : α) (xs : Fin n → α) :
    f ∘ Matrix.vecCons x xs = Matrix.vecCons (f x) (f ∘ xs) :=
  Fin.comp_cons f x xs

private theorem ddfBROnVecEmpty₃ {α β : Type} (f : α → β) :
    f ∘ (![] : Fin 0 → α) = (![] : Fin 0 → β) :=
  by
    funext i
    exact Fin.elim0 i

private theorem ddfBROnInletTable₃ (rawR rawB seed prime : List Bool) (m a L : Nat) :
    ddfBROnSlotValues₃ rawR rawB seed prime m a L ∘ ddfBROnBeforeIndex₃ =
      ddfBROnFieldWord₃ (denseFieldPayload rawR rawB [] [] [] (List.replicate L true) [] [] []) := by
  simp only [ddfBROnBeforeIndex₃,ddfBROnVecCons₃,ddfBROnVecEmpty₃]
  rfl

private theorem ddfBROnReadyTable₃ (rawR rawB seed prime : List Bool) (m a L : Nat) :
    ddfBROnSlotValues₃ rawR rawB seed prime m a L ∘ ddfBROnAfterIndex₃ =
      ddfBROnFieldWord₃ (denseFieldPayload rawR rawB seed prime
        (List.replicate (m+a) false) (List.replicate L true) (List.replicate m false)
        (List.replicate (m+1) false) (List.replicate (a-1) false)) := by
  simp only [ddfBROnAfterIndex₃,ddfBROnVecCons₃,ddfBROnVecEmpty₃]
  rfl

/-- Actual ordinary-pair update, with no numerical resident board in the proof. -/
private theorem ddfBROnShape_register₃ (k : Nat)
    (rawR rawB seed prime : List Bool) (m a L : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (j : Fin 21) (v : Bool)
    (Read : b (ddfBRWorkPair₃ k (j,v))=seedPlace ⟨[],ddfBROnFieldWord₃
      (denseFieldPayload rawR rawB [] [] [] (List.replicate L true) [] [] []) j⟩ v) :
    ddfBROnShape₃ k seed prime m a b (ddfBRWorkPair₃ k (j,v))=
      seedPlace ⟨[],ddfBROnFieldWord₃
        (denseFieldPayload rawR rawB seed prime (List.replicate (m+a) false)
          (List.replicate L true) (List.replicate m false) (List.replicate (m+1) false)
          (List.replicate (a-1) false)) j⟩ v := by
  let slot := ddfBROnSlotValues₃ rawR rawB seed prime m a L
  have B : ddfBROnFieldWord₃
      (denseFieldPayload rawR rawB [] [] [] (List.replicate L true) [] [] []) j=
      slot (ddfBROnBeforeIndex₃ j) :=
    (congrFun (ddfBROnInletTable₃ rawR rawB seed prime m a L) j).symm
  have A : ddfBROnFieldWord₃
      (denseFieldPayload rawR rawB seed prime (List.replicate (m+a) false)
        (List.replicate L true) (List.replicate m false) (List.replicate (m+1) false)
        (List.replicate (a-1) false)) j=slot (ddfBROnAfterIndex₃ j) :=
    (congrFun (ddfBROnReadyTable₃ rawR rawB seed prime m a L) j).symm
  rw [B] at Read
  rw [A]
  simp only [ddfBROnShape₃,ddfBROnWord_here₃,Read]
  exact ddfBROnShape_eval₃ (fun l => seedPlace ⟨[],slot l⟩ v) j

private theorem ddfBROnInstalledLoanEq₃ (k : Nat) (hk : 0<k) (src dst : Fin 9 → List Bool)
    (loan : Fin (toomRoleLoanCount k)) (v : Bool) :
    (residentDenseLoadReadyAt k hk src).2 ((residentDenseNumber k).symm (.inl (.inr loan,v))).succ.succ=
      (residentDenseLoadReadyAt k hk dst).2 ((residentDenseNumber k).symm (.inl (.inr loan,v))).succ.succ := by
  have Read (payload : Fin 9 → List Bool) :
      (residentDenseLoadReadyAt k hk payload).2 ((residentDenseNumber k).symm (.inl (.inr loan,v))).succ.succ=
        seedPlace ⟨[],[]⟩ v :=
    (ddf_on_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldAddress) k payload (.inr loan) v
  exact (Read src).trans (Read dst).symm

private theorem ddfBROnInstalledCarrierEq₃ (k : Nat) (hk : 0<k) (src dst : Fin 9 → List Bool)
    (carrier : ToomContinuationLane k ⊕ Unit) :
    (residentDenseLoadReadyAt k hk src).2 ((residentDenseNumber k).symm (.inr carrier)).succ.succ=
      (residentDenseLoadReadyAt k hk dst).2 ((residentDenseNumber k).symm (.inr carrier)).succ.succ := by
  have Read (payload : Fin 9 → List Bool) :
      (residentDenseLoadReadyAt k hk payload).2 ((residentDenseNumber k).symm (.inr carrier)).succ.succ=
        Tape.mk₁ [] :=
    (ddf_on_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldCarrier) k payload carrier
  exact (Read src).trans (Read dst).symm

/-- State equality for the actual setup bank. All entries come from one
raw inlet and the six physical destination writes, not another loader. -/
private theorem ddfBROnShape_eq₃ (k : Nat) (hk : 0<k)
    (rawR rawB seed prime : List Bool) (m a L : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (OnRaw : ∀ i, b ((warmDdfC0LoanPorts₃ k).address i)=
      (residentDenseLoadReadyAt k hk
        (denseFieldPayload rawR rawB [] [] [] (List.replicate L true) [] [] [])).2 i.succ.succ) :
    ∀ i, ddfBROnShape₃ k seed prime m a b ((warmDdfC0LoanPorts₃ k).address i)=
      (residentDenseLoadReadyAt k hk (denseFieldPayload rawR rawB seed prime
        (List.replicate (m+a) false) (List.replicate L true) (List.replicate m false)
        (List.replicate (m+1) false) (List.replicate (a-1) false))).2 i.succ.succ := by
  intro i
  obtain ⟨q,rfl⟩ := (residentDenseNumber k).symm.surjective i
  let src := denseFieldPayload rawR rawB [] [] [] (List.replicate L true) [] [] []
  let dst := denseFieldPayload rawR rawB seed prime (List.replicate (m+a) false)
    (List.replicate L true) (List.replicate m false) (List.replicate (m+1) false)
    (List.replicate (a-1) false)
  rcases q with ⟨l,v⟩ | carrier
  · rcases l with j | loan
    · have R := (OnRaw ((residentDenseNumber k).symm (.inl (.inl j,v)))).trans
        (ddfBROnFieldLane₃ k hk src j v)
      exact (ddfBROnShape_register₃ k rawR rawB seed prime m a L b j v R).trans
        (ddfBROnFieldLane₃ k hk dst j v).symm
    · let i := (residentDenseNumber k).symm (.inl (.inr loan,v))
      have Away (j : Fin 21) (u : Bool) : residentDenseNumber k i≠.inl (.inl j,u) := by
        dsimp only [i]
        rw [Equiv.apply_symm_apply]
        intro E
        have K := Sum.inl.inj E
        cases (congrArg (fun z : ResidentDenseLane k × Bool => z.1) K)
      exact (ddfBROnWord_nonregisterShape₃ k seed prime m a b i Away).trans
        ((OnRaw i).trans (ddfBROnInstalledLoanEq₃ k hk src dst loan v))
  · let i := (residentDenseNumber k).symm (.inr carrier)
    have Away (j : Fin 21) (v : Bool) : residentDenseNumber k i≠.inl (.inl j,v) := by
      dsimp only [i]
      rw [Equiv.apply_symm_apply]
      intro E
      cases E
    exact (ddfBROnWord_nonregisterShape₃ k seed prime m a b i Away).trans
      ((OnRaw i).trans (ddfBROnInstalledCarrierEq₃ k hk src dst carrier))

private def ddfBROnPadShift₃ (k : Nat) (d : Dir) (b : Fin (tapesR₀ k+1) → Tape Bool) :
    Fin (tapesR₀ k+1) → Tape Bool :=
  fun j => if j=ddfBRSetupBorrow₃ k 7 false ∨ j=ddfBRSetupBorrow₃ k 7 true
    then (b j).move d else b j

private theorem ddfBROnPadShift_at₃ (k : Nat) (d : Dir) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (v : Bool) : ddfBROnPadShift₃ k d b (ddfBRSetupBorrow₃ k 7 v)=
      (b (ddfBRSetupBorrow₃ k 7 v)).move d := by
  cases v <;> simp [ddfBROnPadShift₃]

private theorem ddfBROnPadShift_hold₃ (k : Nat) (d : Dir) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (j : Fin (tapesR₀ k+1)) (Away : ∀ v, j≠ddfBRSetupBorrow₃ k 7 v) :
    ddfBROnPadShift₃ k d b j=b j := by
  simp only [ddfBROnPadShift₃,Away,or_self,ite_false]

private theorem ddfBROnPadShift_back₃ (k : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (xs : List Bool) :
    ddfBROnPadShift₃ k .left (ddfBROnWord₃ k 20 xs (ddfBROnPadShift₃ k .right b))=
      ddfBROnWord₃ k 20 xs b := by
  funext j
  have E (v u : Bool) : ddfBRWorkPair₃ k (20,v)≠ddfBRSetupBorrow₃ k 7 u := by
    intro Eq
    have H := ddfBRWorkPair_low₃ k (20,v)
    rw [Eq,ddfBRSetupBorrowVal₃] at H
    omega
  by_cases q : j=ddfBRSetupBorrow₃ k 7 false ∨ j=ddfBRSetupBorrow₃ k 7 true
  · have H (v : Bool) : j≠ddfBRWorkPair₃ k (20,v) := by
      intro Eq
      rcases q with X | X
      · exact E v false (Eq.symm.trans X)
      · exact E v true (Eq.symm.trans X)
    simp only [ddfBROnPadShift₃,q,ite_true,ddfBROnWord₃,H,ite_false,Tape.move_right_left]
  · simp only [ddfBROnPadShift₃,q,ite_false,ddfBROnWord₃]

private theorem ddfBROnPadRight₃ (k : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool) (xs : List Bool)
    (H : ∀ v, b (ddfBRSetupBorrow₃ k 7 v)=seedPlace ⟨[],false::xs⟩ v) :
    (warmDdfBRSetup₃ k).step (.inl (3,.ready),b)=
      some (.inl (4,.copy),ddfBROnPadShift₃ k .right b) := by
  have A : (b (ddfBRSetupBorrow₃ k 7 false)).head=true := by rw [H]; rfl
  have B : (b (ddfBRSetupBorrow₃ k 7 true)).head=false := by rw [H]; rfl
  have C : (3 : Fin 5)≠4 := by decide
  simp only [FixedBitMultitape.step,warmDdfBRSetup₃,C,ite_false,ite_true,A,B,
    Bool.not_false,Bool.and_self,Option.map_some]
  refine congrArg some (Prod.ext rfl (funext fun j => ?_))
  simp only [ddfBRSetupPadMove₃,ddfBROnPadShift₃,Tape.write_self]
  by_cases J : j=ddfBRSetupBorrow₃ k 7 false ∨ j=ddfBRSetupBorrow₃ k 7 true
  · simp only [J,ite_true]
  · simp only [J,ite_false]

private theorem ddfBROnPadLeft₃ (k : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool) :
    (warmDdfBRSetup₃ k).step (.inl (4,.ready),b)=some (.inr (.inl .copy),ddfBROnPadShift₃ k .left b) := by
  simp only [FixedBitMultitape.step,warmDdfBRSetup₃,ite_true,Option.map_some]
  refine congrArg some (Prod.ext rfl (funext fun j => ?_))
  simp only [ddfBRSetupPadMove₃,ddfBROnPadShift₃,Tape.write_self]
  by_cases J : j=ddfBRSetupBorrow₃ k 7 false ∨ j=ddfBRSetupBorrow₃ k 7 true
  · simp only [J,ite_true]
  · simp only [J,ite_false]

private theorem ddfBROnPadSuffix₃ (k : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (xs : List Bool) (H : ∀ v, b (ddfBRSetupBorrow₃ k 7 v)=seedPlace ⟨[],false::xs⟩ v) (v : Bool) :
    ddfBROnPadShift₃ k .right b (ddfBRSetupBorrow₃ k 7 v)=seedPlace ⟨[false],xs⟩ v := by
  rw [ddfBROnPadShift_at₃,H]
  exact (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macSeedRight) [] xs false v

private theorem ddfBRSetupCopy_live₃ (k : Nat) (i : Fin 5) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (pre bits : List Bool)
    (Src : ∀ v, b (ddfBRSetupBorrow₃ k (ddfBRSetupOldRole i) v)=seedPlace ⟨pre,bits⟩ v)
    (Blank : ∀ v, b (ddfBRWorkPair₃ k (ddfBRSetupNewRole i,v))=seedPlace ⟨[],[]⟩ v)
    (Dummy : ∀ v, b (ddfBRWorkPair₃ k (0,v))=seedPlace ⟨[],[]⟩ v) :
    ∃ t≤2*(bits.length+1),
      (warmDdfBRSetup₃ k).run t (.inl (i,.copy),b)=
        (.inl (i,.ready),ddfBROnWord₃ k (ddfBRSetupNewRole i) bits b) := by
  let A := residentTapeMachine (ddfBRSetupCopyPorts₃ k i) denseMACUnframe
  let M := warmDdfBRSetup₃ k
  let fuel := 2*(bits.length+1)
  let start : FixedBitMultitape.Config DenseMACUnframePhase (tapesR₀ k+1) := (.copy,b)
  let f (z : FixedBitMultitape.Config DenseMACUnframePhase (tapesR₀ k+1)) :
      FixedBitMultitape.Config WarmDdfBRSetupPhase (tapesR₀ k+1) := (.inl (i,z.1),z.2)
  obtain ⟨Tag,Stop,Bank⟩ := ddfBRSetupCopy_effect₃ k i b pre bits Src Blank Dummy
  obtain ⟨t,T,Seen⟩ := A.runToHalt_of_run start fuel Stop
  obtain ⟨End,_,Live⟩ := A.runToHalt_spec _ _ _ _ Seen
  have Step {s z} (H : A.step s=some z) : M.step (f s)=some (f z) := by
    rcases s with ⟨q,b⟩
    cases q with
    | ready => change none=some z at H; cases H
    | copy =>
      unfold FixedBitMultitape.step at H ⊢
      change ((A.transition .copy (fun j => (b j).head)).map _).map _=some (f z)
      simpa only [Option.map_map,Option.map_some,Function.comp_def] using congrArg (Option.map f) H
    | back =>
      unfold FixedBitMultitape.step at H ⊢
      change ((A.transition .back (fun j => (b j).head)).map _).map _=some (f z)
      simpa only [Option.map_map,Option.map_some,Function.comp_def] using congrArg (Option.map f) H
  have Run := (ddf_on_origin CSLibDenseColdFirstRelay
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.live_prefix) A M f
      (fun H => Step H) t start Live
  refine ⟨t,T,?_⟩
  rw [Run,End]
  exact Prod.ext (congrArg (fun q => Sum.inl (i,q)) Tag) Bank

private theorem ddfBRSetupWidth_live₃ (k : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (pword : List Bool)
    (Src : ∀ v, b (ddfBRSetupBorrow₃ k 2 v)=seedPlace ⟨[],pword⟩ v)
    (Blank : ∀ v, b (ddfBRWorkPair₃ k (19,v))=seedPlace ⟨[],[]⟩ v) :
    ∃ t≤2*(pword.length+1),
      (warmDdfBRSetup₃ k).run t (.inr (.inl .copy),b)=
        (.inr (.inl .ready),ddfBROnWord₃ k 19 (List.replicate pword.length false) b) := by
  let A := residentTapeMachine (ddfBRSetupWidthPorts₃ k) (denseMACWidthFanout 1)
  let M := warmDdfBRSetup₃ k
  let fuel := 2*(pword.length+1)
  let start : FixedBitMultitape.Config DenseMACUnframePhase (tapesR₀ k+1) := (.copy,b)
  let f (z : FixedBitMultitape.Config DenseMACUnframePhase (tapesR₀ k+1)) :
      FixedBitMultitape.Config WarmDdfBRSetupPhase (tapesR₀ k+1) := (.inr (.inl z.1),z.2)
  obtain ⟨Tag,Stop,Bank⟩ := ddfBRSetupWidth_effect₃ k b pword Src Blank
  obtain ⟨t,T,Seen⟩ := A.runToHalt_of_run start fuel Stop
  obtain ⟨End,_,Live⟩ := A.runToHalt_spec _ _ _ _ Seen
  have Step {s z} (H : A.step s=some z) : M.step (f s)=some (f z) := by
    rcases s with ⟨q,b⟩
    cases q with
    | ready => change none=some z at H; cases H
    | copy =>
      unfold FixedBitMultitape.step at H ⊢
      change ((A.transition .copy (fun j => (b j).head)).map _).map _=some (f z)
      simpa only [Option.map_map,Option.map_some,Function.comp_def] using congrArg (Option.map f) H
    | back =>
      unfold FixedBitMultitape.step at H ⊢
      change ((A.transition .back (fun j => (b j).head)).map _).map _=some (f z)
      simpa only [Option.map_map,Option.map_some,Function.comp_def] using congrArg (Option.map f) H
  have Run := (ddf_on_origin CSLibDenseColdFirstRelay
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.live_prefix) A M f
      (fun H => Step H) t start Live
  refine ⟨t,T,?_⟩
  rw [Run,End]
  exact Prod.ext (congrArg (fun q => Sum.inr (Sum.inl q)) Tag) Bank

private theorem ddfBROnWord_loan₃ (k : Nat) (i : Fin 21) (xs : List Bool)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (j : Fin 8) (v : Bool) :
    ddfBROnWord₃ k i xs b (ddfBRSetupBorrow₃ k j v)=b (ddfBRSetupBorrow₃ k j v) := by
  apply ddfBROnWord_outer₃
  rw [ddfBRSetupBorrowVal₃]
  omega

private theorem ddfBROnPadShift_work₃ (k : Nat) (d : Dir)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (x : Fin 21 × Bool) :
    ddfBROnPadShift₃ k d b (ddfBRWorkPair₃ k x)=b (ddfBRWorkPair₃ k x) := by
  apply ddfBROnPadShift_hold₃
  intro v E
  have H := ddfBRWorkPair_low₃ k x
  rw [E,ddfBRSetupBorrowVal₃] at H
  omega

private theorem ddfBROnCopyGo₃ (k : Nat) (j : Fin 5) (H : j.val<3)
    (b : Fin (tapesR₀ k+1) → Tape Bool) :
    (warmDdfBRSetup₃ k).run 1 (.inl (j,.ready),b)=
      (.inl (⟨j.val+1,by omega⟩,.copy),b) := by
  have A : j≠4 := fun E => by subst j; omega
  have B : j≠3 := fun E => by subst j; omega
  have C : j.val+1<5 := by omega
  simp only [FixedBitMultitape.run,FixedBitMultitape.advance,FixedBitMultitape.step,
    warmDdfBRSetup₃,A,B,ite_false,dite_eq_left C,Option.map_some,Option.getD_some,Tape.write_self]

private theorem ddfBROnWidthGo₃ (k : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool) :
    (warmDdfBRSetup₃ k).run 1 (.inr (.inl .ready),b)=(.inr (.inr (.pack (.left .choose))),b) := by
  simp [FixedBitMultitape.run,FixedBitMultitape.advance,FixedBitMultitape.step,warmDdfBRSetup₃,
    Tape.write_self]

/-- The selected setup produces the exact native pack inlet on its original
board. Its raw inlet is the prior actual R/lc(g)/count receipt with all
other C0 lanes still clean; its five source words remain literal old loans. -/
theorem mountedWarmDdfBRSetup_on₃ (k : Nat) (hk : 0<k)
    (b : Fin (tapesR₀ k+1) → Tape Bool)
    (rawR rawB seed prime : List Bool) (m a L : Nat) (Pos : 0<a)
    (SeedWidth : seed.length=m+a) (PrimeWidth : prime.length=m+1)
    (Raw : ∀ i, b ((warmDdfC0LoanPorts₃ k).address i)=
      (residentDenseLoadReadyAt k hk
        (denseFieldPayload rawR rawB [] [] [] (List.replicate L true) [] [] [])).2 i.succ.succ)
    (Loans : ∀ i : Fin 5, ∀ v, b (ddfBRSetupBorrow₃ k (ddfBRSetupOldRole i) v)=
      seedPlace ⟨[],(![seed,List.replicate (m+a) false,prime,List.replicate m false,
        List.replicate a false] : Fin 5 → List Bool) i⟩ v) :
    let M := warmDdfBRSetup₃ k
    ∃ (t : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      t≤warmDdfBRSetupRows m a ∧
      M.run t (.inl (0,.copy),b)=(.inr (.inr (.pack (.left .choose))),out) ∧
      (∀ i, out ((warmDdfC0LoanPorts₃ k).address i)=
        (residentDenseLoadReadyAt k hk (denseFieldPayload rawR rawB seed prime
          (List.replicate (m+a) false) (List.replicate L true) (List.replicate m false)
          (List.replicate (m+1) false) (List.replicate (a-1) false))).2 i.succ.succ) ∧
      ∀ j, engineSpan k≤j.val → out j=b j := by
  intro M
  let w := List.replicate (m+a) false
  let ow := List.replicate m false
  let pad := List.replicate (a-1) false
  let b1 := ddfBROnWord₃ k 1 seed b
  let b2 := ddfBROnWord₃ k 4 w b1
  let b3 := ddfBROnWord₃ k 7 prime b2
  let b4 := ddfBROnWord₃ k 9 ow b3
  let b4r := ddfBROnPadShift₃ k .right b4
  let b5 := ddfBROnWord₃ k 20 pad b4r
  let b6 := ddfBROnPadShift₃ k .left b5
  let b7 := ddfBROnWord₃ k 19 (List.replicate (m+1) false) b6
  have B0 (j : Fin 21) (H6 : j≠6) (H17 : j≠17) (H18 : j≠18) (v : Bool) :
      b (ddfBRWorkPair₃ k (j,v))=seedPlace ⟨[],[]⟩ v := by
    have H := Raw ((residentDenseNumber k).symm (.inl (.inl j,v)))
    rw [ddfBROnFieldLane₃] at H
    fin_cases j <;> first | exact (H6 rfl).elim | exact (H17 rfl).elim |
      exact (H18 rfl).elim | exact H
  obtain ⟨t0,T0,R0⟩ := ddfBRSetupCopy_live₃ k 0 b [] seed (Loans 0)
    (B0 1 (by decide) (by decide) (by decide)) (B0 0 (by decide) (by decide) (by decide))
  obtain ⟨t1,T1,R1⟩ := ddfBRSetupCopy_live₃ k 1 b1 [] w
    (by intro v; simpa [b1,ddfBROnWord_loan₃] using Loans 1 v)
    (by
      intro v
      change b1 (ddfBRWorkPair₃ k (4,v))=_
      simpa [b1,ddfBROnWord_here₃] using B0 4 (by decide) (by decide) (by decide) v)
    (by intro v; simpa [b1,ddfBROnWord_here₃] using B0 0 (by decide) (by decide) (by decide) v)
  obtain ⟨t2,T2,R2⟩ := ddfBRSetupCopy_live₃ k 2 b2 [] prime
    (by intro v; simpa [b1,b2,ddfBROnWord_loan₃] using Loans 2 v)
    (by
      intro v
      change b2 (ddfBRWorkPair₃ k (7,v))=_
      simpa [b1,b2,ddfBROnWord_here₃] using B0 7 (by decide) (by decide) (by decide) v)
    (by intro v; simpa [b1,b2,ddfBROnWord_here₃] using B0 0 (by decide) (by decide) (by decide) v)
  obtain ⟨t3,T3,R3⟩ := ddfBRSetupCopy_live₃ k 3 b3 [] ow
    (by intro v; simpa [b1,b2,b3,ddfBROnWord_loan₃] using Loans 3 v)
    (by
      intro v
      change b3 (ddfBRWorkPair₃ k (9,v))=_
      simpa [b1,b2,b3,ddfBROnWord_here₃] using B0 9 (by decide) (by decide) (by decide) v)
    (by intro v; simpa [b1,b2,b3,ddfBROnWord_here₃] using B0 0 (by decide) (by decide) (by decide) v)
  have PE : List.replicate a false=false::pad := by
    cases a with
    | zero => omega
    | succ a => simp only [pad, Nat.succ_sub_one,List.replicate_succ]
  have Pad (v : Bool) : b4 (ddfBRSetupBorrow₃ k 7 v)=seedPlace ⟨[],false::pad⟩ v := by
    have L4 : b (ddfBRSetupBorrow₃ k 7 v)=seedPlace ⟨[],List.replicate a false⟩ v := Loans 4 v
    simpa [b1,b2,b3,b4,ddfBROnWord_loan₃,PE] using L4
  obtain ⟨t4,T4,R4⟩ := ddfBRSetupCopy_live₃ k 4 b4r [false] pad
    (ddfBROnPadSuffix₃ k b4 pad Pad)
    (by
      intro v
      change b4r (ddfBRWorkPair₃ k (20,v))=_
      simpa [b4r,b1,b2,b3,b4,ddfBROnPadShift_work₃,ddfBROnWord_here₃] using
        B0 20 (by decide) (by decide) (by decide) v)
    (by intro v; simpa [b4r,b1,b2,b3,b4,ddfBROnPadShift_work₃,ddfBROnWord_here₃] using
      B0 0 (by decide) (by decide) (by decide) v)
  have Back : b6=ddfBROnWord₃ k 20 pad b4 := ddfBROnPadShift_back₃ k b4 pad
  obtain ⟨t5,T5,R5⟩ := ddfBRSetupWidth_live₃ k b6 prime
    (by
      intro v
      rw [Back]
      have L2 : b (ddfBRSetupBorrow₃ k 2 v)=seedPlace ⟨[],prime⟩ v := Loans 2 v
      simpa [b1,b2,b3,b4,ddfBROnWord_loan₃] using L2)
    (by intro v; rw [Back]; simpa [b1,b2,b3,b4,ddfBROnWord_here₃] using
      B0 19 (by decide) (by decide) (by decide) v)
  change M.run t0 (.inl (0,.copy),b)=(.inl (0,.ready),b1) at R0
  change M.run t1 (.inl (1,.copy),b1)=(.inl (1,.ready),b2) at R1
  change M.run t2 (.inl (2,.copy),b2)=(.inl (2,.ready),b3) at R2
  change M.run t3 (.inl (3,.copy),b3)=(.inl (3,.ready),b4) at R3
  change M.run t4 (.inl (4,.copy),b4r)=(.inl (4,.ready),b5) at R4
  let b7raw := ddfBROnWord₃ k 19 (List.replicate prime.length false) b6
  change M.run t5 (.inr (.inl .copy),b6)=(.inr (.inl .ready),b7raw) at R5
  have Go0 : M.run 1 (.inl (0,.ready),b1)=(.inl (1,.copy),b1) :=
    ddfBROnCopyGo₃ k 0 (by decide) b1
  have Go1 : M.run 1 (.inl (1,.ready),b2)=(.inl (2,.copy),b2) :=
    ddfBROnCopyGo₃ k 1 (by decide) b2
  have Go2 : M.run 1 (.inl (2,.ready),b3)=(.inl (3,.copy),b3) :=
    ddfBROnCopyGo₃ k 2 (by decide) b3
  have Go3 : M.run 1 (.inl (3,.ready),b4)=(.inl (4,.copy),b4r) := by
    change (M.step (.inl (3,.ready),b4)).getD _=_
    rw [ddfBROnPadRight₃ k b4 pad Pad]
    rfl
  have Go4 : M.run 1 (.inl (4,.ready),b5)=(.inr (.inl .copy),b6) := by
    change (M.step (.inl (4,.ready),b5)).getD
      ((.inl (4,.ready),b5) : FixedBitMultitape.Config WarmDdfBRSetupPhase (tapesR₀ k+1))=_
    rw [ddfBROnPadLeft₃ k b5]; rfl
  have Go5 : M.run 1 (.inr (.inl .ready),b7raw)=(.inr (.inr (.pack (.left .choose))),b7raw) :=
    ddfBROnWidthGo₃ k b7raw
  have WidthEq : b7raw=b7 := by
    change ddfBROnWord₃ k 19 (List.replicate prime.length false) b6=
      ddfBROnWord₃ k 19 (List.replicate (m+1) false) b6
    rw [PrimeWidth]
  let t := t0+1+t1+1+t2+1+t3+1+t4+1+t5+1
  have Run : M.run t (.inl (0,.copy),b)=(.inr (.inr (.pack (.left .choose))),b7) := by
    dsimp only [t]
    repeat rw [FixedBitMultitape.run_add]
    rw [R0,Go0,R1,Go1,R2,Go2,R3,Go3,R4,Go4,R5,Go5,WidthEq]
  have H7 : b7=ddfBROnShape₃ k seed prime m a b := by
    change ddfBROnWord₃ k 19 (List.replicate (m+1) false) b6=_
    rw [Back]; rfl
  refine ⟨t,b7,?_,Run,?_,?_⟩
  · simp only [w,ow,pad,List.length_replicate,SeedWidth,PrimeWidth] at T0 T1 T2 T3 T4 T5
    dsimp only [t,warmDdfBRSetupRows]
    omega
  · rw [H7]
    exact ddfBROnShape_eq₃ k hk rawR rawB seed prime m a L b Raw
  · intro j J
    rw [H7]
    simp only [ddfBROnShape₃,ddfBROnWord_outer₃ _ _ _ _ _ J]

private theorem ddfBRSetupPack_run₃ (k : Nat) (i : Nat)
    (s : FixedBitMultitape.Config (DenseInvokePhase Unit) (tapesR₀ k+1)) :
    let A := residentTapeMachine (warmDdfC0LoanPorts₃ k) (denseMACPackEntryOnly k)
    let out := A.run i s
    (warmDdfBRSetup₃ k).run i (.inr (.inr s.1),s.2)=(.inr (.inr out.1),out.2) := by
  intro A
  let f (z : FixedBitMultitape.Config (DenseInvokePhase Unit) (tapesR₀ k+1)) :
      FixedBitMultitape.Config WarmDdfBRSetupPhase (tapesR₀ k+1) := (.inr (.inr z.1),z.2)
  have S (z) : (warmDdfBRSetup₃ k).step (f z)=(A.step z).map f := by
    rcases z with ⟨q,b⟩
    simp only [f,A,FixedBitMultitape.step,warmDdfBRSetup₃,Option.map_map,Function.comp_def]
  change (warmDdfBRSetup₃ k).run i (f s)=f (A.run i s)
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    cases E : A.step s <;>
      simp only [FixedBitMultitape.run,FixedBitMultitape.advance,S,E,Option.map_none,
        Option.map_some,Option.getD_none,Option.getD_some,ih]

/-- End at the packed-ready local controller and authenticate precisely
the board it will offer to the native product. There is no arithmetic,
new field loading, repeated raw capture, or second pack. -/
theorem mountedWarmDdfBRSetup_readyWithRightSpent₃ (k : Nat) (hk : 0<k)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (xs ys : List (List Bool))
    (seed prime : List Bool) (m a L : Nat) (Pos : 0<a)
    (SeedWidth : seed.length=m+a) (PrimeWidth : prime.length=m+1)
    (Raw : ∀ i, b ((warmDdfC0LoanPorts₃ k).address i)=
      (residentDenseLoadReadyAt k hk
        (denseFieldPayload xs.flatten ys.flatten [] [] [] (List.replicate L true) [] [] [])).2 i.succ.succ)
    (Loans : ∀ i : Fin 5, ∀ v, b (ddfBRSetupBorrow₃ k (ddfBRSetupOldRole i) v)=
      seedPlace ⟨[],(![seed,List.replicate (m+a) false,prime,List.replicate m false,
        List.replicate a false] : Fin 5 → List Bool) i⟩ v)
    (ShapeX : ∀ bits ∈ xs, bits.length=m+1) (ShapeY : ∀ bits ∈ ys, bits.length=m+1) :
    let px := radixPadded (a-1) xs
    let py := radixPadded (a-1) ys
    let active := (ddf_on_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentEntryAt) k hk
      (residentOperandFields px py seed prime (m+a) L m)
    ∃ (t : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      t≤warmDdfBRSetupRows m a+(residentDensePackingBudget (m+1) (a-1) xs.length ys.length+1) ∧
      (warmDdfBRSetup₃ k).runToHalt t (.inl (0,.copy),b)=
        some (t,(.inr (.inr (.compute ())),out)) ∧
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => out ((warmDdfC0LoanPorts₃ k).address j))=active ∧
      (∀ j, engineSpan k≤j.val → out j=b j) ∧
      ∀ v, out (ddfBRWorkPair₃ k (18,v))=prepackedWordTape ys.flatten.reverse [] v := by
  intro px py active
  obtain ⟨t,prepared,T,Reached,On,Held⟩ := mountedWarmDdfBRSetup_on₃ k hk b xs.flatten ys.flatten
    seed prime m a L Pos SeedWidth PrimeWidth Raw Loans
  let P := warmDdfC0LoanPorts₃ k
  let B := fun i => prepared (P.address i)
  let A := residentTapeMachine P (denseMACPackEntryOnly k)
  let M := warmDdfBRSetup₃ k
  obtain ⟨i,packed,I,Pack,Ready,Spent⟩ := mountedDenseMACPackEntryOnly_ready_withRightSpent (k:=k) hk B xs ys
    seed prime (List.replicate (m+1) false) (List.replicate (a-1) false) (m+a) L m On
    (by simpa only [List.length_replicate] using ShapeX) (by simpa only [List.length_replicate] using ShapeY)
    (by simp only [List.length_replicate]; omega)
  let dst := A.run i (.pack (.left .choose),prepared)
  obtain ⟨E,Frame⟩ := residentTapeRun P (denseMACPackEntryOnly k)
    (.pack (.left .choose),prepared) i
  have View : residentTapeView P dst=(.compute (),packed) :=
    E.trans ((denseMACPackEntryOnly k).runToHalt_spec _ _ _ _ Pack).1
  have Tag : dst.1=.compute () := congrArg Prod.fst View
  have All : M.run (t+i) (.inl (0,.copy),b)=(.inr (.inr (.compute ())),dst.2) := by
    rw [FixedBitMultitape.run_add,Reached]
    have K := ddfBRSetupPack_run₃ k i (.pack (.left .choose),prepared)
    change M.run i (.inr (.inr (.pack (.left .choose))),prepared)=(.inr (.inr dst.1),dst.2) at K
    rw [K,Tag]
  have Done : M.step (M.run (t+i) (.inl (0,.copy),b))=none := by
    rw [All]
    rfl
  obtain ⟨clock,Clock,Got⟩ := M.runToHalt_of_run (.inl (0,.copy),b) (t+i) Done
  rw [All] at Got
  have First := (ddf_on_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel)
    M (.inl (0,.copy),b) (.inr (.inr (.compute ())),dst.2) (t+i) clock Got
  have Bind : (fun j => dst.2 (P.address j))=packed := congrArg Prod.snd View
  refine ⟨clock,dst.2,Clock.trans (Nat.add_le_add T ?_),First,?_,?_,?_⟩
  · simpa only [List.length_replicate] using I
  · change residentTapeView (residentDenseInclusion k) (active.1,fun j => dst.2 (P.address j))=active
    rw [Bind]
    simpa only [List.length_replicate] using Ready
  · intro j J
    have D : P.select j=none := by
      cases C : P.select j with
      | none => rfl
      | some v =>
        have Eq := P.exactSelect _ _ C
        have K := congrArg Fin.val Eq
        change (warmDdfC0WorkAddress₃ k v).val=j.val at K
        rw [warmDdfC0WorkAddress_value₃] at K
        have H := v.isLt
        change residentDenseTapeCount k+2≤j.val at J
        omega
    exact (Frame j D).trans (Held j J)
  · intro v
    change (fun j => dst.2 (P.address j)) ((residentDenseNumber k).symm (.inl (.inl 18,v)))=_
    rw [Bind]
    exact Spent v

/-- The legacy readback from the same stronger physical witness. -/
theorem mountedWarmDdfBRSetup_ready₃ (k : Nat) (hk : 0<k)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (xs ys : List (List Bool))
    (seed prime : List Bool) (m a L : Nat) (Pos : 0<a)
    (SeedWidth : seed.length=m+a) (PrimeWidth : prime.length=m+1)
    (Raw : ∀ i, b ((warmDdfC0LoanPorts₃ k).address i)=
      (residentDenseLoadReadyAt k hk
        (denseFieldPayload xs.flatten ys.flatten [] [] [] (List.replicate L true) [] [] [])).2 i.succ.succ)
    (Loans : ∀ i : Fin 5, ∀ v, b (ddfBRSetupBorrow₃ k (ddfBRSetupOldRole i) v)=
      seedPlace ⟨[],(![seed,List.replicate (m+a) false,prime,List.replicate m false,
        List.replicate a false] : Fin 5 → List Bool) i⟩ v)
    (ShapeX : ∀ bits ∈ xs, bits.length=m+1) (ShapeY : ∀ bits ∈ ys, bits.length=m+1) :
    let px := radixPadded (a-1) xs
    let py := radixPadded (a-1) ys
    let active := (ddf_on_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentEntryAt) k hk
      (residentOperandFields px py seed prime (m+a) L m)
    ∃ (t : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      t≤warmDdfBRSetupRows m a+(residentDensePackingBudget (m+1) (a-1) xs.length ys.length+1) ∧
      (warmDdfBRSetup₃ k).runToHalt t (.inl (0,.copy),b)=
        some (t,(.inr (.inr (.compute ())),out)) ∧
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => out ((warmDdfC0LoanPorts₃ k).address j))=active ∧
      ∀ j, engineSpan k≤j.val → out j=b j := by
  dsimp only
  obtain ⟨t,out,T,Run,Ready,Frame,_⟩ :=
    mountedWarmDdfBRSetup_readyWithRightSpent₃ k hk b xs ys seed prime m a L Pos SeedWidth
      PrimeWidth Raw Loans ShapeX ShapeY
  exact ⟨t,out,T,Run,Ready,Frame⟩

private theorem ddfBRRawAvoid₃ (k : Nat) (a : Fin (tapesR₀ k+1))
    (Src : ∀ side v, ddfBRSourcePair₃ k (side,v)≠a)
    (Work : ∀ (i : Fin 21) v, (i=6 ∨ i=17 ∨ i=18) → ddfBRWorkPair₃ k (i,v)≠a) :
    (ddfBRUnframePorts₃ k).select a=none ∧ (ddfBRLeadPorts₃ k).select a=none := by
  constructor
  · cases E : (ddfBRUnframePorts₃ k).select a with
    | none => rfl
    | some j =>
      have K := (ddfBRUnframePorts₃ k).exactSelect _ _ E
      let q := ddfBRUnframeNumber j
      have J : seedPort q.1 q.2=j := ddfBRUnframeNumber.symm_apply_apply j
      rw [←J,ddfBRUnframeAt₃] at K
      generalize q.2=v at K
      generalize q.1=i at K
      fin_cases i
      · exact (Src true v K).elim
      · exact (Work 17 v (Or.inr (Or.inl rfl)) K).elim
      · exact (Work 6 v (Or.inl rfl) K).elim
  · cases E : (ddfBRLeadPorts₃ k).select a with
    | none => rfl
    | some j =>
      have K := (ddfBRLeadPorts₃ k).exactSelect _ _ E
      let q := ddfBRLeadNumber j
      have J : macComparePort q.1 q.2=j := ddfBRLeadNumber.symm_apply_apply j
      rw [←J,ddfBRLeadAt₃] at K
      generalize q.2=v at K
      generalize q.1=side at K
      cases side
      · exact (Src false v K).elim
      · exact (Work 18 v (Or.inr (Or.inr rfl)) K).elim

private theorem ddfBRRawAvoidCore₃ (k : Nat) (j : Fin (residentDenseTapeCount k))
    (H : ∀ (i : Fin 21) v, (i=6 ∨ i=17 ∨ i=18) →
      residentDenseNumber k j≠.inl (.inl i,v)) :
    let a := (warmDdfC0LoanPorts₃ k).address j
    (ddfBRUnframePorts₃ k).select a=none ∧ (ddfBRLeadPorts₃ k).select a=none := by
  intro a
  apply ddfBRRawAvoid₃
  · intro side v E
    have X : a.val<engineSpan k := by
      change (warmDdfC0WorkAddress₃ k j).val<engineSpan k
      rw [warmDdfC0WorkAddress_value₃]
      unfold engineSpan
      have J := j.isLt
      omega
    rw [←E] at X
    exact (not_lt_of_ge (ddfBRSourcePair_high₃ k (side,v))) X
  · intro i v I E
    let l := (residentDenseNumber k).symm (.inl (.inl i,v))
    have Sel := (warmDdfC0LoanPorts₃ k).selected l
    change (warmDdfC0LoanPorts₃ k).address l=(warmDdfC0LoanPorts₃ k).address j at E
    rw [E,(warmDdfC0LoanPorts₃ k).selected j] at Sel
    exact H i v I ((congrArg (residentDenseNumber k) (Option.some.inj Sel)).trans
      ((residentDenseNumber k).apply_symm_apply _))

private theorem ddfBRRawAvoidBorrow₃ (k : Nat) (j : Fin 8) (v : Bool) :
    let a := ddfBRSetupBorrow₃ k j v
    (ddfBRUnframePorts₃ k).select a=none ∧ (ddfBRLeadPorts₃ k).select a=none := by
  intro a
  apply ddfBRRawAvoid₃
  · intro side u E
    have H := congrArg Fin.val E
    change (ddfBRSourcePair₃ k (side,u)).val=(ddfBRSetupBorrow₃ k j v).val at H
    rw [ddfBRSetupBorrowVal₃] at H
    have J := j.isLt
    cases side <;> cases u <;> cases v
    · change 3*engineSpan k+29=3*engineSpan k+(2*j.val+0) at H; omega
    · change 3*engineSpan k+29=3*engineSpan k+(2*j.val+1) at H; omega
    · change 3*engineSpan k+30=3*engineSpan k+(2*j.val+0) at H; omega
    · change 3*engineSpan k+30=3*engineSpan k+(2*j.val+1) at H; omega
    · change tapes₃ k+0=3*engineSpan k+(2*j.val+0) at H
      simp only [tapes₃,tapes,tapeCount] at H; omega
    · change tapes₃ k+0=3*engineSpan k+(2*j.val+1) at H
      simp only [tapes₃,tapes,tapeCount] at H; omega
    · change tapes₃ k+1=3*engineSpan k+(2*j.val+0) at H
      simp only [tapes₃,tapes,tapeCount] at H; omega
    · change tapes₃ k+1=3*engineSpan k+(2*j.val+1) at H
      simp only [tapes₃,tapes,tapeCount] at H; omega
  · intro i u _ E
    have H := ddfBRWorkPair_low₃ k (i,u)
    rw [E] at H
    change (ddfBRSetupBorrow₃ k j v).val<engineSpan k at H
    rw [ddfBRSetupBorrowVal₃] at H
    omega

/-- Only the three actual produced native registers are occupied. The
original clean bank and the observed raw readbacks supply the exact
nine-field comparison, and the old outer loans are literal frame. -/
private theorem ddfHGRaw_fieldImage₃ (k : Nat) (hk : 0<k)
    (out : Fin (tapesR₀ k+1) → Tape Bool) (x y : List Bool) (L : Nat)
    (X : ∀ v, out (ddfBRWorkPair₃ k (17,v))=seedPlace ⟨[],x⟩ v)
    (C : ∀ v, out (ddfBRWorkPair₃ k (6,v))=seedPlace ⟨[],List.replicate L true⟩ v)
    (Y : ∀ v, out (ddfBRWorkPair₃ k (18,v))=seedPlace ⟨[],y⟩ v)
    (Blank : ∀ i, (∀ j v, (j=6 ∨ j=17 ∨ j=18) →
          residentDenseNumber k i≠.inl (.inl j,v)) →
      out ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ []) :
    ∀ i, out ((warmDdfC0LoanPorts₃ k).address i)=
      (residentDenseLoadReadyAt k hk
        (denseFieldPayload x y [] [] [] (List.replicate L true) [] [] [])).2 i.succ.succ := by
  intro i
  let num := residentDenseNumber k
  rcases E : num i with ⟨l,v⟩ | carrier
  · rcases l with j | loan
    · have J : num.symm (.inl (.inl j,v))=i :=
        (congrArg num.symm E.symm).trans (num.symm_apply_apply i)
      rw [←J,ddfBROnFieldLane₃]
      change out (ddfBRWorkPair₃ k (j,v))=_
      by_cases Z6 : j=6
      · subst j; exact C v
      by_cases Z17 : j=17
      · subst j; exact X v
      by_cases Z18 : j=18
      · subst j; exact Y v
      have H (l : Fin 21) (u : Bool) (A : l=6 ∨ l=17 ∨ l=18) :
          num i≠.inl (.inl l,u) := by
        intro K
        have Eq := Sum.inl.inj (E.symm.trans K)
        have P := Sum.inl.inj (congrArg Prod.fst Eq)
        rcases A with A | A | A
        · exact Z6 (P.trans A)
        · exact Z17 (P.trans A)
        · exact Z18 (P.trans A)
      have W := Blank i H
      rw [←J] at W
      change out (ddfBRWorkPair₃ k (j,v))=Tape.mk₁ [] at W
      fin_cases j <;> first | exact (Z6 rfl).elim | exact (Z17 rfl).elim |
        exact (Z18 rfl).elim | exact W
    · have H (j : Fin 21) (u : Bool) : num i≠.inl (.inl j,u) := by rw [E]; simp
      rw [Blank i (fun j u _ => H j u)]
      have J : num.symm (.inl (.inr loan,v))=i :=
        (congrArg num.symm E.symm).trans (num.symm_apply_apply i)
      rw [←J]
      change Tape.mk₁ []=(ddf_on_origin CSLibDenseOperandPack
        PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldBankAt) k _
        (num.symm (.inl (.inr loan,v)))
      rw [(ddf_on_origin CSLibDenseOperandPack
        PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldAddress)]
      rfl
  · have H (j : Fin 21) (v : Bool) : num i≠.inl (.inl j,v) := by rw [E]; simp
    rw [Blank i (fun j v _ => H j v)]
    have J : num.symm (.inr carrier)=i :=
      (congrArg num.symm E.symm).trans (num.symm_apply_apply i)
    rw [←J]
    change Tape.mk₁ []=(ddf_on_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldBankAt) k _
      (num.symm (.inr carrier))
    rw [(ddf_on_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldCarrier)]

/-- The legacy raw input uses its original frame and original clean loan. -/
theorem warmDdfBRRaw_fieldImage₃ (k : Nat) (hk : 0<k)
    (b out : Fin (tapesR₀ k+1) → Tape Bool) (x y : List Bool) (L : Nat)
    (Blank : ∀ i, b ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ [])
    (X : ∀ v, out (ddfBRWorkPair₃ k (17,v))=seedPlace ⟨[],x⟩ v)
    (C : ∀ v, out (ddfBRWorkPair₃ k (6,v))=seedPlace ⟨[],List.replicate L true⟩ v)
    (Y : ∀ v, out (ddfBRWorkPair₃ k (18,v))=seedPlace ⟨[],y⟩ v)
    (Keep : ∀ a, (ddfBRUnframePorts₃ k).select a=none → (ddfBRLeadPorts₃ k).select a=none →
      out a=b a) :
    (∀ i, out ((warmDdfC0LoanPorts₃ k).address i)=
      (residentDenseLoadReadyAt k hk
        (denseFieldPayload x y [] [] [] (List.replicate L true) [] [] [])).2 i.succ.succ) ∧
    ∀ j v, out (ddfBRSetupBorrow₃ k j v)=b (ddfBRSetupBorrow₃ k j v) := by
  refine ⟨ddfHGRaw_fieldImage₃ k hk out x y L X C Y ?_,
    fun j v => Keep _ (ddfBRRawAvoidBorrow₃ k j v).1 (ddfBRRawAvoidBorrow₃ k j v).2⟩
  intro i H
  have V := ddfBRRawAvoidCore₃ k i H
  exact (Keep _ V.1 V.2).trans (Blank i)

private abbrev ddfBRSubXPorts₃ :=
  ddf_on_origin CSLibDenseColdFirstRelay
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.ColdFinalRelay.ddfSubXPorts₃

private def ddfBRSubXNumber : Fin 8 ≃ (Fin 4 × Bool) :=
  (finProdFinEquiv (m:=4) (n:=2)).symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

private theorem ddfBRSubXLoanAway₃ (k : Nat) (j : Fin 8) (v : Bool) (J : j≠2) :
    (ddfBRSubXPorts₃ k).select (oldAddress (oldAddress (loanAtIndex k j v)))=none := by
  let a := oldAddress (oldAddress (loanAtIndex k j v))
  change (ddfBRSubXPorts₃ k).select a=none
  cases E : (ddfBRSubXPorts₃ k).select a with
  | none => rfl
  | some i =>
    have H := (ddfBRSubXPorts₃ k).exactSelect a i E
    let q := ddfBRSubXNumber i
    have H0 : coldSubPort q.1 q.2=i := ddfBRSubXNumber.symm_apply_apply i
    rw [←H0,(ddf_on_origin CSLibDenseColdFirstRelay
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.ColdFinalRelay.ddfSubXPort_at₃)] at H
    let offs : Fin 4 → Nat := ![29,33,4,31]
    have Val (i : Fin 4) (u : Bool) : (address₃ k ((![4,6,3,5] : Fin 4 → Fin 7) i) u).val=
        3*engineSpan k+(offs i+(if u then 1 else 0)) := by
      fin_cases i <;> cases u <;> rfl
    have A : a.val=3*engineSpan k+(2*j.val+(if v then 1 else 0)) := by cases v <;> rfl
    have K := congrArg Fin.val H
    rw [Val,A] at K
    have Off (i : Fin 4) : offs i=4 ∨ 29≤offs i := by fin_cases i <;> decide
    have I := j.isLt
    have N : j.val≠2 := fun h => J (Fin.ext h)
    have U : (if q.2 then 1 else 0)≤1 := by cases q.2 <;> decide
    have V : (if v then 1 else 0)≤1 := by cases v <;> decide
    rcases Off q.1 with h | h <;> omega

/-- Turn the old warm carry loan receipts into the five actual setup
sources. DDF restores the original p head explicitly; its generic
off-image frame is used only for the other four loans. Comparison, the
narrow sweep, and the raw producer do not change any of these owners. -/
theorem warmDdfBRSetupLoans_from_carry₃ {k m a p : Nat}
    (ready trimmed : Fin (tapes₃ k) → Tape Bool) (compared : Fin (tapesR₀ k) → Tape Bool)
    (swept raw : Fin (tapesR₀ k+1) → Tape Bool) (Bword counter : List Bool)
    (Old : originalLoanHeads k
      ![Bword,canonicalBits (m+a) (2^(m+a)/p),canonicalBits (m+1) p,List.replicate (m+a) false,
        counter,List.replicate m false,List.replicate m false,List.replicate a false]
      (fun l => ready (oldAddress (oldAddress l))))
    (Prime : ∀ v, trimmed (address₃ k 3 v)=ready (address₃ k 3 v))
    (DdfFrame : ∀ j, (ddfBRSubXPorts₃ k).select j=none → trimmed j=ready j)
    (CompareFrame : ∀ j, compared ((ddfR0Core₃ k).address j)=trimmed j)
    (SweepFrame : ∀ j, warmDdfC0WorkDisposable₃ k j=false → swept j.castSucc=compared j)
    (RawLoans : ∀ i v, raw (ddfBRSetupBorrow₃ k i v)=swept (ddfBRSetupBorrow₃ k i v)) :
    ∀ j : Fin 5, ∀ v, raw (ddfBRSetupBorrow₃ k (ddfBRSetupOldRole j) v)=
      seedPlace ⟨[],(![canonicalBits (m+a) (2^(m+a)/p),List.replicate (m+a) false,
        canonicalBits (m+1) p,List.replicate m false,List.replicate a false] : Fin 5 → List Bool) j⟩ v := by
  intro j v
  let i := ddfBRSetupOldRole j
  let r := oldAddress (oldAddress (loanAtIndex k i v))
  let t := (ddfR0Core₃ k).address r
  have H : engineSpan k≤t.val := by
    change engineSpan k≤(ddfBRSetupBorrow₃ k i v).val
    rw [ddfBRSetupBorrowVal₃]
    omega
  have D : trimmed r=ready r := by
    by_cases E : i=2
    · have R : r=address₃ k 3 v := by dsimp only [r]; rw [E]; cases v <;> rfl
      rw [R]
      exact Prime v
    · exact DdfFrame r (ddfBRSubXLoanAway₃ k i v E)
  have Keep : raw t.castSucc=ready r :=
    (RawLoans i v).trans
      ((SweepFrame _ (warmDdfC0Work_disabled_above₃ k t H)).trans ((CompareFrame r).trans D))
  change raw t.castSucc=_
  rw [Keep]
  have O : ready r=prepackedWordTape []
      ((![Bword,canonicalBits (m+a) (2^(m+a)/p),canonicalBits (m+1) p,List.replicate (m+a) false,
        counter,List.replicate m false,List.replicate m false,List.replicate a false] : Fin 8 → List Bool) i) v := by
    cases v
    · exact Old i false
    · exact Old i true
  rw [O]
  fin_cases j <;> exact prepackedWordTape_eq _ _ _

open PrimeFieldFactorization in
/-- Starting at the actual selected loan cut, capture the same R and last
test coefficient once and hand their reached board to the existing paid
setup. The setup words are inherited from the earlier warm return; no new
seed, modulus load, retired-axis sweep, or native product is performed. -/
theorem mountedWarmDdfBRPacked₃ {k p : Nat} [Fact p.Prime] (hk : 0<k)
    (a : Nat) (Pos : 0<a) (rs gs : List (ZMod p))
    (ready trimmed : Fin (tapes₃ k) → Tape Bool) (compared : Fin (tapesR₀ k) → Tape Bool)
    (swept : Fin (tapesR₀ k+1) → Tape Bool) (Bword counter : List Bool)
    (Blank : ∀ i, swept ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ [])
    (Residue : ∀ v, compared ((ddfR0Cmp₃ k).address (macComparePort true v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients rs⟩ v)
    (Test : ∀ v, trimmed (address₃ k 4 v)=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v)
    (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (Old : originalLoanHeads k
      ![Bword,
        canonicalBits (PublicFactorInputCodec.rawWidth p+a) (2^(PublicFactorInputCodec.rawWidth p+a)/p),
        canonicalBits (PublicFactorInputCodec.rawWidth p+1) p,
        List.replicate (PublicFactorInputCodec.rawWidth p+a) false,counter,
        List.replicate (PublicFactorInputCodec.rawWidth p) false,
        List.replicate (PublicFactorInputCodec.rawWidth p) false,
        List.replicate a false] (fun l => ready (oldAddress (oldAddress l))))
    (Prime : ∀ v, trimmed (address₃ k 3 v)=ready (address₃ k 3 v))
    (DdfFrame : ∀ j, (ddfBRSubXPorts₃ k).select j=none → trimmed j=ready j)
    (CompareFrame : ∀ j, compared ((ddfR0Core₃ k).address j)=trimmed j)
    (SweepFrame : ∀ j, warmDdfC0WorkDisposable₃ k j=false → swept j.castSucc=compared j) :
    let m := PublicFactorInputCodec.rawWidth p
    let L := rs.length
    let xs := rs.map (fun x => canonicalBits (m+1) x.val)
    let ys := [canonicalBits (m+1) (PublicFactorOutputCodec.ofDense gs).leadingCoeff.val]
    let seed := canonicalBits (m+a) (2^(m+a)/p)
    let prime := canonicalBits (m+1) p
    let active := (ddf_on_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentEntryAt) k hk
      (residentOperandFields (radixPadded (a-1) xs) (radixPadded (a-1) ys)
        seed prime (m+a) L m)
    ∃ (t : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      t≤(2*(L*((m+1)+1)+1)+1+
          macLeadCost (PublicFactorInputCodec.paddedCoefficients gs.dropLast).length (m+1))+1+
          (warmDdfBRSetupRows m a+(residentDensePackingBudget (m+1) (a-1) L 1+1)) ∧
      (warmDdfBRPacked₃ k).runToHalt t (.inl (.inl .copy),swept)=
        some (t,(.inr (.inr (.inr (.compute ()))),out)) ∧
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => out ((warmDdfC0LoanPorts₃ k).address j))=active ∧
      ∀ j, engineSpan k≤j.val → out j=swept j := by
  intro m L xs ys seed prime active
  have OnR (v : Bool) : swept (ddfBRSourcePair₃ k (true,v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients rs⟩ v :=
    (SweepFrame _ (warmDdfC0Work_disabled_above₃ k _
      (ddfBRSourcePair_high₃ k (true,v)))).trans (Residue v)
  have OnG (v : Bool) : swept (ddfBRSourcePair₃ k (false,v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v := by
    refine (SweepFrame _ (warmDdfC0Work_disabled_above₃ k _
      (ddfBRSourcePair_high₃ k (false,v)))).trans ?_
    change compared ((ddfR0Cmp₃ k).address (macComparePort false v))=_
    rw [ddfR0Cmp_at₃]
    exact (CompareFrame (address₃ k 4 v)).trans (Test v)
  obtain ⟨r,raw,Rcost,Rrun,X,C,Y,Source,Keep⟩ :=
    mountedWarmDdfBRRaw₃ swept rs gs Blank OnR OnG CanG
  have XR (v : Bool) : raw (ddfBRWorkPair₃ k (17,v))=seedPlace ⟨[],xs.flatten⟩ v := by
    simpa only [xs,List.flatMap_def,m,PublicNonmonicPowerIngress.mountedWidth] using X v
  have YR (v : Bool) : raw (ddfBRWorkPair₃ k (18,v))=seedPlace ⟨[],ys.flatten⟩ v := by
    simpa only [ys,List.flatten_cons,List.flatten_nil,List.append_nil,
      m,PublicNonmonicPowerIngress.mountedWidth] using Y v
  obtain ⟨Raw,Borrow⟩ := warmDdfBRRaw_fieldImage₃ k hk swept raw xs.flatten ys.flatten L
    Blank XR C YR Keep
  have Loans := warmDdfBRSetupLoans_from_carry₃ ready trimmed compared swept raw Bword counter
    Old Prime DdfFrame CompareFrame SweepFrame Borrow
  have ShapeX (bits : List Bool) (H : bits∈xs) : bits.length=m+1 := by
    change bits∈rs.map (fun x => canonicalBits (m+1) x.val) at H
    rcases List.mem_map.mp H with ⟨x,_,rfl⟩
    exact canonicalBits_length _ _
  have ShapeY (bits : List Bool) (H : bits∈ys) : bits.length=m+1 := by
    change bits∈[canonicalBits (m+1) (PublicFactorOutputCodec.ofDense gs).leadingCoeff.val] at H
    rw [List.mem_singleton.mp H]
    exact canonicalBits_length _ _
  obtain ⟨q,out,Qcost,Qrun,On,Hold⟩ :=
    mountedWarmDdfBRSetup_ready₃ k hk raw xs ys seed prime m a L Pos
      (canonicalBits_length _ _) (canonicalBits_length _ _) Raw Loans ShapeX ShapeY
  let A := warmDdfBRRaw₃ k
  let D := warmDdfBRSetup₃ k
  let go : DenseMACUnframePhase ⊕ DenseMACLeadPhase → Bool :=
    fun q => match q with | .inr .done => true | _ => false
  let start : WarmDdfBRSetupPhase := .inl (0,.copy)
  let src : FixedBitMultitape.Config (DenseMACUnframePhase ⊕ DenseMACLeadPhase) (tapesR₀ k+1) :=
    (.inl .copy,swept)
  let mid : FixedBitMultitape.Config (DenseMACUnframePhase ⊕ DenseMACLeadPhase) (tapesR₀ k+1) :=
    (.inr .done,raw)
  let dst : FixedBitMultitape.Config WarmDdfBRSetupPhase (tapesR₀ k+1) :=
    (.inr (.inr (.compute ())),out)
  have Rfirst : A.runToHalt r src=some (r,mid) := Rrun
  have Qfirst : D.runToHalt q (start,raw)=some (q,dst) := Qrun
  obtain ⟨At,Stop,_⟩ := A.runToHalt_spec _ _ _ _ Rfirst
  obtain ⟨u,U,Enter⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_first)
      A D go start src mid r At Stop rfl
  obtain ⟨t,T,Run⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_finish)
      A D go start src raw dst u q Enter Qfirst
  have RC : r≤2*(L*((m+1)+1)+1)+1+
      macLeadCost (PublicFactorInputCodec.paddedCoefficients gs.dropLast).length (m+1) := by
    simpa only [L,m,PublicNonmonicPowerIngress.mountedWidth] using Rcost
  have QC : q≤warmDdfBRSetupRows m a+(residentDensePackingBudget (m+1) (a-1) L 1+1) := by
    simpa only [xs,ys,List.length_map,List.length_singleton,L] using Qcost
  refine ⟨t,out,by omega,Run,On,?_⟩
  intro j J
  refine (Hold j J).trans ?_
  by_cases E : ∃ side v, ddfBRSourcePair₃ k (side,v)=j
  · rcases E with ⟨side,v,rfl⟩
    exact Source side v
  · have H := ddfBRRawAvoid₃ k j (fun s v h => E ⟨s,v,h⟩) (by
      intro i v _ H
      have K := ddfBRWorkPair_low₃ k (i,v)
      rw [H] at K
      exact (not_lt_of_ge J) K)
    exact Keep j H.1 H.2

section DdfBRProduct
open PrimeFieldFactorization Polynomial

private abbrev ddfBRFrameBank₃ :=
  ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.frameBank

private abbrev ddfBRFrameBankAt₃ :=
  ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.frameBankAt

private abbrev ddfBRLiveEntry₃ :=
  ddf_on_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentEntryAt

private abbrev ddfBRLiveKernel₃ :=
  ddf_on_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseMachineAt

private abbrev ddfBRLiveReady₃ (k : Nat) (hk : 0<k) (q : ResidentControl k hk) : Bool :=
  (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macScalarReady) q

private def ddfBRDrainRole₃ (k : Nat) (i : Fin 3) : ResidentDenseLane k :=
  ![.inl 14,.inl 9,.inr (residentDrainLoanIndex k)] i

/-- Raw correction output, its original output-width ruler, and the
first Toom loan released by the same correction witness. -/
private def ddfBRDrainPorts₃ (k : Nat) : ResidentTapeLanes 6 (residentDenseTapeCount k) :=
  macStaticLanes (fun j => (residentDenseNumber k).symm
    (.inl (ddfBRDrainRole₃ k (ddfBRUnframeNumber j).1,(ddfBRUnframeNumber j).2))) (by
      intro i j E
      have P := Sum.inl.inj ((residentDenseNumber k).symm.injective E)
      have I : Function.Injective (ddfBRDrainRole₃ k) := by
        let code : ResidentDenseLane k → Nat := Sum.elim Fin.val (fun _ => 21)
        have Role (a : Fin 3) : code (ddfBRDrainRole₃ k a)=(![14,9,21] : Fin 3 → Nat) a := by
          fin_cases a <;> rfl
        intro x y H
        apply (by decide : Function.Injective (![14,9,21] : Fin 3 → Nat))
        simpa only [Role] using congrArg code H
      exact ddfBRUnframeNumber.injective (Prod.ext
        (I (congrArg (fun q : ResidentDenseLane k × Bool => q.1) P))
        (congrArg (fun q : ResidentDenseLane k × Bool => q.2) P)))

private theorem ddfBRDrainAt₃ (k : Nat) (i : Fin 3) (v : Bool) :
    (ddfBRDrainPorts₃ k).address (seedPort i v)=
      (residentDenseNumber k).symm (.inl (ddfBRDrainRole₃ k i,v)) := by
  change (residentDenseNumber k).symm
    (.inl (ddfBRDrainRole₃ k ((ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).1),
      (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).2))=_
  rw [Equiv.apply_symm_apply]

private theorem ddfBRDrainOrdinaryOff₃ (k : Nat) (i : Fin 21) (N14 : i≠14) (N9 : i≠9) (v : Bool) :
    (ddfBRDrainPorts₃ k).select ((residentDenseNumber k).symm (.inl (.inl i,v)))=none := by
  let a := (residentDenseNumber k).symm (.inl (.inl i,v))
  change (ddfBRDrainPorts₃ k).select a=none
  cases E : (ddfBRDrainPorts₃ k).select a with
  | none => rfl
  | some j =>
    have H := (ddfBRDrainPorts₃ k).exactSelect a j E
    let q := ddfBRUnframeNumber j
    have Q : seedPort q.1 q.2=j := ddfBRUnframeNumber.symm_apply_apply j
    rw [←Q,ddfBRDrainAt₃] at H
    have Eq := Sum.inl.inj ((residentDenseNumber k).symm.injective H)
    have Role : ddfBRDrainRole₃ k q.1=(.inl i : ResidentDenseLane k) :=
      congrArg (fun x : ResidentDenseLane k × Bool => x.1) Eq
    have Apart (r : Fin 3) : ddfBRDrainRole₃ k r≠(.inl i : ResidentDenseLane k) := by
      fin_cases r
      · intro B
        have E : (14 : Fin 21)=i := Sum.inl.inj B
        exact N14 E.symm
      · intro B
        have E : (9 : Fin 21)=i := Sum.inl.inj B
        exact N9 E.symm
      · intro B
        cases B
    exact (Apart q.1 Role).elim

/-- A non-drain arithmetic loan is still blank on both physical rails. -/
def DdfBRSpareLoans {k N : Nat} (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (bank : Fin N → Tape Bool) : Prop :=
  ∀ (i : Fin (toomRoleLoanCount k)), i≠residentDrainLoanIndex k → ∀ v,
    bank (ambient.address ((residentDenseNumber k).symm (.inl (.inr i,v))))=Tape.mk₁ []

private theorem ddfBRPortOff {m N : Nat} (P : ResidentTapeLanes m N) (j : Fin N)
    (Away : ∀ i, P.address i≠j) : P.select j=none := by
  cases E : P.select j with
  | none => rfl
  | some i => exact (Away i (P.exactSelect j i E)).elim

private theorem ddfBRDrainLoanOff₃ (k : Nat) (i : Fin (toomRoleLoanCount k))
    (Away : i≠residentDrainLoanIndex k) (v : Bool) :
    (ddfBRDrainPorts₃ k).select ((residentDenseNumber k).symm (.inl (.inr i,v)))=none := by
  apply ddfBRPortOff
  intro j E
  let q := ddfBRUnframeNumber j
  have I : seedPort q.1 q.2=j := ddfBRUnframeNumber.symm_apply_apply j
  rw [←I,ddfBRDrainAt₃] at E
  have R : ddfBRDrainRole₃ k q.1=(.inr i : ResidentDenseLane k) :=
    congrArg (fun x : ResidentDenseLane k × Bool => x.1)
      (Sum.inl.inj ((residentDenseNumber k).symm.injective E))
  have J (a : Fin 3) : ddfBRDrainRole₃ k a≠(.inr i : ResidentDenseLane k) := by
    fin_cases a
    · intro H
      cases H
    · intro H
      cases H
    · intro H
      exact Away (Sum.inr.inj H).symm
  exact J q.1 R

/-- From the existing packed arithmetic entry: one genuine product,
then the old packed frame tail. No ordinary wire or outside tape is
selected. The physical result remains right-fenced on the recycled loan. -/
private def ddfBRDrainCore₃ {k N : Nat} (hk : 0<k) (Hk : 1<k)
    (ambient : ResidentTapeLanes (residentDenseTapeCount k) N) :=
  macPaidThen (residentTapeMachine ambient (ddfBRLiveKernel₃ k hk Hk))
    (residentTapeMachine ambient (residentTapeMachine (ddfBRDrainPorts₃ k) denseMACFrame))
    (ddfBRLiveReady₃ k hk) .start

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The old native arithmetic alone, before its ordinary drain or a
different physical consumer. The reached board and clock are shared. -/
private theorem mountedDdfBRArithmeticCore₃ {k p N : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (bank : Fin N → Tape Bool) (rs gs : List (ZMod p)) (a : Nat)
    (Pos : 0<a) (Nonempty : rs≠[])
    (Safe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (Input :
      let m := PublicFactorInputCodec.rawWidth p
      let w := m+a
      let n := rs.length
      let beta := (PublicFactorOutputCodec.ofDense gs).leadingCoeff
      let x := radixPadded (a-1) (rs.map fun z => canonicalBits (m+1) z.val)
      let y := radixPadded (a-1) [canonicalBits (m+1) beta.val]
      let active := ddfBRLiveEntry₃ k hk (residentOperandFields x y (canonicalBits w (2^w/p))
        (canonicalBits (m+1) p) w n m)
      residentTapeView (residentDenseInclusion k)
        (residentTapeView ambient (active.1,bank))=active) :
    let m := PublicFactorInputCodec.rawWidth p
    let w := m+a
    let n := rs.length
    let beta := (PublicFactorOutputCodec.ofDense gs).leadingCoeff
    let x := radixPadded (a-1) (rs.map fun z => canonicalBits (m+1) z.val)
    let y := radixPadded (a-1) [canonicalBits (m+1) beta.val]
    let active := ddfBRLiveEntry₃ k hk (residentOperandFields x y (canonicalBits w (2^w/p))
      (canonicalBits (m+1) p) w n m)
    let cs := rs.map (· * beta)
    let A := residentTapeMachine ambient (ddfBRLiveKernel₃ k hk Hk)
    ∃ (q : Nat) (z : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k)),
      let reached := A.run q (active.1,bank)
      q≤residentOperandBudgetAt k (w*n) w w (m+1) w n m ∧
      residentTapeView ambient reached=z ∧ A.step reached=none ∧
      ddfBRLiveReady₃ k hk reached.1=true ∧
      (∀ v, z.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=
        seedPlace ⟨[],(cs.map (fun c => canonicalBits m c.val)).flatten⟩ v) ∧
      (∀ v, z.2 ((residentDenseNumber k).symm (.inl (.inl 9,v)))=
        prepackedWordTape [] (List.replicate m false) v) ∧
      (∀ (j : Fin (toomRoleLoanCount k)) v,
        z.2 ((residentDenseNumber k).symm (.inl (.inr j,v)))=Tape.mk₁ []) ∧
      (∀ v, z.2 ((residentDenseNumber k).symm (.inl (.inl 6,v)))=
        prepackedWordTape (List.replicate n true) [] v) ∧
      (∀ v, z.2 ((residentDenseNumber k).symm (.inl (.inl 7,v)))=
        prepackedWordTape [] (canonicalBits (m+1) p) v) ∧
      (∀ v, z.2 ((residentDenseNumber k).symm (.inl (.inl 10,v)))=Tape.mk₁ []) ∧
      ∀ j, (residentDenseInclusion k).select j=none → z.2 j=bank (ambient.address j) := by
  intro m w n beta x y active cs A
  let f := PublicFactorOutputCodec.ofDense rs
  let g : Polynomial (ZMod p) := C beta
  let d := n-1
  let seed := canonicalBits w (2^w/p)
  let div := canonicalBits (m+1) p
  let loc := fun j => bank (ambient.address j)
  let ws := cs.map (fun z => canonicalBits m z.val)
  have N0 : 0<n := List.length_pos_iff.mpr Nonempty
  have ND : d+1=n := by dsimp [d]; omega
  have ND' : d+0+1=n := ND
  have Prime : 1<p := (Fact.out : p.Prime).one_lt
  let : NeZero p := ⟨by omega⟩
  have Fits : p≤2^m := Nat.le_pow_clog (by decide) p
  have Small : m+1≤w := by dsimp [w]; omega
  have Wide : p≤2^w := Fits.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have U : (m+1)+(a-1)=w := by dsimp [w]; omega
  have FitsU : p<2^(m+1) := by rw [pow_succ]; have H := Nat.two_pow_pos m; omega
  have Fc (j : Nat) : f.coeff j=rs[j]?.getD 0 := rfl
  have Deg : f.natDegree≤d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    have Hi : rs.length ≤ i := by omega
    rw [Fc,List.getElem?_eq_none Hi,Option.getD_none]
  have Dense : denseCoeffs f n=rs := by
    apply List.ext_getElem
    · change (denseCoeffs f rs.length).length=rs.length
      simp [denseCoeffs]
    · intro i _ h
      simp only [denseCoeffs,List.getElem_map,List.getElem_range,Fc,List.getElem?_eq_getElem h,Option.getD_some]
  have PX : x=packedResidueBits w d f := by
    have H := (ddf_on_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseCoefficientPadding) (m+1) (a-1) d f FitsU.le
    have E : residentDenseCoefficients (m+1) d f=rs.map (fun z => canonicalBits (m+1) z.val) := by
      simp only [residentDenseCoefficients,ND,Dense,List.map_map,Function.comp_def]
    rw [E,U] at H
    exact H
  have PY : y=packedResidueBits w 0 g := by
    have H := (ddf_on_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseCoefficientPadding) (m+1) (a-1) 0 g FitsU.le
    have E : residentDenseCoefficients (m+1) 0 g=[canonicalBits (m+1) beta.val] := by
      simp [residentDenseCoefficients,denseCoeffs,g]
    rw [E,U] at H
    exact H
  have ProductDigits : denseCoeffs (f*g) n=cs := by
    apply List.ext_getElem
    · change (denseCoeffs (f*g) rs.length).length=(rs.map (· * beta)).length
      simp [denseCoeffs]
    · intro i _ h
      have I : i<rs.length := by simpa only [cs,List.length_map] using h
      simp only [denseCoeffs,List.getElem_map,List.getElem_range,g,coeff_mul_C,Fc,
        List.getElem?_eq_getElem I,Option.getD_some,cs]
  have First : seed.length≤(2*w)*(d+0+1) := by
    rw [show seed.length=w from canonicalBits_length _ _,ND']
    have H := Nat.mul_le_mul_left (2*w) (show 1≤n by omega)
    rw [Nat.mul_one] at H
    omega
  have Trial : div.length≤(d+0+1)*w := by
    rw [show div.length=m+1 from canonicalBits_length _ _,ND']
    have H := Nat.mul_le_mul_right w (show 1≤n by omega)
    rw [Nat.one_mul] at H
    omega
  have In :
      let entry := ddfBRLiveEntry₃ k hk (residentOperandFields (packedResidueBits w d f)
        (packedResidueBits w 0 g) seed div w (d+0+1) m)
      residentTapeView (residentDenseInclusion k) (entry.1,loc)=entry := by
    rw [←PX,←PY,ND']
    exact Input
  obtain ⟨q,z,old,word,Q,Run,Proj,Park,Pair,Value,Output,Width,Loans,Count,CutPrime,CutBlank⟩ :=
    mountedLiveDenseProductAtWithSpareLoans hk Hk loc f g w m d 0 seed div Deg
      (by simp [g]) (Nat.zero_le _) Wide (by simpa only [Nat.min_zero,Nat.zero_add,one_mul] using Safe)
      Small Prime Fits First Trial (PublicFactorOutputCodec.readCanonicalBits _ _ FitsU)
      (canonicalReciprocalCertificate Prime w).2 In
  change WordBitView word ⟨[],packFixedBlocks m ((denseCoeffs (f*g) (d+0+1)).map ZMod.val)⟩ at Value
  rw [ND',ProductDigits] at Value
  rw [ND'] at Count
  have Flat : ws.flatten=packFixedBlocks m (cs.map ZMod.val) := by
    change (cs.map (fun x => canonicalBits m x.val)).flatten=
      ((cs.map ZMod.val).map (canonicalBits m)).flatten
    simp only [List.map_map,Function.comp_def]
  let Core := ddfBRLiveKernel₃ k hk Hk
  let start : FixedBitMultitape.Config (ResidentControl k hk) N := (active.1,bank)
  let reached := A.run q start
  have R : residentTapeView ambient reached=z := by
    have K := (residentTapeRun ambient Core start q).1
    rw [←PX,←PY,ND'] at Run
    exact K.trans Run
  have Saw : (toomFixedBatchOutput
      ((ddf_on_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentCorrectionAt) k)
      (residentPackedNumber k) old).isSome=true := by
    rw [Output]
    rfl
  obtain ⟨Stopped,Gate⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macScalarReadyStop) hk Hk z old Proj Saw
  have AStop : A.step reached=none :=
    (ddf_on_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      ambient Core reached (by rw [R]; exact Stopped)
  have G : ddfBRLiveReady₃ k hk reached.1=true := by
    have H : reached.1=z.1 := congrArg Prod.fst R
    rw [H]
    exact Gate

  have Budget : q≤residentOperandBudgetAt k (w*n) w w (m+1) w n m := by
    change q≤residentOperandBudgetAt k (w*(d+1)) (w*1) seed.length div.length w (d+1) m at Q
    rw [ND,Nat.mul_one,show seed.length=w from canonicalBits_length _ _,
      show div.length=m+1 from canonicalBits_length _ _] at Q
    exact Q
  exact ⟨q,z,Budget,R,AStop,G,(fun v => by
    rw [Flat]
    exact (Pair v).trans (toomStandardWordTape_eq Value v)),
    Width,Loans,Count,CutPrime,CutBlank,Park⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The selected bR word is the ordinary polynomial product by the
actual trimmed test leading coefficient, not reduction modulo fixed F.
At entry both packed words are the already authenticated bank; this
theorem performs no second load or pack, and no caller-supplied drain
output or blank pair is used. -/
private theorem mountedDdfBRDrainCore₃ {k p N : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (bank : Fin N → Tape Bool) (rs gs : List (ZMod p)) (a : Nat)
    (Pos : 0<a) (Nonempty : rs≠[])
    (Safe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (Input :
      let m := PublicFactorInputCodec.rawWidth p
      let w := m+a
      let n := rs.length
      let beta := (PublicFactorOutputCodec.ofDense gs).leadingCoeff
      let x := radixPadded (a-1) (rs.map fun z => canonicalBits (m+1) z.val)
      let y := radixPadded (a-1) [canonicalBits (m+1) beta.val]
      let active := ddfBRLiveEntry₃ k hk (residentOperandFields x y (canonicalBits w (2^w/p))
        (canonicalBits (m+1) p) w n m)
      residentTapeView (residentDenseInclusion k)
        (residentTapeView ambient (active.1,bank))=active) :
    let m := PublicFactorInputCodec.rawWidth p
    let w := m+a
    let n := rs.length
    let beta := (PublicFactorOutputCodec.ofDense gs).leadingCoeff
    let x := radixPadded (a-1) (rs.map fun z => canonicalBits (m+1) z.val)
    let y := radixPadded (a-1) [canonicalBits (m+1) beta.val]
    let active := ddfBRLiveEntry₃ k hk (residentOperandFields x y (canonicalBits w (2^w/p))
      (canonicalBits (m+1) p) w n m)
    let cs := rs.map (· * beta)
    ∃ (t : Nat) (out : Fin N → Tape Bool),
      t≤residentOperandBudgetAt k (w*n) w w (m+1) w n m+1+((2*m+4)*n+1) ∧
      (ddfBRDrainCore₃ hk Hk ambient).runToHalt t (.inl active.1,bank)=
        some (t,(.inr .outputBack,out)) ∧
      (∀ v, out (ambient.address ((ddfBRDrainPorts₃ k).address (seedPort 2 v)))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients cs).reverse,[]⟩ v) ∧
      (∀ v, out (ambient.address ((ddfBRDrainPorts₃ k).address (seedPort 1 v)))=
        seedPlace ⟨[],List.replicate m false⟩ v) ∧
      (∀ v, out (ambient.address ((residentDenseNumber k).symm (.inl (.inl 6,v))))=
        prepackedWordTape (List.replicate n true) [] v) ∧
      (∀ j, ambient.select j=none → out j=bank j) ∧
      (∀ v, out (ambient.address ((residentDenseNumber k).symm (.inl (.inl 7,v))))=
        prepackedWordTape [] (canonicalBits (m+1) p) v) ∧
      (∀ v, out (ambient.address ((residentDenseNumber k).symm (.inl (.inl 10,v))))=Tape.mk₁ []) ∧
      DdfBRSpareLoans (k:=k) ambient out := by
  intro m w n beta x y active cs
  let Core := ddfBRLiveKernel₃ k hk Hk
  let A := residentTapeMachine ambient Core
  let P := ddfBRDrainPorts₃ k
  let F := residentTapeMachine P denseMACFrame
  let D := residentTapeMachine ambient F
  let ws := cs.map (fun z => canonicalBits m z.val)
  let start : FixedBitMultitape.Config (ResidentControl k hk) N := (active.1,bank)
  obtain ⟨q,z,Q,R,AStop,G,Raw14,Width,Loans,Count,CutPrime,CutBlank,_⟩ :=
    mountedDdfBRArithmeticCore₃ hk Hk ambient bank rs gs a Pos Nonempty Safe Input
  let reached := A.run q start
  have Prime : 1<p := (Fact.out : p.Prime).one_lt
  have M0 : 0<m := Nat.clog_pos (by decide) Prime
  obtain ⟨j,J,Enter⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_first)
      A D (ddfBRLiveReady₃ k hk) .start start reached q rfl AStop G
  let r := List.replicate m false
  have On : residentTapeView P (FramingPhase.start,z.2)=
      (FramingPhase.start,ddfBRFrameBank₃ ⟨[],ws.flatten⟩ ⟨[],r⟩ false ⟨[],[]⟩) := by
    refine Prod.ext rfl ((ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.frameExt) fun i v => ?_)
    change z.2 ((ddfBRDrainPorts₃ k).address (seedPort i v))=
      ddfBRFrameBank₃ ⟨[],ws.flatten⟩ ⟨[],r⟩ false ⟨[],[]⟩ (seedPort i v)
    rw [ddfBRDrainAt₃]
    refine Eq.trans ?_ (ddfBRFrameBankAt₃ ⟨[],ws.flatten⟩ ⟨[],r⟩ false ⟨[],[]⟩ i v).symm
    fin_cases i
    · change z.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=
        seedPlace ⟨[],ws.flatten⟩ v
      exact Raw14 v
    · change z.2 ((residentDenseNumber k).symm (.inl (.inl 9,v)))=
        seedPlace ⟨[],r⟩ v
      exact (Width v).trans (prepackedWordTape_eq [] r v)
    · change z.2 ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v)))=
        Tape.mk₁ []
      exact Loans (residentDrainLoanIndex k) v
  have Each (bs : List Bool) (H : bs∈ws) : bs.length=m := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp H
    exact canonicalBits_length _ _
  let c := (2*m+4)*ws.length+1
  let u := D.run c (.start,reached.2)
  obtain ⟨TailTag,Tail,TailKeep⟩ := mountedDenseMACFrameTail P z.2 m ws r
    List.length_replicate M0 Each On
  have ViewU : residentTapeView ambient u=F.run c (.start,z.2) := by
    have H := (residentTapeRun ambient F (.start,reached.2) c).1
    have Board : (residentTapeView ambient reached).2=z.2 := congrArg Prod.snd R
    have Init : residentTapeView ambient (FramingPhase.start,reached.2)=(FramingPhase.start,z.2) :=
      Prod.ext rfl Board
    exact H.trans (congrArg (F.run c) Init)
  have UTag : u.1=.outputBack := (congrArg Prod.fst ViewU).trans TailTag
  have Halt : D.step u=none := by
    change D.step (u.1,u.2)=none
    rw [UTag]
    rfl
  obtain ⟨l,L,Done⟩ := D.runToHalt_of_run (.start,reached.2) c Halt
  have Done' : D.runToHalt l (.start,reached.2)=some (l,(.outputBack,u.2)) := by
    have First := (ddf_on_origin CSLibReciprocalSeedTransfer
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) D
        (.start,reached.2) u c l Done
    have Z : u=(.outputBack,u.2) := Prod.ext UTag rfl
    rwa [Z] at First
  obtain ⟨t,T,FirstDone⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_finish)
      A D (ddfBRLiveReady₃ k hk) .start start reached.2 (.outputBack,u.2) j l Enter Done'
  have TailU := (congrArg (residentTapeView P) ViewU).trans Tail
  have FrameKeep (i : Fin 21) (N14 : i≠14) (N9 : i≠9) (v : Bool) :
      u.2 (ambient.address ((residentDenseNumber k).symm (.inl (.inl i,v))))=
        z.2 ((residentDenseNumber k).symm (.inl (.inl i,v))) := by
    let l := (residentDenseNumber k).symm (.inl (.inl i,v))
    have K := congrFun (congrArg Prod.snd ViewU) l
    change u.2 (ambient.address l)=(F.run c (.start,z.2)).2 l at K
    exact K.trans (TailKeep l (ddfBRDrainOrdinaryOff₃ k i N14 N9 v))
  refine ⟨t,u.2,?_,FirstDone,?_,?_,?_,?_,?_,?_,?_⟩
  · have C : c=(2*m+4)*n+1 := by
      unfold c ws cs n
      simp only [List.length_map]
    rw [C] at L
    exact T.trans (Nat.add_le_add (J.trans (Nat.add_le_add_right Q 1)) L)
  · intro v
    have K := congrFun (congrArg Prod.snd TailU) (seedPort 2 v)
    change u.2 (ambient.address (P.address (seedPort 2 v)))=
      ddfBRFrameBank₃ ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false
        ⟨(framedWords ws).reverse,[]⟩ (seedPort 2 v) at K
    exact K.trans (ddfBRFrameBankAt₃ ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false
      ⟨(framedWords ws).reverse,[]⟩ 2 v)
  · intro v
    have K := congrFun (congrArg Prod.snd TailU) (seedPort 1 v)
    change u.2 (ambient.address (P.address (seedPort 1 v)))=
      ddfBRFrameBank₃ ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false
        ⟨(framedWords ws).reverse,[]⟩ (seedPort 1 v) at K
    exact K.trans (ddfBRFrameBankAt₃ ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false
      ⟨(framedWords ws).reverse,[]⟩ 1 v)
  · intro v
    exact (FrameKeep 6 (by decide) (by decide) v).trans (Count v)
  · intro l L
    exact ((residentTapeRun ambient F (.start,reached.2) c).2 l L).trans
      ((residentTapeRun ambient Core start q).2 l L)
  · intro v
    exact (FrameKeep 7 (by decide) (by decide) v).trans (CutPrime v)
  · intro v
    exact (FrameKeep 10 (by decide) (by decide) v).trans (CutBlank v)
  · intro j Away v
    let l := (residentDenseNumber k).symm (.inl (.inr j,v))
    have L := congrFun (congrArg Prod.snd ViewU) l
    change u.2 (ambient.address l)=(F.run c (.start,z.2)).2 l at L
    exact L.trans ((TailKeep l (ddfBRDrainLoanOff₃ k j Away v)).trans (Loans j v))


private def ddfBRActualPayload₃ {p : Nat} [Fact p.Prime] (rs gs : List (ZMod p)) (a : Nat) :
    Fin 7 → List Bool :=
  let m := PublicFactorInputCodec.rawWidth p
  let w := m+a
  let beta := (PublicFactorOutputCodec.ofDense gs).leadingCoeff
  let x := radixPadded (a-1) (rs.map fun z => canonicalBits (m+1) z.val)
  let y := radixPadded (a-1) [canonicalBits (m+1) beta.val]
  residentOperandFields x y (canonicalBits w (2^w/p)) (canonicalBits (m+1) p) w rs.length m

private def ddfBRActualEnter₃ (k : Nat) (hk : 0<k) : ResidentControl k hk :=
  .inl (.front .enter,Equiv.refl _)

private def ddfBRPackedDone₃ :
    (DenseMACUnframePhase ⊕ DenseMACLeadPhase) ⊕ WarmDdfBRSetupPhase → Bool
  | .inr (.inr (.inr (.compute ()))) => true
  | _ => false

/-- Only the actual completed pack admits the native arithmetic on the
same loaned C0 bank, followed by the existing right-fence framer. -/
def warmDdfBRProduct₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  macPaidThen (warmDdfBRPacked₃ k) (ddfBRDrainCore₃ hk Hk (warmDdfC0LoanPorts₃ k))
    ddfBRPackedDone₃ (.inl (ddfBRActualEnter₃ k hk))

/-- The prior actual packed observation and its resident entry view are
consumed as one cut. The original product, width and count readbacks
retain the local correction modulus and blank workspace on that same
halt. No second setup or count runs. -/
theorem mountedWarmDdfBRProductWithSpareLoans₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (a : Nat) (Pos : 0<a) (rs gs : List (ZMod p)) (Nonempty : rs≠[])
    (Safe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (i : Nat) (swept packed : Fin (tapesR₀ k+1) → Tape Bool)
    (Packed : (warmDdfBRPacked₃ k).runToHalt i (.inl (.inl .copy),swept)=
      some (i,(.inr (.inr (.inr (.compute ()))),packed)))
    (Prepared :
      let active := ddfBRLiveEntry₃ k hk (ddfBRActualPayload₃ rs gs a)
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => packed ((warmDdfC0LoanPorts₃ k).address j))=active)
    (Before : ∀ j, engineSpan k≤j.val → packed j=swept j) :
    let m := PublicFactorInputCodec.rawWidth p
    let w := m+a
    let n := rs.length
    let cs := rs.map (· * (PublicFactorOutputCodec.ofDense gs).leadingCoeff)
    ∃ (t : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      t ≤ i+1+(residentOperandBudgetAt k (w*n) w w (m+1) w n m+1+((2*m+4)*n+1)) ∧
      (warmDdfBRProduct₃ hk Hk).runToHalt t (.inl (.inl (.inl .copy)),swept)=
        some (t,(.inr (.inr .outputBack),out)) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v))))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients cs).reverse,[]⟩ v) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inl 9,v))))=seedPlace ⟨[],List.replicate m false⟩ v) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inl 6,v))))=prepackedWordTape (List.replicate n true) [] v) ∧
      (∀ j, engineSpan k≤j.val → out j=swept j) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inl 7,v))))=prepackedWordTape [] (canonicalBits (m+1) p) v) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inl 10,v))))=Tape.mk₁ []) ∧
      DdfBRSpareLoans (k:=k) (warmDdfC0LoanPorts₃ k) out := by
  intro m w n cs
  let P := warmDdfC0LoanPorts₃ k
  obtain ⟨q,out,Q,Finished,Word,Width,Count,Hold,CutPrime,CutBlank,Spare⟩ :=
    mountedDdfBRDrainCore₃ hk Hk P packed rs gs a Pos Nonempty Safe Prepared
  let A := warmDdfBRPacked₃ k
  let B := ddfBRDrainCore₃ hk Hk P
  let s : FixedBitMultitape.Config ((DenseMACUnframePhase ⊕ DenseMACLeadPhase) ⊕
      WarmDdfBRSetupPhase) (tapesR₀ k+1) := (.inl (.inl .copy),swept)
  let z : FixedBitMultitape.Config ((DenseMACUnframePhase ⊕ DenseMACLeadPhase) ⊕
      WarmDdfBRSetupPhase) (tapesR₀ k+1) := (.inr (.inr (.inr (.compute ()))),packed)
  let next : ResidentControl k hk ⊕ FramingPhase := .inl (ddfBRActualEnter₃ k hk)
  let dst : FixedBitMultitape.Config (ResidentControl k hk ⊕ FramingPhase) (tapesR₀ k+1) :=
    (.inr .outputBack,out)
  have D : B.runToHalt q (next,packed)=some (q,dst) := Finished
  obtain ⟨At,Stop,_⟩ := A.runToHalt_spec s i i z Packed
  obtain ⟨j,J,Enter⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_first)
      A B ddfBRPackedDone₃ next s z i At Stop rfl
  obtain ⟨t,T,Run⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_finish)
      A B ddfBRPackedDone₃ next s packed dst j q Enter D
  change q≤residentOperandBudgetAt k (w*n) w w (m+1) w n m+1+((2*m+4)*n+1) at Q
  refine ⟨t,out,T.trans (Nat.add_le_add J Q),Run,?_,?_,Count,?_,CutPrime,CutBlank,Spare⟩
  · intro v
    have H := Word v
    rw [ddfBRDrainAt₃] at H
    exact H
  · intro v
    have H := Width v
    rw [ddfBRDrainAt₃] at H
    exact H
  · intro j J
    have D : P.select j=none := by
      cases C : P.select j with
      | none => rfl
      | some v =>
        have Eq := P.exactSelect j v C
        have K := congrArg (fun x : Fin (tapesR₀ k+1) => x.val) Eq
        change (warmDdfC0WorkAddress₃ k v).val=j.val at K
        rw [warmDdfC0WorkAddress_value₃] at K
        have V := v.isLt
        change residentDenseTapeCount k+2≤j.val at J
        omega
    exact (Hold j D).trans (Before j J)

/-- Legacy first product readback, retaining the original single-loan interface. -/
theorem mountedWarmDdfBRProductWithCutLanes₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (a : Nat) (Pos : 0<a) (rs gs : List (ZMod p)) (Nonempty : rs≠[])
    (Safe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (i : Nat) (swept packed : Fin (tapesR₀ k+1) → Tape Bool)
    (Packed : (warmDdfBRPacked₃ k).runToHalt i (.inl (.inl .copy),swept)=
      some (i,(.inr (.inr (.inr (.compute ()))),packed)))
    (Prepared :
      let active := ddfBRLiveEntry₃ k hk (ddfBRActualPayload₃ rs gs a)
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => packed ((warmDdfC0LoanPorts₃ k).address j))=active)
    (Before : ∀ j, engineSpan k≤j.val → packed j=swept j) :
    let m := PublicFactorInputCodec.rawWidth p
    let w := m+a
    let n := rs.length
    let cs := rs.map (· * (PublicFactorOutputCodec.ofDense gs).leadingCoeff)
    ∃ (t : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      t ≤ i+1+(residentOperandBudgetAt k (w*n) w w (m+1) w n m+1+((2*m+4)*n+1)) ∧
      (warmDdfBRProduct₃ hk Hk).runToHalt t (.inl (.inl (.inl .copy)),swept)=
        some (t,(.inr (.inr .outputBack),out)) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v))))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients cs).reverse,[]⟩ v) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inl 9,v))))=seedPlace ⟨[],List.replicate m false⟩ v) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inl 6,v))))=prepackedWordTape (List.replicate n true) [] v) ∧
      (∀ j, engineSpan k≤j.val → out j=swept j) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inl 7,v))))=prepackedWordTape [] (canonicalBits (m+1) p) v) ∧
      ∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inl 10,v))))=Tape.mk₁ [] := by
  intro m w n cs
  obtain ⟨t,out,T,Run,Word,Width,Count,Hold,CutPrime,CutBlank,_⟩ :=
    mountedWarmDdfBRProductWithSpareLoans₃ hk Hk a Pos rs gs Nonempty Safe i swept packed
      Packed Prepared Before
  exact ⟨t,out,T,Run,Word,Width,Count,Hold,CutPrime,CutBlank⟩

/-- The original product/frame view, dropping the two local cut-lane readbacks. -/
theorem mountedWarmDdfBRProduct₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (a : Nat) (Pos : 0<a) (rs gs : List (ZMod p)) (Nonempty : rs≠[])
    (Safe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (i : Nat) (swept packed : Fin (tapesR₀ k+1) → Tape Bool)
    (Packed : (warmDdfBRPacked₃ k).runToHalt i (.inl (.inl .copy),swept)=
      some (i,(.inr (.inr (.inr (.compute ()))),packed)))
    (Prepared :
      let active := ddfBRLiveEntry₃ k hk (ddfBRActualPayload₃ rs gs a)
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => packed ((warmDdfC0LoanPorts₃ k).address j))=active)
    (Before : ∀ j, engineSpan k≤j.val → packed j=swept j) :
    let m := PublicFactorInputCodec.rawWidth p
    let w := m+a
    let n := rs.length
    let cs := rs.map (· * (PublicFactorOutputCodec.ofDense gs).leadingCoeff)
    ∃ (t : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      t ≤ i+1+(residentOperandBudgetAt k (w*n) w w (m+1) w n m+1+((2*m+4)*n+1)) ∧
      (warmDdfBRProduct₃ hk Hk).runToHalt t (.inl (.inl (.inl .copy)),swept)=
        some (t,(.inr (.inr .outputBack),out)) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v))))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients cs).reverse,[]⟩ v) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inl 9,v))))=seedPlace ⟨[],List.replicate m false⟩ v) ∧
      (∀ v, out ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inl 6,v))))=prepackedWordTape (List.replicate n true) [] v) ∧
      ∀ j, engineSpan k≤j.val → out j=swept j := by
  intro m w n cs
  obtain ⟨t,out,T,Run,Word,Width,Count,Hold,_,_⟩ :=
    mountedWarmDdfBRProductWithCutLanes₃ hk Hk a Pos rs gs Nonempty Safe i swept packed
      Packed Prepared Before
  exact ⟨t,out,T,Run,Word,Width,Count,Hold⟩

private abbrev DdfBRProductPhase₃ (k : Nat) (hk : 0<k) :=
  ((DenseMACUnframePhase ⊕ DenseMACLeadPhase) ⊕ WarmDdfBRSetupPhase) ⊕
    (ResidentControl k hk ⊕ FramingPhase)

private abbrev DdfBRFirstCutPhase₃ :=
  (PublicRemainderCancel.AlignMode ⊕ ColdPackedSubPhase) ⊕ PublicHigherDerivativeTrim.Phase

private def warmDdfBRDivisorOwner₃ (k : Nat) : Bool ↪ Fin (tapesR₀ k+1) :=
  ⟨fun v => ddfBRSourcePair₃ k (false,v),by
    intro v u E
    exact congrArg Prod.snd (ddfBRSourcePair_inj₃ k E)⟩

private theorem warmDdfBRAboveOff₃ (k : Nat) (j : Fin (tapesR₀ k+1))
    (High : engineSpan k≤j.val) : (warmDdfC0LoanPorts₃ k).select j=none := by
  cases E : (warmDdfC0LoanPorts₃ k).select j with
  | none => rfl
  | some i =>
    have Addr := (warmDdfC0LoanPorts₃ k).exactSelect j i E
    have V := congrArg (fun x : Fin (tapesR₀ k+1) => x.val) Addr
    change (warmDdfC0WorkAddress₃ k i).val=j.val at V
    rw [warmDdfC0WorkAddress_value₃] at V
    change residentDenseTapeCount k+2≤j.val at High
    have I := i.isLt
    omega

private theorem warmDdfBRDivisorOff₃ (k : Nat) (v : Bool) :
    (warmDdfC0LoanPorts₃ k).select (warmDdfBRDivisorOwner₃ k v)=none :=
  warmDdfBRAboveOff₃ k _ (ddfBRSourcePair_high₃ k (false,v))

private def warmDdfBRFirstCutPorts₃ (k : Nat) :=
  denseMACBRCutPorts (warmDdfC0LoanPorts₃ k) (warmDdfBRDivisorOwner₃ k) (warmDdfBRDivisorOff₃ k)

private theorem warmDdfBRSpareOffCut₃ (k : Nat) (i : Fin (toomRoleLoanCount k))
    (Away : i≠residentDrainLoanIndex k) (v : Bool) :
    (warmDdfBRFirstCutPorts₃ k).select ((warmDdfC0LoanPorts₃ k).address
      ((residentDenseNumber k).symm (.inl (.inr i,v))))=none := by
  let D := warmDdfC0LoanPorts₃ k
  let P := warmDdfBRFirstCutPorts₃ k
  let a := D.address ((residentDenseNumber k).symm (.inl (.inr i,v)))
  let num :=
    (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.coldSubNumber)
  change P.select a=none
  apply ddfBRPortOff
  intro j E
  let q := num j
  have J : coldSubPort q.1 q.2=j := num.symm_apply_apply j
  rw [←J] at E
  change (denseMACBRCutPorts D (warmDdfBRDivisorOwner₃ k) (warmDdfBRDivisorOff₃ k)).address
    (coldSubPort q.1 q.2)=a at E
  rw [(ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutPortAt)] at E
  have Off (l : ResidentDenseLane k) (u : Bool) (H : l≠.inr i) :
      D.address ((residentDenseNumber k).symm (.inl (l,u)))≠a := by
    intro I
    have V : some ((residentDenseNumber k).symm (.inl (l,u)))=
        some ((residentDenseNumber k).symm (.inl (.inr i,v))) :=
      (D.selected _).symm.trans ((congrArg D.select I).trans (D.selected _))
    exact H (congrArg (fun x : ResidentDenseLane k × Bool => x.1)
      (Sum.inl.inj ((residentDenseNumber k).symm.injective (Option.some.inj V))))
  generalize q.1=r at E
  fin_cases r
  · exact Off (.inr (residentDrainLoanIndex k)) q.2
      (by intro V; exact Away (Sum.inr.inj V).symm) E
  · have H : D.select (warmDdfBRDivisorOwner₃ k q.2)=D.select
        (D.address ((residentDenseNumber k).symm (.inl (.inr i,v)))) := congrArg D.select E
    rw [show D.select (warmDdfBRDivisorOwner₃ k q.2)=none from warmDdfBRDivisorOff₃ k q.2,D.selected] at H
    cases H
  · exact Off (.inl 7) q.2 (by intro V; cases V) E
  · exact Off (.inl 10) q.2 (by intro V; cases V) E

private def warmDdfBRProductDone₃ {k : Nat} {hk : 0<k} : DdfBRProductPhase₃ k hk → Bool
  | .inr (.inr .outputBack) => true
  | _ => false

/-- At the actual product/framer right fence, one paid row enters the
existing seek-divisor/retreat and coefficient-subtraction path. The
original test is the read-only operand; trimming is on the product pair. -/
def warmDdfBRFirstCut₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  macPaidThen (warmDdfBRProduct₃ hk Hk) (denseMACBRFirstCutCore (warmDdfBRFirstCutPorts₃ k))
    (fun q => warmDdfBRProductDone₃ q) (.inl (.inl .seekDivisor))

private abbrev DdfBRFirstCutControl₃ (k : Nat) (hk : 0<k) :=
  DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃

private abbrev DdfBRFirstCutTaggedCfg₃ (k : Nat) (hk : 0<k) :=
  FixedBitMultitape.Config (DdfBRFirstCutControl₃ k hk × Bool) (tapesR₀ k+1)

private def warmDdfBRKeptSingletonTag₃ {k : Nat} {hk : 0<k}
    (q q' : DdfBRFirstCutControl₃ k hk) (singleton : Bool) : Bool :=
  match q, q' with
  | .inr (.inr (.probe true true)), .inr (.inr .rewind) => true
  | .inr (.inr .rewind), .inr (.inr .done) => singleton
  | _, _ => false

/-- Track whether the actual accepting rewind takes just its existing finish
row. No additional read or motion, and the same original refusal still halts. -/
def warmDdfBRFirstCutKeepUnit₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :
    FixedBitMultitape (DdfBRFirstCutControl₃ k hk × Bool) (tapesR₀ k+1) :=
  let old := warmDdfBRFirstCut₃ hk Hk
  { controlFinite := by
      let : Finite (DdfBRFirstCutControl₃ k hk) := old.controlFinite
      infer_instance
    transition := fun q h =>
      (old.transition q.1 h).map fun (r,row) =>
        ((r,warmDdfBRKeptSingletonTag₃ q.1 r q.2),row) }

private def warmDdfBRForgetUnit₃ {k : Nat} {hk : 0<k}
    (s : DdfBRFirstCutTaggedCfg₃ k hk) :
    FixedBitMultitape.Config (DdfBRFirstCutControl₃ k hk) (tapesR₀ k+1) :=
  (s.1.1,s.2)

private theorem warmDdfBRFirstCutKeepUnit_step₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : DdfBRFirstCutTaggedCfg₃ k hk) :
    (warmDdfBRFirstCutKeepUnit₃ hk Hk).step s =
      ((warmDdfBRFirstCut₃ hk Hk).step (warmDdfBRForgetUnit₃ s)).map
        (fun z => ((z.1,warmDdfBRKeptSingletonTag₃ s.1.1 z.1 s.1.2),z.2)) := by
  rcases s with ⟨⟨q,b⟩,ts⟩
  cases E : (warmDdfBRFirstCut₃ hk Hk).transition q (fun j => (ts j).head) with
  | none => simp only [FixedBitMultitape.step,warmDdfBRFirstCutKeepUnit₃,warmDdfBRForgetUnit₃,
      E,Option.map_none]
  | some z =>
    rcases z with ⟨r,row⟩
    simp only [FixedBitMultitape.step,warmDdfBRFirstCutKeepUnit₃,warmDdfBRForgetUnit₃,
      E,Option.map_some]

private theorem warmDdfBRFirstCutKeepUnit_run₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : DdfBRFirstCutTaggedCfg₃ k hk) (n : Nat) :
    warmDdfBRForgetUnit₃ ((warmDdfBRFirstCutKeepUnit₃ hk Hk).run n s) =
      (warmDdfBRFirstCut₃ hk Hk).run n (warmDdfBRForgetUnit₃ s) := by
  have E (z : DdfBRFirstCutTaggedCfg₃ k hk) :
      warmDdfBRForgetUnit₃ ((warmDdfBRFirstCutKeepUnit₃ hk Hk).advance z) =
        (warmDdfBRFirstCut₃ hk Hk).advance (warmDdfBRForgetUnit₃ z) := by
    simp only [FixedBitMultitape.advance,warmDdfBRFirstCutKeepUnit_step₃]
    cases (warmDdfBRFirstCut₃ hk Hk).step (warmDdfBRForgetUnit₃ z) <;> rfl
  induction n generalizing s with
  | zero => rfl
  | succ n IH =>
    change warmDdfBRForgetUnit₃ ((warmDdfBRFirstCutKeepUnit₃ hk Hk).run n
      ((warmDdfBRFirstCutKeepUnit₃ hk Hk).advance s))=_
    rw [IH,E]
    rfl

private theorem ddfBRRewindTransition₃ {N : Nat}
    (P : ResidentTapeLanes 2 N) (h : Fin N → Bool) :
    ∃ q row, (residentTapeMachine P denseMACTail).transition .rewind h=some (q,row) ∧
      (q=.rewind ∨ q=.done) := by
  have Project : ∃ q, ((residentTapeMachine P denseMACTail).transition .rewind h).map Prod.fst=some q ∧
      (q=.rewind ∨ q=.done) := by
    cases E : macPackedRead (fun v => h (P.address (finTwoEquiv.symm v))) with
    | none =>
      refine ⟨.done,?_,.inr rfl⟩
      simp only [residentTapeMachine,denseMACTail,E,Option.map_some]
    | some c =>
      refine ⟨.rewind,?_,.inl rfl⟩
      simp only [residentTapeMachine,denseMACTail,E,Option.map_some]
  obtain ⟨q,H,Shape⟩ := Project
  obtain ⟨⟨r,row⟩,Step,Tag⟩ := Option.map_eq_some_iff.mp H
  have R : r=q := Tag
  exact ⟨q,row,by simpa only [R] using Step,Shape⟩

private theorem warmDdfBRFalseRewindRun₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s : DdfBRFirstCutTaggedCfg₃ k hk) (n : Nat)
    (S : s.1=(.inr (.inr .rewind),false) ∨ s.1=(.inr (.inr .done),false)) :
    ((warmDdfBRFirstCutKeepUnit₃ hk Hk).run n s).1.2=false := by
  let G := warmDdfBRFirstCutKeepUnit₃ hk Hk
  have Closed (s : DdfBRFirstCutTaggedCfg₃ k hk)
      (S : s.1=(.inr (.inr .rewind),false) ∨ s.1=(.inr (.inr .done),false)) :
      (G.advance s).1=(.inr (.inr .rewind),false) ∨
        (G.advance s).1=(.inr (.inr .done),false) := by
    rcases s with ⟨q,bank⟩
    rcases S with S | S
    · change q=(.inr (.inr .rewind),false) at S
      subst q
      let heads := fun j => (bank j).head
      obtain ⟨r,row,E,Shape⟩ := ddfBRRewindTransition₃
        (coldSubTargetPorts (warmDdfBRFirstCutPorts₃ k)) heads
      have R : (warmDdfBRFirstCut₃ hk Hk).transition (.inr (.inr .rewind)) heads =
          some (.inr (.inr r),row) := by
        change (((residentTapeMachine _ denseMACTail).transition .rewind heads).map
          (fun z => (Sum.inr z.1,z.2))).map (fun z => (Sum.inr z.1,z.2))=_
        rw [E]
        rfl
      have Row : G.transition (.inr (.inr .rewind),false) heads =
          some ((.inr (.inr r),warmDdfBRKeptSingletonTag₃ (k:=k) (hk:=hk)
            (.inr (.inr .rewind)) (.inr (.inr r)) false),row) := by
        change ((warmDdfBRFirstCut₃ hk Hk).transition (.inr (.inr .rewind)) heads).map _=_
        rw [R]
        rfl
      have T : (G.advance ((.inr (.inr .rewind),false),bank)).1 =
          (.inr (.inr r),warmDdfBRKeptSingletonTag₃ (k:=k) (hk:=hk)
            (.inr (.inr .rewind)) (.inr (.inr r)) false) := by
        unfold FixedBitMultitape.advance FixedBitMultitape.step
        change (((G.transition (.inr (.inr .rewind),false) heads).map _ :
          Option (DdfBRFirstCutTaggedCfg₃ k hk)).getD _).1 = _
        simp only [Row,Option.map_some,Option.getD_some]
      rcases Shape with rfl | rfl
      · exact .inl T
      · exact .inr T
    · change q=(.inr (.inr .done),false) at S
      subst q
      exact .inr rfl
  change (G.run n s).1.2=false
  induction n generalizing s with
  | zero =>
    rcases S with S | S <;> exact congrArg Prod.snd S
  | succ n IH => exact IH (G.advance s) (Closed s S)

private theorem ddfExactFirstHalt₃ {Q : Type} {N : Nat}
    (M : FixedBitMultitape Q N) (s : FixedBitMultitape.Config Q N) (t : Nat)
    (Stop : M.step (M.run t s)=none) (Live : ∀ i<t, M.step (M.run i s)≠none) :
    M.runToHalt t s=some (t,M.run t s) := by
  obtain ⟨j,J,E⟩ := M.runToHalt_of_run s t Stop
  have K : j=t := by
    by_contra C
    obtain ⟨R,H,_⟩ := M.runToHalt_spec _ _ _ _ E
    exact Live j (lt_of_le_of_ne J C) (R.symm ▸ H)
  rwa [K] at E

set_option maxHeartbeats 1500000 in
private theorem warmDdfBRFirstCutKeepUnit_finish₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s out : FixedBitMultitape.Config (DdfBRFirstCutControl₃ k hk) (tapesR₀ k+1))
    (t len : Nat) (Trace : (warmDdfBRFirstCut₃ hk Hk).runToHalt t s=some (t,out))
    (V : out.1=.inr (.inr .done) →
      DenseMACPositiveTrimVisit (fun q => .inr (.inr q)) (warmDdfBRFirstCut₃ hk Hk) s len) :
    ∃ singleton, (warmDdfBRFirstCutKeepUnit₃ hk Hk).runToHalt t ((s.1,false),s.2)=
      some (t,((out.1,singleton),out.2)) ∧
      (out.1=.inr (.inr .done) → singleton=decide (len=1)) := by
  let A := warmDdfBRFirstCut₃ hk Hk
  let G := warmDdfBRFirstCutKeepUnit₃ hk Hk
  let start : DdfBRFirstCutTaggedCfg₃ k hk := ((s.1,false),s.2)
  let z := G.run t start
  obtain ⟨At,Stop,Live⟩ := A.runToHalt_spec _ _ _ _ Trace
  have View (n : Nat) : warmDdfBRForgetUnit₃ (G.run n start)=A.run n s :=
    warmDdfBRFirstCutKeepUnit_run₃ hk Hk start n
  have Step (n : Nat) :
      G.step (G.run n start)=(A.step (A.run n s)).map
        (fun z' => ((z'.1,warmDdfBRKeptSingletonTag₃ (G.run n start).1.1 z'.1
          (G.run n start).1.2),z'.2)) := by
    rw [←View n]
    exact warmDdfBRFirstCutKeepUnit_step₃ hk Hk _
  have Done := ddfExactFirstHalt₃ G start t (by rw [Step,At,Stop]; rfl)
    (fun n N S => Live n N (by simpa only [Step,Option.map_eq_none_iff] using S))
  have Read : warmDdfBRForgetUnit₃ z=out := (View t).trans At
  have Phase : z.1.1=out.1 :=
    congrArg (fun q : FixedBitMultitape.Config (DdfBRFirstCutControl₃ k hk) (tapesR₀ k+1) => q.1) Read
  have Bank : z.2=out.2 :=
    congrArg (fun q : FixedBitMultitape.Config (DdfBRFirstCutControl₃ k hk) (tapesR₀ k+1) => q.2) Read
  have Z : z=((out.1,z.1.2),out.2) := Prod.ext (Prod.ext Phase rfl) Bank
  refine ⟨z.1.2,Done.trans (congrArg (fun c => some (t,c)) Z),?_⟩
  intro Positive
  obtain ⟨e,Probe,Rewind,Next⟩ := V Positive
  have Project (n : Nat) : (G.run n start).1.1=(A.run n s).1 :=
    congrArg Prod.fst (View n)
  have Before : e+1<t := by
    by_contra C
    have D : e+1=t+(e+1-t) := by omega
    have Absorb (d : Nat) : A.run d out=out := by
      induction d with
      | zero => rfl
      | succ d IH => simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,Stop,Option.getD_none] using IH
    have H : A.run (e+1) s=out := by rw [D,FixedBitMultitape.run_add,At,Absorb]
    rw [H,Positive] at Rewind
    have Bad : PublicHigherDerivativeTrim.Phase.done=.rewind := Sum.inr.inj (Sum.inr.inj Rewind)
    cases Bad
  have Edge (n : Nat) (N : n<t) :
      (G.run (n+1) start).1.2=warmDdfBRKeptSingletonTag₃ (A.run n s).1
        (A.run (n+1) s).1 (G.run n start).1.2 := by
    have AddA : A.run (n+1) s=A.advance (A.run n s) := FixedBitMultitape.run_add A n 1 s
    have AddG : G.run (n+1) start=G.advance (G.run n start) := FixedBitMultitape.run_add G n 1 start
    cases C : A.step (A.run n s) with
    | none => exact (Live n N C).elim
    | some u =>
      rw [AddA,AddG]
      simp only [FixedBitMultitape.advance,Step,C,Option.map_some,Option.getD_some,Project]
  have Flag : (G.run (e+1) start).1.2=true := by
    rw [Edge e (by omega),Probe,Rewind]
    rfl
  have NextFlag := Edge (e+1) Before
  change (G.run (e+2) start).1.2=warmDdfBRKeptSingletonTag₃ (A.run (e+1) s).1
    (A.run (e+2) s).1 (G.run (e+1) start).1.2 at NextFlag
  by_cases Single : len=1
  · rw [ite_eq_left Single] at Next
    rw [Rewind,Next,Flag] at NextFlag
    change (G.run (e+2) start).1.2=true at NextFlag
    have Same : e+2=t := by
      by_contra C
      have Early : e+2<t := by omega
      have H : A.step (A.run (e+2) s)=none := by
        unfold FixedBitMultitape.step
        rw [Next]
        rfl
      exact Live _ Early H
    simpa only [z,Same,decide_eq_true Single] using NextFlag
  · rw [ite_eq_right Single] at Next
    rw [Rewind,Next] at NextFlag
    have Quiet : (G.run (e+2) start).1=(.inr (.inr .rewind),false) :=
      Prod.ext ((Project _).trans Next) NextFlag
    let d := t-(e+2)
    have D : t=e+2+d := by dsimp only [d]; omega
    have K : (G.run d (G.run (e+2) start)).1.2=false :=
      warmDdfBRFalseRewindRun₃ hk Hk (G.run (e+2) start) d (.inl Quiet)
    have Result : z.1.2=false := by
      change (G.run t start).1.2=false
      rw [D,FixedBitMultitape.run_add]
      exact K
    simpa only [decide_eq_false Single] using Result

private theorem ddfPositiveTrimVisit_paidThen₃ {Q R : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (B : FixedBitMultitape R N)
    (admit : Q → Bool) (start : R) (s : FixedBitMultitape.Config Q N)
    (bank : Fin N → Tape Bool) (u : Nat)
    (lift : PublicHigherDerivativeTrim.Phase → R) (len : Nat)
    (Enter : (macPaidThen A B admit start).run u (.inl s.1,s.2)=(.inr start,bank))
    (V : DenseMACPositiveTrimVisit lift B (start,bank) len) :
    DenseMACPositiveTrimVisit (fun q => .inr (lift q))
      (macPaidThen A B admit start) (.inl s.1,s.2) len := by
  obtain ⟨e,U,W,F⟩ := V
  have At (n : Nat) :
      ((macPaidThen A B admit start).run (u+n) (.inl s.1,s.2)).1 =
        .inr ((B.run n (start,bank)).1) := by
    have X : (macPaidThen A B admit start).run (u+n) (.inl s.1,s.2) =
        (.inr (B.run n (start,bank)).1,(B.run n (start,bank)).2) := by
      rw [FixedBitMultitape.run_add,Enter]
      exact (ddf_on_origin CSLibDenseMACPrefix
        PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_last)
          A B admit start n (start,bank)
    exact congrArg Prod.fst X
  refine ⟨u+e,(At e).trans (congrArg Sum.inr U),?_,?_⟩
  · rw [Nat.add_assoc]
    exact (At (e+1)).trans (congrArg Sum.inr W)
  · rw [Nat.add_assoc]
    exact (At (e+2)).trans (congrArg Sum.inr F)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The selected packed observation enters the unchanged product exactly
once, and its own framed word, local modulus, and restored scratch enter
the first fraction-free cut. The test readback is the original compared
pair, not a separately mounted divisor. This stops at the actual trim. -/
theorem mountedWarmDdfBRFirstCutWithSpareAndUnit₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (a : Nat) (Pos : 0<a) (rs gs : List (ZMod p)) (Nonempty : rs≠[])
    (Safe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (CanR : PublicFactorInputCodec.CanonicalDense rs) (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (MonicR : (PublicFactorOutputCodec.ofDense rs).Monic)
    (NonzeroG : PublicFactorOutputCodec.ofDense gs≠0)
    (Less : (PublicFactorOutputCodec.ofDense gs).natDegree < (PublicFactorOutputCodec.ofDense rs).natDegree)
    (i : Nat) (trimmed : Fin (tapes₃ k) → Tape Bool) (compared : Fin (tapesR₀ k) → Tape Bool)
    (swept packed : Fin (tapesR₀ k+1) → Tape Bool)
    (Test : ∀ v, trimmed (address₃ k 4 v)=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v)
    (CompareFrame : ∀ j, compared ((ddfR0Core₃ k).address j)=trimmed j)
    (SweepFrame : ∀ j, warmDdfC0WorkDisposable₃ k j=false → swept j.castSucc=compared j)
    (Packed : (warmDdfBRPacked₃ k).runToHalt i (.inl (.inl .copy),swept)=
      some (i,(.inr (.inr (.inr (.compute ()))),packed)))
    (Prepared :
      let active := ddfBRLiveEntry₃ k hk (ddfBRActualPayload₃ rs gs a)
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => packed ((warmDdfC0LoanPorts₃ k).address j))=active)
    (Before : ∀ j, engineSpan k≤j.val → packed j=swept j) :
    let m := PublicFactorInputCodec.rawWidth p
    let w := m+a
    let n := rs.length
    let W := PublicNonmonicPowerIngress.mountedWidth p
    let H := PublicFactorOutputCodec.ofDense rs
    let g := PublicFactorOutputCodec.ofDense gs
    ∃ (j : Nat) (out : FixedBitMultitape.Config (DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃)
        (tapesR₀ k+1)) (kept : List (ZMod p)),
      j ≤ (i+1+(residentOperandBudgetAt k (w*n) w w (m+1) w n m+1+((2*m+4)*n+1)))+1+
        (2*((PublicFactorInputCodec.paddedCoefficients gs).length+1)+
          gs.length*(1+(PublicRemainderCancel.diffCost W+1))+3+
          PublicRemainderDecision.tailCost W ((W+1)*n) n) ∧
      (warmDdfBRFirstCut₃ hk Hk).runToHalt j (.inl (.inl (.inl (.inl .copy))),swept)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr (.inr .tail)) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ PublicFactorOutputCodec.ofDense kept≠0 ∧
          out.1=.inr (.inr .done))) ∧
      PublicFactorOutputCodec.ofDense kept=H*C g.leadingCoeff-X^(H.natDegree-g.natDegree)*g ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree < H.natDegree ∧
      normalize (EuclideanDomain.gcd g (PublicFactorOutputCodec.ofDense kept))=
        normalize (EuclideanDomain.gcd H g) ∧
      (∀ v, out.2 ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v))))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (warmDdfBRDivisorOwner₃ k v)=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v) ∧
      (∀ j, engineSpan k≤j.val → (∀ v, j≠warmDdfBRDivisorOwner₃ k v) → out.2 j=swept j) ∧
      DenseMACBRCutLoans p (warmDdfBRFirstCutPorts₃ k) out.2 ∧
      DdfBRSpareLoans (k:=k) (warmDdfC0LoanPorts₃ k) out.2 ∧
      ∃ singleton, (warmDdfBRFirstCutKeepUnit₃ hk Hk).runToHalt j
          ((.inl (.inl (.inl (.inl .copy))),false),swept)=
        some (j,((out.1,singleton),out.2)) ∧
        (out.1=.inr (.inr .done) → singleton=decide (kept.length=1)) := by
  intro m w n W H g
  let A := warmDdfBRProduct₃ hk Hk
  let ambient := warmDdfC0LoanPorts₃ k
  let divisor := warmDdfBRDivisorOwner₃ k
  let ports := warmDdfBRFirstCutPorts₃ k
  let B := denseMACBRFirstCutCore ports
  have Addr := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutPortAt)
      ambient divisor (warmDdfBRDivisorOff₃ k)
  obtain ⟨t,bank,Clock,Product,Word,_,_,Frame,Prime,Blank,Spare⟩ :=
    mountedWarmDdfBRProductWithSpareLoans₃ hk Hk a Pos rs gs Nonempty Safe i swept packed
      Packed Prepared Before
  change t ≤ i+1+(residentOperandBudgetAt k (w*n) w w (m+1) w n m+1+((2*m+4)*n+1)) at Clock
  have SweptG (v : Bool) : swept (divisor v)=macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v := by
    have High := ddfBRSourcePair_high₃ k (false,v)
    change swept (((ddfR0Cmp₃ k).address (macComparePort false v)).castSucc)=_
    refine (SweepFrame _ (warmDdfC0Work_disabled_above₃ k _ High)).trans ?_
    rw [ddfR0Cmp_at₃]
    exact (CompareFrame (address₃ k 4 v)).trans (Test v)
  let d := rs.length-gs.length
  let low := rs.take d
  let high := rs.drop d
  let b := g.leadingCoeff
  have Join : low++high=rs := List.take_append_drop _ _
  have PosR : 0<H.natDegree := lt_of_le_of_lt (Nat.zero_le _) Less
  have DegR : H.natDegree=rs.length-1 := PublicFactorInputCodec.ofDense_degree rs CanR
  have DegG : g.natDegree=gs.length-1 := PublicFactorInputCodec.ofDense_degree gs CanG
  have GPos : 0<gs.length := by
    rcases CanG with E | E
    · omega
    · exact Nat.zero_lt_one.trans E.1
  have Fit : gs.length≤rs.length := by
    have L : g.natDegree<H.natDegree := Less
    rw [DegR,DegG] at L
    omega
  have HighLen : high.length=gs.length := by
    change (rs.drop d).length=gs.length
    rw [List.length_drop]
    dsimp only [d]
    omega
  have LowLen : low.length=H.natDegree-g.natDegree := by
    change (rs.take d).length=H.natDegree-g.natDegree
    rw [List.length_take,DegR,DegG]
    dsimp only [d]
    omega
  have Len : (low.map (· * b)++high.map (· * b)).length=n := by
    rw [←List.map_append,Join,List.length_map]
  have X₀ (v : Bool) : bank (ports.address (coldSubPort 0 v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients
        (low.map (· * b)++high.map (· * b))).reverse,[]⟩ v := by
    change bank ((denseMACBRCutPorts ambient divisor (warmDdfBRDivisorOff₃ k)).address (coldSubPort 0 v))=_
    rw [Addr,←List.map_append,Join]
    exact Word v
  have G₀ (v : Bool) : bank (ports.address (coldSubPort 1 v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v := by
    change bank ((denseMACBRCutPorts ambient divisor (warmDdfBRDivisorOff₃ k)).address (coldSubPort 1 v))=_
    rw [Addr]
    exact (Frame _ (ddfBRSourcePair_high₃ k (false,v))).trans (SweptG v)
  have P₀ (v : Bool) : bank (ports.address (coldSubPort 2 v))=
      prepackedWordTape [] (canonicalBits W p) v := by
    change bank ((denseMACBRCutPorts ambient divisor (warmDdfBRDivisorOff₃ k)).address (coldSubPort 2 v))=_
    rw [Addr]
    exact Prime v
  have Z₀ (v : Bool) : bank (ports.address (coldSubPort 3 v))=Tape.mk₁ [] := by
    change bank ((denseMACBRCutPorts ambient divisor (warmDdfBRDivisorOff₃ k)).address (coldSubPort 3 v))=_
    rw [Addr]
    exact Blank v
  obtain ⟨q,out,kept,Bound,Done,Shape,Value,Read,Gread,Park,Loans,Visit⟩ :=
    mountedDenseMACBRFirstCutCoreWithLoansAndVisit ports bank (low.map (· * b)) (high.map (· * b)) gs
      (by simpa only [List.length_map] using HighLen) X₀ G₀ P₀ Z₀
  let s : FixedBitMultitape.Config (DdfBRProductPhase₃ k hk) (tapesR₀ k+1) :=
    (.inl (.inl (.inl .copy)),swept)
  let z : FixedBitMultitape.Config (DdfBRProductPhase₃ k hk) (tapesR₀ k+1) :=
    (.inr (.inr .outputBack),bank)
  let go : DdfBRProductPhase₃ k hk → Bool := fun q => warmDdfBRProductDone₃ q
  let start : DdfBRFirstCutPhase₃ := .inl (.inl .seekDivisor)
  have Run : A.runToHalt t s=some (t,z) := Product
  obtain ⟨Actual,Halt,_⟩ := A.runToHalt_spec s t t z Run
  obtain ⟨u,U,Enter⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_first)
      A B go start s z t Actual Halt rfl
  obtain ⟨j,J,Finish⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_finish)
      A B go start s bank out u q Enter Done
  have Formula : PublicFactorOutputCodec.ofDense kept=H*C b-X^(H.natDegree-g.natDegree)*g := by
    rw [Value]
    change PublicFactorOutputCodec.ofDense (PublicRemainderCancel.crossCoeffs low high gs b)=_
    rw [PublicRemainderCancel.cross_formula _ _ _ _ HighLen,Join,LowLen]
  rw [Len] at Bound
  refine ⟨j,(.inr out.1,out.2),kept,J.trans (Nat.add_le_add (U.trans (Nat.succ_le_succ Clock)) Bound),
    Finish,?_,Formula,?_,?_,?_,?_,?_,Loans,?_,?_⟩
  · rcases Shape with ⟨Z,T⟩ | ⟨Can,NZ,T⟩
    · exact .inl ⟨Z,congrArg Sum.inr T⟩
    · exact .inr ⟨Can,NZ,congrArg Sum.inr T⟩
  · rw [Formula]
    exact PublicRemainderCancel.leading_drops MonicR PosR Less.le
  · rw [Formula]
    exact PublicRemainderCancel.normalized_gcd_preserved H g b
      (Polynomial.leadingCoeff_ne_zero.mpr NonzeroG) (H.natDegree-g.natDegree)
  · intro v
    have E := Read v
    change out.2 ((denseMACBRCutPorts ambient divisor (warmDdfBRDivisorOff₃ k)).address (coldSubPort 0 v))=_ at E
    rw [Addr] at E
    exact E
  · intro v
    have E := Gread v
    change out.2 ((denseMACBRCutPorts ambient divisor (warmDdfBRDivisorOff₃ k)).address (coldSubPort 1 v))=_ at E
    rw [Addr] at E
    exact E
  · intro j High Other
    exact (Park j (denseMACBRCutPorts_away ambient divisor (warmDdfBRDivisorOff₃ k) j
      (warmDdfBRAboveOff₃ k j High) Other)).trans (Frame j High)
  · intro l Away v
    exact (Park _ (warmDdfBRSpareOffCut₃ k l Away v)).trans (Spare l Away v)
  · apply warmDdfBRFirstCutKeepUnit_finish₃ hk Hk _ (.inr out.1,out.2) j kept.length Finish
    intro Positive
    have P : out.1=.inr .done := Sum.inr.inj Positive
    exact ddfPositiveTrimVisit_paidThen₃ A B go start s bank u Sum.inr kept.length Enter (Visit P)

/-- Original same-run cut with local and spare loans. -/
theorem mountedWarmDdfBRFirstCutWithSpare₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (a : Nat) (Pos : 0<a) (rs gs : List (ZMod p)) (Nonempty : rs≠[])
    (Safe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (CanR : PublicFactorInputCodec.CanonicalDense rs) (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (MonicR : (PublicFactorOutputCodec.ofDense rs).Monic)
    (NonzeroG : PublicFactorOutputCodec.ofDense gs≠0)
    (Less : (PublicFactorOutputCodec.ofDense gs).natDegree < (PublicFactorOutputCodec.ofDense rs).natDegree)
    (i : Nat) (trimmed : Fin (tapes₃ k) → Tape Bool) (compared : Fin (tapesR₀ k) → Tape Bool)
    (swept packed : Fin (tapesR₀ k+1) → Tape Bool)
    (Test : ∀ v, trimmed (address₃ k 4 v)=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v)
    (CompareFrame : ∀ j, compared ((ddfR0Core₃ k).address j)=trimmed j)
    (SweepFrame : ∀ j, warmDdfC0WorkDisposable₃ k j=false → swept j.castSucc=compared j)
    (Packed : (warmDdfBRPacked₃ k).runToHalt i (.inl (.inl .copy),swept)=
      some (i,(.inr (.inr (.inr (.compute ()))),packed)))
    (Prepared :
      let active := ddfBRLiveEntry₃ k hk (ddfBRActualPayload₃ rs gs a)
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => packed ((warmDdfC0LoanPorts₃ k).address j))=active)
    (Before : ∀ j, engineSpan k≤j.val → packed j=swept j) :
    let m := PublicFactorInputCodec.rawWidth p
    let w := m+a
    let n := rs.length
    let W := PublicNonmonicPowerIngress.mountedWidth p
    let H := PublicFactorOutputCodec.ofDense rs
    let g := PublicFactorOutputCodec.ofDense gs
    ∃ (j : Nat) (out : FixedBitMultitape.Config (DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃)
        (tapesR₀ k+1)) (kept : List (ZMod p)),
      j ≤ (i+1+(residentOperandBudgetAt k (w*n) w w (m+1) w n m+1+((2*m+4)*n+1)))+1+
        (2*((PublicFactorInputCodec.paddedCoefficients gs).length+1)+
          gs.length*(1+(PublicRemainderCancel.diffCost W+1))+3+
          PublicRemainderDecision.tailCost W ((W+1)*n) n) ∧
      (warmDdfBRFirstCut₃ hk Hk).runToHalt j (.inl (.inl (.inl (.inl .copy))),swept)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr (.inr .tail)) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ PublicFactorOutputCodec.ofDense kept≠0 ∧
          out.1=.inr (.inr .done))) ∧
      PublicFactorOutputCodec.ofDense kept=H*C g.leadingCoeff-X^(H.natDegree-g.natDegree)*g ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree < H.natDegree ∧
      normalize (EuclideanDomain.gcd g (PublicFactorOutputCodec.ofDense kept))=
        normalize (EuclideanDomain.gcd H g) ∧
      (∀ v, out.2 ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v))))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (warmDdfBRDivisorOwner₃ k v)=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v) ∧
      (∀ j, engineSpan k≤j.val → (∀ v, j≠warmDdfBRDivisorOwner₃ k v) → out.2 j=swept j) ∧
      DenseMACBRCutLoans p (warmDdfBRFirstCutPorts₃ k) out.2 ∧
      DdfBRSpareLoans (k:=k) (warmDdfC0LoanPorts₃ k) out.2 := by
  intro m w n W H g
  obtain ⟨j,out,kept,J,Trace,Shape,Value,Drop,Gcd,Read,Gread,Park,Loans,Spare,_⟩ :=
    mountedWarmDdfBRFirstCutWithSpareAndUnit₃ hk Hk a Pos rs gs Nonempty Safe CanR CanG MonicR NonzeroG Less
      i trimmed compared swept packed Test CompareFrame SweepFrame Packed Prepared Before
  exact ⟨j,out,kept,J,Trace,Shape,Value,Drop,Gcd,Read,Gread,Park,Loans,Spare⟩

/-- Original first-cut projection retaining the modulus and correction scratch. -/
theorem mountedWarmDdfBRFirstCutWithLoans₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (a : Nat) (Pos : 0<a) (rs gs : List (ZMod p)) (Nonempty : rs≠[])
    (Safe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (CanR : PublicFactorInputCodec.CanonicalDense rs) (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (MonicR : (PublicFactorOutputCodec.ofDense rs).Monic)
    (NonzeroG : PublicFactorOutputCodec.ofDense gs≠0)
    (Less : (PublicFactorOutputCodec.ofDense gs).natDegree < (PublicFactorOutputCodec.ofDense rs).natDegree)
    (i : Nat) (trimmed : Fin (tapes₃ k) → Tape Bool) (compared : Fin (tapesR₀ k) → Tape Bool)
    (swept packed : Fin (tapesR₀ k+1) → Tape Bool)
    (Test : ∀ v, trimmed (address₃ k 4 v)=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v)
    (CompareFrame : ∀ j, compared ((ddfR0Core₃ k).address j)=trimmed j)
    (SweepFrame : ∀ j, warmDdfC0WorkDisposable₃ k j=false → swept j.castSucc=compared j)
    (Packed : (warmDdfBRPacked₃ k).runToHalt i (.inl (.inl .copy),swept)=
      some (i,(.inr (.inr (.inr (.compute ()))),packed)))
    (Prepared :
      let active := ddfBRLiveEntry₃ k hk (ddfBRActualPayload₃ rs gs a)
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => packed ((warmDdfC0LoanPorts₃ k).address j))=active)
    (Before : ∀ j, engineSpan k≤j.val → packed j=swept j) :
    let m := PublicFactorInputCodec.rawWidth p
    let w := m+a
    let n := rs.length
    let W := PublicNonmonicPowerIngress.mountedWidth p
    let H := PublicFactorOutputCodec.ofDense rs
    let g := PublicFactorOutputCodec.ofDense gs
    ∃ (j : Nat) (out : FixedBitMultitape.Config (DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃)
        (tapesR₀ k+1)) (kept : List (ZMod p)),
      j ≤ (i+1+(residentOperandBudgetAt k (w*n) w w (m+1) w n m+1+((2*m+4)*n+1)))+1+
        (2*((PublicFactorInputCodec.paddedCoefficients gs).length+1)+
          gs.length*(1+(PublicRemainderCancel.diffCost W+1))+3+
          PublicRemainderDecision.tailCost W ((W+1)*n) n) ∧
      (warmDdfBRFirstCut₃ hk Hk).runToHalt j (.inl (.inl (.inl (.inl .copy))),swept)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr (.inr .tail)) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ PublicFactorOutputCodec.ofDense kept≠0 ∧
          out.1=.inr (.inr .done))) ∧
      PublicFactorOutputCodec.ofDense kept=H*C g.leadingCoeff-X^(H.natDegree-g.natDegree)*g ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree < H.natDegree ∧
      normalize (EuclideanDomain.gcd g (PublicFactorOutputCodec.ofDense kept))=
        normalize (EuclideanDomain.gcd H g) ∧
      (∀ v, out.2 ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v))))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (warmDdfBRDivisorOwner₃ k v)=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v) ∧
      (∀ j, engineSpan k≤j.val → (∀ v, j≠warmDdfBRDivisorOwner₃ k v) → out.2 j=swept j) ∧
      DenseMACBRCutLoans p (warmDdfBRFirstCutPorts₃ k) out.2 := by
  intro m w n W H g
  obtain ⟨j,out,kept,J,Trace,Shape,Value,Drop,Gcd,Read,Gread,Park,Loans,_⟩ :=
    mountedWarmDdfBRFirstCutWithSpare₃ hk Hk a Pos rs gs Nonempty Safe CanR CanG MonicR NonzeroG Less
      i trimmed compared swept packed Test CompareFrame SweepFrame Packed Prepared Before
  exact ⟨j,out,kept,J,Trace,Shape,Value,Drop,Gcd,Read,Gread,Park,Loans⟩

/-- Original mounted first-cut projection, without the post-cut loan readbacks. -/
theorem mountedWarmDdfBRFirstCut₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (a : Nat) (Pos : 0<a) (rs gs : List (ZMod p)) (Nonempty : rs≠[])
    (Safe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (CanR : PublicFactorInputCodec.CanonicalDense rs) (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (MonicR : (PublicFactorOutputCodec.ofDense rs).Monic)
    (NonzeroG : PublicFactorOutputCodec.ofDense gs≠0)
    (Less : (PublicFactorOutputCodec.ofDense gs).natDegree < (PublicFactorOutputCodec.ofDense rs).natDegree)
    (i : Nat) (trimmed : Fin (tapes₃ k) → Tape Bool) (compared : Fin (tapesR₀ k) → Tape Bool)
    (swept packed : Fin (tapesR₀ k+1) → Tape Bool)
    (Test : ∀ v, trimmed (address₃ k 4 v)=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v)
    (CompareFrame : ∀ j, compared ((ddfR0Core₃ k).address j)=trimmed j)
    (SweepFrame : ∀ j, warmDdfC0WorkDisposable₃ k j=false → swept j.castSucc=compared j)
    (Packed : (warmDdfBRPacked₃ k).runToHalt i (.inl (.inl .copy),swept)=
      some (i,(.inr (.inr (.inr (.compute ()))),packed)))
    (Prepared :
      let active := ddfBRLiveEntry₃ k hk (ddfBRActualPayload₃ rs gs a)
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => packed ((warmDdfC0LoanPorts₃ k).address j))=active)
    (Before : ∀ j, engineSpan k≤j.val → packed j=swept j) :
    let m := PublicFactorInputCodec.rawWidth p
    let w := m+a
    let n := rs.length
    let W := PublicNonmonicPowerIngress.mountedWidth p
    let H := PublicFactorOutputCodec.ofDense rs
    let g := PublicFactorOutputCodec.ofDense gs
    ∃ (j : Nat) (out : FixedBitMultitape.Config (DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃)
        (tapesR₀ k+1)) (kept : List (ZMod p)),
      j ≤ (i+1+(residentOperandBudgetAt k (w*n) w w (m+1) w n m+1+((2*m+4)*n+1)))+1+
        (2*((PublicFactorInputCodec.paddedCoefficients gs).length+1)+
          gs.length*(1+(PublicRemainderCancel.diffCost W+1))+3+
          PublicRemainderDecision.tailCost W ((W+1)*n) n) ∧
      (warmDdfBRFirstCut₃ hk Hk).runToHalt j (.inl (.inl (.inl (.inl .copy))),swept)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr (.inr .tail)) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ PublicFactorOutputCodec.ofDense kept≠0 ∧
          out.1=.inr (.inr .done))) ∧
      PublicFactorOutputCodec.ofDense kept=H*C g.leadingCoeff-X^(H.natDegree-g.natDegree)*g ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree < H.natDegree ∧
      normalize (EuclideanDomain.gcd g (PublicFactorOutputCodec.ofDense kept))=
        normalize (EuclideanDomain.gcd H g) ∧
      (∀ v, out.2 ((warmDdfC0LoanPorts₃ k).address
          ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v))))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (warmDdfBRDivisorOwner₃ k v)=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v) ∧
      ∀ j, engineSpan k≤j.val → (∀ v, j≠warmDdfBRDivisorOwner₃ k v) → out.2 j=swept j := by
  intro m w n W H g
  obtain ⟨j,out,kept,J,Trace,Shape,Value,Drop,Gcd,Read,Gread,Park,_⟩ :=
    mountedWarmDdfBRFirstCutWithLoans₃ hk Hk a Pos rs gs Nonempty Safe CanR CanG MonicR NonzeroG Less
      i trimmed compared swept packed Test CompareFrame SweepFrame Packed Prepared Before
  exact ⟨j,out,kept,J,Trace,Shape,Value,Drop,Gcd,Read,Gread,Park⟩

private def warmDdfBRGRewindPorts₃ (k : Nat) : ResidentTapeLanes 2 (tapesR₀ k+1) :=
  macStaticLanes (fun j => warmDdfBRDivisorOwner₃ k (finTwoEquiv j))
    ((warmDdfBRDivisorOwner₃ k).injective.comp finTwoEquiv.injective)

private def warmDdfBRGRewind₃ (k : Nat) :=
  residentTapeMachine (warmDdfBRGRewindPorts₃ k)
    (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macDdfR0Rewind)

private def warmDdfBRPostComparePorts₃ (k : Nat) : ResidentTapeLanes 4 (tapesR₀ k+1) :=
  (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutAlignPorts)
    (warmDdfBRFirstCutPorts₃ k)

private def warmDdfBRGRewound₃ : MacDdfR0Rewind → Bool
  | .inr .done => true
  | _ => false

private def warmDdfBRCompareOldG₃ (k : Nat) :=
  macPaidThen (warmDdfBRGRewind₃ k) (residentTapeMachine (warmDdfBRPostComparePorts₃ k) denseMACCompare)
    warmDdfBRGRewound₃ .scan

private def warmDdfBRFirstCutPositive₃ {k : Nat} {hk : 0<k} :
    (DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃) → Bool
  | .inr (.inr .done) => true
  | _ => false

/-- After a positive first cut, rewind only its original right-fenced
test and classify the two canonical rows with the existing comparator.
The old all-zero halt is not admitted. -/
def warmDdfBRPostCutCompare₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  macPaidThen (warmDdfBRFirstCut₃ hk Hk) (warmDdfBRCompareOldG₃ k)
    (fun q => warmDdfBRFirstCutPositive₃ q) (.inl (.inl ()))

private def warmDdfBRNotUnitThenCompare₃ {k : Nat} {hk : 0<k} :
    (DdfBRFirstCutControl₃ k hk × Bool) → Bool
  | (_,true) => false
  | (q,false) => warmDdfBRFirstCutPositive₃ q

/-- At the same first-cut halt, keep zero and positive singletons on
the actual cut board. Only a longer positive result pays the existing
entry row to the old-divisor rewind/comparison. -/
def warmDdfBRPostCutUnitOrCompare₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  macPaidThen (warmDdfBRFirstCutKeepUnit₃ hk Hk) (warmDdfBRCompareOldG₃ k)
    warmDdfBRNotUnitThenCompare₃ (.inl (.inl ()))

set_option maxHeartbeats 1500000 in
/-- The selected caller consumes the first halt already produced by
`mountedWarmDdfBRFirstCutWithSpareAndUnit₃`. No second cutoff, reread
or comparison on the refused branches. The live branch enters the old
comparison with its same board and one paid gate. -/
theorem mountedWarmDdfBRPostCutUnitOrCompare₃ {k : Nat} (hk : 0<k) (Hk : 1<k)
    (s out : FixedBitMultitape.Config (DdfBRFirstCutControl₃ k hk) (tapesR₀ k+1))
    (t : Nat) (singleton : Bool)
    (Seen : (warmDdfBRFirstCutKeepUnit₃ hk Hk).runToHalt t ((s.1,false),s.2)=
      some (t,((out.1,singleton),out.2))) :
    let M := warmDdfBRPostCutUnitOrCompare₃ hk Hk
    let inlet := (Sum.inl (s.1,false),s.2)
    let cut := (Sum.inl (out.1,singleton),out.2)
    M.run t inlet=cut ∧
      ((out.1=.inr (.inr .tail) ∨ singleton=true) →
        M.runToHalt t inlet=some (t,cut)) ∧
      (out.1=.inr (.inr .done) → singleton=false →
        M.run (t+1) inlet=(.inr (.inl (.inl ())),out.2)) := by
  intro M inlet cut
  let G := warmDdfBRFirstCutKeepUnit₃ hk Hk
  let source : DdfBRFirstCutTaggedCfg₃ k hk := ((s.1,false),s.2)
  let reached : DdfBRFirstCutTaggedCfg₃ k hk := ((out.1,singleton),out.2)
  let embed (z : DdfBRFirstCutTaggedCfg₃ k hk) :
      FixedBitMultitape.Config
        ((DdfBRFirstCutControl₃ k hk × Bool) ⊕ (MacDdfR0Rewind ⊕ DenseMACComparePhase))
        (tapesR₀ k+1) := (.inl z.1,z.2)
  obtain ⟨At,Stop,Live⟩ := G.runToHalt_spec _ _ _ _ Seen
  have Follow {u v : DdfBRFirstCutTaggedCfg₃ k hk} (H : G.step u=some v) :
      M.step (embed u)=some (embed v) := by
    rcases u with ⟨q,b⟩
    cases C : G.transition q (fun j => (b j).head) with
    | none => simp only [FixedBitMultitape.step,C,Option.map_none,reduceCtorEq] at H
    | some row =>
      rcases row with ⟨r,row⟩
      simp only [FixedBitMultitape.step,C,Option.map_some,Option.some.injEq] at H
      rw [←H]
      have C' : (warmDdfBRFirstCutKeepUnit₃ hk Hk).transition q (fun j => (b j).head)=
          some (r,row) := C
      simp only [embed,M,warmDdfBRPostCutUnitOrCompare₃,macPaidThen,FixedBitMultitape.step,
        C',Option.map_some]
  have Prefix (j : Nat) (J : j≤t) : M.run j inlet=embed (G.run j source) :=
    (ddf_on_origin CSLibDenseColdFirstRelay
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.live_prefix)
      G M embed (fun H => Follow H) j source (fun i I => Live i (lt_of_lt_of_le I J))
  have Run : M.run t inlet=cut := (Prefix t le_rfl).trans (congrArg embed At)
  have NoRow : G.transition reached.1 (fun j => (reached.2 j).head)=none :=
    Option.map_eq_none_iff.mp Stop
  refine ⟨Run,?_,?_⟩
  · intro Refuse
    have Refused : warmDdfBRNotUnitThenCompare₃ reached.1=false := by
      change warmDdfBRNotUnitThenCompare₃ (out.1,singleton)=false
      rcases Refuse with Zero | Unit
      · rw [Zero]
        cases singleton <;> rfl
      · rw [Unit]
        rfl
    have Final : M.step cut=none := by
      change M.step (embed reached)=none
      change ((macPaidThen G (warmDdfBRCompareOldG₃ k) warmDdfBRNotUnitThenCompare₃
        (.inl (.inl ()))).step (.inl reached.1,reached.2))=none
      simp only [FixedBitMultitape.step,macPaidThen,NoRow,Refused,Bool.false_eq_true,ite_false,Option.map_none]
    have F := ddfExactFirstHalt₃ M inlet t (Run.symm ▸ Final) (fun j J H => by
      rw [Prefix j J.le] at H
      cases C : G.step (G.run j source) with
      | none => exact Live j J C
      | some z => rw [Follow C] at H; cases H)
    rwa [Run] at F
  · intro Positive NotUnit
    have Admit : warmDdfBRNotUnitThenCompare₃ reached.1=true := by
      change warmDdfBRNotUnitThenCompare₃ (out.1,singleton)=true
      rw [Positive,NotUnit]
      rfl
    rw [FixedBitMultitape.run_add,Run]
    exact (ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_admit)
        G (warmDdfBRCompareOldG₃ k) warmDdfBRNotUnitThenCompare₃ (.inl (.inl ())) reached Stop Admit

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The selected old-g rewind and comparator use the same observed
positive cut. The result stays on its untouched left-fenced pair, the
test is now left-fenced, and none of the other heads has changed. -/
theorem mountedWarmDdfBRPostCutCompare₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (swept : Fin (tapesR₀ k+1) → Tape Bool) (t : Nat)
    (cut : FixedBitMultitape.Config (DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃) (tapesR₀ k+1))
    (kept gs : List (ZMod p))
    (Run : (warmDdfBRFirstCut₃ hk Hk).runToHalt t (.inl (.inl (.inl (.inl .copy))),swept)=
      some (t,cut))
    (Positive : cut.1=.inr (.inr .done))
    (CanX : PublicFactorInputCodec.CanonicalDense kept) (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (OnX : ∀ v, cut.2 ((warmDdfC0LoanPorts₃ k).address
        ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v))))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v)
    (OnG : ∀ v, cut.2 (warmDdfBRDivisorOwner₃ k v)=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v) :
    let a := (PublicFactorInputCodec.rawWidth p+2)*min kept.length gs.length
    let smaller := decide
      ((PublicFactorOutputCodec.ofDense kept).natDegree < (PublicFactorOutputCodec.ofDense gs).natDegree)
    ∃ (j : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      j ≤ t+1+(((PublicFactorInputCodec.paddedCoefficients gs).length+2)+1+((a+1)+(a+1))) ∧
      (warmDdfBRPostCutCompare₃ hk Hk).runToHalt j (.inl (.inl (.inl (.inl (.inl .copy)))),swept)=
        some (j,(.inr (.inr (.done smaller)),out)) ∧
      (∀ v, out (warmDdfBRDivisorOwner₃ k v)=macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v) ∧
      ∀ j, (∀ v, j≠warmDdfBRDivisorOwner₃ k v) → out j=cut.2 j := by
  intro a smaller
  let L := warmDdfBRGRewindPorts₃ k
  let M := warmDdfBRGRewind₃ k
  let P := warmDdfBRPostComparePorts₃ k
  let C := residentTapeMachine P denseMACCompare
  let G := warmDdfBRDivisorOwner₃ k
  let D := warmDdfC0LoanPorts₃ k
  let X := fun v : Bool => D.address ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v)))
  let cs := PublicFactorInputCodec.paddedCoefficients gs
  have GAt (v : Bool) : L.address (finTwoEquiv.symm v)=G v := by
    change G (finTwoEquiv (finTwoEquiv.symm v))=G v
    rw [Equiv.apply_symm_apply]
  have Off (j : Fin (tapesR₀ k+1)) (Away : ∀ v, j≠G v) : L.select j=none := by
    cases E : L.select j with
    | none => rfl
    | some i => exact (Away (finTwoEquiv i) (L.exactSelect j i E).symm).elim
  have XA (v u : Bool) : X v≠G u := by
    intro E
    have H := D.selected ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v)))
    change D.select (X v)=_ at H
    rw [E,show D.select (G u)=none from warmDdfBRDivisorOff₃ k u] at H
    cases H
  have At (side v : Bool) : P.address (macComparePort side v)=if side then G v else X v := by
    change ((ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutAlignPorts)
        (warmDdfBRFirstCutPorts₃ k)).address (macComparePort side v)=_
    rw [(ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutAlignAt)]
    cases side
    · exact (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutPortAt)
        D G (warmDdfBRDivisorOff₃ k) 0 v
    · exact (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutPortAt)
        D G (warmDdfBRDivisorOff₃ k) 1 v
  obtain ⟨r,z,R,Rewind,Tag,LeftG,Held⟩ :=
    (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.mountedMacDdfR0Rewind)
      L cut.2 cs (by intro v; rw [GAt]; exact OnG v)
  have On (side v : Bool) : z.2 (P.address (macComparePort side v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (if side then gs else kept)⟩ v := by
    rw [At]
    cases side
    · exact (Held (X v) (Off _ (XA v))).trans (OnX v)
    · have E := LeftG v
      rwa [GAt] at E
  let c := (a+1)+(a+1)
  let o := C.run c (.scan,z.2)
  obtain ⟨CT,CH,CK⟩ := mountedDenseMACCompare P z.2 kept gs CanX CanG On
  have Ch : C.step o=none := CH
  obtain ⟨b,B,End⟩ := C.runToHalt_of_run (.scan,z.2) c Ch
  have First := (ddf_on_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) C (.scan,z.2) o c b End
  have MR : M.runToHalt r (.inl (),cut.2)=some (r,z) := Rewind
  obtain ⟨AtR,HaltR,_⟩ := M.runToHalt_spec _ _ _ _ MR
  obtain ⟨m,MM,EnterR⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_first)
      M C warmDdfBRGRewound₃ .scan (.inl (),cut.2) z r AtR HaltR (by rw [Tag]; rfl)
  obtain ⟨n,NN,DoneR⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_finish)
      M C warmDdfBRGRewound₃ .scan (.inl (),cut.2) z.2 o m b EnterR First
  let A := warmDdfBRFirstCut₃ hk Hk
  let start : FixedBitMultitape.Config (DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃) (tapesR₀ k+1) :=
    (.inl (.inl (.inl (.inl .copy))),swept)
  let k₀ : MacDdfR0Rewind ⊕ DenseMACComparePhase := .inl (.inl ())
  let go : (DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃) → Bool := fun q => warmDdfBRFirstCutPositive₃ q
  have FA : A.runToHalt t start=some (t,cut) := Run
  obtain ⟨AtA,HaltA,_⟩ := A.runToHalt_spec _ _ _ _ FA
  obtain ⟨l,LL,EnterA⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_first)
      A (warmDdfBRCompareOldG₃ k) go k₀ start cut t AtA HaltA (by rw [Positive]; rfl)
  have TagC : o.1=.done smaller := CT
  have DR : (warmDdfBRCompareOldG₃ k).runToHalt n (k₀,cut.2)=some (n,(.inr (.done smaller),o.2)) := by
    rw [←TagC]
    exact DoneR
  obtain ⟨j,J,Finish⟩ := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPaidThen_finish)
      A (warmDdfBRCompareOldG₃ k) go k₀ start cut.2 (.inr (.done smaller),o.2)
      l n EnterA DR
  have R' : r≤cs.length+2 := R
  have B' : b≤(a+1)+(a+1) := B
  have Bound : n≤(cs.length+2)+1+((a+1)+(a+1)) := by omega
  refine ⟨j,o.2,J.trans (Nat.add_le_add LL Bound),Finish,?_,?_⟩
  · intro v
    have E := LeftG v
    rw [GAt] at E
    exact (CK (G v)).trans E
  · intro j Away
    exact (CK j).trans (Held j (Off j Away))

private abbrev DdfBRPostComparePhase₃ (k : Nat) (hk : 0<k) :=
  (DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃) ⊕ (MacDdfR0Rewind ⊕ DenseMACComparePhase)

private def warmDdfBRPostLeadPorts₃ (k : Nat) (smaller : Bool) :=
  (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutLeadPorts)
    (warmDdfBRFirstCutPorts₃ k) smaller

/-- Dispatch from the literal completed comparison. The stored comparison
bit selects the same left-fenced smaller (or tied) row, not a copied
divisor, and both alternatives use the original cleared scratch. -/
def warmDdfBRPostCutLead₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :
    FixedBitMultitape (DdfBRPostComparePhase₃ k hk ⊕ (Bool × DenseMACLeadPhase)) (tapesR₀ k+1) where
  controlFinite := by
    let : Finite (DdfBRPostComparePhase₃ k hk) := (warmDdfBRPostCutCompare₃ hk Hk).controlFinite
    infer_instance
  transition q h := match q with
    | .inl a => match (warmDdfBRPostCutCompare₃ hk Hk).transition a h with
      | some (r,row) => some (.inl r,row)
      | none => match a with
        | .inr (.inr (.done smaller)) => some (.inr (smaller,.seek),fun j => (h j,none))
        | _ => none
    | .inr (smaller,a) =>
      ((residentTapeMachine (warmDdfBRPostLeadPorts₃ k smaller) denseMACLead).transition a h).map
        fun z => (.inr (smaller,z.1),z.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The nonconstant-side receipt of the actual post-cut comparer followed
by one paid admission and the existing mounted leading capture. The
quotient and normalization routes do not form part of this phase. -/
theorem mountedWarmDdfBRPostCutLead₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (swept : Fin (tapesR₀ k+1) → Tape Bool) (t : Nat)
    (cut : FixedBitMultitape.Config (DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃) (tapesR₀ k+1))
    (kept gs pre : List (ZMod p)) (b : ZMod p)
    (Run : (warmDdfBRFirstCut₃ hk Hk).runToHalt t (.inl (.inl (.inl (.inl .copy))),swept)=
      some (t,cut))
    (Positive : cut.1=.inr (.inr .done))
    (CanX : PublicFactorInputCodec.CanonicalDense kept) (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (OnX : ∀ v, cut.2 ((warmDdfC0LoanPorts₃ k).address
        ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v))))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v)
    (OnG : ∀ v, cut.2 (warmDdfBRDivisorOwner₃ k v)=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v)
    (Loans : DenseMACBRCutLoans p (warmDdfBRFirstCutPorts₃ k) cut.2)
    (Split : (if decide
      ((PublicFactorOutputCodec.ofDense kept).natDegree < (PublicFactorOutputCodec.ofDense gs).natDegree)
        then kept else gs)=pre++[b]) (Proper : pre≠[]) :
    let a := (PublicFactorInputCodec.rawWidth p+2)*min kept.length gs.length
    let smaller := decide
      ((PublicFactorOutputCodec.ofDense kept).natDegree < (PublicFactorOutputCodec.ofDense gs).natDegree)
    let ds := if smaller then kept else gs
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      j ≤ t+1+(((PublicFactorInputCodec.paddedCoefficients gs).length+2)+1+((a+1)+(a+1)))+
        1+macLeadCost (PublicFactorInputCodec.paddedCoefficients pre).length w ∧
      (warmDdfBRPostCutLead₃ hk Hk).runToHalt j
        (.inl (.inl (.inl (.inl (.inl (.inl .copy))))),swept)=some (j,(.inr (smaller,.done),out)) ∧
      0<(PublicFactorOutputCodec.ofDense ds).natDegree ∧
      (∀ v, out ((warmDdfBRFirstCutPorts₃ k).address (coldSubPort 3 v))=
        seedPlace ⟨[],canonicalBits w (PublicFactorOutputCodec.ofDense ds).leadingCoeff.val⟩ v) ∧
      (∀ v, out ((warmDdfBRFirstCutPorts₃ k).address (coldSubPort 2 v))=
        prepackedWordTape [] (canonicalBits w p) v) ∧
      (∀ v, out (warmDdfBRDivisorOwner₃ k v)=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v) ∧
      (∀ v, out ((warmDdfBRFirstCutPorts₃ k).address (coldSubPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      ∀ j, (∀ v, j≠warmDdfBRDivisorOwner₃ k v) →
        (∀ v, j≠(warmDdfBRFirstCutPorts₃ k).address (coldSubPort 3 v)) → out j=cut.2 j := by
  intro a smaller ds w
  let A := warmDdfBRPostCutCompare₃ hk Hk
  let M := warmDdfBRPostCutLead₃ hk Hk
  let P := warmDdfBRFirstCutPorts₃ k
  let L := warmDdfBRPostLeadPorts₃ k smaller
  let C := residentTapeMachine L denseMACLead
  let s : FixedBitMultitape.Config (DdfBRPostComparePhase₃ k hk) (tapesR₀ k+1) :=
    (.inl (.inl (.inl (.inl (.inl .copy)))),swept)
  have GAt (v : Bool) : P.address (coldSubPort 1 v)=warmDdfBRDivisorOwner₃ k v :=
    (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutPortAt)
      (warmDdfC0LoanPorts₃ k) (warmDdfBRDivisorOwner₃ k) (warmDdfBRDivisorOff₃ k) 1 v
  have XAt (v : Bool) : P.address (coldSubPort 0 v)=(warmDdfC0LoanPorts₃ k).address
      ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v))) :=
    (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutPortAt)
      (warmDdfC0LoanPorts₃ k) (warmDdfBRDivisorOwner₃ k) (warmDdfBRDivisorOff₃ k) 0 v
  have Apart {i j : Fin 4} (N : i≠j) (v u : Bool) :
      P.address (coldSubPort i v)≠P.address (coldSubPort j u) :=
    (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutRoleNe)
      P N v u
  have LAt (side v : Bool) : L.address (macComparePort side v)=
      P.address (coldSubPort (if side then 3 else if smaller then 0 else 1) v) :=
    (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutLeadAt)
      P smaller side v
  obtain ⟨q,bank,Q,Seen,G,Park⟩ :=
    mountedWarmDdfBRPostCutCompare₃ hk Hk swept t cut kept gs Run Positive CanX CanG OnX OnG
  let z : FixedBitMultitape.Config (DdfBRPostComparePhase₃ k hk) (tapesR₀ k+1) :=
    (.inr (.inr (.done smaller)),bank)
  have SeenA : A.runToHalt q s=some (q,z) := Seen
  have LeftX (v : Bool) : bank (P.address (coldSubPort 0 v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v := by
    refine (Park _ (fun u => ?_)).trans ((congrArg cut.2 (XAt v)).trans (OnX v))
    rw [←GAt]
    exact Apart (by decide : (0 : Fin 4)≠1) v u
  have LeftG (v : Bool) : bank (P.address (coldSubPort 1 v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v :=
    (congrArg bank (GAt v)).trans (G v)
  have Selected (v : Bool) : bank (L.address (macComparePort false v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (pre++[b])⟩ v := by
    rw [LAt,←Split]
    change bank (P.address (coldSubPort (if smaller then 0 else 1) v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (if smaller then kept else gs)⟩ v
    by_cases K : smaller=true
    · rw [ite_eq_left K,ite_eq_left K]
      exact LeftX v
    · rw [ite_eq_right K,ite_eq_right K]
      exact LeftG v
  have Blank (v : Bool) : bank (L.address (macComparePort true v))=seedPlace ⟨[],[]⟩ v := by
    rw [LAt]
    change bank (P.address (coldSubPort 3 v))=_
    refine (Park _ (fun u => ?_)).trans ((Loans.2 v).trans ?_)
    · rw [←GAt]
      exact Apart (by decide : (3 : Fin 4)≠1) v u
    · cases v <;> rfl
  let bits := canonicalBits w b.val
  let n := macLeadCost (PublicFactorInputCodec.paddedCoefficients pre).length bits.length
  let u := C.run n (.seek,bank)
  obtain ⟨Tag,Stop,Restore,Result,Frame⟩ := mountedDenseMACLeadCanonical L bank pre b Selected Blank
  have UTag : u.1=.done := Tag
  have UStop : C.step u=none := Stop
  have TailFrame (j : Fin (tapesR₀ k+1)) (Away : ∀ v, j≠P.address (coldSubPort 3 v)) :
      u.2 j=bank j :=
    (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutLead_onlyScratch)
      P smaller u.2 bank Restore Frame j Away
  have Gate : M.advance (.inl z.1,z.2)=(.inr (smaller,.seek),bank) := by
    simp only [M,warmDdfBRPostCutLead₃,FixedBitMultitape.advance,FixedBitMultitape.step]
    exact Prod.ext rfl (funext fun j => Tape.write_self _)
  have Enter : M.run (q+1) (.inl s.1,s.2)=(.inr (smaller,.seek),bank) := by
    apply (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.foldRoute)
      A M Sum.inl _ s z q _ SeenA Gate
    apply (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macMonicEmbedStep)
    intro x h y row E
    change (warmDdfBRPostCutCompare₃ hk Hk).transition x h=some (y,row) at E
    simp only [M,warmDdfBRPostCutLead₃,E]
  have Follows (x : FixedBitMultitape.Config DenseMACLeadPhase (tapesR₀ k+1)) :
      M.step (.inr (smaller,x.1),x.2)=
        (C.step x).map (fun c => (.inr (smaller,c.1),c.2)) := by
    simp only [FixedBitMultitape.step,M,warmDdfBRPostCutLead₃,C,Option.map_map]
    rfl
  have Tail (l : Nat) (x : FixedBitMultitape.Config DenseMACLeadPhase (tapesR₀ k+1)) :
      M.run l (.inr (smaller,x.1),x.2)=
        (.inr (smaller,(C.run l x).1),(C.run l x).2) := by
    induction l generalizing x with
    | zero => rfl
    | succ l IH =>
      cases E : C.step x <;>
        simp only [FixedBitMultitape.run,FixedBitMultitape.advance,Follows,E,
          Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,IH]
  let out : FixedBitMultitape.Config (DdfBRPostComparePhase₃ k hk ⊕ (Bool × DenseMACLeadPhase))
      (tapesR₀ k+1) := (.inr (smaller,.done),u.2)
  have Full : M.run (q+1+n) (.inl s.1,s.2)=out := by
    rw [FixedBitMultitape.run_add,Enter]
    have K := Tail n (.seek,bank)
    change M.run n (.inr (smaller,.seek),bank)=(.inr (smaller,u.1),u.2) at K
    rw [K,UTag]
  have Halt : M.step out=none := by
    have E := Follows u
    rw [UStop,Option.map_none,UTag] at E
    exact E
  obtain ⟨j,J,Done⟩ := M.runToHalt_of_run (.inl s.1,s.2) (q+1+n) (Full.symm ▸ Halt)
  have End := (ddf_on_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M
      (.inl s.1,s.2) _ _ j Done
  rw [Full] at End
  have Bound : q ≤ t+1+(((PublicFactorInputCodec.paddedCoefficients gs).length+2)+1+((a+1)+(a+1))) := Q
  have N : n=macLeadCost (PublicFactorInputCodec.paddedCoefficients pre).length w := by
    simp only [n,bits,canonicalBits_length]
  have Split' : ds=pre++[b] := Split
  have Can : PublicFactorInputCodec.CanonicalDense (pre++[b]) := by
    rw [←Split']
    change PublicFactorInputCodec.CanonicalDense (if smaller then kept else gs)
    by_cases K : smaller=true
    · rw [ite_eq_left K]
      exact CanX
    · rw [ite_eq_right K]
      exact CanG
  have D : (PublicFactorOutputCodec.ofDense (pre++[b])).natDegree=pre.length := by
    simpa using PublicFactorInputCodec.ofDense_degree (pre++[b]) Can
  have Leading : (PublicFactorOutputCodec.ofDense ds).leadingCoeff=b := by
    rw [Split']
    change (PublicFactorOutputCodec.ofDense (pre++[b])).coeff
      (PublicFactorOutputCodec.ofDense (pre++[b])).natDegree=b
    rw [D]
    change ((pre++[b])[pre.length]?).getD 0=b
    simp only [List.getElem?_concat_length,Option.getD_some]
  refine ⟨j,u.2,J.trans (by rw [N]; exact Nat.add_le_add_right (Nat.add_le_add_right Bound 1) _),
    End,?_,?_,?_,?_,?_,?_⟩
  · rw [Split',D]
    exact List.length_pos_iff.mpr Proper
  · intro v
    have E := Result v
    change u.2 (L.address (macComparePort true v)) = seedPlace ⟨[],bits⟩ v at E
    rw [LAt] at E
    rw [Leading]
    exact E
  · intro v
    refine (TailFrame _ (Apart (by decide : (2 : Fin 4)≠3) v)).trans ((Park _ ?_).trans (Loans.1 v))
    intro u
    rw [←GAt]
    exact Apart (by decide : (2 : Fin 4)≠1) v u
  · intro v
    rw [←GAt]
    exact (TailFrame _ (Apart (by decide : (1 : Fin 4)≠3) v)).trans (LeftG v)
  · intro v
    exact (TailFrame _ (Apart (by decide : (0 : Fin 4)≠3) v)).trans (LeftX v)
  · intro j A B
    exact (TailFrame j B).trans (Park j A)


private abbrev DdfBRPostLeadPhase₃ (k : Nat) (hk : 0<k) :=
  DdfBRPostComparePhase₃ k hk ⊕ (Bool × DenseMACLeadPhase)

private def warmDdfBRUnframeLoanIndex₃ (k : Nat) (i : Fin 2) : Fin (toomRoleLoanCount k) :=
  ⟨i.val+1,by
    have L := i.isLt
    unfold toomRoleLoanCount
    omega⟩

private theorem warmDdfBRUnframeLoan_ne₃ (k : Nat) (i : Fin 2) :
    warmDdfBRUnframeLoanIndex₃ k i≠residentDrainLoanIndex k := by
  intro E
  have H := congrArg Fin.val E
  change i.val+1=0 at H
  omega

private def warmDdfBRUnframeLoanAddr₃ (k : Nat) (i : Fin 2) (v : Bool) : Fin (tapesR₀ k+1) :=
  (warmDdfC0LoanPorts₃ k).address
    ((residentDenseNumber k).symm (.inl (.inr (warmDdfBRUnframeLoanIndex₃ k i),v)))

private theorem warmDdfBRUnframeLoan_inj₃ (k : Nat) :
    Function.Injective (fun q : Fin 2 × Bool => warmDdfBRUnframeLoanAddr₃ k q.1 q.2) := by
  intro x y E
  have H := Sum.inl.inj ((residentDenseNumber k).symm.injective
    ((ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macAddressInj)
      (warmDdfC0LoanPorts₃ k) E))
  have L := Sum.inr.inj (congrArg (fun q : ResidentDenseLane k × Bool => q.1) H)
  refine Prod.ext (Fin.ext ?_) (congrArg (fun q : ResidentDenseLane k × Bool => q.2) H)
  have V := congrArg Fin.val L
  change x.1.val+1=y.1.val+1 at V
  omega

private theorem warmDdfBRUnframeLoan_cutApart₃ (k : Nat) (j : Fin 4) (v : Bool) (i : Fin 2) (u : Bool) :
    (warmDdfBRFirstCutPorts₃ k).address (coldSubPort j v)≠warmDdfBRUnframeLoanAddr₃ k i u := by
  intro E
  have H := warmDdfBRSpareOffCut₃ k (warmDdfBRUnframeLoanIndex₃ k i)
    (warmDdfBRUnframeLoan_ne₃ k i) u
  change (warmDdfBRFirstCutPorts₃ k).select (warmDdfBRUnframeLoanAddr₃ k i u)=none at H
  rw [←E,(warmDdfBRFirstCutPorts₃ k).selected] at H
  cases H

private theorem warmDdfBRUnframeLoan_offAmbient₃ (k : Nat) (j : Fin (tapesR₀ k+1))
    (H : (warmDdfC0LoanPorts₃ k).select j=none) (i : Fin 2) (v : Bool) :
    j≠warmDdfBRUnframeLoanAddr₃ k i v := by
  intro E
  change j=(warmDdfC0LoanPorts₃ k).address _ at E
  rw [E,(warmDdfC0LoanPorts₃ k).selected] at H
  cases H

private def warmDdfBRPostUnframeSlot₃ (i : Fin 3) : Option (Fin 2) :=
  ![none,some 0,some 1] i

private def warmDdfBRPostUnframeAddr₃ (k : Nat) (smaller : Bool) (i : Fin 3) (v : Bool) :
    Fin (tapesR₀ k+1) :=
  match warmDdfBRPostUnframeSlot₃ i with
  | none => (warmDdfBRFirstCutPorts₃ k).address (coldSubPort (if smaller then 1 else 0) v)
  | some l => warmDdfBRUnframeLoanAddr₃ k l v

private theorem warmDdfBRPostUnframe_inj₃ (k : Nat) (smaller : Bool) :
    Function.Injective (fun q : Fin 3 × Bool => warmDdfBRPostUnframeAddr₃ k smaller q.1 q.2) := by
  rintro ⟨i,v⟩ ⟨j,u⟩ E
  let code := warmDdfBRPostUnframeSlot₃
  have Code : Function.Injective code := by decide
  change warmDdfBRPostUnframeAddr₃ k smaller i v=warmDdfBRPostUnframeAddr₃ k smaller j u at E
  cases I : code i with
  | none =>
    cases J : code j with
    | none =>
      change warmDdfBRPostUnframeSlot₃ i=none at I
      change warmDdfBRPostUnframeSlot₃ j=none at J
      simp only [warmDdfBRPostUnframeAddr₃,I,J] at E
      have A :=
        (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.coldSubNumber).symm.injective
          ((ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macAddressInj)
            (warmDdfBRFirstCutPorts₃ k) E)
      exact Prod.ext (Code (I.trans J.symm)) (congrArg (fun q : Fin 4 × Bool => q.2) A)
    | some l =>
      change warmDdfBRPostUnframeSlot₃ i=none at I
      change warmDdfBRPostUnframeSlot₃ j=some l at J
      simp only [warmDdfBRPostUnframeAddr₃,I,J] at E
      exact (warmDdfBRUnframeLoan_cutApart₃ k _ v l u E).elim
  | some l =>
    cases J : code j with
    | none =>
      change warmDdfBRPostUnframeSlot₃ i=some l at I
      change warmDdfBRPostUnframeSlot₃ j=none at J
      simp only [warmDdfBRPostUnframeAddr₃,I,J] at E
      exact (warmDdfBRUnframeLoan_cutApart₃ k _ u l v E.symm).elim
    | some r =>
      change warmDdfBRPostUnframeSlot₃ i=some l at I
      change warmDdfBRPostUnframeSlot₃ j=some r at J
      simp only [warmDdfBRPostUnframeAddr₃,I,J] at E
      have A : (l,v)=(r,u) := warmDdfBRUnframeLoan_inj₃ k E
      exact Prod.ext (Code (I.trans ((congrArg some (congrArg (fun q : Fin 2 × Bool => q.1) A)).trans J.symm)))
        (congrArg (fun q : Fin 2 × Bool => q.2) A)

private def warmDdfBRPostUnframePorts₃ (k : Nat) (smaller : Bool) :
    ResidentTapeLanes 6 (tapesR₀ k+1) :=
  macStaticLanes (fun j => warmDdfBRPostUnframeAddr₃ k smaller (ddfBRUnframeNumber j).1
    (ddfBRUnframeNumber j).2) (fun _ _ E =>
      ddfBRUnframeNumber.injective (warmDdfBRPostUnframe_inj₃ k smaller E))

private theorem warmDdfBRPostUnframeAt₃ (k : Nat) (smaller : Bool) (i : Fin 3) (v : Bool) :
    (warmDdfBRPostUnframePorts₃ k smaller).address (seedPort i v)=warmDdfBRPostUnframeAddr₃ k smaller i v := by
  change warmDdfBRPostUnframeAddr₃ k smaller
    (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).1
    (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).2=_
  rw [Equiv.apply_symm_apply]

private theorem warmDdfBRPostUnframe_frame₃ (k : Nat) (smaller : Bool) (bank out : Fin (tapesR₀ k+1) → Tape Bool)
    (Restore : ∀ v, out ((warmDdfBRPostUnframePorts₃ k smaller).address (seedPort 0 v))=
      bank ((warmDdfBRPostUnframePorts₃ k smaller).address (seedPort 0 v)))
    (Frame : ∀ a, (warmDdfBRPostUnframePorts₃ k smaller).select a=none → out a=bank a)
    (a : Fin (tapesR₀ k+1)) (Away : ∀ i v, a≠warmDdfBRUnframeLoanAddr₃ k i v) : out a=bank a := by
  let P := warmDdfBRPostUnframePorts₃ k smaller
  cases E : P.select a with
  | none => exact Frame a E
  | some j =>
    let q := ddfBRUnframeNumber j
    have J : seedPort q.1 q.2=j := ddfBRUnframeNumber.symm_apply_apply j
    have A : P.address (seedPort q.1 q.2)=a :=
      (congrArg P.address J).trans (P.exactSelect a j E)
    cases S : warmDdfBRPostUnframeSlot₃ q.1 with
    | none =>
      have Z : q.1=0 :=
        (by decide : Function.Injective warmDdfBRPostUnframeSlot₃) (S.trans rfl)
      rw [Z] at A
      rw [←A]
      exact Restore q.2
    | some i =>
      change (warmDdfBRPostUnframePorts₃ k smaller).address (seedPort q.1 q.2)=a at A
      rw [warmDdfBRPostUnframeAt₃] at A
      simp only [warmDdfBRPostUnframeAddr₃,S] at A
      exact (Away i q.2 A.symm).elim

/-- At the actual lead-capture stop, unframe the other, larger row into
the two original non-drain loans. The comparison bit chooses the row;
the leading scalar and both original packed rows remain owned. -/
def warmDdfBRLargerUnframe₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :
    FixedBitMultitape (DdfBRPostLeadPhase₃ k hk ⊕ (Bool × DenseMACUnframePhase)) (tapesR₀ k+1) where
  controlFinite := by
    let : Finite (DdfBRPostLeadPhase₃ k hk) := (warmDdfBRPostCutLead₃ hk Hk).controlFinite
    infer_instance
  transition q h := match q with
    | .inl a => match (warmDdfBRPostCutLead₃ hk Hk).transition a h with
      | some (r,row) => some (.inl r,row)
      | none => match a with
        | .inr (smaller,.done) => some (.inr (smaller,.copy),fun j => (h j,none))
        | _ => none
    | .inr (smaller,a) =>
      ((residentTapeMachine (warmDdfBRPostUnframePorts₃ k smaller) denseMACUnframe).transition a h).map
        fun z => (.inr (smaller,z.1),z.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The selected larger row is unframed once from the same reached lead
board. Count and raw digits are written into actual released loans 2
and 1, respectively. Neither scaling nor another cut is run. -/
theorem mountedWarmDdfBRLargerUnframe₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (swept : Fin (tapesR₀ k+1) → Tape Bool) (t : Nat)
    (cut : FixedBitMultitape.Config (DdfBRProductPhase₃ k hk ⊕ DdfBRFirstCutPhase₃) (tapesR₀ k+1))
    (kept gs pre : List (ZMod p)) (b : ZMod p)
    (Run : (warmDdfBRFirstCut₃ hk Hk).runToHalt t (.inl (.inl (.inl (.inl .copy))),swept)=
      some (t,cut))
    (Positive : cut.1=.inr (.inr .done))
    (CanX : PublicFactorInputCodec.CanonicalDense kept) (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (OnX : ∀ v, cut.2 ((warmDdfC0LoanPorts₃ k).address
        ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v))))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v)
    (OnG : ∀ v, cut.2 (warmDdfBRDivisorOwner₃ k v)=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v)
    (Loans : DenseMACBRCutLoans p (warmDdfBRFirstCutPorts₃ k) cut.2)
    (Spare : DdfBRSpareLoans (k:=k) (warmDdfC0LoanPorts₃ k) cut.2)
    (Split : (if decide
      ((PublicFactorOutputCodec.ofDense kept).natDegree < (PublicFactorOutputCodec.ofDense gs).natDegree)
        then kept else gs)=pre++[b]) (Proper : pre≠[]) :
    let a := (PublicFactorInputCodec.rawWidth p+2)*min kept.length gs.length
    let smaller := decide
      ((PublicFactorOutputCodec.ofDense kept).natDegree < (PublicFactorOutputCodec.ofDense gs).natDegree)
    let ds := if smaller then kept else gs
    let xs := if smaller then gs else kept
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      j ≤ t+1+(((PublicFactorInputCodec.paddedCoefficients gs).length+2)+1+((a+1)+(a+1)))+
        1+macLeadCost (PublicFactorInputCodec.paddedCoefficients pre).length w+
        1+2*(xs.length*(w+1)+1) ∧
      (warmDdfBRLargerUnframe₃ hk Hk).runToHalt j
        (.inl (.inl (.inl (.inl (.inl (.inl (.inl .copy)))))),swept)=some (j,(.inr (smaller,.ready),out)) ∧
      (∀ v, out (warmDdfBRUnframeLoanAddr₃ k 0 v)=
        seedPlace ⟨[],xs.flatMap (fun x => canonicalBits w x.val)⟩ v) ∧
      (∀ v, out (warmDdfBRUnframeLoanAddr₃ k 1 v)=seedPlace ⟨[],List.replicate xs.length true⟩ v) ∧
      (∀ v, out ((warmDdfBRFirstCutPorts₃ k).address (coldSubPort 3 v))=
        seedPlace ⟨[],canonicalBits w (PublicFactorOutputCodec.ofDense ds).leadingCoeff.val⟩ v) ∧
      (∀ v, out ((warmDdfBRFirstCutPorts₃ k).address (coldSubPort 2 v))=
        prepackedWordTape [] (canonicalBits w p) v) ∧
      (∀ v, out (warmDdfBRDivisorOwner₃ k v)=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v) ∧
      (∀ v, out ((warmDdfBRFirstCutPorts₃ k).address (coldSubPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      ∀ v, out (ddfBRSourcePair₃ k (true,v))=cut.2 (ddfBRSourcePair₃ k (true,v)) := by
  intro a smaller ds xs w
  let A := warmDdfBRPostCutLead₃ hk Hk
  let M := warmDdfBRLargerUnframe₃ hk Hk
  let C := warmDdfBRFirstCutPorts₃ k
  let P := warmDdfBRPostUnframePorts₃ k smaller
  let B := residentTapeMachine P denseMACUnframe
  let s : FixedBitMultitape.Config (DdfBRPostLeadPhase₃ k hk) (tapesR₀ k+1) :=
    (.inl (.inl (.inl (.inl (.inl (.inl .copy))))),swept)
  obtain ⟨q,bank,Q,Seen,_,Beta,Prime,G,X,Park⟩ :=
    mountedWarmDdfBRPostCutLead₃ hk Hk swept t cut kept gs pre b Run Positive CanX CanG OnX OnG
      Loans Split Proper
  let z : FixedBitMultitape.Config (DdfBRPostLeadPhase₃ k hk) (tapesR₀ k+1) :=
    (.inr (smaller,.done),bank)
  have SeenA : A.runToHalt q s=some (q,z) := Seen
  have GAt (v : Bool) : C.address (coldSubPort 1 v)=warmDdfBRDivisorOwner₃ k v :=
    (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutPortAt)
      (warmDdfC0LoanPorts₃ k) (warmDdfBRDivisorOwner₃ k) (warmDdfBRDivisorOff₃ k) 1 v
  have Source (v : Bool) : bank (P.address (seedPort 0 v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients xs⟩ v := by
    rw [warmDdfBRPostUnframeAt₃]
    change bank (C.address (coldSubPort (if smaller then 1 else 0) v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (if smaller then gs else kept)⟩ v
    by_cases K : smaller=true
    · rw [ite_eq_left K,ite_eq_left K,GAt]
      exact G v
    · rw [ite_eq_right K,ite_eq_right K]
      exact X v
  have Virgin (i : Fin 2) (v : Bool) :
      bank (warmDdfBRUnframeLoanAddr₃ k i v)=seedPlace ⟨[],[]⟩ v := by
    refine (Park _ ?_ ?_).trans ((Spare (warmDdfBRUnframeLoanIndex₃ k i)
      (warmDdfBRUnframeLoan_ne₃ k i) v).trans ?_)
    · intro u
      rw [←GAt]
      exact (warmDdfBRUnframeLoan_cutApart₃ k 1 u i v).symm
    · intro u
      exact (warmDdfBRUnframeLoan_cutApart₃ k 3 u i v).symm
    · cases v <;> rfl
  have Blank (i : Fin 3) (N : i≠0) (v : Bool) :
      bank (P.address (seedPort i v))=seedPlace ⟨[],[]⟩ v := by
    rw [warmDdfBRPostUnframeAt₃]
    fin_cases i
    · exact (N rfl).elim
    · exact Virgin 0 v
    · exact Virgin 1 v
  let n := 2*(xs.length*(w+1)+1)
  let u := B.run n (.copy,bank)
  obtain ⟨Tag,Stop,Restore,Raw,Count,Frame⟩ := mountedDenseMACUnframe P bank [] xs Source Blank
  have UTag : u.1=.ready := Tag
  have UStop : B.step u=none := Stop
  have TailFrame (j : Fin (tapesR₀ k+1)) (Away : ∀ i v, j≠warmDdfBRUnframeLoanAddr₃ k i v) :
      u.2 j=bank j :=
    warmDdfBRPostUnframe_frame₃ k smaller bank u.2 Restore Frame j Away
  have Gate : M.advance (.inl z.1,z.2)=(.inr (smaller,.copy),bank) := by
    simp only [M,warmDdfBRLargerUnframe₃,FixedBitMultitape.advance,FixedBitMultitape.step]
    exact Prod.ext rfl (funext fun j => Tape.write_self _)
  have Enter : M.run (q+1) (.inl s.1,s.2)=(.inr (smaller,.copy),bank) := by
    apply (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.foldRoute)
      A M Sum.inl _ s z q _ SeenA Gate
    apply (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macMonicEmbedStep)
    intro x h y row E
    change (warmDdfBRPostCutLead₃ hk Hk).transition x h=some (y,row) at E
    simp only [M,warmDdfBRLargerUnframe₃,E]
  have Follows (x : FixedBitMultitape.Config DenseMACUnframePhase (tapesR₀ k+1)) :
      M.step (.inr (smaller,x.1),x.2)=
        (B.step x).map (fun c => (.inr (smaller,c.1),c.2)) := by
    simp only [FixedBitMultitape.step,M,warmDdfBRLargerUnframe₃,B,Option.map_map]
    rfl
  have Tail (l : Nat) (x : FixedBitMultitape.Config DenseMACUnframePhase (tapesR₀ k+1)) :
      M.run l (.inr (smaller,x.1),x.2)=
        (.inr (smaller,(B.run l x).1),(B.run l x).2) := by
    induction l generalizing x with
    | zero => rfl
    | succ l IH =>
      cases E : B.step x <;>
        simp only [FixedBitMultitape.run,FixedBitMultitape.advance,Follows,E,
          Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,IH]
  let out : FixedBitMultitape.Config (DdfBRPostLeadPhase₃ k hk ⊕ (Bool × DenseMACUnframePhase))
      (tapesR₀ k+1) := (.inr (smaller,.ready),u.2)
  have Full : M.run (q+1+n) (.inl s.1,s.2)=out := by
    rw [FixedBitMultitape.run_add,Enter]
    have K := Tail n (.copy,bank)
    change M.run n (.inr (smaller,.copy),bank)=(.inr (smaller,u.1),u.2) at K
    rw [K,UTag]
  have Halt : M.step out=none := by
    have E := Follows u
    rw [UStop,Option.map_none,UTag] at E
    exact E
  obtain ⟨j,J,Done⟩ := M.runToHalt_of_run (.inl s.1,s.2) (q+1+n) (Full.symm ▸ Halt)
  have End := (ddf_on_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M
      (.inl s.1,s.2) _ _ j Done
  rw [Full] at End
  have Bound : q ≤ t+1+(((PublicFactorInputCodec.paddedCoefficients gs).length+2)+1+((a+1)+(a+1)))+
      1+macLeadCost (PublicFactorInputCodec.paddedCoefficients pre).length w := Q
  have CutFrame (r : Fin 4) (v : Bool) :
      u.2 (C.address (coldSubPort r v))=bank (C.address (coldSubPort r v)) :=
    TailFrame _ (warmDdfBRUnframeLoan_cutApart₃ k r v)
  refine ⟨j,u.2,J.trans (Nat.add_le_add_right (Nat.add_le_add_right Bound 1) n),End,
    ?_,?_,fun v => (CutFrame 3 v).trans (Beta v),fun v => (CutFrame 2 v).trans (Prime v),
    ?_,fun v => (CutFrame 0 v).trans (X v),?_⟩
  · intro v
    have R := Raw v
    rw [warmDdfBRPostUnframeAt₃] at R
    exact R
  · intro v
    have R := Count v
    rw [warmDdfBRPostUnframeAt₃] at R
    exact R
  · intro v
    rw [←GAt]
    exact (CutFrame 1 v).trans ((congrArg bank (GAt v)).trans (G v))
  · intro v
    let r := ddfBRSourcePair₃ k (true,v)
    have H := warmDdfBRAboveOff₃ k r (ddfBRSourcePair_high₃ k (true,v))
    refine (TailFrame r (warmDdfBRUnframeLoan_offAmbient₃ k r H)).trans (Park r ?_ ?_)
    · intro d E
      have K : (true,v)=(false,d) := ddfBRSourcePair_inj₃ k E
      cases congrArg (fun q : Bool × Bool => q.1) K
    · intro d E
      have Eq := (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRCutPortAt)
        (warmDdfC0LoanPorts₃ k) (warmDdfBRDivisorOwner₃ k) (warmDdfBRDivisorOff₃ k) 3 d
      have S : r=(warmDdfC0LoanPorts₃ k).address ((residentDenseNumber k).symm (.inl (.inl 10,d))) :=
        E.trans Eq
      rw [S,(warmDdfC0LoanPorts₃ k).selected] at H
      cases H

/-! First left half-GCD cut on the actual DDF loan board.
The runtime has no degree or width parameter. The source of the ruler
and the polynomial meaning of the reached split belong to the caller. -/

inductive DdfLeftHGCutPhase where
  | start | first | second (hasB one : Bool)
  | body (hasB again : Bool) | cut
  deriving DecidableEq, Fintype

private def ddfLeftHGIsData : Option PackedCell → Bool
  | some (.data _) => true
  | _ => false

private def ddfLeftHGIsSep : Option PackedCell → Bool
  | some .sep => true
  | _ => false

private def ddfLeftHGMark : Option PackedCell → Option Bool
  | some (.data true) => some true
  | none => some false
  | _ => none

private def ddfLeftHGRead (h : Fin 6 → Bool) (i : Fin 3) : Option PackedCell :=
  macPackedRead (fun v => h (seedPort i v))

private def ddfLeftHGRow (h : Fin 6 → Bool) (b c : Bool) (j : Fin 6) : Bool × Option Dir :=
  let i := (ddfBRUnframeNumber j).1
  (h j, if i=0 ∨ (i=1 ∧ b=true) ∨ (i=2 ∧ c=true) then some .right else none)

private def ddfLeftHGFirst (h : Fin 6 → Bool) :
    Option (DdfLeftHGCutPhase × (Fin 6 → Bool × Option Dir)) := do
  let c ← ddfLeftHGMark (ddfLeftHGRead h 2)
  let b ← match ddfLeftHGRead h 1 with
    | some (.data _) => some true
    | none => some false
    | some .sep => none
  if ddfLeftHGIsData (ddfLeftHGRead h 0) then
    some (.second b c,ddfLeftHGRow h b c)
  else none

private def ddfLeftHGCutCore : FixedBitMultitape DdfLeftHGCutPhase 6 where
  controlFinite := inferInstance
  transition q h :=
    let a := ddfLeftHGRead h 0
    let b := ddfLeftHGRead h 1
    let c := ddfLeftHGRead h 2
    let matchB := fun hasB (ok : Option PackedCell → Bool) =>
      if hasB then ok b else b.isNone
    match q with
    | .start => if ddfLeftHGMark c=some true then ddfLeftHGFirst h else none
    | .first => ddfLeftHGFirst h
    | .second hasB one => do
      let two ← ddfLeftHGMark c
      if ddfLeftHGIsData a && matchB hasB ddfLeftHGIsData && (!two || one) then
        some (.body hasB two,ddfLeftHGRow h hasB two)
      else none
    | .body hasB again =>
      if ddfLeftHGIsData a && matchB hasB ddfLeftHGIsData then
        some (.body hasB again,ddfLeftHGRow h hasB false)
      else if ddfLeftHGIsSep a && matchB hasB ddfLeftHGIsSep then
        some (if again then .first else .cut,ddfLeftHGRow h hasB false)
      else none
    | .cut => none

private def ddfLeftHGMarkOwner₃ (k : Nat) (v : Bool) : Fin (tapesR₀ k+1) :=
  ((ddfR0Core₃ k).address (oldAddress (oldAddress (highMarksAddress k v)))).castSucc

private def ddfLeftHGOwner₃ (k : Nat) (i : Fin 3) (v : Bool) : Fin (tapesR₀ k+1) :=
  (![ddfBRSourcePair₃ k (true,v),ddfBRSourcePair₃ k (false,v),ddfLeftHGMarkOwner₃ k v] :
    Fin 3 → Fin (tapesR₀ k+1)) i

private theorem ddfLeftHGOwner_value₃ (k : Nat) (i : Fin 3) (v : Bool) :
    (ddfLeftHGOwner₃ k i v).val=
      3*engineSpan k+(![35,29,20] : Fin 3 → Nat) i+(if v then 1 else 0) := by
  fin_cases i <;> cases v <;> rfl

private def ddfLeftHGCutPorts₃ (k : Nat) : ResidentTapeLanes 6 (tapesR₀ k+1) :=
  macStaticLanes (fun j => ddfLeftHGOwner₃ k (ddfBRUnframeNumber j).1
    (ddfBRUnframeNumber j).2) (by
      intro i j H
      apply ddfBRUnframeNumber.injective
      have K := congrArg Fin.val H
      change (ddfLeftHGOwner₃ k (ddfBRUnframeNumber i).1 (ddfBRUnframeNumber i).2).val=
        (ddfLeftHGOwner₃ k (ddfBRUnframeNumber j).1 (ddfBRUnframeNumber j).2).val at K
      simp only [ddfLeftHGOwner_value₃] at K
      have Apart : Function.Injective (fun x : Fin 3 × Bool =>
        (![35,29,20] : Fin 3 → Nat) x.1+(if x.2 then 1 else 0)) := by decide
      apply Apart
      dsimp only
      omega)

/-- At the reached cut, and not on its preceding separator row, the
actual B head can dispatch directly into the existing A unframe. -/
def warmDdfLeftHGToFirstCopy₃ (k : Nat) :
    FixedBitMultitape (DdfLeftHGCutPhase ⊕ DenseMACUnframePhase) (tapesR₀ k+1) where
  controlFinite := inferInstance
  transition q h :=
    let Cut := residentTapeMachine (ddfLeftHGCutPorts₃ k) ddfLeftHGCutCore
    let Copy := residentTapeMachine (ddfBRUnframePorts₃ k) denseMACUnframe
    let next := fun z => (Copy.transition z h).map fun (r,row) => (.inr r,row)
    match q with
    | .inl .cut =>
      if ddfLeftHGIsData (macPackedRead (fun v => h (ddfBRSourcePair₃ k (false,v)))) then
        next .copy
      else none
    | .inl z => (Cut.transition z h).map fun (r,row) => (.inl r,row)
    | .inr z => next z

/-- One existing stationary gate at the actual paid C0 loan stop. The
positive branch from the resulting cut to A's copy is already fused. -/
def warmDdfFirstResidualLeftHG₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  macPaidThen (warmDdfFirstResidualLoan₃ hk Hk) (warmDdfLeftHGToFirstCopy₃ k)
    (fun q => match q with | .inr .resetReady => true | _ => false) (.inl .start)

private abbrev ddfLeftHGCfg := FixedBitMultitape.Config DdfLeftHGCutPhase 6

private def ddfLeftHGImg (q : DdfLeftHGCutPhase) (a b c : PackedHead) : ddfLeftHGCfg :=
  (q,fun j => macPackedTape ((![a,b,c] : Fin 3 → PackedHead) (ddfBRUnframeNumber j).1)
    (ddfBRUnframeNumber j).2)

private theorem ddfLeftHGNumber (i : Fin 3) (v : Bool) :
    ddfBRUnframeNumber (seedPort i v)=(i,v) :=
  ddfBRUnframeNumber.apply_symm_apply _

private theorem ddfLeftHGImg_read (q : DdfLeftHGCutPhase) (a b c : PackedHead) (i : Fin 3) :
    ddfLeftHGRead (fun j => ((ddfLeftHGImg q a b c).2 j).head) i =
      ((![a,b,c] : Fin 3 → PackedHead) i).rest.head? := by
  change macPackedRead (fun v =>
    (macPackedTape ((![a,b,c] : Fin 3 → PackedHead) (ddfBRUnframeNumber (seedPort i v)).1)
      (ddfBRUnframeNumber (seedPort i v)).2).head)=_
  simp only [ddfLeftHGNumber]
  exact (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedReadRight) _

private def ddfLeftHGShift (w : PackedHead) (go : Bool) : PackedHead :=
  if go then
    match w.rest with
    | [] => w
    | x::xs => ⟨x::w.past,xs⟩
  else w

private theorem ddfLeftHGShift_correct (w : PackedHead) (v go : Bool)
    (On : go=true → w.rest≠[]) :
    (if go then (macPackedTape w v).move .right else macPackedTape w v) =
      macPackedTape (ddfLeftHGShift w go) v := by
  cases go with
  | false => rfl
  | true =>
    rcases w with ⟨past,rest⟩
    cases rest with
    | nil => exact (On rfl rfl).elim
    | cons x xs =>
      exact (ddf_on_origin CSLibDenseMACPrefix
        PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedRight) past xs x v

private theorem ddfLeftHGDrive (q q' : DdfLeftHGCutPhase) (a b c : PackedHead)
    (mb mc : Bool) (A : a.rest≠[]) (B : mb=true → b.rest≠[]) (C : mc=true → c.rest≠[])
    (E : let h := fun j => ((ddfLeftHGImg q a b c).2 j).head
      ddfLeftHGCutCore.transition q h=some (q',ddfLeftHGRow h mb mc)) :
    ddfLeftHGCutCore.step (ddfLeftHGImg q a b c)=
      some (ddfLeftHGImg q' (ddfLeftHGShift a true) (ddfLeftHGShift b mb) (ddfLeftHGShift c mc)) := by
  change (ddfLeftHGCutCore.transition q (fun j => ((ddfLeftHGImg q a b c).2 j).head)).map _=_
  rw [E]
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  obtain ⟨⟨i,v⟩,rfl⟩ := ddfBRUnframeNumber.symm.surjective j
  change warmResetApply (ddfLeftHGRow (fun j => ((ddfLeftHGImg q a b c).2 j).head)
    mb mc (ddfBRUnframeNumber.symm (i,v))) ((ddfLeftHGImg q a b c).2 (ddfBRUnframeNumber.symm (i,v))) = _
  simp only [ddfLeftHGRow,ddfLeftHGImg,Equiv.apply_symm_apply,warmResetApply,Tape.write_self]
  fin_cases i
  · exact ddfLeftHGShift_correct a v true (fun _ => A)
  · cases mb
    · exact ddfLeftHGShift_correct b v false B
    · exact ddfLeftHGShift_correct b v true B
  · cases mc
    · exact ddfLeftHGShift_correct c v false C
    · exact ddfLeftHGShift_correct c v true C

private abbrev ddfLeftHGLive :=
  (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ddfNativeLive) ddfLeftHGCutCore

private theorem ddfLeftHGLive_cons {n : Nat} {s u z : ddfLeftHGCfg}
    (Step : ddfLeftHGCutCore.step s=some u) (Tail : ddfLeftHGLive n u z) :
    ddfLeftHGLive (n+1) s z :=
  (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ddfNativeLive_cons) ddfLeftHGCutCore Step Tail

private def ddfLeftHGB (hasB : Bool) (pre : List PackedCell) (bits : List Bool)
    (tail : List PackedCell) : PackedHead :=
  ⟨pre,if hasB then packet bits++tail else []⟩

private def ddfLeftHGBEnd (hasB : Bool) (pre : List PackedCell) (bits : List Bool)
    (tail : List PackedCell) : PackedHead :=
  if hasB then ⟨(packet bits).reverse++pre,tail⟩ else ⟨pre,[]⟩

private def ddfLeftHGBPush (hasB : Bool) (pre : List PackedCell) (bit : Bool) : List PackedCell :=
  if hasB then .data bit::pre else pre

private theorem ddfLeftHGBodyLive (as bs : List Bool) (hasB again : Bool)
    (ap bp atail btail : List PackedCell) (count : PackedHead) (Len : bs.length=as.length) :
    ddfLeftHGLive (as.length+1)
      (ddfLeftHGImg (.body hasB again) ⟨ap,packet as++atail⟩
        (ddfLeftHGB hasB bp bs btail) count)
      (ddfLeftHGImg (if again then .first else .cut) ⟨(packet as).reverse++ap,atail⟩
        (ddfLeftHGBEnd hasB bp bs btail) count) := by
  induction as generalizing bs ap bp with
  | nil =>
    have E : bs=[] := List.length_eq_zero_iff.mp Len
    subst bs
    let q := DdfLeftHGCutPhase.body hasB again
    let z := if again then DdfLeftHGCutPhase.first else .cut
    let u : PackedHead := ⟨ap,.sep::atail⟩
    let v := ddfLeftHGB hasB bp [] btail
    have H := ddfLeftHGDrive q z u v count hasB false
      (by simp [u])
      (by cases hasB <;> simp [v,ddfLeftHGB,packet])
      (by simp)
      (by
        dsimp only [q]
        cases hasB <;> simp [z,ddfLeftHGCutCore,ddfLeftHGImg_read,u,v,ddfLeftHGB,
          packet,ddfLeftHGIsData,ddfLeftHGIsSep])
    have Step : ddfLeftHGCutCore.step (ddfLeftHGImg q u v count)=
        some (ddfLeftHGImg z ⟨.sep::ap,atail⟩ (ddfLeftHGBEnd hasB bp [] btail) count) := by
      cases hasB <;> simpa [u,v,ddfLeftHGB,ddfLeftHGBEnd,ddfLeftHGShift,packet] using H
    exact ddfLeftHGLive_cons Step ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | cons a as ih =>
    cases bs with
    | nil => simp at Len
    | cons b bs =>
      have Len' : bs.length=as.length := Nat.succ.inj Len
      let q := DdfLeftHGCutPhase.body hasB again
      let u : PackedHead := ⟨ap,.data a::(packet as++atail)⟩
      let v := ddfLeftHGB hasB bp (b::bs) btail
      have H := ddfLeftHGDrive q q u v count hasB false
        (by simp [u])
        (by cases hasB <;> simp [v,ddfLeftHGB,packet])
        (by simp)
        (by
          dsimp only [q]
          cases hasB <;> simp [ddfLeftHGCutCore,ddfLeftHGImg_read,u,v,ddfLeftHGB,
            packet,ddfLeftHGIsData])
      have Step : ddfLeftHGCutCore.step (ddfLeftHGImg q u v count)=
          some (ddfLeftHGImg q ⟨.data a::ap,packet as++atail⟩
            (ddfLeftHGB hasB (ddfLeftHGBPush hasB bp b) bs btail) count) := by
        cases hasB <;> simpa [u,v,ddfLeftHGB,ddfLeftHGBPush,ddfLeftHGShift,packet] using H
      have Next := ddfLeftHGLive_cons Step (ih bs (.data a::ap) (ddfLeftHGBPush hasB bp b) Len')
      cases hasB <;>
        simpa [q,u,v,ddfLeftHGB,ddfLeftHGBEnd,ddfLeftHGBPush,packet,List.reverse_cons,
          List.append_assoc] using Next

private def ddfLeftHGMarks (n : Nat) : List PackedCell :=
  List.replicate n (.data true)

private theorem ddfLeftHGMark_read (n : Nat) :
    ddfLeftHGMark (ddfLeftHGMarks n).head?=some (decide (0<n)) := by
  cases n <;> rfl

private theorem ddfLeftHGMark_shift (pre : List PackedCell) (n : Nat) :
    ddfLeftHGShift ⟨pre,ddfLeftHGMarks n⟩ (decide (0<n)) =
      ⟨ddfLeftHGMarks (min 1 n)++pre,ddfLeftHGMarks (n-1)⟩ := by
  cases n <;> rfl

private theorem ddfLeftHGMark_nonempty {n : Nat} (H : decide (0<n)=true) :
    ddfLeftHGMarks n≠[] := by
  intro E
  have Z := (List.replicate_eq_nil_iff _).mp E
  exact (Nat.not_lt_zero 0) (Z ▸ (of_decide_eq_true H : 0<n))

private theorem ddfLeftHGFirstTwo (a₀ a₁ b₀ b₁ : Bool) (as bs : List Bool)
    (hasB start : Bool) (ap bp cp atail btail : List PackedCell)
    (n : Nat) (Guard : start=true → 0<n) :
    ddfLeftHGLive 2
      (ddfLeftHGImg (if start then .start else .first) ⟨ap,packet (a₀::a₁::as)++atail⟩
        (ddfLeftHGB hasB bp (b₀::b₁::bs) btail) ⟨cp,ddfLeftHGMarks n⟩)
      (ddfLeftHGImg (.body hasB (decide (2≤n))) ⟨.data a₁::.data a₀::ap,packet as++atail⟩
        (ddfLeftHGB hasB (ddfLeftHGBPush hasB (ddfLeftHGBPush hasB bp b₀) b₁) bs btail)
        ⟨ddfLeftHGMarks (min 2 n)++cp,ddfLeftHGMarks (n-2)⟩) := by
  let q := if start then DdfLeftHGCutPhase.start else .first
  let one := decide (0<n)
  let again := decide (2≤n)
  let a : PackedHead := ⟨ap,packet (a₀::a₁::as)++atail⟩
  let b := ddfLeftHGB hasB bp (b₀::b₁::bs) btail
  let c : PackedHead := ⟨cp,ddfLeftHGMarks n⟩
  let a' : PackedHead := ⟨.data a₀::ap,packet (a₁::as)++atail⟩
  let b' := ddfLeftHGB hasB (ddfLeftHGBPush hasB bp b₀) (b₁::bs) btail
  let c' : PackedHead := ⟨ddfLeftHGMarks (min 1 n)++cp,ddfLeftHGMarks (n-1)⟩
  have H := ddfLeftHGDrive q (.second hasB one) a b c hasB one
    (by simp [a,packet])
    (by cases hasB <;> simp [b,ddfLeftHGB,packet])
    ddfLeftHGMark_nonempty
    (by
      cases start
      · cases hasB <;> simp [q,one,a,b,c,ddfLeftHGCutCore,ddfLeftHGFirst,ddfLeftHGImg_read,
          ddfLeftHGB,ddfLeftHGMark_read,ddfLeftHGIsData,packet]
      · have P := Guard rfl
        cases hasB <;> simp [q,one,a,b,c,P,ddfLeftHGCutCore,ddfLeftHGFirst,ddfLeftHGImg_read,
          ddfLeftHGB,ddfLeftHGMark_read,ddfLeftHGIsData,packet])
  have First : ddfLeftHGCutCore.step (ddfLeftHGImg q a b c)=
      some (ddfLeftHGImg (.second hasB one) a' b' c') := by
    have Shift : ddfLeftHGShift c one=c' := ddfLeftHGMark_shift cp n
    rw [Shift] at H
    cases hasB <;> simpa [a,a',b,b',ddfLeftHGShift,ddfLeftHGB,ddfLeftHGBPush,packet] using H
  have ReadLen : 0<n-1 ↔ 2≤n := by omega
  have Guard' : n≤1 ∨ one=true := by
    by_cases H : n≤1
    · exact Or.inl H
    · have P : 0<n := by omega
      exact Or.inr (decide_eq_true P)
  have CRead : decide (0<n-1)=again := by
    simp only [again,ReadLen]
  have H' := ddfLeftHGDrive (.second hasB one) (.body hasB again) a' b' c' hasB again
    (by simp [a',packet])
    (by cases hasB <;> simp [b',ddfLeftHGB,packet])
    (by intro R; exact ddfLeftHGMark_nonempty (CRead.trans R))
    (by
      cases hasB <;> simp [a',b',c',ddfLeftHGCutCore,ddfLeftHGImg_read,ddfLeftHGB,
        ddfLeftHGMark_read,ddfLeftHGIsData,packet]
      all_goals exact ⟨Guard',rfl,rfl⟩)
  have Shift' : ddfLeftHGShift c' again=
      ⟨ddfLeftHGMarks (min 2 n)++cp,ddfLeftHGMarks (n-2)⟩ := by
    have R : min 1 (n-1)+min 1 n=min 2 n := by omega
    rw [←CRead]
    have H := ddfLeftHGMark_shift (ddfLeftHGMarks (min 1 n)++cp) (n-1)
    have S : n-1-1=n-2 := by omega
    simpa only [c',←List.append_assoc,ddfLeftHGMarks,←List.replicate_add,R,S] using H
  rw [Shift'] at H'
  have Second : ddfLeftHGCutCore.step (ddfLeftHGImg (.second hasB one) a' b' c')=
      some (ddfLeftHGImg (.body hasB again) ⟨.data a₁::.data a₀::ap,packet as++atail⟩
        (ddfLeftHGB hasB (ddfLeftHGBPush hasB (ddfLeftHGBPush hasB bp b₀) b₁) bs btail)
        ⟨ddfLeftHGMarks (min 2 n)++cp,ddfLeftHGMarks (n-2)⟩) := by
    cases hasB <;> simpa [a',b',ddfLeftHGShift,ddfLeftHGB,ddfLeftHGBPush,packet] using H'
  exact ddfLeftHGLive_cons First (ddfLeftHGLive_cons Second
    ⟨rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩)

private theorem ddfLeftHGRecord (a b : List Bool) (hasB start : Bool)
    (ap bp cp atail btail : List PackedCell) (n : Nat)
    (Len : b.length=a.length) (Wide : 2≤a.length) (Guard : start=true → 0<n) :
    ddfLeftHGLive (a.length+1)
      (ddfLeftHGImg (if start then .start else .first) ⟨ap,packet a++atail⟩
        (ddfLeftHGB hasB bp b btail) ⟨cp,ddfLeftHGMarks n⟩)
      (ddfLeftHGImg (if 2≤n then .first else .cut) ⟨(packet a).reverse++ap,atail⟩
        (ddfLeftHGBEnd hasB bp b btail)
        ⟨ddfLeftHGMarks (min 2 n)++cp,ddfLeftHGMarks (n-2)⟩) := by
  rcases a with _|⟨a₀,_|⟨a₁,as⟩⟩
  · simp at Wide
  · simp at Wide
  rcases b with _|⟨b₀,_|⟨b₁,bs⟩⟩
  · simp at Len
  · simp at Len
  have Same : bs.length=as.length := Nat.succ.inj (Nat.succ.inj Len)
  have T := ddfLeftHGFirstTwo a₀ a₁ b₀ b₁ as bs hasB start ap bp cp atail btail n Guard
  have B := ddfLeftHGBodyLive as bs hasB (decide (2≤n))
    (.data a₁::.data a₀::ap) (ddfLeftHGBPush hasB (ddfLeftHGBPush hasB bp b₀) b₁)
    atail btail ⟨ddfLeftHGMarks (min 2 n)++cp,ddfLeftHGMarks (n-2)⟩ Same
  have R := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ddfNativeLive_join) ddfLeftHGCutCore T B
  cases hasB <;> simpa [ddfLeftHGBEnd,ddfLeftHGBPush,packet,List.reverse_cons,
    List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using R

private abbrev ddfLeftHGPad {p : Nat} (cs : List (ZMod p)) : List PackedCell :=
  PublicFactorInputCodec.paddedCoefficients cs

private theorem ddfLeftHGPad_nil {p : Nat} : ddfLeftHGPad ([] : List (ZMod p))=[] := rfl

private def ddfLeftHGWord {p : Nat} [Fact p.Prime] (x : ZMod p) : List Bool :=
  canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) x.val

private theorem ddfLeftHGPad_cons {p : Nat} [Fact p.Prime] (a : ZMod p) (xs : List (ZMod p)) :
    ddfLeftHGPad (a::xs)=packet (ddfLeftHGWord a)++ddfLeftHGPad xs := by
  change packet (PublicFactorInputCodec.rawWord a++[false])++ddfLeftHGPad xs=_
  simp only [ddfLeftHGWord,PublicNonmonicPowerIngress.padded_word]

private theorem ddfLeftHGPad_single {p : Nat} [Fact p.Prime] (a : ZMod p) :
    ddfLeftHGPad [a]=packet (ddfLeftHGWord a) := by
  simp only [ddfLeftHGPad_cons,ddfLeftHGPad_nil,List.append_nil]

private theorem ddfLeftHGWord_length {p : Nat} [Fact p.Prime] (x : ZMod p) :
    (ddfLeftHGWord x).length=PublicFactorInputCodec.rawWidth p+1 :=
  canonicalBits_length _ _

private theorem ddfLeftHGCoreCut {p : Nat} [Fact p.Prime] (e : Nat) (start : Bool)
    (xs ys : List (ZMod p)) (ap bp cp : List PackedCell)
    (Enough : e/2+1≤xs.length) (Guard : start=true → 0<e) :
    let m := e/2+1
    let W := PublicFactorInputCodec.rawWidth p+2
    ddfLeftHGLive (m*W)
      (ddfLeftHGImg (if start then .start else .first) ⟨ap,ddfLeftHGPad xs⟩
        ⟨bp,ddfLeftHGPad ys⟩ ⟨cp,ddfLeftHGMarks e⟩)
      (ddfLeftHGImg .cut ⟨(ddfLeftHGPad (xs.take m)).reverse++ap,ddfLeftHGPad (xs.drop m)⟩
        ⟨(ddfLeftHGPad (ys.take m)).reverse++bp,ddfLeftHGPad (ys.drop m)⟩
        ⟨ddfLeftHGMarks e++cp,[]⟩) := by
  induction e using Nat.strong_induction_on generalizing start xs ys ap bp cp with
  | ind e IH =>
    dsimp only
    cases xs with
    | nil => simp at Enough
    | cons a xs =>
      let W := PublicFactorInputCodec.rawWidth p+2
      let b := ys.head?.getD a
      let hasB := !ys.isEmpty
      have Wide : 2≤(ddfLeftHGWord a).length := by
        rw [ddfLeftHGWord_length]
        have P : 0<PublicFactorInputCodec.rawWidth p :=
          Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
        omega
      have Bin : ddfLeftHGB hasB bp (ddfLeftHGWord b) (ddfLeftHGPad ys.tail)=
          ⟨bp,ddfLeftHGPad ys⟩ := by
        cases ys with
        | nil => rfl
        | cons y ys =>
          change (⟨bp,packet (ddfLeftHGWord y)++ddfLeftHGPad ys⟩ : PackedHead)=
            ⟨bp,ddfLeftHGPad (y::ys)⟩
          rw [ddfLeftHGPad_cons]
      have Bout : ddfLeftHGBEnd hasB bp (ddfLeftHGWord b) (ddfLeftHGPad ys.tail)=
          ⟨(ddfLeftHGPad (ys.take 1)).reverse++bp,ddfLeftHGPad ys.tail⟩ := by
        cases ys with
        | nil => rfl
        | cons y ys =>
          change (⟨(packet (ddfLeftHGWord y)).reverse++bp,ddfLeftHGPad ys⟩ : PackedHead)=
            ⟨(ddfLeftHGPad [y]).reverse++bp,ddfLeftHGPad ys⟩
          rw [ddfLeftHGPad_single]
      have J := ddfLeftHGRecord (ddfLeftHGWord a) (ddfLeftHGWord b) hasB start ap bp cp
        (ddfLeftHGPad xs) (ddfLeftHGPad ys.tail) e
        (by rw [ddfLeftHGWord_length,ddfLeftHGWord_length]) Wide Guard
      have Span : (ddfLeftHGWord a).length+1=W := by simp only [W,ddfLeftHGWord_length,Nat.add_assoc]
      rw [Bin,Bout,Span,←ddfLeftHGPad_cons] at J
      by_cases Next : 2≤e
      · let m' := (e-2)/2+1
        have EqM : e/2+1=m'+1 := by dsimp only [m']; omega
        have Enough' : m'≤xs.length := by
          rw [EqM,List.length_cons] at Enough
          exact Nat.le_of_succ_le_succ Enough
        have K := IH (e-2) (by omega) false xs ys.tail
          ((packet (ddfLeftHGWord a)).reverse++ap)
          ((ddfLeftHGPad (ys.take 1)).reverse++bp) (ddfLeftHGMarks (min 2 e)++cp)
          Enough' (by simp)
        have J' : ddfLeftHGLive W
            (ddfLeftHGImg (if start then .start else .first) ⟨ap,ddfLeftHGPad (a::xs)⟩
              ⟨bp,ddfLeftHGPad ys⟩ ⟨cp,ddfLeftHGMarks e⟩)
            (ddfLeftHGImg .first ⟨(packet (ddfLeftHGWord a)).reverse++ap,ddfLeftHGPad xs⟩
              ⟨(ddfLeftHGPad (ys.take 1)).reverse++bp,ddfLeftHGPad ys.tail⟩
              ⟨ddfLeftHGMarks (min 2 e)++cp,ddfLeftHGMarks (e-2)⟩) := by simpa only [ite_eq_left Next] using J
        have T := (ddf_on_origin CSLibDenseMACPrefix
          PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ddfNativeLive_join) ddfLeftHGCutCore J' K
        have Clock : W+m'*W=(e/2+1)*W :=
          (Nat.add_comm W (m'*W)).trans
            ((Nat.succ_mul m' W).symm.trans (congrArg (fun x => x*W) EqM.symm))
        have Btake (j : Nat) :
            (ddfLeftHGPad (ys.tail.take j)).reverse++((ddfLeftHGPad (ys.take 1)).reverse++bp)=
              (ddfLeftHGPad (ys.take (j+1))).reverse++bp := by
          cases ys with
          | nil => simp only [List.tail_nil,List.take_nil,ddfLeftHGPad_nil,List.reverse_nil,List.nil_append]
          | cons y ys =>
            change (ddfLeftHGPad (ys.take j)).reverse++((ddfLeftHGPad [y]).reverse++bp)=
              (ddfLeftHGPad (y::ys.take j)).reverse++bp
            rw [ddfLeftHGPad_single,ddfLeftHGPad_cons,List.reverse_append,List.append_assoc]
        have Bdrop (j : Nat) : ys.tail.drop j=ys.drop (j+1) := by cases ys <;> simp
        have Cback : ddfLeftHGMarks (e-2)++(ddfLeftHGMarks (min 2 e)++cp)=ddfLeftHGMarks e++cp := by
          have E : e-2+min 2 e=e := by omega
          simp only [←List.append_assoc,ddfLeftHGMarks,←List.replicate_add,E]
        change ddfLeftHGLive (W+m'*W) _ (ddfLeftHGImg .cut
          ⟨(ddfLeftHGPad (xs.take m')).reverse++((packet (ddfLeftHGWord a)).reverse++ap),
            ddfLeftHGPad (xs.drop m')⟩
          ⟨(ddfLeftHGPad (ys.tail.take m')).reverse++((ddfLeftHGPad (ys.take 1)).reverse++bp),
            ddfLeftHGPad (ys.tail.drop m')⟩
          ⟨ddfLeftHGMarks (e-2)++(ddfLeftHGMarks (min 2 e)++cp),[]⟩) at T
        rw [Clock,EqM,Btake,Bdrop,Cback] at T
        rw [EqM]
        simpa only [W,List.take_succ_cons,List.drop_succ_cons,ddfLeftHGPad_cons,List.reverse_append,
          List.append_assoc] using T
      · have Small : e/2+1=1 := by omega
        have Min : min 2 e=e := by omega
        have Zero : e-2=0 := by omega
        have EmptyMark : ddfLeftHGMarks 0=[] := rfl
        have Btail : ys.drop 1=ys.tail := by cases ys <;> rfl
        rw [Small,Nat.one_mul,Btail]
        simpa only [W,ite_eq_right Next,Min,Zero,EmptyMark,List.take_succ_cons,List.take_zero,
          List.drop_succ_cons,List.drop_zero,ddfLeftHGPad_single] using J

private theorem ddfLeftHGCutAt₃ (k : Nat) (i : Fin 3) (v : Bool) :
    (ddfLeftHGCutPorts₃ k).address (seedPort i v)=ddfLeftHGOwner₃ k i v := by
  change ddfLeftHGOwner₃ k (ddfBRUnframeNumber (seedPort i v)).1
    (ddfBRUnframeNumber (seedPort i v)).2=_
  rw [ddfLeftHGNumber]

private theorem ddfLeftHGMark_tape (l r : Nat) (v : Bool) :
    macPackedTape ⟨ddfLeftHGMarks l,ddfLeftHGMarks r⟩ v =
      prepackedWordTape (List.replicate l true) (List.replicate r true) v := by
  rw [prepackedWordTape_eq]
  simpa only [seedPlace,ddfLeftHGMarks,List.map_replicate] using
    (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macDdfR0Raw)
      (List.replicate l true) (List.replicate r true) v

/-- The measured parent cut, also retaining its purely resident live prefix. -/
private theorem mountedWarmDdfLeftHGCutWithPure₃ {k p : Nat} [Fact p.Prime] (e : Nat) (Pos : 0<e)
    (bank : Fin (tapesR₀ k+1) → Tape Bool) (xs ys : List (ZMod p))
    (CountA : xs.length=e+2)
    (A : ∀ v, bank (ddfBRSourcePair₃ k (true,v))=macPackedTape ⟨[],ddfLeftHGPad xs⟩ v)
    (B : ∀ v, bank (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨[],ddfLeftHGPad ys⟩ v)
    (C : ∀ v, bank (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape [] (List.replicate e true) v) :
    let m := e/2+1
    let K := m*(PublicFactorInputCodec.rawWidth p+2)
    let M := warmDdfLeftHGToFirstCopy₃ k
    let z := M.run K (.inl .start,bank)
    z.1=.inl .cut ∧
    (∀ v, z.2 (ddfBRSourcePair₃ k (true,v))=
      macPackedTape ⟨(ddfLeftHGPad (xs.take m)).reverse,ddfLeftHGPad (xs.drop m)⟩ v) ∧
    (∀ v, z.2 (ddfBRSourcePair₃ k (false,v))=
      macPackedTape ⟨(ddfLeftHGPad (ys.take m)).reverse,ddfLeftHGPad (ys.drop m)⟩ v) ∧
    (∀ v, z.2 (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
    (∀ a, (ddfLeftHGCutPorts₃ k).select a=none → z.2 a=bank a) ∧
    (∀ i<K, M.step (M.run i (.inl .start,bank))≠none) ∧
    warmSweepLive (residentTapeMachine (ddfLeftHGCutPorts₃ k) ddfLeftHGCutCore)
      K (.start,bank) (.cut,z.2) := by
  intro m K M z
  let P := ddfLeftHGCutPorts₃ k
  let U := residentTapeMachine P ddfLeftHGCutCore
  let s : FixedBitMultitape.Config DdfLeftHGCutPhase (tapesR₀ k+1) := (.start,bank)
  let src := ddfLeftHGImg .start ⟨[],ddfLeftHGPad xs⟩ ⟨[],ddfLeftHGPad ys⟩ ⟨[],ddfLeftHGMarks e⟩
  let aa : PackedHead := ⟨(ddfLeftHGPad (xs.take m)).reverse,ddfLeftHGPad (xs.drop m)⟩
  let bb : PackedHead := ⟨(ddfLeftHGPad (ys.take m)).reverse,ddfLeftHGPad (ys.drop m)⟩
  let cc : PackedHead := ⟨ddfLeftHGMarks e,[]⟩
  have On : residentTapeView P s=src := by
    refine Prod.ext rfl (funext fun j => ?_)
    obtain ⟨⟨i,v⟩,rfl⟩ := ddfBRUnframeNumber.symm.surjective j
    change bank (ddfLeftHGOwner₃ k (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).1
      (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).2) = _
    simp only [src,ddfLeftHGImg,Equiv.apply_symm_apply]
    fin_cases i
    · exact A v
    · exact B v
    · exact (C v).trans (ddfLeftHGMark_tape 0 e v).symm
  have L : e/2+1≤xs.length := by omega
  have H : ddfLeftHGLive K src (ddfLeftHGImg .cut aa bb cc) := by
    simpa only [K,m,aa,bb,cc,src,List.append_nil,ite_true] using
      ddfLeftHGCoreCut e true xs ys [] [] [] L (fun _ => Pos)
  have Reach (i : Nat) : residentTapeView P (U.run i s)=ddfLeftHGCutCore.run i src :=
    ((residentTapeRun P ddfLeftHGCutCore s i).1).trans
      (congrArg (ddfLeftHGCutCore.run i) On)
  have Read : residentTapeView P (U.run K s)=ddfLeftHGImg .cut aa bb cc :=
    (Reach K).trans H.1
  have NoRow (w : FixedBitMultitape.Config DdfLeftHGCutPhase (tapesR₀ k+1)) :
      U.step w=none ↔ ddfLeftHGCutCore.step (residentTapeView P w)=none := by
    rcases w with ⟨q,b⟩
    simp only [U,residentTapeMachine,residentTapeView,FixedBitMultitape.step,Option.map_eq_none_iff]
  have Alive (i : Nat) (I : i<K) : U.step (U.run i s)≠none := by
    intro N
    have X := (NoRow _).mp N
    rw [Reach i] at X
    exact H.2 i I X
  let embed (u : FixedBitMultitape.Config DdfLeftHGCutPhase (tapesR₀ k+1)) :
      FixedBitMultitape.Config (DdfLeftHGCutPhase ⊕ DenseMACUnframePhase) (tapesR₀ k+1) :=
    (.inl u.1,u.2)
  have Follow {u v : FixedBitMultitape.Config DdfLeftHGCutPhase (tapesR₀ k+1)}
      (E : U.step u=some v) : M.step (embed u)=some (embed v) := by
    rcases u with ⟨q,b⟩
    have Noncut : q≠.cut := by
      intro N
      subst q
      simp only [U,residentTapeMachine,FixedBitMultitape.step,ddfLeftHGCutCore,
        Option.map_none,reduceCtorEq] at E
    have Trans (h : Fin (tapesR₀ k+1) → Bool) :
        M.transition (.inl q) h=(U.transition q h).map (fun r => (.inl r.1,r.2)) := by
      cases q <;> first | rfl | exact False.elim (Noncut rfl)
    have R : M.step (embed (q,b))=(U.step (q,b)).map embed := by
      simp only [embed,FixedBitMultitape.step,Trans,Option.map_map,Function.comp_def]
    rw [R,E]
    rfl
  have Prefix (i : Nat) (I : i≤K) : M.run i (embed s)=embed (U.run i s) :=
    (ddf_on_origin CSLibDenseColdFirstRelay
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.live_prefix)
      U M embed (fun E => Follow E) i s (fun j J => Alive j (J.trans_le I))
  have Run : z=embed (U.run K s) := Prefix K le_rfl
  have PureAt : U.run K s=(.cut,z.2) := by
    refine Prod.ext ?_ ?_
    · exact congrArg (fun u : ddfLeftHGCfg => u.1) Read
    · exact (congrArg (fun u : FixedBitMultitape.Config
        (DdfLeftHGCutPhase ⊕ DenseMACUnframePhase) (tapesR₀ k+1) => u.2) Run).symm
  have Pure : warmSweepLive U K s (.cut,z.2) := ⟨PureAt,Alive⟩
  have Head (i : Fin 3) (v : Bool) :
      z.2 (ddfLeftHGOwner₃ k i v)=macPackedTape ((![aa,bb,cc] : Fin 3 → PackedHead) i) v := by
    have X := congrFun (congrArg Prod.snd Read) (seedPort i v)
    rw [Run]
    change (U.run K s).2 (ddfLeftHGOwner₃ k i v)=_
    simpa only [residentTapeView,P,ddfLeftHGCutAt₃,ddfLeftHGImg,ddfLeftHGNumber] using X
  refine ⟨?_,fun v => Head 0 v,fun v => Head 1 v,?_,?_,?_,Pure⟩
  · rw [Run]
    exact congrArg Sum.inl (congrArg Prod.fst Read)
  · intro v
    exact (Head 2 v).trans (ddfLeftHGMark_tape e 0 v)
  · intro a Out
    rw [Run]
    exact (residentTapeRun P ddfLeftHGCutCore s K).2 a Out
  · intro i I Dead
    change M.step (M.run i (embed s))=none at Dead
    rw [Prefix i I.le] at Dead
    cases E : U.step (U.run i s) with
    | none => exact Alive i I E
    | some out =>
      rw [Follow E] at Dead
      cases Dead

/-- Exact first left cut on the mounted initial R₀/g board. This stops
the observation before the next row reads B or spends either copy. -/
theorem mountedWarmDdfLeftHGCut₃ {k p : Nat} [Fact p.Prime] (e : Nat) (Pos : 0<e)
    (bank : Fin (tapesR₀ k+1) → Tape Bool) (xs ys : List (ZMod p))
    (CountA : xs.length=e+2)
    (A : ∀ v, bank (ddfBRSourcePair₃ k (true,v))=macPackedTape ⟨[],ddfLeftHGPad xs⟩ v)
    (B : ∀ v, bank (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨[],ddfLeftHGPad ys⟩ v)
    (C : ∀ v, bank (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape [] (List.replicate e true) v) :
    let m := e/2+1
    let K := m*(PublicFactorInputCodec.rawWidth p+2)
    let M := warmDdfLeftHGToFirstCopy₃ k
    let z := M.run K (.inl .start,bank)
    z.1=.inl .cut ∧
    (∀ v, z.2 (ddfBRSourcePair₃ k (true,v))=
      macPackedTape ⟨(ddfLeftHGPad (xs.take m)).reverse,ddfLeftHGPad (xs.drop m)⟩ v) ∧
    (∀ v, z.2 (ddfBRSourcePair₃ k (false,v))=
      macPackedTape ⟨(ddfLeftHGPad (ys.take m)).reverse,ddfLeftHGPad (ys.drop m)⟩ v) ∧
    (∀ v, z.2 (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
    (∀ a, (ddfLeftHGCutPorts₃ k).select a=none → z.2 a=bank a) ∧
    ∀ i<K, M.step (M.run i (.inl .start,bank))≠none := by
  obtain ⟨Tag,ReadA,ReadB,Count,Frame,Live,_⟩ :=
    mountedWarmDdfLeftHGCutWithPure₃ (k:=k) e Pos bank xs ys CountA A B C
  exact ⟨Tag,ReadA,ReadB,Count,Frame,Live⟩

/-- The measured cut touches only its two packed words and its own
    high-mark ruler. Project the original bare C0 work, all setup
    loans, and the original F/count/Q tail from the same cut frame. -/
private theorem ddfLeftHGCut_loanFrame₃ (k : Nat)
    (bank mid : Fin (tapesR₀ k+1) → Tape Bool)
    (Frame : ∀ a, (ddfLeftHGCutPorts₃ k).select a=none → mid a=bank a) :
    (∀ i, mid ((warmDdfC0LoanPorts₃ k).address i)=bank ((warmDdfC0LoanPorts₃ k).address i)) ∧
    (∀ i v, mid (ddfBRSetupBorrow₃ k i v)=bank (ddfBRSetupBorrow₃ k i v)) ∧
    ∀ i : Fin 6,
      let a := ((ddfR0Core₃ k).address (oldAddress (tailAddress k i))).castSucc
      mid a=bank a := by
  have Away (a : Fin (tapesR₀ k+1))
      (H : a.val<3*engineSpan k+20 ∨ (3*engineSpan k+21<a.val ∧ a.val<3*engineSpan k+29)) :
      (ddfLeftHGCutPorts₃ k).select a=none := by
    have N (i : Fin 3) (v : Bool) : a.val≠(ddfLeftHGOwner₃ k i v).val := by
      rw [ddfLeftHGOwner_value₃]
      fin_cases i
      · change a.val≠3*engineSpan k+35+(if v then 1 else 0)
        omega
      · change a.val≠3*engineSpan k+29+(if v then 1 else 0)
        omega
      · cases v
        · change a.val≠3*engineSpan k+20
          omega
        · change a.val≠3*engineSpan k+21
          omega
    cases E : (ddfLeftHGCutPorts₃ k).select a with
    | none => rfl
    | some j =>
      have X := (ddfLeftHGCutPorts₃ k).exactSelect _ _ E
      have J : seedPort (ddfBRUnframeNumber j).1 (ddfBRUnframeNumber j).2=j :=
        ddfBRUnframeNumber.symm_apply_apply j
      rw [←J,ddfLeftHGCutAt₃] at X
      exact (N _ _ (congrArg (fun t : Fin (tapesR₀ k+1) => t.val) X.symm)).elim
  refine ⟨?_,?_,?_⟩
  · intro i
    apply Frame
    apply Away
    left
    change (warmDdfC0WorkAddress₃ k i).val<3*engineSpan k+20
    rw [warmDdfC0WorkAddress_value₃]
    have I := i.isLt
    unfold engineSpan
    omega
  · intro i v
    apply Frame
    apply Away
    left
    rw [ddfBRSetupBorrowVal₃]
    have I := i.isLt
    have V : (if v then 1 else 0 : Nat)≤1 := by cases v <;> decide
    omega
  · intro i
    apply Frame
    apply Away
    right
    change 3*engineSpan k+21<3*engineSpan k+23+i.val ∧
      3*engineSpan k+23+i.val<3*engineSpan k+29
    have I := i.isLt
    omega

/-- A nonempty suffix at the actually returned B cursor has an
    occupied data cell before its separator, including a zero bit. -/
private theorem ddfLeftHGCut_positiveB₃ {k p : Nat} [Fact p.Prime]
    (mid : Fin (tapesR₀ k+1) → Tape Bool) (pre : List PackedCell)
    (gs : List (ZMod p)) (Nonempty : gs≠[])
    (B : ∀ v, mid (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨pre,ddfLeftHGPad gs⟩ v) :
    ddfLeftHGIsData (macPackedRead (fun v => (mid (ddfBRSourcePair₃ k (false,v))).head))=true := by
  cases gs with
  | nil => exact (Nonempty rfl).elim
  | cons g gs =>
    have H : (fun v => (mid (ddfBRSourcePair₃ k (false,v))).head)=
        fun v => (macPackedTape ⟨pre,ddfLeftHGPad (g::gs)⟩ v).head :=
      funext fun v => congrArg (fun t : Tape Bool => t.head) (B v)
    rw [H,(ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedReadRight),ddfLeftHGPad_cons]
    cases E : ddfLeftHGWord g with
    | nil =>
      have W := ddfLeftHGWord_length g
      rw [E,List.length_nil] at W
      omega
    | cons b bs => rfl

/-- The actual right suffix leaves the original left packed owner
    and the just-produced left raw operand untouched. -/
private theorem ddfHGCDFirstRight_keepLeft₃ (k : Nat)
    (mid out : Fin (tapesR₀ k+1) → Tape Bool)
    (Frame : ∀ a, (ddfHGCDFirstRightPorts₃ k).select a=none →
      ¬ddfHGCDFirstOnMark₃ k a → out a=mid a) :
    (∀ v, out (ddfBRSourcePair₃ k (true,v))=mid (ddfBRSourcePair₃ k (true,v))) ∧
    ∀ v, out (ddfBRWorkPair₃ k (17,v))=mid (ddfBRWorkPair₃ k (17,v)) := by
  have Apart (i j : Fin 3) (v u : Bool) : ddfHGCDFirstRightRole i v≠ddfBRUnframeRole j u := by
    revert i j v u
    decide
  have Off (i : Fin 3) (v : Bool) :
      (ddfHGCDFirstRightPorts₃ k).select ((ddfBRUnframePorts₃ k).address (seedPort i v))=none := by
    apply ddfBRPortOff
    intro j E
    let u := ddfBRUnframeNumber j
    have J : seedPort u.1 u.2=j := ddfBRUnframeNumber.symm_apply_apply j
    rw [←J,ddfHGCDFirstRightAt₃,ddfBRUnframeAt₃] at E
    exact Apart _ _ _ _ (ddfBROwner_inj₃ k E)
  constructor
  · intro v
    have H := Off 0 v
    rw [ddfBRUnframeAt₃] at H
    exact Frame _ H (ddfHGCDFirstMarkOffSource₃ k true v)
  · intro v
    have H := Off 1 v
    rw [ddfBRUnframeAt₃] at H
    exact Frame _ H (ddfHGCDFirstMarkOffWork₃ k 17 (by decide) v)

private def warmDdfLeftHGJoinedStage₃ (k : Nat) :
    FixedBitMultitape (DdfLeftHGCutPhase ⊕ DdfHGCDFirstPhase) (tapesR₀ k+1) where
  controlFinite := by
    let : Finite DdfHGCDFirstPhase := (ddfHGCDFirstRaw₃ k).controlFinite
    infer_instance
  transition q h :=
    match q with
    | .inl r =>
      ((warmDdfLeftHGToFirstCopy₃ k).transition (.inl r) h).map fun
        | (.inl s,row) => (.inl s,row)
        | (.inr s,row) => (.inr (.inl s),row)
    | .inr r => ((ddfHGCDFirstRaw₃ k).transition r h).map fun (s,row) => (.inr s,row)

/-- The next physical row at the positive cut is already the first row
of the observed joined raw run. Transfer the unchanged first halt and count. -/
private theorem warmDdfLeftHGJoinedStage_cutHalt₃ (k j : Nat)
    (b : Fin (tapesR₀ k+1) → Tape Bool)
    (out : FixedBitMultitape.Config DdfHGCDFirstPhase (tapesR₀ k+1))
    (Positive : ddfLeftHGIsData (macPackedRead (fun v =>
      (b (ddfBRSourcePair₃ k (false,v))).head))=true)
    (Seen : (ddfHGCDFirstRaw₃ k).runToHalt j (.inl .copy,b)=some (j,out)) :
    (warmDdfLeftHGJoinedStage₃ k).runToHalt j (.inl .cut,b)=
      some (j,(.inr out.1,out.2)) := by
  let R := ddfHGCDFirstRaw₃ k
  let M := warmDdfLeftHGJoinedStage₃ k
  let lift (u : FixedBitMultitape.Config DdfHGCDFirstPhase (tapesR₀ k+1)) :
      FixedBitMultitape.Config (DdfLeftHGCutPhase ⊕ DdfHGCDFirstPhase) (tapesR₀ k+1) :=
    (.inr u.1,u.2)
  let stamp (z : Nat × FixedBitMultitape.Config DdfHGCDFirstPhase (tapesR₀ k+1)) :=
    (z.1,lift z.2)
  let start : FixedBitMultitape.Config DdfHGCDFirstPhase (tapesR₀ k+1) := (.inl .copy,b)
  have Follow (u : FixedBitMultitape.Config DdfHGCDFirstPhase (tapesR₀ k+1)) :
      M.step (lift u)=(R.step u).map lift := by
    rcases u with ⟨q,bank⟩
    simp only [M,R,lift,warmDdfLeftHGJoinedStage₃,FixedBitMultitape.step,
      Option.map_map,Function.comp_def]
  have Gate : M.step (.inl .cut,b)=(R.step start).map lift := by
    let A := residentTapeMachine (ddfBRUnframePorts₃ k) denseMACUnframe
    cases E : A.transition .copy (fun t => (b t).head) with
    | none =>
      have E' : (residentTapeMachine (ddfBRUnframePorts₃ k) denseMACUnframe).transition
          .copy (fun t => (b t).head)=none := E
      simp only [M,R,start,lift,warmDdfLeftHGJoinedStage₃,warmDdfLeftHGToFirstCopy₃,
        ddfHGCDFirstRaw₃,FixedBitMultitape.step,Positive,ite_true,E',Option.map_none]
    | some row =>
      rcases row with ⟨q,row⟩
      have E' : (residentTapeMachine (ddfBRUnframePorts₃ k) denseMACUnframe).transition
          .copy (fun t => (b t).head)=some (q,row) := E
      simp only [M,R,start,lift,warmDdfLeftHGJoinedStage₃,warmDdfLeftHGToFirstCopy₃,
        ddfHGCDFirstRaw₃,FixedBitMultitape.step,Positive,ite_true,E',Option.map_some]
  have Tail (n : Nat) (u : FixedBitMultitape.Config DdfHGCDFirstPhase (tapesR₀ k+1)) :
      M.runToHalt n (lift u)=(R.runToHalt n u).map stamp := by
    induction n generalizing u with
    | zero =>
      cases E : R.step u <;>
        simp only [FixedBitMultitape.runToHalt,Follow,E,Option.map_some,Option.map_none,stamp]
    | succ n ih =>
      cases E : R.step u with
      | none =>
        simp only [FixedBitMultitape.runToHalt,Follow,E,Option.map_none,Option.map_some,stamp]
      | some t =>
        simp only [FixedBitMultitape.runToHalt,Follow,E,Option.map_some,ih,
          Option.map_map,Function.comp_def,stamp]
  have StartLive : R.step start≠none := by
    obtain ⟨q,row,E⟩ := ddfHGCDFirstCopyHasRow
      (fun i => (b ((ddfBRUnframePorts₃ k).address i)).head)
    intro Dead
    change (R.transition (.inl .copy) (fun i => (b i).head)).map _=none at Dead
    simp only [R,ddfHGCDFirstRaw₃,residentTapeMachine,E,Option.map_some,reduceCtorEq] at Dead
  have Run : M.runToHalt j (.inl .cut,b)=(R.runToHalt j start).map stamp := by
    cases j with
    | zero =>
      cases E : R.step start with
      | none => exact (StartLive E).elim
      | some t =>
        simp only [FixedBitMultitape.runToHalt,Gate,E,Option.map_some,Option.map_none]
    | succ n =>
      cases E : R.step start with
      | none => exact (StartLive E).elim
      | some t =>
        simp only [FixedBitMultitape.runToHalt,Gate,E,Option.map_some,Tail,
          Option.map_map,Function.comp_def,stamp]
  have Observed : R.runToHalt j start=some (j,out) := Seen
  simpa only [M,Observed,Option.map_some,stamp,lift] using Run

/-- One measured positive proportional cut followed by the two original
    suffix passes and paid right cleanup. Its first copy row is the live
    outgoing cut row itself. Both packed source histories survive. -/
private theorem mountedWarmDdfLeftHGPositiveJoined₃ {k p : Nat} [Fact p.Prime]
    (e : Nat) (Pos : 0<e) (bank : Fin (tapesR₀ k+1) → Tape Bool) (xs ys : List (ZMod p))
    (CountA : xs.length=e+2) (PosB : e/2+1<ys.length)
    (A : ∀ v, bank (ddfBRSourcePair₃ k (true,v))=macPackedTape ⟨[],ddfLeftHGPad xs⟩ v)
    (B : ∀ v, bank (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨[],ddfLeftHGPad ys⟩ v)
    (C : ∀ v, bank (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape [] (List.replicate e true) v)
    (Blank : ∀ i, bank ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ []) :
    let m := e/2+1
    let W := PrimeFieldFactorization.PublicFactorInputCodec.rawWidth p+2
    let K := m*W
    let as := xs.drop m
    let bs := ys.drop m
    let preA := (ddfLeftHGPad (xs.take m)).reverse
    let preB := (ddfLeftHGPad (ys.take m)).reverse
    ∃ (jL jR : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      jL≤2*(as.length*W+1)+1 ∧
      jR≤2*((ddfLeftHGPad bs).length+1)+(2*bs.length+2) ∧
      (warmDdfLeftHGJoinedStage₃ k).runToHalt (K+(jL+jR)) (.inl .start,bank)=
        some (K+(jL+jR),(.inr (.inr (.inr .ready)),out)) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=macPackedTape ⟨preA,ddfLeftHGPad as⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (17,v))=seedPlace
        ⟨[],as.flatMap (fun x => canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) x.val)⟩ v) ∧
      residentTapeView (ddfHGCDFirstRightPorts₃ k) (.ready,out)=ddfHGCDFirstImage .ready false
        ⟨preB,ddfLeftHGPad bs⟩ ⟨[],ddfHGCDFirstRawCells (ddfLeftHGPad bs)⟩ ⟨[],[]⟩ ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=seedPlace ⟨[],List.replicate (as.length+bs.length-1) true⟩ v) ∧
      ∀ a, (ddfLeftHGCutPorts₃ k).select a=none → (ddfBRUnframePorts₃ k).select a=none →
        (ddfHGCDFirstRightPorts₃ k).select a=none → ¬ddfHGCDFirstOnMark₃ k a → out a=bank a := by
  intro m W K as bs preA preB
  let O := warmDdfLeftHGToFirstCopy₃ k
  let M := warmDdfLeftHGJoinedStage₃ k
  let R := ddfHGCDFirstRaw₃ k
  let s : FixedBitMultitape.Config (DdfLeftHGCutPhase ⊕ DenseMACUnframePhase) (tapesR₀ k+1) :=
    (.inl .start,bank)
  let cut := O.run K s
  obtain ⟨Tag,ReadA,ReadB,_,Frame,Live⟩ :=
    mountedWarmDdfLeftHGCut₃ (k:=k) e Pos bank xs ys CountA A B C
  have AtCut : O.run K s=(.inl .cut,cut.2) := Prod.ext Tag rfl
  have Nonempty : bs≠[] := by
    intro N
    have H := congrArg List.length N
    change (ys.drop m).length=0 at H
    rw [List.length_drop] at H
    change m<ys.length at PosB
    omega
  have Positive := ddfLeftHGCut_positiveB₃ cut.2 preB bs Nonempty ReadB
  obtain ⟨Work,_,_⟩ := ddfLeftHGCut_loanFrame₃ k bank cut.2 Frame
  have BlankCut (i : Fin (residentDenseTapeCount k)) :
      cut.2 ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ [] :=
    (Work i).trans (Blank i)
  obtain ⟨jL,mid,JL,LeftRun,RawA,Mark,OwnerA,LeftFrame⟩ :=
    mountedDdfHGCDFirstRightStartAt₃ cut.2 preA as BlankCut ReadA
  have RightView := ddfHGCDFirstRightInputOfFrameAt₃ cut.2 mid preB bs BlankCut ReadB LeftFrame
  obtain ⟨jR,out,JR,RightHalt,RightReady,JoinCount,RightFrame⟩ :=
    mountedDdfHGCDFirstRightCleanAt₃ mid as.length preB bs Nonempty RightView Mark
  obtain ⟨KeepA,KeepRawA⟩ := ddfHGCDFirstRight_keepLeft₃ k mid out RightFrame
  let rawStart : FixedBitMultitape.Config DdfHGCDFirstPhase (tapesR₀ k+1) := (.inl .copy,cut.2)
  have ReachRightLive : R.step (.inr (.inl (false,.copy)),mid)≠none := by
    obtain ⟨q,a,E⟩ := ddfHGCDFirstCopyHasRow (fun j => (mid ((ddfHGCDFirstRightPorts₃ k).address j)).head)
    obtain ⟨_,S,_,_,_⟩ := ddfHGCDFirstRight_commute₃ k mid false .copy q a (by decide) E
    change (ddfHGCDFirstRaw₃ k).step (.inr (.inl (false,.copy)),mid)≠none
    rw [S]
    exact Option.some_ne_none _
  have LeftLive (i : Nat) (I : i<jL) : R.step (R.run i rawStart)≠none := by
    intro Dead
    have Absorb := (ddf_on_origin FactorizationAlgebra.MountedToomFixedSchedule
      PrimeFieldTapeLedger.ReducedAddTape.FixedBitMultitape.run_absorb)
      R (R.run i rawStart) Dead (jL-i)
    have E : R.run jL rawStart=R.run i rawStart := by
      conv_lhs => rw [show jL=i+(jL-i) by omega,FixedBitMultitape.run_add]
      exact Absorb
    apply ReachRightLive
    rw [LeftRun.symm.trans E]
    exact Dead
  have RawHalt := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ddfNativeLive_then_first) R
      (s:=rawStart) ⟨LeftRun,LeftLive⟩ RightHalt
  have Suffix := warmDdfLeftHGJoinedStage_cutHalt₃ k (jL+jR) cut.2
    (.inr (.inr .ready),out) Positive RawHalt
  let emb (u : FixedBitMultitape.Config (DdfLeftHGCutPhase ⊕ DenseMACUnframePhase) (tapesR₀ k+1)) :
      FixedBitMultitape.Config (DdfLeftHGCutPhase ⊕ DdfHGCDFirstPhase) (tapesR₀ k+1) :=
    (match u.1 with | .inl q => .inl q | .inr q => .inr (.inl q),u.2)
  have Follow {u v} (H : O.step u=some v) : M.step (emb u)=some (emb v) := by
    rcases u with ⟨q,d⟩
    let h := fun a : Fin (tapesR₀ k+1) => (d a).head
    cases q with
    | inl q =>
      have E : M.step (emb (.inl q,d))=(O.step (.inl q,d)).map emb := by
        change ((O.transition (.inl q) h).map _).map _=
          ((O.transition (.inl q) h).map _).map _
        cases O.transition (.inl q) h with
        | none => simp only [Option.map_none]
        | some z =>
          rcases z with ⟨t,row⟩
          cases t <;> simp only [Option.map_some,emb]
      rw [E,H]
      rfl
    | inr q =>
      let U := residentTapeMachine (ddfBRUnframePorts₃ k) denseMACUnframe
      change ((U.transition q h).map _).map _=some v at H
      cases E : U.transition q h with
      | none =>
        rw [E] at H
        cases H
      | some z =>
        rcases z with ⟨t,row⟩
        simp only [E,Option.map_some] at H
        have J := Option.some.inj H
        subst v
        have T : R.transition (.inl q) h=some (.inl t,row) := by
          have X : (residentTapeMachine (ddfBRUnframePorts₃ k) denseMACUnframe).transition q h=
              some (t,row) := E
          simp only [R,ddfHGCDFirstRaw₃,X]
        change ((R.transition (.inl q) h).map _).map _=_
        simp only [T,Option.map_some,emb]
  have Prefix (i : Nat) (I : i≤K) : M.run i (emb s)=emb (O.run i s) :=
    (ddf_on_origin CSLibDenseColdFirstRelay
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.live_prefix)
      O M emb (fun H => Follow H) i s (fun j J => Live j (J.trans_le I))
  have Before : warmSweepLive M K (emb s) (.inl .cut,cut.2) := by
    refine ⟨(Prefix K le_rfl).trans (congrArg emb AtCut),?_⟩
    intro i I Dead
    rw [Prefix i I.le] at Dead
    cases E : O.step (O.run i s) with
    | none => exact Live i I E
    | some t =>
      rw [Follow E] at Dead
      cases Dead
  have Whole := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ddfNativeLive_then_first) M Before Suffix
  refine ⟨jL,jR,out,JL,JR,Whole,?_,?_,RightReady,JoinCount,?_⟩
  · intro v
    exact (KeepA v).trans ((OwnerA v).trans (ReadA v))
  · intro v
    exact (KeepRawA v).trans (RawA v)
  · intro a CutOff LOff ROff NotMark
    exact (RightFrame a ROff NotMark).trans ((LeftFrame a LOff NotMark).trans (Frame a CutOff))

/-- The measured first warm residual loan, followed on the same board by
the positive proportional cut and the two paid suffix passes. The old
comparison must accept and the actual right suffix must still be live. -/
def warmDdfFirstResidualLeftHGJoined₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  macPaidThen (warmDdfFirstResidualLoan₃ hk Hk) (warmDdfLeftHGJoinedStage₃ k)
    (fun q => match q with | .inr .resetReady => true | _ => false) (.inl .start)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Keep the warm comparison’s actual paid loan and the exact parent
    cut inlet together, independently of the chosen post-cut branch. -/
private theorem mountedWarmDdfLeftHGLoanInput₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree) :
    let rs := denseCoeffs F (e+2)
    let C := (PublicFactorInputCodec.rawWidth p+2)*min kept.length (e+2)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    ∃ (prep cmp t : Nat) (loan : Fin (tapesR₀ k+1) → Tape Bool),
      prep≤(4*PublicFactorInputCodec.rawWidth p+6)*(e+2)+7 ∧
      0<cmp ∧ cmp≤(C+1)+(C+1) ∧ t≤prep+1+n+cmp ∧
      (warmDdfFirstResidualLoan₃ hk Hk).runToHalt (t+(3*t+4))
        (.inl (.inl (.inl (.inl .start))),input)=some (t+(3*t+4),(.inr .resetReady,loan)) ∧
      (∀ i, loan ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ []) ∧
      (∀ v, loan (ddfBRSourcePair₃ k (true,v))=macPackedTape ⟨[],ddfLeftHGPad rs⟩ v) ∧
      (∀ v, loan (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v) ∧
      (∀ v, loan (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape [] (List.replicate e true) v) ∧
      rs.length=e+2 ∧
      ∀ a : Fin (tapes₃ k),
        let b := (ddfR0Core₃ k).address a
        warmDdfC0WorkDisposable₃ k b=false → loan b.castSucc=old a := by
  intro rs C input
  obtain ⟨prep,cmp,t,compared,Prep,PosCmp,Cmp,T,Compare,Core,AtR⟩ :=
    mountedWarmDdfFirstResidualCompare₃ hk Hk e F Monic Degree s Ftail Width n old kept Trace Can Read
  rw [decide_eq_true Less] at Compare
  obtain ⟨loan,_,Loan,Blank,Keep,_,_,_⟩ :=
    mountedWarmDdfFirstResidualLoan₃ hk Hk s Work0 t compared Compare
  have OnR (v : Bool) : loan (ddfBRSourcePair₃ k (true,v))=
      macPackedTape ⟨[],ddfLeftHGPad rs⟩ v := by
    refine (Keep _ (warmDdfC0Work_disabled_above₃ k _
      (ddfBRSourcePair_high₃ k (true,v)))).trans ?_
    change compared ((ddfR0Cmp₃ k).address (macComparePort true v))=_
    simpa only [ddfR0Cmp_at₃,ite_true] using AtR v
  have OnG (v : Bool) : loan (ddfBRSourcePair₃ k (false,v))=
      macPackedTape ⟨[],ddfLeftHGPad kept⟩ v := by
    refine (Keep _ (warmDdfC0Work_disabled_above₃ k _
      (ddfBRSourcePair_high₃ k (false,v)))).trans ?_
    change compared ((ddfR0Cmp₃ k).address (macComparePort false v))=_
    rw [ddfR0Cmp_at₃]
    exact (Core (address₃ k 4 v)).trans (Read v)
  have OnCount (v : Bool) : loan (ddfLeftHGMarkOwner₃ k v)=
      prepackedWordTape [] (List.replicate e true) v := by
    let a := oldAddress (oldAddress (highMarksAddress k v))
    let b := (ddfR0Core₃ k).address a
    have H := ddfLeftHGOwner_value₃ k 2 v
    change b.val=3*engineSpan k+20+(if v then 1 else 0) at H
    change loan b.castSucc=_
    exact (Keep b (warmDdfC0Work_disabled_above₃ k b (by omega))).trans ((Core a).trans (Count v))
  have Len : rs.length=e+2 := by simp [rs,denseCoeffs]
  refine ⟨prep,cmp,t,loan,Prep,PosCmp,Cmp,T,Loan,Blank,OnR,OnG,OnCount,Len,?_⟩
  intro a b Safe
  exact (Keep b Safe).trans (Core a)

private def DdfHGNativeBlankExcept₃ (k : Nat) (bank : Fin (tapesR₀ k+1) → Tape Bool)
    (excepts : Fin 21 → Prop) : Prop :=
  ∀ i, (∀ j v, excepts j →
    (warmDdfC0LoanPorts₃ k).address i≠ddfBRWorkPair₃ k (j,v)) →
    bank ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ []

private theorem ddfHGNativeAddressLow₃ (k : Nat) (i : Fin (residentDenseTapeCount k)) :
    ((warmDdfC0LoanPorts₃ k).address i).val<engineSpan k := by
  change (warmDdfC0WorkAddress₃ k i).val<engineSpan k
  rw [warmDdfC0WorkAddress_value₃]
  have H := i.isLt
  unfold engineSpan
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Use the same observed nonzero trim to derive the accepted comparison
and its paid C0 loan. The ruler, the two trimmed sources and all other
held heads come from that course; no loan board is an input. -/
theorem mountedWarmDdfFirstResidualLeftHGJoined₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat) (Pos : 0<e)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree)
    (PosB : e/2+1<kept.length) :
    let rs := denseCoeffs F (e+2)
    let m := e/2+1
    let W := PublicFactorInputCodec.rawWidth p+2
    let K := m*W
    let as := rs.drop m
    let bs := kept.drop m
    let preA := (ddfLeftHGPad (rs.take m)).reverse
    let preB := (ddfLeftHGPad (kept.take m)).reverse
    let C := W*min kept.length (e+2)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    ∃ (prep cmp t jL jR : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      prep≤(4*PublicFactorInputCodec.rawWidth p+6)*(e+2)+7 ∧
      0<cmp ∧ cmp≤(C+1)+(C+1) ∧ t≤prep+1+n+cmp ∧
      jL≤2*(as.length*W+1)+1 ∧ jR≤2*((ddfLeftHGPad bs).length+1)+(2*bs.length+2) ∧
      (let T := (t+(3*t+4)+1)+(K+(jL+jR))
       (warmDdfFirstResidualLeftHGJoined₃ hk Hk).runToHalt T
         (.inl (.inl (.inl (.inl (.inl .start)))),input)=
       some (T,(.inr (.inr (.inr (.inr .ready))),out))) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=macPackedTape ⟨preA,ddfLeftHGPad as⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (17,v))=seedPlace
        ⟨[],as.flatMap (fun x => canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) x.val)⟩ v) ∧
      residentTapeView (ddfHGCDFirstRightPorts₃ k) (.ready,out)=ddfHGCDFirstImage .ready false
        ⟨preB,ddfLeftHGPad bs⟩ ⟨[],ddfHGCDFirstRawCells (ddfLeftHGPad bs)⟩ ⟨[],[]⟩ ∧
      (∀ v, out (ddfHGCDFirstMark₃ k v)=seedPlace ⟨[],List.replicate (as.length+bs.length-1) true⟩ v) ∧
      ∀ a : Fin (tapes₃ k),
        let b := (ddfR0Core₃ k).address a
        warmDdfC0WorkDisposable₃ k b=false →
        (ddfLeftHGCutPorts₃ k).select b.castSucc=none → (ddfBRUnframePorts₃ k).select b.castSucc=none →
        (ddfHGCDFirstRightPorts₃ k).select b.castSucc=none → ¬ddfHGCDFirstOnMark₃ k b.castSucc →
        out b.castSucc=old a := by
  intro rs m W K as bs preA preB C input
  obtain ⟨prep,cmp,t,loan,Prep,PosCmp,Cmp,T,Loan,Blank,OnR,OnG,OnCount,Len,Keep⟩ :=
    mountedWarmDdfLeftHGLoanInput₃ hk Hk e F Monic Degree s Ftail Width Work0 n old kept Trace Can Read Count Less
  obtain ⟨jL,jR,out,JL,JR,Joined,ARaw,RawA,Right,Marks,Frame⟩ :=
    mountedWarmDdfLeftHGPositiveJoined₃ (k:=k) e Pos loan rs kept Len PosB OnR OnG OnCount Blank
  let A := warmDdfFirstResidualLoan₃ hk Hk
  let B := warmDdfLeftHGJoinedStage₃ k
  let M := warmDdfFirstResidualLeftHGJoined₃ hk Hk
  let l := t+(3*t+4)
  let r := K+(jL+jR)
  have Lfirst : A.runToHalt l (.inl (.inl (.inl (.inl .start))),input)=
      some (l,(.inr .resetReady,loan)) := Loan
  have Rfirst : B.runToHalt r (.inl .start,loan)=some (r,(.inr (.inr (.inr .ready)),out)) := Joined
  obtain ⟨LAt,LStop,LLive⟩ := A.runToHalt_spec _ _ _ _ Lfirst
  obtain ⟨RAt,RStop,RLive⟩ := B.runToHalt_spec _ _ _ _ Rfirst
  have LStep {u v} (H : A.step u=some v) : M.step (.inl u.1,u.2)=some (.inl v.1,v.2) := by
    rcases u with ⟨q,b⟩
    cases E : A.transition q (fun j => (b j).head) with
    | none => simp only [FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at H
    | some row =>
      rcases row with ⟨q',row⟩
      simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at H
      rw [←H]
      have E' : (warmDdfFirstResidualLoan₃ hk Hk).transition q (fun j => (b j).head)=
          some (q',row) := E
      simp only [M,warmDdfFirstResidualLeftHGJoined₃,macPaidThen,FixedBitMultitape.step,E',Option.map_some]
  have RStep (z : FixedBitMultitape.Config (DdfLeftHGCutPhase ⊕ DdfHGCDFirstPhase) (tapesR₀ k+1)) :
      M.step (.inr z.1,z.2)=(B.step z).map (fun q => (.inr q.1,q.2)) := by
    rcases z with ⟨q,b⟩
    change ((B.transition q (fun j => (b j).head)).map _).map _=
      ((B.transition q (fun j => (b j).head)).map _).map _
    cases B.transition q (fun j => (b j).head) <;> rfl
  have LPrefix (i : Nat) (I : i≤l) :
      M.run i (.inl (.inl (.inl (.inl (.inl .start)))),input)=
        (.inl (A.run i (.inl (.inl (.inl (.inl .start))),input)).1,
          (A.run i (.inl (.inl (.inl (.inl .start))),input)).2) :=
    (ddf_on_origin CSLibDenseColdFirstRelay
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.live_prefix) A M
        (fun z => (.inl z.1,z.2)) (fun H => LStep H) i
        (.inl (.inl (.inl (.inl .start))),input) (fun j J => LLive j (J.trans_le I))
  have RPrefix (i : Nat) (I : i≤r) :
      M.run i (.inr (.inl .start),loan)=
        (.inr (B.run i (.inl .start,loan)).1,(B.run i (.inl .start,loan)).2) :=
    (ddf_on_origin CSLibDenseColdFirstRelay
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.live_prefix) B M
        (fun z => (.inr z.1,z.2)) (fun {u _v} H => by simp only [RStep u,H,Option.map_some]) i
        (.inl .start,loan) (fun j J => RLive j (J.trans_le I))
  have LLive' : warmSweepLive M l (.inl (.inl (.inl (.inl (.inl .start)))),input)
      (.inl (.inr .resetReady),loan) := by
    refine ⟨(LPrefix l le_rfl).trans ?_,?_⟩
    · rw [LAt]
    · intro i I Dead
      rw [LPrefix i I.le] at Dead
      cases E : A.step (A.run i (.inl (.inl (.inl (.inl .start))),input)) with
      | none => exact LLive i I E
      | some z => rw [LStep E] at Dead; cases Dead
  have Gate : M.step (.inl (.inr .resetReady),loan)=some (.inr (.inl .start),loan) := by
    have E : (warmDdfFirstResidualLoan₃ hk Hk).transition (.inr .resetReady)
        (fun j => (loan j).head)=none :=
      Option.map_eq_none_iff.mp LStop
    simp only [M,warmDdfFirstResidualLeftHGJoined₃,macPaidThen,FixedBitMultitape.step,E,ite_true,Option.map_some]
    exact congrArg some (Prod.ext rfl (funext fun j => Tape.write_self _))
  have GateLive : warmSweepLive M 1 (.inl (.inr .resetReady),loan) (.inr (.inl .start),loan) := by
    refine ⟨?_,?_⟩
    · change (M.step (.inl (.inr .resetReady),loan)).getD (.inl (.inr .resetReady),loan) = _
      simp only [Gate,Option.getD_some]
    · intro i I
      have E : i=0 := by omega
      subst i
      change M.step (.inl (.inr .resetReady),loan)≠none
      rw [Gate]
      exact Option.some_ne_none _
  have RLive' : warmSweepLive M r (.inr (.inl .start),loan)
      (.inr (.inr (.inr (.inr .ready))),out) := by
    refine ⟨(RPrefix r le_rfl).trans ?_,?_⟩
    · rw [RAt]
    · intro i I Dead
      rw [RPrefix i I.le,RStep (B.run i (.inl .start,loan)),Option.map_eq_none_iff] at Dead
      exact RLive i I Dead
  have Final : M.step (.inr (.inr (.inr (.inr .ready))),out)=none := by
    simp only [RStep (.inr (.inr (.inr .ready)),out),RStop,Option.map_none]
  have Whole := warmSweep_firstHalt M _ _ _
    (warmSweep_join M (warmSweep_join M LLive' GateLive) RLive') Final
  refine ⟨prep,cmp,t,jL,jR,out,Prep,PosCmp,Cmp,T,JL,JR,Whole,ARaw,RawA,Right,Marks,?_⟩
  intro a b Safe CutOff LOff ROff NotMark
  exact (Frame b.castSucc CutOff LOff ROff NotMark).trans (Keep a Safe)

/- Child degree ruler only. This fragment is to go after the verified
   proportional-cut declarations inside DdfBRProduct. It does not change
   either parent's controller or admit a recursive call. -/
private inductive DdfHGChildMarkPhase where
  | start | skip | pair (second : Bool) | restore
  deriving DecidableEq, Fintype

private def ddfHGChildMarkRow (h : Fin 4 → Bool) (da dc : Option Dir)
    (put : Bool) (j : Fin 4) : Bool × Option Dir :=
  if (ddfBRLeadNumber j).1 then (if put then true else h j,dc) else (h j,da)

/-- Read only parent occupancy; skip one mark and write every second
    remaining mark backward into the child word. The bottom turn
    restores the child immediately and starts the parent return. -/
private def ddfHGChildMarkCore : FixedBitMultitape DdfHGChildMarkPhase 4 where
  controlFinite := inferInstance
  transition q h :=
    let occupied := h (macComparePort false false)
    let row := ddfHGChildMarkRow h
    match q with
    | .start => some (.skip,row (some .left) (some .left) false)
    | .skip => if occupied then some (.pair false,row (some .left) none false) else none
    | .pair second =>
      if occupied then some (.pair (!second),row (some .left) (if second then some .left else none) second)
      else some (.restore,row (some .right) (some .right) false)
    | .restore => if occupied then some (.restore,row (some .right) none false) else none

private def ddfHGChildMarkImg (q : DdfHGChildMarkPhase) (a c : Bool → Tape Bool) :
    FixedBitMultitape.Config DdfHGChildMarkPhase 4 :=
  (q,fun j =>
    let u := ddfBRLeadNumber j
    if u.1 then c u.2 else a u.2)

private theorem ddfHGChildMarkAt (q : DdfHGChildMarkPhase) (a c : Bool → Tape Bool) (side v : Bool) :
    (ddfHGChildMarkImg q a c).2 (macComparePort side v)=if side then c v else a v := by
  change (if (ddfBRLeadNumber (ddfBRLeadNumber.symm (side,v))).1 then
    c (ddfBRLeadNumber (ddfBRLeadNumber.symm (side,v))).2 else
    a (ddfBRLeadNumber (ddfBRLeadNumber.symm (side,v))).2)=_
  rw [Equiv.apply_symm_apply]

private theorem ddfHGChildMarkDrive (q r : DdfHGChildMarkPhase)
    (a c a' c' : Bool → Tape Bool) (da dc : Option Dir) (put : Bool)
    (Row : let h := fun j => ((ddfHGChildMarkImg q a c).2 j).head
      ddfHGChildMarkCore.transition q h=some (r,ddfHGChildMarkRow h da dc put))
    (A : ∀ v, warmResetApply ((a v).head,da) (a v)=a' v)
    (C : ∀ v, warmResetApply ((if put then true else (c v).head),dc) (c v)=c' v) :
    ddfHGChildMarkCore.step (ddfHGChildMarkImg q a c)=some (ddfHGChildMarkImg r a' c') := by
  change (ddfHGChildMarkCore.transition q (fun j => ((ddfHGChildMarkImg q a c).2 j).head)).map
    (fun (t,row) => (t,fun j => warmResetApply (row j) ((ddfHGChildMarkImg q a c).2 j)))=_
  rw [Row]
  simp only [Option.map_some]
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  obtain ⟨⟨side,v⟩,rfl⟩ := ddfBRLeadNumber.symm.surjective j
  cases side
  · simpa [ddfHGChildMarkImg,ddfHGChildMarkRow,Equiv.apply_symm_apply] using A v
  · simpa [ddfHGChildMarkImg,ddfHGChildMarkRow,Equiv.apply_symm_apply] using C v

private abbrev ddfHGMarkW (p r : List Bool) (v : Bool) := seedPlace ⟨p,r⟩ v
private abbrev ddfHGMarkL (p r : List Bool) (v : Bool) := (ddfHGMarkW p r v).move .left
private theorem ddfHGMarkCons {n : Nat}
    {s t z : FixedBitMultitape.Config DdfHGChildMarkPhase 4}
    (Step : ddfHGChildMarkCore.step s=some t)
    (Run : warmSweepLive ddfHGChildMarkCore n t z) : warmSweepLive ddfHGChildMarkCore (n+1) s z :=
  (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ddfNativeLive_cons) ddfHGChildMarkCore Step Run

private theorem ddfHGMarkJoin {i j : Nat}
    {s t z : FixedBitMultitape.Config DdfHGChildMarkPhase 4}
    (L : warmSweepLive ddfHGChildMarkCore i s t) (R : warmSweepLive ddfHGChildMarkCore j t z) :
    warmSweepLive ddfHGChildMarkCore (i+j) s z :=
  (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ddfNativeLive_join) ddfHGChildMarkCore L R

private theorem ddfHGMarkParentHead (q : DdfHGChildMarkPhase) (p r : List Bool) (c : Bool → Tape Bool) :
    ((ddfHGChildMarkImg q (ddfHGMarkL p r) c).2 (macComparePort false false)).head = !p.isEmpty := by
  have E : (ddfHGChildMarkImg q (ddfHGMarkL p r) c).2 (macComparePort false false)=ddfHGMarkL p r false :=
    ddfHGChildMarkAt q (ddfHGMarkL p r) c false false
  rw [E]
  cases p <;> rfl

private theorem ddfHGMarkReturnHead (p r : List Bool) (c : Bool → Tape Bool) :
    ((ddfHGChildMarkImg .restore (ddfHGMarkW p r) c).2 (macComparePort false false)).head = !r.isEmpty := by
  have E : (ddfHGChildMarkImg .restore (ddfHGMarkW p r) c).2 (macComparePort false false)=ddfHGMarkW p r false :=
    ddfHGChildMarkAt .restore (ddfHGMarkW p r) c false false
  rw [E]
  cases r <;> rfl

private theorem ddfHGMarkCopyStep (p r cs : List Bool) (h : Bool) :
    ddfHGChildMarkCore.step (ddfHGChildMarkImg (.pair h) (ddfHGMarkL (true::p) r) (ddfHGMarkL [] cs))=
      some (ddfHGChildMarkImg (.pair (!h)) (ddfHGMarkL p (true::r))
        (ddfHGMarkL [] (if h then true::cs else cs))) := by
  apply ddfHGChildMarkDrive _ _ _ _ _ _ (some .left) (if h then some .left else none) h
  · have H := ddfHGMarkParentHead (.pair h) (true::p) r (ddfHGMarkL [] cs)
    change ((ddfHGChildMarkImg (.pair h) (ddfHGMarkL (true::p) r) (ddfHGMarkL [] cs)).2
      (macComparePort false false)).head=true at H
    simp only [ddfHGChildMarkCore,H,ite_true]
  · intro v
    simpa only [warmResetApply,Tape.write_self] using
      congrArg (fun t : Tape Bool => t.move .left) ((ddf_hgcd_origin CSLibReciprocalSeedTransfer
        PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedLeft) p r true v)
  · intro v
    cases h
    · exact Tape.write_self _
    · exact ddfHGCDFirstMarkPrepend cs v

private theorem ddfHGMarkSkipStep (p r cs : List Bool) :
    ddfHGChildMarkCore.step (ddfHGChildMarkImg .skip (ddfHGMarkL (true::p) r) (ddfHGMarkL [] cs))=
      some (ddfHGChildMarkImg (.pair false) (ddfHGMarkL p (true::r)) (ddfHGMarkL [] cs)) := by
  apply ddfHGChildMarkDrive _ _ _ _ _ _ (some .left) none false
  · have H := ddfHGMarkParentHead .skip (true::p) r (ddfHGMarkL [] cs)
    change ((ddfHGChildMarkImg .skip (ddfHGMarkL (true::p) r) (ddfHGMarkL [] cs)).2
      (macComparePort false false)).head=true at H
    simp only [ddfHGChildMarkCore,H,ite_true]
  · intro v
    simpa only [warmResetApply,Tape.write_self] using
      congrArg (fun t : Tape Bool => t.move .left) ((ddf_hgcd_origin CSLibReciprocalSeedTransfer
        PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedLeft) p r true v)
  · intro v
    exact Tape.write_self _

private theorem ddfHGMarkTurn (r cs : List Bool) (h : Bool) :
    ddfHGChildMarkCore.step (ddfHGChildMarkImg (.pair h) (ddfHGMarkL [] r) (ddfHGMarkL [] cs))=
      some (ddfHGChildMarkImg .restore (ddfHGMarkW [] r) (ddfHGMarkW [] cs)) := by
  apply ddfHGChildMarkDrive _ _ _ _ _ _ (some .right) (some .right) false
  · have H := ddfHGMarkParentHead (.pair h) [] r (ddfHGMarkL [] cs)
    change ((ddfHGChildMarkImg (.pair h) (ddfHGMarkL [] r) (ddfHGMarkL [] cs)).2
      (macComparePort false false)).head=false at H
    simp only [ddfHGChildMarkCore,H,Bool.false_eq_true,ite_false]
  · intro v
    simpa only [warmResetApply,Tape.write_self] using Tape.move_left_right (ddfHGMarkW [] r v)
  · intro v
    simpa only [warmResetApply,Bool.false_eq_true,ite_false,Tape.write_self] using
      Tape.move_left_right (ddfHGMarkW [] cs v)

private theorem ddfHGMarkReturnStep (p r cs : List Bool) :
    ddfHGChildMarkCore.step (ddfHGChildMarkImg .restore (ddfHGMarkW p (true::r)) (ddfHGMarkW [] cs))=
      some (ddfHGChildMarkImg .restore (ddfHGMarkW (true::p) r) (ddfHGMarkW [] cs)) := by
  apply ddfHGChildMarkDrive _ _ _ _ _ _ (some .right) none false
  · have H := ddfHGMarkReturnHead p (true::r) (ddfHGMarkW [] cs)
    change ((ddfHGChildMarkImg .restore (ddfHGMarkW p (true::r)) (ddfHGMarkW [] cs)).2
      (macComparePort false false)).head=true at H
    simp only [ddfHGChildMarkCore,H,ite_true]
  · intro v
    simpa only [warmResetApply,Tape.write_self] using (ddf_hgcd_origin CSLibReciprocalSeedTransfer
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedRight) p r true v
  · intro v
    exact Tape.write_self _

private def ddfHGMarkHalf (n : Nat) (h : Bool) : Nat := (n+(if h then 1 else 0))/2

private theorem ddfHGMarkPairs (n u : Nat) (r : List Bool) (h : Bool) :
    ∃ h', warmSweepLive ddfHGChildMarkCore n
      (ddfHGChildMarkImg (.pair h) (ddfHGMarkL (List.replicate n true) r)
        (ddfHGMarkL [] (List.replicate u true)))
      (ddfHGChildMarkImg (.pair h') (ddfHGMarkL [] (List.replicate n true++r))
        (ddfHGMarkL [] (List.replicate (u+ddfHGMarkHalf n h) true))) := by
  induction n generalizing u r h with
  | zero =>
    have Z : ddfHGMarkHalf 0 h=0 := by cases h <;> rfl
    refine ⟨h,?_⟩
    simp only [Z,Nat.add_zero,List.replicate_zero,List.nil_append]
    exact ⟨rfl,fun _ H => (Nat.not_lt_zero _ H).elim⟩
  | succ n ih =>
    let u' := if h then u+1 else u
    have Add : (if h then true::List.replicate u true else List.replicate u true)=List.replicate u' true := by
      cases h <;> rfl
    have S := ddfHGMarkCopyStep (List.replicate n true) r (List.replicate u true) h
    rw [Add] at S
    obtain ⟨f,T⟩ := ih u' (true::r) (!h)
    have U := ddfHGMarkCons S T
    have P : List.replicate n true++true::r=List.replicate (n+1) true++r := by
      simp only [List.replicate_succ',List.append_assoc,List.singleton_append]
    have Q : u'+ddfHGMarkHalf n (!h)=u+ddfHGMarkHalf (n+1) h := by
      (cases h <;> simp [u',ddfHGMarkHalf]); omega
    rw [P,Q] at U
    exact ⟨f,U⟩

private theorem ddfHGMarkReturn (n : Nat) (p cs : List Bool) :
    warmSweepLive ddfHGChildMarkCore n
      (ddfHGChildMarkImg .restore (ddfHGMarkW p (List.replicate n true)) (ddfHGMarkW [] cs))
      (ddfHGChildMarkImg .restore (ddfHGMarkW (List.replicate n true++p) []) (ddfHGMarkW [] cs)) := by
  induction n generalizing p with
  | zero => exact ⟨rfl,fun _ H => (Nat.not_lt_zero _ H).elim⟩
  | succ n ih =>
    have U := ddfHGMarkCons
      (ddfHGMarkReturnStep p (List.replicate n true) cs) (ih (true::p))
    have P : List.replicate n true++true::p=List.replicate (n+1) true++p := by
      simp only [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [P] at U
    exact U

private theorem ddfHGMarkTrajectory (e : Nat) (Pos : 0<e) :
    let a := List.replicate e true
    let c := List.replicate ((e-1)/2) true
    let dst := ddfHGChildMarkImg .restore (ddfHGMarkW a []) (ddfHGMarkW [] c)
    warmSweepLive ddfHGChildMarkCore (2*e+2)
      (ddfHGChildMarkImg .start (ddfHGMarkW a []) (ddfHGMarkW [] [])) dst ∧
    ddfHGChildMarkCore.step dst=none := by
  cases e with
  | zero => omega
  | succ n =>
    intro a c dst
    have Start :
        ddfHGChildMarkCore.step (ddfHGChildMarkImg .start (ddfHGMarkW a []) (ddfHGMarkW [] []))=
          some (ddfHGChildMarkImg .skip (ddfHGMarkL a []) (ddfHGMarkL [] [])) := by
      apply ddfHGChildMarkDrive _ _ _ _ _ _ (some .left) (some .left) false
      · rfl
      · intro v
        simp only [warmResetApply,Tape.write_self]
      · intro v
        simp only [warmResetApply,Bool.false_eq_true,ite_false,Tape.write_self]
    have Skip := ddfHGMarkSkipStep (List.replicate n true) [] []
    obtain ⟨q,P⟩ := ddfHGMarkPairs n 0 [true] false
    have L : List.replicate n true++[true]=a := List.replicate_succ'.symm
    have J : List.replicate (0+ddfHGMarkHalf n false) true=c := by
      change List.replicate (0+ddfHGMarkHalf n false) true=List.replicate (n/2) true
      simp only [ddfHGMarkHalf,Bool.false_eq_true,ite_false,Nat.add_zero,Nat.zero_add]
    rw [L,J] at P
    have Ret := ddfHGMarkReturn (n+1) [] c
    have Back : warmSweepLive ddfHGChildMarkCore (n+1)
        (ddfHGChildMarkImg .restore (ddfHGMarkW [] a) (ddfHGMarkW [] c)) dst := by
      simpa only [a,dst,List.append_nil] using Ret
    have S := ddfHGMarkCons (ddfHGMarkTurn a c q) Back
    have R := ddfHGMarkCons Start
      (ddfHGMarkCons Skip (ddfHGMarkJoin P S))
    have Time : (n+(n+1+1)+1)+1=2*(n+1)+2 := by omega
    refine ⟨?_,?_⟩
    · simpa only [Time,dst] using R
    · have H := ddfHGMarkReturnHead a [] (ddfHGMarkW [] c)
      change ((ddfHGChildMarkImg .restore (ddfHGMarkW a []) (ddfHGMarkW [] c)).2
        (macComparePort false false)).head=false at H
      change (ddfHGChildMarkCore.transition .restore
        (fun j => ((ddfHGChildMarkImg .restore (ddfHGMarkW a []) (ddfHGMarkW [] c)).2 j).head)).map _=none
      simp only [ddfHGChildMarkCore,H,Bool.false_eq_true,ite_false,Option.map_none]

private def ddfHGChildMarkAddr₃ (k : Nat) (u : Bool × Bool) : Fin (tapesR₀ k+1) :=
  if u.1 then ddfBRWorkPair₃ k (16,u.2) else ddfLeftHGMarkOwner₃ k u.2

private theorem ddfHGChildMarkParentHigh₃ (k : Nat) (v : Bool) :
    engineSpan k≤(ddfLeftHGMarkOwner₃ k v).val := by
  change engineSpan k≤(ddfLeftHGOwner₃ k 2 v).val
  rw [ddfLeftHGOwner_value₃]
  change engineSpan k≤3*engineSpan k+20+(if v then 1 else 0)
  omega

private theorem ddfHGChildMarkAddr_inj₃ (k : Nat) : Function.Injective (ddfHGChildMarkAddr₃ k) := by
  rintro ⟨s,v⟩ ⟨t,w⟩ H
  cases s <;> cases t
  · have E (u : Bool) : (ddfLeftHGCutPorts₃ k).address (seedPort 2 u)=ddfLeftHGMarkOwner₃ k u :=
      ddfLeftHGCutAt₃ k 2 u
    have I := (ddfLeftHGCutPorts₃ k).selected (seedPort 2 v)
    change ddfLeftHGMarkOwner₃ k v=ddfLeftHGMarkOwner₃ k w at H
    rw [E v,H,←E w,(ddfLeftHGCutPorts₃ k).selected] at I
    have J := ddfBRUnframeNumber.symm.injective (Option.some.inj I.symm)
    exact congrArg (fun u : Fin 3 × Bool => (false,u.2)) J
  · change ddfLeftHGMarkOwner₃ k v=ddfBRWorkPair₃ k (16,w) at H
    have Q := ddfBRWorkPair_low₃ k (16,w)
    rw [←H] at Q
    exact ((not_lt_of_ge (ddfHGChildMarkParentHigh₃ k v)) Q).elim
  · change ddfBRWorkPair₃ k (16,v)=ddfLeftHGMarkOwner₃ k w at H
    have Q := ddfBRWorkPair_low₃ k (16,v)
    rw [H] at Q
    exact ((not_lt_of_ge (ddfHGChildMarkParentHigh₃ k w)) Q).elim
  · change ddfBRWorkPair₃ k (16,v)=ddfBRWorkPair₃ k (16,w) at H
    exact congrArg (fun u : Fin 21 × Bool => (true,u.2)) (ddfBRWorkPair_inj₃ k H)

private def ddfHGChildMarkPorts₃ (k : Nat) : ResidentTapeLanes 4 (tapesR₀ k+1) :=
  macStaticLanes (fun j => ddfHGChildMarkAddr₃ k (ddfBRLeadNumber j))
    (fun _ _ H => ddfBRLeadNumber.injective (ddfHGChildMarkAddr_inj₃ k H))

private theorem ddfHGChildMarkPortAt₃ (k : Nat) (s v : Bool) :
    (ddfHGChildMarkPorts₃ k).address (macComparePort s v)=ddfHGChildMarkAddr₃ k (s,v) := by
  change ddfHGChildMarkAddr₃ k (ddfBRLeadNumber (ddfBRLeadNumber.symm (s,v)))=_
  rw [Equiv.apply_symm_apply]

private theorem ddfHGChildMarkOffWork₃ (k : Nat) (i : Fin 21) (N : i≠16) (v : Bool) :
    (ddfHGChildMarkPorts₃ k).select (ddfBRWorkPair₃ k (i,v))=none := by
  apply ddfBRPortOff
  intro j H
  obtain ⟨⟨side,u⟩,rfl⟩ := ddfBRLeadNumber.symm.surjective j
  change (ddfHGChildMarkPorts₃ k).address (macComparePort side u)=_ at H
  rw [ddfHGChildMarkPortAt₃] at H
  cases side
  · change ddfLeftHGMarkOwner₃ k u=ddfBRWorkPair₃ k (i,v) at H
    have Q := ddfBRWorkPair_low₃ k (i,v)
    rw [←H] at Q
    exact (not_lt_of_ge (ddfHGChildMarkParentHigh₃ k u)) Q
  · change ddfBRWorkPair₃ k (16,u)=ddfBRWorkPair₃ k (i,v) at H
    exact N (congrArg (fun a : Fin 21 × Bool => a.1) (ddfBRWorkPair_inj₃ k H)).symm

private theorem ddfHGChildMarkOffPacked₃ (k : Nat) (side v : Bool) :
    (ddfHGChildMarkPorts₃ k).select (ddfBRSourcePair₃ k (side,v))=none := by
  apply ddfBRPortOff
  intro j H
  obtain ⟨⟨s,u⟩,rfl⟩ := ddfBRLeadNumber.symm.surjective j
  change (ddfHGChildMarkPorts₃ k).address (macComparePort s u)=_ at H
  rw [ddfHGChildMarkPortAt₃] at H
  cases s
  · change ddfLeftHGMarkOwner₃ k u=ddfBRSourcePair₃ k (side,v) at H
    let i : Fin 3 := if side then 0 else 1
    have E : (ddfLeftHGCutPorts₃ k).address (seedPort i v)=ddfBRSourcePair₃ k (side,v) := by
      cases side
      · exact ddfLeftHGCutAt₃ k 1 v
      · exact ddfLeftHGCutAt₃ k 0 v
    have T : (ddfLeftHGCutPorts₃ k).address (seedPort 2 u)=ddfLeftHGMarkOwner₃ k u :=
      ddfLeftHGCutAt₃ k 2 u
    have S := (ddfLeftHGCutPorts₃ k).selected (seedPort 2 u)
    rw [T,H,←E,(ddfLeftHGCutPorts₃ k).selected] at S
    have X : (2 : Fin 3)=i := congrArg (fun a : Fin 3 × Bool => a.1)
      (ddfBRUnframeNumber.symm.injective (Option.some.inj S.symm))
    have N : (2 : Fin 3)≠i := by cases side <;> decide
    exact N X
  · change ddfBRWorkPair₃ k (16,u)=ddfBRSourcePair₃ k (side,v) at H
    have Q := ddfBRWorkPair_low₃ k (16,u)
    rw [H] at Q
    exact (not_lt_of_ge (ddfBRSourcePair_high₃ k (side,v))) Q

/-- Only the original high-mark owner and real work16 are selected.
    The input is the spent ruler and the original blank work16
    receipt at the measured cut. It does not initialize new tapes. -/
private theorem mountedWarmDdfHGChildMarkAtCut₃ {k p : Nat} [Fact p.Prime]
    (e : Nat) (Pos : 0<e) (bank : Fin (tapesR₀ k+1) → Tape Bool) (xs ys : List (ZMod p))
    (CountA : xs.length=e+2)
    (A : ∀ v, bank (ddfBRSourcePair₃ k (true,v))=macPackedTape ⟨[],ddfLeftHGPad xs⟩ v)
    (B : ∀ v, bank (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨[],ddfLeftHGPad ys⟩ v)
    (C : ∀ v, bank (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape [] (List.replicate e true) v)
    (Blank : ∀ i, bank ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ []) :
    let K := (e/2+1)*(PublicFactorInputCodec.rawWidth p+2)
    let cut := ((warmDdfLeftHGToFirstCopy₃ k).run K (.inl .start,bank)).2
    let P := ddfHGChildMarkPorts₃ k
    let M := residentTapeMachine P ddfHGChildMarkCore
    let out := M.run (2*e+2) (.start,cut)
    M.runToHalt (2*e+2) (.start,cut)=some (2*e+2,out) ∧ out.1=.restore ∧
    (∀ v, out.2 (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
    (∀ v, out.2 (ddfBRWorkPair₃ k (16,v))=
      prepackedWordTape [] (List.replicate (e-(e/2+1)) true) v) ∧
    (∀ (i : Fin 21), i≠16 → ∀ v, out.2 (ddfBRWorkPair₃ k (i,v))=Tape.mk₁ []) ∧
    (∀ side v, out.2 (ddfBRSourcePair₃ k (side,v))=cut (ddfBRSourcePair₃ k (side,v))) ∧
    ∀ a, P.select a=none → out.2 a=cut a := by
  intro K cut P M out
  obtain ⟨_,_,_,Spent,Frame,_⟩ := mountedWarmDdfLeftHGCut₃ (k:=k) e Pos bank xs ys CountA A B C
  have Work := (ddfLeftHGCut_loanFrame₃ k bank cut Frame).1
  have Clear (i : Fin 21) (v : Bool) : cut (ddfBRWorkPair₃ k (i,v))=Tape.mk₁ [] :=
    (Work _).trans (Blank _)
  let a := List.replicate e true
  let c := List.replicate ((e-1)/2) true
  let init := ddfHGChildMarkImg .start (ddfHGMarkW a []) (ddfHGMarkW [] [])
  let dst := ddfHGChildMarkImg .restore (ddfHGMarkW a []) (ddfHGMarkW [] c)
  let s : FixedBitMultitape.Config DdfHGChildMarkPhase (tapesR₀ k+1) := (.start,cut)
  have On : residentTapeView P s=init := by
    refine Prod.ext rfl (funext fun j => ?_)
    obtain ⟨⟨side,v⟩,rfl⟩ := ddfBRLeadNumber.symm.surjective j
    change cut ((ddfHGChildMarkPorts₃ k).address (macComparePort side v))=
      (ddfHGChildMarkImg .start (ddfHGMarkW a []) (ddfHGMarkW [] [])).2 (macComparePort side v)
    rw [ddfHGChildMarkPortAt₃,ddfHGChildMarkAt]
    cases side
    · exact (Spent v).trans (prepackedWordTape_eq a [] v)
    · exact Clear 16 v
  obtain ⟨Local,Stop⟩ := ddfHGMarkTrajectory e Pos
  have Read (i : Nat) : residentTapeView P (M.run i s)=ddfHGChildMarkCore.run i init :=
    ((residentTapeRun P ddfHGChildMarkCore s i).1).trans (congrArg (ddfHGChildMarkCore.run i) On)
  have Exact : residentTapeView P out=dst := (Read (2*e+2)).trans Local.1
  have NoneEq (t : FixedBitMultitape.Config DdfHGChildMarkPhase (tapesR₀ k+1)) :
      M.step t=none ↔ ddfHGChildMarkCore.step (residentTapeView P t)=none := by
    rcases t with ⟨q,d⟩
    simp only [M,residentTapeMachine,residentTapeView,FixedBitMultitape.step,Option.map_eq_none_iff]
  have Done : M.step out=none := (NoneEq out).mpr (by rw [Exact]; exact Stop)
  have Live : warmSweepLive M (2*e+2) s out := by
    refine ⟨rfl,?_⟩
    intro i I Dead
    have D := (NoneEq _).mp Dead
    rw [Read] at D
    exact Local.2 i I D
  have End : M.runToHalt 0 out=some (0,out) := by
    simp only [FixedBitMultitape.runToHalt,Done]
  have Full := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ddfNativeLive_then_first) M Live End
  have Half : (e-1)/2=e-(e/2+1) := by omega
  have Keep := (residentTapeRun P ddfHGChildMarkCore s (2*e+2)).2
  refine ⟨by simpa only [Nat.add_zero] using Full,congrArg Prod.fst Exact,?_,?_,?_,?_,Keep⟩
  · intro v
    have E := congrFun (congrArg Prod.snd Exact) (macComparePort false v)
    change out.2 ((ddfHGChildMarkPorts₃ k).address (macComparePort false v))=
      (ddfHGChildMarkImg .restore (ddfHGMarkW a []) (ddfHGMarkW [] c)).2 (macComparePort false v) at E
    rw [ddfHGChildMarkPortAt₃,ddfHGChildMarkAt] at E
    exact E.trans (prepackedWordTape_eq a [] v).symm
  · intro v
    have E := congrFun (congrArg Prod.snd Exact) (macComparePort true v)
    change out.2 ((ddfHGChildMarkPorts₃ k).address (macComparePort true v))=
      (ddfHGChildMarkImg .restore (ddfHGMarkW a []) (ddfHGMarkW [] c)).2 (macComparePort true v) at E
    rw [ddfHGChildMarkPortAt₃,ddfHGChildMarkAt] at E
    have Q := E.trans (prepackedWordTape_eq [] c v).symm
    change out.2 (ddfBRWorkPair₃ k (16,v))=prepackedWordTape [] c v at Q
    simpa only [c,Half] using Q
  · intro i I v
    exact (Keep _ (ddfHGChildMarkOffWork₃ k i I v)).trans (Clear i v)
  · intro side v
    exact Keep _ (ddfHGChildMarkOffPacked₃ k side v)

/-- The child uses the parent's original packed owners at the current
    suffixes. Only the ruler address changes, to the paid work16 word. -/
private def ddfHGChildCutRole (i : Fin 3) (v : Bool) : (Bool × Bool) ⊕ (Fin 21 × Bool) :=
  ![.inl (true,v),.inl (false,v),.inr (16,v)] i

private def ddfHGChildCutPorts₃ (k : Nat) : ResidentTapeLanes 6 (tapesR₀ k+1) :=
  macStaticLanes (fun j => ddfBROwner₃ k (ddfHGChildCutRole (ddfBRUnframeNumber j).1
    (ddfBRUnframeNumber j).2)) (by
      intro i j E
      apply ddfBRUnframeNumber.injective
      exact (by decide : Function.Injective
        (fun u : Fin 3 × Bool => ddfHGChildCutRole u.1 u.2)) (ddfBROwner_inj₃ k E))

private theorem ddfHGChildCutAt₃ (k : Nat) (i : Fin 3) (v : Bool) :
    (ddfHGChildCutPorts₃ k).address (seedPort i v)=ddfBROwner₃ k (ddfHGChildCutRole i v) := by
  change ddfBROwner₃ k (ddfHGChildCutRole (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).1
    (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).2)=_
  rw [Equiv.apply_symm_apply]

/-- At the original ruler's physical stop, take the existing child
    start row itself. There is no intervening stationary tag row. -/
private def warmDdfHGChildPackedEntry₃ (k : Nat) :
    FixedBitMultitape (DdfHGChildMarkPhase ⊕ DdfLeftHGCutPhase) (tapesR₀ k+1) where
  controlFinite := inferInstance
  transition q h :=
    let R := residentTapeMachine (ddfHGChildMarkPorts₃ k) ddfHGChildMarkCore
    let C := residentTapeMachine (ddfHGChildCutPorts₃ k) ddfLeftHGCutCore
    let child := fun q => (C.transition q h).map fun (r,row) => (.inr r,row)
    match q with
    | .inl r =>
      match R.transition r h with
      | some (s,row) => some (.inl s,row)
      | none => match r with | .restore => child .start | _ => none
    | .inr q => child q

/-- After the measured parent cut, traverse the actual ruler and
    execute the first original packed child scan row. The before-row
    equality has both literal pasts, not re-mounted high words. -/
private theorem mountedWarmDdfHGChildPackedRow₃ {k p : Nat} [Fact p.Prime]
    (e : Nat) (Pos : 0<e) (Child : 0<e-(e/2+1))
    (bank : Fin (tapesR₀ k+1) → Tape Bool) (xs ys : List (ZMod p))
    (CountA : xs.length=e+2)
    (A : ∀ v, bank (ddfBRSourcePair₃ k (true,v))=macPackedTape ⟨[],ddfLeftHGPad xs⟩ v)
    (B : ∀ v, bank (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨[],ddfLeftHGPad ys⟩ v)
    (C : ∀ v, bank (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape [] (List.replicate e true) v)
    (Blank : ∀ i, bank ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ []) :
    let m := e/2+1
    let e' := e-m
    let K := m*(PublicFactorInputCodec.rawWidth p+2)
    let cut := ((warmDdfLeftHGToFirstCopy₃ k).run K (.inl .start,bank)).2
    let P := ddfHGChildCutPorts₃ k
    let R := residentTapeMachine (ddfHGChildMarkPorts₃ k) ddfHGChildMarkCore
    let t := 2*e+2
    let b := (R.run t (.start,cut)).2
    let M := warmDdfHGChildPackedEntry₃ k
    residentTapeView P (.start,b)=ddfLeftHGImg .start
      ⟨(ddfLeftHGPad (xs.take m)).reverse,ddfLeftHGPad (xs.drop m)⟩
      ⟨(ddfLeftHGPad (ys.take m)).reverse,ddfLeftHGPad (ys.drop m)⟩
      ⟨[],ddfLeftHGMarks e'⟩ ∧
    ∃ (q : DdfLeftHGCutPhase) (out : Fin (tapesR₀ k+1) → Tape Bool),
      warmSweepLive M (t+1) (.inl .start,cut) (.inr q,out) ∧
      (residentTapeMachine P ddfLeftHGCutCore).step (.start,b)=some (q,out) ∧
      ∀ a, P.select a=none → out a=b a := by
  intro m e' K cut P R t b M
  let D := residentTapeMachine P ddfLeftHGCutCore
  let as := xs.drop m
  let bs := ys.drop m
  let ap := (ddfLeftHGPad (xs.take m)).reverse
  let bp := (ddfLeftHGPad (ys.take m)).reverse
  let src := ddfLeftHGImg .start ⟨ap,ddfLeftHGPad as⟩ ⟨bp,ddfLeftHGPad bs⟩ ⟨[],ddfLeftHGMarks e'⟩
  obtain ⟨_,ReadA,ReadB,_,_,_⟩ := mountedWarmDdfLeftHGCut₃ (k:=k) e Pos bank xs ys CountA A B C
  obtain ⟨Seen,Tag,_,Work16,_,Keep,_⟩ :=
    mountedWarmDdfHGChildMarkAtCut₃ (k:=k) e Pos bank xs ys CountA A B C Blank
  have On : residentTapeView P (.start,b)=src := by
    refine Prod.ext rfl (funext fun j => ?_)
    obtain ⟨⟨i,v⟩,rfl⟩ := ddfBRUnframeNumber.symm.surjective j
    change b ((ddfHGChildCutPorts₃ k).address (seedPort i v))=
      macPackedTape ((![⟨ap,ddfLeftHGPad as⟩,⟨bp,ddfLeftHGPad bs⟩,
        ⟨[],ddfLeftHGMarks e'⟩] : Fin 3 → PackedHead) (ddfBRUnframeNumber (seedPort i v)).1)
        (ddfBRUnframeNumber (seedPort i v)).2
    rw [ddfHGChildCutAt₃,ddfLeftHGNumber]
    fin_cases i
    · exact (Keep true v).trans (ReadA v)
    · exact (Keep false v).trans (ReadB v)
    · exact (Work16 v).trans (ddfLeftHGMark_tape 0 e' v).symm
  have Enough : e'/2+1≤as.length := by
    change (e-m)/2+1≤(xs.drop m).length
    rw [List.length_drop,CountA]
    have L : m≤e := by dsimp [m]; omega
    omega
  have ChildLength : 0<(e'/2+1)*(PublicFactorInputCodec.rawWidth p+2) := by
    exact Nat.mul_pos (by omega) (by omega)
  have LowLive : ddfLeftHGCutCore.step src≠none := by
    have T := ddfLeftHGCoreCut e' true as bs ap bp [] Enough (fun _ => Child)
    exact T.2 0 ChildLength
  have DLive : D.step (.start,b)≠none := by
    intro Dead
    have E : ddfLeftHGCutCore.step (residentTapeView P (.start,b))=none := by
      simpa only [D,residentTapeMachine,residentTapeView,FixedBitMultitape.step,Option.map_eq_none_iff]
        using Dead
    rw [On] at E
    exact LowLive E
  obtain ⟨q,out,First⟩ : ∃ q out, D.step (.start,b)=some (q,out) := by
    cases E : D.step (.start,b) with
    | none => exact (DLive E).elim
    | some z => rcases z with ⟨q,out⟩; exact ⟨q,out,rfl⟩
  have Seen' : R.runToHalt t (.start,cut)=some (t,(.restore,b)) := by
    have E : R.run t (.start,cut)=(.restore,b) := Prod.ext Tag rfl
    rw [←E]
    exact Seen
  obtain ⟨RAt,RStop,RLive⟩ := R.runToHalt_spec _ _ _ _ Seen'
  let lift (u : FixedBitMultitape.Config DdfHGChildMarkPhase (tapesR₀ k+1)) :
      FixedBitMultitape.Config (DdfHGChildMarkPhase ⊕ DdfLeftHGCutPhase) (tapesR₀ k+1) :=
    (.inl u.1,u.2)
  have Follow {u v} (S : R.step u=some v) : M.step (lift u)=some (lift v) := by
    rcases u with ⟨r,d⟩
    let h := fun j : Fin (tapesR₀ k+1) => (d j).head
    cases E : R.transition r h with
    | none =>
      change (R.transition r h).map _=some v at S
      rw [E] at S
      cases S
    | some z =>
      rcases z with ⟨q,row⟩
      have U : M.transition (.inl r) h=some (.inl q,row) := by
        have E' : (residentTapeMachine (ddfHGChildMarkPorts₃ k) ddfHGChildMarkCore).transition r h=
            some (q,row) := E
        simp only [M,warmDdfHGChildPackedEntry₃,E']
      have T : M.step (lift (r,d))=(R.step (r,d)).map lift := by
        change (M.transition (.inl r) h).map _=((R.transition r h).map _).map _
        simp only [U,E,Option.map_some,lift]
      rw [T,S]
      rfl
  have Prefix (i : Nat) (I : i≤t) : M.run i (lift (.start,cut))=lift (R.run i (.start,cut)) :=
    (ddf_on_origin CSLibDenseColdFirstRelay
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.live_prefix)
      R M lift (fun H => Follow H) i (.start,cut) (fun j J => RLive j (J.trans_le I))
  have Before : warmSweepLive M t (lift (.start,cut)) (.inl .restore,b) := by
    refine ⟨(Prefix t le_rfl).trans (congrArg lift RAt),?_⟩
    intro i I Dead
    rw [Prefix i I.le] at Dead
    cases E : R.step (R.run i (.start,cut)) with
    | none => exact RLive i I E
    | some u =>
      rw [Follow E] at Dead
      cases Dead
  have Gate : M.step (.inl .restore,b)=some (.inr q,out) := by
    have E : (residentTapeMachine (ddfHGChildMarkPorts₃ k) ddfHGChildMarkCore).transition
        .restore (fun a => (b a).head)=none := Option.map_eq_none_iff.mp RStop
    have J : M.step (.inl .restore,b)=(D.step (.start,b)).map (fun z => (.inr z.1,z.2)) := by
      simp only [M,D,P,warmDdfHGChildPackedEntry₃,FixedBitMultitape.step,E,Option.map_map,Function.comp_def]
    rw [J,First]
    rfl
  have One : warmSweepLive M 1 (.inl .restore,b) (.inr q,out) := by
    refine ⟨?_,?_⟩
    · change (M.step (.inl .restore,b)).getD (.inl .restore,b)=_
      simp only [Gate,Option.getD_some]
    · intro i I
      have E : i=0 := by omega
      subst i
      change M.step (.inl .restore,b)≠none
      rw [Gate]
      exact Option.some_ne_none _
  refine ⟨On,q,out,warmSweep_join M Before One,First,?_⟩
  intro a Away
  have E := (residentTapeAdvance P ddfLeftHGCutCore (.start,b)).2 a Away
  change (D.advance (.start,b)).2 a=b a at E
  simpa only [FixedBitMultitape.advance,First,Option.getD_some] using E

/-- Finish the original child packed cut from the measured parent cut.
    The first child row is the already-metered ruler-stop successor. Only
    its remaining rows are appended, leaving both inherited packed pasts
    on the actual owner tapes and the child ruler spent on work16. -/
theorem mountedWarmDdfHGChildPackedCut₃ {k p : Nat} [Fact p.Prime]
    (e : Nat) (Pos : 0<e) (Child : 0<e-(e/2+1))
    (bank : Fin (tapesR₀ k+1) → Tape Bool) (xs ys : List (ZMod p))
    (CountA : xs.length=e+2)
    (A : ∀ v, bank (ddfBRSourcePair₃ k (true,v))=macPackedTape ⟨[],ddfLeftHGPad xs⟩ v)
    (B : ∀ v, bank (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨[],ddfLeftHGPad ys⟩ v)
    (C : ∀ v, bank (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape [] (List.replicate e true) v)
    (Blank : ∀ i, bank ((warmDdfC0LoanPorts₃ k).address i)=Tape.mk₁ []) :
    let m := e/2+1
    let e' := e-m
    let K := m*(PublicFactorInputCodec.rawWidth p+2)
    let cut := ((warmDdfLeftHGToFirstCopy₃ k).run K (.inl .start,bank)).2
    let m' := e'/2+1
    let K' := m'*(PublicFactorInputCodec.rawWidth p+2)
    let t := 2*e+2
    let P := ddfHGChildCutPorts₃ k
    let R := ddfHGChildMarkPorts₃ k
    let M := warmDdfHGChildPackedEntry₃ k
    ∃ out : Fin (tapesR₀ k+1) → Tape Bool,
      M.runToHalt (t+K') (.inl .start,cut)=some (t+K',(.inr .cut,out)) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=
        macPackedTape ⟨(ddfLeftHGPad ((xs.drop m).take m')).reverse++
          (ddfLeftHGPad (xs.take m)).reverse,ddfLeftHGPad ((xs.drop m).drop m')⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (false,v))=
        macPackedTape ⟨(ddfLeftHGPad ((ys.drop m).take m')).reverse++
          (ddfLeftHGPad (ys.take m)).reverse,ddfLeftHGPad ((ys.drop m).drop m')⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (16,v))=prepackedWordTape (List.replicate e' true) [] v) ∧
      (∀ v, out (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
      (∀ (i : Fin 21), i≠16 → ∀ v, out (ddfBRWorkPair₃ k (i,v))=Tape.mk₁ []) ∧
      ∀ a, R.select a=none → P.select a=none → out a=cut a := by
  intro m e' K cut m' K' t P R M
  let b := ((residentTapeMachine R ddfHGChildMarkCore).run t (.start,cut)).2
  let D := residentTapeMachine P ddfLeftHGCutCore
  let s : FixedBitMultitape.Config DdfLeftHGCutPhase (tapesR₀ k+1) := (.start,b)
  let as := xs.drop m
  let bs := ys.drop m
  let ap := (ddfLeftHGPad (xs.take m)).reverse
  let bp := (ddfLeftHGPad (ys.take m)).reverse
  let src := ddfLeftHGImg .start ⟨ap,ddfLeftHGPad as⟩ ⟨bp,ddfLeftHGPad bs⟩ ⟨[],ddfLeftHGMarks e'⟩
  let aa : PackedHead := ⟨(ddfLeftHGPad (as.take m')).reverse++ap,ddfLeftHGPad (as.drop m')⟩
  let bb : PackedHead := ⟨(ddfLeftHGPad (bs.take m')).reverse++bp,ddfLeftHGPad (bs.drop m')⟩
  let cc : PackedHead := ⟨ddfLeftHGMarks e',[]⟩
  obtain ⟨On,q,u,Prefix,First,_⟩ :=
    mountedWarmDdfHGChildPackedRow₃ (k:=k) e Pos Child bank xs ys CountA A B C Blank
  change residentTapeView P s=src at On
  change warmSweepLive M (t+1) (.inl .start,cut) (.inr q,u) at Prefix
  change D.step s=some (q,u) at First
  have Enough : e'/2+1≤as.length := by
    change (e-m)/2+1≤(xs.drop m).length
    rw [List.length_drop,CountA]
    have L : m≤e := by dsimp [m]; omega
    omega
  have PosK : 0<K' := by
    change 0<(e'/2+1)*(PublicFactorInputCodec.rawWidth p+2)
    exact Nat.mul_pos (by omega) (by omega)
  have Low : ddfLeftHGLive K' src (ddfLeftHGImg .cut aa bb cc) := by
    simpa only [K',m',src,aa,bb,cc,List.append_nil,ite_true] using
      ddfLeftHGCoreCut e' true as bs ap bp [] Enough (fun _ => Child)
  have View (i : Nat) : residentTapeView P (D.run i s)=ddfLeftHGCutCore.run i src :=
    ((residentTapeRun P ddfLeftHGCutCore s i).1).trans
      (congrArg (ddfLeftHGCutCore.run i) On)
  have NoRow (w : FixedBitMultitape.Config DdfLeftHGCutPhase (tapesR₀ k+1)) :
      D.step w=none ↔ ddfLeftHGCutCore.step (residentTapeView P w)=none := by
    rcases w with ⟨r,d⟩
    simp only [D,residentTapeMachine,residentTapeView,FixedBitMultitape.step,Option.map_eq_none_iff]
  have Alive (i : Nat) (I : i<K') : D.step (D.run i s)≠none := by
    intro N
    have E := (NoRow _).mp N
    rw [View] at E
    exact Low.2 i I E
  let emb (w : FixedBitMultitape.Config DdfLeftHGCutPhase (tapesR₀ k+1)) :
      FixedBitMultitape.Config (DdfHGChildMarkPhase ⊕ DdfLeftHGCutPhase) (tapesR₀ k+1) :=
    (.inr w.1,w.2)
  have Step (w : FixedBitMultitape.Config DdfLeftHGCutPhase (tapesR₀ k+1)) :
      M.step (emb w)=(D.step w).map emb := by
    rcases w with ⟨r,d⟩
    simp only [M,D,P,emb,warmDdfHGChildPackedEntry₃,FixedBitMultitape.step,
      Option.map_map,Function.comp_def]
  have After (i : Nat) : D.run i (q,u)=D.run (i+1) s := by
    simp only [FixedBitMultitape.run,FixedBitMultitape.advance,First,Option.getD_some]
  have TailAlive (i : Nat) (I : i<K'-1) : D.step (D.run i (q,u))≠none := by
    rw [After]
    exact Alive _ (by omega)
  have Lift (i : Nat) (I : i≤K'-1) :
      M.run i (emb (q,u))=emb (D.run i (q,u)) :=
    (ddf_on_origin CSLibDenseColdFirstRelay
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.live_prefix)
      D M emb (fun {x y} E => by rw [Step,E,Option.map_some]) i (q,u)
      (fun j J => TailAlive j (J.trans_le I))
  let z := D.run K' s
  have Split : K'-1+1=K' := by omega
  have Tail : warmSweepLive M (K'-1) (.inr q,u) (emb z) := by
    change warmSweepLive M (K'-1) (emb (q,u)) (emb z)
    refine ⟨?_,?_⟩
    · rw [Lift _ le_rfl,After,Split]
    · intro i I
      rw [Lift i I.le,Step]
      exact fun E => TailAlive i I (Option.map_eq_none_iff.mp E)
  have Joined := warmSweep_join M Prefix Tail
  have Clock : (t+1)+(K'-1)=t+K' := by omega
  rw [Clock] at Joined
  have Read : residentTapeView P z=ddfLeftHGImg .cut aa bb cc := (View K').trans Low.1
  have Tag : z.1=.cut := congrArg Prod.fst Read
  have Stop : M.step (emb z)=none := by
    change M.step (.inr z.1,z.2)=none
    rw [Tag]
    simp only [M,warmDdfHGChildPackedEntry₃,residentTapeMachine,ddfLeftHGCutCore,
      FixedBitMultitape.step,Option.map_none]
  have End : emb z=(.inr .cut,z.2) := Prod.ext (congrArg Sum.inr Tag) rfl
  have Zero : M.runToHalt 0 (emb z)=some (0,emb z) := by
    simp only [FixedBitMultitape.runToHalt,Stop]
  have Halt := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ddfNativeLive_then_first) M Joined Zero
  simp only [Nat.add_zero,End] at Halt
  have Head (i : Fin 3) (v : Bool) :
      z.2 (ddfBROwner₃ k (ddfHGChildCutRole i v))=
        macPackedTape ((![aa,bb,cc] : Fin 3 → PackedHead) i) v := by
    have X := congrFun (congrArg Prod.snd Read) (seedPort i v)
    simpa only [residentTapeView,P,ddfHGChildCutAt₃,ddfLeftHGImg,ddfLeftHGNumber] using X
  have OffChild (a : Fin (tapesR₀ k+1))
      (W : ∀ v, ddfBRWorkPair₃ k (16,v)≠a)
      (S : ∀ side v, ddfBRSourcePair₃ k (side,v)≠a) : P.select a=none := by
    apply ddfBRPortOff
    intro j E
    obtain ⟨⟨i,v⟩,rfl⟩ := ddfBRUnframeNumber.symm.surjective j
    change (ddfHGChildCutPorts₃ k).address (seedPort i v)=a at E
    rw [ddfHGChildCutAt₃] at E
    fin_cases i
    · exact S true v E
    · exact S false v E
    · exact W v E
  have OffParent (v : Bool) : P.select (ddfLeftHGMarkOwner₃ k v)=none := by
    apply OffChild
    · intro u E
      have L := ddfBRWorkPair_low₃ k (16,u)
      rw [E] at L
      exact (not_lt_of_ge (ddfHGChildMarkParentHigh₃ k v)) L
    · intro side u E
      have V := congrArg (fun a : Fin (tapesR₀ k+1) => a.val) E
      cases side
      · change (ddfLeftHGOwner₃ k 1 u).val=(ddfLeftHGOwner₃ k 2 v).val at V
        rw [ddfLeftHGOwner_value₃,ddfLeftHGOwner_value₃] at V
        change 3*engineSpan k+29+(if u then 1 else 0)=
          3*engineSpan k+20+(if v then 1 else 0) at V
        have J : (if v then 1 else 0 : Nat)≤1 := by cases v <;> decide
        omega
      · change (ddfLeftHGOwner₃ k 0 u).val=(ddfLeftHGOwner₃ k 2 v).val at V
        rw [ddfLeftHGOwner_value₃,ddfLeftHGOwner_value₃] at V
        change 3*engineSpan k+35+(if u then 1 else 0)=
          3*engineSpan k+20+(if v then 1 else 0) at V
        have J : (if v then 1 else 0 : Nat)≤1 := by cases v <;> decide
        omega
  have OffWork (i : Fin 21) (N : i≠16) (v : Bool) :
      P.select (ddfBRWorkPair₃ k (i,v))=none := by
    apply OffChild
    · intro u E
      exact N (congrArg (fun a : Fin 21 × Bool => a.1) (ddfBRWorkPair_inj₃ k E)).symm
    · intro side u E
      have H := ddfBRWorkPair_low₃ k (i,v)
      rw [←E] at H
      exact (not_lt_of_ge (ddfBRSourcePair_high₃ k (side,u))) H
  obtain ⟨_,_,Parent,_,Other,_,Keep⟩ :=
    mountedWarmDdfHGChildMarkAtCut₃ (k:=k) e Pos bank xs ys CountA A B C Blank
  have Frame := (residentTapeRun P ddfLeftHGCutCore s K').2
  refine ⟨z.2,Halt,fun v => Head 0 v,fun v => Head 1 v,?_,?_,?_,?_⟩
  · intro v
    exact (Head 2 v).trans (ddfLeftHGMark_tape e' 0 v)
  · intro v
    exact (Frame _ (OffParent v)).trans (Parent v)
  · intro i N v
    exact (Frame _ (OffWork i N v)).trans (Other i N v)
  · intro a HR HP
    exact (Frame a HP).trans (Keep a HR)

private abbrev DdfHGChildPhase :=
  DdfHGChildMarkPhase ⊕ DdfLeftHGCutPhase

private abbrev DdfHGParentChildPhase :=
  DdfLeftHGCutPhase ⊕ DdfHGChildPhase

/-- At the positive parent cut, take the child's first moving row in
    place of the old A copy. The parent separator and guard are unchanged. -/
private def warmDdfLeftHGChildStage₃ (k : Nat) :
    FixedBitMultitape DdfHGParentChildPhase (tapesR₀ k+1) where
  controlFinite := by
    let : Finite DdfHGChildPhase := (warmDdfHGChildPackedEntry₃ k).controlFinite
    infer_instance
  transition q h :=
    let P := residentTapeMachine (ddfLeftHGCutPorts₃ k) ddfLeftHGCutCore
    let C := warmDdfHGChildPackedEntry₃ k
    let child := fun q => (C.transition q h).map fun (r,row) => (.inr r,row)
    match q with
    | .inl .cut =>
      if ddfLeftHGIsData (macPackedRead (fun v => h (ddfBRSourcePair₃ k (false,v)))) then
        child (.inl .start)
      else none
    | .inl q => (P.transition q h).map fun (r,row) => (.inl r,row)
    | .inr q => child q

private theorem ddfHGLiftLive₃ {Q R : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (B : FixedBitMultitape R N)
    (emb : FixedBitMultitape.Config Q N → FixedBitMultitape.Config R N)
    (Rows : ∀ {u v}, A.step u=some v → B.step (emb u)=some (emb v))
    {n : Nat} {s z : FixedBitMultitape.Config Q N}
    (Live : warmSweepLive A n s z) :
    warmSweepLive B n (emb s) (emb z) := by
  have Run (i : Nat) (I : i≤n) : B.run i (emb s)=emb (A.run i s) :=
    (ddf_on_origin CSLibDenseColdFirstRelay
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.live_prefix)
      A B emb (fun E => Rows E) i s (fun j J => Live.2 j (J.trans_le I))
  refine ⟨(Run n le_rfl).trans (congrArg emb Live.1),?_⟩
  intro i I Dead
  rw [Run i I.le] at Dead
  cases E : A.step (A.run i s) with
  | none => exact Live.2 i I E
  | some v =>
    rw [Rows E] at Dead
    cases Dead

private theorem ddfHGParentChild_halt₃ (k K J : Nat)
    (bank cut out : Fin (tapesR₀ k+1) → Tape Bool)
    (PP : warmSweepLive (residentTapeMachine (ddfLeftHGCutPorts₃ k) ddfLeftHGCutCore)
      K (.start,bank) (.cut,cut))
    (Positive : ddfLeftHGIsData
      (macPackedRead (fun v => (cut (ddfBRSourcePair₃ k (false,v))).head))=true)
    (Jpos : 0<J)
    (HH : (warmDdfHGChildPackedEntry₃ k).runToHalt J (.inl .start,cut)=
      some (J,(.inr .cut,out))) :
    (warmDdfLeftHGChildStage₃ k).runToHalt (K+J) (.inl .start,bank)=
      some (K+J,(.inr (.inr .cut),out)) := by
  let P := residentTapeMachine (ddfLeftHGCutPorts₃ k) ddfLeftHGCutCore
  let C := warmDdfHGChildPackedEntry₃ k
  let G := warmDdfLeftHGChildStage₃ k
  let left (u : FixedBitMultitape.Config DdfLeftHGCutPhase (tapesR₀ k+1)) :
      FixedBitMultitape.Config DdfHGParentChildPhase (tapesR₀ k+1) :=
    (.inl u.1,u.2)
  let right (u : FixedBitMultitape.Config DdfHGChildPhase (tapesR₀ k+1)) :
      FixedBitMultitape.Config DdfHGParentChildPhase (tapesR₀ k+1) :=
    (.inr u.1,u.2)
  have LStep {u v} (E : P.step u=some v) : G.step (left u)=some (left v) := by
    rcases u with ⟨q,b⟩
    have NotCut : q≠.cut := by
      intro N
      subst q
      simp only [P,residentTapeMachine,FixedBitMultitape.step,ddfLeftHGCutCore,
        Option.map_none,reduceCtorEq] at E
    have T (h : Fin (tapesR₀ k+1) → Bool) :
        G.transition (.inl q) h=(P.transition q h).map (fun r => (.inl r.1,r.2)) := by
      cases q <;> first | rfl | exact False.elim (NotCut rfl)
    have S : G.step (left (q,b))=(P.step (q,b)).map left := by
      simp only [left,FixedBitMultitape.step,T,Option.map_map,Function.comp_def]
    rw [S,E]
    rfl
  have RStep (u : FixedBitMultitape.Config DdfHGChildPhase (tapesR₀ k+1)) :
      G.step (right u)=(C.step u).map right := by
    rcases u with ⟨q,b⟩
    let h := fun j : Fin (tapesR₀ k+1) => (b j).head
    change ((C.transition q h).map _).map _=((C.transition q h).map _).map _
    cases C.transition q h <;> rfl
  let s : FixedBitMultitape.Config DdfHGChildPhase (tapesR₀ k+1) := (.inl .start,cut)
  let z : FixedBitMultitape.Config DdfHGChildPhase (tapesR₀ k+1) := (.inr .cut,out)
  obtain ⟨At,Stop,Live⟩ := C.runToHalt_spec s J J z HH
  obtain ⟨v,First⟩ : ∃ v, C.step s=some v := by
    cases E : C.step s with
    | none => exact (Live 0 Jpos E).elim
    | some v => exact ⟨v,rfl⟩
  have GateMap : G.step (.inl .cut,cut)=(C.step s).map right := by
    simp only [G,C,s,right,warmDdfLeftHGChildStage₃,FixedBitMultitape.step,Positive,ite_true,
      Option.map_map,Function.comp_def]
  have Gate : G.step (.inl .cut,cut)=some (right v) := by
    rw [GateMap,First,Option.map_some]
  have After (i : Nat) : C.run i v=C.run (i+1) s := by
    simp only [FixedBitMultitape.run,FixedBitMultitape.advance,First,Option.getD_some]
  have Tail : warmSweepLive C (J-1) v z := by
    refine ⟨?_,?_⟩
    · rw [After,show J-1+1=J by omega]
      exact At
    · intro i I
      rw [After]
      exact Live _ (by omega)
  have L := ddfHGLiftLive₃ P G left (fun E => LStep E) PP
  have R := ddfHGLiftLive₃ C G right
    (fun {u _v} E => by rw [RStep u,E,Option.map_some]) Tail
  have Suff := warmSweep_join G (warmSweep_one G Gate) R
  simp only [show 1+(J-1)=J by omega] at Suff
  have Done : G.step (right z)=none := by
    rw [RStep,Stop,Option.map_none]
  exact warmSweep_firstHalt G _ _ _ (warmSweep_join G L Suff) Done

private theorem ddfHGPaidThen_halt₃ {Q R : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (B : FixedBitMultitape R N)
    (admit : Q → Bool) (start : R)
    {l r : Nat} {s mid : FixedBitMultitape.Config Q N} {out : FixedBitMultitape.Config R N}
    (LH : A.runToHalt l s=some (l,mid)) (Admitted : admit mid.1=true)
    (RH : B.runToHalt r (start,mid.2)=some (r,out)) :
    (macPaidThen A B admit start).runToHalt (l+1+r) (.inl s.1,s.2)=
      some (l+1+r,(.inr out.1,out.2)) := by
  let G := macPaidThen A B admit start
  let left (u : FixedBitMultitape.Config Q N) : FixedBitMultitape.Config (Q ⊕ R) N :=
    (.inl u.1,u.2)
  let right (u : FixedBitMultitape.Config R N) : FixedBitMultitape.Config (Q ⊕ R) N :=
    (.inr u.1,u.2)
  have LStep {u v} (H : A.step u=some v) : G.step (left u)=some (left v) := by
    rcases u with ⟨q,b⟩
    cases E : A.transition q (fun j => (b j).head) with
    | none => simp only [FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at H
    | some row =>
      rcases row with ⟨q',row⟩
      simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at H
      rw [←H]
      simp only [G,left,macPaidThen,FixedBitMultitape.step,E,Option.map_some]
  have RStep (u : FixedBitMultitape.Config R N) : G.step (right u)=(B.step u).map right := by
    rcases u with ⟨q,b⟩
    change ((B.transition q (fun j => (b j).head)).map _).map _=
      ((B.transition q (fun j => (b j).head)).map _).map _
    cases B.transition q (fun j => (b j).head) <;> rfl
  obtain ⟨LAt,LStop,LLive⟩ := A.runToHalt_spec _ _ _ _ LH
  obtain ⟨RAt,RStop,RLive⟩ := B.runToHalt_spec _ _ _ _ RH
  have Gate : G.step (left mid)=some (right (start,mid.2)) := by
    rcases mid with ⟨q,b⟩
    change admit q=true at Admitted
    have E : A.transition q (fun j => (b j).head)=none := Option.map_eq_none_iff.mp LStop
    simp only [G,left,right,macPaidThen,FixedBitMultitape.step,E,Admitted,ite_true,Option.map_some]
    exact congrArg some (Prod.ext rfl (funext fun j => Tape.write_self _))
  have L := ddfHGLiftLive₃ A G left (fun E => LStep E) ⟨LAt,LLive⟩
  have RR := ddfHGLiftLive₃ B G right
    (fun {u _v} E => by rw [RStep u,E,Option.map_some]) ⟨RAt,RLive⟩
  have Done : G.step (right out)=none := by rw [RStep,RStop,Option.map_none]
  exact warmSweep_firstHalt G _ _ _ (warmSweep_join G (warmSweep_join G L (warmSweep_one G Gate)) RR) Done

private theorem ddfHGChildRestoreOff₃ (k : Nat) (a : Fin (tapesR₀ k+1))
    (W : ∀ v, ddfBRWorkPair₃ k (16,v)≠a)
    (S : ∀ side v, ddfBRSourcePair₃ k (side,v)≠a) :
    (ddfHGChildCutPorts₃ k).select a=none := by
  apply ddfBRPortOff
  intro j E
  obtain ⟨⟨i,v⟩,rfl⟩ := ddfBRUnframeNumber.symm.surjective j
  change (ddfHGChildCutPorts₃ k).address (seedPort i v)=a at E
  rw [ddfHGChildCutAt₃] at E
  fin_cases i
  · exact S true v E
  · exact S false v E
  · exact W v E

/-- The measured warm residual loan, the original parent cut, and its
    positive child cut on one board. No preparation of separate raw words. -/
def warmDdfFirstResidualLeftHGChild₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  macPaidThen (warmDdfFirstResidualLoan₃ hk Hk) (warmDdfLeftHGChildStage₃ k)
    (fun q => match q with | .inr .resetReady => true | _ => false) (.inl .start)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The actual positive parent cut enters the measured child cut
    directly, preserving the original packed histories and owners. -/
theorem mountedWarmDdfFirstResidualLeftHGChildWithWork₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat) (Pos : 0<e)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree)
    (PosB : e/2+1<kept.length) (Child : 0<e-(e/2+1)) :
    let rs := denseCoeffs F (e+2)
    let m := e/2+1
    let W := PublicFactorInputCodec.rawWidth p+2
    let K := m*W
    let e' := e-m
    let m' := e'/2+1
    let J := 2*e+2+m'*W
    let C := W*min kept.length (e+2)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    ∃ (prep cmp t : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      prep≤(4*PublicFactorInputCodec.rawWidth p+6)*(e+2)+7 ∧
      0<cmp ∧ cmp≤(C+1)+(C+1) ∧ t≤prep+1+n+cmp ∧
      (let T := (t+(3*t+4)+1)+(K+J)
       (warmDdfFirstResidualLeftHGChild₃ hk Hk).runToHalt T
         (.inl (.inl (.inl (.inl (.inl .start)))),input)=
       some (T,(.inr (.inr (.inr .cut)),out))) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=
        macPackedTape ⟨(ddfLeftHGPad ((rs.drop m).take m')).reverse++
          (ddfLeftHGPad (rs.take m)).reverse,ddfLeftHGPad ((rs.drop m).drop m')⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (false,v))=
        macPackedTape ⟨(ddfLeftHGPad ((kept.drop m).take m')).reverse++
          (ddfLeftHGPad (kept.take m)).reverse,ddfLeftHGPad ((kept.drop m).drop m')⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (16,v))=prepackedWordTape (List.replicate e' true) [] v) ∧
      (∀ v, out (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
      (∀ (i : Fin 21), i≠16 → ∀ v, out (ddfBRWorkPair₃ k (i,v))=Tape.mk₁ []) ∧
      (∀ a : Fin (tapes₃ k),
        let b := (ddfR0Core₃ k).address a
        warmDdfC0WorkDisposable₃ k b=false →
        (ddfLeftHGCutPorts₃ k).select b.castSucc=none →
        (ddfHGChildMarkPorts₃ k).select b.castSucc=none →
        (ddfHGChildCutPorts₃ k).select b.castSucc=none →
        out b.castSucc=old a) ∧
      DdfHGNativeBlankExcept₃ k out (· = 16) := by
  intro rs m W K e' m' J C input
  obtain ⟨prep,cmp,t,loan,Prep,PosCmp,Cmp,T,Loan,Blank,OnR,OnG,OnCount,Len,Keep⟩ :=
    mountedWarmDdfLeftHGLoanInput₃ hk Hk e F Monic Degree s Ftail Width Work0 n old kept Trace Can Read Count Less
  let cut := ((warmDdfLeftHGToFirstCopy₃ k).run K (.inl .start,loan)).2
  obtain ⟨_,_,ReadB,_,Frame,_,Pure⟩ :=
    mountedWarmDdfLeftHGCutWithPure₃ (k:=k) e Pos loan rs kept Len OnR OnG OnCount
  have Nonempty : kept.drop m≠[] := by
    intro N
    have H := congrArg List.length N
    change (kept.drop m).length=0 at H
    rw [List.length_drop] at H
    change m<kept.length at PosB
    omega
  have Positive := ddfLeftHGCut_positiveB₃ cut (ddfLeftHGPad (kept.take m)).reverse
    (kept.drop m) Nonempty ReadB
  obtain ⟨out,HH,ChildA,ChildB,Work16,Parent,Other,ChildFrame⟩ :=
    mountedWarmDdfHGChildPackedCut₃ (k:=k) e Pos Child loan rs kept Len OnR OnG OnCount Blank
  have Jpos : 0<J := by dsimp [J]; omega
  have Joined := ddfHGParentChild_halt₃ k K J loan cut out Pure Positive Jpos HH
  have Whole := ddfHGPaidThen_halt₃ (warmDdfFirstResidualLoan₃ hk Hk)
    (warmDdfLeftHGChildStage₃ k)
    (fun q => match q with | .inr .resetReady => true | _ => false) (.inl .start)
    Loan rfl Joined
  refine ⟨prep,cmp,t,out,Prep,PosCmp,Cmp,T,Whole,ChildA,ChildB,Work16,Parent,Other,?_,?_⟩
  · intro a b Safe CutOff RulerOff ChildOff
    exact (ChildFrame b.castSucc RulerOff ChildOff).trans
      ((Frame b.castSucc CutOff).trans (Keep a Safe))
  · intro i Away
    let a := (warmDdfC0LoanPorts₃ k).address i
    have L := ddfHGNativeAddressLow₃ k i
    have Mark : (ddfHGChildMarkPorts₃ k).select a=none := by
      apply ddfBRPortOff
      intro j E
      obtain ⟨⟨side,v⟩,rfl⟩ := ddfBRLeadNumber.symm.surjective j
      change (ddfHGChildMarkPorts₃ k).address (macComparePort side v)=a at E
      rw [ddfHGChildMarkPortAt₃] at E
      cases side
      · change ddfLeftHGMarkOwner₃ k v=a at E
        exact (not_lt_of_ge (ddfHGChildMarkParentHigh₃ k v)) (E.symm ▸ L)
      · exact Away 16 v rfl E.symm
    have ChildOff := ddfHGChildRestoreOff₃ k a (fun v E => Away 16 v rfl E.symm)
      (fun side v E => (not_lt_of_ge (ddfBRSourcePair_high₃ k (side,v))) (E.symm ▸ L))
    exact (ChildFrame a Mark ChildOff).trans
      (((ddfLeftHGCut_loanFrame₃ k loan cut Frame).1 i).trans (Blank i))

/-- The legacy readback from the same stronger physical witness. -/
theorem mountedWarmDdfFirstResidualLeftHGChild₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat) (Pos : 0<e)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree)
    (PosB : e/2+1<kept.length) (Child : 0<e-(e/2+1)) :
    let rs := denseCoeffs F (e+2)
    let m := e/2+1
    let W := PublicFactorInputCodec.rawWidth p+2
    let K := m*W
    let e' := e-m
    let m' := e'/2+1
    let J := 2*e+2+m'*W
    let C := W*min kept.length (e+2)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    ∃ (prep cmp t : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      prep≤(4*PublicFactorInputCodec.rawWidth p+6)*(e+2)+7 ∧
      0<cmp ∧ cmp≤(C+1)+(C+1) ∧ t≤prep+1+n+cmp ∧
      (let T := (t+(3*t+4)+1)+(K+J)
       (warmDdfFirstResidualLeftHGChild₃ hk Hk).runToHalt T
         (.inl (.inl (.inl (.inl (.inl .start)))),input)=
       some (T,(.inr (.inr (.inr .cut)),out))) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=
        macPackedTape ⟨(ddfLeftHGPad ((rs.drop m).take m')).reverse++
          (ddfLeftHGPad (rs.take m)).reverse,ddfLeftHGPad ((rs.drop m).drop m')⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (false,v))=
        macPackedTape ⟨(ddfLeftHGPad ((kept.drop m).take m')).reverse++
          (ddfLeftHGPad (kept.take m)).reverse,ddfLeftHGPad ((kept.drop m).drop m')⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (16,v))=prepackedWordTape (List.replicate e' true) [] v) ∧
      (∀ v, out (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
      (∀ (i : Fin 21), i≠16 → ∀ v, out (ddfBRWorkPair₃ k (i,v))=Tape.mk₁ []) ∧
      ∀ a : Fin (tapes₃ k),
        let b := (ddfR0Core₃ k).address a
        warmDdfC0WorkDisposable₃ k b=false →
        (ddfLeftHGCutPorts₃ k).select b.castSucc=none →
        (ddfHGChildMarkPorts₃ k).select b.castSucc=none →
        (ddfHGChildCutPorts₃ k).select b.castSucc=none →
        out b.castSucc=old a := by
  dsimp only
  obtain ⟨prep,cmp,t,out,Prep,PosCmp,Cmp,T,Run,A,B,Work16,Parent,Other,Frame,_⟩ :=
    mountedWarmDdfFirstResidualLeftHGChildWithWork₃ hk Hk e Pos F Monic Degree s Ftail Width
      Work0 n old kept Trace Can Read Count Less PosB Child
  exact ⟨prep,cmp,t,out,Prep,PosCmp,Cmp,T,Run,A,B,Work16,Parent,Other,Frame⟩

/-- A finite identity return, not a serialized matrix. -/
inductive DdfHGChildLeafPhase
  | probe | identity
  deriving DecidableEq, Fintype

private def ddfHGChildLeafOnRuler₃ (k : Nat) (i : Fin (tapesR₀ k+1)) : Bool :=
  decide (i=ddfBRWorkPair₃ k (16,false) ∨ i=ddfBRWorkPair₃ k (16,true))

private def ddfHGChildLeafRow₃ (k : Nat) (h : Fin (tapesR₀ k+1) → Bool) (d : Dir)
    (i : Fin (tapesR₀ k+1)) : Bool × Option Dir :=
  (h i,if ddfHGChildLeafOnRuler₃ k i then some d else none)

private def ddfHGChildLeafMove₃ (k : Nat) (d : Dir) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (i : Fin (tapesR₀ k+1)) : Tape Bool :=
  if ddfHGChildLeafOnRuler₃ k i then (b i).move d else b i

private theorem ddfHGChildLeafRow_apply₃ (k : Nat) (d : Dir)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (i : Fin (tapesR₀ k+1)) :
    warmResetApply (ddfHGChildLeafRow₃ k (fun j => (b j).head) d i) (b i)=
      ddfHGChildLeafMove₃ k d b i := by
  unfold ddfHGChildLeafRow₃ warmResetApply ddfHGChildLeafMove₃
  rw [Tape.write_self]
  cases ddfHGChildLeafOnRuler₃ k i <;> rfl

private theorem ddfHGChildLeafMove_at₃ (k : Nat) (d : Dir)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (v : Bool) :
    ddfHGChildLeafMove₃ k d b (ddfBRWorkPair₃ k (16,v))=
      (b (ddfBRWorkPair₃ k (16,v))).move d := by
  have H : ddfHGChildLeafOnRuler₃ k (ddfBRWorkPair₃ k (16,v))=true := by
    apply decide_eq_true
    cases v
    · exact Or.inl rfl
    · exact Or.inr rfl
  simp only [ddfHGChildLeafMove₃,H,ite_true]

private def ddfHGChildLeafExtend₃ {Q : Type} (k : Nat)
    (A : FixedBitMultitape Q (tapesR₀ k+1)) (atCut : Q → Bool) :
    FixedBitMultitape (Q ⊕ DdfHGChildLeafPhase) (tapesR₀ k+1) where
  controlFinite := by
    let : Finite Q := A.controlFinite
    infer_instance
  transition q h :=
    let b := macPackedRead (fun v => h (ddfBRSourcePair₃ k (false,v)))
    let c := macPackedRead (fun v => h (ddfBRWorkPair₃ k (16,v)))
    match q with
    | .inl r =>
      match A.transition r h with
      | some (r',row) => some (.inl r',row)
      | none =>
        if atCut r && b.isNone && c.isNone then
          some (.inr .probe,ddfHGChildLeafRow₃ k h .left)
        else none
    | .inr .probe =>
      match ddfLeftHGMark c with
      | some true => some (.inr .identity,ddfHGChildLeafRow₃ k h .right)
      | _ => none
    | .inr .identity => none

/-- Only the original halted child cut may take the two blank-B leaf
    rows. They move work16 left and back; neither packed source moves. -/
def warmDdfFirstResidualLeftHGChildLeaf₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  ddfHGChildLeafExtend₃ k (warmDdfFirstResidualLeftHGChild₃ hk Hk)
    (fun q => match q with | .inr (.inr (.inr .cut)) => true | _ => false)

private theorem ddfHGChildLeaf_halt₃ {k : Nat} {Q : Type}
    (A : FixedBitMultitape Q (tapesR₀ k+1)) (atCut : Q → Bool)
    {t e : Nat} (Pos : 0<e) {s z : FixedBitMultitape.Config Q (tapesR₀ k+1)}
    (Seen : A.runToHalt t s=some (t,z)) (Cut : atCut z.1=true) (bp : List PackedCell)
    (EmptyB : ∀ v, z.2 (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨bp,[]⟩ v)
    (Ruler : ∀ v, z.2 (ddfBRWorkPair₃ k (16,v))=prepackedWordTape (List.replicate e true) [] v) :
    (ddfHGChildLeafExtend₃ k A atCut).runToHalt (t+2) (.inl s.1,s.2)=
      some (t+2,(.inr .identity,z.2)) := by
  let M := ddfHGChildLeafExtend₃ k A atCut
  let emb (u : FixedBitMultitape.Config Q (tapesR₀ k+1)) :
      FixedBitMultitape.Config (Q ⊕ DdfHGChildLeafPhase) (tapesR₀ k+1) :=
    (.inl u.1,u.2)
  obtain ⟨At,Halt,Live⟩ := A.runToHalt_spec _ _ _ _ Seen
  have Follow {u v} (H : A.step u=some v) : M.step (emb u)=some (emb v) := by
    rcases u with ⟨q,b⟩
    cases E : A.transition q (fun j => (b j).head) with
    | none => simp only [FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at H
    | some row =>
      rcases row with ⟨q',row⟩
      simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at H
      rw [←H]
      simp only [M,emb,ddfHGChildLeafExtend₃,FixedBitMultitape.step,E,Option.map_some]
  have Prefix := ddfHGLiftLive₃ A M emb (fun E => Follow E) ⟨At,Live⟩
  let mid := ddfHGChildLeafMove₃ k .left z.2
  let h := fun j : Fin (tapesR₀ k+1) => (z.2 j).head
  let h' := fun j : Fin (tapesR₀ k+1) => (mid j).head
  let r : PackedHead := ⟨ddfLeftHGMarks e,[]⟩
  have RK (v : Bool) : z.2 (ddfBRWorkPair₃ k (16,v))=macPackedTape r v :=
    (Ruler v).trans (ddfLeftHGMark_tape e 0 v).symm
  have B : macPackedRead (fun v => h (ddfBRSourcePair₃ k (false,v)))=none := by
    have H : (fun v => h (ddfBRSourcePair₃ k (false,v)))=
        fun v => (macPackedTape ⟨bp,[]⟩ v).head :=
      funext fun v => congrArg Tape.head (EmptyB v)
    rw [H]
    exact (ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedReadRight) ⟨bp,[]⟩
  have C : macPackedRead (fun v => h (ddfBRWorkPair₃ k (16,v)))=none := by
    have H : (fun v => h (ddfBRWorkPair₃ k (16,v)))=fun v => (macPackedTape r v).head :=
      funext fun v => congrArg Tape.head (RK v)
    rw [H]
    exact (ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedReadRight) r
  have Peek : ddfLeftHGMark (macPackedRead (fun v => h' (ddfBRWorkPair₃ k (16,v))))=some true := by
    have H : (fun v => h' (ddfBRWorkPair₃ k (16,v)))=
        fun v => ((macPackedTape r v).move .left).head := by
      funext v
      change (ddfHGChildLeafMove₃ k .left z.2 (ddfBRWorkPair₃ k (16,v))).head=_
      rw [ddfHGChildLeafMove_at₃,RK]
    rw [H,(ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedReadLeft)]
    change ddfLeftHGMark (ddfLeftHGMarks e).head?=some true
    rw [ddfLeftHGMark_read,decide_eq_true Pos]
  have Guard : (atCut z.1 && (macPackedRead (fun v => h (ddfBRSourcePair₃ k (false,v)))).isNone &&
      (macPackedRead (fun v => h (ddfBRWorkPair₃ k (16,v)))).isNone)=true := by
    simp [Cut,B,C]
  have Before : A.transition z.1 h=none := Option.map_eq_none_iff.mp Halt
  have First : M.step (emb z)=some (.inr .probe,mid) := by
    have T : M.transition (.inl z.1) h=some (.inr .probe,ddfHGChildLeafRow₃ k h .left) := by
      simp only [M,ddfHGChildLeafExtend₃,Before,Guard,ite_true]
    change (M.transition (.inl z.1) h).map
      (fun (q,row) => (q,fun j => warmResetApply (row j) (z.2 j)))=_
    rw [T,Option.map_some]
    exact congrArg some (Prod.ext rfl (funext fun j => ddfHGChildLeafRow_apply₃ k .left z.2 j))
  have Restore : ddfHGChildLeafMove₃ k .right mid=z.2 := by
    funext j
    change ddfHGChildLeafMove₃ k .right (ddfHGChildLeafMove₃ k .left z.2) j=z.2 j
    cases E : ddfHGChildLeafOnRuler₃ k j
    · simp only [ddfHGChildLeafMove₃,E,Bool.false_eq_true,ite_false]
    · simp only [ddfHGChildLeafMove₃,E,ite_true,Tape.move_left_right]
  have Second : M.step (.inr .probe,mid)=some (.inr .identity,z.2) := by
    have T : M.transition (.inr .probe) h'=some (.inr .identity,ddfHGChildLeafRow₃ k h' .right) := by
      simp only [M,ddfHGChildLeafExtend₃,Peek]
    change (M.transition (.inr .probe) h').map
      (fun (q,row) => (q,fun j => warmResetApply (row j) (mid j)))=_
    rw [T,Option.map_some]
    exact congrArg some (Prod.ext rfl
      ((funext fun j => ddfHGChildLeafRow_apply₃ k .right mid j).trans Restore))
  have Stop : M.step (.inr .identity,z.2)=none := rfl
  have Local := warmSweep_join M (warmSweep_one M First) (warmSweep_one M Second)
  exact warmSweep_firstHalt M _ _ _ (warmSweep_join M Prefix Local) Stop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- On the original warm parent's actual exhausted-B child cut, return
    the identity control with the entire child-cut bank restored. -/
theorem mountedWarmDdfFirstResidualLeftHGChildLeaf₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat) (Pos : 0<e)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree)
    (PosB : e/2+1<kept.length) (Child : 0<e-(e/2+1))
    (ShortB : (kept.drop (e/2+1)).length≤(e-(e/2+1))/2+1) :
    let rs := denseCoeffs F (e+2)
    let m := e/2+1
    let W := PublicFactorInputCodec.rawWidth p+2
    let K := m*W
    let e' := e-m
    let m' := e'/2+1
    let J := 2*e+2+m'*W
    let C := W*min kept.length (e+2)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    ∃ (prep cmp t : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      prep≤(4*PublicFactorInputCodec.rawWidth p+6)*(e+2)+7 ∧
      0<cmp ∧ cmp≤(C+1)+(C+1) ∧ t≤prep+1+n+cmp ∧
      (let T := (t+(3*t+4)+1)+(K+J)
       (warmDdfFirstResidualLeftHGChild₃ hk Hk).runToHalt T
         (.inl (.inl (.inl (.inl (.inl .start)))),input)=
       some (T,(.inr (.inr (.inr .cut)),out)) ∧
       (warmDdfFirstResidualLeftHGChildLeaf₃ hk Hk).runToHalt (T+2)
         (.inl (.inl (.inl (.inl (.inl (.inl .start))))),input)=
       some (T+2,(.inr .identity,out))) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=
        macPackedTape ⟨(ddfLeftHGPad ((rs.drop m).take m')).reverse++
          (ddfLeftHGPad (rs.take m)).reverse,ddfLeftHGPad ((rs.drop m).drop m')⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (false,v))=
        macPackedTape ⟨(ddfLeftHGPad (kept.drop m)).reverse++
          (ddfLeftHGPad (kept.take m)).reverse,[]⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (16,v))=prepackedWordTape (List.replicate e' true) [] v) ∧
      (∀ v, out (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
      (∀ (i : Fin 21), i≠16 → ∀ v, out (ddfBRWorkPair₃ k (i,v))=Tape.mk₁ []) ∧
      ∀ a : Fin (tapes₃ k),
        let b := (ddfR0Core₃ k).address a
        warmDdfC0WorkDisposable₃ k b=false →
        (ddfLeftHGCutPorts₃ k).select b.castSucc=none →
        (ddfHGChildMarkPorts₃ k).select b.castSucc=none →
        (ddfHGChildCutPorts₃ k).select b.castSucc=none →
        out b.castSucc=old a := by
  intro rs m W K e' m' J C input
  obtain ⟨prep,cmp,t,out,Prep,PosCmp,Cmp,T,Seen,OutA,OutB,Work16,Parent,Other,Frame⟩ :=
    mountedWarmDdfFirstResidualLeftHGChild₃ hk Hk e Pos F Monic Degree s Ftail Width
      Work0 n old kept Trace Can Read Count Less PosB Child
  have B : ∀ v, out (ddfBRSourcePair₃ k (false,v))=
      macPackedTape ⟨(ddfLeftHGPad (kept.drop m)).reverse++(ddfLeftHGPad (kept.take m)).reverse,[]⟩ v := by
    have H : (kept.drop (e/2+1)).length≤(e-(e/2+1))/2+1 := ShortB
    intro v
    simpa only [List.take_of_length_le H,List.drop_eq_nil_of_le H,ddfLeftHGPad_nil] using OutB v
  have Ready := ddfHGChildLeaf_halt₃ (warmDdfFirstResidualLeftHGChild₃ hk Hk)
    (fun q => match q with | .inr (.inr (.inr .cut)) => true | _ => false)
    Child Seen rfl _ B Work16
  exact ⟨prep,cmp,t,out,Prep,PosCmp,Cmp,T,⟨Seen,Ready⟩,OutA,B,Work16,Parent,Other,Frame⟩

/-- Bounded positive leaf admission, distinct from the blank-B identity. -/
inductive DdfHGChildPositivePhase
  | one | two | three | backTwo (ok : Bool) | backOne (ok : Bool) | ready | declined
  deriving DecidableEq, Fintype

private def ddfHGChildPositiveClock (e : Nat) : Nat := if e=1 then 4 else 6

private def ddfHGChildPositiveExtend₃ {Q : Type} (k : Nat)
    (A : FixedBitMultitape Q (tapesR₀ k+1)) (atCut : Q → Bool) :
    FixedBitMultitape (Q ⊕ DdfHGChildPositivePhase) (tapesR₀ k+1) where
  controlFinite := by
    let : Finite Q := A.controlFinite
    infer_instance
  transition q h :=
    let b := macPackedRead (fun v => h (ddfBRSourcePair₃ k (false,v)))
    let c := macPackedRead (fun v => h (ddfBRWorkPair₃ k (16,v)))
    let row := fun q d => some (.inr q,ddfHGChildLeafRow₃ k h d)
    match q with
    | .inl r =>
      match A.transition r h with
      | some (r',a) => some (.inl r',a)
      | none => if atCut r && ddfLeftHGIsData b && c.isNone then row .one .left else none
    | .inr .one => if ddfLeftHGMark c=some true then row .two .left else none
    | .inr .two =>
      match ddfLeftHGMark c with
      | some false => row (.backOne true) .right
      | some true => row .three .left
      | none => none
    | .inr .three =>
      match ddfLeftHGMark c with
      | some ok => row (.backTwo (!ok)) .right
      | none => none
    | .inr (.backTwo ok) => row (.backOne ok) .right
    | .inr (.backOne ok) => row (if ok then .ready else .declined) .right
    | .inr .ready | .inr .declined => none

/-- Probe exactly the original child ruler at the live positive cut. -/
def warmDdfFirstResidualLeftHGChildPositive₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  ddfHGChildPositiveExtend₃ k (warmDdfFirstResidualLeftHGChild₃ hk Hk)
    (fun q => match q with | .inr (.inr (.inr .cut)) => true | _ => false)

private theorem ddfHGChildPositiveUndo₃ (k : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool) :
    ddfHGChildLeafMove₃ k .right (ddfHGChildLeafMove₃ k .left b)=b := by
  funext j
  cases E : ddfHGChildLeafOnRuler₃ k j
  · simp only [ddfHGChildLeafMove₃,E,Bool.false_eq_true,ite_false]
  · simp only [ddfHGChildLeafMove₃,E,ite_true,Tape.move_left_right]

private theorem ddfHGChildPositiveMoveMarks₃ (k l r : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (Read : ∀ v, b (ddfBRWorkPair₃ k (16,v))=
      macPackedTape ⟨ddfLeftHGMarks (l+1),ddfLeftHGMarks r⟩ v) (v : Bool) :
    ddfHGChildLeafMove₃ k .left b (ddfBRWorkPair₃ k (16,v))=
      macPackedTape ⟨ddfLeftHGMarks l,ddfLeftHGMarks (r+1)⟩ v := by
  rw [ddfHGChildLeafMove_at₃,Read]
  simpa only [ddfLeftHGMarks,List.replicate_succ] using (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedLeft)
      (ddfLeftHGMarks l) (ddfLeftHGMarks r) (.data true) v

private theorem ddfHGChildPositiveLookLeft₃ (k : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (l r : Nat) (Read : ∀ v, b (ddfBRWorkPair₃ k (16,v))=
      macPackedTape ⟨ddfLeftHGMarks l,ddfLeftHGMarks r⟩ v) :
    ddfLeftHGMark (macPackedRead (fun v =>
      (ddfHGChildLeafMove₃ k .left b (ddfBRWorkPair₃ k (16,v))).head))=some (decide (0<l)) := by
  have E : (fun v => (ddfHGChildLeafMove₃ k .left b (ddfBRWorkPair₃ k (16,v))).head)=
      fun v => ((macPackedTape ⟨ddfLeftHGMarks l,ddfLeftHGMarks r⟩ v).move .left).head := by
    funext v
    rw [ddfHGChildLeafMove_at₃,Read]
  rw [E,(ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedReadLeft)]
  exact ddfLeftHGMark_read l

private theorem ddfHGChildPositiveHalt₃ {k : Nat} {Q : Type}
    (A : FixedBitMultitape Q (tapesR₀ k+1)) (atCut : Q → Bool)
    {t e : Nat} (Small : e=1 ∨ e=2) {s z : FixedBitMultitape.Config Q (tapesR₀ k+1)}
    (Seen : A.runToHalt t s=some (t,z)) (Cut : atCut z.1=true)
    (B : ddfLeftHGIsData (macPackedRead (fun v => (z.2 (ddfBRSourcePair₃ k (false,v))).head))=true)
    (Ruler : ∀ v, z.2 (ddfBRWorkPair₃ k (16,v))=prepackedWordTape (List.replicate e true) [] v) :
    (ddfHGChildPositiveExtend₃ k A atCut).runToHalt (t+ddfHGChildPositiveClock e) (.inl s.1,s.2)=
      some (t+ddfHGChildPositiveClock e,(.inr .ready,z.2)) := by
  let M := ddfHGChildPositiveExtend₃ k A atCut
  let emb (u : FixedBitMultitape.Config Q (tapesR₀ k+1)) :
      FixedBitMultitape.Config (Q ⊕ DdfHGChildPositivePhase) (tapesR₀ k+1) := (.inl u.1,u.2)
  obtain ⟨At,Halt,Live⟩ := A.runToHalt_spec _ _ _ _ Seen
  have Follow {u v} (H : A.step u=some v) : M.step (emb u)=some (emb v) := by
    rcases u with ⟨q,b⟩
    cases E : A.transition q (fun j => (b j).head) with
    | none => simp only [FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at H
    | some row =>
      rcases row with ⟨q',row⟩
      simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at H
      rw [←H]
      simp only [M,emb,ddfHGChildPositiveExtend₃,FixedBitMultitape.step,E,Option.map_some]
  have Prefix := ddfHGLiftLive₃ A M emb (fun E => Follow E) ⟨At,Live⟩
  let b₁ := ddfHGChildLeafMove₃ k .left z.2
  let b₂ := ddfHGChildLeafMove₃ k .left b₁
  let b₃ := ddfHGChildLeafMove₃ k .left b₂
  let read (b : Fin (tapesR₀ k+1) → Tape Bool) :=
    ddfLeftHGMark (macPackedRead (fun v => (b (ddfBRWorkPair₃ k (16,v))).head))
  have Do {q q' : Q ⊕ DdfHGChildPositivePhase} {b c : Fin (tapesR₀ k+1) → Tape Bool} (d : Dir)
      (T : M.transition q (fun j => (b j).head)=
        some (q',ddfHGChildLeafRow₃ k (fun j => (b j).head) d))
      (E : ddfHGChildLeafMove₃ k d b=c) : M.step (q,b)=some (q',c) := by
    change (M.transition q (fun j => (b j).head)).map
      (fun (t,row) => (t,fun j => warmResetApply (row j) (b j)))=_
    rw [T,Option.map_some]
    exact congrArg some (Prod.ext rfl ((funext fun j => ddfHGChildLeafRow_apply₃ k d b j).trans E))
  have W (v : Bool) : z.2 (ddfBRWorkPair₃ k (16,v))=
      macPackedTape ⟨ddfLeftHGMarks e,ddfLeftHGMarks 0⟩ v :=
    (Ruler v).trans (ddfLeftHGMark_tape e 0 v).symm
  have W0 : macPackedRead (fun v => (z.2 (ddfBRWorkPair₃ k (16,v))).head)=none :=
    (congrArg macPackedRead (funext fun v => congrArg Tape.head (W v))).trans
      ((ddf_on_origin CSLibDenseMACPrefix
        PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedReadRight)
        ⟨ddfLeftHGMarks e,ddfLeftHGMarks 0⟩)
  have Before : A.transition z.1 (fun j => (z.2 j).head)=none := Option.map_eq_none_iff.mp Halt
  have First : M.step (emb z)=some (.inr .one,b₁) := by
    refine Do .left ?_ rfl
    simp [M,ddfHGChildPositiveExtend₃,Before,Cut,B,W0]
  have Pos : 0<e := by rcases Small with E | E <;> omega
  have P₁ : read b₁=some true := by
    simpa only [decide_eq_true Pos] using ddfHGChildPositiveLookLeft₃ k z.2 e 0 W
  change ddfLeftHGMark (macPackedRead (fun v => (b₁ (ddfBRWorkPair₃ k (16,v))).head))=some true at P₁
  have Second : M.step (.inr .one,b₁)=some (.inr .two,b₂) := by
    refine Do .left ?_ rfl
    simp only [M,ddfHGChildPositiveExtend₃,P₁,ite_true]
  have W₁ : ∀ v, b₁ (ddfBRWorkPair₃ k (16,v))=
      macPackedTape ⟨ddfLeftHGMarks (e-1),ddfLeftHGMarks 1⟩ v := by
    refine ddfHGChildPositiveMoveMarks₃ k (e-1) 0 z.2 ?_
    simpa only [show e-1+1=e by omega] using W
  have P₂ : read b₂=some (decide (0<e-1)) :=
    ddfHGChildPositiveLookLeft₃ k b₁ (e-1) 1 W₁
  have End : M.step (.inr (.backOne true),b₁)=some (.inr .ready,z.2) := by
    refine Do .right ?_ (ddfHGChildPositiveUndo₃ k z.2)
    rfl
  have Stop : M.step (.inr .ready,z.2)=none := rfl
  have Prefix₂ := warmSweep_join M Prefix (warmSweep_join M (warmSweep_one M First) (warmSweep_one M Second))
  rcases Small with E | E
  · have P : read b₂=some false := by simpa [E] using P₂
    change ddfLeftHGMark (macPackedRead (fun v => (b₂ (ddfBRWorkPair₃ k (16,v))).head))=some false at P
    have Back : M.step (.inr .two,b₂)=some (.inr (.backOne true),b₁) := by
      refine Do .right ?_ (ddfHGChildPositiveUndo₃ k b₁)
      simp only [M,ddfHGChildPositiveExtend₃,P]
    have Clock : ddfHGChildPositiveClock e=4 := by simp [ddfHGChildPositiveClock,E]
    rw [Clock]
    have H := warmSweep_join M (warmSweep_one M Back) (warmSweep_one M End)
    have Whole := warmSweep_join M Prefix₂ H
    exact warmSweep_firstHalt M _ _ _
      (by simpa only [Nat.add_assoc] using Whole) Stop
  · have P : read b₂=some true := by simpa [E] using P₂
    change ddfLeftHGMark (macPackedRead (fun v => (b₂ (ddfBRWorkPair₃ k (16,v))).head))=some true at P
    have Third : M.step (.inr .two,b₂)=some (.inr .three,b₃) := by
      refine Do .left ?_ rfl
      simp only [M,ddfHGChildPositiveExtend₃,P]
    have W₂ : ∀ v, b₂ (ddfBRWorkPair₃ k (16,v))=
        macPackedTape ⟨ddfLeftHGMarks 0,ddfLeftHGMarks 2⟩ v := by
      refine ddfHGChildPositiveMoveMarks₃ k 0 1 b₁ ?_
      simpa only [E] using W₁
    have P₃ : read b₃=some false := ddfHGChildPositiveLookLeft₃ k b₂ 0 2 W₂
    change ddfLeftHGMark (macPackedRead (fun v => (b₃ (ddfBRWorkPair₃ k (16,v))).head))=some false at P₃
    have Back₃ : M.step (.inr .three,b₃)=some (.inr (.backTwo true),b₂) := by
      refine Do .right ?_ (ddfHGChildPositiveUndo₃ k b₂)
      simp only [M,ddfHGChildPositiveExtend₃,P₃,Bool.not_false]
    have Back₂ : M.step (.inr (.backTwo true),b₂)=some (.inr (.backOne true),b₁) := by
      refine Do .right ?_ (ddfHGChildPositiveUndo₃ k b₁)
      rfl
    have Clock : ddfHGChildPositiveClock e=6 := by simp [ddfHGChildPositiveClock,E]
    rw [Clock]
    have H := warmSweep_join M (warmSweep_join M (warmSweep_one M Third) (warmSweep_one M Back₃))
      (warmSweep_join M (warmSweep_one M Back₂) (warmSweep_one M End))
    have Whole := warmSweep_join M Prefix₂ H
    exact warmSweep_firstHalt M _ _ _
      (by simpa only [Nat.add_assoc] using Whole) Stop

private theorem ddfHGChildPositiveCapture₃ {k p : Nat} [Fact p.Prime]
    (b : Fin (tapesR₀ k+1) → Tape Bool) (pre : List PackedCell) (β : ZMod p)
    (Read : ∀ v, b (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨pre,ddfLeftHGPad [β]⟩ v)
    (Blank : ∀ (i : Fin 21), i≠16 → ∀ v, b (ddfBRWorkPair₃ k (i,v))=Tape.mk₁ []) :
    let M := residentTapeMachine (ddfHGCDFirstRightPorts₃ k) denseMACUnframe
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : Fin (tapesR₀ k+1) → Tape Bool),
      j≤2*(w+2) ∧ M.runToHalt j (.copy,b)=some (j,(.ready,out)) ∧
      (∀ v, out (ddfBRWorkPair₃ k (18,v))=seedPlace ⟨[],canonicalBits w β.val⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (0,v))=seedPlace ⟨[],[true]⟩ v) ∧
      ∀ a, (∀ v, a≠ddfBRWorkPair₃ k (18,v) ∧ a≠ddfBRWorkPair₃ k (0,v)) → out a=b a := by
  intro M w
  let P := ddfHGCDFirstRightPorts₃ k
  let n := 2*(w+2)
  let s : FixedBitMultitape.Config DenseMACUnframePhase (tapesR₀ k+1) := (.copy,b)
  let out := M.run n s
  have B (v : Bool) : b (P.address (seedPort 0 v))=macPackedTape ⟨pre,ddfLeftHGPad [β]⟩ v := by
    change b ((ddfHGCDFirstRightPorts₃ k).address (seedPort 0 v))=_
    rw [ddfHGCDFirstRightAt₃]
    exact Read v
  have Clear (i : Fin 3) (I : i≠0) (v : Bool) :
      b (P.address (seedPort i v))=seedPlace ⟨[],[]⟩ v := by
    change b ((ddfHGCDFirstRightPorts₃ k).address (seedPort i v))=_
    rw [ddfHGCDFirstRightAt₃]
    fin_cases i
    · exact (I rfl).elim
    · exact Blank 18 (by decide) v
    · exact Blank 0 (by decide) v
  have Receipt := mountedDenseMACUnframe P b pre [β] B Clear
  simp only [List.length_singleton,Nat.one_mul,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.replicate_one] at Receipt
  obtain ⟨Tag,Stop,Restore,Raw,Count,Frame⟩ := Receipt
  have Dead : M.step out=none := Stop
  obtain ⟨j,J,Seen⟩ := M.runToHalt_of_run s n Dead
  have Run := (ddf_hgcd_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M s out n j Seen
  have Control : out.1=.ready := Tag
  have Out : out=(.ready,out.2) := Prod.ext Control rfl
  refine ⟨j,out.2,J,Run.trans (congrArg (fun z => some (j,z)) Out),?_,?_,?_⟩
  · intro v
    have H := Raw v
    rw [ddfHGCDFirstRightAt₃] at H
    exact H
  · intro v
    have H := Count v
    rw [ddfHGCDFirstRightAt₃] at H
    exact H
  · intro a Safe
    cases E : P.select a with
    | none => exact Frame a E
    | some j =>
      have X := P.exactSelect a j E
      obtain ⟨⟨i,v⟩,rfl⟩ := ddfBRUnframeNumber.symm.surjective j
      change (ddfHGCDFirstRightPorts₃ k).address (seedPort i v)=a at X
      rw [ddfHGCDFirstRightAt₃] at X
      fin_cases i
      · rw [←X]
        have H := Restore v
        rw [ddfHGCDFirstRightAt₃] at H
        exact H
      · exact ((Safe v).1 X.symm).elim
      · exact ((Safe v).2 X.symm).elim

/-- After the bounded paid probe, lend only the real right suffix and
    its two virgin work pairs to the original unframer. -/
def warmDdfFirstResidualLeftHGChildBeta₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  macPaidThen (warmDdfFirstResidualLeftHGChildPositive₃ hk Hk)
    (residentTapeMachine (ddfHGCDFirstRightPorts₃ k) denseMACUnframe)
    (fun q => match q with | .inr .ready => true | _ => false) .copy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The measured positive child cut authenticates its small ruler,
    restores it, and unframes the actual final right coefficient.
    The original packed A and B, including both histories, are retained. -/
private theorem mountedWarmDdfFirstResidualLeftHGChildBetaRawReceipt₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat) (Pos : 0<e)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree)
    (Tiny : e-(e/2+1)=1 ∨ e-(e/2+1)=2)
    (PosChildB : (e-(e/2+1))/2+1<(kept.drop (e/2+1)).length) :
    let rs := denseCoeffs F (e+2)
    let m := e/2+1
    let W := PublicFactorInputCodec.rawWidth p+2
    let K := m*W
    let e' := e-m
    let m' := e'/2+1
    let J := 2*e+2+m'*W
    let C := W*min kept.length (e+2)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (prep cmp t j : Nat) (β : ZMod p) (b out : Fin (tapesR₀ k+1) → Tape Bool),
      β≠0 ∧ (kept.drop m).drop m'=[β] ∧
      prep≤(4*PublicFactorInputCodec.rawWidth p+6)*(e+2)+7 ∧
      0<cmp ∧ cmp≤(C+1)+(C+1) ∧ t≤prep+1+n+cmp ∧ j≤2*(w+2) ∧
      (let T := (t+(3*t+4)+1)+(K+J)+ddfHGChildPositiveClock e'
       (warmDdfFirstResidualLeftHGChildPositive₃ hk Hk).runToHalt T
         (.inl (.inl (.inl (.inl (.inl (.inl .start))))),input)=some (T,(.inr .ready,b)) ∧
       (warmDdfFirstResidualLeftHGChildBeta₃ hk Hk).runToHalt (T+1+j)
         (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start)))))),input)=
         some (T+1+j,(.inr .ready,out))) ∧
      (∀ v, out (ddfBRWorkPair₃ k (18,v))=seedPlace ⟨[],canonicalBits w β.val⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (0,v))=seedPlace ⟨[],[true]⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=
        macPackedTape ⟨(ddfLeftHGPad ((rs.drop m).take m')).reverse++
          (ddfLeftHGPad (rs.take m)).reverse,ddfLeftHGPad ((rs.drop m).drop m')⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (false,v))=
        macPackedTape ⟨(ddfLeftHGPad ((kept.drop m).take m')).reverse++
          (ddfLeftHGPad (kept.take m)).reverse,ddfLeftHGPad [β]⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (16,v))=prepackedWordTape (List.replicate e' true) [] v) ∧
      (∀ v, out (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
      (∀ a, (∀ v, a≠ddfBRWorkPair₃ k (18,v) ∧ a≠ddfBRWorkPair₃ k (0,v)) → out a=b a) ∧
      (∀ a : Fin (tapes₃ k),
        let t := (ddfR0Core₃ k).address a
        warmDdfC0WorkDisposable₃ k t=false →
        (ddfLeftHGCutPorts₃ k).select t.castSucc=none →
        (ddfHGChildMarkPorts₃ k).select t.castSucc=none →
        (ddfHGChildCutPorts₃ k).select t.castSucc=none →
        (∀ v, t.castSucc≠ddfBRWorkPair₃ k (18,v) ∧ t.castSucc≠ddfBRWorkPair₃ k (0,v)) →
        out t.castSucc=old a) ∧
      DdfHGNativeBlankExcept₃ k out (fun i => i=16 ∨ i=18 ∨ i=0) ∧
      ∃ pre : List PackedCell,
        (∀ v, b (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨pre,ddfLeftHGPad [β]⟩ v) ∧
        (∀ (i : Fin 21), i≠16 → ∀ v, b (ddfBRWorkPair₃ k (i,v))=Tape.mk₁ []) ∧
        (residentTapeMachine (ddfHGCDFirstRightPorts₃ k) denseMACUnframe).runToHalt j
          (.copy,b)=some (j,(.ready,out)) := by
  intro rs m W K e' m' J C input w
  have Child : 0<e-(e/2+1) := by rcases Tiny with E | E <;> omega
  have M' : m'=e' := by
    rcases (show e'=1 ∨ e'=2 from Tiny) with E | E <;> simp [m',E]
  have Span : m+e'=e := by
    have H : m≤e := by dsimp [m]; omega
    change m+(e-m)=e
    omega
  have More : m'<(kept.drop m).length := PosChildB
  rw [List.length_drop] at More
  have LT : m+m'<kept.length := by omega
  have PosB : e/2+1<kept.length := by change m<kept.length; omega
  have Upper : kept.length≤e+1 := by
    have H := Less
    rw [PublicFactorInputCodec.ofDense_degree kept Can,Degree] at H
    omega
  have Len : (m+m')+1=kept.length := by omega
  let β := kept[m+m']'LT
  have Single : (kept.drop m).drop m'=[β] := by
    rw [List.drop_drop,List.drop_eq_getElem_cons LT,List.drop_eq_nil_of_le Len.ge]
  have NZ : β≠0 := by
    rcases Can with Empty | ⟨_,H⟩
    · omega
    · have E : kept.length-1=m+m' := by omega
      rw [E,List.getElem?_eq_getElem LT] at H
      exact H
  obtain ⟨prep,cmp,t,b,Prep,PosCmp,Cmp,T,Seen,A,B,Work16,Parent,Blank,Frame,Virgin⟩ :=
    mountedWarmDdfFirstResidualLeftHGChildWithWork₃ hk Hk e Pos F Monic Degree s Ftail Width
      Work0 n old kept Trace Can Read Count Less PosB Child
  let pre := (ddfLeftHGPad ((kept.drop m).take m')).reverse++(ddfLeftHGPad (kept.take m)).reverse
  have RB (v : Bool) : b (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨pre,ddfLeftHGPad [β]⟩ v := by
    have H := B v
    change b (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨pre,ddfLeftHGPad ((kept.drop m).drop m')⟩ v at H
    rw [Single] at H
    exact H
  have Positive := ddfLeftHGCut_positiveB₃ b pre [β] (by simp) RB
  have Gate := ddfHGChildPositiveHalt₃ (warmDdfFirstResidualLeftHGChild₃ hk Hk)
    (fun q => match q with | .inr (.inr (.inr .cut)) => true | _ => false)
    Tiny Seen rfl Positive Work16
  obtain ⟨j,out,Cap,Unframe,Raw,Marks,Keep⟩ := ddfHGChildPositiveCapture₃ b pre β RB Blank
  have Whole := ddfHGPaidThen_halt₃ (warmDdfFirstResidualLeftHGChildPositive₃ hk Hk)
    (residentTapeMachine (ddfHGCDFirstRightPorts₃ k) denseMACUnframe)
    (fun q => match q with | .inr .ready => true | _ => false) .copy Gate rfl Unframe
  have HighOff (a : Fin (tapesR₀ k+1)) (H : engineSpan k≤a.val) (i : Fin 21) (v : Bool) :
      a≠ddfBRWorkPair₃ k (i,v) := by
    intro E
    have P := ddfBRWorkPair_low₃ k (i,v)
    rw [←E] at P
    exact (not_lt_of_ge H) P
  have WorkOff (i : Fin 21) (H : (16 : Fin 21)≠i) (v u : Bool) :
      ddfBRWorkPair₃ k (16,v)≠ddfBRWorkPair₃ k (i,u) := by
    intro E
    exact H (congrArg (fun x : Fin 21 × Bool => x.1) (ddfBRWorkPair_inj₃ k E))
  refine ⟨prep,cmp,t,j,β,b,out,NZ,Single,Prep,PosCmp,Cmp,T,Cap,⟨Gate,Whole⟩,
    Raw,Marks,?_,?_,?_,?_,Keep,?_,?_,⟨pre,RB,Blank,Unframe⟩⟩
  · intro v
    have H := HighOff _ (ddfBRSourcePair_high₃ k (true,v))
    exact (Keep _ (fun u => ⟨H 18 u,H 0 u⟩)).trans (A v)
  · intro v
    have H := HighOff _ (ddfBRSourcePair_high₃ k (false,v))
    exact (Keep _ (fun u => ⟨H 18 u,H 0 u⟩)).trans (RB v)
  · intro v
    exact (Keep _ (fun u => ⟨WorkOff 18 (by decide) v u,WorkOff 0 (by decide) v u⟩)).trans (Work16 v)
  · intro v
    have H := HighOff _ (ddfHGChildMarkParentHigh₃ k v)
    exact (Keep _ (fun u => ⟨H 18 u,H 0 u⟩)).trans (Parent v)
  · intro a d Safe O₁ O₂ O₃ Off
    exact (Keep d.castSucc Off).trans (Frame a Safe O₁ O₂ O₃)
  · intro i Away
    apply Eq.trans (Keep _ (fun v => ⟨Away 18 v (Or.inr (Or.inl rfl)),
      Away 0 v (Or.inr (Or.inr rfl))⟩))
    exact Virgin i (fun j v J => Away j v (Or.inl J))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The measured positive child cut authenticates its small ruler,
    restores it, and unframes the actual final right coefficient.
    The original packed A and B, including both histories, are retained. -/
theorem mountedWarmDdfFirstResidualLeftHGChildBetaWithWork₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat) (Pos : 0<e)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree)
    (Tiny : e-(e/2+1)=1 ∨ e-(e/2+1)=2)
    (PosChildB : (e-(e/2+1))/2+1<(kept.drop (e/2+1)).length) :
    let rs := denseCoeffs F (e+2)
    let m := e/2+1
    let W := PublicFactorInputCodec.rawWidth p+2
    let K := m*W
    let e' := e-m
    let m' := e'/2+1
    let J := 2*e+2+m'*W
    let C := W*min kept.length (e+2)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (prep cmp t j : Nat) (β : ZMod p) (b out : Fin (tapesR₀ k+1) → Tape Bool),
      β≠0 ∧ (kept.drop m).drop m'=[β] ∧
      prep≤(4*PublicFactorInputCodec.rawWidth p+6)*(e+2)+7 ∧
      0<cmp ∧ cmp≤(C+1)+(C+1) ∧ t≤prep+1+n+cmp ∧ j≤2*(w+2) ∧
      (let T := (t+(3*t+4)+1)+(K+J)+ddfHGChildPositiveClock e'
       (warmDdfFirstResidualLeftHGChildPositive₃ hk Hk).runToHalt T
         (.inl (.inl (.inl (.inl (.inl (.inl .start))))),input)=some (T,(.inr .ready,b)) ∧
       (warmDdfFirstResidualLeftHGChildBeta₃ hk Hk).runToHalt (T+1+j)
         (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start)))))),input)=
         some (T+1+j,(.inr .ready,out))) ∧
      (∀ v, out (ddfBRWorkPair₃ k (18,v))=seedPlace ⟨[],canonicalBits w β.val⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (0,v))=seedPlace ⟨[],[true]⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=
        macPackedTape ⟨(ddfLeftHGPad ((rs.drop m).take m')).reverse++
          (ddfLeftHGPad (rs.take m)).reverse,ddfLeftHGPad ((rs.drop m).drop m')⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (false,v))=
        macPackedTape ⟨(ddfLeftHGPad ((kept.drop m).take m')).reverse++
          (ddfLeftHGPad (kept.take m)).reverse,ddfLeftHGPad [β]⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (16,v))=prepackedWordTape (List.replicate e' true) [] v) ∧
      (∀ v, out (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
      (∀ a, (∀ v, a≠ddfBRWorkPair₃ k (18,v) ∧ a≠ddfBRWorkPair₃ k (0,v)) → out a=b a) ∧
      (∀ a : Fin (tapes₃ k),
        let t := (ddfR0Core₃ k).address a
        warmDdfC0WorkDisposable₃ k t=false →
        (ddfLeftHGCutPorts₃ k).select t.castSucc=none →
        (ddfHGChildMarkPorts₃ k).select t.castSucc=none →
        (ddfHGChildCutPorts₃ k).select t.castSucc=none →
        (∀ v, t.castSucc≠ddfBRWorkPair₃ k (18,v) ∧ t.castSucc≠ddfBRWorkPair₃ k (0,v)) →
        out t.castSucc=old a) ∧
      DdfHGNativeBlankExcept₃ k out (fun i => i=16 ∨ i=18 ∨ i=0) := by
  intro rs m W K e' m' J C input w
  obtain ⟨prep,cmp,t,j,β,b,out,NZ,Single,Prep,PosCmp,Cmp,T,Cap,Gate,Raw,Marks,
    A,B,Work16,Parent,Keep,Park,Virgin,_⟩ :=
    mountedWarmDdfFirstResidualLeftHGChildBetaRawReceipt₃ hk Hk e Pos F Monic Degree s Ftail Width
      Work0 n old kept Trace Can Read Count Less Tiny PosChildB
  exact ⟨prep,cmp,t,j,β,b,out,NZ,Single,Prep,PosCmp,Cmp,T,Cap,Gate,Raw,Marks,
    A,B,Work16,Parent,Keep,Park,Virgin⟩

/-- The legacy readback from the same stronger physical witness. -/
theorem mountedWarmDdfFirstResidualLeftHGChildBeta₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat) (Pos : 0<e)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree)
    (Tiny : e-(e/2+1)=1 ∨ e-(e/2+1)=2)
    (PosChildB : (e-(e/2+1))/2+1<(kept.drop (e/2+1)).length) :
    let rs := denseCoeffs F (e+2)
    let m := e/2+1
    let W := PublicFactorInputCodec.rawWidth p+2
    let K := m*W
    let e' := e-m
    let m' := e'/2+1
    let J := 2*e+2+m'*W
    let C := W*min kept.length (e+2)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (prep cmp t j : Nat) (β : ZMod p) (b out : Fin (tapesR₀ k+1) → Tape Bool),
      β≠0 ∧ (kept.drop m).drop m'=[β] ∧
      prep≤(4*PublicFactorInputCodec.rawWidth p+6)*(e+2)+7 ∧
      0<cmp ∧ cmp≤(C+1)+(C+1) ∧ t≤prep+1+n+cmp ∧ j≤2*(w+2) ∧
      (let T := (t+(3*t+4)+1)+(K+J)+ddfHGChildPositiveClock e'
       (warmDdfFirstResidualLeftHGChildPositive₃ hk Hk).runToHalt T
         (.inl (.inl (.inl (.inl (.inl (.inl .start))))),input)=some (T,(.inr .ready,b)) ∧
       (warmDdfFirstResidualLeftHGChildBeta₃ hk Hk).runToHalt (T+1+j)
         (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start)))))),input)=
         some (T+1+j,(.inr .ready,out))) ∧
      (∀ v, out (ddfBRWorkPair₃ k (18,v))=seedPlace ⟨[],canonicalBits w β.val⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (0,v))=seedPlace ⟨[],[true]⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=
        macPackedTape ⟨(ddfLeftHGPad ((rs.drop m).take m')).reverse++
          (ddfLeftHGPad (rs.take m)).reverse,ddfLeftHGPad ((rs.drop m).drop m')⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (false,v))=
        macPackedTape ⟨(ddfLeftHGPad ((kept.drop m).take m')).reverse++
          (ddfLeftHGPad (kept.take m)).reverse,ddfLeftHGPad [β]⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (16,v))=prepackedWordTape (List.replicate e' true) [] v) ∧
      (∀ v, out (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
      (∀ a, (∀ v, a≠ddfBRWorkPair₃ k (18,v) ∧ a≠ddfBRWorkPair₃ k (0,v)) → out a=b a) ∧
      ∀ a : Fin (tapes₃ k),
        let t := (ddfR0Core₃ k).address a
        warmDdfC0WorkDisposable₃ k t=false →
        (ddfLeftHGCutPorts₃ k).select t.castSucc=none →
        (ddfHGChildMarkPorts₃ k).select t.castSucc=none →
        (ddfHGChildCutPorts₃ k).select t.castSucc=none →
        (∀ v, t.castSucc≠ddfBRWorkPair₃ k (18,v) ∧ t.castSucc≠ddfBRWorkPair₃ k (0,v)) →
        out t.castSucc=old a := by
  dsimp only
  obtain ⟨prep,cmp,t,j,β,b,out,NZ,Single,Prep,PosCmp,Cmp,T,Cap,Run,
    Raw,Marks,A,B,Work16,Parent,Keep,Frame,_⟩ :=
    mountedWarmDdfFirstResidualLeftHGChildBetaWithWork₃ hk Hk e Pos F Monic Degree s Ftail Width
      Work0 n old kept Trace Can Read Count Less Tiny PosChildB
  exact ⟨prep,cmp,t,j,β,b,out,NZ,Single,Prep,PosCmp,Cmp,T,Cap,Run,
    Raw,Marks,A,B,Work16,Parent,Keep,Frame⟩

/-- Return only across the counted child interval. -/
inductive DdfHGChildRestorePhase
  | seek | back | ready
  deriving DecidableEq, Fintype

private def ddfHGChildRestoreRow (h : Fin 6 → Bool) (d : Dir) (mark : Bool)
    (j : Fin 6) : Bool × Option Dir :=
  (h j,if (ddfBRUnframeNumber j).1=2 then (if mark then some d else none) else some d)

private def ddfHGChildRestoreCore : FixedBitMultitape DdfHGChildRestorePhase 6 where
  controlFinite := inferInstance
  transition q h :=
    let a := ddfLeftHGRead h 0
    let b := ddfLeftHGRead h 1
    let c := ddfLeftHGRead h 2
    let row := ddfHGChildRestoreRow h
    match q with
    | .seek => if ddfLeftHGIsData a && ddfLeftHGIsData b && c.isNone then
        some (.back,row .left true) else none
    | .back =>
      if ddfLeftHGIsData a && ddfLeftHGIsData b then some (.back,row .left false)
      else if ddfLeftHGIsSep a && ddfLeftHGIsSep b then
        match ddfLeftHGMark c with
        | some true => some (.back,row .left true)
        | some false => some (.ready,row .right true)
        | none => none
      else none
    | .ready => none

private abbrev ddfHGChildRestoreCfg := FixedBitMultitape.Config DdfHGChildRestorePhase 6

private def ddfHGChildRestoreImg (q : DdfHGChildRestorePhase) (a b c : Bool → Tape Bool) :
    ddfHGChildRestoreCfg :=
  (q,fun j => (![a,b,c] : Fin 3 → Bool → Tape Bool) (ddfBRUnframeNumber j).1
    (ddfBRUnframeNumber j).2)

private def ddfHGChildRestoreLeft (w : PackedHead) (v : Bool) : Tape Bool :=
  (macPackedTape w v).move .left

private def ddfHGChildRestoreBack (ap ar bp br : List PackedCell) (n d : Nat) :
    ddfHGChildRestoreCfg :=
  ddfHGChildRestoreImg .back (ddfHGChildRestoreLeft ⟨ap,ar⟩)
    (ddfHGChildRestoreLeft ⟨bp,br⟩)
    (ddfHGChildRestoreLeft ⟨ddfLeftHGMarks n,ddfLeftHGMarks d⟩)

private theorem ddfHGChildRestoreRead (q : DdfHGChildRestorePhase) (a b c : Bool → Tape Bool)
    (i : Fin 3) :
    ddfLeftHGRead (fun j => ((ddfHGChildRestoreImg q a b c).2 j).head) i =
      macPackedRead (fun v => ((![a,b,c] : Fin 3 → Bool → Tape Bool) i v).head) := by
  simp only [ddfHGChildRestoreImg,ddfLeftHGRead,ddfLeftHGNumber]

private theorem ddfHGChildRestoreReadBack (ap ar bp br : List PackedCell) (n d : Nat) :
    let h := fun j => ((ddfHGChildRestoreBack ap ar bp br n d).2 j).head
    ddfLeftHGRead h 0=ap.head? ∧ ddfLeftHGRead h 1=bp.head? ∧
      ddfLeftHGMark (ddfLeftHGRead h 2)=some (decide (0<n)) := by
  dsimp only [ddfHGChildRestoreBack]
  refine ⟨?_,?_,?_⟩
  · rw [ddfHGChildRestoreRead]
    exact (ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedReadLeft) ⟨ap,ar⟩
  · rw [ddfHGChildRestoreRead]
    exact (ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedReadLeft) ⟨bp,br⟩
  · rw [ddfHGChildRestoreRead]
    change ddfLeftHGMark (macPackedRead (fun v =>
      ((macPackedTape ⟨ddfLeftHGMarks n,ddfLeftHGMarks d⟩ v).move .left).head))=_
    rw [(ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedReadLeft)]
    exact ddfLeftHGMark_read n

private theorem ddfHGChildRestoreDrive (q q' : DdfHGChildRestorePhase)
    (a b c a' b' c' : Bool → Tape Bool) (d : Dir) (mark : Bool)
    (T : let h := fun j => ((ddfHGChildRestoreImg q a b c).2 j).head
      ddfHGChildRestoreCore.transition q h=some (q',ddfHGChildRestoreRow h d mark))
    (A : ∀ v, (a v).move d=a' v) (B : ∀ v, (b v).move d=b' v)
    (C : ∀ v, (if mark then (c v).move d else c v)=c' v) :
    ddfHGChildRestoreCore.step (ddfHGChildRestoreImg q a b c)=
      some (ddfHGChildRestoreImg q' a' b' c') := by
  change (ddfHGChildRestoreCore.transition q (fun j => ((ddfHGChildRestoreImg q a b c).2 j).head)).map
    (fun (t,row) => (t,fun j => warmResetApply (row j) ((ddfHGChildRestoreImg q a b c).2 j)))=_
  rw [T,Option.map_some]
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  obtain ⟨⟨i,v⟩,rfl⟩ := ddfBRUnframeNumber.symm.surjective j
  simp only [ddfHGChildRestoreRow,ddfHGChildRestoreImg,Equiv.apply_symm_apply,warmResetApply,Tape.write_self]
  fin_cases i
  · exact A v
  · exact B v
  · cases mark
    · exact C v
    · exact C v

private theorem ddfHGChildRestoreLeftCons (a : PackedCell) (l r : List PackedCell) (v : Bool) :
    (ddfHGChildRestoreLeft ⟨a::l,r⟩ v).move .left=
      ddfHGChildRestoreLeft ⟨l,a::r⟩ v :=
  congrArg (fun t : Tape Bool => t.move .left) ((ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedLeft) l r a v)

private theorem ddfHGChildRestoreLeftMark (n d : Nat) (v : Bool) :
    (ddfHGChildRestoreLeft ⟨ddfLeftHGMarks (n+1),ddfLeftHGMarks d⟩ v).move .left=
      ddfHGChildRestoreLeft ⟨ddfLeftHGMarks n,ddfLeftHGMarks (d+1)⟩ v := by
  simpa only [ddfLeftHGMarks,List.replicate_succ] using
    ddfHGChildRestoreLeftCons (.data true) (ddfLeftHGMarks n) (ddfLeftHGMarks d) v

private theorem ddfHGChildRestoreData (a b : Bool) (ap ar bp br : List PackedCell) (n d : Nat) :
    ddfHGChildRestoreCore.step (ddfHGChildRestoreBack (.data a::ap) ar (.data b::bp) br n d)=
      some (ddfHGChildRestoreBack ap (.data a::ar) bp (.data b::br) n d) := by
  obtain ⟨A,B,_⟩ := ddfHGChildRestoreReadBack (.data a::ap) ar (.data b::bp) br n d
  change ddfHGChildRestoreCore.step (ddfHGChildRestoreImg _ _ _ _)=
    some (ddfHGChildRestoreImg _ _ _ _)
  refine ddfHGChildRestoreDrive _ _ _ _ _ _ _ _ .left false ?_
    (ddfHGChildRestoreLeftCons (.data a) ap ar) (ddfHGChildRestoreLeftCons (.data b) bp br) (fun _ => rfl)
  let h := fun j => ((ddfHGChildRestoreBack (.data a::ap) ar (.data b::bp) br n d).2 j).head
  change ddfHGChildRestoreCore.transition .back h=some (.back,ddfHGChildRestoreRow h .left false)
  change ddfLeftHGRead h 0=some (.data a) at A
  change ddfLeftHGRead h 1=some (.data b) at B
  simp [ddfHGChildRestoreCore,A,B,ddfLeftHGIsData]

private theorem ddfHGChildRestoreSep (ap ar bp br : List PackedCell) (n d : Nat) :
    ddfHGChildRestoreCore.step (ddfHGChildRestoreBack (.sep::ap) ar (.sep::bp) br (n+1) d)=
      some (ddfHGChildRestoreBack ap (.sep::ar) bp (.sep::br) n (d+1)) := by
  obtain ⟨A,B,C⟩ := ddfHGChildRestoreReadBack (.sep::ap) ar (.sep::bp) br (n+1) d
  change ddfHGChildRestoreCore.step (ddfHGChildRestoreImg _ _ _ _)=
    some (ddfHGChildRestoreImg _ _ _ _)
  refine ddfHGChildRestoreDrive _ _ _ _ _ _ _ _ .left true ?_
    (ddfHGChildRestoreLeftCons .sep ap ar) (ddfHGChildRestoreLeftCons .sep bp br)
    (ddfHGChildRestoreLeftMark n d)
  let h := fun j => ((ddfHGChildRestoreBack (.sep::ap) ar (.sep::bp) br (n+1) d).2 j).head
  change ddfHGChildRestoreCore.transition .back h=some (.back,ddfHGChildRestoreRow h .left true)
  change ddfLeftHGRead h 0=some .sep at A
  change ddfLeftHGRead h 1=some .sep at B
  change ddfLeftHGMark (ddfLeftHGRead h 2)=some (decide (0<n+1)) at C
  simp [ddfHGChildRestoreCore,A,B,C,ddfLeftHGIsData,ddfLeftHGIsSep]

private def ddfHGChildRestoreSepBit (a : PackedCell) : Bool :=
  ddfLeftHGIsSep (some a)

private theorem ddfHGChildRestorePadShape {p : Nat} [Fact p.Prime] (xs : List (ZMod p)) :
    (ddfLeftHGPad xs).map ddfHGChildRestoreSepBit=
      (List.replicate xs.length (List.replicate (PublicFactorInputCodec.rawWidth p+1) false++
        [true])).flatten := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [ddfLeftHGPad_cons,List.map_append,ih]
    simp only [packet,List.map_append,List.map_map,Function.comp_def,
      ddfHGChildRestoreSepBit,ddfLeftHGIsSep,List.map_const',ddfLeftHGWord_length,List.map_cons,
      List.map_nil,List.length_cons,List.replicate_succ,List.flatten_cons,List.append_assoc]

private theorem ddfHGChildRestoreMarksCount (w n : Nat) :
    (List.replicate n (List.replicate w false++[true])).flatten.count true=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [List.replicate_succ,List.count_replicate,ih]

private theorem ddfHGChildRestoreCells (xs ys ap ar bp br : List PackedCell) (d : Nat)
    (Same : xs.map ddfHGChildRestoreSepBit=ys.map ddfHGChildRestoreSepBit) :
    let n := (xs.map ddfHGChildRestoreSepBit).count true
    warmSweepLive ddfHGChildRestoreCore xs.length
      (ddfHGChildRestoreBack (xs++ap) ar (ys++bp) br n d)
      (ddfHGChildRestoreBack ap (xs.reverse++ar) bp (ys.reverse++br) 0 (n+d)) := by
  induction xs generalizing ys ar br d with
  | nil =>
    cases ys with
    | nil =>
      have H : warmSweepLive ddfHGChildRestoreCore 0
          (ddfHGChildRestoreBack ap ar bp br 0 d) (ddfHGChildRestoreBack ap ar bp br 0 d) :=
        ⟨rfl,fun _ I => (Nat.not_lt_zero _ I).elim⟩
      simpa using H
    | cons y ys => simp at Same
  | cons x xs ih =>
    cases ys with
    | nil => simp at Same
    | cons y ys =>
      have Head : ddfHGChildRestoreSepBit x=ddfHGChildRestoreSepBit y := (List.cons.inj Same).1
      have Tail : xs.map ddfHGChildRestoreSepBit=ys.map ddfHGChildRestoreSepBit := (List.cons.inj Same).2
      cases x with
      | data a =>
        cases y with
        | data b =>
          have Step := ddfHGChildRestoreData a b (xs++ap) ar (ys++bp) br
            ((xs.map ddfHGChildRestoreSepBit).count true) d
          have H := warmSweep_join ddfHGChildRestoreCore (warmSweep_one ddfHGChildRestoreCore Step)
            (ih ys (.data a::ar) (.data b::br) d Tail)
          simpa [ddfHGChildRestoreSepBit,ddfLeftHGIsSep,List.reverse_cons,List.append_assoc,Nat.add_comm] using H
        | sep => cases Head
      | sep =>
        cases y with
        | data b => cases Head
        | sep =>
          have Step := ddfHGChildRestoreSep (xs++ap) ar (ys++bp) br
            ((xs.map ddfHGChildRestoreSepBit).count true) d
          have H := warmSweep_join ddfHGChildRestoreCore (warmSweep_one ddfHGChildRestoreCore Step)
            (ih ys (.sep::ar) (.sep::br) (d+1) Tail)
          simpa [ddfHGChildRestoreSepBit,ddfLeftHGIsSep,List.reverse_cons,List.append_assoc,
            Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H

private theorem ddfHGChildRestoreSeek (a b : PackedHead) (n : Nat)
    (A : ddfLeftHGIsData a.rest.head?=true) (B : ddfLeftHGIsData b.rest.head?=true) :
    ddfHGChildRestoreCore.step (ddfHGChildRestoreImg .seek (macPackedTape a) (macPackedTape b)
      (macPackedTape ⟨ddfLeftHGMarks n,[]⟩))=
      some (ddfHGChildRestoreBack a.past a.rest b.past b.rest n 0) := by
  refine ddfHGChildRestoreDrive _ _ _ _ _ _ _ _ .left true ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  let c : PackedHead := ⟨ddfLeftHGMarks n,[]⟩
  let h := fun j => ((ddfHGChildRestoreImg .seek (macPackedTape a) (macPackedTape b) (macPackedTape c)).2 j).head
  change ddfHGChildRestoreCore.transition .seek h=some (.back,ddfHGChildRestoreRow h .left true)
  have See (i : Fin 3) : ddfLeftHGRead h i=((![a,b,c] : Fin 3 → PackedHead) i).rest.head? := by
    change ddfLeftHGRead (fun j => ((ddfHGChildRestoreImg .seek
      (macPackedTape a) (macPackedTape b) (macPackedTape c)).2 j).head) i=_
    rw [ddfHGChildRestoreRead]
    have Read := (ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macPackedReadRight)
    fin_cases i
    · exact Read a
    · exact Read b
    · exact Read c
  have Ha : ddfLeftHGRead h 0=a.rest.head? := See 0
  have Hb : ddfLeftHGRead h 1=b.rest.head? := See 1
  have Hc : ddfLeftHGRead h 2=none := See 2
  simp [ddfHGChildRestoreCore,Ha,Hb,Hc,A,B]

private theorem ddfHGChildRestoreTurn (ap ar bp br : List PackedCell) (n : Nat) :
    ddfHGChildRestoreCore.step (ddfHGChildRestoreBack (.sep::ap) ar (.sep::bp) br 0 n)=
      some (ddfHGChildRestoreImg .ready (macPackedTape ⟨.sep::ap,ar⟩)
        (macPackedTape ⟨.sep::bp,br⟩) (macPackedTape ⟨[],ddfLeftHGMarks n⟩)) := by
  obtain ⟨A,B,C⟩ := ddfHGChildRestoreReadBack (.sep::ap) ar (.sep::bp) br 0 n
  refine ddfHGChildRestoreDrive _ _ _ _ _ _ _ _ .right true ?_
    (fun v => Tape.move_left_right _) (fun v => Tape.move_left_right _) (fun v => by
      rw [ite_eq_left rfl]
      exact Tape.move_left_right (macPackedTape ⟨[],ddfLeftHGMarks n⟩ v))
  let h := fun j => ((ddfHGChildRestoreBack (.sep::ap) ar (.sep::bp) br 0 n).2 j).head
  change ddfHGChildRestoreCore.transition .back h=some (.ready,ddfHGChildRestoreRow h .right true)
  change ddfLeftHGRead h 0=some .sep at A
  change ddfLeftHGRead h 1=some .sep at B
  change ddfLeftHGMark (ddfLeftHGRead h 2)=some false at C
  simp [ddfHGChildRestoreCore,A,B,C,ddfLeftHGIsData,ddfLeftHGIsSep]

private theorem ddfHGChildRestorePadAppend {p : Nat} (xs ys : List (ZMod p)) :
    ddfLeftHGPad (xs++ys)=ddfLeftHGPad xs++ddfLeftHGPad ys := by
  change PublicFactorInputCodec.paddedCoefficients (xs++ys)=
    PublicFactorInputCodec.paddedCoefficients xs++PublicFactorInputCodec.paddedCoefficients ys
  simp only [PublicFactorInputCodec.paddedCoefficients,framedWords,List.map_append,List.flatMap_append]

private theorem ddfHGChildRestorePastSep {p : Nat} [Fact p.Prime] (xs : List (ZMod p))
    (Pos : xs≠[]) : ∃ ap, (ddfLeftHGPad xs).reverse=.sep::ap := by
  induction xs using List.reverseRecOn with
  | nil => exact (Pos rfl).elim
  | append_singleton ys a _ =>
    refine ⟨((ddfLeftHGWord a).map .data).reverse++(ddfLeftHGPad ys).reverse,?_⟩
    rw [ddfHGChildRestorePadAppend,ddfLeftHGPad_single]
    simp only [packet,List.reverse_append,List.reverse_singleton,List.cons_append,List.nil_append]

private theorem ddfHGChildRestorePadData {p : Nat} [Fact p.Prime] (xs : List (ZMod p)) (Pos : xs≠[]) :
    ddfLeftHGIsData (ddfLeftHGPad xs).head?=true := by
  cases xs with
  | nil => exact (Pos rfl).elim
  | cons a xs =>
    rw [ddfLeftHGPad_cons]
    cases E : ddfLeftHGWord a with
    | nil =>
      have W := ddfLeftHGWord_length a
      rw [E,List.length_nil] at W
      omega
    | cons b bs => rfl

private theorem ddfHGChildRestoreLocal {p : Nat} [Fact p.Prime] (ap bp : List PackedCell)
    (xs ys ax bx : List (ZMod p)) (Len : xs.length=ys.length) (A : ax≠[]) (B : bx≠[]) :
    let n := xs.length
    let W := PublicFactorInputCodec.rawWidth p+2
    let src := ddfHGChildRestoreImg .seek
      (macPackedTape ⟨(ddfLeftHGPad xs).reverse++(.sep::ap),ddfLeftHGPad ax⟩)
      (macPackedTape ⟨(ddfLeftHGPad ys).reverse++(.sep::bp),ddfLeftHGPad bx⟩)
      (macPackedTape ⟨ddfLeftHGMarks n,[]⟩)
    let dst := ddfHGChildRestoreImg .ready
      (macPackedTape ⟨.sep::ap,ddfLeftHGPad (xs++ax)⟩)
      (macPackedTape ⟨.sep::bp,ddfLeftHGPad (ys++bx)⟩)
      (macPackedTape ⟨[],ddfLeftHGMarks n⟩)
    warmSweepLive ddfHGChildRestoreCore (n*W+2) src dst := by
  intro n W src dst
  have Shape : (ddfLeftHGPad xs).reverse.map ddfHGChildRestoreSepBit=
      (ddfLeftHGPad ys).reverse.map ddfHGChildRestoreSepBit := by
    rw [List.map_reverse,List.map_reverse,ddfHGChildRestorePadShape,ddfHGChildRestorePadShape,Len]
  have Count : ((ddfLeftHGPad xs).reverse.map ddfHGChildRestoreSepBit).count true=n := by
    rw [List.map_reverse,List.count_reverse,ddfHGChildRestorePadShape]
    exact ddfHGChildRestoreMarksCount _ _
  have Length : (ddfLeftHGPad xs).reverse.length=n*W := by
    rw [List.length_reverse,Nat.mul_comm]
    exact (ddf_on_origin FactorizationAlgebra.PublicFactorInputCodec
      PrimeFieldFactorization.PublicFactorInputCodec.paddedCoefficients_length) xs
  have Seek := ddfHGChildRestoreSeek
    ⟨(ddfLeftHGPad xs).reverse++(.sep::ap),ddfLeftHGPad ax⟩
    ⟨(ddfLeftHGPad ys).reverse++(.sep::bp),ddfLeftHGPad bx⟩ n
    (ddfHGChildRestorePadData ax A) (ddfHGChildRestorePadData bx B)
  have Turn := ddfHGChildRestoreTurn ap (ddfLeftHGPad xs++ddfLeftHGPad ax)
    bp (ddfLeftHGPad ys++ddfLeftHGPad bx) n
  have Walk := ddfHGChildRestoreCells (ddfLeftHGPad xs).reverse (ddfLeftHGPad ys).reverse
    (.sep::ap) (ddfLeftHGPad ax) (.sep::bp) (ddfLeftHGPad bx) 0 Shape
  simp only [Length,Count,List.reverse_reverse,Nat.add_zero] at Walk
  have H := warmSweep_join ddfHGChildRestoreCore (warmSweep_one ddfHGChildRestoreCore Seek)
    (warmSweep_join ddfHGChildRestoreCore Walk (warmSweep_one ddfHGChildRestoreCore Turn))
  have Time : 1+(n*W+1)=n*W+2 := by omega
  simpa only [src,dst,ddfHGChildRestorePadAppend,Time] using H

private theorem ddfHGChildRestoreMounted₃ {k p : Nat} [Fact p.Prime]
    (b : Fin (tapesR₀ k+1) → Tape Bool) (ap bp : List PackedCell) (xs ys ax bx : List (ZMod p))
    (Len : xs.length=ys.length) (AN : ax≠[]) (BN : bx≠[])
    (A : ∀ v, b (ddfBRSourcePair₃ k (true,v))=
      macPackedTape ⟨(ddfLeftHGPad xs).reverse++(.sep::ap),ddfLeftHGPad ax⟩ v)
    (B : ∀ v, b (ddfBRSourcePair₃ k (false,v))=
      macPackedTape ⟨(ddfLeftHGPad ys).reverse++(.sep::bp),ddfLeftHGPad bx⟩ v)
    (C : ∀ v, b (ddfBRWorkPair₃ k (16,v))=
      prepackedWordTape (List.replicate xs.length true) [] v) :
    let t := xs.length*(PublicFactorInputCodec.rawWidth p+2)+2
    let P := ddfHGChildCutPorts₃ k
    let M := residentTapeMachine P ddfHGChildRestoreCore
    ∃ out : Fin (tapesR₀ k+1) → Tape Bool,
      M.runToHalt t (.seek,b)=some (t,(.ready,out)) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=macPackedTape ⟨.sep::ap,ddfLeftHGPad (xs++ax)⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (false,v))=macPackedTape ⟨.sep::bp,ddfLeftHGPad (ys++bx)⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (16,v))=prepackedWordTape [] (List.replicate xs.length true) v) ∧
      ∀ a, P.select a=none → out a=b a := by
  intro t P M
  let s : FixedBitMultitape.Config DdfHGChildRestorePhase (tapesR₀ k+1) := (.seek,b)
  let a₀ : PackedHead := ⟨(ddfLeftHGPad xs).reverse++(.sep::ap),ddfLeftHGPad ax⟩
  let b₀ : PackedHead := ⟨(ddfLeftHGPad ys).reverse++(.sep::bp),ddfLeftHGPad bx⟩
  let c₀ : PackedHead := ⟨ddfLeftHGMarks xs.length,[]⟩
  let a₁ : PackedHead := ⟨.sep::ap,ddfLeftHGPad (xs++ax)⟩
  let b₁ : PackedHead := ⟨.sep::bp,ddfLeftHGPad (ys++bx)⟩
  let c₁ : PackedHead := ⟨[],ddfLeftHGMarks xs.length⟩
  let src := ddfHGChildRestoreImg .seek (macPackedTape a₀) (macPackedTape b₀) (macPackedTape c₀)
  let dst := ddfHGChildRestoreImg .ready (macPackedTape a₁) (macPackedTape b₁) (macPackedTape c₁)
  have On : residentTapeView P s=src := by
    refine Prod.ext rfl (funext fun j => ?_)
    obtain ⟨⟨i,v⟩,rfl⟩ := ddfBRUnframeNumber.symm.surjective j
    change b ((ddfHGChildCutPorts₃ k).address (seedPort i v))=
      (![macPackedTape a₀,macPackedTape b₀,macPackedTape c₀] : Fin 3 → Bool → Tape Bool)
        (ddfBRUnframeNumber (seedPort i v)).1 (ddfBRUnframeNumber (seedPort i v)).2
    rw [ddfHGChildCutAt₃,ddfLeftHGNumber]
    fin_cases i
    · exact A v
    · exact B v
    · exact (C v).trans (ddfLeftHGMark_tape xs.length 0 v).symm
  have Low : warmSweepLive ddfHGChildRestoreCore t src dst := ddfHGChildRestoreLocal ap bp xs ys ax bx Len AN BN
  have View (i : Nat) : residentTapeView P (M.run i s)=ddfHGChildRestoreCore.run i src :=
    ((residentTapeRun P ddfHGChildRestoreCore s i).1).trans
      (congrArg (ddfHGChildRestoreCore.run i) On)
  let z := M.run t s
  have EQ : residentTapeView P z=dst := (View t).trans Low.1
  have Tag : z.1=.ready := congrArg Prod.fst EQ
  have Stop : M.step z=none := by
    simp only [M,FixedBitMultitape.step,residentTapeMachine,Tag,ddfHGChildRestoreCore,Option.map_none]
  have Live : warmSweepLive M t s (.ready,z.2) := by
    refine ⟨Prod.ext Tag rfl,?_⟩
    intro i I Dead
    have H (u : FixedBitMultitape.Config DdfHGChildRestorePhase (tapesR₀ k+1)) :
        M.step u=none ↔ ddfHGChildRestoreCore.step (residentTapeView P u)=none := by
      rcases u with ⟨q,d⟩
      simp only [M,residentTapeMachine,residentTapeView,FixedBitMultitape.step,Option.map_eq_none_iff]
    have X := (H _).mp Dead
    rw [View] at X
    exact Low.2 i I X
  have Z : z=(.ready,z.2) := Prod.ext Tag rfl
  have Last : M.step (.ready,z.2)=none := by simpa only [←Z] using Stop
  have TapeAt (i : Fin 3) (v : Bool) :
      z.2 (ddfBROwner₃ k (ddfHGChildCutRole i v))=
        (![macPackedTape a₁,macPackedTape b₁,macPackedTape c₁] : Fin 3 → Bool → Tape Bool) i v := by
    have E := congrFun (congrArg Prod.snd EQ) (seedPort i v)
    simpa only [residentTapeView,P,ddfHGChildCutAt₃,dst,ddfHGChildRestoreImg,ddfLeftHGNumber] using E
  exact ⟨z.2,warmSweep_firstHalt M _ _ _ Live Last,fun v => TapeAt 0 v,fun v => TapeAt 1 v,
    fun v => (TapeAt 2 v).trans (ddfLeftHGMark_tape 0 xs.length v),
    (residentTapeRun P ddfHGChildRestoreCore s t).2⟩

private def ddfHGChildRestoreExtend {Q : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (B : FixedBitMultitape DdfHGChildRestorePhase N)
    (admit : Q → Bool) : FixedBitMultitape (Q ⊕ DdfHGChildRestorePhase) N where
  controlFinite := by
    let : Finite Q := A.controlFinite
    infer_instance
  transition q h :=
    let next := fun r => (B.transition r h).map fun (t,row) => (.inr t,row)
    match q with
    | .inl r =>
      match A.transition r h with
      | some (t,row) => some (.inl t,row)
      | none => if admit r then next .seek else none
    | .inr r => next r

private theorem ddfHGChildRestoreJoined {Q : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (B : FixedBitMultitape DdfHGChildRestorePhase N) (admit : Q → Bool)
    {t j : Nat} {s mid : FixedBitMultitape.Config Q N}
    {out : Fin N → Tape Bool} (T : A.runToHalt t s=some (t,mid)) (Cut : admit mid.1=true)
    (J : 0<j) (R : B.runToHalt j (.seek,mid.2)=some (j,(.ready,out))) :
    (ddfHGChildRestoreExtend A B admit).runToHalt (t+j) (.inl s.1,s.2)=some (t+j,(.inr .ready,out)) := by
  let M := ddfHGChildRestoreExtend A B admit
  let left (u : FixedBitMultitape.Config Q N) : FixedBitMultitape.Config (Q ⊕ DdfHGChildRestorePhase) N :=
    (.inl u.1,u.2)
  let right (u : FixedBitMultitape.Config DdfHGChildRestorePhase N) :
      FixedBitMultitape.Config (Q ⊕ DdfHGChildRestorePhase) N := (.inr u.1,u.2)
  have LStep {u v} (H : A.step u=some v) : M.step (left u)=some (left v) := by
    rcases u with ⟨q,b⟩
    cases E : A.transition q (fun j => (b j).head) with
    | none => simp only [FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at H
    | some row =>
      rcases row with ⟨q',row⟩
      simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at H
      rw [←H]
      simp only [M,left,ddfHGChildRestoreExtend,FixedBitMultitape.step,E,Option.map_some]
  have RStep (u : FixedBitMultitape.Config DdfHGChildRestorePhase N) :
      M.step (right u)=(B.step u).map right := by
    rcases u with ⟨q,d⟩
    simp only [M,right,ddfHGChildRestoreExtend,FixedBitMultitape.step,Option.map_map,Function.comp_def]
  obtain ⟨LAt,LStop,LLive⟩ := A.runToHalt_spec _ _ _ _ T
  have Prefix := ddfHGLiftLive₃ A M left (fun E => LStep E) ⟨LAt,LLive⟩
  let start : FixedBitMultitape.Config DdfHGChildRestorePhase N := (.seek,mid.2)
  obtain ⟨RAt,RStop,RLive⟩ := B.runToHalt_spec start j j (.ready,out) R
  obtain ⟨v,First⟩ : ∃ v, B.step start=some v := by
    cases E : B.step start with
    | none => exact (RLive 0 J E).elim
    | some v => exact ⟨v,rfl⟩
  have Before : A.transition mid.1 (fun i => (mid.2 i).head)=none := Option.map_eq_none_iff.mp LStop
  have GateMap : M.step (left mid)=(B.step start).map right := by
    simp only [M,left,right,start,ddfHGChildRestoreExtend,FixedBitMultitape.step,Before,Cut,ite_true,
      Option.map_map,Function.comp_def]
  have Gate : M.step (left mid)=some (right v) := by rw [GateMap,First,Option.map_some]
  have After (i : Nat) : B.run i v=B.run (i+1) start := by
    simp only [FixedBitMultitape.run,FixedBitMultitape.advance,First,Option.getD_some]
  have Tail : warmSweepLive B (j-1) v (.ready,out) := by
    refine ⟨?_,?_⟩
    · rw [After,show j-1+1=j by omega]
      exact RAt
    · intro i I
      rw [After]
      exact RLive _ (by omega)
  have Lift := ddfHGLiftLive₃ B M right (fun {u _v} E => by rw [RStep u,E,Option.map_some]) Tail
  have Suffix := warmSweep_join M (warmSweep_one M Gate) Lift
  simp only [show 1+(j-1)=j by omega] at Suffix
  have Stop : M.step (right (.ready,out))=none := by rw [RStep,RStop,Option.map_none]
  exact warmSweep_firstHalt M _ _ _ (warmSweep_join M Prefix Suffix) Stop

/-- Fuse the old β halt with the first real left row on the original child
    interval. The local six ports never select β or its one-mark loan. -/
def warmDdfFirstResidualLeftHGChildInterval₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  ddfHGChildRestoreExtend (warmDdfFirstResidualLeftHGChildBeta₃ hk Hk)
    (residentTapeMachine (ddfHGChildCutPorts₃ k) ddfHGChildRestoreCore)
    (fun q => match q with | .inr .ready => true | _ => false)

private theorem ddfHGChildRestoreOffWork₃ (k : Nat) (i : Fin 21) (H : i≠16) (v : Bool) :
    (ddfHGChildCutPorts₃ k).select (ddfBRWorkPair₃ k (i,v))=none := by
  apply ddfHGChildRestoreOff₃
  · intro u E
    exact H (congrArg (fun x : Fin 21 × Bool => x.1) (ddfBRWorkPair_inj₃ k E)).symm
  · intro side u E
    have L := ddfBRWorkPair_low₃ k (i,v)
    rw [←E] at L
    exact (not_lt_of_ge (ddfBRSourcePair_high₃ k (side,u))) L

private theorem ddfHGChildRestoreOffParent₃ (k : Nat) (v : Bool) :
    (ddfHGChildCutPorts₃ k).select (ddfLeftHGMarkOwner₃ k v)=none := by
  apply ddfHGChildRestoreOff₃
  · intro u E
    have L := ddfBRWorkPair_low₃ k (16,u)
    rw [E] at L
    exact (not_lt_of_ge (ddfHGChildMarkParentHigh₃ k v)) L
  · intro side u E
    have H := congrArg (fun a : Fin (tapesR₀ k+1) => a.val) E
    cases side
    · change (ddfLeftHGOwner₃ k 1 u).val=(ddfLeftHGOwner₃ k 2 v).val at H
      rw [ddfLeftHGOwner_value₃,ddfLeftHGOwner_value₃] at H
      change 3*engineSpan k+29+(if u then 1 else 0)=3*engineSpan k+20+(if v then 1 else 0) at H
      have L : (if v then 1 else 0 : Nat)≤1 := by cases v <;> decide
      omega
    · change (ddfLeftHGOwner₃ k 0 u).val=(ddfLeftHGOwner₃ k 2 v).val at H
      rw [ddfLeftHGOwner_value₃,ddfLeftHGOwner_value₃] at H
      change 3*engineSpan k+35+(if u then 1 else 0)=3*engineSpan k+20+(if v then 1 else 0) at H
      have L : (if v then 1 else 0 : Nat)≤1 := by cases v <;> decide
      omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- The measured β capture returns the original packed child interval
    via its own ruler, never revisiting the older prefix. -/
theorem mountedWarmDdfFirstResidualLeftHGChildIntervalWithWork₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat) (Pos : 0<e)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree)
    (Tiny : e-(e/2+1)=1 ∨ e-(e/2+1)=2)
    (PosChildB : (e-(e/2+1))/2+1<(kept.drop (e/2+1)).length) :
    let rs := denseCoeffs F (e+2)
    let m := e/2+1
    let W := PublicFactorInputCodec.rawWidth p+2
    let K := m*W
    let e' := e-m
    let m' := e'/2+1
    let J := 2*e+2+m'*W
    let C := W*min kept.length (e+2)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (prep cmp t j : Nat) (β : ZMod p) (captured out : Fin (tapesR₀ k+1) → Tape Bool),
      β≠0 ∧ (kept.drop m).drop m'=[β] ∧
      prep≤(4*PublicFactorInputCodec.rawWidth p+6)*(e+2)+7 ∧
      0<cmp ∧ cmp≤(C+1)+(C+1) ∧ t≤prep+1+n+cmp ∧ j≤2*(w+2) ∧
      (let T := (t+(3*t+4)+1)+(K+J)+ddfHGChildPositiveClock e'+1+j
       (warmDdfFirstResidualLeftHGChildBeta₃ hk Hk).runToHalt T
         (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start)))))),input)=
         some (T,(.inr .ready,captured)) ∧
       (warmDdfFirstResidualLeftHGChildInterval₃ hk Hk).runToHalt (T+(m'*W+2))
         (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))),input)=
         some (T+(m'*W+2),(.inr .ready,out))) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=
        macPackedTape ⟨(ddfLeftHGPad (rs.take m)).reverse,ddfLeftHGPad (rs.drop m)⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (false,v))=
        macPackedTape ⟨(ddfLeftHGPad (kept.take m)).reverse,ddfLeftHGPad (kept.drop m)⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (16,v))=prepackedWordTape [] (List.replicate e' true) v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (18,v))=seedPlace ⟨[],canonicalBits w β.val⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (0,v))=seedPlace ⟨[],[true]⟩ v) ∧
      (∀ v, out (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
      (∀ a, (ddfHGChildCutPorts₃ k).select a=none → out a=captured a) ∧
      (∀ a : Fin (tapes₃ k),
        let t := (ddfR0Core₃ k).address a
        warmDdfC0WorkDisposable₃ k t=false →
        (ddfLeftHGCutPorts₃ k).select t.castSucc=none →
        (ddfHGChildMarkPorts₃ k).select t.castSucc=none →
        (ddfHGChildCutPorts₃ k).select t.castSucc=none →
        (∀ v, t.castSucc≠ddfBRWorkPair₃ k (18,v) ∧ t.castSucc≠ddfBRWorkPair₃ k (0,v)) →
        out t.castSucc=old a) ∧
      DdfHGNativeBlankExcept₃ k out (fun i => i=16 ∨ i=18 ∨ i=0) := by
  intro rs m W K e' m' J C input w
  obtain ⟨prep,cmp,t,j,β,b,captured,NZ,Single,Prep,PosCmp,Cmp,T,Cap,⟨_,Run⟩,
    Beta,Mark,A,B,Work16,Parent,_,Held,Virgin⟩ :=
    mountedWarmDdfFirstResidualLeftHGChildBetaWithWork₃ hk Hk e Pos F Monic Degree s Ftail Width
      Work0 n old kept Trace Can Read Count Less Tiny PosChildB
  have E' : m'=e' := by
    rcases (show e'=1 ∨ e'=2 from Tiny) with E | E <;> simp [m',E]
  have PosM : 0<m := by dsimp [m]; omega
  have Mle : m≤e := by dsimp [m]; omega
  have LenR : rs.length=e+2 := by simp [rs,denseCoeffs]
  have LenA : (rs.drop m).length=e'+2 := by
    rw [List.length_drop,LenR]
    change e+2-m=e-m+2
    omega
  have More : m'<(kept.drop m).length := PosChildB
  have Mkeep : m≤kept.length := by rw [List.length_drop] at More; omega
  have PrefixA : rs.take m≠[] := by
    intro N
    have H := congrArg List.length N
    have E : m≤rs.length := by omega
    rw [List.length_take,Nat.min_eq_left E,List.length_nil] at H
    omega
  have PrefixB : kept.take m≠[] := by
    intro N
    have H := congrArg List.length N
    rw [List.length_take,Nat.min_eq_left Mkeep,List.length_nil] at H
    omega
  obtain ⟨ap,AP⟩ := ddfHGChildRestorePastSep (rs.take m) PrefixA
  obtain ⟨bp,BP⟩ := ddfHGChildRestorePastSep (kept.take m) PrefixB
  let xs := (rs.drop m).take m'
  let ys := (kept.drop m).take m'
  let ax := (rs.drop m).drop m'
  let bx := (kept.drop m).drop m'
  have X : xs.length=m' := by
    change ((rs.drop m).take m').length=m'
    exact List.length_take_of_le (show m'≤(rs.drop m).length by omega)
  have Y : ys.length=m' := by
    change ((kept.drop m).take m').length=m'
    exact List.length_take_of_le More.le
  have Ax : ax≠[] := by
    intro N
    have H := congrArg List.length N
    change ((rs.drop m).drop m').length=0 at H
    rw [List.length_drop,LenA] at H
    omega
  have Bx : bx≠[] := by
    change bx=[β] at Single
    rw [Single]
    exact List.cons_ne_nil β []
  have RA (v : Bool) : captured (ddfBRSourcePair₃ k (true,v))=
      macPackedTape ⟨(ddfLeftHGPad xs).reverse++(.sep::ap),ddfLeftHGPad ax⟩ v := by
    have H := A v
    change captured (ddfBRSourcePair₃ k (true,v))=
      macPackedTape ⟨(ddfLeftHGPad xs).reverse++(ddfLeftHGPad (rs.take m)).reverse,ddfLeftHGPad ax⟩ v at H
    rw [AP] at H
    exact H
  have RB (v : Bool) : captured (ddfBRSourcePair₃ k (false,v))=
      macPackedTape ⟨(ddfLeftHGPad ys).reverse++(.sep::bp),ddfLeftHGPad bx⟩ v := by
    have H := B v
    change captured (ddfBRSourcePair₃ k (false,v))=
      macPackedTape ⟨(ddfLeftHGPad ys).reverse++(ddfLeftHGPad (kept.take m)).reverse,ddfLeftHGPad [β]⟩ v at H
    rw [BP] at H
    change bx=[β] at Single
    rw [Single]
    exact H
  have RC (v : Bool) : captured (ddfBRWorkPair₃ k (16,v))=
      prepackedWordTape (List.replicate xs.length true) [] v := by
    rw [X,E']
    exact Work16 v
  obtain ⟨out,Restore,Aout,Bout,Marks,Keep⟩ :=
    ddfHGChildRestoreMounted₃ captured ap bp xs ys ax bx (X.trans Y.symm) Ax Bx RA RB RC
  have Jpos : 0<xs.length*(PublicFactorInputCodec.rawWidth p+2)+2 := by omega
  have Whole := ddfHGChildRestoreJoined (warmDdfFirstResidualLeftHGChildBeta₃ hk Hk)
    (residentTapeMachine (ddfHGChildCutPorts₃ k) ddfHGChildRestoreCore)
    (fun q => match q with | .inr .ready => true | _ => false) Run rfl Jpos Restore
  have Xjoin : xs++ax=rs.drop m := List.take_append_drop _ _
  have Yjoin : ys++bx=kept.drop m := List.take_append_drop _ _
  refine ⟨prep,cmp,t,j,β,captured,out,NZ,Single,Prep,PosCmp,Cmp,T,Cap,⟨Run,?_⟩,?_,?_,?_,?_,?_,?_,Keep,?_,?_⟩
  · unfold warmDdfFirstResidualLeftHGChildInterval₃
    rw [X] at Whole
    exact Whole
  · intro v
    have H := Aout v
    rw [Xjoin,←AP] at H
    exact H
  · intro v
    have H := Bout v
    rw [Yjoin,←BP] at H
    exact H
  · intro v
    have H := Marks v
    rw [X,E'] at H
    exact H
  · intro v
    exact (Keep _ (ddfHGChildRestoreOffWork₃ k 18 (by decide) v)).trans (Beta v)
  · intro v
    exact (Keep _ (ddfHGChildRestoreOffWork₃ k 0 (by decide) v)).trans (Mark v)
  · intro v
    exact (Keep _ (ddfHGChildRestoreOffParent₃ k v)).trans (Parent v)
  · intro a t Safe CutOff RulerOff ChildOff Off
    exact (Keep t.castSucc ChildOff).trans (Held a Safe CutOff RulerOff ChildOff Off)
  · intro i Away
    let a := (warmDdfC0LoanPorts₃ k).address i
    have L := ddfHGNativeAddressLow₃ k i
    have Off := ddfHGChildRestoreOff₃ k a (fun v E => Away 16 v (Or.inl rfl) E.symm)
      (fun side v E => (not_lt_of_ge (ddfBRSourcePair_high₃ k (side,v))) (E.symm ▸ L))
    exact (Keep a Off).trans (Virgin i Away)

/-- The legacy readback from the same stronger physical witness. -/
theorem mountedWarmDdfFirstResidualLeftHGChildInterval₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat) (Pos : 0<e)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree)
    (Tiny : e-(e/2+1)=1 ∨ e-(e/2+1)=2)
    (PosChildB : (e-(e/2+1))/2+1<(kept.drop (e/2+1)).length) :
    let rs := denseCoeffs F (e+2)
    let m := e/2+1
    let W := PublicFactorInputCodec.rawWidth p+2
    let K := m*W
    let e' := e-m
    let m' := e'/2+1
    let J := 2*e+2+m'*W
    let C := W*min kept.length (e+2)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (prep cmp t j : Nat) (β : ZMod p) (captured out : Fin (tapesR₀ k+1) → Tape Bool),
      β≠0 ∧ (kept.drop m).drop m'=[β] ∧
      prep≤(4*PublicFactorInputCodec.rawWidth p+6)*(e+2)+7 ∧
      0<cmp ∧ cmp≤(C+1)+(C+1) ∧ t≤prep+1+n+cmp ∧ j≤2*(w+2) ∧
      (let T := (t+(3*t+4)+1)+(K+J)+ddfHGChildPositiveClock e'+1+j
       (warmDdfFirstResidualLeftHGChildBeta₃ hk Hk).runToHalt T
         (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start)))))),input)=
         some (T,(.inr .ready,captured)) ∧
       (warmDdfFirstResidualLeftHGChildInterval₃ hk Hk).runToHalt (T+(m'*W+2))
         (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))),input)=
         some (T+(m'*W+2),(.inr .ready,out))) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=
        macPackedTape ⟨(ddfLeftHGPad (rs.take m)).reverse,ddfLeftHGPad (rs.drop m)⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (false,v))=
        macPackedTape ⟨(ddfLeftHGPad (kept.take m)).reverse,ddfLeftHGPad (kept.drop m)⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (16,v))=prepackedWordTape [] (List.replicate e' true) v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (18,v))=seedPlace ⟨[],canonicalBits w β.val⟩ v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (0,v))=seedPlace ⟨[],[true]⟩ v) ∧
      (∀ v, out (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
      ∀ a, (ddfHGChildCutPorts₃ k).select a=none → out a=captured a := by
  dsimp only
  obtain ⟨prep,cmp,t,j,β,captured,out,NZ,Single,Prep,PosCmp,Cmp,T,Cap,Run,
    A,B,Work16,Beta,Mark,Parent,Keep,_,_⟩ :=
    mountedWarmDdfFirstResidualLeftHGChildIntervalWithWork₃ hk Hk e Pos F Monic Degree s
      Ftail Width Work0 n old kept Trace Can Read Count Less Tiny PosChildB
  exact ⟨prep,cmp,t,j,β,captured,out,NZ,Single,Prep,PosCmp,Cmp,T,Cap,Run,
    A,B,Work16,Beta,Mark,Parent,Keep⟩


private def ddfHGWordPorts₃ (k : Nat) (r : Fin 21) : DenseMACFoldPorts (tapesR₀ k+1) :=
  let high := fun i : Fin 12 => (⟨engineSpan k+i.val,by
    have H := i.isLt
    change engineSpan k+i.val<3*engineSpan k+38
    omega⟩ : Fin (tapesR₀ k+1))
  let words := macStaticLanes high (by
    intro i j E
    apply Fin.ext
    have H := congrArg (fun a : Fin (tapesR₀ k+1) => a.val) E
    change engineSpan k+i.val=engineSpan k+j.val at H
    omega)
  ⟨words,⟨fun v => ddfBRWorkPair₃ k (r,v),fun _ _ H =>
    congrArg (fun w : Fin 21 × Bool => w.2) (ddfBRWorkPair_inj₃ k H)⟩,by
    intro v
    apply ddfBRPortOff
    intro j E
    have H := congrArg (fun a : Fin (tapesR₀ k+1) => a.val) E
    have L := ddfBRWorkPair_low₃ k (r,v)
    change engineSpan k+j.val=(ddfBRWorkPair₃ k (r,v)).val at H
    omega⟩

private abbrev ddfHGWordSweep₃ (k : Nat) (r : Fin 21) :=
  (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macCountRewind)
    (ddfHGWordPorts₃ k r)

-- One shared physical embedding serves the two erases and the final rewind.
private theorem ddfHGWordPaid₃ (k : Nat) (r : Fin 21)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (start : FlatBaseWipeLanePhase)
    (xi xo : WordHead) (fuel : Nat) (w : BaseBitPair)
    (On : ∀ v, b (ddfBRWorkPair₃ k (r,v))=prepackedWordTape xi.past xi.rest v)
    (Exec : execute flatBaseWipeLaneTick fuel ⟨start,wordBitMount xi⟩=(⟨.ready,w⟩,[]))
    (View : WordBitView w xo) :
    ∃ j≤fuel, ∃ out,
      (ddfHGWordSweep₃ k r).runToHalt j (start,b)=some (j,(.ready,out)) ∧
      (∀ v, out (ddfBRWorkPair₃ k (r,v))=prepackedWordTape xo.past xo.rest v) ∧
      ∀ a, (∀ v, a≠ddfBRWorkPair₃ k (r,v)) → out a=b a := by
  let Q := ddfHGWordPorts₃ k r
  let M := ddfHGWordSweep₃ k r
  let I := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macCountIndex) Q
  let image := (ddf_on_origin CSLibDenseMACPrefix
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macCountImage) Q b
  have At (s : FlatBaseWipeLane) (v : Bool) :
      (image s).2 (ddfBRWorkPair₃ k (r,v))=toomStandardBitTape (s.pair v) := by
    have E : I (ddfBRWorkPair₃ k (r,v))=some v :=
      (ddf_on_origin CSLibDenseMACPrefix
        PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macCountIndexAt) Q v
    change (match I (ddfBRWorkPair₃ k (r,v)) with
      | none => b (ddfBRWorkPair₃ k (r,v))
      | some u => toomStandardBitTape (s.pair u))=_
    rw [E]
  have Off (s : FlatBaseWipeLane) (a : Fin (tapesR₀ k+1))
      (Away : ∀ v, a≠ddfBRWorkPair₃ k (r,v)) : (image s).2 a=b a := by
    have E : I a=none := by
      change (if a=ddfBRWorkPair₃ k (r,false) then some false else
        if a=ddfBRWorkPair₃ k (r,true) then some true else none)=none
      rw [ite_eq_right (Away false),ite_eq_right (Away true)]
    change (match I a with | none => b a | some u => toomStandardBitTape (s.pair u))=b a
    rw [E]
  have Init : image ⟨start,wordBitMount xi⟩=(start,b) := by
    refine Prod.ext rfl (funext fun a => ?_)
    by_cases E : a=ddfBRWorkPair₃ k (r,false)
    · rw [E,At]
      exact (toomStandardWordTape_eq (wordBitMount_view xi) false).trans
        ((On false).trans (prepackedWordTape_eq _ _ _)).symm
    by_cases E' : a=ddfBRWorkPair₃ k (r,true)
    · rw [E',At]
      exact (toomStandardWordTape_eq (wordBitMount_view xi) true).trans
        ((On true).trans (prepackedWordTape_eq _ _ _)).symm
    exact Off _ a (fun v => by cases v <;> first | exact E | exact E')
  let out := (image ⟨.ready,w⟩).2
  have Run : M.run fuel (start,b)=(.ready,out) := by
    have E := (ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macCountRun) Q b ⟨start,wordBitMount xi⟩ fuel
    change M.run fuel (image ⟨start,wordBitMount xi⟩)=
      image (execute flatBaseWipeLaneTick fuel ⟨start,wordBitMount xi⟩).1 at E
    rw [Init,Exec] at E
    exact E
  obtain ⟨j,J,Hit⟩ := M.runToHalt_of_run (start,b) fuel (by rw [Run]; rfl)
  have Seen := (ddf_on_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M
    (start,b) (M.run fuel (start,b)) fuel j Hit
  rw [Run] at Seen
  refine ⟨j,J,out,Seen,?_,Off _⟩
  intro v
  exact (At _ v).trans ((toomStandardWordTape_eq View v).trans (prepackedWordTape_eq _ _ _).symm)

private theorem ddfHGWordErase₃ (k : Nat) (r : Fin 21) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (bs : List Bool) (On : ∀ v, b (ddfBRWorkPair₃ k (r,v))=prepackedWordTape [] bs v) :
    ∃ j≤2*bs.length+2, ∃ out,
      (ddfHGWordSweep₃ k r).runToHalt j (.gather,b)=some (j,(.ready,out)) ∧
      (∀ v, out (ddfBRWorkPair₃ k (r,v))=Tape.mk₁ []) ∧
      ∀ a, (∀ v, a≠ddfBRWorkPair₃ k (r,v)) → out a=b a := by
  obtain ⟨w,Exec,View⟩ :=
    flatBaseWipeEraseRun (wordBitMount ⟨[],bs⟩) [] bs (wordBitMount_view _)
  have L : eraseCost ([] : List Bool) bs=2*bs.length+2 := by simp [eraseCost]
  rw [L] at Exec
  obtain ⟨j,J,out,Run,Read,Hold⟩ :=
    ddfHGWordPaid₃ k r b .gather ⟨[],bs⟩ ⟨[],[]⟩ _ w On Exec View
  exact ⟨j,J,out,Run,fun v => (Read v).trans (by cases v <;> rfl),Hold⟩

private theorem ddfHGWordRewind₃ (k : Nat) (r : Fin 21) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (bs : List Bool) (On : ∀ v, b (ddfBRWorkPair₃ k (r,v))=prepackedWordTape bs.reverse [] v) :
    ∃ j≤bs.length+2, ∃ out,
      (ddfHGWordSweep₃ k r).runToHalt j (.rewindStart,b)=some (j,(.ready,out)) ∧
      (∀ v, out (ddfBRWorkPair₃ k (r,v))=prepackedWordTape [] bs v) ∧
      ∀ a, (∀ v, a≠ddfBRWorkPair₃ k (r,v)) → out a=b a := by
  obtain ⟨w,Exec,View⟩ :=
    flatBaseWipeRewindRun (wordBitMount ⟨bs.reverse,[]⟩) bs.reverse (wordBitMount_view _)
  rw [List.length_reverse] at Exec
  exact ddfHGWordPaid₃ k r b .rewindStart ⟨bs.reverse,[]⟩ ⟨[],bs⟩ _ w On Exec
    (by simpa only [List.reverse_reverse] using View)

private def ddfHGSquareCopyPorts₃ (k : Nat) (roles : Fin 3 ↪ Fin 21) :
    ResidentTapeLanes 6 (tapesR₀ k+1) :=
  macStaticLanes (fun j => ddfBRWorkPair₃ k (roles (ddfBRUnframeNumber j).1,(ddfBRUnframeNumber j).2))
    (by
      intro i j E
      have P := ddfBRWorkPair_inj₃ k E
      have Hi := roles.injective (congrArg (fun z : Fin 21 × Bool => z.1) P)
      have Hv := congrArg (fun z : Fin 21 × Bool => z.2) P
      exact ddfBRUnframeNumber.injective (Prod.ext Hi Hv))

private theorem ddfHGSquareCopyPortAt₃ (k : Nat) (roles : Fin 3 ↪ Fin 21) (i : Fin 3) (v : Bool) :
    (ddfHGSquareCopyPorts₃ k roles).address (seedPort i v)=ddfBRWorkPair₃ k (roles i,v) := by
  change ddfBRWorkPair₃ k
    (roles (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).1,
      (ddfBRUnframeNumber (ddfBRUnframeNumber.symm (i,v))).2)=_
  rw [Equiv.apply_symm_apply]

private abbrev ddfHGSquareCopy₃ (k : Nat) (roles : Fin 3 ↪ Fin 21) :=
  residentTapeMachine (ddfHGSquareCopyPorts₃ k roles) denseMACUnframe

private def ddfHGSquareBetaRoles : Fin 3 ↪ Fin 21 := ⟨![18,17,10],by decide⟩
private def ddfHGSquareCountRoles : Fin 3 ↪ Fin 21 := ⟨![0,6,10],by decide⟩

private theorem mountedDdfHGSquareCopy₃ (k : Nat) (roles : Fin 3 ↪ Fin 21)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (bits : List Bool)
    (Src : ∀ v, b (ddfBRWorkPair₃ k (roles 0,v))=prepackedWordTape [] bits v)
    (Dst : ∀ i : Fin 3, i≠0 → ∀ v, b (ddfBRWorkPair₃ k (roles i,v))=Tape.mk₁ []) :
    ∃ j≤2*(bits.length+1), ∃ out,
      (ddfHGSquareCopy₃ k roles).runToHalt j (.copy,b)=some (j,(.ready,out)) ∧
      (∀ v, out (ddfBRWorkPair₃ k (roles 1,v))=prepackedWordTape [] bits v) ∧
      ∀ a, (∀ v, a≠ddfBRWorkPair₃ k (roles 1,v)) → out a=b a := by
  let P := ddfHGSquareCopyPorts₃ k roles
  let M := ddfHGSquareCopy₃ k roles
  let fuel := 2*(bits.length+1)
  let z := M.run fuel (.copy,b)
  obtain ⟨Tag,Stop,Back,Copy,Empty,Keep⟩ := mountedDenseMACCopyRawSuffix P b [] bits
    (fun v => by rw [ddfHGSquareCopyPortAt₃]; exact (Src v).trans (prepackedWordTape_eq _ _ _))
    (fun i J v => by rw [ddfHGSquareCopyPortAt₃]; exact Dst i J v)
  obtain ⟨j,J,Seen⟩ := M.runToHalt_of_run (.copy,b) fuel Stop
  have H := (ddf_on_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M (.copy,b) z fuel j Seen
  rw [show z=(.ready,z.2) from Prod.ext Tag rfl] at H
  refine ⟨j,J,z.2,H,?_,?_⟩
  · intro v
    have E := Copy v
    rw [ddfHGSquareCopyPortAt₃] at E
    exact E.trans (prepackedWordTape_eq _ _ _).symm
  · intro a Away
    cases C : P.select a with
    | none => exact Keep a C
    | some j =>
      have E := P.exactSelect a j C
      obtain ⟨⟨i,v⟩,rfl⟩ := ddfBRUnframeNumber.symm.surjective j
      change P.address (seedPort i v)=a at E
      rw [ddfHGSquareCopyPortAt₃] at E
      fin_cases i
      · rw [←E,←ddfHGSquareCopyPortAt₃]
        exact Back v
      · exact (Away v E.symm).elim
      · have U := Empty v
        rw [ddfHGSquareCopyPortAt₃] at U
        rw [←E]
        exact U.trans (Dst 2 (by decide) v).symm


private theorem ddfHGWorkNot₃ (k : Nat) {i j : Fin 21} (H : i≠j) (v u : Bool) :
    ddfBRWorkPair₃ k (i,v)≠ddfBRWorkPair₃ k (j,u) :=
  fun E => H (congrArg (fun q : Fin 21 × Bool => q.1) (ddfBRWorkPair_inj₃ k E))

private def ddfHGSquareRaw₃ (k : Nat) :=
  let C := macPaidThen (ddfHGSquareCopy₃ k ddfHGSquareBetaRoles)
    (ddfHGSquareCopy₃ k ddfHGSquareCountRoles)
    (fun q => match q with | .ready => true | _ => false) .copy
  let E := macPaidThen C (ddfHGWordSweep₃ k 0)
    (fun q => match q with | .inr .ready => true | _ => false) .gather
  macPaidThen E (ddfHGWordSweep₃ k 16)
    (fun q => match q with | .inr .ready => true | _ => false) .gather

private theorem mountedDdfHGSquareRaw₃ (k : Nat) (hk : 0<k)
    (b : Fin (tapesR₀ k+1) → Tape Bool) (bits : List Bool) (e' : Nat)
    (Beta : ∀ v, b (ddfBRWorkPair₃ k (18,v))=prepackedWordTape [] bits v)
    (Mark : ∀ v, b (ddfBRWorkPair₃ k (0,v))=prepackedWordTape [] [true] v)
    (Ruler : ∀ v, b (ddfBRWorkPair₃ k (16,v))=prepackedWordTape [] (List.replicate e' true) v)
    (Virgin : DdfHGNativeBlankExcept₃ k b (fun i => i=16 ∨ i=18 ∨ i=0)) :
    ∃ j≤2*(bits.length+1)+4+4+(2*e'+2)+3, ∃ out,
      (ddfHGSquareRaw₃ k).runToHalt j (.inl (.inl (.inl .copy)),b)=some (j,(.inr .ready,out)) ∧
      (∀ i, out ((warmDdfC0LoanPorts₃ k).address i)=
        (residentDenseLoadReadyAt k hk
          (denseFieldPayload bits bits [] [] [] [true] [] [] [])).2 i.succ.succ) ∧
      ∀ a, engineSpan k≤a.val → out a=b a := by
  have Blank (i : Fin 21) (H : i≠16 ∧ i≠18 ∧ i≠0) (v : Bool) :
      b (ddfBRWorkPair₃ k (i,v))=Tape.mk₁ [] := by
    refine Virgin ((residentDenseNumber k).symm (.inl (.inl i,v))) ?_
    intro j u J
    rcases J with rfl | rfl | rfl
    · exact ddfHGWorkNot₃ k H.1 v u
    · exact ddfHGWorkNot₃ k H.2.1 v u
    · exact ddfHGWorkNot₃ k H.2.2 v u
  obtain ⟨j₁,J₁,b₁,C₁,Raw₁,Hold₁⟩ :=
    mountedDdfHGSquareCopy₃ k ddfHGSquareBetaRoles b bits Beta (by
      intro i H v
      fin_cases i
      · exact (H rfl).elim
      · exact Blank 17 (by decide) v
      · exact Blank 10 (by decide) v)
  obtain ⟨j₂,J₂,b₂,C₂,Raw₂,Hold₂⟩ :=
    mountedDdfHGSquareCopy₃ k ddfHGSquareCountRoles b₁ [true]
      (fun v => (Hold₁ _ (ddfHGWorkNot₃ k (i:=0) (j:=17) (by decide) v)).trans (Mark v)) (by
        intro i H v
        fin_cases i
        · exact (H rfl).elim
        · exact (Hold₁ _ (ddfHGWorkNot₃ k (i:=6) (j:=17) (by decide) v)).trans
            (Blank 6 (by decide) v)
        · exact (Hold₁ _ (ddfHGWorkNot₃ k (i:=10) (j:=17) (by decide) v)).trans
            (Blank 10 (by decide) v))
  obtain ⟨j₃,J₃,b₃,C₃,Clear₃,Hold₃⟩ :=
    ddfHGWordErase₃ k 0 b₂ [true] (fun v =>
      (Hold₂ _ (ddfHGWorkNot₃ k (i:=0) (j:=6) (by decide) v)).trans
        ((Hold₁ _ (ddfHGWorkNot₃ k (i:=0) (j:=17) (by decide) v)).trans (Mark v)))
  obtain ⟨j₄,J₄,out,C₄,Clear₄,Hold₄⟩ :=
    ddfHGWordErase₃ k 16 b₃ (List.replicate e' true) (fun v =>
      (Hold₃ _ (ddfHGWorkNot₃ k (i:=16) (j:=0) (by decide) v)).trans
        ((Hold₂ _ (ddfHGWorkNot₃ k (i:=16) (j:=6) (by decide) v)).trans
          ((Hold₁ _ (ddfHGWorkNot₃ k (i:=16) (j:=17) (by decide) v)).trans (Ruler v))))
  have Low (r : Fin 21) (v : Bool)
      (A : r≠6) (B : r≠0) (C : r≠16) :
      out (ddfBRWorkPair₃ k (r,v))=b₁ (ddfBRWorkPair₃ k (r,v)) :=
    (Hold₄ _ (ddfHGWorkNot₃ k C v)).trans
      ((Hold₃ _ (ddfHGWorkNot₃ k B v)).trans (Hold₂ _ (ddfHGWorkNot₃ k A v)))
  have X (v : Bool) : out (ddfBRWorkPair₃ k (17,v))=seedPlace ⟨[],bits⟩ v :=
    (Low 17 v (by decide) (by decide) (by decide)).trans
      ((Raw₁ v).trans (prepackedWordTape_eq _ _ _))
  have Y (v : Bool) : out (ddfBRWorkPair₃ k (18,v))=seedPlace ⟨[],bits⟩ v :=
    (Low 18 v (by decide) (by decide) (by decide)).trans
      ((Hold₁ _ (ddfHGWorkNot₃ k (i:=18) (j:=17) (by decide) v)).trans
        ((Beta v).trans (prepackedWordTape_eq _ _ _)))
  have Count (v : Bool) : out (ddfBRWorkPair₃ k (6,v))=seedPlace ⟨[],List.replicate 1 true⟩ v :=
    (Hold₄ _ (ddfHGWorkNot₃ k (i:=6) (j:=16) (by decide) v)).trans
      ((Hold₃ _ (ddfHGWorkNot₃ k (i:=6) (j:=0) (by decide) v)).trans
        ((Raw₂ v).trans (prepackedWordTape_eq _ _ _)))
  have Core : ∀ i, out ((warmDdfC0LoanPorts₃ k).address i)=
        (residentDenseLoadReadyAt k hk
          (denseFieldPayload bits bits [] [] [] [true] [] [] [])).2 i.succ.succ := by
    apply ddfHGRaw_fieldImage₃ k hk out bits bits 1 X Count Y
    intro i Ex
    let a := (warmDdfC0LoanPorts₃ k).address i
    have Non (r : Fin 21) (v : Bool) (H : r=6 ∨ r=17 ∨ r=18) :
        a≠ddfBRWorkPair₃ k (r,v) := by
      intro E
      have A := (warmDdfC0LoanPorts₃ k).selected i
      change (warmDdfC0LoanPorts₃ k).address i= (warmDdfC0LoanPorts₃ k).address
        ((residentDenseNumber k).symm (.inl (.inl r,v))) at E
      rw [E,(warmDdfC0LoanPorts₃ k).selected] at A
      exact Ex r v H (by rw [←Option.some.inj A,Equiv.apply_symm_apply])
    by_cases C₁₆ : ∃ v, a=ddfBRWorkPair₃ k (16,v)
    · obtain ⟨v,E⟩ := C₁₆
      rw [show (warmDdfC0LoanPorts₃ k).address i=a from rfl,E]
      exact Clear₄ v
    have Hold16 (v : Bool) : a≠ddfBRWorkPair₃ k (16,v) := fun E => C₁₆ ⟨v,E⟩
    by_cases C₀ : ∃ v, a=ddfBRWorkPair₃ k (0,v)
    · obtain ⟨v,E⟩ := C₀
      change out a=Tape.mk₁ []
      rw [Hold₄ a Hold16,E]
      exact Clear₃ v
    have Hold0 (v : Bool) : a≠ddfBRWorkPair₃ k (0,v) := fun E => C₀ ⟨v,E⟩
    have V : b a=Tape.mk₁ [] := by
      apply Virgin i
      intro r v A
      rcases A with rfl | rfl | rfl
      · exact Hold16 v
      · exact Non 18 v (Or.inr (Or.inr rfl))
      · exact Hold0 v
    exact (Hold₄ _ Hold16).trans ((Hold₃ _ Hold0).trans
      ((Hold₂ _ (fun v => Non 6 v (Or.inl rfl))).trans
        ((Hold₁ _ (fun v => Non 17 v (Or.inr (Or.inl rfl)))).trans V)))
  have R₁ := ddfHGPaidThen_halt₃ (ddfHGSquareCopy₃ k ddfHGSquareBetaRoles)
    (ddfHGSquareCopy₃ k ddfHGSquareCountRoles)
    (fun q => match q with | .ready => true | _ => false) .copy C₁ rfl C₂
  have R₂ := ddfHGPaidThen_halt₃ _ (ddfHGWordSweep₃ k 0)
    (fun q => match q with | .inr .ready => true | _ => false) .gather R₁ rfl C₃
  have R₃ := ddfHGPaidThen_halt₃ _ (ddfHGWordSweep₃ k 16)
    (fun q => match q with | .inr .ready => true | _ => false) .gather R₂ rfl C₄
  rw [List.length_replicate] at J₄
  simp only [List.length_cons,List.length_nil] at J₂ J₃
  refine ⟨((j₁+1+j₂)+1+j₃)+1+j₄,by omega,out,R₃,Core,?_⟩
  intro a E
  have High (r : Fin 21) (v : Bool) : a≠ddfBRWorkPair₃ k (r,v) := by
    intro S
    exact (not_lt_of_ge E) (S.symm ▸ ddfBRWorkPair_low₃ k (r,v))
  exact (Hold₄ a (High 16)).trans ((Hold₃ a (High 0)).trans
    ((Hold₂ a (High 6)).trans (Hold₁ a (High 17))))


private def ddfHGSquareWriteRoles : Fin 3 ↪ Fin 21 := ⟨![14,18,9],by decide⟩

private def ddfHGSquareWritePorts₃ (k : Nat) :
    NumberedOccupiedOverwrite.LaneSelection (tapesR₀ k+1) :=
  let P := ddfHGSquareCopyPorts₃ k ddfHGSquareWriteRoles
  ⟨⟨P.address,fun i j E => by
      have O := congrArg P.select E
      simpa only [P.selected,Option.some.injEq] using O⟩,
    P.select,fun i j => ⟨fun E => (P.exactSelect i j E).symm,
      fun E => by rw [E]; exact P.selected j⟩⟩

private theorem ddfHGSquareWritePortAt₃ (k : Nat) (i : Fin 3) (v : Bool) :
    (ddfHGSquareWritePorts₃ k).address (NumberedOccupiedOverwrite.port i v)=
      ddfBRWorkPair₃ k (ddfHGSquareWriteRoles i,v) :=
  ddfHGSquareCopyPortAt₃ k ddfHGSquareWriteRoles i v

private theorem mountedDdfHGSquareWrite₃ {p : Nat} [Fact p.Prime] (k : Nat) (β : ZMod p)
    (b : Fin (tapesR₀ k+1) → Tape Bool)
    (Raw : ∀ v, b (ddfBRWorkPair₃ k (14,v))=prepackedWordTape [] (PublicFactorInputCodec.rawWord (β*β)) v)
    (Dst : ∀ v, b (ddfBRWorkPair₃ k (18,v))=prepackedWordTape []
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) β.val) v)
    (Width : ∀ v, b (ddfBRWorkPair₃ k (9,v))=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v) :
    let m := PublicFactorInputCodec.rawWidth p
    ∃ out,
      (NumberedOccupiedOverwrite.onBank (ddfHGSquareWritePorts₃ k)).runToHalt (2*m+2) (0,b)=
        some (2*m+2,(2,out)) ∧
      (∀ v, out (ddfBRWorkPair₃ k (18,v))=prepackedWordTape []
        (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) (β*β).val) v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (14,v))=prepackedWordTape [] (PublicFactorInputCodec.rawWord (β*β)) v) ∧
      ∀ a, engineSpan k≤a.val → out a=b a := by
  intro m
  let P := ddfHGSquareWritePorts₃ k
  let old := PublicFactorInputCodec.rawWord β
  let bits := PublicFactorInputCodec.rawWord (β*β)
  let r := List.replicate m false
  let bankAt := (ddf_on_origin FactorizationAlgebra.NumberedOccupiedOverwrite
    PrimeFieldTapeLedger.ReducedAddTape.NumberedOccupiedOverwrite.bank_port)
  let number := (ddf_on_origin FactorizationAlgebra.NumberedOccupiedOverwrite
    PrimeFieldTapeLedger.ReducedAddTape.NumberedOccupiedOverwrite.numbering)
  have On : NumberedOccupiedOverwrite.project P (0,b)=
      NumberedOccupiedOverwrite.copyCfg ⟨[],bits++[]⟩ ⟨[],old++[false]⟩ ⟨[],r⟩ := by
    refine Prod.ext rfl (funext fun j => ?_)
    obtain ⟨⟨i,v⟩,rfl⟩ := number.symm.surjective j
    change b (P.address (NumberedOccupiedOverwrite.port i v))=_
    rw [ddfHGSquareWritePortAt₃]
    change b (ddfBRWorkPair₃ k (ddfHGSquareWriteRoles i,v))=
      (ddf_on_origin FactorizationAlgebra.NumberedOccupiedOverwrite
        PrimeFieldTapeLedger.ReducedAddTape.NumberedOccupiedOverwrite.bank)
        (prepackedWordTape [] (bits++[])) (prepackedWordTape [] (old++[false]))
        (prepackedWordTape [] r) (NumberedOccupiedOverwrite.port i v)
    rw [bankAt]
    fin_cases i
    · change b (ddfBRWorkPair₃ k (14,v))=prepackedWordTape [] (bits++[]) v
      rw [List.append_nil]
      exact Raw v
    · change b (ddfBRWorkPair₃ k (18,v))=prepackedWordTape [] (old++[false]) v
      have E := Dst v
      rw [←PublicNonmonicPowerIngress.padded_word β] at E
      exact E
    · exact Width v
  have B : bits.length=r.length := by simp [bits,r,PublicFactorInputCodec.rawWord,canonicalBits_length,m]
  have O : old.length=r.length := by simp [old,r,PublicFactorInputCodec.rawWord,canonicalBits_length,m]
  obtain ⟨z,Run,Read,Hold⟩ := NumberedOccupiedOverwrite.mountedOverwriteOnBank P (0,b)
    r bits old [] [] [] [false] B O On
  have Tag : z.1=2 := congrArg Prod.fst Read
  refine ⟨z.2,?_,?_,?_,?_⟩
  · have E : z=(2,z.2) := Prod.ext Tag rfl
    rw [E] at Run
    simpa only [r,List.length_replicate] using Run
  · intro v
    have H := congrFun (congrArg Prod.snd Read) (NumberedOccupiedOverwrite.port 1 v)
    change z.2 (P.address (NumberedOccupiedOverwrite.port 1 v))=_ at H
    rw [ddfHGSquareWritePortAt₃] at H
    change z.2 (ddfBRWorkPair₃ k (18,v))=
      (ddf_on_origin FactorizationAlgebra.NumberedOccupiedOverwrite
        PrimeFieldTapeLedger.ReducedAddTape.NumberedOccupiedOverwrite.bank)
        _ _ _ (NumberedOccupiedOverwrite.port 1 v) at H
    rw [bankAt] at H
    change z.2 (ddfBRWorkPair₃ k (18,v))=prepackedWordTape [] (bits++[false]) v at H
    exact H.trans (congrArg (fun bs => prepackedWordTape [] bs v)
      (PublicNonmonicPowerIngress.padded_word (β*β)))
  · intro v
    have H := congrFun (congrArg Prod.snd Read) (NumberedOccupiedOverwrite.port 0 v)
    change z.2 (P.address (NumberedOccupiedOverwrite.port 0 v))=
      (ddf_on_origin FactorizationAlgebra.NumberedOccupiedOverwrite
        PrimeFieldTapeLedger.ReducedAddTape.NumberedOccupiedOverwrite.bank)
        _ _ _ (NumberedOccupiedOverwrite.port 0 v) at H
    rw [ddfHGSquareWritePortAt₃,bankAt] at H
    change z.2 (ddfBRWorkPair₃ k (14,v))=prepackedWordTape [] (bits++[]) v at H
    simpa only [List.append_nil] using H
  · intro a A
    apply Hold
    apply ddfBRPortOff (ddfHGSquareCopyPorts₃ k ddfHGSquareWriteRoles)
    intro j E
    have L := ddfBRWorkPair_low₃ k (ddfHGSquareWriteRoles (ddfBRUnframeNumber j).1,(ddfBRUnframeNumber j).2)
    exact (not_lt_of_ge A) (E ▸ L)

private def ddfHGSquareProduct₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  let A := residentTapeMachine (warmDdfC0LoanPorts₃ k) (ddfBRLiveKernel₃ k hk Hk)
  let B := macPaidThen A (ddfHGWordSweep₃ k 18) (ddfBRLiveReady₃ k hk) .rewindStart
  macPaidThen B (NumberedOccupiedOverwrite.onBank (ddfHGSquareWritePorts₃ k))
    (fun q => match q with | .inr .ready => true | _ => false) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem mountedDdfHGSquareProduct₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (a : Nat) (Pos : 0<a) (β : ZMod p)
    (Safe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (b : Fin (tapesR₀ k+1) → Tape Bool)
    (Spent : ∀ v, b (ddfBRWorkPair₃ k (18,v))=prepackedWordTape
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) β.val).reverse [] v)
    (Input :
      let m := PublicFactorInputCodec.rawWidth p
      let w := m+a
      let d := radixPadded (a-1) [canonicalBits (m+1) β.val]
      let active := ddfBRLiveEntry₃ k hk (residentOperandFields d d (canonicalBits w (2^w/p))
        (canonicalBits (m+1) p) w 1 m)
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => b ((warmDdfC0LoanPorts₃ k).address j))=active) :
    let m := PublicFactorInputCodec.rawWidth p
    let w := m+a
    ∃ t≤residentOperandBudgetAt k w w w (m+1) w 1 m+(3*m+7), ∃ out,
      (ddfHGSquareProduct₃ hk Hk).runToHalt t (.inl (.inl (ddfBRActualEnter₃ k hk)),b)=
        some (t,(.inr 2,out)) ∧
      (∀ v, out (ddfBRWorkPair₃ k (18,v))=prepackedWordTape []
        (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) (β*β).val) v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (14,v))=prepackedWordTape [] (PublicFactorInputCodec.rawWord (β*β)) v) ∧
      ∀ i : Fin (tapesR₀ k+1), engineSpan k ≤ i.val → out i=b i := by
  intro m w
  let P := warmDdfC0LoanPorts₃ k
  let Core := ddfBRLiveKernel₃ k hk Hk
  let A := residentTapeMachine P Core
  let loc := fun j => b (P.address j)
  let d := radixPadded (a-1) [canonicalBits (m+1) β.val]
  let seed := canonicalBits w (2^w/p)
  let div := canonicalBits (m+1) p
  let active := ddfBRLiveEntry₃ k hk (residentOperandFields d d seed div w 1 m)
  have Single : PublicFactorOutputCodec.ofDense [β]=C β := by
    ext i
    change ([β] : List (ZMod p))[i]?.getD 0=(C β).coeff i
    rw [coeff_C]
    cases i <;> simp
  have Lead : (PublicFactorOutputCodec.ofDense [β]).leadingCoeff=β := by rw [Single]; simp
  let d₀ := radixPadded (a-1)
    [canonicalBits (m+1) (PublicFactorOutputCodec.ofDense [β]).leadingCoeff.val]
  let entry₀ := ddfBRLiveEntry₃ k hk (residentOperandFields d d₀ seed div w 1 m)
  have D₀ : d₀=d := by
    dsimp only [d₀,d]
    rw [Lead]
  have Entry : entry₀=active := congrArg
    (fun ys => ddfBRLiveEntry₃ k hk (residentOperandFields d ys seed div w 1 m)) D₀
  have In : residentTapeView (residentDenseInclusion k)
      (residentTapeView P (entry₀.1,b))=entry₀ := by
    rw [Entry]
    change residentTapeView (residentDenseInclusion k) (active.1,loc)=active
    exact Input
  obtain ⟨q,z,Q,R,Stop,Admit,Raw,Width,_,_,_,_,Park⟩ :=
    mountedDdfBRArithmeticCore₃ hk Hk P b [β] [β] a Pos (by simp) Safe In
  let src : FixedBitMultitape.Config (ResidentControl k hk) (tapesR₀ k+1) := (active.1,b)
  let z' := A.run q src
  have At : A.run q (entry₀.1,b)=z' :=
    congrArg (fun c : FixedBitMultitape.Config (ResidentControl k hk) (residentPackedTapeCount k) =>
      A.run q (c.1,b)) Entry
  change residentTapeView P (A.run q (entry₀.1,b))=z at R
  change A.step (A.run q (entry₀.1,b))=none at Stop
  change ddfBRLiveReady₃ k hk (A.run q (entry₀.1,b)).1=true at Admit
  rw [At] at R Stop Admit
  have Tag : residentTapeView P z'=z := R
  have Stop' : A.step z'=none := Stop
  have Admit' : ddfBRLiveReady₃ k hk z'.1=true := Admit
  obtain ⟨j,J,H0⟩ := A.runToHalt_of_run src q Stop'
  have First := (ddf_on_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) A src z' q j H0
  have On (i : Fin 21) (v : Bool) :
      z'.2 (ddfBRWorkPair₃ k (i,v))=z.2 ((residentDenseNumber k).symm (.inl (.inl i,v))) :=
    congrFun (congrArg Prod.snd Tag) ((residentDenseNumber k).symm (.inl (.inl i,v)))
  let bs := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) β.val
  have Old (v : Bool) : z'.2 (ddfBRWorkPair₃ k (18,v))=prepackedWordTape bs.reverse [] v :=
    (On 18 v).trans ((Park _ (residentDenseInclusion_extra k 18 (by decide) v)).trans (Spent v))
  obtain ⟨l,L,u,Back,Left,Hold⟩ := ddfHGWordRewind₃ k 18 z'.2 bs Old
  have BLen : bs.length=m+1 := canonicalBits_length _ _
  rw [BLen] at L
  have R14 (v : Bool) : u (ddfBRWorkPair₃ k (14,v))=prepackedWordTape []
      (PublicFactorInputCodec.rawWord (β*β)) v := by
    have H := Raw v
    simp only [Lead,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil] at H
    change z.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=
      seedPlace ⟨[],PublicFactorInputCodec.rawWord (β*β)⟩ v at H
    exact (Hold _ (ddfHGWorkNot₃ k (i:=14) (j:=18) (by decide) v)).trans
      ((On 14 v).trans (H.trans
        (prepackedWordTape_eq [] (PublicFactorInputCodec.rawWord (β*β)) v).symm))
  have R9 (v : Bool) : u (ddfBRWorkPair₃ k (9,v))=prepackedWordTape [] (List.replicate m false) v :=
    (Hold _ (ddfHGWorkNot₃ k (i:=9) (j:=18) (by decide) v)).trans ((On 9 v).trans (Width v))
  obtain ⟨out,Write,Read,RawOut,ParkOut⟩ := mountedDdfHGSquareWrite₃ k β u R14 Left R9
  have Mid := ddfHGPaidThen_halt₃ A (ddfHGWordSweep₃ k 18) (ddfBRLiveReady₃ k hk) .rewindStart
    First Admit' Back
  have Done := ddfHGPaidThen_halt₃ _ (NumberedOccupiedOverwrite.onBank (ddfHGSquareWritePorts₃ k))
    (fun q => match q with | .inr .ready => true | _ => false) 0 Mid rfl Write
  change q≤residentOperandBudgetAt k (w*1) w w (m+1) w 1 m at Q
  have Q' : q≤residentOperandBudgetAt k w w w (m+1) w 1 m := by simpa only [Nat.mul_one] using Q
  refine ⟨(j+1+l)+1+(2*m+2),by omega,out,?_,Read,RawOut,?_⟩
  · exact Done
  · intro i HI
    have N (v : Bool) : i≠ddfBRWorkPair₃ k (18,v) := fun E =>
      (not_lt_of_ge HI) (E.symm ▸ ddfBRWorkPair_low₃ k (18,v))
    exact (ParkOut i HI).trans ((Hold i N).trans
      ((residentTapeRun P Core src q).2 i (warmDdfBRAboveOff₃ k i HI)))


private def ddfHGSquareSetupWords (m a p : Nat) : Fin 5 → List Bool :=
  ![canonicalBits (m+a) (2^(m+a)/p),List.replicate (m+a) false,
    canonicalBits (m+1) p,List.replicate m false,List.replicate a false]

private def DdfHGSquareOldSetup₃ (k p a : Nat) (old : Fin (tapes₃ k) → Tape Bool) : Prop :=
  ∀ i : Fin 5, ∀ v, old (oldAddress (oldAddress (loanAtIndex k (ddfBRSetupOldRole i) v)))=
    prepackedWordTape [] (ddfHGSquareSetupWords (PublicFactorInputCodec.rawWidth p) a p i) v

private theorem ddfHGSquareOldSetupFromCarry₃ {k m a p : Nat}
    (ready old : Fin (tapes₃ k) → Tape Bool) (Bword counter : List Bool)
    (Old : originalLoanHeads k
      ![Bword,canonicalBits (m+a) (2^(m+a)/p),canonicalBits (m+1) p,List.replicate (m+a) false,
        counter,List.replicate m false,List.replicate m false,List.replicate a false]
      (fun l => ready (oldAddress (oldAddress l))))
    (Prime : ∀ v, old (address₃ k 3 v)=ready (address₃ k 3 v))
    (Park : ∀ j, (ddfBRSubXPorts₃ k).select j=none → old j=ready j) :
    ∀ i : Fin 5, ∀ v, old (oldAddress (oldAddress (loanAtIndex k (ddfBRSetupOldRole i) v)))=
      prepackedWordTape [] (ddfHGSquareSetupWords m a p i) v := by
  intro i v
  let j := ddfBRSetupOldRole i
  let loc := oldAddress (oldAddress (loanAtIndex k j v))
  have Hold : old loc=ready loc := by
    by_cases E : j=2
    · have R : loc=address₃ k 3 v := by dsimp only [loc]; rw [E]; cases v <;> rfl
      rw [R]
      exact Prime v
    · exact Park loc (ddfBRSubXLoanAway₃ k j v E)
  refine Hold.trans ?_
  have S : ready loc=prepackedWordTape []
      ((![Bword,canonicalBits (m+a) (2^(m+a)/p),canonicalBits (m+1) p,List.replicate (m+a) false,
        counter,List.replicate m false,List.replicate m false,List.replicate a false] : Fin 8 → List Bool) j) v := by
    cases v
    · exact Old j false
    · exact Old j true
  exact S.trans (by fin_cases i <;> rfl)

private theorem ddfHGSquareSetupFrame₃ (k : Nat) (i : Fin 8) (v : Bool) :
    let a := oldAddress (oldAddress (loanAtIndex k i v))
    let t := (ddfR0Core₃ k).address a
    warmDdfC0WorkDisposable₃ k t=false ∧
    (ddfLeftHGCutPorts₃ k).select t.castSucc=none ∧
    (ddfHGChildMarkPorts₃ k).select t.castSucc=none ∧
    (ddfHGChildCutPorts₃ k).select t.castSucc=none ∧
    ∀ u, t.castSucc≠ddfBRWorkPair₃ k (18,u) ∧ t.castSucc≠ddfBRWorkPair₃ k (0,u) := by
  intro a t
  let q := ddfBRSetupBorrow₃ k i v
  have H := ddfBRSetupBorrowVal₃ k i v
  change q.val=3*engineSpan k+(2*i.val+(if v then 1 else 0)) at H
  have V : (if v then 1 else 0 : Nat)≤1 := by cases v <;> decide
  have I := i.isLt
  have Hi : engineSpan k≤q.val := by omega
  have Low (j : Fin 21) (u : Bool) : q≠ddfBRWorkPair₃ k (j,u) := fun E =>
    (not_lt_of_ge Hi) (E.symm ▸ ddfBRWorkPair_low₃ k (j,u))
  have Parent (u : Bool) : ddfLeftHGMarkOwner₃ k u≠q := by
    intro E
    have X := ddfLeftHGOwner_value₃ k 2 u
    change (ddfLeftHGMarkOwner₃ k u).val=3*engineSpan k+20+(if u then 1 else 0) at X
    rw [E] at X
    omega
  have Source (side u : Bool) : ddfBRSourcePair₃ k (side,u)≠q := by
    intro E
    have W := congrArg (fun z : Fin (tapesR₀ k+1) => z.val) E
    cases side
    · change (ddfLeftHGOwner₃ k 1 u).val=q.val at W
      rw [ddfLeftHGOwner_value₃] at W
      change 3*engineSpan k+29+(if u then 1 else 0)=q.val at W
      omega
    · change (ddfLeftHGOwner₃ k 0 u).val=q.val at W
      rw [ddfLeftHGOwner_value₃] at W
      change 3*engineSpan k+35+(if u then 1 else 0)=q.val at W
      omega
  refine ⟨warmDdfC0Work_disabled_above₃ k t Hi,?_,?_,
    ddfHGChildRestoreOff₃ k q (fun u => (Low 16 u).symm) Source,fun u => ⟨Low 18 u,Low 0 u⟩⟩
  · apply ddfBRPortOff
    intro j E
    obtain ⟨⟨r,u⟩,rfl⟩ := ddfBRUnframeNumber.symm.surjective j
    change (ddfLeftHGCutPorts₃ k).address (seedPort r u)=q at E
    rw [ddfLeftHGCutAt₃] at E
    fin_cases r
    · exact Source true u E
    · exact Source false u E
    · exact Parent u E
  · apply ddfBRPortOff
    intro j E
    obtain ⟨⟨side,u⟩,rfl⟩ := ddfBRLeadNumber.symm.surjective j
    change (ddfHGChildMarkPorts₃ k).address (macComparePort side u)=q at E
    rw [ddfHGChildMarkPortAt₃] at E
    cases side
    · exact Parent u E
    · exact Low 16 u E.symm

private def ddfHGSquareFromInterval₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  let A := macPaidThen (ddfHGSquareRaw₃ k) (warmDdfBRSetup₃ k)
    (fun q => match q with | .inr .ready => true | _ => false) (.inl (0,.copy))
  macPaidThen A (ddfHGSquareProduct₃ hk Hk)
    (fun q => match q with | .inr (.inr (.inr (.compute ()))) => true | _ => false)
    (.inl (.inl (ddfBRActualEnter₃ k hk)))

private def ddfHGChildSquareClock (k m a e' : Nat) : Nat :=
  let w := m+a
  (2*(m+2)+4+4+(2*e'+2)+3)+1+
    (warmDdfBRSetupRows m a+(residentDensePackingBudget (m+1) (a-1) 1 1+1))+1+
    (residentOperandBudgetAt k w w w (m+1) w 1 m+(3*m+7))

private abbrev DdfHGSquarePreparePhase :=
  (((DenseMACUnframePhase ⊕ DenseMACUnframePhase) ⊕ FlatBaseWipeLanePhase) ⊕
    FlatBaseWipeLanePhase) ⊕ WarmDdfBRSetupPhase

private abbrev ddfHGSquarePrepare₃ (k : Nat) :
    FixedBitMultitape DdfHGSquarePreparePhase (tapesR₀ k+1) :=
  macPaidThen (ddfHGSquareRaw₃ k) (warmDdfBRSetup₃ k)
    (fun q => match q with | .inr .ready => true | _ => false) (.inl (0,.copy))

private abbrev ddfHGSquarePrepareClock (m a e' : Nat) : Nat :=
  (2*(m+2)+4+4+(2*e'+2)+3)+1+
    (warmDdfBRSetupRows m a+(residentDensePackingBudget (m+1) (a-1) 1 1+1))

private theorem ddfHGSquarePrepareHalt₃ (k : Nat)
    (r s : Nat) (b raw packed : Fin (tapesR₀ k+1) → Tape Bool)
    (Raw : (ddfHGSquareRaw₃ k).runToHalt r (.inl (.inl (.inl .copy)),b)=
      some (r,(.inr .ready,raw)))
    (Pack : (warmDdfBRSetup₃ k).runToHalt s (.inl (0,.copy),raw)=
      some (s,(.inr (.inr (.compute ())),packed))) :
    (ddfHGSquarePrepare₃ k).runToHalt (r+1+s)
      (.inl (.inl (.inl (.inl .copy))),b)=
      some (r+1+s,(.inr (.inr (.inr (.compute ()))),packed)) :=
  ddfHGPaidThen_halt₃ (ddfHGSquareRaw₃ k) (warmDdfBRSetup₃ k)
    (fun q => match q with | .inr .ready => true | _ => false) (.inl (0,.copy))
    (l:=r) (r:=s) (s:=(.inl (.inl (.inl .copy)),b))
    (mid:=(.inr .ready,raw)) (out:=(.inr (.inr (.compute ())),packed)) Raw rfl Pack

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- Keep the measured raw and setup rows on their original board, at
the exact packed-ready cut. The arithmetic run starts only afterward. -/
private theorem mountedDdfHGSquarePrepareFromInterval₃ {k : Nat}
    (hk : 0<k) (m a p : Nat) (Apos : 0<a) (bits : List Bool) (BitsWidth : bits.length=m+1)
    (e' : Nat) (b : Fin (tapesR₀ k+1) → Tape Bool)
    (Beta : ∀ v, b (ddfBRWorkPair₃ k (18,v))=prepackedWordTape [] bits v)
    (Mark : ∀ v, b (ddfBRWorkPair₃ k (0,v))=prepackedWordTape [] [true] v)
    (Ruler : ∀ v, b (ddfBRWorkPair₃ k (16,v))=prepackedWordTape [] (List.replicate e' true) v)
    (Virgin : DdfHGNativeBlankExcept₃ k b (fun i => i=16 ∨ i=18 ∨ i=0))
    (Loans : ∀ i : Fin 5, ∀ v, b (ddfBRSetupBorrow₃ k (ddfBRSetupOldRole i) v)=
      prepackedWordTape [] (ddfHGSquareSetupWords m a p i) v) :
    let w := m+a
    let seed := canonicalBits w (2^w/p)
    let prime := canonicalBits (m+1) p
    let d := radixPadded (a-1) [bits]
    let active := ddfBRLiveEntry₃ k hk (residentOperandFields d d seed prime w 1 m)
    ∃ (t : Nat) (packed : Fin (tapesR₀ k+1) → Tape Bool),
      t≤ddfHGSquarePrepareClock m a e' ∧
      (ddfHGSquarePrepare₃ k).runToHalt t (.inl (.inl (.inl (.inl .copy))),b)=
        some (t,(.inr (.inr (.inr (.compute ()))),packed)) ∧
      (∀ v, packed (ddfBRWorkPair₃ k (18,v))=prepackedWordTape bits.reverse [] v) ∧
      residentTapeView (residentDenseInclusion k)
        (active.1,fun j => packed ((warmDdfC0LoanPorts₃ k).address j))=active ∧
      ∀ i : Fin (tapesR₀ k+1), engineSpan k ≤ i.val → packed i=b i := by
  intro w seed prime d active
  obtain ⟨r,R,raw,Raw,Image,ParkRaw⟩ :=
    mountedDdfHGSquareRaw₃ k hk b bits e' Beta Mark Ruler Virgin
  have DonorHigh (i : Fin 5) (v : Bool) : engineSpan k≤(ddfBRSetupBorrow₃ k (ddfBRSetupOldRole i) v).val := by
    rw [ddfBRSetupBorrowVal₃]
    have H : engineSpan k ≤ 3*engineSpan k := by
      simpa only [one_mul] using (Nat.mul_le_mul_right (engineSpan k) (show (1 : Nat) ≤ 3 by decide))
    exact H.trans (Nat.le_add_right _ _)
  have Source (i : Fin 5) (v : Bool) :
      raw (ddfBRSetupBorrow₃ k (ddfBRSetupOldRole i) v)=
        seedPlace ⟨[],ddfHGSquareSetupWords m a p i⟩ v :=
    (ParkRaw _ (DonorHigh i v)).trans
      ((Loans i v).trans (prepackedWordTape_eq [] (ddfHGSquareSetupWords m a p i) v))
  have Size : ∀ l ∈ [bits], List.length l=m+1 := by
    intro l H
    have E : l=bits := List.mem_singleton.mp H
    rw [E]
    exact BitsWidth
  have SeedWidth : seed.length=m+a := canonicalBits_length (m+a) (2^w/p)
  have PrimeWidth : prime.length=m+1 := canonicalBits_length (m+1) p
  have Flat : ([bits] : List (List Bool)).flatten=bits := by
    simp only [List.flatten_cons,List.flatten_nil,List.append_nil]
  have SetupImage : ∀ i, raw ((warmDdfC0LoanPorts₃ k).address i)=
      (residentDenseLoadReadyAt k hk
        (denseFieldPayload ([bits] : List (List Bool)).flatten ([bits] : List (List Bool)).flatten
          [] [] [] (List.replicate 1 true) [] [] [])).2 i.succ.succ := by
    intro i
    rw [Flat]
    exact Image i
  obtain ⟨s,packed,S,Pack,In,ParkPack,Spent⟩ :=
    mountedWarmDdfBRSetup_readyWithRightSpent₃ k hk raw [bits] [bits] seed prime m a 1
      Apos SeedWidth PrimeWidth SetupImage Source Size Size
  have Packed := ddfHGSquarePrepareHalt₃ k r s b raw packed Raw Pack
  rw [BitsWidth] at R
  have S' : s≤warmDdfBRSetupRows m a+(residentDensePackingBudget (m+1) (a-1) 1 1+1) := by
    simpa only [List.length_singleton] using S
  have Bound : r+1+s≤ddfHGSquarePrepareClock m a e' :=
    Nat.add_le_add (Nat.add_le_add_right R 1) S'
  refine ⟨r+1+s,packed,Bound,Packed,?_,In,fun j J => (ParkPack j J).trans (ParkRaw j J)⟩
  intro v
  simpa only [List.flatten_cons,List.flatten_nil,List.append_nil] using Spent v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
private theorem mountedDdfHGSquareFromInterval₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (a : Nat) (Apos : 0<a) (β : ZMod p) (e' : Nat)
    (Safe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (b : Fin (tapesR₀ k+1) → Tape Bool)
    (Beta : ∀ v, b (ddfBRWorkPair₃ k (18,v))=seedPlace
      ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) β.val⟩ v)
    (Mark : ∀ v, b (ddfBRWorkPair₃ k (0,v))=seedPlace ⟨[],[true]⟩ v)
    (Ruler : ∀ v, b (ddfBRWorkPair₃ k (16,v))=prepackedWordTape [] (List.replicate e' true) v)
    (Virgin : DdfHGNativeBlankExcept₃ k b (fun i => i=16 ∨ i=18 ∨ i=0))
    (Loans : ∀ i : Fin 5, ∀ v, b (ddfBRSetupBorrow₃ k (ddfBRSetupOldRole i) v)=
      prepackedWordTape [] (ddfHGSquareSetupWords (PublicFactorInputCodec.rawWidth p) a p i) v) :
    ∃ t≤ddfHGChildSquareClock k (PublicFactorInputCodec.rawWidth p) a e', ∃ out,
      (ddfHGSquareFromInterval₃ hk Hk).runToHalt t (.inl (.inl (.inl (.inl (.inl .copy)))),b)=
        some (t,(.inr (.inr 2),out)) ∧
      (∀ v, out (ddfBRWorkPair₃ k (18,v))=prepackedWordTape []
        (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) (β*β).val) v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (14,v))=prepackedWordTape [] (PublicFactorInputCodec.rawWord (β*β)) v) ∧
      ∀ i : Fin (tapesR₀ k+1), engineSpan k ≤ i.val → out i=b i := by
  let m := PublicFactorInputCodec.rawWidth p
  let w := m+a
  let bits := canonicalBits (m+1) β.val
  have BetaRaw (v : Bool) : b (ddfBRWorkPair₃ k (18,v))=prepackedWordTape [] bits v :=
    (Beta v).trans (prepackedWordTape_eq [] bits v).symm
  have MarkRaw (v : Bool) : b (ddfBRWorkPair₃ k (0,v))=prepackedWordTape [] [true] v :=
    (Mark v).trans (prepackedWordTape_eq [] [true] v).symm
  obtain ⟨r,packed,R,Packed,Spent,In,Park⟩ :=
    mountedDdfHGSquarePrepareFromInterval₃ hk m a p Apos bits (canonicalBits_length (m+1) β.val)
      e' b BetaRaw MarkRaw Ruler Virgin Loans
  obtain ⟨q,Q,out,Square,Read,RawOut,Hold⟩ :=
    mountedDdfHGSquareProduct₃ hk Hk a Apos β Safe packed Spent In
  have Q' : q≤residentOperandBudgetAt k w w w (m+1) w 1 m+(3*m+7) := Q
  have Bound : r+1+q≤ddfHGChildSquareClock k m a e' := by
    change r+1+q≤ddfHGSquarePrepareClock m a e'+1+
      (residentOperandBudgetAt k w w w (m+1) w 1 m+(3*m+7))
    exact Nat.add_le_add (Nat.add_le_add_right R 1) Q'
  have Done := ddfHGPaidThen_halt₃ (ddfHGSquarePrepare₃ k) (ddfHGSquareProduct₃ hk Hk)
    (fun q => match q with | .inr (.inr (.inr (.compute ()))) => true | _ => false)
    (.inl (.inl (ddfBRActualEnter₃ k hk)))
    (l:=r) (r:=q) (s:=(.inl (.inl (.inl (.inl .copy))),b))
    (mid:=(.inr (.inr (.inr (.compute ()))),packed)) (out:=(.inr 2,out)) Packed rfl Square
  exact ⟨r+1+q,Bound,out,Done,Read,RawOut,fun j J => (Hold j J).trans (Park j J)⟩


private def warmDdfFirstResidualLeftHGChildSquare₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  macPaidThen (warmDdfFirstResidualLeftHGChildInterval₃ hk Hk) (ddfHGSquareFromInterval₃ hk Hk)
    (fun q => match q with | .inr .ready => true | _ => false)
    (.inl (.inl (.inl (.inl (.inl .copy)))))

private theorem ddfHGSquareSetupOfObserved₃ {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (s : Fin (tapes k) → Tape Bool) (a i n : Nat)
    (ready old : Fin (tapes₃ k) → Tape Bool)
    (x₀ x₁ : ZMod p) (xs : List (ZMod p)) (fq : List PackedCell)
    (bw counter : List Bool)
    (Warm : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt i
      (.inl (start₃ k hk),initialBank₃ k s)=some (i,(.inr .ready,ready)))
    (On : ∀ v, ready (address₃ k 4 v)=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (x₀::x₁::xs)⟩ v)
    (Prime : ∀ v, ready (address₃ k 3 v)=prepackedWordTape []
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (FQ : ∀ v, ready (address₃ k 5 v)=macPackedTape ⟨fq,[]⟩ v)
    (Old : let m := PublicFactorInputCodec.rawWidth p
      originalLoanHeads k
        ![bw,canonicalBits (m+a) (2^(m+a)/p),canonicalBits (m+1) p,List.replicate (m+a) false,
          counter,List.replicate m false,List.replicate m false,List.replicate a false]
        (fun l => ready (oldAddress (oldAddress l))))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old))) :
    DdfHGSquareOldSetup₃ k p a old := by
  obtain ⟨j,out,_,_,Run,_,_,_,_,PrimeBack,_,Keep⟩ :=
    mountedWarmFixedFDdfSubX_at_carry₃ hk Hk s i ready Warm x₀ x₁ xs fq On Prime FQ
  let M := warmFixedFDdfSubX₃ hk Hk
  obtain ⟨At,Stop,Live⟩ := M.runToHalt_spec _ _ _ _ Trace
  obtain ⟨At',Stop',Live'⟩ := M.runToHalt_spec _ _ _ _ Run
  have Time : n=i+j := by
    rcases lt_trichotomy n (i+j) with H | H | H
    · exact (Live' n H (At.symm ▸ Stop)).elim
    · exact H
    · exact (Live (i+j) H (At'.symm ▸ Stop')).elim
  have View : out.2=old := by
    rw [←Time,At] at At'
    exact (congrArg Prod.snd At').symm
  rw [←View]
  exact ddfHGSquareOldSetupFromCarry₃ ready out.2 bw counter Old PrimeBack Keep

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The measured bounded positive child uses the original β and native
calibration, without a new wire or replaying the parent cut. Its next
reached work18 head is the same physical word, containing occupied β². -/
theorem mountedWarmDdfFirstResidualLeftHGChildSquare₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e a : Nat) (Pos : 0<e) (Apos : 0<a)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (Safe : (e+1)*(p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a))
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (i n : Nat) (ready old : Fin (tapes₃ k) → Tape Bool)
    (x₀ x₁ : ZMod p) (xs kept : List (ZMod p)) (fq : List PackedCell) (bw counter : List Bool)
    (Warm : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt i
      (.inl (start₃ k hk),initialBank₃ k s)=some (i,(.inr .ready,ready)))
    (WarmOn : ∀ v, ready (address₃ k 4 v)=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (x₀::x₁::xs)⟩ v)
    (Prime : ∀ v, ready (address₃ k 3 v)=prepackedWordTape []
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (FQ : ∀ v, ready (address₃ k 5 v)=macPackedTape ⟨fq,[]⟩ v)
    (Old : let m := PublicFactorInputCodec.rawWidth p
      originalLoanHeads k
        ![bw,canonicalBits (m+a) (2^(m+a)/p),canonicalBits (m+1) p,List.replicate (m+a) false,
          counter,List.replicate m false,List.replicate m false,List.replicate a false]
        (fun l => ready (oldAddress (oldAddress l))))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree)
    (Tiny : e-(e/2+1)=1 ∨ e-(e/2+1)=2)
    (PosChildB : (e-(e/2+1))/2+1<(kept.drop (e/2+1)).length) :
    let rs := denseCoeffs F (e+2)
    let m := e/2+1
    let W := PublicFactorInputCodec.rawWidth p+2
    let K := m*W
    let e' := e-m
    let m' := e'/2+1
    let J := 2*e+2+m'*W
    let C := W*min kept.length (e+2)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (prep cmp t j q : Nat) (β : ZMod p) (mid out : Fin (tapesR₀ k+1) → Tape Bool),
      β≠0 ∧ (kept.drop m).drop m'=[β] ∧
      prep≤(4*PublicFactorInputCodec.rawWidth p+6)*(e+2)+7 ∧
      0<cmp ∧ cmp≤(C+1)+(C+1) ∧ t≤prep+1+n+cmp ∧ j≤2*(w+2) ∧
      q≤ddfHGChildSquareClock k (PublicFactorInputCodec.rawWidth p) a e' ∧
      (let T := (t+(3*t+4)+1)+(K+J)+ddfHGChildPositiveClock e'+1+j+(m'*W+2)
       (warmDdfFirstResidualLeftHGChildInterval₃ hk Hk).runToHalt T
         (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))),input)=
         some (T,(.inr .ready,mid)) ∧
       (warmDdfFirstResidualLeftHGChildSquare₃ hk Hk).runToHalt (T+1+q)
         (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start)))))))),input)=
         some (T+1+q,(.inr (.inr (.inr 2)),out))) ∧
      (∀ v, out (ddfBRWorkPair₃ k (18,v))=prepackedWordTape [] (canonicalBits w (β*β).val) v) ∧
      (∀ v, out (ddfBRWorkPair₃ k (14,v))=prepackedWordTape [] (PublicFactorInputCodec.rawWord (β*β)) v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (true,v))=
        macPackedTape ⟨(ddfLeftHGPad (rs.take m)).reverse,ddfLeftHGPad (rs.drop m)⟩ v) ∧
      (∀ v, out (ddfBRSourcePair₃ k (false,v))=
        macPackedTape ⟨(ddfLeftHGPad (kept.take m)).reverse,ddfLeftHGPad (kept.drop m)⟩ v) ∧
      (∀ v, out (ddfLeftHGMarkOwner₃ k v)=prepackedWordTape (List.replicate e true) [] v) ∧
      ∀ l, engineSpan k≤l.val → out l=mid l := by
  intro rs m W K e' m' J C input w
  obtain ⟨prep,cmp,t,j,β,_,mid,NZ,Single,P,E,Cmp,T,Cap,⟨_,Interval⟩,
    A,B,Ruler,Beta,Mark,Parent,_,Park,Virgin⟩ :=
    mountedWarmDdfFirstResidualLeftHGChildIntervalWithWork₃ hk Hk e Pos F Monic Degree s
      Ftail Width Work0 n old kept Trace Can Read Count Less Tiny PosChildB
  have Setup : DdfHGSquareOldSetup₃ k p a old :=
    ddfHGSquareSetupOfObserved₃ hk Hk s a i n ready old x₀ x₁ xs fq bw counter
      Warm WarmOn Prime FQ Old Trace
  have Donors (d : Fin 5) (v : Bool) :
      mid (ddfBRSetupBorrow₃ k (ddfBRSetupOldRole d) v)=prepackedWordTape []
        (ddfHGSquareSetupWords (PublicFactorInputCodec.rawWidth p) a p d) v := by
    let a₀ := oldAddress (oldAddress (loanAtIndex k (ddfBRSetupOldRole d) v))
    obtain ⟨H,Cut,ChildMark,ChildCut,Off⟩ := ddfHGSquareSetupFrame₃ k (ddfBRSetupOldRole d) v
    exact (Park a₀ H Cut ChildMark ChildCut Off).trans (Setup d v)
  have SmallSafe : (p-1)^2<2^(PublicFactorInputCodec.rawWidth p+a) := by
    have bound : 1*(p-1)^2 ≤ (e+1)*(p-1)^2 :=
      Nat.mul_le_mul_right ((p-1)^2) (Nat.succ_le_succ (Nat.zero_le e))
    rw [one_mul] at bound
    exact lt_of_le_of_lt bound Safe
  obtain ⟨q,Q,out,Square,Write,RawOut,Hold⟩ :=
    mountedDdfHGSquareFromInterval₃ hk Hk a Apos β e' SmallSafe mid Beta Mark Ruler Virgin Donors
  have Whole := ddfHGPaidThen_halt₃ (warmDdfFirstResidualLeftHGChildInterval₃ hk Hk)
    (ddfHGSquareFromInterval₃ hk Hk)
    (fun q => match q with | .inr .ready => true | _ => false) _ Interval rfl Square
  exact ⟨prep,cmp,t,j,q,β,mid,out,NZ,Single,P,E,Cmp,T,Cap,Q,⟨Interval,Whole⟩,Write,RawOut,
    (fun v => (Hold _ (ddfBRSourcePair_high₃ k (true,v))).trans (A v)),
    (fun v => (Hold _ (ddfBRSourcePair_high₃ k (false,v))).trans (B v)),
    (fun v => (Hold _ (ddfHGChildMarkParentHigh₃ k v)).trans (Parent v)),Hold⟩

private def ddfHGObserve₃ {Q S : Type} {N : Nat} [Finite S]
    (M : FixedBitMultitape Q N) (update : S → Q → Q → (Fin N → Bool) → S) :
    FixedBitMultitape (Q × S) N where
  controlFinite := by
    let : Finite Q := M.controlFinite
    infer_instance
  transition := fun (q,t) h =>
    (M.transition q h).map fun (r,row) => ((r,update t q r h),row)

private def ddfHGForgo₃ {Q S : Type} {N : Nat}
    (c : FixedBitMultitape.Config (Q × S) N) : FixedBitMultitape.Config Q N :=
  (c.1.1,c.2)

private theorem ddfHGObserve_step₃ {Q S : Type} {N : Nat} [Finite S]
    (M : FixedBitMultitape Q N) (update : S → Q → Q → (Fin N → Bool) → S)
    (c : FixedBitMultitape.Config (Q × S) N) :
    ((ddfHGObserve₃ M update).step c).map ddfHGForgo₃ = M.step (ddfHGForgo₃ c) := by
  rcases c with ⟨⟨q,t⟩,b⟩
  cases E : M.transition q (fun j => (b j).head) with
  | none => simp only [ddfHGForgo₃,ddfHGObserve₃,FixedBitMultitape.step,E,Option.map_none]
  | some z =>
    rcases z with ⟨r,row⟩
    simp only [ddfHGForgo₃,ddfHGObserve₃,FixedBitMultitape.step,E,Option.map_some]

private theorem ddfHGObserve_run₃ {Q S : Type} {N : Nat} [Finite S]
    (M : FixedBitMultitape Q N) (update : S → Q → Q → (Fin N → Bool) → S)
    (n : Nat) (c : FixedBitMultitape.Config (Q × S) N) :
    ddfHGForgo₃ ((ddfHGObserve₃ M update).run n c)=M.run n (ddfHGForgo₃ c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    have A : ddfHGForgo₃ ((ddfHGObserve₃ M update).advance c)=M.advance (ddfHGForgo₃ c) := by
      have K := ddfHGObserve_step₃ M update c
      cases E : (ddfHGObserve₃ M update).step c with
      | none =>
        have R : M.step (ddfHGForgo₃ c)=none := by
          rw [E,Option.map_none] at K
          exact K.symm
        simp only [FixedBitMultitape.advance,E,R,Option.getD_none]
      | some z =>
        have R : M.step (ddfHGForgo₃ c)=some (ddfHGForgo₃ z) := by
          rw [E,Option.map_some] at K
          exact K.symm
        simp only [FixedBitMultitape.advance,E,R,Option.getD_some]
    change ddfHGForgo₃ ((ddfHGObserve₃ M update).run n ((ddfHGObserve₃ M update).advance c))=
      M.run n (M.advance (ddfHGForgo₃ c))
    rw [ih,A]

private def ddfHGMonicUnitTag₃ {N : Nat} (P : ResidentTapeLanes 6 N)
    (t : Bool × Bool) (q _ : DenseMACUnframePhase) (h : Fin N → Bool) : Bool × Bool :=
  match q, macPackedRead (fun v => h (P.address (seedPort 0 v))) with
  | .copy, some (.data b) => (true,if t.1 then t.2 && !b else b)
  | _, _ => t

private def ddfHGMonicTrimTag₃ {N : Nat} (t : Bool × Bool)
    (q r : DdfBRFirstCutPhase₃) (_ : Fin N → Bool) : Bool × Bool :=
  match q,r with
  | .inr .eraseSep,.inr .eraseBits => (true,t.1)
  | _,_ => t

private def ddfHGMonicRole₃ (i : Fin 4) (v : Bool) :
    ((Bool × Bool) ⊕ (Fin 21 × Bool)) ⊕ Bool :=
  ![.inl (.inl (true,v)),.inl (.inl (false,v)),.inr v,.inl (.inr (17,v))] i

private def ddfHGMonicOwner₃ (k : Nat) :
    (((Bool × Bool) ⊕ (Fin 21 × Bool)) ⊕ Bool) → Fin (tapesR₀ k+1) :=
  Sum.elim (ddfBROwner₃ k) (ddfBRSetupBorrow₃ k 2)

private theorem ddfHGMonicOwnerOff₃ (k : Nat)
    (x : (Bool × Bool) ⊕ (Fin 21 × Bool)) (u : Bool) :
    ddfBROwner₃ k x ≠ ddfBRSetupBorrow₃ k 2 u := by
  intro E
  have B := ddfBRSetupBorrowVal₃ k 2 u
  have Small : (if u then 1 else 0 : Nat)≤1 := by cases u <;> decide
  rcases x with ⟨side,v⟩ | x
  · have Far : 3*engineSpan k+29≤(ddfBRSourcePair₃ k (side,v)).val := by
      simp only [ddfBRSourcePair₃,ddfR0Cmp_at₃]
      cases side <;> cases v
      · change 3*engineSpan k+29≤3*engineSpan k+29; omega
      · change 3*engineSpan k+29≤3*engineSpan k+30; omega
      · change 3*engineSpan k+29≤tapes₃ k+0
        simp only [tapes₃,tapes,tapeCount]; omega
      · change 3*engineSpan k+29≤tapes₃ k+1
        simp only [tapes₃,tapes,tapeCount]; omega
    change ddfBRSourcePair₃ k (side,v)=ddfBRSetupBorrow₃ k 2 u at E
    rw [E] at Far
    omega
  · have Low := ddfBRWorkPair_low₃ k x
    change ddfBRWorkPair₃ k x=ddfBRSetupBorrow₃ k 2 u at E
    rw [E] at Low
    omega

private theorem ddfHGMonicOwner_inj₃ (k : Nat) : Function.Injective (ddfHGMonicOwner₃ k) := by
  intro x y E
  rcases x with x | v <;> rcases y with y | u
  · exact congrArg Sum.inl (ddfBROwner_inj₃ k E)
  · exact (ddfHGMonicOwnerOff₃ k x u E).elim
  · exact (ddfHGMonicOwnerOff₃ k y v E.symm).elim
  · have H := congrArg Fin.val E
    change (ddfBRSetupBorrow₃ k 2 v).val=(ddfBRSetupBorrow₃ k 2 u).val at H
    rw [ddfBRSetupBorrowVal₃,ddfBRSetupBorrowVal₃] at H
    cases v <;> cases u <;>
      simp only [Bool.false_eq_true,ite_true,ite_false] at H <;> first | rfl | omega

private abbrev ddfHGMonicCutNumber₃ : Fin 8 ≃ Fin 4 × Bool :=
  ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.coldSubNumber

private def ddfHGMonicPorts₃ (k : Nat) : ResidentTapeLanes 8 (tapesR₀ k+1) :=
  macStaticLanes (fun j =>
    ddfHGMonicOwner₃ k
      (ddfHGMonicRole₃ (ddfHGMonicCutNumber₃ j).1 (ddfHGMonicCutNumber₃ j).2)) (by
    intro i j E
    apply ddfHGMonicCutNumber₃.injective
    exact (by decide : Function.Injective (fun r : Fin 4 × Bool => ddfHGMonicRole₃ r.1 r.2))
      (ddfHGMonicOwner_inj₃ k E))

private theorem ddfHGMonicPorts_at₃ (k : Nat) (i : Fin 4) (v : Bool) :
    (ddfHGMonicPorts₃ k).address (coldSubPort i v)=ddfHGMonicOwner₃ k (ddfHGMonicRole₃ i v) := by
  change ddfHGMonicOwner₃ k
    (ddfHGMonicRole₃ (ddfHGMonicCutNumber₃ (ddfHGMonicCutNumber₃.symm (i,v))).1
      (ddfHGMonicCutNumber₃ (ddfHGMonicCutNumber₃.symm (i,v))).2)=_
  rw [Equiv.apply_symm_apply]

private def ddfHGMonicAdmit₃ {Q : Type} : Q ⊕ (DenseMACUnframePhase × (Bool × Bool)) → Bool
  | .inr (.ready,(true,true)) => true
  | _ => false

private def warmDdfMonicParentFirstCut₃ {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  let U := ddfHGCDFirstRightPorts₃ k
  let P := ddfHGMonicPorts₃ k
  let A := macPaidThen (warmDdfFirstResidualLeftHGChildPositive₃ hk Hk)
    (ddfHGObserve₃ (residentTapeMachine U denseMACUnframe) (ddfHGMonicUnitTag₃ U))
    (fun q => match q with | .inr .ready => true | _ => false)
    (.copy,(false,false))
  macPaidThen A
    (ddfHGObserve₃ (denseMACBRFirstCutCore P) ddfHGMonicTrimTag₃)
    ddfHGMonicAdmit₃
    (.inl (.inl .seekTarget),(false,false))

private abbrev ddfHGBetaImage₃ :=
  ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeImg
private abbrev ddfHGBetaRaw₃ :=
  ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macRawCells
private abbrev ddfHGBetaMarks₃ :=
  ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macRecordCells
private abbrev ddfHGBetaMachine₃ {N : Nat} (P : ResidentTapeLanes 6 N) :=
  ddfHGObserve₃ (residentTapeMachine P denseMACUnframe) (ddfHGMonicUnitTag₃ P)

private def ddfHGBetaCell₃ (t : Bool × Bool) : PackedCell → Bool × Bool
  | .data b => (true,if t.1 then t.2 && !b else b)
  | .sep => t

-- One observer update, not another tape step. In .copy the old
-- unframer always takes a transition; otherwise the tag is inert.
private theorem ddfHGBetaAdvanceTag₃ {N : Nat} (P : ResidentTapeLanes 6 N)
    (z : FixedBitMultitape.Config (DenseMACUnframePhase × (Bool × Bool)) N) :
    ((ddfHGBetaMachine₃ P).advance z).1.2 =
      ddfHGMonicUnitTag₃ P z.1.2 z.1.1 z.1.1 (fun j => (z.2 j).head) := by
  rcases z with ⟨⟨q,t⟩,b⟩
  cases q with
  | copy =>
    cases E : macPackedRead (fun v => (b (P.address (seedPort 0 v))).head) with
    | none =>
      simp only [ddfHGBetaMachine₃,ddfHGObserve₃,ddfHGMonicUnitTag₃,FixedBitMultitape.advance,
        FixedBitMultitape.step,residentTapeMachine,denseMACUnframe,E,Option.map_some,Option.getD_some]
    | some x =>
      cases x <;>
        simp only [ddfHGBetaMachine₃,ddfHGObserve₃,ddfHGMonicUnitTag₃,FixedBitMultitape.advance,
          FixedBitMultitape.step,residentTapeMachine,denseMACUnframe,E,Option.map_some,Option.getD_some]
  | back =>
    cases E : (residentTapeMachine P denseMACUnframe).transition .back (fun j => (b j).head) with
    | none =>
      simp only [ddfHGBetaMachine₃,ddfHGObserve₃,ddfHGMonicUnitTag₃,FixedBitMultitape.advance,
        FixedBitMultitape.step,E,Option.map_none,Option.getD_none]
    | some x =>
      rcases x with ⟨q,row⟩
      simp only [ddfHGBetaMachine₃,ddfHGObserve₃,ddfHGMonicUnitTag₃,FixedBitMultitape.advance,
        FixedBitMultitape.step,E,Option.map_some,Option.getD_some]
  | ready => rfl

private theorem ddfHGBetaAdvanceView₃ {N : Nat} (P : ResidentTapeLanes 6 N)
    (z : FixedBitMultitape.Config (DenseMACUnframePhase × (Bool × Bool)) N) :
    residentTapeView P (ddfHGForgo₃ ((ddfHGBetaMachine₃ P).advance z))=
      denseMACUnframe.advance (residentTapeView P (ddfHGForgo₃ z)) := by
  have H := ddfHGObserve_run₃ (residentTapeMachine P denseMACUnframe) (ddfHGMonicUnitTag₃ P) 1 z
  change ddfHGForgo₃ ((ddfHGBetaMachine₃ P).advance z) =
    (residentTapeMachine P denseMACUnframe).advance (ddfHGForgo₃ z) at H
  rw [H]
  exact (residentTapeAdvance P denseMACUnframe _).1

-- The only induction over the input packet: the projected old copy
-- step advances actual resident heads, and the same row updates the tag.
private theorem ddfHGBetaCopyTag₃ {N : Nat} (P : ResidentTapeLanes 6 N)
    (cells tail l : List PackedCell) (raw count : List Bool) (t : Bool × Bool)
    (bank : Fin N → Tape Bool)
    (On : residentTapeView P (.copy,bank)=
      ddfHGBetaImage₃ .copy false ⟨l,cells++tail⟩ ⟨raw,[]⟩ ⟨count,[]⟩) :
    ((ddfHGBetaMachine₃ P).run cells.length ((.copy,t),bank)).1.2=
      cells.foldl ddfHGBetaCell₃ t := by
  induction cells generalizing l raw count t bank with
  | nil => rfl
  | cons x cells ih =>
    let O := ddfHGBetaMachine₃ P
    let u := O.advance ((.copy,t),bank)
    have V := ddfHGBetaAdvanceView₃ P ((.copy,t),bank)
    change residentTapeView P (ddfHGForgo₃ u)=denseMACUnframe.advance
      (residentTapeView P (.copy,bank)) at V
    rw [On,List.cons_append,
      (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeCopy)] at V
    have Q : u.1.1=.copy := congrArg Prod.fst V
    have Read : macPackedRead (fun v => (bank (P.address (seedPort 0 v))).head)=some x := by
      have R := congrArg
        (fun z : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
          macPackedRead (fun v => (z.2 (seedPort 0 v)).head)) On
      exact R.trans ((ddfHGCDFirstRead .copy false ⟨l,(x::cells)++tail⟩
        ⟨raw,[]⟩ ⟨count,[]⟩).trans rfl)
    have F : u.1.2=ddfHGBetaCell₃ t x := by
      dsimp only [u,O]
      rw [ddfHGBetaAdvanceTag₃]
      cases x <;> simp only [ddfHGMonicUnitTag₃,Read,ddfHGBetaCell₃]
    have U : u=((.copy,ddfHGBetaCell₃ t x),u.2) :=
      Prod.ext (Prod.ext Q F) rfl
    change residentTapeView P (u.1.1,u.2)=_ at V
    rw [Q] at V
    change (O.run cells.length u).1.2=cells.foldl ddfHGBetaCell₃ (ddfHGBetaCell₃ t x)
    rw [U]
    exact ih (x::l) (ddfHGBetaRaw₃ [x]++raw) (ddfHGBetaMarks₃ [x]++count)
      (ddfHGBetaCell₃ t x) u.2 V

private theorem ddfHGBetaBackNeverCopy₃ (h : Fin 6 → Bool) (row : Row 6) :
    denseMACUnframe.transition .back h ≠ some (.copy,row) := by
  intro E
  simp only [denseMACUnframe] at E
  split at E
  · cases E
  · split at E
    · split at E <;> cases E
    · split at E <;> cases E
    · cases E

private theorem ddfHGBetaReturnTag₃ {N : Nat} (P : ResidentTapeLanes 6 N) (n : Nat)
    (z : FixedBitMultitape.Config (DenseMACUnframePhase × (Bool × Bool)) N)
    (H : z.1.1≠.copy) :
    ((ddfHGBetaMachine₃ P).run n z).1.2=z.1.2 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    let O := ddfHGBetaMachine₃ P
    have Keep : (O.advance z).1.2=z.1.2 := by
      dsimp only [O]
      rw [ddfHGBetaAdvanceTag₃]
      cases E : z.1.1 with
      | copy => exact (H E).elim
      | back => rfl
      | ready => rfl
    have Away : (O.advance z).1.1≠.copy := by
      have V := congrArg Prod.fst (ddfHGBetaAdvanceView₃ P z)
      change (O.advance z).1.1 =
        (denseMACUnframe.advance (residentTapeView P (ddfHGForgo₃ z))).1 at V
      rw [V]
      rcases z with ⟨⟨q,t⟩,b⟩
      cases q with
      | copy => exact (H rfl).elim
      | ready => change DenseMACUnframePhase.ready ≠ .copy; decide
      | back =>
        let h := fun j : Fin 6 => (b (P.address j)).head
        change (denseMACUnframe.advance (.back,fun j => b (P.address j))).1 ≠ .copy
        cases E : denseMACUnframe.transition .back h with
        | none =>
          have Tr : denseMACUnframe.transition .back (fun j => (b (P.address j)).head)=none := E
          simpa only [FixedBitMultitape.advance,FixedBitMultitape.step,Tr,Option.map_none,
            Option.getD_none] using (by decide : DenseMACUnframePhase.back ≠ .copy)
        | some x =>
          rcases x with ⟨q,row⟩
          have Basis : q≠.copy := by
            intro Eq
            subst q
            exact ddfHGBetaBackNeverCopy₃ h row E
          have Tr : denseMACUnframe.transition .back (fun j => (b (P.address j)).head)=some (q,row) := E
          simpa only [FixedBitMultitape.advance,FixedBitMultitape.step,Tr,Option.map_some,
            Option.getD_some,Prod.fst] using Basis
    change (O.run n (O.advance z)).1.2=z.1.2
    exact (ih (O.advance z) Away).trans Keep

private theorem ddfHGBetaSeenTail₃ (bits : List Bool) (ok : Bool) :
    (bits.map PackedCell.data).foldl ddfHGBetaCell₃ (true,ok)=
      (true,ok && !(bits.any id)) := by
  induction bits generalizing ok with
  | nil => cases ok <;> rfl
  | cons b bits ih =>
    cases b <;> cases ok <;> simp [ddfHGBetaCell₃,ih]

private theorem ddfHGBetaWholeValue₃ (bits : List Bool) (Nonempty : bits≠[]) :
    (packet bits).foldl ddfHGBetaCell₃ (false,false)=
      (true,decide (represented id bits=1)) := by
  cases bits with
  | nil => exact (Nonempty rfl).elim
  | cons b bits =>
    simp only [packet,List.foldl_append,List.map_cons,List.foldl_cons,ddfHGBetaCell₃,Bool.false_eq_true,
      ite_false,List.foldl_nil,ddfHGBetaSeenTail₃]
    cases b with
    | false =>
      have F : represented id (false::bits)≠1 := by
        change 0+2*represented id bits≠1
        omega
      simp only [F,decide_false,Bool.false_and]
    | true =>
      have Z :=
        (ddf_on_origin FactorizationAlgebra.PublicHigherDerivativeTrim
          PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim.any_id_zero) bits
      have Eq : represented id (true::bits)=1 ↔ represented id bits=0 := by
        change 1+2*represented id bits=1 ↔ represented id bits=0
        omega
      cases H : bits.any id with
      | false => simp only [Bool.not_false,Bool.true_and,Eq,(Z.mp H),decide_true]
      | true =>
        have N : represented id bits≠0 := by
          intro K
          have Bad := Z.mpr K
          rw [H] at Bad
          cases Bad
        simp only [Bool.not_true,Bool.true_and,Eq,N,decide_false]

-- No new measured stage. Relabel the old actually reached j, from
-- the same source bank to the same out bank.
private theorem ddfHGBetaSingletonAtHalt₃ {p N : Nat} [Fact p.Prime]
    (P : ResidentTapeLanes 6 N) (b out : Fin N → Tape Bool) (pre : List PackedCell)
    (β : ZMod p) (j : Nat)
    (Source : ∀ v, b (P.address (seedPort 0 v))=macPackedTape ⟨pre,ddfLeftHGPad [β]⟩ v)
    (Blank : ∀ i : Fin 3, i≠0 → ∀ v, b (P.address (seedPort i v))=seedPlace ⟨[],[]⟩ v)
    (Clock : j≤2*(PublicNonmonicPowerIngress.mountedWidth p+2))
    (Old : (residentTapeMachine P denseMACUnframe).runToHalt j (.copy,b)=some (j,(.ready,out))) :
    (ddfHGBetaMachine₃ P).runToHalt j ((.copy,(false,false)),b)=
      some (j,((.ready,(true,decide (β=1))),out)) := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let bits := canonicalBits w β.val
  let cs := packet bits
  let M := residentTapeMachine P denseMACUnframe
  let O := ddfHGBetaMachine₃ P
  let s : FixedBitMultitape.Config (DenseMACUnframePhase × (Bool × Bool)) N :=
    ((.copy,(false,false)),b)
  let z := O.run j s
  have CLen : cs.length=w+1 := by
    simp only [cs,bits,packet,List.length_append,List.length_map,List.length_singleton,
      canonicalBits_length]
  have Init : residentTapeView P (.copy,b)=
      ddfHGBetaImage₃ .copy false ⟨pre,cs⟩ ⟨[],[]⟩ ⟨[],[]⟩ := by
    refine Prod.ext rfl ((ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.frameExt) fun i v => ?_)
    change b (P.address (seedPort i v))=_
    rw [(ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeAt)]
    fin_cases i
    · change b (P.address (seedPort 0 v))=macPackedTape ⟨pre,cs⟩ v
      simpa only [cs,bits,w,ddfLeftHGPad_single,ddfLeftHGWord] using Source v
    · exact Blank 1 (by decide) v
    · exact Blank 2 (by decide) v
  let x := O.run cs.length s
  have Fold : x.1.2=cs.foldl ddfHGBetaCell₃ (false,false) := by
    exact ddfHGBetaCopyTag₃ P cs [] pre [] [] (false,false) b
      (by simpa only [List.append_nil] using Init)
  have PI (n : Nat) : ddfHGForgo₃ (O.run n s)=M.run n (.copy,b) :=
    ddfHGObserve_run₃ M (ddfHGMonicUnitTag₃ P) n s
  have XV : residentTapeView P (ddfHGForgo₃ x)=
      ddfHGBetaImage₃ .copy false ⟨cs.reverse++pre,[]⟩
        ⟨(ddfHGBetaRaw₃ cs).reverse,[]⟩ ⟨(ddfHGBetaMarks₃ cs).reverse,[]⟩ := by
    rw [show ddfHGForgo₃ x=M.run cs.length (.copy,b) from PI _,
      (residentTapeRun P denseMACUnframe (.copy,b) cs.length).1,Init]
    simpa only [List.append_nil] using
      (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeCopies)
        cs pre [] []
  have XQ : x.1.1=.copy := congrArg Prod.fst XV
  have XR : macPackedRead (fun v => (x.2 (P.address (seedPort 0 v))).head)=none := by
    exact (congrArg (fun c : FixedBitMultitape.Config DenseMACUnframePhase 6 =>
      macPackedRead (fun v => (c.2 (seedPort 0 v)).head)) XV).trans
      ((ddfHGCDFirstRead .copy false ⟨cs.reverse++pre,[]⟩
        ⟨(ddfHGBetaRaw₃ cs).reverse,[]⟩ ⟨(ddfHGBetaMarks₃ cs).reverse,[]⟩).trans rfl)
  let y := O.advance x
  have YQ : y.1.1=.back := by
    have V := ddfHGBetaAdvanceView₃ P x
    rw [XV,(ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macUnframeTurn)] at V
    exact congrArg Prod.fst V
  have YF : y.1.2=x.1.2 := by
    dsimp only [y,O]
    rw [ddfHGBetaAdvanceTag₃]
    simp only [ddfHGMonicUnitTag₃,XQ,XR]
  have YRun : O.run (cs.length+1) s=y := by
    rw [FixedBitMultitape.run_add]
    rfl
  have Budget : 2*(w+2)=(cs.length+1)+(cs.length+1) := by rw [CLen]; omega
  have BudgetFlag : (O.run (2*(w+2)) s).1.2=x.1.2 := by
    rw [Budget,FixedBitMultitape.run_add,YRun]
    exact (ddfHGBetaReturnTag₃ P _ y (by rw [YQ]; decide)).trans YF
  have Pos : bits≠[] := by
    intro E
    have L := congrArg List.length E
    simp only [bits,canonicalBits_length,List.length_nil] at L
    change PublicFactorInputCodec.rawWidth p+1=0 at L
    omega
  have Dec := ddfHGBetaWholeValue₃ bits Pos
  have Vβ : represented id bits=β.val :=
    PublicFactorOutputCodec.readCanonicalBits w β.val
      ((ZMod.val_lt β).trans (PublicNonmonicPowerIngress.mountedWidth_fits p))
  have V1 : (1 : ZMod p).val=1 :=
    (ZMod.val_one_eq_one_mod p).trans (Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt)
  have BV : β.val=1 ↔ β=1 :=
    ⟨fun h => ZMod.val_injective p (h.trans V1.symm),fun h => h ▸ V1⟩
  have Decision : decide (represented id bits=1)=decide (β=1) :=
    decide_eq_decide.mpr ((show represented id bits=1 ↔ β.val=1 by rw [Vβ]).trans BV)
  rw [Decision] at Dec
  have ExactFlag : (O.run (2*(w+2)) s).1.2=(true,decide (β=1)) :=
    BudgetFlag.trans (Fold.trans Dec)

  obtain ⟨At,Stop,Live⟩ := M.runToHalt_spec _ _ _ _ Old
  have Seen : ddfHGForgo₃ z=(.ready,out) := (PI j).trans At
  have ZStop : O.step z=none := by
    have K := ddfHGObserve_step₃ M (ddfHGMonicUnitTag₃ P) z
    change (O.step z).map ddfHGForgo₃=M.step (ddfHGForgo₃ z) at K
    rw [Seen,Stop] at K
    exact Option.map_eq_none_iff.mp K
  have Freeze (k : Nat) : O.run k z=z := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [FixedBitMultitape.run,show O.advance z=z by
        simp only [FixedBitMultitape.advance,ZStop,Option.getD_none],ih]
  have Same : O.run (2*(w+2)) s=z := by
    have Bound : j≤2*(w+2) := Clock
    rw [show 2*(w+2)=j+(2*(w+2)-j) from by omega,FixedBitMultitape.run_add]
    exact Freeze _
  have ZFlag : z.1.2=(true,decide (β=1)) := Same ▸ ExactFlag
  have SeenTag := congrArg Prod.fst Seen
  have SeenBank := congrArg Prod.snd Seen
  have ZEq : z=((.ready,(true,decide (β=1))),out) :=
    Prod.ext (Prod.ext SeenTag ZFlag) SeenBank
  have HLive : warmSweepLive O j s z := by
    refine ⟨rfl,fun i hi Dead => Live i hi ?_⟩
    have K := ddfHGObserve_step₃ M (ddfHGMonicUnitTag₃ P) (O.run i s)
    change (O.step (O.run i s)).map ddfHGForgo₃=M.step (ddfHGForgo₃ (O.run i s)) at K
    rw [PI i,Dead,Option.map_none] at K
    exact K.symm
  exact (warmSweep_firstHalt O s z j HLive ZStop).trans
    (congrArg (fun u => some (j,u)) ZEq)

private abbrev ddfHGTrimImage₃ :=
  ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macTailImage
private abbrev ddfHGTrimGood₃ :=
  ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macTailGood
private abbrev ddfHGTrimMachine₃ {N : Nat} (P : ResidentTapeLanes 8 N) :=
  ddfHGObserve₃ (denseMACBRFirstCutCore P) ddfHGMonicTrimTag₃

private def ddfHGTrimSep₃ : PackedCell → Bool
  | .sep => true
  | .data _ => false

private def ddfHGTrimCount₃ (s : PublicHigherDerivativeTrim.Trim) : Nat :=
  s.word.past.countP ddfHGTrimSep₃ + s.word.rest.countP ddfHGTrimSep₃

private def ddfHGTrimHit₃ : PublicHigherDerivativeTrim.Phase →
    PublicHigherDerivativeTrim.Phase → Nat
  | .eraseSep,.eraseBits => 1
  | _,_ => 0

private def ddfHGTrimFlags₃ (n : Nat) : Bool × Bool :=
  (decide (1≤n),decide (2≤n))

-- This is just the old Trim transition's separator-count projection.
-- Moving a separator between past/rest does not erase it.
set_option linter.unusedSimpArgs false in
private theorem ddfHGTrimCountStep₃ (s : PublicHigherDerivativeTrim.Trim) :
    let t := (PublicRemainderDecision.tailTick s).1
    ddfHGTrimCount₃ s=ddfHGTrimCount₃ t+ddfHGTrimHit₃ s.phase t.phase := by
  rcases s with ⟨q,⟨l,r⟩⟩
  cases q <;> cases l <;> cases r <;>
    (try cases ‹PackedCell›) <;> (try cases ‹PackedCell›) <;>
    (repeat first | cases ‹Bool›)
  all_goals
    simp [ddfHGTrimCount₃,ddfHGTrimHit₃,ddfHGTrimSep₃,PublicRemainderDecision.tailTick,
      PublicRemainderDecision.erased,PublicHigherDerivativeTrim.trimTick,List.countP_cons]
  all_goals
    first
    | omega
    | split <;> simp_all [ddfHGTrimCount₃,ddfHGTrimHit₃,ddfHGTrimSep₃,List.countP_cons]

private theorem ddfHGTrimFlagsStep₃ (n : Nat) (q r : PublicHigherDerivativeTrim.Phase)
    {N : Nat} (h : Fin N → Bool) :
    ddfHGMonicTrimTag₃ (ddfHGTrimFlags₃ n) (.inr q) (.inr r) h=
      ddfHGTrimFlags₃ (n+ddfHGTrimHit₃ q r) := by
  have P : 1≤n+1 := by omega
  have Q : 2≤n+1 ↔ 1≤n := by omega
  cases q <;> cases r <;>
    simp [ddfHGMonicTrimTag₃,ddfHGTrimFlags₃,ddfHGTrimHit₃,P,Q]

private theorem ddfHGTrimSameTag₃ {N : Nat} (t : Bool × Bool) (q : DdfBRFirstCutPhase₃)
    (h : Fin N → Bool) :
    ddfHGMonicTrimTag₃ t q q h=t := by
  cases q with
  | inl a => rfl
  | inr a => cases a <;> rfl

private theorem ddfHGTrimAdvanceTag₃ {N : Nat} (P : ResidentTapeLanes 8 N)
    (z : FixedBitMultitape.Config (DdfBRFirstCutPhase₃ × (Bool × Bool)) N) :
    ((ddfHGTrimMachine₃ P).advance z).1.2=
      ddfHGMonicTrimTag₃ z.1.2 z.1.1
        ((denseMACBRFirstCutCore P).advance (ddfHGForgo₃ z)).1
        (fun j => (z.2 j).head) := by
  rcases z with ⟨⟨q,t⟩,b⟩
  cases E : (denseMACBRFirstCutCore P).transition q (fun j => (b j).head) with
  | none =>
    simp only [ddfHGTrimMachine₃,ddfHGObserve₃,ddfHGForgo₃,FixedBitMultitape.advance,
      FixedBitMultitape.step,E,Option.map_none,Option.getD_none,ddfHGTrimSameTag₃]
  | some x =>
    rcases x with ⟨r,row⟩
    simp only [ddfHGTrimMachine₃,ddfHGObserve₃,ddfHGForgo₃,FixedBitMultitape.advance,
      FixedBitMultitape.step,E,Option.map_some,Option.getD_some]

-- Old *joined* cut on its right branch: same physical tail step.
private theorem ddfHGTrimOldRight₃ {N : Nat} (P : ResidentTapeLanes 8 N)
    (q : PublicHigherDerivativeTrim.Phase) (b : Fin N → Tape Bool) :
    let u := (residentTapeMachine (coldSubTargetPorts P) denseMACTail).advance (q,b)
    (denseMACBRFirstCutCore P).advance (.inr q,b)=(.inr u.1,u.2) := by
  let R := residentTapeMachine (coldSubTargetPorts P) denseMACTail
  have E : (denseMACBRFirstCutCore P).step (.inr q,b)=
      (R.step (q,b)).map (fun c => (.inr c.1,c.2)) := by
    simp only [denseMACBRFirstCutCore,macPaidTrim,FixedBitMultitape.step,R,Option.map_map]
    rfl
  change (denseMACBRFirstCutCore P).advance (.inr q,b)=
    (.inr (R.advance (q,b)).1,(R.advance (q,b)).2)
  cases S : R.step (q,b) <;>
    simp only [FixedBitMultitape.advance,E,S,Option.map_none,Option.map_some,
      Option.getD_none,Option.getD_some]

-- Follow the already proved old local tape image, keeping its single
-- separator measure as proof state; no ghost machine/duplicate trace.
private theorem ddfHGTrimTrackCensus₃ {N : Nat} (P : ResidentTapeLanes 8 N) (n C : Nat)
    (z : FixedBitMultitape.Config (DdfBRFirstCutPhase₃ × (Bool × Bool)) N)
    (s : PublicHigherDerivativeTrim.Trim)
    (Q : z.1.1=.inr s.phase) (G : ddfHGTrimGood₃ s)
    (On : residentTapeView (coldSubTargetPorts P) (s.phase,z.2)=ddfHGTrimImage₃ s)
    (Fit : ddfHGTrimCount₃ s≤C) (Flag : z.1.2=ddfHGTrimFlags₃ (C-ddfHGTrimCount₃ s)) :
    let x := (execute PublicRemainderDecision.tailTick n s).1
    let u := (ddfHGTrimMachine₃ P).run n z
    u.1.1=.inr x.phase ∧ residentTapeView (coldSubTargetPorts P) (x.phase,u.2)=ddfHGTrimImage₃ x ∧
      u.1.2=ddfHGTrimFlags₃ (C-ddfHGTrimCount₃ x) := by
  induction n generalizing z s with
  | zero => exact ⟨Q,On,Flag⟩
  | succ n ih =>
    let O := ddfHGTrimMachine₃ P
    let A := denseMACBRFirstCutCore P
    let ports := coldSubTargetPorts P
    let W := (residentTapeMachine ports denseMACTail).advance (s.phase,z.2)
    let t := (PublicRemainderDecision.tailTick s).1
    let v := O.advance z
    have Project := ddfHGObserve_run₃ A (ddfHGMonicTrimTag₃ (N:=N)) 1 z
    change ddfHGForgo₃ v=A.advance (z.1.1,z.2) at Project
    have Adv : A.advance (z.1.1,z.2)=(.inr W.1,W.2) := by
      rw [Q]
      exact ddfHGTrimOldRight₃ P s.phase z.2
    rw [Adv] at Project
    have M := (ddf_on_origin CSLibDenseMACPrefix
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macTailStep) s G
    have WV : residentTapeView ports W=ddfHGTrimImage₃ t :=
      (residentTapeAdvance ports denseMACTail (s.phase,z.2)).1.trans
        ((congrArg denseMACTail.advance On).trans M.1)
    have WT : W.1=t.phase := congrArg Prod.fst WV
    have VQ : v.1.1=.inr t.phase :=
      (congrArg Prod.fst Project).trans (congrArg Sum.inr WT)
    have VOn : residentTapeView ports (t.phase,v.2)=ddfHGTrimImage₃ t := by
      have B : v.2=W.2 := congrArg Prod.snd Project
      rw [B,←WT]
      exact WV
    have Count : ddfHGTrimCount₃ s=ddfHGTrimCount₃ t+ddfHGTrimHit₃ s.phase t.phase :=
      ddfHGTrimCountStep₃ s
    have TF : ddfHGTrimCount₃ t≤C := by omega
    have VF : v.1.2=ddfHGTrimFlags₃ (C-ddfHGTrimCount₃ t) := by
      have OldQ : (A.advance (ddfHGForgo₃ z)).1=.inr t.phase :=
        (congrArg Prod.fst Adv).trans (congrArg Sum.inr WT)
      have F := ddfHGTrimAdvanceTag₃ P z
      rw [Q,OldQ,Flag,ddfHGTrimFlagsStep₃] at F
      have E : (C-ddfHGTrimCount₃ s)+ddfHGTrimHit₃ s.phase t.phase=C-ddfHGTrimCount₃ t := by omega
      exact F.trans (congrArg ddfHGTrimFlags₃ E)
    simpa only [FixedBitMultitape.run,execute.eq_2,t,v,O] using
      ih v t VQ M.2 VOn TF VF

private theorem ddfHGTrimSepPacket₃ (bs : List Bool) :
    (packet bs).countP ddfHGTrimSep₃=1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change (.data b::packet bs).countP ddfHGTrimSep₃=1
    simpa only [List.countP_cons,ddfHGTrimSep₃,Bool.false_eq_true,ite_false,Nat.add_zero] using ih

private theorem ddfHGTrimSepPad₃ {p : Nat} [Fact p.Prime] (xs : List (ZMod p)) :
    (ddfLeftHGPad xs).countP ddfHGTrimSep₃=xs.length := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [ddfLeftHGPad_cons,List.countP_append,ddfHGTrimSepPacket₃,ih,List.length_cons]
    omega

private theorem ddfHGTrimSaturated₃ {N : Nat} (P : ResidentTapeLanes 8 N)
    (n : Nat) (z : FixedBitMultitape.Config (DdfBRFirstCutPhase₃ × (Bool × Bool)) N)
    (F : z.1.2=(true,true)) :
    ((ddfHGTrimMachine₃ P).run n z).1.2=(true,true) := by
  induction n generalizing z with
  | zero => exact F
  | succ n ih =>
    apply ih
    rw [ddfHGTrimAdvanceTag₃,F]
    have K (a b : DdfBRFirstCutPhase₃) (h : Fin N → Bool) :
        ddfHGMonicTrimTag₃ (true,true) a b h=(true,true) := by
      cases a with
      | inl a => rfl
      | inr a =>
        cases b with
        | inl b => cases a <;> rfl
        | inr b => cases a <;> cases b <;> rfl
    exact K _ _ _

/- Actual tail inlet. The suffix [c,0] is made by the two current
   coefficients of the single subtraction; it is not separately mounted. -/
private theorem ddfHGQ0TailRead₃ {p N : Nat} [Fact p.Prime]
    (P : ResidentTapeLanes 8 N) (pre : List (ZMod p)) (c : ZMod p)
    (z : FixedBitMultitape.Config (DdfBRFirstCutPhase₃ × (Bool × Bool)) N)
    (Q : z.1.1=.inr .tail) (Flag : z.1.2=(false,false))
    (On : ∀ v, z.2 ((coldSubTargetPorts P).address (finTwoEquiv.symm v))=
      (macPackedTape ⟨(ddfLeftHGPad ((pre++[c])++[0])).reverse,[]⟩ v).move .left) :
    ∃ n, ∀ extra, ((ddfHGTrimMachine₃ P).run (n+extra) z).1.2=
      (true,decide (c=0)) := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let src : PublicHigherDerivativeTrim.Trim :=
    ⟨.tail,⟨(ddfLeftHGPad ((pre++[c])++[0])).reverse,[]⟩⟩
  let C := pre.length+2
  have Origin : ddfHGTrimCount₃ src=C := by
    simp [src,C,ddfHGTrimCount₃,ddfHGTrimSepPad₃]
  have Image : residentTapeView (coldSubTargetPorts P) (src.phase,z.2)=ddfHGTrimImage₃ src :=
    (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macTailBoardImage)
      (coldSubTargetPorts P) z.2 src.word On
  have Pos : 0<w := by change 0<PublicFactorInputCodec.rawWidth p+1; omega
  have Boundary : PublicHigherDerivativeTrim.boundary (ddfLeftHGPad pre).reverse=true :=
    (ddf_on_origin FactorizationAlgebra.PublicHigherDerivativeTrim
      PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim.padded_boundary) pre
  have ZeroWord : ddfLeftHGPad [(0 : ZMod p)]=PublicHigherDerivativeTrim.zeroSuffix w 1 := by
    have H : ddfLeftHGPad (List.replicate 1 (0 : ZMod p))=PublicHigherDerivativeTrim.zeroSuffix w 1 :=
      (ddf_on_origin FactorizationAlgebra.PublicHigherDerivativeTrim
        PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim.padded_zeros) 1
    simpa only [List.replicate_one] using H
  have All (n : Nat) := ddfHGTrimTrackCensus₃ P n C z src Q rfl Image
    Origin.le (by rw [Flag,Origin,Nat.sub_self]; rfl)
  let A := ddfLeftHGPad pre
  by_cases Z : c=0
  · subst c
    let n := 2*PublicHigherDerivativeTrim.zeroCost w
    let dst : PublicHigherDerivativeTrim.Trim := ⟨.tail,⟨A.reverse,[]⟩⟩
    have Pad : ddfLeftHGPad ((pre++[0])++[(0 : ZMod p)])=
        A++PublicHigherDerivativeTrim.zeroSuffix w 2 := by
      rw [ddfHGChildRestorePadAppend,ddfHGChildRestorePadAppend,ZeroWord]
      simp only [A,PublicHigherDerivativeTrim.zeroSuffix,List.nil_append,List.append_assoc]
    have Run : execute PublicRemainderDecision.tailTick n src=(dst,[]) := by
      apply (ddf_on_origin FactorizationAlgebra.PublicRemainderDecision
        PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision.tailLift)
      · simpa only [src,dst,n,Pad,List.reverse_append] using
          PublicHigherDerivativeTrim.removeZeros w 2 A.reverse Pos Boundary
      · intro B; cases B
    have Hit := (All n).2.2
    rw [Run] at Hit
    have Count : ddfHGTrimCount₃ dst=pre.length := by
      simp only [dst,ddfHGTrimCount₃,List.countP_reverse,List.countP_nil,Nat.add_zero,A,ddfHGTrimSepPad₃]
    rw [Count,show C-pre.length=2 by dsimp [C]; omega] at Hit
    refine ⟨n,fun extra => ?_⟩
    rw [FixedBitMultitape.run_add]
    simpa using ddfHGTrimSaturated₃ P extra _
      (show ((ddfHGTrimMachine₃ P).run n z).1.2=(true,true) from Hit)
  · let bs := canonicalBits w c.val
    let n := PublicRemainderDecision.tailCost w A.length 1
    let dst : PublicHigherDerivativeTrim.Trim := ⟨.done,⟨[],A++packet bs⟩⟩
    have Pad : ddfLeftHGPad ((pre++[c])++[0])=
        (A++packet bs)++PublicHigherDerivativeTrim.zeroSuffix w 1 := by
      rw [ddfHGChildRestorePadAppend,ddfHGChildRestorePadAppend,ddfLeftHGPad_single,ZeroWord]; rfl
    have NZ : bs.any id=true :=
      (ddf_on_origin FactorizationAlgebra.PublicHigherDerivativeTrim
        PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim.a_bits_nz) c Z
    have Run : execute PublicRemainderDecision.tailTick n src=(dst,[]) := by
      simpa only [src,dst,Pad,n] using
        PublicRemainderDecision.tail_keep w 1 A bs (canonicalBits_length _ _) Pos Boundary NZ
    obtain ⟨Done,_,Hit⟩ := All n
    rw [Run] at Done Hit
    have Count : ddfHGTrimCount₃ dst=pre.length+1 := by
      simp only [dst,ddfHGTrimCount₃,List.countP_nil,Nat.zero_add,List.countP_append,
        ddfHGTrimSepPacket₃,A,ddfHGTrimSepPad₃]
    rw [Count,show C-(pre.length+1)=1 by dsimp [C]; omega] at Hit
    let q := (ddfHGTrimMachine₃ P).run n z
    have Stop : (ddfHGTrimMachine₃ P).step q=none := by
      have Tag : q.1.1=.inr .done := Done
      have Cold : q=((.inr .done,q.1.2),q.2) := Prod.ext (Prod.ext Tag rfl) rfl
      rw [Cold]; rfl
    have Freeze (m : Nat) : (ddfHGTrimMachine₃ P).run m q=q := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [FixedBitMultitape.run,show (ddfHGTrimMachine₃ P).advance q=q by
          simp only [FixedBitMultitape.advance,Stop,Option.getD_none],ih]
    refine ⟨n,fun extra => ?_⟩
    rw [FixedBitMultitape.run_add,show (ddfHGTrimMachine₃ P).run n z=q from rfl,Freeze]
    simpa [ddfHGTrimFlags₃,Z] using Hit

private abbrev ddfHGTrimAlignedSub₃ {N : Nat} (P : ResidentTapeLanes 8 N) :=
  (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseMACBRAlignedSub) P
private abbrev ddfHGTrimProbe₃ {N : Nat} (P : ResidentTapeLanes 2 N) (b : Fin N → Tape Bool) :=
  (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macLeftProbe) P b

-- This is the actual first-cut result. The ready subtraction is the
-- First/OnZ pair inside the shared existing core proof, not another inlet program.
private theorem ddfHGQ0CutSameStop₃ {p N : Nat} [Fact p.Prime]
    (P : ResidentTapeLanes 8 N) (b : Fin N → Tape Bool) (pre : List (ZMod p))
    (c : ZMod p) (i j : Nat)
    (mid : FixedBitMultitape.Config (PublicRemainderCancel.AlignMode ⊕ ColdPackedSubPhase) N)
    (out : FixedBitMultitape.Config DdfBRFirstCutPhase₃ N)
    (First : (ddfHGTrimAlignedSub₃ P).runToHalt i (.inl .seekTarget,b)=some (i,mid))
    (Ready : mid.1=.inr .ready)
    (OnZ : ∀ v, mid.2 ((coldSubTargetPorts P).address (finTwoEquiv.symm v))=
      macPackedTape ⟨(ddfLeftHGPad ((pre++[c])++[0])).reverse,[]⟩ v)
    (Old : (denseMACBRFirstCutCore P).runToHalt j (.inl (.inl .seekTarget),b)=some (j,out)) :
    (ddfHGTrimMachine₃ P).runToHalt j ((.inl (.inl .seekTarget),(false,false)),b)=
      some (j,((out.1,(true,decide (c=0))),out.2)) := by
  let A := ddfHGTrimAlignedSub₃ P
  let O := ddfHGTrimMachine₃ P
  let M := denseMACBRFirstCutCore P
  let T := coldSubTargetPorts P
  let emb (a : FixedBitMultitape.Config (PublicRemainderCancel.AlignMode ⊕ ColdPackedSubPhase) N) :
      FixedBitMultitape.Config (DdfBRFirstCutPhase₃ × (Bool × Bool)) N :=
    ((.inl a.1,(false,false)),a.2)
  let src := emb (.inl .seekTarget,b)
  let entry : FixedBitMultitape.Config (DdfBRFirstCutPhase₃ × (Bool × Bool)) N :=
    ((.inr .tail,(false,false)),ddfHGTrimProbe₃ T mid.2)
  obtain ⟨In,Idle,WasLive⟩ := A.runToHalt_spec _ _ _ _ First
  have Follow {u v} (H : A.step u=some v) : O.step (emb u)=some (emb v) := by
    rcases u with ⟨q,bank⟩
    cases E : A.transition q (fun k => (bank k).head) with
    | none => simp only [FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at H
    | some x =>
      rcases x with ⟨r,row⟩
      simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at H
      rw [←H]
      change (O.transition (.inl q,(false,false)) (fun k => (bank k).head)).map _=_
      have E' : (ddfHGTrimAlignedSub₃ P).transition q (fun k => (bank k).head)=some (r,row) := E
      simp only [O,ddfHGObserve₃,denseMACBRFirstCutCore,macPaidTrim,
        E',Option.map_some,ddfHGMonicTrimTag₃,emb]
  have Prefix := ddfHGLiftLive₃ A O emb (fun E => Follow E) ⟨In,WasLive⟩
  have No : (ddfHGTrimAlignedSub₃ P).transition mid.1 (fun k => (mid.2 k).head)=none :=
    Option.map_eq_none_iff.mp Idle
  have Gate : O.advance (emb mid)=entry := by
    have Go :
      (ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macBRSubReady)
        mid.1=true := by rw [Ready]; rfl
    simp only [O,ddfHGObserve₃,denseMACBRFirstCutCore,macPaidTrim,emb,
      FixedBitMultitape.advance,FixedBitMultitape.step,No,Go,ite_true,Option.map_some,
      Option.getD_some,ddfHGMonicTrimTag₃]
    refine Prod.ext rfl (funext fun k => ?_)
    change _ = (if (T.select k).isSome then (mid.2 k).move .left else mid.2 k)
    by_cases J : (T.select k).isSome <;> simp [T,J,Tape.write_self]
  have Enter : O.run (i+1) src=entry := by
    change O.run (i+1) (emb (.inl .seekTarget,b))=entry
    rw [FixedBitMultitape.run_add,Prefix.1]
    exact Gate
  have Phys (v : Bool) : entry.2 (T.address (finTwoEquiv.symm v))=
      (macPackedTape ⟨(ddfLeftHGPad ((pre++[c])++[0])).reverse,[]⟩ v).move .left :=
    ((ddf_on_origin CSLibDenseMACPrefix PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.macProbeAtPair)
      T mid.2 v).trans (congrArg (fun u : Tape Bool => u.move .left) (OnZ v))
  obtain ⟨n,Tail⟩ := ddfHGQ0TailRead₃ P pre c entry rfl rfl Phys

  let dst := O.run j src
  have Forget (t : Nat) : ddfHGForgo₃ (O.run t src)=M.run t (.inl (.inl .seekTarget),b) :=
    ddfHGObserve_run₃ M (ddfHGMonicTrimTag₃ (N:=N)) t src
  obtain ⟨At,Stop,Live⟩ := M.runToHalt_spec _ _ _ _ Old
  have Dst : ddfHGForgo₃ dst=out := (Forget j).trans At
  have Stop' : O.step dst=none := by
    have W := ddfHGObserve_step₃ M (ddfHGMonicTrimTag₃ (N:=N)) dst
    change (O.step dst).map ddfHGForgo₃=M.step (ddfHGForgo₃ dst) at W
    rw [Dst,Stop] at W
    exact Option.map_eq_none_iff.mp W
  have Idle' (t : Nat) : O.run t dst=dst := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [FixedBitMultitape.run,show O.advance dst=dst by
        simp only [FixedBitMultitape.advance,Stop',Option.getD_none],ih]
  -- Use the same observed first halt even if one of the proof budgets
  -- extends beyond it; stopped states are definitionally idle.
  have Big : O.run ((i+1)+(n+j)) src=dst := by
    rw [show (i+1)+(n+j)=j+((i+1)+n) by omega,FixedBitMultitape.run_add]
    exact Idle' _
  have Viewed : O.run ((i+1)+(n+j)) src=O.run (n+j) entry := by
    rw [FixedBitMultitape.run_add,Enter]
  have Tagged : dst.1.2=(true,decide (c=0)) :=
    (congrArg (fun a => a.1.2) (Big.symm.trans Viewed)).trans (Tail j)
  have DstTag := congrArg Prod.fst Dst
  have DstBank := congrArg Prod.snd Dst
  have Dst' : dst=((out.1,(true,decide (c=0))),out.2) :=
    Prod.ext (Prod.ext DstTag Tagged) DstBank
  have Live' : warmSweepLive O j src dst := by
    refine ⟨rfl,fun t ht Dead => Live t ht ?_⟩
    have W := ddfHGObserve_step₃ M (ddfHGMonicTrimTag₃ (N:=N)) (O.run t src)
    change (O.step (O.run t src)).map ddfHGForgo₃=M.step (ddfHGForgo₃ (O.run t src)) at W
    rw [Dead,Option.map_none,Forget] at W
    exact W.symm
  exact (warmSweep_firstHalt O src dst j Live' Stop').trans (congrArg (fun x => some (j,x)) Dst')

private theorem ddfHGRejectPaidThen₃ {Q R : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (B : FixedBitMultitape R N)
    (admit : Q → Bool) (start : R) {j : Nat} {s z : FixedBitMultitape.Config Q N}
    (Run : A.runToHalt j s=some (j,z)) (Reject : admit z.1=false) :
    (macPaidThen A B admit start).runToHalt j (.inl s.1,s.2)=some (j,(.inl z.1,z.2)) := by
  let M := macPaidThen A B admit start
  let emb (u : FixedBitMultitape.Config Q N) : FixedBitMultitape.Config (Q ⊕ R) N :=
    (.inl u.1,u.2)
  obtain ⟨At,Stop,Live⟩ := A.runToHalt_spec _ _ _ _ Run
  have Go {u v} (H : A.step u=some v) : M.step (emb u)=some (emb v) := by
    rcases u with ⟨q,b⟩
    cases E : A.transition q (fun k => (b k).head) with
    | none => simp only [FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at H
    | some x =>
      rcases x with ⟨r,row⟩
      simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at H
      rw [←H]
      simp only [M,emb,FixedBitMultitape.step,E,macPaidThen,Option.map_some]
  have End : M.step (emb z)=none := by
    have H : A.transition z.1 (fun k => (z.2 k).head)=none := Option.map_eq_none_iff.mp Stop
    simp only [M,emb,FixedBitMultitape.step,macPaidThen,H,Reject,Bool.false_eq_true,ite_false,Option.map_none]
  exact warmSweep_firstHalt M _ _ _ (ddfHGLiftLive₃ A M emb (fun E => Go E) ⟨At,Live⟩) End

private theorem ddfHGMonicJoinCapturedPads₃ {p : Nat} (cs : List (ZMod p)) (m m' : Nat) :
    (ddfLeftHGPad ((cs.drop m).drop m')).reverse++
      ((ddfLeftHGPad ((cs.drop m).take m')).reverse++(ddfLeftHGPad (cs.take m)).reverse)=
      (ddfLeftHGPad cs).reverse := by
  calc
    _ = (ddfLeftHGPad (cs.take m++(((cs.drop m).take m')++((cs.drop m).drop m')))).reverse := by
      simp only [ddfHGChildRestorePadAppend,List.reverse_append,List.append_assoc]
    _ = _ := by simp only [List.take_append_drop]

private def ddfHGConfigLike₃ {Q : Type} {N : Nat} (_ : FixedBitMultitape Q N)
    (s : FixedBitMultitape.Config Q N) := s

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The guarded original-parent monic cut from the same reached warm
configuration. A nonunit keeps the original unframe board. A unit
returns the first actual subtraction, retaining the exact next-degree
zero flag without a second measured cut. -/
theorem mountedWarmDdfMonicParentFirstCut₃ {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (e : Nat) (Pos : 0<e)
    (F : Polynomial (ZMod p)) (Monic : F.Monic) (Degree : F.natDegree=e+1)
    (s : Fin (tapes k) → Tape Bool)
    (Ftail : ∀ v, s (divisorAddress k v)=prepackedWordTape []
      (residentDenseCoefficients (PublicFactorInputCodec.rawWidth p) (e+1) F).flatten v)
    (Width : ∀ v, initialBank₃ k s (address₃ k 2 v)=prepackedWordTape []
      (List.replicate (PublicFactorInputCodec.rawWidth p) false) v)
    (Work0 : ∀ i : Fin (engineSpan k), i≠1 →
      s (oldAddress (engineAddress k 0 i))=Tape.mk₁ [])
    (n : Nat) (old : Fin (tapes₃ k) → Tape Bool) (kept : List (ZMod p))
    (Trace : (warmFixedFDdfSubX₃ hk Hk).runToHalt n
      (.inl (.inl (start₃ k hk)),initialBank₃ k s)=some (n,(.inr (.inr .done),old)))
    (Can : PublicFactorInputCodec.CanonicalDense kept)
    (Read : ∀ v, old (address₃ k 4 v)=macPackedTape ⟨[],ddfLeftHGPad kept⟩ v)
    (Count : ∀ v, old (oldAddress (oldAddress (highMarksAddress k v)))=
      prepackedWordTape [] (List.replicate e true) v)
    (Less : (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree)
    (Tiny : e-(e/2+1)=1 ∨ e-(e/2+1)=2)
    (PosChildB : (e-(e/2+1))/2+1<(kept.drop (e/2+1)).length)
    (i : Nat) (ready : Fin (tapes₃ k) → Tape Bool)
    (x₀ x₁ : ZMod p) (xs : List (ZMod p)) (fq : List PackedCell)
    (Warm : (warmEntryMachine₃ hk Hk (warmCarry₃ k) .probe).runToHalt i
      (.inl (start₃ k hk),initialBank₃ k s)=some (i,(.inr .ready,ready)))
    (WarmOn : ∀ v, ready (address₃ k 4 v)=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (x₀::x₁::xs)⟩ v)
    (Prime : ∀ v, ready (address₃ k 3 v)=prepackedWordTape []
      (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (FQ : ∀ v, ready (address₃ k 5 v)=macPackedTape ⟨fq,[]⟩ v) :
    let M := warmDdfMonicParentFirstCut₃ hk Hk
    let P := ddfHGMonicPorts₃ k
    let B := PublicFactorOutputCodec.ofDense kept
    let c := F.coeff e-B.coeff (e-1)
    let input := warmResetBank (ddfR0InitialBank₃ k s) (Tape.mk₁ [])
    let start := ddfHGConfigLike₃ M (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .start))))))),input)
    ∃ (l : Nat) (β : ZMod p) (captured : Fin (tapesR₀ k+1) → Tape Bool),
      β≠0 ∧ (kept.drop (e/2+1)).drop ((e-(e/2+1))/2+1)=[β] ∧
      (β≠1 → M.runToHalt l start=some (l,(.inl (.inr (.ready,(true,false))),captured))) ∧
      (β=1 → ∃ (j : Nat) (out : FixedBitMultitape.Config DdfBRFirstCutPhase₃ (tapesR₀ k+1))
        (rr : List (ZMod p)),
        M.runToHalt (l+1+j) start=some (l+1+j,(.inr (out.1,(true,decide (c=0))),out.2)) ∧
        ((rr=[] ∧ out.1=.inr .tail) ∨ (PublicFactorInputCodec.CanonicalDense rr ∧
          PublicFactorOutputCodec.ofDense rr≠0 ∧ out.1=.inr .done)) ∧
        PublicFactorOutputCodec.ofDense rr=F-Polynomial.X*B ∧
        (∀ v, out.2 (P.address (coldSubPort 0 v))=macPackedTape ⟨[],ddfLeftHGPad rr⟩ v) ∧
        (∀ v, out.2 (P.address (coldSubPort 1 v))=macPackedTape ⟨(ddfLeftHGPad kept).reverse,[]⟩ v) ∧
        (∀ a, P.select a=none → out.2 a=captured a) ∧ DenseMACBRCutLoans p P out.2) := by
  intro M P B c input start
  let rs := denseCoeffs F (e+2)
  let m := e/2+1
  let W := PublicFactorInputCodec.rawWidth p+2
  let K := m*W
  let e' := e-m
  let m' := e'/2+1
  let J := 2*e+2+m'*W
  let U := ddfHGCDFirstRightPorts₃ k
  obtain ⟨_,_,t,j,β,b,captured,NZ,Single,_,_,_,_,Cap,⟨Gate,_⟩,_,_,A,Bread,_,_,_,Park,Virgin,
    ⟨pre,RB,Blank,Unframe⟩⟩ :=
    mountedWarmDdfFirstResidualLeftHGChildBetaRawReceipt₃ hk Hk e Pos F Monic Degree s Ftail Width
      Work0 n old kept Trace Can Read Count Less Tiny PosChildB
  let T := (t+(3*t+4)+1)+(K+J)+ddfHGChildPositiveClock e'
  have Source (v : Bool) : b (U.address (seedPort 0 v))=macPackedTape ⟨pre,ddfLeftHGPad [β]⟩ v := by
    change b ((ddfHGCDFirstRightPorts₃ k).address (seedPort 0 v))=_
    rw [ddfHGCDFirstRightAt₃]
    exact RB v
  have Clear (d : Fin 3) (D : d≠0) (v : Bool) :
      b (U.address (seedPort d v))=seedPlace ⟨[],[]⟩ v := by
    change b ((ddfHGCDFirstRightPorts₃ k).address (seedPort d v))=_
    rw [ddfHGCDFirstRightAt₃]
    fin_cases d
    · exact (D rfl).elim
    · exact Blank 18 (by decide) v
    · exact Blank 0 (by decide) v
  have Tagged := ddfHGBetaSingletonAtHalt₃ U b captured pre β j Source Clear Cap Unframe
  let L := macPaidThen (warmDdfFirstResidualLeftHGChildPositive₃ hk Hk) (ddfHGBetaMachine₃ U)
    (fun q => match q with | .inr .ready => true | _ => false) (.copy,(false,false))
  let Right := ddfHGTrimMachine₃ P
  let first : DdfBRFirstCutPhase₃ × (Bool × Bool) :=
    (.inl (.inl .seekTarget),(false,false))
  have Lrun := ddfHGPaidThen_halt₃ (warmDdfFirstResidualLeftHGChildPositive₃ hk Hk) (ddfHGBetaMachine₃ U)
    (fun q => match q with | .inr .ready => true | _ => false) (.copy,(false,false)) Gate rfl Tagged
  refine ⟨T+1+j,β,captured,NZ,Single,?_,?_⟩
  · intro No
    have F := ddfHGRejectPaidThen₃ L Right ddfHGMonicAdmit₃ first Lrun (by simp [ddfHGMonicAdmit₃,No])
    have F' : M.runToHalt (T+1+j) start=
        some (T+1+j,(.inl (.inr (.ready,(true,decide (β=1)))),captured)) := F
    simpa only [No,decide_false] using F'
  · intro Unit
    have EqSmall : m'=e' := by rcases (show e'=1 ∨ e'=2 from Tiny) with E | E <;> simp [m',E]
    have Span : m+m'=e := by
      rw [EqSmall]
      have H : m≤e := by dsimp [m]; omega
      change m+(e-m)=e
      omega
    have LenA : rs.length=e+2 := by simp [rs,denseCoeffs]
    have LenB : kept.length=e+1 := by
      have E := congrArg List.length Single
      simp only [List.length_drop,List.length_singleton] at E
      omega
    have DegB : B.natDegree=e := by
      change (PublicFactorOutputCodec.ofDense kept).natDegree=e
      rw [PublicFactorInputCodec.ofDense_degree kept Can,LenB]
      omega
    have MonB : B.Monic := by
      have Part : kept.drop e=[β] := by
        have E : (kept.drop m).drop m'=[β] := Single
        rw [List.drop_drop,Span] at E
        exact E
      have Readβ := congrArg List.head? Part
      simp only [List.head?_drop,List.head?_cons] at Readβ
      change B.leadingCoeff=1
      rw [←Polynomial.coeff_natDegree,DegB]
      change (kept[e]?).getD 0=1
      rw [Readβ,Option.getD_some,Unit]
    let ap := (ddfLeftHGPad ((rs.drop m).take m')).reverse++(ddfLeftHGPad (rs.take m)).reverse
    let ar := ddfLeftHGPad ((rs.drop m).drop m')
    let bp := (ddfLeftHGPad ((kept.drop m).take m')).reverse++(ddfLeftHGPad (kept.take m)).reverse
    let br := ddfLeftHGPad [β]
    let lo := rs.take 1
    let hi := rs.drop 1
    have Same : hi.length=kept.length := by
      change (rs.drop 1).length=kept.length
      rw [List.length_drop,LenA,LenB]
      omega
    have TA : ar.reverse++ap=(ddfLeftHGPad hi).reverse++(ddfLeftHGPad lo).reverse := by
      calc
        _ = (ddfLeftHGPad rs).reverse := ddfHGMonicJoinCapturedPads₃ rs m m'
        _ = _ := by
          rw [←List.reverse_append,←ddfHGChildRestorePadAppend]
          simp only [lo,hi,List.take_append_drop]
    have TB : br.reverse++bp=(ddfLeftHGPad kept).reverse := by
      have E := ddfHGMonicJoinCapturedPads₃ kept m m'
      rw [Single] at E
      exact E
    have AtA (v : Bool) : captured (P.address (coldSubPort 0 v))=macPackedTape ⟨ap,ar⟩ v := by
      change captured ((ddfHGMonicPorts₃ k).address (coldSubPort 0 v))=_
      rw [ddfHGMonicPorts_at₃]
      exact A v
    have AtB (v : Bool) : captured (P.address (coldSubPort 1 v))=macPackedTape ⟨bp,br⟩ v := by
      change captured ((ddfHGMonicPorts₃ k).address (coldSubPort 1 v))=_
      rw [ddfHGMonicPorts_at₃]
      exact Bread v
    have OldP (v : Bool) : old (address₃ k 3 v)=
        prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v := by
      obtain ⟨q,u,_,_,Run,_,_,_,_,PrimeBack,_,_⟩ :=
        mountedWarmFixedFDdfSubX_at_carry₃ hk Hk s i ready Warm x₀ x₁ xs fq WarmOn Prime FQ
      let S := warmFixedFDdfSubX₃ hk Hk
      obtain ⟨At,Stop,Live⟩ := S.runToHalt_spec _ _ _ _ Trace
      obtain ⟨At',Stop',Live'⟩ := S.runToHalt_spec _ _ _ _ Run
      have Time : n=i+q := by
        rcases lt_trichotomy n (i+q) with H | H | H
        · exact (Live' n H (At.symm ▸ Stop)).elim
        · exact H
        · exact (Live (i+q) H (At'.symm ▸ Stop')).elim
      have Board : u.2=old := by
        rw [←Time,At] at At'
        exact (congrArg Prod.snd At').symm
      exact (congrArg (fun o => o (address₃ k 3 v)) Board.symm).trans
        ((PrimeBack v).trans (Prime v))
    have AtP (v : Bool) : captured (P.address (coldSubPort 2 v))=
        prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v := by
      change captured ((ddfHGMonicPorts₃ k).address (coldSubPort 2 v))=_
      rw [ddfHGMonicPorts_at₃]
      let a := oldAddress (oldAddress (loanAtIndex k 2 v))
      obtain ⟨H,Cut,ChildMark,ChildCut,Off⟩ := ddfHGSquareSetupFrame₃ k 2 v
      have At : a=address₃ k 3 v := by cases v <;> rfl
      exact (Park a H Cut ChildMark ChildCut Off).trans (by simpa only [At] using OldP v)
    have AtS (v : Bool) : captured (P.address (coldSubPort 3 v))=Tape.mk₁ [] := by
      change captured ((ddfHGMonicPorts₃ k).address (coldSubPort 3 v))=_
      rw [ddfHGMonicPorts_at₃]
      change captured (ddfBRWorkPair₃ k (17,v))=_
      refine Virgin ((residentDenseNumber k).symm (.inl (.inl 17,v))) ?_
      intro d u H
      change ddfBRWorkPair₃ k (17,v)≠ddfBRWorkPair₃ k (d,u)
      rcases H with rfl | rfl | rfl <;> exact ddfHGWorkNot₃ k (by decide) v u
    obtain ⟨cut,out,rr,_,Done,Shape,Value,Write,Divisor,Other,Loans,_,⟨t₀,mid,First,Ready,OnZ⟩⟩ :=
      mountedDenseMACBRFirstCutCoreFromSplitWithLoansAndVisit P captured lo hi kept Same
        ap ar bp br TA TB AtA AtB AtP AtS
    let zs := lo++hi.zipWith (· - ·) kept
    have Fread : PublicFactorOutputCodec.ofDense rs=F :=
      (ddf_on_origin CSLibDenseColdFirstRelay PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ofDense_fixedPadded)
        F (e+2) (by omega)
    have Poly : PublicFactorOutputCodec.ofDense zs=F-Polynomial.X*B := by
      have L₁ : lo.length=1 := by
        dsimp only [lo]
        rw [List.length_take,LenA,Nat.min_eq_left (by omega)]
      have E := PublicRemainderCancel.cross_formula lo hi kept (1 : ZMod p) Same
      have Id (ys : List (ZMod p)) : ys.map (fun x => x)=ys := by simp
      have Rejoin : lo++hi=rs := List.take_append_drop 1 rs
      simp only [PublicRemainderCancel.crossCoeffs,Polynomial.C_1,mul_one,Id,L₁,pow_one,Rejoin,Fread] at E
      exact E
    have ZLen : zs.length=e+2 := by
      change (lo++hi.zipWith (· - ·) kept).length=e+2
      rw [List.length_append,List.length_zipWith,Same,Nat.min_self]
      have E := congrArg List.length (List.take_append_drop 1 rs)
      rw [List.length_append,LenA] at E
      change lo.length+hi.length=e+2 at E
      simpa only [Same] using E
    have E₀ : e<zs.length := by omega
    have E₁ : e+1<zs.length := by omega
    have FTop : F.coeff (e+1)=1 := by rw [←Degree,Polynomial.coeff_natDegree,Monic.leadingCoeff]
    have BTop : B.coeff e=1 := by rw [←DegB,Polynomial.coeff_natDegree,MonB.leadingCoeff]
    have XNext : (Polynomial.X*B).coeff e=B.coeff (e-1) := by
      simpa only [show e-1+1=e by omega] using Polynomial.coeff_X_mul B (e-1)
    have RC : zs[e]'E₀=c := by
      have E : (PublicFactorOutputCodec.ofDense zs).coeff e=c := by
        rw [Poly,Polynomial.coeff_sub,XNext]
      change (zs[e]?).getD 0=c at E
      simpa only [List.getElem?_eq_getElem E₀,Option.getD_some] using E
    have RZ : zs[e+1]'E₁=0 := by
      have E : (PublicFactorOutputCodec.ofDense zs).coeff (e+1)=0 := by
        rw [Poly,Polynomial.coeff_sub,Polynomial.coeff_X_mul,FTop,BTop,sub_self]
      change (zs[e+1]?).getD 0=0 at E
      simpa only [List.getElem?_eq_getElem E₁,Option.getD_some] using E
    have Tail : zs.drop e=[c,0] := by
      rw [List.drop_eq_getElem_cons E₀,List.drop_eq_getElem_cons E₁,
        List.drop_eq_nil_of_le (show zs.length≤e+1+1 by omega),RC,RZ]
    have Rows : zs=((zs.take e)++[c])++[0] := by
      calc
        zs=zs.take e++zs.drop e := (List.take_append_drop e zs).symm
        _=_ := by rw [Tail]; simp only [List.append_assoc,List.singleton_append]
    have Measured := ddfHGQ0CutSameStop₃ P captured (zs.take e) c t₀ cut mid out First Ready
      (by simpa only [←Rows] using OnZ) Done
    have Joined := ddfHGPaidThen_halt₃ L Right ddfHGMonicAdmit₃ first Lrun (by simp [ddfHGMonicAdmit₃,Unit]) Measured
    exact ⟨cut,out,rr,Joined,Shape,Value.trans Poly,Write,Divisor,Other,Loans⟩

end DdfBRProduct

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.ColdFinalRelay
