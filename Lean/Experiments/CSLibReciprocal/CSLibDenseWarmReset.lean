import CSLibDenseColdFirstRelay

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

private theorem warmSweep_one {N : Nat} (A : FixedBitMultitape WarmSweep₃ N)
    {b c : FixedBitMultitape.Config WarmSweep₃ N} (E : A.step b=some c) :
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

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.ColdFirstRelay.ColdFinalRelay
