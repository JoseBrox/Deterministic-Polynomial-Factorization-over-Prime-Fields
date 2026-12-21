import FactorizationAlgebra.MountedToomContinuationBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Two physical bit tapes per word: occupied and digit. In
particular an occupied zero is not the blank end of the word. -/
def wordBitCode (b lane : Bool) : Bool := if lane then b else true

def bitZeroTail (xs : List Bool) : Prop := ∀ b ∈ xs, b = false

theorem bitZeroTail_nil : bitZeroTail [] := fun _ h => False.elim (List.not_mem_nil h)

theorem bitZeroTail_cons {a : Bool} {as : List Bool} (ha : a = false) (hs : bitZeroTail as) :
    bitZeroTail (a::as) := fun b h => (List.mem_cons.mp h).elim (fun E => E.trans ha) (hs b)

theorem bitZeroTail_head {as : List Bool} (h : bitZeroTail as) : as.headD false = false := by
  cases as with
  | nil => rfl
  | cons a as => exact h a (by simp)

theorem bitZeroTail_tail {as : List Bool} (h : bitZeroTail as) : bitZeroTail as.tail := by
  cases as with
  | nil => exact bitZeroTail_nil
  | cons a as => exact fun b h' => h b (List.mem_cons_of_mem _ h')

def wordBitRead : List Bool → Bool → Bool
  | [],_ => false
  | x::_,j => wordBitCode x j

/-- Occupied left/right cells are physical bit pairs; far blank
padding is ignored. The read equation fixes the actual cursor. -/
structure WordBitView (t : Bool → ContinuationBitTape) (w : WordHead) : Prop where
  left : ∀ i, ∃ p, (t i).left = w.past.map (fun b => wordBitCode b i)++p ∧ bitZeroTail p
  current : ∀ i, (t i).current = wordBitRead w.rest i
  right : ∀ i, ∃ p, (t i).right = w.rest.tail.map (fun b => wordBitCode b i)++p ∧ bitZeroTail p

def wordBitMount (w : WordHead) : Bool → ContinuationBitTape := fun i =>
  ⟨w.past.map (fun b => wordBitCode b i),wordBitRead w.rest i,w.rest.tail.map (fun b => wordBitCode b i)⟩

theorem wordBitMount_view (w : WordHead) : WordBitView (wordBitMount w) w :=
  ⟨fun _ => ⟨[],by simp [wordBitMount],bitZeroTail_nil⟩,fun _ => rfl,
    fun _ => ⟨[],by simp [wordBitMount],bitZeroTail_nil⟩⟩

/-- Simultaneous one-cell transport of the two bit readers. A
supplied pair writes that pair at the old coordinate before moving. -/
def wordBitMove (t : Bool → ContinuationBitTape) (write : Bool → Bool)
    (direction : ContinuationBitMove) : Bool → ContinuationBitTape :=
  fun i => continuationBitStep (t i) (write i) direction

def wordBitKeep (t : Bool → ContinuationBitTape) (direction : ContinuationBitMove) :=
  wordBitMove t (fun i => (t i).current) direction

theorem wordBitView_writeRight (t : Bool → ContinuationBitTape) (w : WordHead) (b : Bool)
    (H : WordBitView t w) :
    WordBitView (wordBitMove t (wordBitCode b) .right) ⟨b::w.past,w.rest.tail⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro j
    obtain ⟨p,L,P⟩ := H.left j
    exact ⟨p,by simp only [wordBitMove,continuationBitStep,L,List.map_cons,List.cons_append],P⟩
  · intro j
    obtain ⟨p,R,P⟩ := H.right j
    change (t j).right.headD false = wordBitRead w.rest.tail j
    rw [R]
    cases w.rest.tail with
    | nil => exact bitZeroTail_head P
    | cons a as => rfl
  · intro j
    obtain ⟨p,R,P⟩ := H.right j
    change ∃ r, (t j).right.tail = w.rest.tail.tail.map (fun b => wordBitCode b j)++r ∧ bitZeroTail r
    rw [R]
    cases w.rest.tail with
    | nil => exact ⟨p.tail,rfl,bitZeroTail_tail P⟩
    | cons a as => exact ⟨p,rfl,P⟩

theorem wordBitView_gather (t : Bool → ContinuationBitTape) (p rs : List Bool) (b : Bool)
    (H : WordBitView t ⟨p,b::rs⟩) :
    WordBitView (wordBitKeep t .right) ⟨b::p,rs⟩ := by
  have E : (fun i => (t i).current) = wordBitCode b :=
    funext H.current
  unfold wordBitKeep
  rw [E]
  exact wordBitView_writeRight t ⟨p,b::rs⟩ b H

theorem wordBitView_moveLeft (t : Bool → ContinuationBitTape) (p rs : List Bool) (b : Bool)
    (H : WordBitView t ⟨b::p,rs⟩) :
    WordBitView (wordBitKeep t .left) ⟨p,b::rs⟩ := by
  refine ⟨?_,?_,?_⟩
  · intro j
    obtain ⟨r,R,P⟩ := H.left j
    exact ⟨r,by simp only [wordBitKeep,wordBitMove,continuationBitStep,R,List.map_cons,List.cons_append,List.tail_cons],P⟩
  · intro j
    obtain ⟨r,R,_⟩ := H.left j
    simp only [wordBitKeep,wordBitMove,continuationBitStep,R,List.map_cons,List.cons_append,List.headD_cons,wordBitRead]
  · intro j
    obtain ⟨r,R,P⟩ := H.right j
    change ∃ z, (t j).current::(t j).right = rs.map (fun i => wordBitCode i j)++z ∧ bitZeroTail z
    cases rs with
    | nil => exact ⟨(t j).current::r,by simpa only [List.tail_nil,List.map_nil,List.nil_append] using congrArg (List.cons (t j).current) R,
        bitZeroTail_cons (H.current j) P⟩
    | cons a as =>
      exact ⟨r,by simp only [H.current j,wordBitRead,R,List.tail_cons,List.map_cons,List.cons_append],P⟩

/-- Erasing a word's last remaining scanned cell needs no
unaccounted shift of a live right suffix. -/
theorem wordBitView_eraseEnd (t : Bool → ContinuationBitTape) (past : List Bool) (b : Bool)
    (H : WordBitView t ⟨past,[b]⟩) :
    WordBitView (wordBitMove t (fun _ => false) .stay) ⟨past,[]⟩ :=
  ⟨H.left,fun _ => rfl,H.right⟩

theorem wordBitView_probeEmpty (t : Bool → ContinuationBitTape) (rest : List Bool)
    (H : WordBitView t ⟨[],rest⟩) :
    (fun j => (wordBitKeep t .left j).current) = fun _ => false := by
  funext j
  obtain ⟨p,R,P⟩ := H.left j
  have L : (t j).left = p := by simpa only [List.map_nil,List.nil_append] using R
  change (t j).left.headD false = false
  rw [L]
  exact bitZeroTail_head P

/-- A left-end test physically backs out of the blank cell; the
cursor and all live cells stay the same modulo blank padding. -/
theorem wordBitView_restoreEmpty (t : Bool → ContinuationBitTape) (rest : List Bool)
    (H : WordBitView t ⟨[],rest⟩) :
    WordBitView (wordBitKeep (wordBitKeep t .left) .right) ⟨[],rest⟩ := by
  refine ⟨?_,H.current,H.right⟩
  intro j
  obtain ⟨p,R,P⟩ := H.left j
  have L : (t j).left = p := by simpa only [List.map_nil,List.nil_append] using R
  refine ⟨p.headD false::p.tail,?_,bitZeroTail_cons (bitZeroTail_head P) (bitZeroTail_tail P)⟩
  change (t j).left.headD false::(t j).left.tail = _
  rw [L]
  rfl


inductive WordFrameBitPhase (A : Type) (m : Nat) where
  | main (phase : WordFramePhase A m)
  | draining (i : Fin m)
  | loading (i : Fin m)
  | rewinding (i : Fin m)
  | readingHeader

inductive FrameBitWordWrite where
  | keep
  | blank
  | value (b : Bool)

inductive FrameBitStackAction (A : Type) where
  | move (m : ContinuationBitMove)
  | push (a : WordFrameCell A)
  | erase

structure WordFrameBitState (A J I : Type) (m : Nat) where
  phase : WordFrameBitPhase A m
  bank : J → Bool → ContinuationBitTape
  stack : I → ContinuationBitTape

/-- A plan specifies the at-most-one ordinary word pair and the
simultaneously moving stack column. Nothing reads a half-tape. -/
structure WordFrameBitPlan (A : Type) (m : Nat) where
  phase : WordFrameBitPhase A m
  word : Option (Fin m × FrameBitWordWrite × ContinuationBitMove) := none
  stack : Option (FrameBitStackAction A) := none

def wordFrameBitControl {A J I : Type} {m : Nat}
    (C : ContinuationColumnCodec (WordFrameCell A) I) (sel : Fin m ↪ J)
    (phase : WordFrameBitPhase A m) (rd : J → Bool → Bool) (rs : I → Bool) :
    WordFrameBitPlan A m :=
  match phase with
  | .main (.pushHeader a) => ⟨.main (.pushChoose ⟨0,by omega⟩),none,some (.push (.frame a))⟩
  | .main (.pushChoose p) =>
    if h : p.val < m then ⟨.main (.gather ⟨p.val,h⟩),none,some (.push .port)⟩
    else ⟨.main .pushed,none,none⟩
  | .main (.gather i) =>
    if rd (sel i) false then ⟨.main (.gather i),some (i,.keep,.right),none⟩
    else ⟨.main (.drain i),none,none⟩
  | .main (.drain i) => ⟨.draining i,some (i,.keep,.left),none⟩
  | .draining i =>
    if rd (sel i) false then
      ⟨.main (.drain i),some (i,.blank,.stay),some (.push (.data (rd (sel i) true)))⟩
    else ⟨.main (.pushChoose ⟨i.val+1,by omega⟩),some (i,.keep,.right),none⟩
  | .main (.popChoose p) =>
    if h : p.val=0 then ⟨.readingHeader,none,some (.move .left)⟩
    else ⟨.main (.load ⟨p.val-1,by have := p.isLt; omega⟩),none,none⟩
  | .readingHeader =>
    match C.decode rs with
    | some (.frame tag) => ⟨.main (.popped tag),none,some .erase⟩
    | _ => ⟨.main .bad,none,some (.move .right)⟩
  | .main (.load i) => ⟨.loading i,none,some (.move .left)⟩
  | .loading i =>
    match C.decode rs with
    | some (.data b) => ⟨.main (.load i),some (i,.value b,.right),some .erase⟩
    | some .port => ⟨.main (.rewind i),none,some .erase⟩
    | _ => ⟨.main .bad,none,some (.move .right)⟩
  | .main (.rewind i) => ⟨.rewinding i,some (i,.keep,.left),none⟩
  | .rewinding i =>
    if rd (sel i) false then ⟨.main (.rewind i),none,none⟩
    else ⟨.main (.popChoose ⟨i.val,by omega⟩),some (i,.keep,.right),none⟩
  | .main p@(.pushed) | .main p@(.popped _) | .main p@(.bad) => ⟨.main p,none,none⟩

private def wordFrameBitBank {J : Type} [DecidableEq J] {m : Nat} (sel : Fin m ↪ J)
    (bank : J → Bool → ContinuationBitTape) :
    Option (Fin m × FrameBitWordWrite × ContinuationBitMove) → J → Bool → ContinuationBitTape
  | none => bank
  | some (i,act,move) => fun j => if j=sel i then
      match act with
      | .keep => wordBitKeep (bank j) move
      | .blank => wordBitMove (bank j) (fun _ => false) move
      | .value b => wordBitMove (bank j) (wordBitCode b) move
    else bank j

private def wordFrameBitStack {A I : Type} (C : ContinuationColumnCodec (WordFrameCell A) I)
    (t : I → ContinuationBitTape) :
    Option (FrameBitStackAction A) → I → ContinuationBitTape
  | none => t
  | some (.move d) => fun i => continuationBitStep (t i) (t i).current d
  | some (.push e) => fun i => continuationBitStep (t i) (C.encode e i) .right
  | some .erase => fun i => continuationBitStep (t i) false .stay

/-- Fixed scanned-bit transition: every selected tape writes at its
scanned cell and moves at most one position. Software references to
banks denote fixed coordinates, not mounting at a new head. -/
def wordFrameBitTick {A J I : Type} [DecidableEq J] {m : Nat}
    (C : ContinuationColumnCodec (WordFrameCell A) I) (sel : Fin m ↪ J)
    (s : WordFrameBitState A J I m) : WordFrameBitState A J I m × List Bool :=
  let p := wordFrameBitControl C sel s.phase (fun j i => (s.bank j i).current) (fun i => (s.stack i).current)
  (⟨p.phase,wordFrameBitBank sel s.bank p.word,wordFrameBitStack C s.stack p.stack⟩,[])

theorem wordFrameBit_unselected {A J I : Type} [DecidableEq J] {m : Nat}
    (C : ContinuationColumnCodec (WordFrameCell A) I) (sel : Fin m ↪ J)
    (s : WordFrameBitState A J I m) (ticks : Nat) (j : J) (H : ∀ i, j ≠ sel i) :
    (execute (wordFrameBitTick C sel) ticks s).1.bank j = s.bank j := by
  induction ticks generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [execute.eq_2]
    change (execute (wordFrameBitTick C sel) t (wordFrameBitTick C sel s).1).1.bank j = _
    rw [ih]
    simp only [wordFrameBitTick]
    generalize (wordFrameBitControl C sel s.phase (fun j i => (s.bank j i).current)
      (fun i => (s.stack i).current)).word = act
    cases act with
    | none => rfl
    | some op =>
      rcases op with ⟨i,a,d⟩
      simp [wordFrameBitBank,H]

private def wordFrameDrainOK {A : Type} {m : Nat} (s : WordFrameState A m) : Prop :=
  match s.phase with | .drain i => (s.slots i).rest = [] | _ => True

/-- Relate only reachable drain states: the published scanner enters
drain after its right-end test, so its scanned word suffix is blank.
No constant-time left shift of a live suffix is assumed. -/
structure WordFrameBitView {A J I : Type} {m : Nat} (C : ContinuationColumnCodec (WordFrameCell A) I)
    (sel : Fin m ↪ J) (s : WordFrameBitState A J I m) (ref : WordFrameState A m) : Prop where
  phase : s.phase = .main ref.phase
  words : ∀ i, WordBitView (s.bank (sel i)) (ref.slots i)
  stack : ContinuationBitView C s.stack ref.stack
  drain : wordFrameDrainOK ref

def wordFrameBitTariff {A : Type} {m : Nat} : WordFramePhase A m → Nat
  | .drain _ | .load _ | .rewind _ => 2
  | .popChoose p => if p.val=0 then 2 else 1
  | _ => 1

private def bitSlotsPut {m : Nat} (slots : Fin m → WordHead) (i : Fin m) (w : WordHead) :
    Fin m → WordHead := fun j => if j=i then w else slots j

private theorem bitBank_here {J : Type} [DecidableEq J] {m : Nat} (sel : Fin m ↪ J)
    (bank : J → Bool → ContinuationBitTape) (i : Fin m) (a : FrameBitWordWrite)
    (d : ContinuationBitMove) :
    wordFrameBitBank sel bank (some (i,a,d)) (sel i) =
      match a with
      | .keep => wordBitKeep (bank (sel i)) d
      | .blank => wordBitMove (bank (sel i)) (fun _ => false) d
      | .value b => wordBitMove (bank (sel i)) (wordBitCode b) d := by
  simp [wordFrameBitBank]

private theorem bitBank_other {J : Type} [DecidableEq J] {m : Nat} (sel : Fin m ↪ J)
    (bank : J → Bool → ContinuationBitTape) (i j : Fin m) (a : FrameBitWordWrite)
    (d : ContinuationBitMove) (H : j ≠ i) :
    wordFrameBitBank sel bank (some (i,a,d)) (sel j) = bank (sel j) := by
  simp [wordFrameBitBank,H]

private theorem bitBank_update {J : Type} [DecidableEq J] {m : Nat} (sel : Fin m ↪ J)
    (bank : J → Bool → ContinuationBitTape) (i : Fin m) (a : FrameBitWordWrite)
    (d : ContinuationBitMove) (slots : Fin m → WordHead) (w : WordHead)
    (H : ∀ j, WordBitView (bank (sel j)) (slots j))
    (M : WordBitView (wordFrameBitBank sel bank (some (i,a,d)) (sel i)) w) :
    ∀ j, WordBitView (wordFrameBitBank sel bank (some (i,a,d)) (sel j)) (bitSlotsPut slots i w j) := by
  intro j
  by_cases E : j=i
  · subst j
    simpa [bitSlotsPut] using M
  · simpa only [bitBank_other sel bank i j a d E,bitSlotsPut,ite_eq_right E] using H j

private theorem bitBank_restore {J : Type} [DecidableEq J] {m : Nat} (sel : Fin m ↪ J)
    (bank : J → Bool → ContinuationBitTape) (i : Fin m) (slots : Fin m → WordHead)
    (H : ∀ j, WordBitView (bank (sel j)) (slots j)) (L : (slots i).past = []) :
    let b := wordFrameBitBank sel bank (some (i,.keep,.left))
    let c := wordFrameBitBank sel b (some (i,.keep,.right))
    ∀ j, WordBitView (c (sel j)) (slots j) := by
  intro b c j
  by_cases E : j=i
  · subst j
    simp only [c,b,bitBank_here]
    have V : slots i = ⟨[],(slots i).rest⟩ := by cases E : slots i; simp_all
    have G := H i
    rw [V] at G ⊢
    exact wordBitView_restoreEmpty _ _ G
  · simp only [c,b,bitBank_other sel _ i j .keep .right E,bitBank_other sel _ i j .keep .left E]
    exact H j

private theorem stackBit_push {A I : Type} (C : ContinuationColumnCodec (WordFrameCell A) I)
    (t : I → ContinuationBitTape) (s : List (WordFrameCell A)) (a : WordFrameCell A)
    (H : ContinuationBitView C t s) :
    ContinuationBitView C (wordFrameBitStack C t (some (.push a))) (a::s) := by
  refine ⟨?_,fun i => bitZeroTail_head (H.right i),fun i => bitZeroTail_tail (H.right i)⟩
  intro i
  obtain ⟨z,L,Z⟩ := H.left i
  exact ⟨z,by simp only [wordFrameBitStack,continuationBitStep,L,List.map_cons,List.cons_append],Z⟩

private theorem stackBit_probeSome {A I : Type} (C : ContinuationColumnCodec (WordFrameCell A) I)
    (t : I → ContinuationBitTape) (a : WordFrameCell A) (s : List (WordFrameCell A))
    (H : ContinuationBitView C t (a::s)) :
    C.decode (fun j => (wordFrameBitStack C t (some (.move .left)) j).current) = some a := by
  have E : (fun j => (wordFrameBitStack C t (some (.move .left)) j).current) = C.encode a := by
    funext j
    obtain ⟨z,L,_⟩ := H.left j
    simp only [wordFrameBitStack,continuationBitStep,L,List.map_cons,List.cons_append,List.headD_cons]
  rw [E,C.readCode]

private theorem stackBit_probeNone {A I : Type} (C : ContinuationColumnCodec (WordFrameCell A) I)
    (t : I → ContinuationBitTape) (H : ContinuationBitView C t []) :
    C.decode (fun j => (wordFrameBitStack C t (some (.move .left)) j).current) = none := by
  have E : (fun j => (wordFrameBitStack C t (some (.move .left)) j).current) = fun _ => false := by
    funext j
    obtain ⟨z,L,Z⟩ := H.left j
    simp only [wordFrameBitStack,continuationBitStep,L,List.map_nil,List.nil_append]
    exact bitZeroTail_head Z
  rw [E,C.readBlank]

private theorem stackBit_erase {A I : Type} (C : ContinuationColumnCodec (WordFrameCell A) I)
    (t : I → ContinuationBitTape) (a : WordFrameCell A) (s : List (WordFrameCell A))
    (H : ContinuationBitView C t (a::s)) :
    ContinuationBitView C (wordFrameBitStack C (wordFrameBitStack C t (some (.move .left))) (some .erase)) s := by
  refine ⟨?_,fun _ => rfl,?_⟩
  · intro j
    obtain ⟨z,L,Z⟩ := H.left j
    exact ⟨z,by simp only [wordFrameBitStack,continuationBitStep,L,List.map_cons,List.cons_append,List.tail_cons],Z⟩
  · intro j
    exact bitZeroTail_cons (H.current j) (H.right j)

private theorem stackBit_restore {A I : Type} (C : ContinuationColumnCodec (WordFrameCell A) I)
    (t : I → ContinuationBitTape) (s : List (WordFrameCell A))
    (H : ContinuationBitView C t s) :
    ContinuationBitView C (wordFrameBitStack C (wordFrameBitStack C t (some (.move .left))) (some (.move .right))) s := by
  refine ⟨?_,H.current,H.right⟩
  intro j
  obtain ⟨z,L,Z⟩ := H.left j
  cases s with
  | nil =>
    simp only [List.map_nil,List.nil_append] at L
    exact ⟨z.headD false::z.tail,by simp only [wordFrameBitStack,continuationBitStep,L,List.map_nil,List.nil_append],
      bitZeroTail_cons (bitZeroTail_head Z) (bitZeroTail_tail Z)⟩
  | cons a s =>
    exact ⟨z,by simp only [wordFrameBitStack,continuationBitStep,L,List.map_cons,List.cons_append,List.headD_cons,List.tail_cons],Z⟩

private def bitPlanApply {A J I : Type} [DecidableEq J] {m : Nat}
    (C : ContinuationColumnCodec (WordFrameCell A) I) (sel : Fin m ↪ J)
    (s : WordFrameBitState A J I m) (p : WordFrameBitPlan A m) : WordFrameBitState A J I m :=
  ⟨p.phase,wordFrameBitBank sel s.bank p.word,wordFrameBitStack C s.stack p.stack⟩

private def bitPlanAt {A J I : Type} {m : Nat} (C : ContinuationColumnCodec (WordFrameCell A) I)
    (sel : Fin m ↪ J) (s : WordFrameBitState A J I m) :=
  wordFrameBitControl C sel s.phase (fun j i => (s.bank j i).current) (fun i => (s.stack i).current)

private theorem bitPlanOne {A J I : Type} [DecidableEq J] {m : Nat}
    (C : ContinuationColumnCodec (WordFrameCell A) I) (sel : Fin m ↪ J)
    (s : WordFrameBitState A J I m) (p : WordFrameBitPlan A m)
    (E : bitPlanAt C sel s=p) :
    execute (wordFrameBitTick C sel) 1 s = (bitPlanApply C sel s p,[]) := by
  have H : wordFrameBitTick C sel s = (bitPlanApply C sel s (bitPlanAt C sel s),[]) := rfl
  simp only [execute.eq_2,H,execute.eq_1,List.nil_append,E]

private theorem bitPlanTwo {A J I : Type} [DecidableEq J] {m : Nat}
    (C : ContinuationColumnCodec (WordFrameCell A) I) (sel : Fin m ↪ J)
    (s : WordFrameBitState A J I m) (p q : WordFrameBitPlan A m)
    (E : bitPlanAt C sel s=p) (F : bitPlanAt C sel (bitPlanApply C sel s p)=q) :
    execute (wordFrameBitTick C sel) 2 s = (bitPlanApply C sel (bitPlanApply C sel s p) q,[]) := by
  rw [show (2:Nat)=1+1 by rfl,execute_add,bitPlanOne C sel s p E]
  simp only [bitPlanOne C sel (bitPlanApply C sel s p) q F,List.nil_append]

/-- Each real frame transition is lowered at its actual cursor.
The costly phases are precisely the two-step probes. On drain
and load, their second step updates both physical tape groups
simultaneously. The theorem includes invalid pop symbols: they
leave both cursor groups in place and enter the actual bad state. -/
theorem wordFrameBit_step {A J I : Type} [DecidableEq J] {m : Nat}
    (C : ContinuationColumnCodec (WordFrameCell A) I) (sel : Fin m ↪ J)
    (s : WordFrameState A m) (bank : J → Bool → ContinuationBitTape) (stack : I → ContinuationBitTape)
    (W : ∀ i, WordBitView (bank (sel i)) (s.slots i))
    (S : ContinuationBitView C stack s.stack)
    (D : wordFrameDrainOK s) :
    ∃ r, execute (wordFrameBitTick C sel) (wordFrameBitTariff s.phase) ⟨.main s.phase,bank,stack⟩ = (r,[]) ∧
      WordFrameBitView C sel r (wordFrameTick s).1 := by
  rcases s with ⟨s,w,z⟩
  let start (p : WordFramePhase A m) : WordFrameBitState A J I m := ⟨.main p,bank,stack⟩
  cases s with
  | pushHeader a =>
    let p : WordFrameBitPlan A m := ⟨.main (.pushChoose 0),none,some (.push (.frame a))⟩
    exact ⟨_,bitPlanOne C sel (start (.pushHeader a)) p rfl,⟨rfl,W,stackBit_push C stack z (.frame a) S,trivial⟩⟩
  | pushChoose i =>
    by_cases H : i.val < m
    · let j : Fin m := ⟨i.val,H⟩
      let p : WordFrameBitPlan A m := ⟨.main (.gather j),none,some (.push .port)⟩
      have E : bitPlanAt C sel (start (.pushChoose i)) = p := by
        simp only [start,bitPlanAt,wordFrameBitControl,dite_eq_left H,p,j]
      have T : (wordFrameTick (⟨.pushChoose i,w,z⟩ : WordFrameState A m)).1 = ⟨.gather j,w,.port::z⟩ := by
        simp only [wordFrameTick,dite_eq_left H,j]
      rw [T]
      exact ⟨_,bitPlanOne C sel (start (.pushChoose i)) p E,⟨rfl,W,stackBit_push C stack z .port S,trivial⟩⟩
    · let p : WordFrameBitPlan A m := ⟨.main .pushed,none,none⟩
      have E : bitPlanAt C sel (start (.pushChoose i)) = p := by
        simp only [start,bitPlanAt,wordFrameBitControl,dite_eq_right H,p]
      have T : (wordFrameTick (⟨.pushChoose i,w,z⟩ : WordFrameState A m)).1 = ⟨.pushed,w,z⟩ := by
        simp only [wordFrameTick,dite_eq_right H]
      rw [T]
      exact ⟨_,bitPlanOne C sel (start (.pushChoose i)) p E,⟨rfl,W,S,trivial⟩⟩
  | gather i =>
    cases E : (w i).rest with
    | nil =>
      have F : (bank (sel i) false).current = false := by simpa only [E,wordBitRead] using (W i).current false
      let p : WordFrameBitPlan A m := ⟨.main (.drain i),none,none⟩
      have J : bitPlanAt C sel (start (.gather i)) = p := by
        simp only [start,bitPlanAt,wordFrameBitControl,F,Bool.false_eq_true,ite_false,p]
      have T : (wordFrameTick (⟨.gather i,w,z⟩ : WordFrameState A m)).1 = ⟨.drain i,w,z⟩ := by
        simp only [wordFrameTick,E]
      rw [T]
      exact ⟨_,bitPlanOne C sel (start (.gather i)) p J,⟨rfl,W,S,E⟩⟩
    | cons b rs =>
      let p : WordFrameBitPlan A m := ⟨.main (.gather i),some (i,.keep,.right),none⟩
      have F : (bank (sel i) false).current = true := by
        simpa only [E,wordBitRead,wordBitCode,Bool.false_eq_true,ite_false] using (W i).current false
      have J : bitPlanAt C sel (start (.gather i)) = p := by
        simp only [start,bitPlanAt,wordFrameBitControl,F,ite_true,p]
      have V : w i = ⟨(w i).past,b::rs⟩ := by cases X : w i; simp_all
      have X := wordBitView_gather (bank (sel i)) (w i).past rs b (V ▸ W i)
      have M := bitBank_update sel bank i .keep .right w ⟨b::(w i).past,rs⟩ W (by rw [bitBank_here]; exact X)
      have T : (wordFrameTick (⟨.gather i,w,z⟩ : WordFrameState A m)).1 =
          ⟨.gather i,bitSlotsPut w i ⟨b::(w i).past,rs⟩,z⟩ := by
        simp only [wordFrameTick,E]
        rfl
      rw [T]
      exact ⟨_,bitPlanOne C sel (start (.gather i)) p J,⟨rfl,M,S,trivial⟩⟩
  | drain i =>
    let p : WordFrameBitPlan A m := ⟨.draining i,some (i,.keep,.left),none⟩
    let u := bitPlanApply C sel (start (.drain i)) p
    have H : (w i).rest=[] := D
    cases E : (w i).past with
    | nil =>
      let q : WordFrameBitPlan A m := ⟨.main (.pushChoose ⟨i.val+1,by omega⟩),some (i,.keep,.right),none⟩
      have V : w i = ⟨[],[]⟩ := by cases X : w i; simp_all
      have F : (u.bank (sel i) false).current = false := by
        simp only [u,bitPlanApply,start,p,bitBank_here]
        exact congrFun (wordBitView_probeEmpty _ [] (V ▸ W i)) false
      have J : bitPlanAt C sel u = q := by
        change wordFrameBitControl C sel (.draining i) (fun a b => (u.bank a b).current) _ = _
        simp only [wordFrameBitControl,F,Bool.false_eq_true,ite_false,q]
      have T : (wordFrameTick (⟨.drain i,w,z⟩ : WordFrameState A m)).1 =
          ⟨.pushChoose ⟨i.val+1,by omega⟩,w,z⟩ := by simp only [wordFrameTick,E]; rfl
      rw [T]
      exact ⟨_,bitPlanTwo C sel (start (.drain i)) p q rfl J,⟨rfl,bitBank_restore sel bank i w W E,S,trivial⟩⟩
    | cons b past =>
      let q : WordFrameBitPlan A m := ⟨.main (.drain i),some (i,.blank,.stay),some (.push (.data b))⟩
      have V : w i = ⟨b::past,[]⟩ := by cases X : w i; simp_all
      have Y : WordBitView (u.bank (sel i)) ⟨past,[b]⟩ := by
        simp only [u,bitPlanApply,start,p,bitBank_here]
        exact wordBitView_moveLeft _ _ _ _ (V ▸ W i)
      have F : (u.bank (sel i) false).current = true := Y.current false
      have B : (u.bank (sel i) true).current = b := Y.current true
      have J : bitPlanAt C sel u = q := by
        change wordFrameBitControl C sel (.draining i) (fun a b => (u.bank a b).current) _ = _
        simp only [wordFrameBitControl,F,B,ite_true,q]
      have M : ∀ j, WordBitView ((bitPlanApply C sel u q).bank (sel j)) (bitSlotsPut w i ⟨past,[]⟩ j) := by
        intro j
        by_cases E' : j=i
        · subst j
          simp only [bitPlanApply,q,bitBank_here,bitSlotsPut,ite_true]
          exact wordBitView_eraseEnd _ _ _ Y
        · simp only [bitPlanApply,q,bitBank_other sel _ i j .blank .stay E',u,start,p,
            bitBank_other sel _ i j .keep .left E',bitSlotsPut,ite_eq_right E']
          exact W j
      have T : (wordFrameTick (⟨.drain i,w,z⟩ : WordFrameState A m)).1 =
          ⟨.drain i,bitSlotsPut w i ⟨past,[]⟩,.data b::z⟩ := by simp only [wordFrameTick,E,H]; rfl
      rw [T]
      refine ⟨_,bitPlanTwo C sel (start (.drain i)) p q rfl J,⟨rfl,M,stackBit_push C stack z (.data b) S,?_⟩⟩
      simp [wordFrameDrainOK,bitSlotsPut]
  | pushed => exact ⟨_,bitPlanOne C sel (start .pushed) ⟨.main .pushed,none,none⟩ rfl,⟨rfl,W,S,trivial⟩⟩
  | popped a => exact ⟨_,bitPlanOne C sel (start (.popped a)) ⟨.main (.popped a),none,none⟩ rfl,⟨rfl,W,S,trivial⟩⟩
  | bad => exact ⟨_,bitPlanOne C sel (start .bad) ⟨.main .bad,none,none⟩ rfl,⟨rfl,W,S,trivial⟩⟩
  | popChoose i =>
    by_cases H : i.val=0
    · let p : WordFrameBitPlan A m := ⟨.readingHeader,none,some (.move .left)⟩
      let u := bitPlanApply C sel (start (.popChoose i)) p
      have E : bitPlanAt C sel (start (.popChoose i)) = p := by
        simp only [bitPlanAt,start,wordFrameBitControl,dite_eq_left H,p]
      have tariff : wordFrameBitTariff (.popChoose i : WordFramePhase A m)=2 := by simp only [wordFrameBitTariff,H,ite_true]
      rw [tariff]
      cases z with
      | nil =>
        let q : WordFrameBitPlan A m := ⟨.main .bad,none,some (.move .right)⟩
        have J : bitPlanAt C sel u = q := by
          simp only [bitPlanAt,u,bitPlanApply,p,start,wordFrameBitControl,stackBit_probeNone C stack S,q]
        have T : (wordFrameTick (⟨.popChoose i,w,[]⟩ : WordFrameState A m)).1 = ⟨.bad,w,[]⟩ := by
          simp only [wordFrameTick,dite_eq_left H]
        rw [T]
        exact ⟨_,bitPlanTwo C sel (start (.popChoose i)) p q E J,⟨rfl,W,stackBit_restore C stack [] S,trivial⟩⟩
      | cons a old =>
        have P := stackBit_probeSome C stack a old S
        cases a with
        | frame a =>
          let q : WordFrameBitPlan A m := ⟨.main (.popped a),none,some .erase⟩
          have J : bitPlanAt C sel u = q := by simp only [bitPlanAt,u,bitPlanApply,p,start,wordFrameBitControl,P,q]
          have T : (wordFrameTick (⟨.popChoose i,w,.frame a::old⟩ : WordFrameState A m)).1 =
              ⟨.popped a,w,old⟩ := by simp only [wordFrameTick,dite_eq_left H]
          rw [T]
          exact ⟨_,bitPlanTwo C sel (start (.popChoose i)) p q E J,⟨rfl,W,stackBit_erase C stack (.frame a) old S,trivial⟩⟩
        | data a =>
          let q : WordFrameBitPlan A m := ⟨.main .bad,none,some (.move .right)⟩
          have J : bitPlanAt C sel u = q := by simp only [bitPlanAt,u,bitPlanApply,p,start,wordFrameBitControl,P,q]
          have T : (wordFrameTick (⟨.popChoose i,w,.data a::old⟩ : WordFrameState A m)).1 =
              ⟨.bad,w,.data a::old⟩ := by simp only [wordFrameTick,dite_eq_left H]
          rw [T]
          exact ⟨_,bitPlanTwo C sel (start (.popChoose i)) p q E J,⟨rfl,W,stackBit_restore C stack (.data a::old) S,trivial⟩⟩
        | port =>
          let q : WordFrameBitPlan A m := ⟨.main .bad,none,some (.move .right)⟩
          have J : bitPlanAt C sel u = q := by simp only [bitPlanAt,u,bitPlanApply,p,start,wordFrameBitControl,P,q]
          have T : (wordFrameTick (⟨.popChoose i,w,.port::old⟩ : WordFrameState A m)).1 =
              ⟨.bad,w,.port::old⟩ := by simp only [wordFrameTick,dite_eq_left H]
          rw [T]
          exact ⟨_,bitPlanTwo C sel (start (.popChoose i)) p q E J,⟨rfl,W,stackBit_restore C stack (.port::old) S,trivial⟩⟩
    · let j : Fin m := ⟨i.val-1,by have := i.isLt; omega⟩
      let p : WordFrameBitPlan A m := ⟨.main (.load j),none,none⟩
      have E : bitPlanAt C sel (start (.popChoose i)) = p := by simp only [bitPlanAt,start,wordFrameBitControl,dite_eq_right H,p,j]
      have T : (wordFrameTick (⟨.popChoose i,w,z⟩ : WordFrameState A m)).1 = ⟨.load j,w,z⟩ := by simp only [wordFrameTick,dite_eq_right H,j]
      simp only [T,wordFrameBitTariff,ite_eq_right H]
      exact ⟨_,bitPlanOne C sel (start (.popChoose i)) p E,⟨rfl,W,S,trivial⟩⟩
  | load i =>
    let p : WordFrameBitPlan A m := ⟨.loading i,none,some (.move .left)⟩
    let u := bitPlanApply C sel (start (.load i)) p
    cases z with
    | nil =>
      let q : WordFrameBitPlan A m := ⟨.main .bad,none,some (.move .right)⟩
      have J : bitPlanAt C sel u = q := by
        simp only [bitPlanAt,u,bitPlanApply,p,start,wordFrameBitControl,stackBit_probeNone C stack S,q]
      exact ⟨_,bitPlanTwo C sel (start (.load i)) p q rfl J,⟨rfl,W,stackBit_restore C stack [] S,trivial⟩⟩
    | cons a old =>
      have P := stackBit_probeSome C stack a old S
      cases a with
      | data a =>
        let q : WordFrameBitPlan A m := ⟨.main (.load i),some (i,.value a,.right),some .erase⟩
        have J : bitPlanAt C sel u = q := by simp only [bitPlanAt,u,bitPlanApply,p,start,wordFrameBitControl,P,q]
        let ww := (⟨a::(w i).past,(w i).rest.tail⟩ : WordHead)
        have M := bitBank_update sel bank i (.value a) .right w ww W
          (by rw [bitBank_here]; exact wordBitView_writeRight _ _ _ (W i))
        have T : (wordFrameTick (⟨.load i,w,.data a::old⟩ : WordFrameState A m)).1 =
            ⟨.load i,bitSlotsPut w i ww,old⟩ := rfl
        rw [T]
        exact ⟨_,bitPlanTwo C sel (start (.load i)) p q rfl J,⟨rfl,M,stackBit_erase C stack (.data a) old S,trivial⟩⟩
      | port =>
        let q : WordFrameBitPlan A m := ⟨.main (.rewind i),none,some .erase⟩
        have J : bitPlanAt C sel u = q := by simp only [bitPlanAt,u,bitPlanApply,p,start,wordFrameBitControl,P,q]
        exact ⟨_,bitPlanTwo C sel (start (.load i)) p q rfl J,⟨rfl,W,stackBit_erase C stack .port old S,trivial⟩⟩
      | frame a =>
        let q : WordFrameBitPlan A m := ⟨.main .bad,none,some (.move .right)⟩
        have J : bitPlanAt C sel u = q := by simp only [bitPlanAt,u,bitPlanApply,p,start,wordFrameBitControl,P,q]
        exact ⟨_,bitPlanTwo C sel (start (.load i)) p q rfl J,⟨rfl,W,stackBit_restore C stack (.frame a::old) S,trivial⟩⟩
  | rewind i =>
    let p : WordFrameBitPlan A m := ⟨.rewinding i,some (i,.keep,.left),none⟩
    let u := bitPlanApply C sel (start (.rewind i)) p
    cases E : (w i).past with
    | nil =>
      let q : WordFrameBitPlan A m := ⟨.main (.popChoose ⟨i.val,by omega⟩),some (i,.keep,.right),none⟩
      have V : w i = ⟨[],(w i).rest⟩ := by cases X : w i; simp_all
      have F : (u.bank (sel i) false).current = false := by
        simp only [u,bitPlanApply,start,p,bitBank_here]
        have Z : WordBitView (bank (sel i)) ⟨[],(w i).rest⟩ :=
          Eq.mp (congrArg (WordBitView (bank (sel i))) V) (W i)
        exact congrFun (wordBitView_probeEmpty _ _ Z) false
      have J : bitPlanAt C sel u = q := by
        change wordFrameBitControl C sel (.rewinding i) (fun a b => (u.bank a b).current) _ = _
        simp only [wordFrameBitControl,F,Bool.false_eq_true,ite_false,q]
      have T : (wordFrameTick (⟨.rewind i,w,z⟩ : WordFrameState A m)).1 =
          ⟨.popChoose ⟨i.val,by omega⟩,w,z⟩ := by simp only [wordFrameTick,E]; rfl
      rw [T]
      exact ⟨_,bitPlanTwo C sel (start (.rewind i)) p q rfl J,⟨rfl,bitBank_restore sel bank i w W E,S,trivial⟩⟩
    | cons b past =>
      let q : WordFrameBitPlan A m := ⟨.main (.rewind i),none,none⟩
      have V : w i = ⟨b::past,(w i).rest⟩ := by cases X : w i; simp_all
      have Y : WordBitView (u.bank (sel i)) ⟨past,b::(w i).rest⟩ := by
        simp only [u,bitPlanApply,start,p,bitBank_here]
        exact wordBitView_moveLeft _ _ _ _ (V ▸ W i)
      have F : (u.bank (sel i) false).current = true := Y.current false
      have J : bitPlanAt C sel u = q := by
        change wordFrameBitControl C sel (.rewinding i) (fun a b => (u.bank a b).current) _ = _
        simp only [wordFrameBitControl,F,ite_true,q]
      have M := bitBank_update sel bank i .keep .left w ⟨past,b::(w i).rest⟩ W Y
      have T : (wordFrameTick (⟨.rewind i,w,z⟩ : WordFrameState A m)).1 =
          ⟨.rewind i,bitSlotsPut w i ⟨past,b::(w i).rest⟩,z⟩ := by simp only [wordFrameTick,E]; rfl
      rw [T]
      exact ⟨_,bitPlanTwo C sel (start (.rewind i)) p q rfl J,⟨rfl,M,S,trivial⟩⟩

/-- The tariff counts exactly which existing transitions perform a
second physical probe step; it never prices an implicit word copy. -/
def wordFrameBitReceipt {A : Type} {m : Nat} : Nat → WordFrameState A m → Nat
  | 0,_ => 0
  | t+1,s => wordFrameBitTariff s.phase+wordFrameBitReceipt t (wordFrameTick s).1

theorem wordFrameBitReceipt_le {A : Type} {m : Nat} (t : Nat) (s : WordFrameState A m) :
    wordFrameBitReceipt t s ≤ 2*t := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    have H := ih (wordFrameTick s).1
    have B : wordFrameBitTariff s.phase ≤ 2 := by
      cases s.phase with
      | popChoose i => simp only [wordFrameBitTariff]; split <;> omega
      | _ => simp [wordFrameBitTariff]
    change wordFrameBitTariff s.phase+wordFrameBitReceipt t (wordFrameTick s).1 ≤ 2*(t+1)
    omega

theorem wordFrameBit_execute {A J I : Type} [DecidableEq J] {m : Nat}
    (C : ContinuationColumnCodec (WordFrameCell A) I) (sel : Fin m ↪ J)
    (t : Nat) (s : WordFrameState A m) (b : WordFrameBitState A J I m)
    (H : WordFrameBitView C sel b s) :
    ∃ r, execute (wordFrameBitTick C sel) (wordFrameBitReceipt t s) b = (r,[]) ∧
      WordFrameBitView C sel r (execute wordFrameTick t s).1 := by
  induction t generalizing s b with
  | zero => exact ⟨b,rfl,H⟩
  | succ t ih =>
    have E : b = ⟨.main s.phase,b.bank,b.stack⟩ := by
      rcases b with ⟨p,bk,st⟩
      have Q : p = .main s.phase := H.phase
      subst p
      rfl
    obtain ⟨u,F,U⟩ := wordFrameBit_step C sel s b.bank b.stack H.words H.stack H.drain
    rw [← E] at F
    obtain ⟨v,G,V⟩ := ih (wordFrameTick s).1 u U
    refine ⟨v,?_,?_⟩
    · simp only [wordFrameBitReceipt,execute_add,F,G,List.nil_append]
    · exact V

/-- Select the actual loan coordinates from the already determined
Toom layout. It is an injection into the same physical pair bank;
the three acting raw rails are not chosen by the scanner. -/
def toomFrameBitSelect {k : Nat} (a : ToomRoleLayout k) :
    Fin (toomRoleLoanCount k) ↪ ToomGlobalRole k :=
  ⟨fun i => a (.inr i),fun _ _ e => Sum.inr.inj (a.injective e)⟩

private theorem toomFrameRawNotLoan {k : Nat} (a : ToomRoleLayout k) (r : Fin 3)
    (i : Fin (toomRoleLoanCount k)) : a (.inl r) ≠ toomFrameBitSelect a i :=
  fun E => by
    have H : (Sum.inl r : ToomGlobalRole k) = .inr i := a.injective E
    nomatch H

def toomFrameBitWords {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (i : Nat) : List Bool :=
  if h : i < toomRoleLoanCount k then (routeToomLoans a p ⟨i,h⟩).rest else []

private theorem toomFrameBitWords_mount {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (R : ∀ j, (p j).past=[]) :
    (fun i : Fin (toomRoleLoanCount k) => (⟨[],toomFrameBitWords a p i.val⟩ : WordHead)) = routeToomLoans a p := by
  funext i
  rw [toomFrameBitWords,dite_eq_left i.isLt]
  have H := R (a (.inr i))
  change (⟨[],(p (a (.inr i))).rest⟩ : WordHead) = p (a (.inr i))
  cases E : p (a (.inr i))
  simp only [E] at H
  simp only [H]

/-- Full physical save of the actual selected loan tapes. The
existing role-routing observer and stack image are unchanged, and
all raw physical pairs remain exactly themselves. -/
theorem mountedToomFrameBitsPush {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape)
    (tracks : ToomContinuationLane k → ContinuationBitTape)
    (W : ∀ j, WordBitView (bank j) (p j)) (S : ContinuationBitView (toomContinuationCodec k) tracks older)
    (R : ∀ j, (p j).past=[]) :
    let b := toomChildRoleLayout a i
    let sel := toomFrameBitSelect b
    let tag : ToomRoleTag k := ⟨compactToomRoleLayout a,i⟩
    let words := toomFrameBitWords b p
    let s := wordFramePushInput tag (routeToomLoans b p) older
    let t := 2*wordFramePayload words (toomRoleLoanCount k)+3*toomRoleLoanCount k+2
    ∃ endState,
      execute (wordFrameBitTick (toomContinuationCodec k) sel) (wordFrameBitReceipt t s)
        ⟨.main s.phase,bank,tracks⟩ = (endState,[]) ∧
      endState.phase = .main .pushed ∧
      (∀ j, WordBitView (endState.bank (sel j)) ⟨[],[]⟩) ∧
      ContinuationBitView (toomContinuationCodec k) endState.stack (toomRoleImage a i p older) ∧
      ∀ j : Fin 3, endState.bank (b (.inl j)) = bank (b (.inl j)) := by
  intro b sel tag words s t
  let C := toomContinuationCodec k
  let f : WordFrameBitState (ToomRoleTag k) (ToomGlobalRole k) (ToomContinuationLane k)
      (toomRoleLoanCount k) := ⟨.main s.phase,bank,tracks⟩
  have H : WordFrameBitView C sel f s := ⟨rfl,fun j => W (b (.inr j)),S,trivial⟩
  obtain ⟨u,E,V⟩ := wordFrameBit_execute C sel t s f H
  have P := mountedWordFramePush (toomRoleLoanCount k) words tag older
  have L : (fun i : Fin (toomRoleLoanCount k) => (⟨[],words i.val⟩ : WordHead)) =
      routeToomLoans b p := toomFrameBitWords_mount b p R
  rw [L] at P
  change execute wordFrameTick t s = _ at P
  rw [P] at V
  exact ⟨u,E,V.phase,V.words,V.stack,fun j => by
    have A := wordFrameBit_unselected C sel f (wordFrameBitReceipt t s) (b (.inl j)) (toomFrameRawNotLoan b j)
    rw [E] at A
    exact A⟩

/-- Full physical restoration of the actual loan tapes. The active
raw rails may now hold a product; their binary tapes are not touched.
The older role cursor and tag returned by the real scanner match. -/
theorem mountedToomFrameBitsPop {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k)
    (bank : ToomGlobalRole k → Bool → ContinuationBitTape)
    (tracks : ToomContinuationLane k → ContinuationBitTape)
    (W : ∀ j, WordBitView (bank (toomFrameBitSelect (toomChildRoleLayout a i) j)) ⟨[],[]⟩)
    (S : ContinuationBitView (toomContinuationCodec k) tracks (toomRoleImage a i p older))
    (R : ∀ j, (p j).past=[]) :
    let b := toomChildRoleLayout a i
    let sel := toomFrameBitSelect b
    let tag : ToomRoleTag k := ⟨compactToomRoleLayout a,i⟩
    let words := toomFrameBitWords b p
    let s := wordFramePopInput (toomRoleBlankLoans k) (toomRoleImage a i p older)
    let t := 2*wordFramePayload words (toomRoleLoanCount k)+3*toomRoleLoanCount k+1
    ∃ endState,
      execute (wordFrameBitTick (toomContinuationCodec k) sel) (wordFrameBitReceipt t s)
        ⟨.main s.phase,bank,tracks⟩ = (endState,[]) ∧
      endState.phase = .main (.popped tag) ∧
      (∀ j, WordBitView (endState.bank (sel j)) (p (sel j))) ∧
      ContinuationBitView (toomContinuationCodec k) endState.stack older ∧
      ∀ j : Fin 3, endState.bank (b (.inl j)) = bank (b (.inl j)) := by
  intro b sel tag words s t
  let C := toomContinuationCodec k
  let f : WordFrameBitState (ToomRoleTag k) (ToomGlobalRole k) (ToomContinuationLane k)
      (toomRoleLoanCount k) := ⟨.main s.phase,bank,tracks⟩
  have H : WordFrameBitView C sel f s := ⟨rfl,W,S,trivial⟩
  obtain ⟨u,E,V⟩ := wordFrameBit_execute C sel t s f H
  have P := mountedWordFramePop (toomRoleLoanCount k) words tag older
  change execute wordFrameTick t s = _ at P
  have L : (fun i : Fin (toomRoleLoanCount k) => (⟨[],words i.val⟩ : WordHead)) =
      routeToomLoans b p := toomFrameBitWords_mount b p R
  rw [L] at P
  rw [P] at V
  exact ⟨u,E,V.phase,V.words,V.stack,fun j => by
    have A := wordFrameBit_unselected C sel f (wordFrameBitReceipt t s) (b (.inl j)) (toomFrameRawNotLoan b j)
    rw [E] at A
    exact A⟩
private abbrev WordFramePhaseCode (A : Type) (m : Nat) :=
  (A ⊕ A) ⊕ ((Fin (m+1) ⊕ Fin (m+1)) ⊕ ((Fin 4 × Fin m) ⊕ Fin 2))

private def wordFramePhaseCode {A : Type} {m : Nat} :
    WordFramePhase A m → WordFramePhaseCode A m
  | .pushHeader a => .inl (.inl a)
  | .popped a => .inl (.inr a)
  | .pushChoose i => .inr (.inl (.inl i))
  | .popChoose i => .inr (.inl (.inr i))
  | .gather i => .inr (.inr (.inl (0,i)))
  | .drain i => .inr (.inr (.inl (1,i)))
  | .load i => .inr (.inr (.inl (2,i)))
  | .rewind i => .inr (.inr (.inl (3,i)))
  | .pushed => .inr (.inr (.inr 0))
  | .bad => .inr (.inr (.inr 1))

private def wordFramePhaseDecode {A : Type} {m : Nat} :
    WordFramePhaseCode A m → WordFramePhase A m
  | .inl (.inl a) => .pushHeader a
  | .inl (.inr a) => .popped a
  | .inr (.inl (.inl i)) => .pushChoose i
  | .inr (.inl (.inr i)) => .popChoose i
  | .inr (.inr (.inl (0,i))) => .gather i
  | .inr (.inr (.inl (1,i))) => .drain i
  | .inr (.inr (.inl (2,i))) => .load i
  | .inr (.inr (.inl (_,i))) => .rewind i
  | .inr (.inr (.inr 0)) => .pushed
  | .inr (.inr (.inr _)) => .bad

private theorem wordFramePhase_finite (A : Type) [Finite A] (m : Nat) : Finite (WordFramePhase A m) := by
  let f : Fintype (WordFramePhaseCode A m) := by
    letI : Fintype A := Fintype.ofFinite A
    infer_instance
  exact @Finite.of_injective _ _ (@Finite.of_fintype _ f) wordFramePhaseCode
    ((show Function.LeftInverse wordFramePhaseDecode wordFramePhaseCode from fun x => by cases x <;> rfl).injective)

private def wordFrameBitPhaseCode {A : Type} {m : Nat} :
    WordFrameBitPhase A m → WordFramePhase A m ⊕ Option (Fin 3 × Fin m)
  | .main p => .inl p
  | .draining i => .inr (some (0,i))
  | .loading i => .inr (some (1,i))
  | .rewinding i => .inr (some (2,i))
  | .readingHeader => .inr none

private def wordFrameBitPhaseDecode {A : Type} {m : Nat} :
    WordFramePhase A m ⊕ Option (Fin 3 × Fin m) → WordFrameBitPhase A m
  | .inl p => .main p
  | .inr (some (0,i)) => .draining i
  | .inr (some (1,i)) => .loading i
  | .inr (some (_,i)) => .rewinding i
  | .inr none => .readingHeader

theorem wordFrameBitPhase_finite (A : Type) [Finite A] (m : Nat) : Finite (WordFrameBitPhase A m) := by
  let f : Fintype (WordFramePhase A m ⊕ Option (Fin 3 × Fin m)) := by
    letI : Fintype (WordFramePhase A m) := @Fintype.ofFinite _ (wordFramePhase_finite A m)
    infer_instance
  exact @Finite.of_injective _ _ (@Finite.of_fintype _ f) wordFrameBitPhaseCode
    ((show Function.LeftInverse wordFrameBitPhaseDecode wordFrameBitPhaseCode from fun x => by cases x <;> rfl).injective)

theorem toomFrameBitControl_finite (k : Nat) :
    Finite (WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k) ×
      (ToomGlobalRole k → Bool → Bool) × (ToomContinuationLane k → Bool)) := by
  let f : Fintype (WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k) ×
      (ToomGlobalRole k → Bool → Bool) × (ToomContinuationLane k → Bool)) := by
    letI : Fintype (WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k)) :=
      @Fintype.ofFinite _ (@wordFrameBitPhase_finite _ (toomRoleTagFinite k) _)
    infer_instance
  exact @Finite.of_fintype _ f

end PrimeFieldTapeLedger.ReducedAddTape
