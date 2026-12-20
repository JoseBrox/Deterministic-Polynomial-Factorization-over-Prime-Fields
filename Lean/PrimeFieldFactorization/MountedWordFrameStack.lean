import PrimeFieldFactorization.RadixOutputWindow

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- A fixed alphabet once the caller fixes its finite continuation tags.
The stack list is the left prefix at the physical rightmost cursor,
in nearest-cell-first order. The suffix to the right is blank. -/
inductive WordFrameCell (Tag : Type) where
  | data (bit : Bool)
  | port
  | frame (tag : Tag)

inductive WordFramePhase (Tag : Type) (m : Nat) where
  | pushHeader (tag : Tag)
  | pushChoose (n : Fin (m+1))
  | gather (i : Fin m)
  | drain (i : Fin m)
  | pushed
  | popChoose (n : Fin (m+1))
  | load (i : Fin m)
  | rewind (i : Fin m)
  | popped (tag : Tag)
  | bad

structure WordFrameState (Tag : Type) (m : Nat) where
  phase : WordFramePhase Tag m
  slots : Fin m → WordHead
  stack : List (WordFrameCell Tag)

private def setFrameSlot {m : Nat} (ports : Fin m → WordHead) (i : Fin m) (value : WordHead) :
    Fin m → WordHead := fun j => if j=i then value else ports j

@[simp] private theorem setFrameAt {m : Nat} (s : Fin m → WordHead) (i : Fin m) (p : WordHead) :
    setFrameSlot s i p i = p := by simp [setFrameSlot]

private theorem setFrameTwice {m : Nat} (s : Fin m → WordHead) (i : Fin m) (p q : WordHead) :
    setFrameSlot (setFrameSlot s i p) i q = setFrameSlot s i q := by
  funext j
  by_cases H : j=i <;> simp [setFrameSlot,H]

private theorem setFrameSame {m : Nat} (s : Fin m → WordHead) (i : Fin m) :
    setFrameSlot s i (s i) = s := by
  funext j
  by_cases H : j=i <;> simp [setFrameSlot,H]

private def pushCount {m : Nat} (i : Fin m) : Fin (m+1) :=
  ⟨i.val+1,by have := i.isLt; omega⟩

private def popCount {m : Nat} (i : Fin m) : Fin (m+1) :=
  ⟨i.val,by have := i.isLt; omega⟩

/-- The selected tape is moved one cell at a time. Push first gathers
to the actual right edge, then erases leftward while appending bits to
the stack. Pop removes one actual stack cell and writes one target cell;
it detects delimiters and physically rewinds every restored tape. -/
def wordFrameTick {Tag : Type} {m : Nat} (s : WordFrameState Tag m) :
    WordFrameState Tag m × List Bool :=
  match s.phase with
  | .pushHeader tag => (⟨.pushChoose ⟨0,by omega⟩,s.slots,.frame tag::s.stack⟩,[])
  | .pushChoose p =>
    if h : p.val < m then (⟨.gather ⟨p.val,h⟩,s.slots,.port::s.stack⟩,[])
    else ({s with phase := .pushed},[])
  | .gather i =>
    match (s.slots i).rest with
    | [] => ({s with phase := .drain i},[])
    | b::bs => ({s with slots := setFrameSlot s.slots i ((s.slots i).advance b bs)},[])
  | .drain i =>
    match (s.slots i).past with
    | [] => ({s with phase := .pushChoose (pushCount i)},[])
    | b::bs =>
      ({s with slots := setFrameSlot s.slots i ⟨bs,(s.slots i).rest⟩,stack := .data b::s.stack},[])
  | .pushed => (s,[])
  | .popChoose p =>
    if h : p.val = 0 then
      match s.stack with
      | .frame tag::older => ({s with phase := .popped tag,stack := older},[])
      | _ => ({s with phase := .bad},[])
    else ({s with phase := .load ⟨p.val-1,by have := p.isLt; omega⟩},[])
  | .load i =>
    match s.stack with
    | .data bit::older =>
      ({s with slots := setFrameSlot s.slots i ⟨bit::(s.slots i).past,(s.slots i).rest.tail⟩,
                stack := older},[])
    | .port::older => ({s with phase := .rewind i,stack := older},[])
    | _ => ({s with phase := .bad},[])
  | .rewind i =>
    match (s.slots i).past with
    | [] => ({s with phase := .popChoose (popCount i)},[])
    | b::bs => ({s with slots := setFrameSlot s.slots i ⟨bs,b::(s.slots i).rest⟩},[])
  | .popped _ | .bad => (s,[])

/-- Rewound initial frame, top cursor at the first blank to its right.
No source shape or stack prefix is made or copied by the entry. -/
def wordFramePushInput {Tag : Type} {m : Nat} (tag : Tag)
    (slots : Fin m → WordHead) (older : List (WordFrameCell Tag)) : WordFrameState Tag m :=
  ⟨.pushHeader tag,slots,older⟩

def wordFramePopInput {Tag : Type} {m : Nat} (slots : Fin m → WordHead)
    (stack : List (WordFrameCell Tag)) : WordFrameState Tag m :=
  ⟨.popChoose ⟨m,by omega⟩,slots,stack⟩

private theorem gatherFrameSlot {Tag : Type} {m : Nat} (slots : Fin m → WordHead)
    (i : Fin m) (bits past : List Bool) (stack : List (WordFrameCell Tag)) :
    execute wordFrameTick (bits.length+1) ⟨.gather i,setFrameSlot slots i ⟨past,bits⟩,stack⟩ =
      (⟨.drain i,setFrameSlot slots i ⟨bits.reverse++past,[]⟩,stack⟩,[]) := by
  induction bits generalizing past with
  | nil => simp [execute,wordFrameTick]
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [wordFrameTick,setFrameAt,WordHead.advance,setFrameTwice,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem drainFrameSlot {Tag : Type} {m : Nat} (slots : Fin m → WordHead)
    (i : Fin m) (past : List Bool) (stack : List (WordFrameCell Tag)) :
    execute wordFrameTick (past.length+1) ⟨.drain i,setFrameSlot slots i ⟨past,[]⟩,stack⟩ =
      (⟨.pushChoose (pushCount i),setFrameSlot slots i ⟨[],[]⟩,
        past.reverse.map WordFrameCell.data++stack⟩,[]) := by
  induction past generalizing stack with
  | nil => simp [execute,wordFrameTick]
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [wordFrameTick,setFrameAt,setFrameTwice,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem loadFrameSlot {Tag : Type} {m : Nat} (slots : Fin m → WordHead)
    (i : Fin m) (bits past : List Bool) (older : List (WordFrameCell Tag)) :
    execute wordFrameTick (bits.length+1)
      ⟨.load i,setFrameSlot slots i ⟨past,[]⟩,bits.map WordFrameCell.data++WordFrameCell.port::older⟩ =
      (⟨.rewind i,setFrameSlot slots i ⟨bits.reverse++past,[]⟩,older⟩,[]) := by
  induction bits generalizing past with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [List.map_cons,List.cons_append,wordFrameTick,setFrameAt,List.tail_nil,
      setFrameTwice,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem rewindFrameSlot {Tag : Type} {m : Nat} (slots : Fin m → WordHead)
    (i : Fin m) (past rest : List Bool) (older : List (WordFrameCell Tag)) :
    execute wordFrameTick (past.length+1) ⟨.rewind i,setFrameSlot slots i ⟨past,rest⟩,older⟩ =
      (⟨.popChoose (popCount i),setFrameSlot slots i ⟨[],past.reverse++rest⟩,older⟩,[]) := by
  induction past generalizing rest with
  | nil => simp [execute,wordFrameTick]
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [wordFrameTick,setFrameAt,setFrameTwice,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem pushFrameSlot {Tag : Type} {m : Nat} (slots : Fin m → WordHead)
    (i : Fin m) (bits : List Bool) (older : List (WordFrameCell Tag)) (h : slots i = ⟨[],bits⟩) :
    execute wordFrameTick (2*bits.length+3)
      ⟨.pushChoose (popCount i),slots,older⟩ =
      (⟨.pushChoose (pushCount i),setFrameSlot slots i ⟨[],[]⟩,
        bits.map WordFrameCell.data++WordFrameCell.port::older⟩,[]) := by
  have B : wordFrameTick (⟨.pushChoose (popCount i),slots,older⟩ : WordFrameState Tag m) =
      (⟨.gather i,slots,WordFrameCell.port::older⟩,[]) := by simp [wordFrameTick,popCount,i.isLt]
  have C := gatherFrameSlot slots i bits [] (WordFrameCell.port::older)
  rw [← h,setFrameSame,List.append_nil] at C
  have D := drainFrameSlot slots i bits.reverse (WordFrameCell.port::older)
  simp only [List.length_reverse,List.reverse_reverse] at D
  rw [show 2*bits.length+3 = ((bits.length+1)+(bits.length+1))+1 by omega,execute.eq_2,B]
  simp only [execute_add,C,D,List.nil_append]

private theorem popFrameSlot {Tag : Type} {m : Nat} (slots : Fin m → WordHead)
    (i : Fin m) (bits : List Bool) (older : List (WordFrameCell Tag)) (h : slots i = ⟨[],[]⟩) :
    execute wordFrameTick (2*bits.length+3)
      ⟨.popChoose (pushCount i),slots,bits.map WordFrameCell.data++WordFrameCell.port::older⟩ =
      (⟨.popChoose (popCount i),setFrameSlot slots i ⟨[],bits⟩,older⟩,[]) := by
  have B : wordFrameTick (⟨.popChoose (pushCount i),slots,
        bits.map WordFrameCell.data++WordFrameCell.port::older⟩ : WordFrameState Tag m) =
      (⟨.load i,slots,bits.map WordFrameCell.data++WordFrameCell.port::older⟩,[]) := by
    simp [wordFrameTick,pushCount]
  have C := loadFrameSlot slots i bits [] older
  rw [← h,setFrameSame,List.append_nil] at C
  have D := rewindFrameSlot slots i bits.reverse [] older
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at D
  rw [show 2*bits.length+3 = ((bits.length+1)+(bits.length+1))+1 by omega,execute.eq_2,B]
  simp only [execute_add,C,D,List.nil_append]

/-- The proof-only payload and top-first tape encoding. The runtime
controller never evaluates this definition or copies a list wholesale. -/
def wordFramePayload (words : Nat → List Bool) : Nat → Nat
  | 0 => 0
  | t+1 => wordFramePayload words t + (words t).length

def wordFramePrefix {Tag : Type} (words : Nat → List Bool) :
    Nat → List (WordFrameCell Tag) → List (WordFrameCell Tag)
  | 0,older => older
  | t+1,older => (words t).map WordFrameCell.data++WordFrameCell.port::wordFramePrefix words t older

def wordFrameImage {Tag : Type} (words : Nat → List Bool) (m : Nat) (tag : Tag)
    (older : List (WordFrameCell Tag)) : List (WordFrameCell Tag) :=
  wordFramePrefix words m (WordFrameCell.frame tag::older)

private def frameBanks (m t : Nat) (words : Nat → List Bool) : Fin m → WordHead :=
  fun i => if i.val<t then ⟨[],[]⟩ else ⟨[],words i.val⟩

private theorem frameSlotAt {m : Nat} (words : Nat → List Bool) (i : Fin m) :
    frameBanks m i.val words i = ⟨[],words i.val⟩ := by simp [frameBanks]

private theorem frameSlotNextAt {m : Nat} (words : Nat → List Bool) (i : Fin m) :
    frameBanks m (i.val+1) words i = ⟨[],[]⟩ := by simp [frameBanks]

private theorem frameBanksAdvance {m : Nat} (words : Nat → List Bool) (i : Fin m) :
    setFrameSlot (frameBanks m i.val words) i ⟨[],[]⟩ = frameBanks m (i.val+1) words := by
  funext j
  by_cases H : j=i
  · subst j
    simp [setFrameSlot,frameBanks]
  · have K : j.val ≠ i.val := fun E => H (Fin.ext E)
    have E : j.val<i.val+1 ↔ j.val<i.val := by omega
    simp [setFrameSlot,frameBanks,H,E]

private theorem frameBanksRetreat {m : Nat} (words : Nat → List Bool) (i : Fin m) :
    setFrameSlot (frameBanks m (i.val+1) words) i ⟨[],words i.val⟩ = frameBanks m i.val words := by
  funext j
  by_cases H : j=i
  · subst j
    simp [setFrameSlot,frameBanks]
  · have K : j.val ≠ i.val := fun E => H (Fin.ext E)
    have E : j.val<i.val+1 ↔ j.val<i.val := by omega
    simp [setFrameSlot,frameBanks,H,E]

private theorem pushFramePrefix {Tag : Type} (m t : Nat) (fit : t ≤ m)
    (words : Nat → List Bool) (older : List (WordFrameCell Tag)) :
    execute wordFrameTick (2*wordFramePayload words t+3*t)
      ⟨.pushChoose ⟨0,by omega⟩,frameBanks m 0 words,older⟩ =
      (⟨.pushChoose ⟨t,by omega⟩,frameBanks m t words,wordFramePrefix words t older⟩,[]) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let i : Fin m := ⟨t,by omega⟩
    have H := ih (by omega)
    have A := pushFrameSlot (frameBanks m t words) i (words t) (wordFramePrefix words t older)
      (frameSlotAt words i)
    have C : 2*wordFramePayload words (t+1)+3*(t+1) =
        (2*wordFramePayload words t+3*t)+(2*(words t).length+3) := by
      rw [wordFramePayload]; omega
    rw [C,execute_add,H]
    simpa only [popCount,pushCount,i,wordFramePrefix,frameBanksAdvance words i,List.nil_append] using A

private theorem popFramePrefix {Tag : Type} (m t : Nat) (fit : t ≤ m)
    (words : Nat → List Bool) (older : List (WordFrameCell Tag)) (tag : Tag) :
    execute wordFrameTick (2*wordFramePayload words t+3*t+1)
      ⟨.popChoose ⟨t,by omega⟩,frameBanks m t words,wordFramePrefix words t (WordFrameCell.frame tag::older)⟩ =
      (⟨.popped tag,frameBanks m 0 words,older⟩,[]) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let i : Fin m := ⟨t,by omega⟩
    have H := ih (by omega)
    have A := popFrameSlot (frameBanks m (t+1) words) i (words t)
      (wordFramePrefix words t (WordFrameCell.frame tag::older)) (frameSlotNextAt words i)
    have C : 2*wordFramePayload words (t+1)+3*(t+1)+1 =
        (2*(words t).length+3)+(2*wordFramePayload words t+3*t+1) := by
      rw [wordFramePayload]; omega
    rw [C,execute_add,wordFramePrefix]
    rw [show (⟨t+1,by omega⟩ : Fin (m+1)) = pushCount i from rfl,A]
    have B : setFrameSlot (frameBanks m (t+1) words) i ⟨[],words t⟩ = frameBanks m t words :=
      frameBanksRetreat words i
    have X : execute wordFrameTick (2*wordFramePayload words t+3*t+1)
        ⟨.popChoose (popCount i),setFrameSlot (frameBanks m (t+1) words) i ⟨[],words t⟩,
          wordFramePrefix words t (WordFrameCell.frame tag::older)⟩ =
        (⟨.popped tag,frameBanks m 0 words,older⟩,[]) := by rw [B]; exact H
    simp only [X,List.nil_append]

theorem wordFramePayloadBound (m b : Nat) (words : Nat → List Bool)
    (cap : ∀ i < m, (words i).length ≤ b) :
    wordFramePayload words m ≤ m*b := by
  induction m with
  | zero => simp [wordFramePayload]
  | succ m ih =>
    have H := ih (fun i hi => cap i (by omega))
    have L := cap m (by omega)
    rw [wordFramePayload,Nat.succ_mul]
    omega

/-- Actual push from rewound ports. All m ports finish physically blank
at their origins, and the previous stack (of arbitrary depth) is
preserved underneath the appended frame and continuation tag. -/
theorem mountedWordFramePush {Tag : Type} (m : Nat) (words : Nat → List Bool)
    (tag : Tag) (older : List (WordFrameCell Tag)) :
    execute wordFrameTick (2*wordFramePayload words m+3*m+2)
      (wordFramePushInput tag (fun i : Fin m => ⟨[],words i.val⟩) older) =
      (⟨.pushed,fun _ => ⟨[],[]⟩,wordFrameImage words m tag older⟩,[]) := by
  let cost := 2*wordFramePayload words m+3*m
  have E : (fun i : Fin m => (⟨[],words i.val⟩ : WordHead)) = frameBanks m 0 words := by
    funext i; simp [frameBanks]
  have F : frameBanks m m words = fun _ => ⟨[],[]⟩ := by
    funext i; simp [frameBanks,i.isLt]
  change execute wordFrameTick (cost+2) _ = _
  rw [wordFramePushInput,E,show cost+2 = (cost+1)+1 by omega,execute.eq_2]
  have A : execute wordFrameTick cost
      (⟨.pushChoose ⟨0,by omega⟩,frameBanks m 0 words,WordFrameCell.frame tag::older⟩ : WordFrameState Tag m) =
      (⟨.pushChoose ⟨m,by omega⟩,frameBanks m m words,wordFramePrefix words m (WordFrameCell.frame tag::older)⟩,[]) :=
    pushFramePrefix m m (Nat.le_refl _) words (WordFrameCell.frame tag::older)
  simp only [wordFrameTick,List.nil_append,execute_add]
  rw [A,F]
  simp [execute,wordFrameTick,wordFrameImage]

/-- Actual pop from a well-framed top of stack. Restores every saved
word, its rewound cursor, the exact finite continuation tag, and the
previous physical stack boundary. All temporary cells of this frame
are erased as they are read. -/
theorem mountedWordFramePop {Tag : Type} (m : Nat) (words : Nat → List Bool)
    (tag : Tag) (older : List (WordFrameCell Tag)) :
    execute wordFrameTick (2*wordFramePayload words m+3*m+1)
      (wordFramePopInput (fun _ : Fin m => ⟨[],[]⟩) (wordFrameImage words m tag older)) =
      (⟨.popped tag,fun i => ⟨[],words i.val⟩,older⟩,[]) := by
  have E : frameBanks m 0 words = fun i => ⟨[],words i.val⟩ := by
    funext i; simp [frameBanks]
  have F : frameBanks m m words = fun _ => ⟨[],[]⟩ := by
    funext i; simp [frameBanks,i.isLt]
  simpa only [wordFramePopInput,wordFrameImage,E,F] using popFramePrefix m m (Nat.le_refl _) words older tag

end PrimeFieldTapeLedger.ReducedAddTape
