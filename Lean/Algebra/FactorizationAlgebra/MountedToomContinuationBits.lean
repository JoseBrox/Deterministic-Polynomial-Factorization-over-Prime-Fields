import FactorizationAlgebra.MountedToomFlatRecursion

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Zipper for a standard two-way bit tape, blank bit `false`.
The two lists are physical half-tapes, not finite-control fields. -/
structure ContinuationBitTape where
  left : List Bool
  current : Bool
  right : List Bool

inductive ContinuationBitMove where
  | left
  | stay
  | right

/-- One write at the scanned cell and one head step per tape. -/
def continuationBitStep (t : ContinuationBitTape) (write : Bool) :
    ContinuationBitMove → ContinuationBitTape
  | .left => ⟨t.left.tail,t.left.headD false,write::t.right⟩
  | .stay => ⟨t.left,write,t.right⟩
  | .right => ⟨write::t.left,t.right.headD false,t.right.tail⟩

structure ContinuationColumnCodec (A I : Type) where
  encode : A → I → Bool
  decode : (I → Bool) → Option A
  readCode : ∀ a, decode (encode a) = some a
  readBlank : decode (fun _ => false) = none

inductive ContinuationBitPhase (A : Type) where
  | write (a : A)
  | probe
  | inspect
  | written
  | popped (a : A)
  | retained (peeked : Option A)

structure ContinuationBitState (A I : Type) where
  phase : ContinuationBitPhase A
  tracks : I → ContinuationBitTape

/-- The transition table sees only its finite phase and the bits
under the fixed heads. In particular it cannot inspect either
half-tape or perform any uncharged scan of stack cells. -/
def continuationBitControl {A I : Type} (C : ContinuationColumnCodec A I)
    (accept : A → Bool) (phase : ContinuationBitPhase A) (read : I → Bool) :
    ContinuationBitPhase A × (I → Bool) × ContinuationBitMove :=
  match phase with
  | .write a => (.written,C.encode a,.right)
  | .probe => (.inspect,read,.left)
  | .inspect =>
    match C.decode read with
    | some a =>
      if accept a then (.popped a,fun _ => false,.stay)
      else (.retained (some a),read,.right)
    | none => (.retained none,read,.right)
  | .written | .popped _ | .retained _ => (phase,read,.stay)

def continuationBitTick {A I : Type} (C : ContinuationColumnCodec A I)
    (accept : A → Bool) (s : ContinuationBitState A I) :
    ContinuationBitState A I × List Bool :=
  let u := continuationBitControl C accept s.phase (fun i => (s.tracks i).current)
  (⟨u.1,fun i => continuationBitStep (s.tracks i) (u.2.1 i) u.2.2⟩,[])

private def blankHalf (xs : List Bool) : Prop := ∀ b ∈ xs, b = false

private theorem blankHead {xs : List Bool} (h : blankHalf xs) : xs.headD false = false := by
  cases xs with
  | nil => rfl
  | cons a as => exact h a (by simp)

private theorem blankTail {xs : List Bool} (h : blankHalf xs) : blankHalf xs.tail := by
  cases xs with
  | nil => exact fun b h => False.elim (List.not_mem_nil h)
  | cons a as => exact fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- Head alignment at the blank frontier. Trailing representations
of blank cells are intentionally invisible on both halves. -/
structure ContinuationBitView {A I : Type} (C : ContinuationColumnCodec A I)
    (t : I → ContinuationBitTape) (stack : List A) : Prop where
  left : ∀ i, ∃ padding, (t i).left = stack.map (fun a => C.encode a i)++padding ∧ blankHalf padding
  current : ∀ i, (t i).current = false
  right : ∀ i, blankHalf (t i).right

def continuationBitMount {A I : Type} (C : ContinuationColumnCodec A I) (s : List A) :
    I → ContinuationBitTape := fun i => ⟨s.map (fun a => C.encode a i),false,[]⟩

theorem continuationBitMount_view {A I : Type} (C : ContinuationColumnCodec A I) (s : List A) :
    ContinuationBitView C (continuationBitMount C s) s := by
  refine ⟨fun i => ⟨[],by simp [continuationBitMount],?_⟩,fun _ => rfl,?_⟩
  · intro b H
    exact False.elim (List.not_mem_nil H)
  · intro i b H
    exact False.elim (List.not_mem_nil H)

/-- An actual push costs one simultaneous bit transition over the
fixed tracks: write the code at the cursor and move right. -/
theorem continuationBit_push {A I : Type} (C : ContinuationColumnCodec A I)
    (accept : A → Bool) (t : I → ContinuationBitTape) (s : List A) (a : A)
    (H : ContinuationBitView C t s) :
    ∃ t', execute (continuationBitTick C accept) 1 ⟨.write a,t⟩ = (⟨.written,t'⟩,[]) ∧
      ContinuationBitView C t' (a::s) := by
  let t' := fun i => continuationBitStep (t i) (C.encode a i) .right
  refine ⟨t',rfl,⟨?_,?_,?_⟩⟩
  · intro i
    obtain ⟨p,Hl,Hp⟩ := H.left i
    exact ⟨p,by simp only [t',continuationBitStep,Hl,List.map_cons,List.cons_append],Hp⟩
  · intro i
    exact blankHead (H.right i)
  · intro i
    exact blankTail (H.right i)

private def continuationPeek {I : Type} (t : I → ContinuationBitTape) :=
  fun i => continuationBitStep (t i) (t i).current .left

private theorem continuationPeek_code {A I : Type} (C : ContinuationColumnCodec A I)
    (t : I → ContinuationBitTape) (s : List A) (a : A)
    (H : ContinuationBitView C t (a::s)) :
    (fun i => (continuationPeek t i).current) = C.encode a := by
  funext i
  obtain ⟨padding,L,_⟩ := H.left i
  simp only [continuationPeek,continuationBitStep,L,List.map_cons,List.cons_append,List.headD_cons]

/-- Peek the previous column and consume it in the second real
bit transition. The previous stored code is erased at the new
frontier. No backing-up by tag length is treated as free. -/
theorem continuationBit_pop {A I : Type} (C : ContinuationColumnCodec A I)
    (accept : A → Bool) (t : I → ContinuationBitTape) (s : List A) (a : A)
    (H : ContinuationBitView C t (a::s)) (yes : accept a = true) :
    ∃ t', execute (continuationBitTick C accept) 2 ⟨.probe,t⟩ = (⟨.popped a,t'⟩,[]) ∧
      ContinuationBitView C t' s := by
  let u := continuationPeek t
  let v : I → ContinuationBitTape := fun i => continuationBitStep (u i) false .stay
  have E := continuationPeek_code C t s a H
  refine ⟨v,?_,⟨?_,fun _ => rfl,?_⟩⟩
  · have R : continuationBitTick C accept ⟨.probe,t⟩ = (⟨.inspect,u⟩,[]) := rfl
    have S : continuationBitTick C accept ⟨.inspect,u⟩ = (⟨.popped a,v⟩,[]) := by
      simp only [continuationBitTick,continuationBitControl,u,E,C.readCode,yes,ite_true]
      rfl
    simp only [execute.eq_2,execute.eq_1,R,S,List.nil_append]
  · intro i
    obtain ⟨padding,L,P⟩ := H.left i
    exact ⟨padding,by simp only [v,u,continuationPeek,continuationBitStep,L,List.map_cons,List.cons_append,List.tail_cons],P⟩
  · intro i b hb
    change b ∈ (t i).current::(t i).right at hb
    rcases List.mem_cons.mp hb with E|E
    · exact E.trans (H.current i)
    · exact H.right i b E

/-- A rejected peek restores the physical cursor without consuming
the observed occupied column; only its finite status is returned. -/
theorem continuationBit_retain {A I : Type} (C : ContinuationColumnCodec A I)
    (accept : A → Bool) (t : I → ContinuationBitTape) (s : List A) (a : A)
    (H : ContinuationBitView C t (a::s)) (no : accept a = false) :
    execute (continuationBitTick C accept) 2 ⟨.probe,t⟩ = (⟨.retained (some a),t⟩,[]) := by
  let u := continuationPeek t
  have E := continuationPeek_code C t s a H
  have T : (fun i => continuationBitStep (u i) (u i).current .right) = t := by
    funext i
    obtain ⟨padding,L,_⟩ := H.left i
    change (t i).left = C.encode a i::(s.map (fun x => C.encode x i)++padding) at L
    simp only [u,continuationPeek,continuationBitStep,L,List.headD_cons,List.tail_cons]
    rw [← L]
  have R : continuationBitTick C accept ⟨.probe,t⟩ = (⟨.inspect,u⟩,[]) := rfl
  have S : continuationBitTick C accept ⟨.inspect,u⟩ = (⟨.retained (some a),t⟩,[]) := by
    have D : C.decode (fun i => (u i).current) = some a := by rw [show (fun i => (u i).current) = C.encode a from E,C.readCode]
    simp only [continuationBitTick,continuationBitControl,D,no,Bool.false_eq_true,ite_false,T]
  simp only [execute.eq_2,execute.eq_1,R,S,List.nil_append]

/-- Same physical two-tick probe at root: the previous bit column
is blank. Moving back may materialize a representational blank,
but leaves every physical cell and the frontier unchanged. -/
theorem continuationBit_empty {A I : Type} (C : ContinuationColumnCodec A I)
    (accept : A → Bool) (t : I → ContinuationBitTape)
    (H : ContinuationBitView C t []) :
    ∃ t', execute (continuationBitTick C accept) 2 ⟨.probe,t⟩ = (⟨.retained none,t'⟩,[]) ∧
      ContinuationBitView C t' [] := by
  let u := continuationPeek t
  let v : I → ContinuationBitTape := fun i => continuationBitStep (u i) (u i).current .right
  have P (i : I) : blankHalf (t i).left := by
    obtain ⟨p,L,B⟩ := H.left i
    simpa only [List.map_nil,List.nil_append,L] using B
  have E : (fun i => (u i).current) = fun _ => false := funext (fun i => blankHead (P i))
  refine ⟨v,?_,⟨?_,H.current,H.right⟩⟩
  · have R : continuationBitTick C accept ⟨.probe,t⟩ = (⟨.inspect,u⟩,[]) := rfl
    have S : continuationBitTick C accept ⟨.inspect,u⟩ = (⟨.retained none,v⟩,[]) := by
      have D : C.decode (fun i => (u i).current) = none := by rw [E,C.readBlank]
      simp only [continuationBitTick,continuationBitControl,D,v]
    simp only [execute.eq_2,execute.eq_1,R,S,List.nil_append]
  · intro i
    refine ⟨(v i).left,rfl,?_⟩
    intro b hb
    change b ∈ (u i).current::(t i).left.tail at hb
    rcases List.mem_cons.mp hb with B|B
    · exact B.trans (congrFun E i)
    · exact blankTail (P i) b B

private def continuationPhaseCode {A : Type} :
    ContinuationBitPhase A → A ⊕ (Bool ⊕ (Unit ⊕ (A ⊕ Option A)))
  | .write a => .inl a
  | .probe => .inr (.inl false)
  | .inspect => .inr (.inl true)
  | .written => .inr (.inr (.inl ()))
  | .popped a => .inr (.inr (.inr (.inl a)))
  | .retained a => .inr (.inr (.inr (.inr a)))

private def continuationPhaseDecode {A : Type} :
    A ⊕ (Bool ⊕ (Unit ⊕ (A ⊕ Option A))) → ContinuationBitPhase A
  | .inl a => .write a
  | .inr (.inl false) => .probe
  | .inr (.inl true) => .inspect
  | .inr (.inr (.inl _)) => .written
  | .inr (.inr (.inr (.inl a))) => .popped a
  | .inr (.inr (.inr (.inr a))) => .retained a

theorem continuationBitPhase_finite (A : Type) [Finite A] : Finite (ContinuationBitPhase A) := by
  let f : Fintype (A ⊕ (Bool ⊕ (Unit ⊕ (A ⊕ Option A)))) := by
    letI : Fintype A := Fintype.ofFinite A
    infer_instance
  exact @Finite.of_injective _ _ (@Finite.of_fintype _ f) continuationPhaseCode
    ((show Function.LeftInverse continuationPhaseDecode continuationPhaseCode from fun x => by cases x <;> rfl).injective)

abbrev ToomContinuationLane (k : Nat) :=
  Fin 4 ⊕ ((ToomGlobalRole k × ToomGlobalRole k) ⊕ Fin (toomPointCount k))

theorem toomContinuationLane_count (k : Nat) :
    Fintype.card (ToomContinuationLane k) = 4+(3+toomRoleLoanCount k)^2+toomPointCount k := by
  simp only [ToomContinuationLane,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,ToomGlobalRole]
  ring

private def finiteToomRoles (k : Nat) : List (ToomGlobalRole k) :=
  (List.finRange 3).map Sum.inl ++ (List.finRange (toomRoleLoanCount k)).map Sum.inr

private theorem finiteToomRoles_complete {k : Nat} (i : ToomGlobalRole k) : i ∈ finiteToomRoles k := by
  unfold finiteToomRoles
  cases i with
  | inl i => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
  | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))

private theorem findColumnEqual {A : Type} [DecidableEq A] (s : List A) (a : A) (H : a ∈ s) :
    s.find? (fun x => decide (x=a)) = some a := by
  induction s with
  | nil => exact False.elim (List.not_mem_nil H)
  | cons b bs ih =>
    by_cases E : b=a
    · subst b; simp
    · have M : a ∈ bs := (List.mem_cons.mp H).resolve_left (Ne.symm E)
      simp [List.find?,E,ih M]

/-- Forward coordinates form a one-hot permutation matrix in the
column. A one-hot site coordinate recovers the actual resume site;
no code word contains a dynamic address or a host closure. -/
def toomContinuationEncode {k : Nat} (s : WordFrameCell (ToomRoleTag k)) : ToomContinuationLane k → Bool
  | .inl 0 => true
  | .inl 1 => match s with | .frame _ => true | _ => false
  | .inl 2 => match s with | .port => true | _ => false
  | .inl _ => match s with | .data bit => bit | _ => false
  | .inr (.inl (r,c)) => match s with | .frame tag => decide (c=tag.parent r) | _ => false
  | .inr (.inr i) => match s with | .frame tag => decide (i=tag.site) | _ => false

private def readRoleRow {k : Nat} (read : ToomContinuationLane k → Bool) (r : ToomGlobalRole k) :
    ToomGlobalRole k := ((finiteToomRoles k).find? fun c => read (.inr (.inl (r,c)))).getD (.inl 0)

private def readRoleCol {k : Nat} (read : ToomContinuationLane k → Bool) (c : ToomGlobalRole k) :
    ToomGlobalRole k := ((finiteToomRoles k).find? fun r => read (.inr (.inl (r,c)))).getD (.inl 0)

private def toomDecodeParent {k : Nat} (read : ToomContinuationLane k → Bool) : Option (ToomRoleLayout k) :=
  let f := readRoleRow read
  let g := readRoleCol read
  if h : (finiteToomRoles k).all (fun i => decide (g (f i)=i ∧ f (g i)=i)) = true then
    some ⟨f,g,fun i => (of_decide_eq_true (List.all_eq_true.mp h i (finiteToomRoles_complete i))).1,
      fun i => (of_decide_eq_true (List.all_eq_true.mp h i (finiteToomRoles_complete i))).2⟩
  else none

def toomContinuationDecode {k : Nat} (read : ToomContinuationLane k → Bool) :
    Option (WordFrameCell (ToomRoleTag k)) :=
  if read (.inl 0) then
    if read (.inl 1) then do
      let parent ← toomDecodeParent read
      let i ← (List.finRange (toomPointCount k)).find? fun i => read (.inr (.inr i))
      return .frame ⟨parent,i⟩
    else if read (.inl 2) then some .port else some (.data (read (.inl 3)))
  else none

theorem toomContinuation_readCode {k : Nat} (s : WordFrameCell (ToomRoleTag k)) :
    toomContinuationDecode (toomContinuationEncode s) = some s := by
  cases s with
  | data b => rfl
  | port => rfl
  | frame tag =>
    let read := toomContinuationEncode (.frame tag)
    have F : readRoleRow read = tag.parent.toFun := by
      funext i
      unfold readRoleRow
      change ((finiteToomRoles k).find? (fun c => decide (c=tag.parent i))).getD _ = _
      rw [findColumnEqual _ _ (finiteToomRoles_complete _)]
      rfl
    have G : readRoleCol read = tag.parent.symm.toFun := by
      funext i
      unfold readRoleCol
      have E : (fun r => read (.inr (.inl (r,i)))) = fun r => decide (r=tag.parent.symm i) := by
        funext r
        change decide (i=tag.parent r) = decide (r=tag.parent.symm i)
        congr 1
        apply propext
        constructor
        · intro J
          rw [J,Equiv.symm_apply_apply]
        · intro J
          rw [J,Equiv.apply_symm_apply]
      rw [E,findColumnEqual _ _ (finiteToomRoles_complete _)]
      rfl
    have P : toomDecodeParent read = some tag.parent := by
      unfold toomDecodeParent
      dsimp only
      have V : (finiteToomRoles k).all (fun i => decide
          (readRoleCol read (readRoleRow read i)=i ∧ readRoleRow read (readRoleCol read i)=i)) = true := by
        rw [F,G]
        exact List.all_eq_true.mpr (fun i _ => by simp)
      rw [dite_eq_left V]
      congr 1
      exact Equiv.ext (fun j => congrFun F j)
    have S : ((List.finRange (toomPointCount k)).find? fun i => read (.inr (.inr i))) = some tag.site :=
      findColumnEqual _ _ (List.mem_finRange _)
    change (do
      let a ← toomDecodeParent read
      let i ← (List.finRange (toomPointCount k)).find? fun i => read (.inr (.inr i))
      pure (WordFrameCell.frame ⟨a,i⟩)) = some (WordFrameCell.frame tag)
    rw [P,S]
    cases tag
    rfl

def toomContinuationCodec (k : Nat) :
    ContinuationColumnCodec (WordFrameCell (ToomRoleTag k)) (ToomContinuationLane k) :=
  ⟨toomContinuationEncode,toomContinuationDecode,toomContinuation_readCode,rfl⟩

/-- Domain of the actual continuation transition table is finite.
Its only unbounded data are the physically represented half-tapes. -/
theorem toomContinuationControl_finite (k : Nat) :
    Finite (ContinuationBitPhase (WordFrameCell (ToomRoleTag k)) × (ToomContinuationLane k → Bool)) := by
  have H := @continuationBitPhase_finite (WordFrameCell (ToomRoleTag k)) (toomRoleStackAlphabetFinite k)
  let f : Fintype (ContinuationBitPhase (WordFrameCell (ToomRoleTag k)) × (ToomContinuationLane k → Bool)) := by
    letI : Fintype (ContinuationBitPhase (WordFrameCell (ToomRoleTag k))) := @Fintype.ofFinite _ H
    infer_instance
  exact @Finite.of_fintype _ f

private def acceptToomHeader {k : Nat} : WordFrameCell (ToomRoleTag k) → Bool
  | .frame _ => true
  | _ => false

/-- The issued nominal site invokes the exact role routing. Its
actual next frame phase constructs the tag that is written by the
one-tick column encoder, with old stack bits undisturbed. -/
theorem toomIssuedHeaderBits {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) (older : ToomRoleStack k)
    (tracks : ToomContinuationLane k → ContinuationBitTape)
    (H : ContinuationBitView (toomContinuationCodec k) tracks older) :
    let b := toomChildRoleLayout a i
    let tag : ToomRoleTag k := ⟨compactToomRoleLayout a,i⟩
    let f := wordFramePushInput tag (routeToomLoans b p) older
    toomGlobalRoleTick (.ready a p older none [.call i]) = (.push b (routeToomRaw b p) f [],[]) ∧
    ∃ t', execute (continuationBitTick (toomContinuationCodec k) acceptToomHeader) 1
        ⟨.write (.frame tag),tracks⟩ = (⟨.written,t'⟩,[]) ∧
      ContinuationBitView (toomContinuationCodec k) t' (wordFrameTick f).1.stack := by
  dsimp only
  exact ⟨rfl,continuationBit_push (toomContinuationCodec k) acceptToomHeader tracks older
    (.frame ⟨compactToomRoleLayout a,i⟩) H⟩

private def observeToomResume {k : Nat} :
    ToomRoleMachine k → Option (ToomRoleLayout k × Fin (toomPointCount k) × ToomRoleStack k)
  | .ready a _ older (some i) [] => some (a,i,older)
  | _ => none

/-- Exact return at the real zero counter after restoring loaned
word tapes. Bit decoding consumes the actual tagged column; the
same tag and cursor drive the real parent layout and resumed site.
No shadow parent state is supplied to the bit pop. -/
theorem toomReturnedHeaderBits {k : Nat} (b : ToomRoleLayout k) (raw : Fin 3 → WordHead)
    (loans : Fin (toomRoleLoanCount k) → WordHead) (tag : ToomRoleTag k) (older : ToomRoleStack k)
    (tracks : ToomContinuationLane k → ContinuationBitTape)
    (H : ContinuationBitView (toomContinuationCodec k) tracks (.frame tag::older)) :
    let f : ToomRoleFrame k := ⟨.popChoose 0,loans,.frame tag::older⟩
    let r := (toomGlobalRoleTick (.pop b raw f [])).1
    observeToomResume (toomGlobalRoleTick r).1 = some (tag.parent,tag.site,older) ∧
    ∃ t', execute (continuationBitTick (toomContinuationCodec k) acceptToomHeader) 2
        ⟨.probe,tracks⟩ = (⟨.popped (.frame tag),t'⟩,[]) ∧
      ContinuationBitView (toomContinuationCodec k) t' (wordFrameTick f).1.stack := by
  dsimp only
  exact ⟨rfl,continuationBit_pop (toomContinuationCodec k) acceptToomHeader tracks older
    (.frame tag) H rfl⟩

/-- One actual bit tape for the flat driver's unary depth track. -/
def toomDepthBitCodec : ContinuationColumnCodec Unit Unit :=
  ⟨fun _ _ => true,fun rd => if rd () then some () else none,fun _ => rfl,rfl⟩

/-- The real flat request branch's mark cons is a single write-and-
move on a bit tape, retaining the current role packet untouched. -/
theorem toomFlatIssuedDepthBits {B : Type} {k : Nat} (hk : 0 < k)
    (p : ToomFlatPacket B k) (marks : List Unit) (tracks : Unit → ContinuationBitTape)
    (H : ContinuationBitView toomDepthBitCodec tracks marks) :
    let s : ToomFlatState B k := ⟨.toom (.layer (.sites (.active (.inl p)))),marks⟩
    ∃ t', execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 1
        ⟨.write (),tracks⟩ = (⟨.written,t'⟩,[]) ∧
      ContinuationBitView toomDepthBitCodec t' (toomFlatTick hk s).1.marks :=
  continuationBit_push toomDepthBitCodec (fun _ => true) tracks marks () H

/-- At the actual flat nonleaf-return branch, one physical probe
distinguishes root from an older caller. It erases one marker
exactly when the real controller resumes its parent. -/
theorem toomFlatReturnedDepthBits {B : Type} {k : Nat} (hk : 0 < k)
    (p : ToomFlatPacket B k) (marks : List Unit) (tracks : Unit → ContinuationBitTape)
    (H : ContinuationBitView toomDepthBitCodec tracks marks) :
    let s : ToomFlatState B k := ⟨.toom (.returned p.1 p.2.1 p.2.2),marks⟩
    let finish : ContinuationBitPhase Unit :=
      match marks with | [] => .retained none | _::_ => .popped ()
    ∃ t', execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
        ⟨.probe,tracks⟩ = (⟨finish,t'⟩,[]) ∧
      ContinuationBitView toomDepthBitCodec t' (toomFlatTick hk s).1.marks := by
  cases marks with
  | nil => exact continuationBit_empty toomDepthBitCodec (fun _ => true) tracks H
  | cons u us =>
    cases u
    exact continuationBit_pop toomDepthBitCodec (fun _ => true) tracks us () H rfl

end PrimeFieldTapeLedger.ReducedAddTape
