import FactorizationAlgebra.PublicSquarefreeLayerTwo

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeLayerTwoWire

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientComplete (bank)
open PublicEuclidRotation (Scan shapeTick shapeCost)
open PublicSquarefreeGcd (virgin)
open PublicSquarefreeDisposition (TagWriter tagTick tagStart tagCells tagCost useFirst)
open PublicSquarefreeBlockCodec
open PublicSquarefreeLayerFrame (relayCharged)

set_option maxHeartbeats 1500000

abbrev Prior := PublicSquarefreeLayerTwo.Result
abbrev Keep := PublicSquarefreeLayerFrame.Keep
abbrev Result := PublicSquarefreeLayerFrame.Result

inductive State where
  | prior (s : PublicSquarefreeLayerTwo.State)
  | shape (s : Scan) (keep : Keep) (tag out : PackedHead) (count : WordHead)
  | tag (s : TagWriter) (keep : Keep) (z out : PackedHead) (count : WordHead)
  | seek (keep : Keep) (z tags out : PackedHead) (count : WordHead)
  | append (s : PublicSquarefreeLayerFrame.State)
  | ready (r : Result)
  | refused (r : Prior)

/-- The last two fields of the shared parked shape are used here for
the two exact unchanged workspace heads. Neither is claimed to
contain a new squarefree remainder or a new candidate. -/
def parked (r : Prior) : Keep :=
  ⟨r.out.row,r.out.g,r.out.b,r.out.work.target,r.out.work.divisor⟩

def preflight (r : Prior) : Bool :=
  virgin r.out.x && r.z.past.isEmpty && r.earlier.past.isEmpty &&
    r.out.work.coefficient.past.isEmpty && r.out.work.coefficient.rest.isEmpty

def start (r : Prior) : State :=
  .shape ⟨.first false,r.z⟩ (parked r) r.out.x r.earlier r.out.work.coefficient

def tagLaunch (h : Keep) (z tags out : PackedHead) (count : WordHead) : State :=
  .tag ⟨tagStart false,tags⟩ h z out count

/-- Only tag two is authored in the existing returned blank lane.
The old wire is advanced to its actual right fence. Its past is then
consumed as the occupied output prefix of the same count/writer/
rewind state used for tag one. No next-tag token is made up. -/
def tickMode (keepPad : Bool) : State → State × List Bool
  | .prior (.readyTagTwo r) => if preflight r then (start r,[]) else (.refused r,[])
  | .prior s => let e := PublicSquarefreeLayerTwo.tick s; (.prior e.1,e.2)
  | .shape s h tags out c =>
    match s.mode with
    | .done .positive => (tagLaunch h s.lane tags out c,[])
    | .done .singleton => (.ready ⟨h,s.lane,tags,out,c⟩,[])
    | _ => let e := shapeTick s; (.shape e.1 h tags out c,e.2)
  | .tag s h z out c =>
    match s.mode with
    | .done => (.seek h z s.lane out c,[])
    | _ => let e := tagTick s; (.tag e.1 h z out c,e.2)
  | .seek h z tags out c =>
    match out.rest with
    | x::xs => (.seek h z tags ⟨x::out.past,xs⟩ c,[])
    | [] => (.append (.count ⟨.scan,z,c⟩ h tags out),[])
  | .append (.ready r) => (.ready r,[])
  | .append s => let e := PublicSquarefreeLayerFrame.tickMode keepPad s; (.append e.1,e.2)
  | s@(.ready _) | s@(.refused _) => (s,[])

def tick : State → State × List Bool := tickMode false

private def shapeReady (s : Scan) : Bool :=
  match s.mode with | .done .positive | .done .singleton => true | _ => false

private def afterShape (s : Scan) (h : Keep) (tags out : PackedHead) (c : WordHead) : State :=
  match s.mode with
  | .done .positive => tagLaunch h s.lane tags out c
  | .done .singleton => .ready ⟨h,s.lane,tags,out,c⟩
  | _ => .shape s h tags out c

private theorem liftShape (a z : Scan) (h : Keep) (tags out : PackedHead) (c : WordHead)
    (n : Nat) (E : execute shapeTick n a=(z,[])) (H : shapeReady z=true) :
    ChargedSegment tick (.shape a h tags out c) (afterShape z h tags out c) [] (n+1) := by
  apply relayCharged (step := tick) shapeTick shapeReady (fun x => .shape x h tags out c)
    (fun x => afterShape x h tags out c) _ _ _ n a z [] E H
  · intro s hs
    cases s with
    | mk m q => cases m <;> first | rfl | (rename_i t; cases t <;> first | rfl | cases hs)
  · intro s hs
    cases s with
    | mk m q => cases m <;> first | cases hs | (rename_i t; cases t <;> rfl)
  · intro s hs
    cases s with
    | mk m q => cases m <;> first | cases hs | rfl

private def tagReady (s : TagWriter) : Bool :=
  match s.mode with | .done => true | _ => false

private theorem liftTag (h : Keep) (z out : PackedHead) (c : WordHead) :
    ChargedSegment tick (tagLaunch h z ⟨[],[]⟩ out c)
      (.seek h z ⟨[],natFrame 2⟩ out c) [] (tagCost false+1) := by
  have E := PublicSquarefreeDisposition.tags_exact false
  change execute tagTick (tagCost false) ⟨tagStart false,⟨[],[]⟩⟩=(⟨.done,⟨[],natFrame 2⟩⟩,[]) at E
  exact relayCharged (step := tick) tagTick tagReady (fun s => .tag s h z out c)
    (fun s => .seek h z s.lane out c)
    (by intro s hs; cases s with | mk m q => cases m <;> first | rfl | cases hs)
    (by intro s hs; cases s with | mk m q => cases m <;> first | rfl | cases hs)
    (by intro s hs; cases s with | mk m q => cases m <;> first | rfl | cases hs)
    _ _ _ [] E rfl

theorem seek_wire_mode (keepPad : Bool) (before past : List PackedCell) (h : Keep) (z tags : PackedHead) (c : WordHead) :
    execute (tickMode keepPad) (before.length+1) (.seek h z tags ⟨past,before⟩ c) =
      (.append (.count ⟨.scan,z,c⟩ h tags ⟨before.reverse++past,[]⟩),[]) := by
  induction before generalizing past with
  | nil => rfl
  | cons a before ih =>
    rw [List.length_cons,execute.eq_2]
    have T : tickMode keepPad (.seek h z tags ⟨past,a::before⟩ c)=(.seek h z tags ⟨a::past,before⟩ c,[]) := rfl
    simp only [T,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem seek_wire (before past : List PackedCell) (h : Keep) (z tags : PackedHead) (c : WordHead) :
    execute tick (before.length+1) (.seek h z tags ⟨past,before⟩ c) =
      (.append (.count ⟨.scan,z,c⟩ h tags ⟨before.reverse++past,[]⟩),[]) :=
  seek_wire_mode false before past h z tags c

private def appendReady (s : PublicSquarefreeLayerFrame.State) : Bool :=
  match s with | .ready _ => true | _ => false

theorem lift_append_mode (keepPad : Bool) (s : PublicSquarefreeLayerFrame.State) (r : Result)
    (n : Nat) (Q : ChargedSegment (PublicSquarefreeLayerFrame.tickMode keepPad) s (.ready r) [] n) :
    ChargedSegment (tickMode keepPad) (.append s) (.ready r) [] (n+1) := by
  obtain ⟨j,J,E⟩ := Q
  have H := relayCharged (step := tickMode keepPad) (PublicSquarefreeLayerFrame.tickMode keepPad) appendReady State.append
    (fun s => match s with | .ready r => .ready r | _ => .append s)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    j s (.ready r) [] E rfl
  obtain ⟨k,K,E⟩ := H
  exact ⟨k,by omega,E⟩

private theorem lift_append (s : PublicSquarefreeLayerFrame.State) (r : Result)
    (n : Nat) (Q : ChargedSegment PublicSquarefreeLayerFrame.tick s (.ready r) [] n) :
    ChargedSegment tick (.append s) (.ready r) [] (n+1) :=
  lift_append_mode false s r n Q

private def priorReady (s : PublicSquarefreeLayerTwo.State) : Bool :=
  match s with | .readyTagTwo _ => true | _ => false

theorem through_layer_two (s : PublicSquarefreeLayerTwo.State) (r : Prior)
    (ev : List Bool) (n : Nat) (E : execute PublicSquarefreeLayerTwo.tick n s=(.readyTagTwo r,ev))
    (h : preflight r=true) :
    ChargedSegment tick (.prior s) (start r) ev (n+1) := by
  have H := relayCharged (step := tick) PublicSquarefreeLayerTwo.tick priorReady State.prior
    (fun s => match s with
      | .readyTagTwo r => if preflight r then start r else .refused r
      | _ => .prior s)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | (simp only [tick,tickMode]; split <;> rfl) | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    n s (.readyTagTwo r) ev E rfl
  simpa only [h,ite_true] using H

section Field
variable {p : Nat} [Fact p.Prime]

noncomputable def optionalBlock (z : (ZMod p)[X]) : List ((ZMod p)[X]×Nat) :=
  if z=1 then [] else [(z,2)]

omit [Fact p.Prime] in
def returned (r : Prior) (keepBlock : Bool) (wire : List PackedCell) : Result :=
  ⟨parked r,r.z,⟨if keepBlock then (natFrame 2).reverse else [],[]⟩,
    ⟨[],wire⟩,⟨[],[]⟩⟩

structure Clean (r : Prior) : Prop where
  tag : r.out.x=⟨[],[]⟩
  rewind : r.earlier.past=[]
  counter : r.out.work.coefficient=⟨[],[]⟩

theorem Clean.preflight {r : Prior} (H : Clean r) (Z : r.z.past=[]) : preflight r=true := by
  unfold PublicSquarefreeLayerTwoWire.preflight
  rw [H.tag,H.rewind,H.counter,Z]
  rfl

def budget (r : Prior) (zs : List (ZMod p)) : Nat :=
  (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
    if useFirst zs then
      (tagCost false+1)+(r.earlier.rest.length+1)+
        (blockCost (tagBits 2) (words zs)+
          ((r.earlier.rest++tapeBlock 2 (words zs)).length+1)+1)
    else 0

/-- The actual old wire is not opened on the unit branch. On a
nonunit branch the canonical (z,2) record is appended to that very
wire and rewound, the same source is restored, and the same count
lane is returned blank. The separate tag staging head has no
fabricated next token. -/
theorem append_ready (pOdd : 2<p) (r : Prior) (zs : List (ZMod p))
    (clean : Clean r) (Z : r.z=bank zs) (can : CanonicalDense zs) (monic : (ofDense zs).Monic) :
    let wire := r.earlier.rest++(optionalBlock (ofDense zs)).flatMap factorFrame
    ChargedSegment tick (start r) (.ready (returned r (useFirst zs) wire)) [] (budget r zs) := by
  dsimp only
  let z := bank zs
  let b := useFirst zs
  let h := parked r
  let before := r.earlier.rest
  let sh := if b then PublicEuclidRotation.Shape.positive else .singleton
  have ⟨S,P,G⟩ := PublicSquarefreeLayerFrame.canonical_word_view zs can
  have R : shapeReady ⟨.done sh,z⟩=true := by by_cases H : b=true <;> simp [sh,H,shapeReady]
  have F := liftShape ⟨.first false,z⟩ ⟨.done sh,z⟩ h ⟨[],[]⟩ ⟨[],before⟩ ⟨[],[]⟩ _ S R
  have L : (⟨[],before⟩ : PackedHead)=r.earlier := by
    have H := clean.rewind
    cases E : r.earlier
    simp [E] at H
    simp [before,E,H]
  have B := PublicSquarefreeLayerFrame.semantic_exact zs can monic
  have M : optionalBlock (ofDense zs)=(if b then [(ofDense zs,2)] else []) := by
    change (if ofDense zs=1 then [] else [(ofDense zs,2)])=_
    change (if ofDense zs=1 then [] else [(ofDense zs,1)])=(if b then [(ofDense zs,1)] else []) at B
    by_cases C : ofDense zs=1 <;> cases T : b <;> simp [C,T] at B ⊢
  cases E : b with
  | false =>
    rw [M,E]
    have K : useFirst zs=false := E
    simpa only [E,sh,afterShape,List.flatMap_nil,List.append_nil,budget,K,Bool.false_eq_true,
      ite_false,Nat.add_zero,returned,z,Z,h,clean.tag,before,L,clean.counter,start] using F
  | true =>
    have H : useFirst zs=true := E
    have X : afterShape ⟨.done sh,z⟩ h ⟨[],[]⟩ ⟨[],before⟩ ⟨[],[]⟩=
        tagLaunch h z ⟨[],[]⟩ ⟨[],before⟩ ⟨[],[]⟩ := by simp [E,sh,afterShape]
    rw [X] at F
    have T := liftTag h z ⟨[],before⟩ ⟨[],[]⟩
    have U := seek_wire before [] h z ⟨[],natFrame 2⟩ ⟨[],[]⟩
    simp only [List.append_nil] at U
    have Q := PublicSquarefreeLayerFrame.append_frame h (tagBits 2) (words zs) G before []
    change ChargedSegment PublicSquarefreeLayerFrame.tick
      (.count ⟨.scan,⟨[],Writer.padded (words zs)⟩,⟨[],[]⟩⟩ h
        ⟨[],natFrame 2++[]⟩ ⟨before.reverse,[]⟩)
      (.ready ⟨h,⟨[],Writer.padded (words zs)⟩,⟨(natFrame 2).reverse,[]⟩,
        ⟨[],before++tapeBlock 2 (words zs)⟩,⟨[],[]⟩⟩) []
      (blockCost (tagBits 2) (words zs)+((before++tapeBlock 2 (words zs)).length+1)) at Q
    simp only [P,List.append_nil] at Q
    have W := lift_append _ _ _ Q
    have Y : ChargedSegment tick (.seek h z ⟨[],natFrame 2⟩ ⟨[],before⟩ ⟨[],[]⟩)
        (.append (.count ⟨.scan,z,⟨[],[]⟩⟩ h ⟨[],natFrame 2⟩ ⟨before.reverse,[]⟩)) []
        (before.length+1) := ⟨_,Nat.le_refl _,U⟩
    have A := F.join (T.join (Y.join W))
    have D := block_exact pOdd 2 zs can
    rw [M,E]
    simpa only [budget,H,ite_true,returned,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.nil_append,Nat.add_assoc,D,z,Z,h,before,L,clean.tag,clean.counter,start,bank] using A

/-- Use the literal returned tag-two state as the sole runtime
admission; the shape, actual tape clock and wire claims are those
of the shared writer. -/
theorem from_ready (pOdd : 2<p) (r : Prior) (zs : List (ZMod p))
    (clean : Clean r) (Z : r.z=bank zs) (can : CanonicalDense zs) (monic : (ofDense zs).Monic) :
    let wire := r.earlier.rest++(optionalBlock (ofDense zs)).flatMap factorFrame
    ChargedSegment tick (.prior (.readyTagTwo r)) (.ready (returned r (useFirst zs) wire)) []
      (1+budget r zs) := by
  have P : preflight r=true := clean.preflight (by rw [Z]; rfl)
  have A : ChargedSegment tick (.prior (.readyTagTwo r)) (start r) [] 1 :=
    ⟨1,Nat.le_refl _,by simp only [execute.eq_2,tick,tickMode,P,ite_true,execute.eq_1,List.nil_append]⟩
  simpa only [List.nil_append] using A.join (append_ready pOdd r zs clean Z can monic)

/-- If the parked old fragment was already the literal encoding of
an authenticated prefix, the exact old parser decodes both blocks
in order and leaves any further suffix unread. -/
theorem read_after_append (r : Prior) (rs : List ((ZMod p)[X]×Nat)) (z : (ZMod p)[X])
    (older : r.earlier.rest=rs.flatMap factorFrame) (hr : ∀ a∈rs,0<a.2)
    (tail : List PackedCell) (e : Bool) :
    readFactors (rs++optionalBlock z).length
      ((returned r e (r.earlier.rest++(optionalBlock z).flatMap factorFrame)).block.rest++tail)=
      some (rs++optionalBlock z,tail) := by
  have H : ∀ a∈rs++optionalBlock z,0<a.2 := by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact hr a h
    · by_cases T : z=1 <;> simp [optionalBlock,T] at h
      subst a
      change 0 < 2
      decide
  simpa only [returned,older,List.flatMap_append] using readFactors_frames (rs++optionalBlock z) H tail

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeLayerTwoWire
