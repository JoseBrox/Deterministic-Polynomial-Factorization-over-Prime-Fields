import FactorizationAlgebra.PublicSquarefreeFirstQuotients
import FactorizationAlgebra.PublicSquarefreeBlockCodec

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeLayerFrame

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientComplete (Ports Terminal bank bankRow saved oneWord)
open PublicEuclidRotation (Scan shapeTick shapeCost)
open PublicSquarefreeDisposition (TagWriter tagTick tagStart tagCells tagCost useFirst)
open PublicSquarefreeBlockCodec
open PublicHigherNormalizeRows (Row)
open PublicSquarefreeGcd (virgin)

set_option maxHeartbeats 1500000

abbrev Prior := PublicSquarefreeFirstQuotients.Result

structure Keep where
  row : Row
  y : PackedHead
  b : WordHead
  nextC : PackedHead
  spare : PackedHead

structure Result where
  keep : Keep
  z : PackedHead
  tags : PackedHead
  block : PackedHead
  count : WordHead

inductive State where
  | prior (s : PublicSquarefreeFirstQuotients.State)
  | shape (s : Scan) (keep : Keep) (tag out : PackedHead) (count : WordHead)
  | tag (s : TagWriter) (emitOne : Bool) (keep : Keep) (z out : PackedHead) (count : WordHead)
  | count (s : Counter.State) (keep : Keep) (tags out : PackedHead)
  | write (s : Writer.State) (keep : Keep)
  | rewind (r : Result)
  | ready (r : Result)
  | refused (r : Prior)

def parked (r : Prior) : Keep := ⟨r.out.row,r.out.g,r.out.b,r.nextC,r.out.work.divisor⟩

def preflight (r : Prior) : Bool :=
  r.z.past.isEmpty && virgin r.out.x && virgin r.out.work.target &&
    r.out.work.coefficient.past.isEmpty && r.out.work.coefficient.rest.isEmpty

def start (r : Prior) : State :=
  .shape ⟨.first false,r.z⟩ (parked r) r.out.x r.out.work.target r.out.work.coefficient

def tagLaunch (emitOne : Bool) (h : Keep) (z tags out : PackedHead) (count : WordHead) : State :=
  .tag ⟨tagStart emitOne,tags⟩ emitOne h z out count

def afterTag (emitOne : Bool) (s : TagWriter) (h : Keep) (z out : PackedHead)
    (count : WordHead) : State :=
  if emitOne then .count ⟨.scan,z,count⟩ h s.lane out
  else .ready ⟨h,z,s.lane,out,count⟩

def afterCount (s : Counter.State) (h : Keep) (tags out : PackedHead) : State :=
  .write ⟨.tag,s.source,tags,s.count,out⟩ h

def afterWrite (s : Writer.State) (h : Keep) : State :=
  .rewind ⟨h,s.source,s.tags,s.out,s.count⟩

/-- Only tag one can become a factor block here. The physical tag
lane is left on the unopened tag-two word, and the original y and c′
heads are parked unchanged while the existing writer reads z. -/
def tickMode (keepPad : Bool) : State → State × List Bool
  | .prior (.ready r) => if preflight r then (start r,[]) else (.refused r,[])
  | .prior s => let v := PublicSquarefreeFirstQuotients.tick s; (.prior v.1,v.2)
  | .shape s h tags out c =>
    match s.mode with
    | .done .positive => (tagLaunch true h s.lane tags out c,[])
    | .done .singleton => (tagLaunch false h s.lane tags out c,[])
    | _ => let v := shapeTick s; (.shape v.1 h tags out c,v.2)
  | .tag s b h z out c =>
    match s.mode with
    | .done => (afterTag b s h z out c,[])
    | _ => let v := tagTick s; (.tag v.1 b h z out c,v.2)
  | .count s h tags out =>
    match s.mode with
    | .done => (afterCount s h tags out,[])
    | _ => let v := Counter.tick s; (.count v.1 h tags out,v.2)
  | .write s h =>
    match s.mode with
    | .done => (afterWrite s h,[])
    | _ => let v := Writer.tickMode keepPad s; (.write v.1 h,v.2)
  | .rewind r =>
    match r.block.past with
    | b::bs => (.rewind {r with block := ⟨bs,b::r.block.rest⟩},[])
    | [] => (.ready r,[])
  | s@(.ready _) | s@(.refused _) => (s,[])

def tick : State → State × List Bool := tickMode false


/-- Transport an exact charged phase to its actual controller; the
absorbing transition is crossed precisely once. -/
theorem relayCharged {A B : Type} {step : B → B × List Bool} (src : A→A×List Bool) (test : A→Bool)
    (wrap next : A→B)
    (go : ∀ s, test s=false → step (wrap s)=(wrap (src s).1,(src s).2))
    (stop : ∀ s, test s=true → step (wrap s)=(next s,[]))
    (idle : ∀ s, test s=true → src s=(s,[]))
    (n : Nat) (s z : A) (ev : List Bool)
    (H : execute src n s=(z,ev)) (Q : test z=true) :
    ChargedSegment step (wrap s) (next z) ev (n+1) := by
  induction n generalizing s ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩
    exact ⟨1,Nat.le_refl _,by simp only [execute.eq_2,execute.eq_1,stop _ Q,List.nil_append]⟩
  | succ n ih =>
    cases K : test s with
    | false =>
      have W := congrArg Prod.fst H
      change (execute src n (src s).1).1=z at W
      have W' : execute src n (src s).1=(z,(execute src n (src s).1).2) := Prod.ext W rfl
      obtain ⟨t,tCap,R⟩ := ih (src s).1 _ W'
      refine ⟨t+1,by omega,?_⟩
      have Y := congrArg Prod.snd H
      simp only [execute.eq_2,go s K,R]
      exact congrArg (fun e => (next z,e)) Y
    | true =>
      have absorbed : ∀ m, execute src m s=(s,[]) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,idle s K,ih,List.nil_append]
      rw [absorbed] at H
      rcases Prod.mk.inj H with ⟨rfl,rfl⟩
      exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,stop _ K,List.nil_append]⟩

private def shapeReady (s : Scan) : Bool :=
  match s.mode with | .done _ => true | _ => false

private def afterShape (s : Scan) (h : Keep) (tags out : PackedHead) (c : WordHead) : State :=
  match s.mode with
  | .done .positive => tagLaunch true h s.lane tags out c
  | .done .singleton => tagLaunch false h s.lane tags out c
  | _ => .shape s h tags out c

private theorem liftShape (keepPad : Bool) (a z : Scan) (h : Keep) (tags out : PackedHead) (c : WordHead)
    (n : Nat) (E : execute shapeTick n a=(z,[])) (Q : shapeReady z=true) :
    ChargedSegment (tickMode keepPad) (.shape a h tags out c) (afterShape z h tags out c) [] (n+1) := by
  apply relayCharged (step := tickMode keepPad) shapeTick shapeReady (fun x => .shape x h tags out c)
    (fun x => afterShape x h tags out c) _ _ _ n a z [] E Q
  all_goals
    intro x h'
    rcases x with ⟨m,_⟩
    cases m <;> first | rfl | (rename_i t; cases t <;> rfl) | cases h'

private def tagsReady (s : TagWriter) : Bool :=
  match s.mode with | .done => true | _ => false

private theorem liftTag (keepPad : Bool) (a z : TagWriter) (b : Bool) (h : Keep) (s out : PackedHead) (c : WordHead)
    (n : Nat) (E : execute tagTick n a=(z,[])) (Q : tagsReady z=true) :
    ChargedSegment (tickMode keepPad) (.tag a b h s out c) (afterTag b z h s out c) [] (n+1) := by
  apply relayCharged (step := tickMode keepPad) tagTick tagsReady (fun x => .tag x b h s out c)
    (fun x => afterTag b x h s out c) _ _ _ n a z [] E Q
  all_goals intro x h'; rcases x with ⟨m,_⟩; cases m <;> first | rfl | cases h'

private def countReady (s : Counter.State) : Bool :=
  match s.mode with | .done => true | _ => false

private theorem liftCount (keepPad : Bool) (a z : Counter.State) (h : Keep) (tags out : PackedHead)
    (n : Nat) (E : execute Counter.tick n a=(z,[])) (Q : countReady z=true) :
    ChargedSegment (tickMode keepPad) (.count a h tags out) (afterCount z h tags out) [] (n+1) := by
  apply relayCharged (step := tickMode keepPad) Counter.tick countReady (fun x => .count x h tags out)
    (fun x => afterCount x h tags out) _ _ _ n a z [] E Q
  all_goals intro x h'; rcases x with ⟨m,_,_⟩; cases m <;> first | rfl | cases h'

private def writerReady (s : Writer.State) : Bool :=
  match s.mode with | .done => true | _ => false

private theorem liftWriter (keepPad : Bool) (a z : Writer.State) (h : Keep)
    (n : Nat) (E : execute (Writer.tickMode keepPad) n a=(z,[])) (Q : writerReady z=true) :
    ChargedSegment (tickMode keepPad) (.write a h) (afterWrite z h) [] (n+1) := by
  apply relayCharged (step := tickMode keepPad) (Writer.tickMode keepPad) writerReady (fun x => .write x h) (fun x => afterWrite x h)
    _ _ _ n a z [] E Q
  all_goals intro x h'; rcases x with ⟨m,_,_,_,_⟩; cases m <;> first | rfl | cases h'

private theorem rewind_output (keepPad : Bool) (r : Result) (l t : List PackedCell) :
    execute (tickMode keepPad) (l.length+1) (.rewind {r with block := ⟨l,t⟩}) =
      (.ready {r with block := ⟨[],l.reverse++t⟩},[]) := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    have T : tickMode keepPad (.rewind {r with block := ⟨a::l,t⟩}) =
      (.rewind {r with block := ⟨l,a::t⟩},[]) := rfl
    rw [List.length_cons,execute.eq_2,T]
    dsimp only
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

def nextTag (b : Bool) : PackedHead :=
  ⟨if b then (natFrame 1).reverse else [],natFrame 2⟩

def serialized (r : Prior) (b : Bool) (wire : List PackedCell) : Result :=
  ⟨parked r,r.z,nextTag b,⟨[],wire⟩,⟨[],[]⟩⟩

def frameBudget (ws : List (List Bool)) : Nat :=
  blockCost (tagBits 1) ws+((tapeBlock 1 ws).length+1)

def frameBudgetMode (keepPad : Bool) (ws : List (List Bool)) : Nat :=
  blockCost (tagBits 1) ws+((tapeBlockMode keepPad 1 ws).length+1)

@[simp] theorem frameBudgetMode_false (ws : List (List Bool)) :
    frameBudgetMode false ws=frameBudget ws := rfl

theorem frameBudgetMode_pad (ws : List (List Bool)) :
    frameBudgetMode true ws=frameBudget ws+ws.length := by
  rw [frameBudgetMode,tapeBlockMode_pad_length]
  change blockCost (tagBits 1) ws+((tapeBlock 1 ws).length+ws.length+1)=_
  unfold frameBudget
  omega

/-- The shared count/writer/rewind phase can append to a real occupied
prefix at its right fence. No earlier block is read by the writer or
replaced by a supplied serialization. -/
theorem append_frame_mode_history (keepPad : Bool) (h : Keep) (tag : List Bool) (ws : List (List Bool))
    (good : ∀ bs ∈ ws,bs≠[]) (before unread ts : List PackedCell) :
    let z : PackedHead := ⟨[],Writer.padded ws⟩
    let tags : PackedHead := ⟨ts,packet tag++unread⟩
    let wire := before++Writer.cellsMode keepPad tag (rowCount ws) ws
    ChargedSegment (tickMode keepPad) (.count ⟨.scan,z,⟨[],[]⟩⟩ h tags ⟨before.reverse,[]⟩)
      (.ready ⟨h,z,⟨(packet tag).reverse++ts,unread⟩,⟨[],wire⟩,⟨[],[]⟩⟩) []
      (blockCost tag ws+(wire.length+1)) := by
  dsimp only
  let z : PackedHead := ⟨[],Writer.padded ws⟩
  let tags : PackedHead := ⟨ts,packet tag++unread⟩
  let wire := before++Writer.cellsMode keepPad tag (rowCount ws) ws
  let cnt := rowCount ws
  have C := Counter.count_exact (ws.map (·++[false]))
  have A := liftCount keepPad _ _ h tags ⟨before.reverse,[]⟩ _ C rfl
  have W := Writer.write_exact_mode keepPad tag cnt ws good ts unread before.reverse
  simp only [← List.reverse_append] at W
  have B := liftWriter keepPad _ _ h _ W rfl
  let r : Result := ⟨h,z,⟨(packet tag).reverse++ts,unread⟩,⟨[],wire⟩,⟨[],[]⟩⟩
  have E := rewind_output keepPad r wire.reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at E
  have R : ChargedSegment (tickMode keepPad) (.rewind {r with block := ⟨wire.reverse,[]⟩}) (.ready r) [] (wire.length+1) :=
    ⟨_,Nat.le_refl _,E⟩
  have J := A.join (B.join R)
  simpa only [blockCost,r,z,tags,wire,cnt,Writer.padded,Nat.add_assoc,List.nil_append] using J

theorem append_frame_mode (keepPad : Bool) (h : Keep) (tag : List Bool) (ws : List (List Bool))
    (good : ∀ bs ∈ ws,bs≠[]) (before unread : List PackedCell) :
    let z : PackedHead := ⟨[],Writer.padded ws⟩
    let tags : PackedHead := ⟨[],packet tag++unread⟩
    let wire := before++Writer.cellsMode keepPad tag (rowCount ws) ws
    ChargedSegment (tickMode keepPad) (.count ⟨.scan,z,⟨[],[]⟩⟩ h tags ⟨before.reverse,[]⟩)
      (.ready ⟨h,z,⟨(packet tag).reverse,unread⟩,⟨[],wire⟩,⟨[],[]⟩⟩) []
      (blockCost tag ws+(wire.length+1)) := by
  simpa only [List.append_nil] using append_frame_mode_history keepPad h tag ws good before unread []

/-- Consume precisely the existing multiplicity word, and stop with
its physical cursor just before the unread tag-two word. No other
coefficient source is opened. -/
theorem one_frame_mode (keepPad : Bool) (h : Keep) (ws : List (List Bool)) (good : ∀ bs ∈ ws,bs≠[]) :
    let z : PackedHead := ⟨[],Writer.padded ws⟩
    let tags : PackedHead := ⟨[],natFrame 1++natFrame 2⟩
    ChargedSegment (tickMode keepPad) (.count ⟨.scan,z,⟨[],[]⟩⟩ h tags ⟨[],[]⟩)
      (.ready ⟨h,z,nextTag true,⟨[],tapeBlockMode keepPad 1 ws⟩,⟨[],[]⟩⟩) [] (frameBudgetMode keepPad ws) := by
  simpa only [List.reverse_nil,List.nil_append,nextTag,ite_true,natFrame,tapeBlockMode,tagBits,frameBudgetMode]
    using append_frame_mode keepPad h (tagBits 1) ws good [] (natFrame 2)

theorem append_frame (h : Keep) (tag : List Bool) (ws : List (List Bool))
    (good : ∀ bs ∈ ws,bs≠[]) (before unread : List PackedCell) :
    let z : PackedHead := ⟨[],Writer.padded ws⟩
    let tags : PackedHead := ⟨[],packet tag++unread⟩
    let wire := before++Writer.cells tag (rowCount ws) ws
    ChargedSegment tick (.count ⟨.scan,z,⟨[],[]⟩⟩ h tags ⟨before.reverse,[]⟩)
      (.ready ⟨h,z,⟨(packet tag).reverse,unread⟩,⟨[],wire⟩,⟨[],[]⟩⟩) []
      (blockCost tag ws+(wire.length+1)) :=
  append_frame_mode false h tag ws good before unread

theorem one_frame (h : Keep) (ws : List (List Bool)) (good : ∀ bs ∈ ws,bs≠[]) :
    let z : PackedHead := ⟨[],Writer.padded ws⟩
    let tags : PackedHead := ⟨[],natFrame 1++natFrame 2⟩
    ChargedSegment tick (.count ⟨.scan,z,⟨[],[]⟩⟩ h tags ⟨[],[]⟩)
      (.ready ⟨h,z,nextTag true,⟨[],tapeBlock 1 ws⟩,⟨[],[]⟩⟩) [] (frameBudget ws) :=
  one_frame_mode false h ws good

private def priorReady (s : PublicSquarefreeFirstQuotients.State) : Bool :=
  match s with | .ready _ => true | _ => false

/-- Preserve the actual predecessor run, including its event list.
The only added tick owns the existing quotient and clean scratch. -/
theorem through_quotients_mode (keepPad : Bool) (s : PublicSquarefreeFirstQuotients.State) (r : Prior)
    (ev : List Bool) (n : Nat)
    (E : ChargedSegment PublicSquarefreeFirstQuotients.tick s (.ready r) ev n)
    (pre : preflight r=true) :
    ChargedSegment (tickMode keepPad) (.prior s) (start r) ev (n+1) := by
  obtain ⟨j,J,E⟩ := E
  let f : PublicSquarefreeFirstQuotients.State → State := fun x => (tickMode keepPad (.prior x)).1
  have H := relayCharged (step := tickMode keepPad) PublicSquarefreeFirstQuotients.tick priorReady State.prior f
    (by intro x h; cases x <;> first | rfl | cases h)
    (by
      intro x h
      cases x <;> try (solve | cases h)
      simp only [f,tickMode]
      split <;> rfl)
    (by intro x h; cases x <;> first | (solve | cases h) | rfl)
    j s (.ready r) ev E rfl
  obtain ⟨k,K,R⟩ := H
  have F : f (.ready r)=start r := by simp [f,tickMode,pre]
  rw [F] at R
  exact ⟨k,by omega,R⟩

theorem through_quotients (s : PublicSquarefreeFirstQuotients.State) (r : Prior)
    (ev : List Bool) (n : Nat)
    (E : ChargedSegment PublicSquarefreeFirstQuotients.tick s (.ready r) ev n)
    (pre : preflight r=true) :
    ChargedSegment tick (.prior s) (start r) ev (n+1) :=
  through_quotients_mode false s r ev n E pre

section Field
variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicQuotientFresh.mountedWidth p

private theorem packed_cons (a : ZMod p) (xs : List (ZMod p)) :
    paddedCoefficients (a::xs)=packet (canonicalBits (mountedWidth p) a.val)++paddedCoefficients xs := by
  change packet (rawWord a++[false])++paddedCoefficients xs=_
  rw [PublicNonmonicPowerIngress.padded_word]
  rfl

private theorem mounted_shape (zs : List (ZMod p)) (can : CanonicalDense zs) :
    execute shapeTick (shapeCost (mountedWidth p)) ⟨.first false,bank zs⟩ =
      (⟨.done (if useFirst zs then .positive else .singleton),bank zs⟩,[]) := by
  cases zs with
  | nil => rcases can with H|H <;> simp at H
  | cons a zs =>
    have H : (canonicalBits (mountedWidth p) a.val)≠[] := by
      intro N
      have L := canonicalBits_length (mountedWidth p) a.val
      rw [N,List.length_nil] at L
      change 0=rawWidth p+1 at L
      omega
    have B := PublicEuclidRotation.shape_exact _ (paddedCoefficients zs) H
    rw [canonicalBits_length,← packed_cons] at B
    cases zs with
    | nil => exact B
    | cons b bs =>
      have T : PublicEuclidRotation.tailShape (paddedCoefficients (b::bs))=.positive := by
        rw [packed_cons]
        have W : (canonicalBits (mountedWidth p) b.val).length=rawWidth p+1 :=
          canonicalBits_length _ _
        cases J : canonicalBits (mountedWidth p) b.val with
        | nil => simp [J] at W
        | cons d ds => rfl
      rw [T] at B
      exact B

omit [Fact p.Prime] in
private theorem padded_words (cs : List (ZMod p)) :
    Writer.padded (words cs)=paddedCoefficients cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    change packet (rawWord a++[false])++Writer.padded (words cs)=
      packet (rawWord a++[false])++paddedCoefficients cs
    rw [ih]

private theorem words_nonempty (cs : List (ZMod p)) : ∀ bs∈words cs,bs≠[] := by
  intro bs H E
  obtain ⟨a,_,R⟩ := List.mem_map.mp H
  have P := (Fact.out : p.Prime).one_lt
  have B : 0<rawWidth p := Nat.clog_pos (by decide) P
  have L := canonicalBits_length (rawWidth p) a.val
  change (rawWord a).length=rawWidth p at L
  rw [R,E,List.length_nil] at L
  omega

/-- The common physical classification and raw-width row view,
usable when the same writer is entered with a later real tag. -/
theorem canonical_word_view (zs : List (ZMod p)) (can : CanonicalDense zs) :
    execute shapeTick (shapeCost (mountedWidth p)) ⟨.first false,bank zs⟩ =
      (⟨.done (if useFirst zs then .positive else .singleton),bank zs⟩,[]) ∧
    Writer.padded (words zs)=paddedCoefficients zs ∧ ∀ bs∈words zs,bs≠[] :=
  ⟨mounted_shape zs can,padded_words zs,words_nonempty zs⟩

/-- If the caller has already established that a block must be emitted,
start directly at the existing tag-one writer. No shape scan is paid
or repeated on this already classified route. -/
theorem one_from_tag_mode (keepPad : Bool) (hw : width p=rawWidth p+keepPad.toNat) (h : Keep) (zs : List (ZMod p))
    (can : CanonicalDense zs) :
    ChargedSegment (tickMode keepPad) (tagLaunch true h (bank zs) ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      (.ready ⟨h,bank zs,nextTag true,⟨[],factorFrame (ofDense zs,1)⟩,⟨[],[]⟩⟩) []
      (tagCost true+1+frameBudgetMode keepPad (words zs)) := by
  let z := bank zs
  have A := liftTag keepPad _ _ true h z ⟨[],[]⟩ ⟨[],[]⟩ _ (PublicSquarefreeDisposition.tags_exact true) rfl
  have B := one_frame_mode keepPad h (words zs) (words_nonempty zs)
  rw [padded_words,block_exact_mode keepPad hw 1 zs can] at B
  have W : afterTag true ⟨.done,⟨[],tagCells true⟩⟩ h z ⟨[],[]⟩ ⟨[],[]⟩ =
      .count ⟨.scan,z,⟨[],[]⟩⟩ h ⟨[],natFrame 1++natFrame 2⟩ ⟨[],[]⟩ := rfl
  rw [W] at A
  exact A.join B

theorem one_from_tag (pOdd : 2<p) (h : Keep) (zs : List (ZMod p))
    (can : CanonicalDense zs) :
    ChargedSegment tick (tagLaunch true h (bank zs) ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      (.ready ⟨h,bank zs,nextTag true,⟨[],factorFrame (ofDense zs,1)⟩,⟨[],[]⟩⟩) []
      (tagCost true+1+frameBudget (words zs)) := by
  have hw : width p=rawWidth p+false.toNat := by
    simpa using PublicNonmonicLinearOutput.nonmonic_width pOdd
  exact one_from_tag_mode false hw h zs can

structure Clean (r : Prior) : Prop where
  tags : r.out.x=⟨[],[]⟩
  output : r.out.work.target=⟨[],[]⟩
  counter : r.out.work.coefficient=⟨[],[]⟩

theorem Clean.preflight {r : Prior} (H : Clean r) (Z : r.z.past=[]) : preflight r=true := by
  simp [PublicSquarefreeLayerFrame.preflight,H.tags,H.output,H.counter,Z,virgin]

def budgetMode (keepPad : Bool) (p : Nat) (zs : List (ZMod p)) : Nat :=
  (shapeCost (mountedWidth p)+1)+((tagCost (useFirst zs)+1)+
    if useFirst zs then frameBudgetMode keepPad (words zs) else 0)

def budget (p : Nat) (zs : List (ZMod p)) : Nat := budgetMode false p zs

noncomputable def semanticBlocks (z : (ZMod p)[X]) : List ((ZMod p)[X]×Nat) :=
  PublicSquarefreeFirst.firstBlock z

theorem semantic_exact (zs : List (ZMod p)) (can : CanonicalDense zs) (monic : (ofDense zs).Monic) :
    semanticBlocks (ofDense zs)=(if useFirst zs then [(ofDense zs,1)] else []) := by
  have I := PublicSquarefreeDisposition.useFirst_iff zs can monic
  cases B : useFirst zs with
  | false =>
    have E : ofDense zs=1 := by
      by_contra N
      exact Bool.noConfusion (B.symm.trans (I.mpr N))
    simp [semanticBlocks,PublicSquarefreeFirst.firstBlock,E]
  | true =>
    have N := I.mp B
    simp [semanticBlocks,PublicSquarefreeFirst.firstBlock,N]

/-- From the literal prior owned return, write one canonical block
if nonunit and otherwise leave the output blank. In both paths the
next layer has the original same y, c′ and actual tag-two cursor. -/
theorem from_clean_return_mode (keepPad : Bool) (hw : width p=rawWidth p+keepPad.toNat) (r : Prior) (zs : List (ZMod p))
    (clean : Clean r) (Z : r.z=bank zs) (can : CanonicalDense zs) (monic : (ofDense zs).Monic) :
    let wire := (semanticBlocks (ofDense zs)).flatMap factorFrame
    ChargedSegment (tickMode keepPad) (start r) (.ready (serialized r (useFirst zs) wire)) [] (budgetMode keepPad p zs) := by
  dsimp only
  let z := bank zs
  let b := useFirst zs
  let h := parked r
  let sh := if b then PublicEuclidRotation.Shape.positive else .singleton
  have H := mounted_shape zs can
  have T : shapeReady ⟨.done sh,z⟩=true := rfl
  have S := liftShape keepPad ⟨.first false,z⟩ ⟨.done sh,z⟩ h ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩
    (shapeCost (mountedWidth p)) H T
  have eq := semantic_exact zs can monic
  change semanticBlocks (ofDense zs)=(if b then [(ofDense zs,1)] else []) at eq
  cases B : b with
  | false =>
    have A := liftTag keepPad _ _ b h z ⟨[],[]⟩ ⟨[],[]⟩ _ (PublicSquarefreeDisposition.tags_exact b) rfl
    have K : afterShape ⟨.done sh,z⟩ h ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩=
        tagLaunch b h z ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩ := by simp [sh,B,afterShape]
    rw [K] at S
    have TB : afterTag b ⟨.done,⟨[],tagCells b⟩⟩ h z ⟨[],[]⟩ ⟨[],[]⟩=
        .ready (serialized r b []) := by simp [B,afterTag,serialized,nextTag,tagCells,h,z,Z]
    rw [TB] at A
    rw [eq,B]
    have BB : useFirst zs=false := B
    simp only [Bool.false_eq_true,ite_false,List.flatMap_nil,budgetMode,BB,Nat.add_zero]
    simpa only [start,z,h,clean.tags,clean.output,clean.counter,Z,B,List.nil_append] using (S.join A)
  | true =>
    have K : afterShape ⟨.done sh,z⟩ h ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩=
        tagLaunch true h z ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩ := by simp [sh,B,afterShape]
    rw [K] at S
    have H := one_from_tag_mode keepPad hw h zs can
    rw [eq,B]
    have BB : useFirst zs=true := B
    simp only [ite_true,List.flatMap_cons,List.flatMap_nil,List.append_nil,budgetMode,BB]
    simpa only [start,z,h,clean.tags,clean.output,clean.counter,Z,B,serialized,List.nil_append,
      Nat.add_assoc] using S.join H

theorem from_clean_return (pOdd : 2<p) (r : Prior) (zs : List (ZMod p))
    (clean : Clean r) (Z : r.z=bank zs) (can : CanonicalDense zs) (monic : (ofDense zs).Monic) :
    let wire := (semanticBlocks (ofDense zs)).flatMap factorFrame
    ChargedSegment tick (start r) (.ready (serialized r (useFirst zs) wire)) [] (budget p zs) := by
  have hw : width p=rawWidth p+false.toNat := by
    simpa using PublicNonmonicLinearOutput.nonmonic_width pOdd
  exact from_clean_return_mode false hw r zs clean Z can monic

/-- Read the actual next multiplicity and only the single permitted
block. A reference suffix stays unconsumed; there is no public
leading scalar, record-count header, or asserted tag-two factor. -/
theorem read_next_layer (r : Prior) (zs : List (ZMod p)) (can : CanonicalDense zs)
    (monic : (ofDense zs).Monic) (tail : List PackedCell) :
    let bs := semanticBlocks (ofDense zs)
    let out := serialized r (useFirst zs) (bs.flatMap factorFrame)
    readNat out.tags.rest=some (2,[]) ∧
      readFactors bs.length (out.block.rest++tail)=some (bs,tail) := by
  dsimp only
  refine ⟨?_,?_⟩
  · change readNat (natFrame 2)=some (2,[])
    simpa only [List.append_nil] using readNat_frame 2 []
  · change readFactors (semanticBlocks (ofDense zs)).length
      ((semanticBlocks (ofDense zs)).flatMap factorFrame++tail)=_
    apply readFactors_frames
    intro a ha
    rw [semantic_exact zs can monic] at ha
    split at ha
    · obtain rfl := List.mem_singleton.mp ha
      exact Nat.zero_lt_succ _
    · simp at ha


/-- The actual final quotient of the prior first action is the
source of the new layer. Its existing return proves the tape
ownership used here: no supplied z, fake blank scratch, or GCD
replay is involved. The already parked c′ is left unchanged. -/
theorem from_last_quotient (pOdd : 2<p) (C : Ports) (ys ws : List (ZMod p))
    (prior : Terminal p) (nextC : PackedHead) (positive : ys≠[]) (hist : List Bool)
    (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (dvd : ofDense (ys++[1]) ∣ ofDense (ws++[1])) :
    let previous := saved C ys prior
    let W := ofDense (ws++[1])
    let Y := ofDense (ys++[1])
    let blocks := semanticBlocks (W /ₘ Y)
    ∃ (r : Result) (n : Nat),
      ChargedSegment tick (.prior (.last (PublicSquarefreeFirstQuotients.nextDivision previous
        (bank (ws++[1]))) nextC)) (.ready r) [] n ∧
      r.keep.y=previous.g ∧ r.keep.nextC=nextC ∧ r.keep.row.output=previous.row.output ∧
      r.block=⟨[],blocks.flatMap factorFrame⟩ ∧ readNat r.tags.rest=some (2,[]) ∧
      (∀ tail, readFactors blocks.length (r.block.rest++tail)=some (blocks,tail)) := by
  dsimp only
  let prev := saved C ys prior
  let S := PublicSquarefreeFirstQuotients.nextDivision prev (bank (ws++[1]))
  obtain ⟨last,zs,t,E,can,_,value,monic,_⟩ :=
    PublicSquarefreeFirstQuotients.emit_parked C prior.layout prior.pos ws ys positive hist spent dvd
  let r : Prior := ⟨saved C ys last,bank zs,nextC⟩
  have P : ChargedSegment PublicSquarefreeFirstQuotients.tick (.last S nextC) (.ready r) [] (t+1) :=
    PublicSquarefreeFirstQuotients.through_last S nextC (saved C ys last) (bank zs) t E
  have clean : Clean r := ⟨rfl,rfl,rfl⟩
  have A := through_quotients (.last S nextC) r [] (t+1) P (clean.preflight rfl)
  have B := from_clean_return pOdd r zs clean rfl can monic
  have V := read_next_layer r zs can monic
  let out := serialized r (useFirst zs) ((semanticBlocks (ofDense zs)).flatMap factorFrame)
  have wire : out.block=⟨[],(semanticBlocks (ofDense (ws++[1]) /ₘ ofDense (ys++[1]))).flatMap factorFrame⟩ := by
    change (⟨[],(semanticBlocks (ofDense zs)).flatMap factorFrame⟩ : PackedHead)=_
    rw [value]
  refine ⟨out,_,by simpa only [List.nil_append] using A.join B,rfl,rfl,rfl,wire,(V []).1,?_⟩
  intro tail
  have read := (V tail).2
  change readFactors (semanticBlocks (ofDense zs)).length
    (out.block.rest++tail)=some (semanticBlocks (ofDense zs),tail) at read
  rwa [value] at read

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeLayerFrame
