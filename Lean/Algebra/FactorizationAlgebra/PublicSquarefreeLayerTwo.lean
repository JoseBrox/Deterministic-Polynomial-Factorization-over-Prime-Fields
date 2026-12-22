import FactorizationAlgebra.PublicSquarefreeLayerFrame

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeLayerTwo

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientComplete (Ports Terminal bank bankRow saved oneWord)
open PublicQuotientTerminal (Saved)
open PublicRemainderSecond (Workspace blank)
open PublicRemainderSettle (Wipe wipeTick wipeCost)
open PublicSquarefreeGcd (virgin)
open ConductorLiveAccumulation (Layout)

set_option maxHeartbeats 1500000

abbrev Prior := PublicSquarefreeLayerFrame.Result

inductive TagStep where | low | high | delimiter | fence

structure Result where
  out : Saved
  z : PackedHead
  earlier : PackedHead

structure Hold where
  keep : PublicSquarefreeLayerFrame.Keep
  earlier : PackedHead
  count : WordHead

def hold (r : Prior) : Hold := ⟨r.keep,r.block,r.count⟩

inductive State where
  | prior (s : PublicSquarefreeLayerFrame.State)
  | read (m : TagStep) (r : Prior)
  | wipeTag (s : Wipe PackedCell) (h : Hold) (old : PackedHead)
  | wipeOld (s : Wipe PackedCell) (h : Hold) (newQ : PackedHead)
  | divide (s : PublicQuotientLoop.State) (earlier : PackedHead)
  | readyTagTwo (r : Result)
  | refused (r : Prior)
  | outside (s : PublicQuotientLoop.State) (earlier : PackedHead)

def preflight (r : Prior) : Bool :=
  virgin r.keep.spare && r.count.past.isEmpty && r.count.rest.isEmpty &&
    r.z.past.isEmpty && r.keep.y.past.isEmpty && r.keep.nextC.past.isEmpty &&
    r.keep.b.past.isEmpty

def moveTag (r : Prior) (a : PackedCell) (tail : List PackedCell) : Prior :=
  {r with tags := ⟨a::r.tags.past,tail⟩}

def availableTag (s : Wipe PackedCell) (h : Hold) (old : PackedHead) : State :=
  .wipeOld ⟨.begin,old.past,old.rest⟩ h ⟨s.past,s.rest⟩

/-- Only roles change when the old non-live tapes have actually been erased.
The input to the original division is made of the exact old heads:
w₂=y (now the dividend), c₂=c′ (the retained divisor) and the old
monic leading word. The old wire block is never opened. -/
def startDivision (s : Wipe PackedCell) (r : Hold) (newQ : PackedHead) : PublicQuotientLoop.State :=
  let work : Workspace := ⟨⟨s.past,s.rest⟩,r.keep.spare,r.count⟩
  let body := PublicRemainderCycle.body r.keep.row r.keep.nextC r.keep.y r.keep.b work
  .run (.first (.prior (.divide (.running body)) newQ))

/-- The guarded tag₂ branch consumes its actual three packed cells.
The old tag history and selected block's retired coefficient lane
are erased by paid movements; the older encoded block is retained
untouched. No earlier GCD or earlier framing is executed again. -/
def tick : State → State × List Bool
  | .prior (.ready r) =>
    if preflight r then (.read .low r,[]) else (.refused r,[])
  | .prior s =>
    let e := PublicSquarefreeLayerFrame.tick s
    (.prior e.1,e.2)
  | .read .low r =>
    match r.tags.rest with
    | .data false::t => (.read .high (moveTag r (.data false) t),[])
    | _ => (.refused r,[])
  | .read .high r =>
    match r.tags.rest with
    | .data true::t => (.read .delimiter (moveTag r (.data true) t),[])
    | _ => (.refused r,[])
  | .read .delimiter r =>
    match r.tags.rest with
    | .sep::t => (.read .fence (moveTag r .sep t),[])
    | _ => (.refused r,[])
  | .read .fence r =>
    match r.tags.rest with
    | [] => (.wipeTag ⟨.erase,r.tags.past,[]⟩ (hold r) r.z,[])
    | _ => (.refused r,[])
  | .wipeTag s h old =>
    match s.mode with
    | .done => (availableTag s h old,[])
    | _ => let e := wipeTick s; (.wipeTag e.1 h old,e.2)
  | .wipeOld s h q =>
    match s.mode with
    | .done => (.divide (startDivision s h q) h.earlier,[])
    | _ => let e := wipeTick s; (.wipeOld e.1 h q,e.2)
  | .divide (.emit (.ready out z)) earlier => (.readyTagTwo ⟨out,z,earlier⟩,[])
  | .divide s@(.emit (.unit ..)) earlier => (.outside s earlier,[])
  | .divide s earlier =>
    let e := PublicQuotientLoop.tick s
    (.divide e.1 earlier,e.2)
  | s@(.readyTagTwo _) | s@(.refused _) | s@(.outside ..) => (s,[])

private def tagged (r : Prior) : List PackedCell := .sep::.data true::.data false::r.tags.past

theorem tag_two_cells : natFrame 2=[.data false,.data true,.sep] := rfl

theorem read_tag_two (r : Prior) (h : r.tags.rest=natFrame 2) :
    execute tick 4 (.read .low r)=(.wipeTag ⟨.erase,tagged r,[]⟩ (hold r) r.z,[]) := by
  rw [tag_two_cells] at h
  simp [execute,tick,h,moveTag,tagged,hold]

/-- The arithmetic and the old output are untouched if the first
symbol does not start the canonical tag-two word. -/
theorem refuses_tag_one (r : Prior) (h : r.tags.rest=natFrame 1) :
    tick (.read .low r)=(.refused r,[]) := by
  rw [show natFrame 1=[.data true,.sep] from rfl] at h
  simp [tick,h]

private theorem charged_erase (xs : List PackedCell) (h : Hold) (old : PackedHead) :
    execute tick (xs.length+2) (.wipeTag ⟨.erase,xs,[]⟩ h old)=
      (availableTag ⟨.done,[],[]⟩ h old,[]) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,show xs.length+1+2=xs.length+2+1 by omega,execute.eq_2]
    simpa [tick,wipeTick] using ih

private theorem relay {A : Type} (src : A→A×List Bool) (test : A→Bool)
    (wrap next : A→State)
    (go : ∀ s, test s=false → tick (wrap s)=(wrap (src s).1,(src s).2))
    (stop : ∀ s, test s=true → tick (wrap s)=(next s,[]))
    (idle : ∀ s, test s=true → src s=(s,[]))
    (n : Nat) (s z : A) (ev : List Bool)
    (H : execute src n s=(z,ev)) (Q : test z=true) :
    ChargedSegment tick (wrap s) (next z) ev (n+1) := by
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

private def wipeReady (s : Wipe PackedCell) : Bool :=
  match s.mode with | .done => true | _ => false

private theorem cleared_old (r : Hold) (old : PackedHead) (h : old.past=[]) :
    ChargedSegment tick (availableTag ⟨.done,[],[]⟩ r old)
      (.divide (startDivision ⟨.done,[],[]⟩ r ⟨[],[]⟩) r.earlier) []
      (wipeCost old.rest.length+1) := by
  have E := PublicRemainderSettle.wipe_exact old.rest
  dsimp only [availableTag]
  rw [h]
  exact relay wipeTick wipeReady (fun s => .wipeOld s r ⟨[],[]⟩)
    (fun s => .divide (startDivision s r ⟨[],[]⟩) r.earlier)
    (by intro s h; cases s with | mk m q u => cases m <;> first | rfl | cases h)
    (by intro s h; cases s with | mk m q u => cases m <;> first | rfl | cases h)
    (by intro s h; cases s with | mk m q u => cases m <;> first | rfl | cases h)
    _ _ _ [] E rfl

def prepBudget (r : Prior) : Nat :=
  (1+4) + (r.tags.past.length+3+2) + (wipeCost r.z.rest.length+1)

theorem prepare_same_bank (r : Prior) (h : preflight r=true) (tags : r.tags.rest=natFrame 2) :
    let s := startDivision ⟨.done,[],[]⟩ (hold r) ⟨[],[]⟩
    ChargedSegment tick (.prior (.ready r)) (.divide s r.block) [] (prepBudget r) := by
  have zp : r.z.past=[] := by
    have H := h
    simp only [preflight,Bool.and_eq_true,List.isEmpty_iff] at H
    exact H.1.1.1.2
  have A : ChargedSegment tick (.prior (.ready r))
      (.wipeTag ⟨.erase,tagged r,[]⟩ (hold r) r.z) [] (1+4) := by
    refine ⟨1+4,Nat.le_refl _,?_⟩
    rw [show 1+4=4+1 by decide,execute.eq_2]
    simp only [tick,h,ite_true,read_tag_two r tags,List.nil_append]
  have B : ChargedSegment tick (.wipeTag ⟨.erase,tagged r,[]⟩ (hold r) r.z)
      (availableTag ⟨.done,[],[]⟩ (hold r) r.z) [] (r.tags.past.length+3+2) := by
    refine ⟨(tagged r).length+2,by simp [tagged],charged_erase _ _ _⟩
  have C := cleared_old (hold r) r.z zp
  simpa only [prepBudget,Nat.add_assoc,List.nil_append,hold] using A.join (B.join C)

private def layerReady (s : PublicSquarefreeLayerFrame.State) : Bool :=
  match s with | .ready _ => true | _ => false

theorem through_layer (s : PublicSquarefreeLayerFrame.State) (r : Prior)
    (ev : List Bool) (n : Nat) (E : execute PublicSquarefreeLayerFrame.tick n s=(.ready r,ev))
    (h : preflight r=true) :
    ChargedSegment tick (.prior s) (.read .low r) ev (n+1) := by
  have B := relay PublicSquarefreeLayerFrame.tick layerReady .prior
      (fun z => match z with | .ready r => if preflight r then .read .low r else .refused r | _ => .prior z)
      (by intro s h; cases s <;> first | rfl | cases h)
      (by intro s h; cases s <;> first | rfl | (simp only [tick]; split <;> rfl) | cases h)
      (by intro s h; cases s <;> first | rfl | cases h)
      n s (.ready r) ev E rfl
  simpa only [h,ite_true] using B

private def divisionReady (s : PublicQuotientLoop.State) : Bool :=
  match s with | .emit (.ready ..) | .emit (.unit ..) => true | _ => false

private theorem through_division (s : PublicQuotientLoop.State) (out : Saved)
    (z earlier : PackedHead) (n : Nat)
    (E : execute PublicQuotientLoop.tick n s=(.emit (.ready out z),[])) :
    ChargedSegment tick (.divide s earlier) (.readyTagTwo ⟨out,z,earlier⟩) [] (n+1) := by
  exact relay PublicQuotientLoop.tick divisionReady (fun s => .divide s earlier)
    (fun s => match s with
      | .emit (.ready out z) => .readyTagTwo ⟨out,z,earlier⟩
      | .emit (.unit ..) => .outside s earlier
      | _ => .divide s earlier)
    (by intro s h; cases s <;> first | rfl | (rename_i t; cases t <;> first | rfl | cases h))
    (by intro s h; cases s <;> first | cases h | (rename_i t; cases t <;> first | rfl | cases h))
    (by intro s h; cases s <;> first | cases h | (rename_i t; cases t <;> first | rfl | cases h))
    n s (.emit (.ready out z)) [] E rfl

section Field
variable {p : Nat} [Fact p.Prime]

def mounted (C : Ports) (l : Layout) (i : Nat)
    (ws cs : List (ZMod p)) (old tags wire : List PackedCell) : Prior :=
  ⟨⟨bankRow (p := p) C l i,bank (ws++[1]),oneWord p,bank (cs++[1]),⟨[],[]⟩⟩,
    ⟨[],old⟩,⟨tags,natFrame 2⟩,⟨[],wire⟩,⟨[],[]⟩⟩

/-- Exact-divisor branch of the genuine next squarefree layer. The
divisibility requirement is a proof premise, not a result or signal passed
to the runtime. In this branch c′ is the normalized gcd of the live
new operands. The new block's coefficient packet is physically
emitted, with tag two in finite control. This is a candidate block:
unit suppression, wire serialization, and the next constant unit
lane are not part of this theorem. -/
theorem from_layer_ready (C : Ports) (l : Layout) (i : Nat) (ws cs : List (ZMod p))
    (old tags wire : List PackedCell) (pos : cs≠[]) (hist : List Bool)
    (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (dvd : ofDense (cs++[1]) ∣ ofDense (ws++[1])) :
    let r := mounted C l i ws cs old tags wire
    let W := ofDense (ws++[1])
    let G := ofDense (cs++[1])
    ∃ (out : Result) (n : Nat) (zs : List (ZMod p)),
      ChargedSegment tick (.prior (.ready r)) (.readyTagTwo out) [] n ∧
      out.earlier=r.block ∧ out.out.g=r.keep.nextC ∧
      out.out.row.input=r.keep.row.input ∧ out.out.row.output=r.keep.row.output ∧
      out.out.row.master=r.keep.row.master ∧ out.out.row.fixed=r.keep.row.fixed ∧
      out.out.x=⟨[],[]⟩ ∧ out.z=bank zs ∧ CanonicalDense zs ∧
      readPadded out.z.rest=some (zs.length-1,ofDense zs) ∧
      ofDense zs=W /ₘ G ∧ (ofDense zs).Monic ∧ W %ₘ G=0 ∧
      normalize (EuclideanDomain.gcd W G)=G ∧
      G*ofDense zs=W ∧ G /ₘ G=1 := by
  dsimp only
  let r := mounted C l i ws cs old tags wire
  have P := prepare_same_bank r rfl rfl
  have I : startDivision ⟨.done,[],[]⟩ (hold r) ⟨[],[]⟩=PublicQuotientFresh.freshInlet C l i ws cs := rfl
  rw [I] at P
  dsimp only at P
  obtain ⟨t,zs,n,E,K,_,V,M,D⟩ :=
    PublicSquarefreeFirstQuotients.emit_parked C l i ws cs pos hist spent dvd
  have Dp := through_division _ _ _ r.block n E
  have B : ChargedSegment tick (.prior (.ready r)) (.readyTagTwo ⟨saved C cs t,bank zs,r.block⟩) []
      (prepBudget r+(n+1)) := by simpa only [List.nil_append] using P.join Dp
  let w := ofDense (ws++[1])
  let g := ofDense (cs++[1])
  have A : EuclideanDomain.gcd w g ∣ g := EuclideanDomain.gcd_dvd_right w g
  have H : g ∣ EuclideanDomain.gcd w g := EuclideanDomain.dvd_gcd dvd (dvd_refl g)
  have J : normalize (EuclideanDomain.gcd w g)=g :=
    (normalize_eq_normalize A H).trans (PublicSquarefreeDivision.monic_dense cs).normalize_eq_self
  have balance : g*ofDense zs=w := by
    have DD : w %ₘ g=0 := D
    have VV : ofDense zs=w /ₘ g := V
    have B := modByMonic_add_div w g
    rwa [DD,zero_add,← VV] at B
  have residual : g /ₘ g=1 := by
    simpa only [mul_one] using (mul_divByMonic_cancel_left (1 : (ZMod p)[X])
      (PublicSquarefreeDivision.monic_dense cs))
  exact ⟨⟨saved C cs t,bank zs,r.block⟩,_,zs,B,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,K,
    readPadded_padded _ K,V,M,D,J,balance,residual⟩


end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeLayerTwo
