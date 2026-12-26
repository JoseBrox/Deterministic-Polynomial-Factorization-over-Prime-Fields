import FactorizationAlgebra.PublicSerialThirdQuotients
import FactorizationAlgebra.PublicSquarefreeMultiplicity
import FactorizationAlgebra.PublicSerialResidual
import FactorizationAlgebra.PublicSerialUnitTail

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialThirdContinue

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicEuclidRotation (ShapeMode shapeTick shapeCost)
open PublicHigherCutoffScale (thresholdWire ROMPhase romTick rom_exact writeCost)
open PublicSquarefreeMultiplicity (Phase CopyPhase)
open PublicQuotientComplete (bank)
open PublicSquarefreeBlockCodec (tagBits words blockCost tapeBlockMode)
set_option autoImplicit false
variable {C k : ℕ}

abbrev F := PublicSquarefreeLayerFrame.Result

/-- The count is virgin and the stale writer packet is the exact one
returned by its own branch. The first UNIT leaves its unused tag two,
unlike a writer that has consumed the tag it was given. -/
def RetirementWords (v : F) : Prop :=
  v.count=⟨[],[]⟩ ∧ (v.tags=PublicSquarefreeLayerFrame.nextTag true ∨
    ∃ tag : ℕ, 0<tag ∧ v.tags=⟨(natFrame tag).reverse,[]⟩)

structure Meta (k : ℕ) where
  wire : WordHead
  flag : Bool
  d : UnaryIndexTape.State
  w : UnaryIndexTape.State
  z : WiredSchoolbookState k (Fin 6)
  pad : Bool

private def pair (m : Meta k) : BaseBitPair := m.z.bank (thresholdWire 3)
private def install (m : Meta k) (p : BaseBitPair) : Meta k :=
  {m with z := {m.z with bank := Function.update m.z.bank (thresholdWire 3) p}}

/-- The ordinary multiplicity controller may change the tag pair only.
This relation retains all the other physical word pairs at once. -/
def OffTagBank (before after : WiredSchoolbookState k (Fin 6)) : Prop :=
  ∀ j, j≠thresholdWire 3 → after.bank j=before.bank j

namespace OffTagBank

theorem refl (b : WiredSchoolbookState k (Fin 6)) : OffTagBank b b := fun _ _ => rfl

theorem trans {a b c : WiredSchoolbookState k (Fin 6)}
    (H : OffTagBank a b) (J : OffTagBank b c) : OffTagBank a c :=
  fun i ne => (J i ne).trans (H i ne)

theorem views {a b : WiredSchoolbookState k (Fin 6)} (H : OffTagBank a b)
    (w : Fin 6 → WordHead) (V : ∀ i, i≠thresholdWire 3 → WordBitView (a.bank i) (w i)) :
    ∀ i, i≠thresholdWire 3 → WordBitView (b.bank i) (w i) :=
  fun i ne => H i ne ▸ V i ne

theorem retainedScale {a b : WiredSchoolbookState k (Fin 6)} (H : OffTagBank a b)
    (V : PublicHigherCutoffScale.RetainedScale C a) : PublicHigherCutoffScale.RetainedScale C b := by
  obtain ⟨bits,V⟩ := V
  exact ⟨bits,H.views _ V⟩

theorem retainedScaleWithin {a b : WiredSchoolbookState k (Fin 6)}
    {valid : List Bool → Prop} (H : OffTagBank a b)
    (V : PublicHigherCutoffScale.RetainedScaleWithin C a valid) :
    PublicHigherCutoffScale.RetainedScaleWithin C b valid := by
  obtain ⟨bits,h,V⟩ := V
  exact ⟨bits,h,H.views _ V⟩

end OffTagBank

private theorem park_install (m : Meta k) (p : BaseBitPair) :
    OffTagBank m.z (install m p).z := by
  intro j ne
  simp [install,Function.update_of_ne ne]

@[simp] private theorem pair_install (m : Meta k) (p : BaseBitPair) :
    pair (install m p) = p := by simp [pair,install]
/-- Proof-only view of the very same retired multiplicity pair. Empty is
the first or second exit; later exits retain the actual issued tag bits. -/
def RetiredPair (m : Meta k) : Prop :=
  ∃ bs : List Bool, WordBitView (pair m) ⟨[],bs⟩

@[simp] private theorem install_same (m : Meta k) : install m (pair m) = m := by
  simp [install,pair]
@[simp] private theorem install_install (m : Meta k) (p q : BaseBitPair) :
    install (install m p) q = install m q := by simp [install,Function.update_idem]

inductive WriteExit where
  | ordinary
  | retained
  | done

structure Carry (k : ℕ) where
  m : Meta k
  extra : PackedHead
  v : F
  exit : WriteExit

/-- Proof-only extent of the returned tag pair, charged to the block
already written on the same carry. Neither head is moved to obtain it. -/
def RetiredPairMeasured (h : Carry k) : Prop :=
  ∃ bs : List Bool, WordBitView (pair h.m) ⟨[],bs⟩ ∧ bs.length ≤ h.v.block.rest.length

theorem RetiredPairMeasured.forget {h : Carry k} (H : RetiredPairMeasured h) :
    RetiredPair h.m := by
  obtain ⟨bs,V,_⟩ := H
  exact ⟨bs,V⟩

theorem RetiredPairMeasured.length_le {h : Carry k} (H : RetiredPairMeasured h)
    {bs : List Bool} (V : WordBitView (h.m.z.bank (thresholdWire 3)) ⟨[],bs⟩) :
    bs.length ≤ h.v.block.rest.length := by
  obtain ⟨ws,W,L⟩ := H
  have E : bs=ws := congrArg WordHead.rest (mountedWordBitViewUnique _ _ _ V W)
  exact E ▸ L

-- The actual local output is retired, even if its residual is constant.
def RetiredOutput (h : Carry k) : Prop :=
  h.exit=.done ∧ h.v.count=⟨[],[]⟩ ∧ RetiredPairMeasured h

private theorem retiredPairMeasured_at_frame {p : ℕ} [Fact p.Prime] (h : Carry k)
    (m : Meta k) (q : BaseBitPair) (before : List PackedCell) (f : (ZMod p)[X]) (tag : ℕ)
    (M : h.m=install m q) (V : WordBitView q ⟨[],tagBits tag⟩)
    (B : h.v.block=⟨[],before++factorFrame (f,tag)⟩) : RetiredPairMeasured h := by
  refine ⟨tagBits tag,?_,?_⟩
  · rw [M,pair_install]
    exact V
  · rw [B]
    change (tagBits tag).length ≤ (before++factorFrame (f,tag)).length
    simp only [factorFrame,List.length_append,natFrame,packet,tagBits,List.length_map,
      List.length_cons,List.length_nil]
    omega

inductive State (C k : ℕ) where
  | first (s : PublicSerialUnitTail.State C k)
  | prior (s : PublicSerialThirdQuotients.State C k)
  | residual (h : Carry k) (q : ShapeMode)
  | seed (h : Carry k) (q : ROMPhase 3)
  | factor (h : Carry k) (q : ShapeMode)
  | pack (h : Carry k) (q : CopyPhase)
  | emit (m : Meta k) (extra : PackedHead) (s : PublicSquarefreeLayerTwoWire.State) (exit : WriteExit)
  | innerDone (h : Carry k)
  | innerComplete (h : Carry k)
  | stride (pad : Bool) (extra : PackedHead) (s : PublicSerialResidual.ResidualState C k)
  | advance (h : Carry k) (q : Phase)
  | next (s : PublicSerialNextLayer.State C k)
  | outside (h : Carry k)

private def inlet : PublicSerialThirdQuotients.State C k → Option (Carry k)
  | .quotient wire flag d w z pad earlier (.ready r) =>
    some ⟨⟨wire,flag,d,w,z,pad⟩,r.out.work.target,
      ⟨PublicSquarefreeLayerFrame.parked r,r.z,r.out.x,earlier,r.out.work.coefficient⟩,.ordinary⟩
  | _ => none

private def unitCarry (m : Meta k) (earlier : PackedHead)
    (v : PublicSquarefreeGcd.Result) : Carry k :=
  ⟨m,v.answer.x,
    ⟨PublicSerialSecondLayer.unitPark v,v.restored.w,v.answer.workspace.divisor,
      earlier,v.answer.workspace.coefficient⟩,.done⟩

private def unitAdmissible (earlier : PackedHead) (v : PublicSquarefreeGcd.Result) : Bool :=
  v.answer.x.past.isEmpty && !v.answer.x.rest.isEmpty &&
    PublicSquarefreeGcd.virgin v.answer.workspace.divisor &&
    v.answer.workspace.coefficient.past.isEmpty && v.answer.workspace.coefficient.rest.isEmpty &&
    v.restored.w.past.isEmpty && v.restored.c.past.isEmpty && earlier.past.isEmpty

private def firstUnitInlet : PublicSerialThirdQuotients.State C k → Option (Carry k)
  | .prior (.next (.gcd wire flag d w z pad earlier (.ready v))) =>
    let m : Meta k := ⟨wire,flag,d,w,z,pad⟩
    if !PublicSquarefreeFirstQuotients.preflight v && unitAdmissible earlier v &&
        !(pair m false).current then some (unitCarry m earlier v) else none
  | _ => none

/-- Receive the exact later GCD return without re-entering the admission
prefix. The occupied unit lane is parked, not offered as quotient space. -/
private def nextInlet : PublicSerialNextLayer.State C k → Option (State C k)
  | .gcd wire flag d w z pad earlier (.ready v) =>
    if PublicSquarefreeFirstQuotients.preflight v then
      some (.prior (.quotient wire flag d w z pad earlier (PublicSquarefreeFirstQuotients.start v)))
    else
      let m : Meta k := ⟨wire,flag,d,w,z,pad⟩
      if unitAdmissible earlier v && (pair m false).current then
        some (.pack (unitCarry m earlier v) .issue) else none
  | _ => none

private def residualAt (h : Carry k) (p : PackedHead) : Carry k :=
  {h with v := {h.v with keep := {h.v.keep with nextC := p}}}

private def factorAt (h : Carry k) (p : PackedHead) : Carry k :=
  {h with v := {h.v with z := p}}

private def atPair (h : Carry k) (p : BaseBitPair) : Carry k := {h with m := install h.m p}

@[simp] private theorem atPair_same (h : Carry k) : atPair h (pair h.m) = h := by simp [atPair]
@[simp] private theorem atPair_twice (h : Carry k) (p q : BaseBitPair) :
    atPair (atPair h p) q = atPair h q := by simp [atPair]
@[simp] private theorem residualAt_same (h : Carry k) : residualAt h h.v.keep.nextC = h := by
  cases h with | mk m a v e => cases v; rfl
@[simp] private theorem residualAt_twice (h : Carry k) (p q : PackedHead) :
    residualAt (residualAt h p) q = residualAt h q := rfl

@[simp] private theorem atPair_pair (h : Carry k) (p : BaseBitPair) :
    pair (atPair h p).m = p := pair_install _ _
@[simp] private theorem residualAt_source (h : Carry k) (p : PackedHead) :
    (residualAt h p).v.keep.nextC = p := rfl

private def packAt (h : Carry k) (p : BaseBitPair) (tags : PackedHead) : Carry k :=
  {(atPair h p) with v := {h.v with tags := tags}}

@[simp] private theorem packAt_same (h : Carry k) : packAt h (pair h.m) h.v.tags = h := by
  cases h with | mk m a v e => cases v; simp [packAt,atPair]
@[simp] private theorem packAt_twice (h : Carry k) (p q : BaseBitPair) (a b : PackedHead) :
    packAt (packAt h p a) q b = packAt h q b := by simp [packAt,atPair]
@[simp] private theorem packAt_pair (h : Carry k) (p : BaseBitPair) (tags : PackedHead) :
    pair (packAt h p tags).m = p := pair_install _ _

@[simp] private theorem packAt_tags (h : Carry k) (p : BaseBitPair) (tags : PackedHead) :
    (packAt h p tags).v.tags = tags := rfl

@[simp] private theorem install_pad (m : Meta k) (p : BaseBitPair) :
    (install m p).pad = m.pad := rfl

private def resume (h : Carry k) : PublicSerialNextLayer.State C k :=
  .prep h.m.wire h.m.flag h.m.d h.m.w h.m.z h.m.pad
    (.wipeTag ⟨.erase,h.v.tags.past,[]⟩ (PublicSquarefreeLayerTwo.hold h.v) h.v.z) h.extra

private def enterTag (h : Carry k) : State C k :=
  match h.exit with
  | .done => .pack h .issue
  | _ => .factor h (.first false)

private def startTag (h : Carry k) : State C k :=
  if (pair h.m false).current then enterTag h else .seed h (.write 0)

private def secondUnitInlet : PublicSerialThirdQuotients.State C k → Option (Carry k)
  | .prior (.prior (.emit wire flag d w z pad retired (.ready v))) =>
    if !PublicSquarefreeGcd.virgin retired && retired.past.isEmpty && PublicSerialResidual.retiredGuard v then
      some ⟨⟨wire,flag,d,w,z,pad⟩,retired,v,.done⟩ else none
  | _ => none

private def earlierEndInlet : PublicSerialThirdQuotients.State C k → Option (State C k)
  | .prior (.prior (.prior (.prior (.prior (.unitBlock wire flag d w z pad (.ready v))) extra))) =>
    some (.innerComplete ⟨⟨wire,flag,d,w,z,pad⟩,extra,v,.done⟩)
  | .prior (.prior (.prior (.prior (.frame wire flag d w z true pad (.ready v)) extra))) =>
    if PublicSerialResidual.retiredGuard v then some (.innerDone ⟨⟨wire,flag,d,w,z,pad⟩,extra,v,.done⟩) else none
  | .prior (.finish wire flag d w z pad tags (.ready v)) =>
    some (.innerComplete ⟨⟨wire,flag,d,w,z,pad⟩,tags,v,.done⟩)
  | _ => none

private def regularPriorInlet (s : PublicSerialThirdQuotients.State C k) : Option (State C k) :=
  match secondUnitInlet s with
  | some h => some (.innerDone h)
  | none => match firstUnitInlet s with
    | some h => some (startTag h)
    | none => (inlet s).map fun h => .residual h (.first false)

private def priorInlet (s : PublicSerialThirdQuotients.State C k) : Option (State C k) :=
  match earlierEndInlet s with
  | some z => some z
  | none => regularPriorInlet s

/-- The first-layer controller has one residual selector, the existing
UnitTail scan. Its positive branch transfers the actual old next inlet. -/
def firstStart (s : PublicSerialIngress.FramedState C k) (extra : PackedHead) : State C k :=
  .first (.prior s extra)

private def nextLayerEntry (s : PublicSerialNextLayer.State C k) : State C k :=
  .prior (.prior (.prior (.prior s)))

private def firstLegExit : PublicSerialUnitTail.State C k → Option (State C k)
  | .prior (.prior (.unitBlock wire flag d w z pad (.ready v))) extra =>
    some (.innerComplete ⟨⟨wire,flag,d,w,z,pad⟩,extra,v,.done⟩)
  | .prior (.frame wire flag d w z true pad (.ready v)) extra =>
    if PublicSerialResidual.retiredGuard v then some (.innerDone ⟨⟨wire,flag,d,w,z,pad⟩,extra,v,.done⟩) else none
  | .append wire flag d w z pad (.ready v) extra =>
    some (.innerComplete ⟨⟨wire,flag,d,w,z,pad⟩,extra,v,.done⟩)
  | .next s => some (nextLayerEntry s)
  | _ => none

private def finishResidual (h : Carry k) (s : PublicEuclidRotation.Shape) : State C k :=
  match h.exit,s with
  | .done,.positive =>
    if PublicSerialResidual.retiredGuard h.v then
      .stride h.m.pad h.extra (PublicSerialResidual.retiredWipe h.m.wire h.m.flag h.m.d h.m.w h.m.z h.v)
    else .outside h
  | .done,.singleton => .residual h (.done .singleton)
  | _,.positive => startTag h
  | _,.singleton => startTag {h with exit := .retained}
  | _,.bad => .outside h

private def finishWrite (m : Meta k) (extra : PackedHead) (v : F) (exit : WriteExit) : State C k :=
  match exit with
  | .done => .innerDone ⟨m,extra,v,exit⟩
  | _ => .advance ⟨m,extra,v,exit⟩ .carry

private def tailCarry (h : Carry k) : Carry k :=
  ⟨h.m,h.v.tags,⟨PublicSerialThirdAdmission.terminalPark h.v,
    h.v.keep.y,h.extra,h.v.block,h.v.count⟩,.done⟩

private def afterAdvance (h : Carry k) : State C k :=
  match h.exit with
  | .ordinary => .next (resume h)
  | .retained => .pack (tailCarry h) .issue
  | .done => .outside h

/-- One residual scan selects the next Euclid chain or the terminal retained
factor. An occupied multiplicity is not cleared or re-seeded. -/
def tick (live : Lanes) : State C k → State C k × List Bool
  | .first s =>
    match firstLegExit s with
    | some z => (z,[])
    | none => let q := PublicSerialUnitTail.tick live s; (.first q.1,q.2)
  | .prior s =>
    match priorInlet s with
    | some v => (v,[])
    | none => let q := PublicSerialThirdQuotients.tick live s; (.prior q.1,q.2)
  | .residual h (.done shape) => (finishResidual h shape,[])
  | .residual h q =>
    let x := shapeTick ⟨q,h.v.keep.nextC⟩
    (.residual (residualAt h x.1.lane) x.1.mode,x.2)
  | .seed h (.back .ready) => (enterTag h,[])
  | .seed h q =>
    let x := romTick ⟨q,pair h.m⟩
    (.seed (atPair h x.1.pair) x.1.phase,x.2)
  | .factor h (.done .positive) => (.pack h .issue,[])
  | .factor h (.done .singleton) => (finishWrite h.m h.extra h.v h.exit,[])
  | .factor h (.done .bad) => (.outside h,[])
  | .factor h q =>
    let x := shapeTick ⟨q,h.v.z⟩
    (.factor (factorAt h x.1.lane) x.1.mode,x.2)
  | .pack h .ready =>
    (.emit h.m h.extra (.seek h.v.keep h.v.z h.v.tags h.v.block h.v.count) h.exit,[])
  | .pack h .bad => (.outside h,[])
  | .pack h q =>
    let x := PublicSquarefreeMultiplicity.copyTick ⟨q,pair h.m,h.v.tags⟩
    (.pack (packAt h x.1.word x.1.dest) x.1.phase,x.2)
  | .emit m extra (.ready v) exit => (finishWrite m extra v exit,[])
  | .emit m extra s exit =>
    let q := PublicSquarefreeLayerTwoWire.tickMode m.pad s
    (.emit m extra q.1 exit,q.2)
  | s@(.innerComplete _) => (s,[])
  | s@(.innerDone h) =>
    match h.exit with
    | .done => (.residual h (.first false),[])
    | _ => (s,[])
  | .stride pad extra s =>
    let q := PublicSerialResidual.serialResidualTick live s
    (.stride pad extra q.1,q.2)
  | .advance h (.back .ready) => (afterAdvance h,[])
  | .advance h q =>
    let x := PublicSquarefreeMultiplicity.tick ⟨q,pair h.m⟩
    (.advance (atPair h x.1.word) x.1.phase,x.2)
  | .next s =>
    match nextInlet s with
    | some a => (a,[])
    | none => let q := PublicSerialNextLayer.tick live s; (.next q.1,q.2)
  | s@(.outside _) => (s,[])

/-- The only comparison update is its threshold coordinate, not the
clean ordinary work pair used later by the inner multiplicity. -/
theorem compared_pair {n : ℕ} (a : PublicHigherCutoffOrder.State C k) (b : PublicHigherCutoffOrder.State C k)
    (out : List Bool) (R : execute PublicHigherCutoffOrder.tick n a=(b,out))
    (p q : PublicHigherNormalizeRows.Row) (d w d' w' : UnaryIndexTape.State)
    (z z' : WiredSchoolbookState k (Fin 6)) (s t : PublicHigherCutoffOrder.Phase)
    (A : a=.comparing p d w z s) (B : b=.comparing q d' w' z' t) :
    z'.bank (thresholdWire 3)=z.bank (thresholdWire 3) := by
  subst a b
  induction n generalizing p d w z s with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq,PublicHigherCutoffOrder.State.comparing.injEq] at R
    rw [R.1.2.2.2.1]
  | succ n ih =>
    rw [execute.eq_2] at R
    let x := PublicHigherCutoffOrder.compareTick ⟨s,p.frame.modulus,z.bank (thresholdWire 2)⟩
    let z₀ : WiredSchoolbookState k (Fin 6) := {z with bank := Function.update z.bank (thresholdWire 2) x.1.limit}
    let p₀ : PublicHigherNormalizeRows.Row := {p with frame := {p.frame with modulus := x.1.word}}
    have H : PublicHigherCutoffOrder.tick (.comparing p d w z s : PublicHigherCutoffOrder.State C k) =
        (.comparing p₀ d w z₀ x.1.phase,x.2) := rfl
    rw [H] at R
    have X : x.2=[] := rfl
    simp only [X,List.nil_append] at R
    exact (ih p₀ d w z₀ x.1.phase R).trans (Function.update_of_ne (show thresholdWire 3 ≠ thresholdWire 2 by decide) x.1.limit z.bank)

/-- Blankness is obtained from the real cutoff multiplication followed by the
actual comparison on that board. It is not a new input lane or a clean-side premise. -/
theorem clean_from_cutoff {n : ℕ} (s z₀ z : WiredSchoolbookState k (Fin 6))
    (xs ys : List Bool) (mul : WiredSchoolbookReceipt thresholdWire s z₀ xs ys)
    (p q : PublicHigherNormalizeRows.Row) (d w : UnaryIndexTape.State) (flag : Bool)
    (cmp : execute PublicHigherCutoffOrder.tick n
      (.comparing p d w z₀ (.forward true) : PublicHigherCutoffOrder.State C k) =
      (.comparing q d w z (.rightBack flag .ready),[])) :
    WordBitView (z.bank (thresholdWire 3)) ⟨[],[]⟩ := by
  rw [compared_pair _ _ _ cmp p q d w d w z₀ z _ _ rfl rfl]
  exact mul.clean 0

private def shapeReady (q : ShapeMode) : Bool :=
  match q with | .done _ => true | _ => false

private theorem residual_paid (live : Lanes) (h : Carry k) (p : ℕ) (b : PublicEuclidRotation.Shape)
    (E : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p))
      ⟨.first false,h.v.keep.nextC⟩=(⟨.done b,h.v.keep.nextC⟩,[])) :
    ChargedSegment (tick (C := C) live) (.residual h (.first false)) (finishResidual h b)
      [] (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1) := by
  let done (x : PublicEuclidRotation.Scan) : State C k :=
    match x.mode with
    | .done b => finishResidual (residualAt h x.lane) b
    | _ => .outside (residualAt h x.lane)
  have H := PublicSquarefreeLayerFrame.relayCharged (step := tick live) shapeTick (fun x => shapeReady x.mode)
    (fun x => State.residual (C := C) (residualAt h x.lane) x.mode) done
    ?_ ?_ ?_ _ _ _ [] E rfl
  · simpa only [done,residualAt_same] using H
  · rintro ⟨q,b⟩ R
    cases q <;> first | (simp only [tick,residualAt_source,residualAt_twice]; done) | cases R
  · rintro ⟨q,b⟩ R
    cases q with
    | done a => cases a <;> rfl
    | _ => cases R
  · rintro ⟨q,b⟩ R
    cases q <;> first | rfl | cases R

/-- Pay the ordinary residual selector on the actual unit packet. Its
idle result is the same carry in the singleton residual mode, not the
distinct earlier-completion constructor. -/
theorem inner_done_singleton {p : ℕ} [Fact p.Prime] (live : Lanes) (h : Carry k)
    (exit : h.exit=.done) (Cword : h.v.keep.nextC=bank ([1] : List (ZMod p))) :
    ChargedSegment (tick (C := C) live) (.innerDone h) (.residual h (.done .singleton)) []
      (1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)) := by
  have E : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p))
      ⟨.first false,h.v.keep.nextC⟩=(⟨.done .singleton,h.v.keep.nextC⟩,[]) := by
    have can := PublicHigherDerivativeTrim.canonical_kept [] (1 : ZMod p) one_ne_zero
    simpa [Cword,PublicSquarefreeDisposition.useFirst] using
      (PublicSquarefreeLayerFrame.canonical_word_view ([1] : List (ZMod p)) can).1
  have H : ChargedSegment (tick (C := C) live) (.innerDone h) (.residual h (.first false)) [] 1 :=
    ⟨1,by decide,by simp [execute,tick,exit]⟩
  have J := residual_paid (C := C) live h p .singleton E
  simp only [finishResidual,exit] at J
  simpa only [List.nil_append] using H.join J


private theorem seed_paid (live : Lanes) (h : Carry k) (V : WordBitView (pair h.m) ⟨[],[]⟩) :
    ∃ b, WordBitView b ⟨[],tagBits 3⟩ ∧
      ChargedSegment (tick (C := C) live) (.seed h (.write 0))
        (enterTag (atPair h b)) [] (writeCost 3+1) := by
  obtain ⟨b,E,W⟩ := rom_exact 3 _ V
  refine ⟨b,W,?_⟩
  have T := PublicSquarefreeLayerFrame.relayCharged (step := tick live) romTick
    (fun x : PublicHigherCutoffScale.ROM 3 => match x.phase with | .back .ready => true | _ => false)
    (fun x => State.seed (C := C) (atPair h x.pair) x.phase)
    (fun x => enterTag (C := C) (atPair h x.pair))
    ?_ ?_ ?_ _ _ _ [] E rfl
  · simpa only [atPair_same] using T
  all_goals
    rintro ⟨q,p⟩ H
    cases q with
    | write i => first | (simp only [tick,atPair_pair,atPair_twice]; done) | cases H
    | back a => cases a <;> first | rfl | (simp only [tick,atPair_pair,atPair_twice]; done) | cases H

/-- The first entry uses the blank pair returned by cutoff; later entries
use the previous issued word, not a second ROM. -/
inductive TagInput (m : Meta k) (C tag : ℕ) : ℕ → Prop where
  | live (view : WordBitView (m.z.bank (thresholdWire 3)) ⟨[],tagBits tag⟩) : TagInput m C tag 0
  | first (isThree : tag=3) (blank : PublicHigherCutoffScale.TagPairBlank m.z) :
      TagInput m C tag (writeCost 3+1)

private theorem tag_ne (tag : ℕ) (positive : 0<tag) : tagBits tag≠[] := by
  intro E
  have H := PublicHigherCutoffScale.constantWord_value tag
  change represented id (tagBits tag)=tag at H
  rw [E] at H
  change 0=tag at H
  omega

private theorem tag_entry (live : Lanes) (h : Carry k) (tag n : ℕ) (positive : 0<tag) (I : TagInput h.m C tag n) :
    ∃ b, WordBitView b ⟨[],tagBits tag⟩ ∧
      ChargedSegment (tick (C := C) live) (startTag h)
        (enterTag (atPair h b)) [] n := by
  cases I with
  | live V =>
    have O : (pair h.m false).current=true := by
      change (h.m.z.bank (thresholdWire 3) false).current=true
      rw [V.current false]
      cases E : tagBits tag with
      | nil => exact (tag_ne tag positive E).elim
      | cons a b => rfl
    refine ⟨pair h.m,V,⟨0,Nat.le_refl _,?_⟩⟩
    simp only [execute.eq_1,startTag,O,ite_true,atPair_same]
  | first e blank =>
    subst tag
    have V : WordBitView (pair h.m) ⟨[],[]⟩ := blank
    simpa only [startTag,V.current false,wordBitRead,Bool.false_eq_true,ite_false] using
      seed_paid (C := C) live h V

open PublicSquarefreeBlockCodec.Counter in
private theorem succ_tagBits (tag : ℕ) (positive : 0<tag) :
    PublicSquarefreeBlockCodec.Counter.succBits (tagBits tag)=tagBits (tag+1) := by
  let ws := List.replicate tag ([] : List Bool)
  have last : ∀ (ws : List (List Bool)) (bits : List Bool),
      tally (ws++[[]]) bits = succBits (tally ws bits) := by
    intro ws bits
    induction ws generalizing bits with
    | nil => rfl
    | cons w ws ih =>
      change tally (ws++[[]]) (succBits bits)=succBits (tally ws (succBits bits))
      exact ih _
  have L : ws.length=tag := by simp [ws]
  have N : ws≠[] := by
    intro E
    rw [E,List.length_nil] at L
    omega
  have L' : (ws++[[]]).length=tag+1 := by simp [L]
  have N' : ws++[[]]≠[] := by simp
  have A := PublicSquarefreeBlockCodec.Counter.tally_bits ws N
  have B := PublicSquarefreeBlockCodec.Counter.tally_bits (ws++[[]]) N'
  rw [L] at A
  rw [L'] at B
  exact (congrArg PublicSquarefreeBlockCodec.Counter.succBits A).symm.trans
    ((last ws []).symm.trans B)

private theorem advance_paid (live : Lanes) (h : Carry k) (tag : ℕ) (ht : 0<tag)
    (V : WordBitView (pair h.m) ⟨[],tagBits tag⟩) :
    ∃ b, WordBitView b ⟨[],tagBits (tag+1)⟩ ∧
      ChargedSegment (tick (C := C) live) (.advance h .carry)
        (afterAdvance (atPair h b)) [] (PublicSquarefreeMultiplicity.carryCost (tagBits tag)+1) := by
  obtain ⟨b,E,W⟩ := PublicSquarefreeMultiplicity.increment_exact _ [] (tagBits tag) V
  rw [List.reverse_nil,List.nil_append,succ_tagBits tag ht] at W
  refine ⟨b,W,?_⟩
  have T := PublicSquarefreeLayerFrame.relayCharged (step := tick live) PublicSquarefreeMultiplicity.tick
    (fun x : PublicSquarefreeMultiplicity.State => match x.phase with | .back .ready => true | _ => false)
    (fun x => State.advance (C := C) (atPair h x.word) x.phase)
    (fun x => afterAdvance (C := C) (atPair h x.word))
    ?_ ?_ ?_ _ _ _ [] (by simpa only [List.length_nil,Nat.add_zero] using E) rfl
  · simpa only [atPair_same] using T
  all_goals
    rintro ⟨q,p⟩ H
    cases q with
    | carry => first | (simp only [tick,atPair_pair,atPair_twice]; done) | cases H
    | back a => cases a <;> first | rfl | (simp only [tick,atPair_pair,atPair_twice]; done) | cases H

private theorem oldReady_tick (live : Lanes) (m : Meta k) (earlier : PackedHead)
    (v : PublicSquarefreeGcd.Result) :
    let s : PublicSerialThirdQuotients.State C k :=
      .prior (.next (.gcd m.wire m.flag m.d m.w m.z m.pad earlier (.ready v)))
    PublicSerialThirdQuotients.tick live s=
      (if PublicSquarefreeFirstQuotients.preflight v then
        .quotient m.wire m.flag m.d m.w m.z m.pad earlier (PublicSquarefreeFirstQuotients.start v)
        else s,[]) := by
  let s : PublicSerialThirdQuotients.State C k :=
    .prior (.next (.gcd m.wire m.flag m.d m.w m.z m.pad earlier (.ready v)))
  let t : PublicSerialThirdQuotients.State C k :=
    .quotient m.wire m.flag m.d m.w m.z m.pad earlier (PublicSquarefreeFirstQuotients.start v)
  change (match (if PublicSquarefreeFirstQuotients.preflight v then some t else none) with
    | some q => (q,[])
    | none => (s,[])) = (if PublicSquarefreeFirstQuotients.preflight v then t else s,[])
  cases E : PublicSquarefreeFirstQuotients.preflight v <;> simp

private theorem oldSecondReady_tick (live : Lanes) (m : Meta k) (retired : PackedHead) (v : F) :
    let a : PublicSerialThirdAdmission.State C k :=
      .prior (.emit m.wire m.flag m.d m.w m.z m.pad retired (.ready v))
    let b : PublicSerialThirdAdmission.State C k :=
      .inspect (.first false) m.wire m.flag m.d m.w m.z m.pad retired v
    PublicSerialThirdQuotients.tick live (.prior a)=(.prior
      (if PublicSquarefreeGcd.virgin retired && v.tags.rest.isEmpty &&
        PublicSquarefreeLayerTwo.preflight v then b else a),[]) := by
  let a : PublicSerialThirdAdmission.State C k :=
    .prior (.emit m.wire m.flag m.d m.w m.z m.pad retired (.ready v))
  let b : PublicSerialThirdAdmission.State C k :=
    .inspect (.first false) m.wire m.flag m.d m.w m.z m.pad retired v
  let ready := PublicSquarefreeGcd.virgin retired && v.tags.rest.isEmpty && PublicSquarefreeLayerTwo.preflight v
  change (let u := match (if ready then some b else none) with
      | some t => (t, ([] : List Bool))
      | none => (a,[])
    (PublicSerialThirdQuotients.State.prior u.1,u.2)) =
      (.prior (if ready then b else a),[])
  cases E : ready <;> simp

private theorem regular_prior_idle (live : Lanes) (s : PublicSerialThirdQuotients.State C k)
    (h : (regularPriorInlet s).isSome=true) : PublicSerialThirdQuotients.tick live s=(s,[]) := by
  cases s with
  | quotient wire flag d w z pad earlier q =>
    cases q <;> first | rfl | simp [regularPriorInlet,secondUnitInlet,firstUnitInlet,inlet] at h
  | prior q =>
    cases q <;> try contradiction
    case prior q =>
      cases q <;> try contradiction
      rename_i wire flag d w z pad retired q
      cases q <;> try contradiction
      rename_i v
      cases E : PublicSquarefreeGcd.virgin retired with
      | true => simp [regularPriorInlet,secondUnitInlet,firstUnitInlet,inlet,E] at h
      | false =>
        simpa only [E,Bool.false_and,Bool.false_eq_true,ite_false] using
          oldSecondReady_tick (C := C) live ⟨wire,flag,d,w,z,pad⟩ retired v
    case next q =>
      cases q <;> try contradiction
      rename_i wire flag d w z pad earlier q
      cases q <;> try contradiction
      rename_i v
      cases E : PublicSquarefreeFirstQuotients.preflight v with
      | true => simp [regularPriorInlet,secondUnitInlet,firstUnitInlet,inlet,E] at h
      | false =>
        simpa only [E,Bool.false_eq_true,ite_false] using
          oldReady_tick (C := C) live ⟨wire,flag,d,w,z,pad⟩ earlier v

private theorem earlier_second_idle (live : Lanes) (s : PublicSerialSecondLayer.State C k)
    (h : (earlierEndInlet (.prior (.prior s))).isSome=true) :
    PublicSerialSecondLayer.tick live s=(s,[]) := by
  cases s <;> try contradiction
  rename_i a
  cases a <;> try contradiction
  rename_i a extra
  cases a <;> try contradiction
  case frame wire flag d w z fromUnit pad a =>
    cases fromUnit <;> try contradiction
    cases a <;> first | rfl | cases h
  case prior a =>
    cases a <;> try contradiction
    rename_i wire flag d w z pad a
    cases a <;> first | rfl | cases h

private theorem earlier_end_idle (live : Lanes) (s : PublicSerialThirdQuotients.State C k)
    (h : (earlierEndInlet s).isSome=true) : PublicSerialThirdQuotients.tick live s=(s,[]) := by
  cases s <;> try contradiction
  rename_i a
  cases a <;> try contradiction
  case finish wire flag d w z pad tags a => cases a <;> first | rfl | cases h
  case prior a =>
    have H := earlier_second_idle live a h
    cases a <;> try contradiction
    rename_i q
    change (PublicSerialThirdQuotients.State.prior
      (.prior (PublicSerialSecondLayer.tick live (.prior q)).1),
      (PublicSerialSecondLayer.tick live (.prior q)).2)=_
    rw [H]

private theorem prior_idle (live : Lanes) (s : PublicSerialThirdQuotients.State C k)
    (h : (priorInlet s).isSome=true) : PublicSerialThirdQuotients.tick live s=(s,[]) := by
  cases E : earlierEndInlet s with
  | some z => exact earlier_end_idle live s (by simp only [E,Option.isSome_some])
  | none => exact regular_prior_idle live s (by simpa only [priorInlet,E] using h)

/-- The three earlier terminal payloads are distinct physical ready states.
A completed block has no residual work; an actual first UNIT retains C. -/
inductive EarlierEnd : PublicSerialThirdQuotients.State C k → State C k → Prop where
  | initialUnit (m : Meta k) (v : F) (extra : PackedHead) :
    EarlierEnd (.prior (.prior (.prior (.prior (.prior
      (.unitBlock m.wire m.flag m.d m.w m.z m.pad (.ready v))) extra))))
      (.innerComplete ⟨m,extra,v,.done⟩)
  | firstUnit (m : Meta k) (v : F) (extra : PackedHead) (guard : PublicSerialResidual.retiredGuard v=true) :
    EarlierEnd (.prior (.prior (.prior (.prior
      (.frame m.wire m.flag m.d m.w m.z true m.pad (.ready v)) extra))))
      (.innerDone ⟨m,extra,v,.done⟩)
  | secondExhausted (m : Meta k) (v : F) (oldTags : PackedHead) :
    EarlierEnd (.prior (.finish m.wire m.flag m.d m.w m.z m.pad oldTags (.ready v)))
      (.innerComplete ⟨m,oldTags,v,.done⟩)

private theorem before_prior_inlet (live : Lanes) (s z : PublicSerialThirdQuotients.State C k)
    (out : List Bool) (t : ℕ) (H : ChargedSegment (PublicSerialThirdQuotients.tick live) s z out t) :
    ChargedSegment (tick live) (.prior s) (.prior z) out t := by
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (priorInlet s).isSome) (PublicSerialThirdQuotients.tick live) (tick live)
    State.prior (prior_idle live) (fun s hs => by cases D : priorInlet s with
      | none => simp [tick,D]
      | some v => simp [D] at hs) n s z out N
  exact ⟨j,hj.trans hn,J⟩

/-- All earlier idle writers use the same charged handoff. The already
written frame and parked lane are transferred without reading either. -/
theorem finish_earlier (live : Lanes) (s z : PublicSerialThirdQuotients.State C k)
    (u : State C k) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialThirdQuotients.tick live) s z out t)
    (E : EarlierEnd z u) :
    ChargedSegment (tick live) (.prior s) u out (t+1) := by
  have gate : tick live (.prior z)=(u,[]) := by
    cases E with
    | initialUnit m v extra => rfl
    | firstUnit m v extra guard => simp [tick,priorInlet,earlierEndInlet,guard]
    | secondExhausted m v oldTags => rfl
  simpa only [List.append_nil] using (before_prior_inlet live s z out t H).join
    (show ChargedSegment (tick live) (.prior z) u [] 1 from ⟨1,by decide,by simp [execute,gate]⟩)

private theorem first_leg_stop (live : Lanes) (s : PublicSerialUnitTail.State C k)
    (h : (firstLegExit s).isSome=true) :
    PublicSerialUnitTail.tick live s=(s,[]) ∨ ∃ q, s=.next q := by
  cases s <;> try contradiction
  case next q => exact Or.inr ⟨q,rfl⟩
  case append wire flag d w z pad f extra =>
    cases f <;> first | exact Or.inl rfl | cases h
  case prior a extra =>
    cases a <;> try contradiction
    case frame wire flag d w z fromUnit pad f =>
      cases fromUnit <;> try contradiction
      cases f <;> first | exact Or.inl rfl | cases h
    case prior a =>
      cases a <;> try contradiction
      rename_i wire flag d w z pad f
      cases f <;> first | exact Or.inl rfl | cases h

private theorem unit_tail_stays_next (live : Lanes) (s : PublicSerialNextLayer.State C k) (t : ℕ) :
    (execute (PublicSerialUnitTail.tick live) t (.next s)).1=
      .next ((execute (PublicSerialNextLayer.tick live) t s).1) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,PublicSerialUnitTail.tick,ih]

/-- An exhausted UnitTail trace cannot pass the active positive handoff:
the old .next constructor stays .next. Other earlier accepted cuts idle. -/
private theorem before_first_terminal (live : Lanes) (s z : PublicSerialUnitTail.State C k)
    (out : List Bool) (t : ℕ) (Z : ∀ q, z≠.next q)
    (H : execute (PublicSerialUnitTail.tick live) t s=(z,out)) :
    ∃ n ≤ t, execute (tick live) n (.first s)=(.first z,out) := by
  induction t generalizing s out with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩
    exact ⟨0,le_rfl,rfl⟩
  | succ t ih =>
    cases E : firstLegExit s with
    | none =>
      let a := PublicSerialUnitTail.tick live s
      let f := execute (PublicSerialUnitTail.tick live) t a.1
      have K : (f.1,a.2++f.2)=(z,out) := H
      obtain ⟨A,B⟩ := Prod.mk.inj K
      obtain ⟨n,hn,N⟩ := ih a.1 f.2 (Prod.ext A rfl)
      refine ⟨n+1,by omega,?_⟩
      simp only [execute.eq_2,tick,E]
      change ((execute (tick live) n (.first a.1)).1,
        a.2++(execute (tick live) n (.first a.1)).2)=(.first z,out)
      rw [N,B]
    | some u =>
      rcases first_leg_stop live s (by simp only [E,Option.isSome_some]) with idle | ⟨q,rfl⟩
      · have I (n : ℕ) : execute (PublicSerialUnitTail.tick live) n s=(s,[]) := by
          induction n with
          | zero => rfl
          | succ n ih => simp only [execute.eq_2,idle,ih,List.nil_append]
        rw [I] at H
        rcases Prod.mk.inj H with ⟨rfl,rfl⟩
        exact ⟨0,Nat.zero_le _,rfl⟩
      · exact (Z _ ((congrArg Prod.fst H).symm.trans (unit_tail_stays_next live q (t+1)))).elim

/-- The actual terminal UnitTail append is already paid. Only its final
parked frame is selected; no second writer or residual bank is created. -/
theorem finish_first_exhausted (live : Lanes) (m : Meta k) (s : PublicSerialIngress.FramedState C k)
    (extra : PackedHead) (v : F) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialUnitTail.tick live) (.prior s extra)
      (.append m.wire m.flag m.d m.w m.z m.pad (.ready v) extra) out t) :
    ChargedSegment (tick (C := C) live) (firstStart s extra)
      (.innerComplete ⟨m,extra,v,.done⟩) out (t+1) := by
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := before_first_terminal live _ _ out n (by intro q h; cases h) N
  have P : ChargedSegment (tick (C := C) live) (firstStart s extra)
      (.first (.append m.wire m.flag m.d m.w m.z m.pad (.ready v) extra)) out t :=
    ⟨j,hj.trans hn,J⟩
  simpa only [List.append_nil] using P.join
    (show ChargedSegment (tick (C := C) live) _ (.innerComplete ⟨m,extra,v,.done⟩) [] 1
      from ⟨1,by decide,rfl⟩)

/-- The same UnitTail scan on a positive retained C′ transfers its actual
active NextLayer inlet once. Nothing invokes an old first-layer solve. -/
theorem first_positive_to_next {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (v : F) (extra : PackedHead) (cs : List (ZMod p)) (cp : cs≠[])
    (Cs : v.keep.nextC=bank (cs++[1])) (Y : v.keep.y.past=[])
    (B : v.block.past=[]) (count : v.count=⟨[],[]⟩) :
    let fr : PublicSerialIngress.FramedState C k := .frame m.wire m.flag m.d m.w m.z false m.pad (.ready v)
    ChargedSegment (tick live) (firstStart fr extra) (nextLayerEntry (.prior fr extra))
      [] (1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+1) := by
  dsimp only
  let fr : PublicSerialIngress.FramedState C k := .frame m.wire m.flag m.d m.w m.z false m.pad (.ready v)
  let ins : PublicSerialUnitTail.State C k := .inspect (.first false) m.wire m.flag m.d m.w m.z m.pad v extra
  let accept := v.keep.nextC.past.isEmpty && v.keep.y.past.isEmpty && v.block.past.isEmpty &&
    v.count.past.isEmpty && v.count.rest.isEmpty
  have acc : accept=true := by simp [accept,Cs,Y,B,count,bank]
  have gate : ChargedSegment (tick live) (firstStart fr extra) (.first ins) [] 1 := by
    refine ⟨1,by decide,?_⟩
    simp only [execute.eq_2,execute.eq_1,List.append_nil]
    change (let q := match (if accept then some ins else none) with
      | some a => (a,([] : List Bool))
      | none => let b := PublicSerialIngress.serialFramedTick live fr; (.prior b.1 extra,b.2)
      (State.first q.1,q.2)) = (.first ins,[])
    simp only [acc,ite_true]
  let a : PublicEuclidRotation.Scan := ⟨.first false,v.keep.nextC⟩
  let b : PublicEuclidRotation.Scan := ⟨.done .positive,v.keep.nextC⟩
  let put (q : PackedHead) : F := {v with keep := {v.keep with nextC := q}}
  have same : put v.keep.nextC=v := by cases v with | mk h z t block c => cases h; rfl
  let scan (s : PublicEuclidRotation.Scan) : State C k :=
    .first (.inspect s.mode m.wire m.flag m.d m.w m.z m.pad (put s.lane) extra)
  have E : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)) a=(b,[]) := by
    have H := (PublicSquarefreeLayerFrame.canonical_word_view (cs++[1])
      (PublicHigherDerivativeTrim.canonical_kept cs (1 : ZMod p) one_ne_zero)).1
    cases cs with
    | nil => exact (cp rfl).elim
    | cons x xs => simpa [a,b,Cs,PublicSquarefreeDisposition.useFirst] using H
  have scanRun := PublicSquarefreeLayerFrame.relayCharged (step := tick live)
    shapeTick (fun s => shapeReady s.mode) scan (fun s => (tick live (scan s)).1)
    ?_ ?_ ?_ _ a b [] E rfl
  · have A₀ : scan a=.first ins := by simp only [scan,a,ins,same]
    have L : (tick live (scan b)).1=.first (.next (.prior fr extra)) := by
      change (.first (.next (.prior (.frame m.wire m.flag m.d m.w m.z false m.pad
        (.ready (put v.keep.nextC))) extra)) : State C k)=_
      rw [same]
    have S : ChargedSegment (tick live) (.first ins) (.first (.next (.prior fr extra))) []
        (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1) := by
      simpa only [A₀,L] using scanRun
    have go : ChargedSegment (tick live) (.first (.next (.prior fr extra))) (nextLayerEntry (.prior fr extra)) [] 1 :=
      ⟨1,by decide,rfl⟩
    exact (gate.join S).join go
  all_goals
    rintro ⟨mode,lane⟩ h
    cases mode <;> first | rfl | cases h

private theorem on_first_frames (live : Lanes) (extra : PackedHead)
    (s z : PublicSerialIngress.FramedState C k) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialIngress.serialFramedTick live) s z out t) :
    ChargedSegment (tick live) (firstStart s extra) (firstStart z extra) out t := by
  let ready : PublicSerialIngress.FramedState C k → Bool := fun q =>
    match q with
    | .frame _ _ _ _ _ _ _ (.ready _) => true
    | .prior (.unitBlock _ _ _ _ _ _ (.ready _)) => true
    | _ => false
  have idle (q : PublicSerialIngress.FramedState C k) (h : ready q=true) :
      PublicSerialIngress.serialFramedTick live q=(q,[]) := by
    cases q with
    | prior a =>
      cases a with
      | unitBlock wire flag d w z pad f => cases f <;> first | rfl | cases h
      | _ => cases h
    | frame wire flag d w z unit pad f => cases f <;> first | rfl | cases h
    | unitWipe => cases h
  have go (q : PublicSerialIngress.FramedState C k) (h : ready q=false) :
      tick live (firstStart q extra) =
        (firstStart ((PublicSerialIngress.serialFramedTick live q).1) extra,
          (PublicSerialIngress.serialFramedTick live q).2) := by
    cases q with
    | prior a =>
      cases a with
      | unitBlock wire flag d w z pad f => cases f <;> first | rfl | cases h
      | _ => rfl
    | frame wire flag d w z unit pad f =>
      cases f <;> first | (cases unit <;> rfl) | cases h
    | unitWipe => rfl
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch ready
    (PublicSerialIngress.serialFramedTick live) (tick live) (fun q => firstStart q extra)
    idle go n s z out N
  exact ⟨j,hj.trans hn,J⟩

private theorem on_first_next_layer (live : Lanes) (s z : PublicSerialNextLayer.State C k)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialNextLayer.tick live) s z out t) :
    ChargedSegment (tick live) (nextLayerEntry s) (nextLayerEntry z) out t := by
  let ready : PublicSerialNextLayer.State C k → Bool := fun q =>
    match q with
    | .prior (.frame _ _ _ _ _ true _ (.ready _)) _ => true
    | .prior (.prior (.unitBlock _ _ _ _ _ _ (.ready _))) _ => true
    | .gcd _ _ _ _ _ _ _ (.ready _) => true
    | _ => false
  have idle (q : PublicSerialNextLayer.State C k) (h : ready q=true) :
      PublicSerialNextLayer.tick live q=(q,[]) := by
    cases q with
    | prior a extra =>
      cases a with
      | prior b =>
        cases b with
        | unitBlock wire flag d w z pad f => cases f <;> first | rfl | cases h
        | _ => cases h
      | frame wire flag d w z unit pad f => cases unit <;> cases f <;> first | rfl | cases h
      | _ => cases h
    | gcd wire flag d w z pad earlier f => cases f <;> first | rfl | cases h
    | _ => cases h
  have go (q : PublicSerialNextLayer.State C k) (h : ready q=false) :
      tick live (nextLayerEntry q) =
        (nextLayerEntry ((PublicSerialNextLayer.tick live q).1),
          (PublicSerialNextLayer.tick live q).2) := by
    cases q with
    | prior a extra =>
      cases a with
      | prior b => cases b <;> first | rfl | (rename_i f; cases f <;> first | rfl | cases h)
      | frame wire flag d w z unit pad f => cases unit <;> cases f <;> first | rfl | cases h
      | _ => rfl
    | gcd wire flag d w z pad earlier f => cases f <;> first | rfl | cases h
    | _ => rfl
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch ready (PublicSerialNextLayer.tick live)
    (tick live) nextLayerEntry idle go n s z out N
  exact ⟨j,hj.trans hn,J⟩

/-- The issued initial inner admission uses the shared first controller. Its
two terminal arms preserve the actual output, and its positive continuation
exports the very same local admission receipt used by the second layer. -/
theorem mounted_first_admission_with_spare {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialIngress.FirstBlockState C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G) (wp : a.ws≠[])
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialIngress.serialFirstBlockTick live) s
      (.inner wire flag d w z (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩)) out t) :
    let m : Meta k := ⟨wire,flag,d,w,z,decide (p=2)⟩
    let extra : PackedHead := ⟨[],[]⟩
    let start := firstStart (C := C) (.prior s) extra
    let Y := normalize (EuclideanDomain.gcd W G)
    let blocks := PublicSquarefreeLayerFrame.semanticBlocks (W /ₘ Y)
    (∃ (v : F) (cap : ℕ), Y=1 ∧
      ChargedSegment (tick live) start (.innerDone ⟨m,extra,v,.done⟩) out cap ∧
      v.keep.y=bank ([1] : List (ZMod p)) ∧ v.keep.nextC=bank (a.cs++[1]) ∧
      v.block=⟨[],factorFrame (W,1)⟩ ∧ RetirementWords v ∧
      (∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ),
        v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j) ∧
      PublicEuclidChain.UnitRetiredFits p G.natDegree v.keep.spare v.keep.b) ∨
    (∃ (v : F) (ev : List Bool) (cap : ℕ), Y≠1 ∧ G /ₘ Y=1 ∧
      ChargedSegment (tick live) start (.innerComplete ⟨m,extra,v,.done⟩) (out++ev) cap ∧
      v.keep.nextC=bank ([1] : List (ZMod p)) ∧
      v.block=⟨[],blocks.flatMap factorFrame++factorFrame (Y,2)⟩ ∧ v.count=⟨[],[]⟩ ∧
      ∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ),
        v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j) ∨
    (∃ (v : F) (ev : List Bool) (ys cs : List (ZMod p))
       (a₂ : PublicSquarefreeGcd.InnerAdmission p
          (PublicSerialNextLayer.startGcd ⟨.done,[],[]⟩ (PublicSquarefreeLayerTwo.hold v) extra extra)
          (ofDense (ys++[1])) (ofDense (cs++[1]))) (cap : ℕ),
      let fr : PublicSerialIngress.FramedState C k := .frame wire flag d w z false m.pad (.ready v)
      let n : PublicSerialNextLayer.State C k := .gcd wire flag d w z m.pad v.block
        (.run (.prior a₂.chain) ⟨bank (a₂.ws++[1]),bank (a₂.cs++[1])⟩)
      ys≠[] ∧ cs≠[] ∧ a₂.ws=ys ∧ a₂.cs=cs ∧ a₂.ports=a.ports ∧
      ofDense (ys++[1])=Y ∧ ofDense (cs++[1])=G /ₘ Y ∧
      v.block=⟨[],blocks.flatMap factorFrame⟩ ∧
      ChargedSegment (PublicSerialNextLayer.tick live) (.prior fr extra) n a₂.events
        (PublicSquarefreeLayerTwo.prepBudget v+a₂.cost) ∧
      ChargedSegment (tick live) start (nextLayerEntry n) ((out++ev)++a₂.events)
        (cap+(PublicSquarefreeLayerTwo.prepBudget v+a₂.cost))) := by
  dsimp only
  let m : Meta k := ⟨wire,flag,d,w,z,decide (p=2)⟩
  let extra : PackedHead := ⟨[],[]⟩
  let Y := normalize (EuclideanDomain.gcd W G)
  have Yd : normalize (EuclideanDomain.gcd (ofDense (a.ws++[1])) (ofDense (a.cs++[1])))=Y := by
    rw [a.w_eq,a.c_eq]
  have same := a.gcd_eq.trans Yd.symm
  by_cases unit : Y=1
  · obtain ⟨v,R,_,_,V,Cword,_,B,_,_,_,count,tag,row,spare⟩ :=
      PublicSerialIngress.serial_unit_inner_layer_with_spare live s wire flag d w z a.ports a.ws a.cs wp
        a.receipt same (Yd.trans unit) out t H
    let fr : PublicSerialIngress.FramedState C k := .frame wire flag d w z true m.pad (.ready v)
    have ready := on_first_frames live extra (.prior s) fr out _ R
    have guard : PublicSerialResidual.retiredGuard v=true := by
      have ne : paddedCoefficients ([1] : List (ZMod p)) ≠ [] := by
        intro E
        have L := PublicRemainderFinite.paddedSpan ([1] : List (ZMod p))
        simp [E] at L
      simp [PublicSerialResidual.retiredGuard,V,Cword,bank,ne]
    have gate : ChargedSegment (tick (C := C) live) (firstStart fr extra)
        (.innerDone ⟨m,extra,v,.done⟩) [] 1 :=
      ⟨1,by decide,by simp [execute,tick,firstStart,firstLegExit,fr,m,guard]⟩
    rw [a.w_eq] at B
    exact Or.inl ⟨v,_,unit,by simpa only [List.append_nil] using ready.join gate,V,Cword,B,⟨count,Or.inl tag⟩,
      row,spare.mono a.divisorDegree_le_cDegree⟩
  have noUnit : normalize (EuclideanDomain.gcd (ofDense (a.ws++[1])) (ofDense (a.cs++[1])))≠1 :=
    fun h => unit (Yd.symm.trans h)
  obtain ⟨r,v,ys,zs,retired,e,inv,ev,S,run,Hyr,Hcr,_,B,_,last,row,one,V,Spare,Count,Z,tags⟩ :=
    PublicSerialIngress.serial_nonunit_first_layer live s wire flag d w z a.ports a.ws a.cs
      a.receipt a.auth same noUnit out t H
  rw [a.w_eq,a.c_eq] at B
  have Yeq : ofDense (ys++[1])=Y := by
    obtain ⟨rs,can,word,h⟩ := run.y
    have read := readPadded_padded rs can
    change readPadded (bank rs).rest = _ at read
    rw [← word,Hyr.symm.trans V] at read
    have read' := readPadded_padded (ys++[1])
      (PublicHigherDerivativeTrim.canonical_kept ys (1 : ZMod p) one_ne_zero)
    change readPadded (paddedCoefficients (ys++[1]))=some _ at read
    rw [read'] at read
    exact (congrArg Prod.snd (Option.some.inj read)).trans (h.trans Yd)
  have WM : (ofDense (a.ws++[1])).Monic := PublicSquarefreeDivision.monic_dense _
  have GM : (ofDense (a.cs++[1])).Monic := PublicSquarefreeDivision.monic_dense _
  have monoOne : ofDense ([1] : List (ZMod p))=1 := by
    ext j
    cases j <;> simp [ofDense,coeff_one]
  have wp' : ofDense (a.ws++[1])≠1 := by
    intro E
    have D := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept a.ws (1 : ZMod p) one_ne_zero)
    rw [E,natDegree_one,List.length_append,List.length_singleton] at D
    exact wp (List.length_eq_zero_iff.mp (by omega))
  obtain ⟨_,_,CM,_,_,_,_⟩ := squarefreeFiltrationStep _ _ WM GM wp'
  obtain ⟨rows,canonical,word,poly⟩ := run.nextC
  obtain ⟨cs,hcs⟩ := PublicSquarefreeGcd.leading_one_words rows (poly.symm ▸ CM) (ofDense_degree rows canonical)
  have Cs : v.keep.nextC=bank (cs++[1]) := Hcr.trans (by rwa [hcs] at word)
  have Ceq : ofDense (cs++[1])=G /ₘ Y := by rwa [hcs,Yd,a.c_eq] at poly
  have rew := congrArg PackedHead.past B
  let fr : PublicSerialIngress.FramedState C k := .frame wire flag d w z false m.pad (.ready v)
  have front := on_first_frames live extra (.prior s) fr _ _ S
  have I : ChargedSegment (PublicSerialIngress.serialFramedTick live) fr fr [] 0 :=
    ⟨0,by decide,rfl⟩
  by_cases cp : cs=[]
  · have cOne : v.keep.nextC=bank ([1] : List (ZMod p)) := by simpa [cp] using Cs
    obtain ⟨v',R,K,_,Block,vCount⟩ := PublicSerialUnitTail.serial_unit_next_tail live fr wire flag d w z m.pad
      (PublicSerialIngress.squarefree_output_width p) v ys V cOne tags rew Count extra [] 0 I
    have tail := finish_first_exhausted live m fr extra v' [] _ R
    have Cv : v'.keep.nextC=bank ([1] : List (ZMod p)) := by
      simpa only [K,PublicSerialUnitTail.terminalPark] using cOne
    rw [show v.block.rest=(PublicSquarefreeLayerFrame.semanticBlocks (W /ₘ Y)).flatMap factorFrame
          from congrArg PackedHead.rest B,Yeq] at Block
    exact Or.inr (Or.inl ⟨v',ev,_,unit,by simpa [cp,monoOne] using Ceq.symm,
      by simpa only [List.append_nil] using front.join tail,Cv,Block,vCount,
      ⟨last.layout,last.pos,by simpa only [K,PublicSerialUnitTail.terminalPark] using row⟩⟩)
  have yp : ys≠[] := by
    rintro rfl
    exact unit (Yeq.symm.trans monoOne)
  have pre : PublicSquarefreeLayerTwo.preflight v=true := by
    simp [PublicSquarefreeLayerTwo.preflight,PublicSquarefreeGcd.virgin,
      Spare,Count,Z,V,Cs,one,bank,PublicQuotientComplete.oneWord]
  have first := first_positive_to_next (C := C) live m v extra cs cp Cs (by simp [V,bank]) rew Count
  obtain ⟨a₂,aO,aY,aC,A,_⟩ := PublicSerialNextLayer.serial_next_gcd live fr wire flag d w z m.pad
    v a.ports last.layout last.pos ys cs yp cp row one V Cs pre tags a.auth [] 0 I
  let n (xs ys : List (ZMod p)) : PublicSerialNextLayer.State C k := .gcd wire flag d w z m.pad v.block
    (.run (.prior a₂.chain) ⟨bank (xs++[1]),bank (ys++[1])⟩)
  have ports : n ys cs=n a₂.ws a₂.cs := by rw [aY,aC]
  have localNext : ChargedSegment (PublicSerialNextLayer.tick live) (.prior fr extra)
      (n a₂.ws a₂.cs) a₂.events (PublicSquarefreeLayerTwo.prepBudget v+a₂.cost) := by
    rw [← ports]
    simpa only [Nat.zero_add,List.nil_append] using A
  have frontNext := front.join first
  exact Or.inr (Or.inr ⟨v,ev,ys,cs,a₂,_,yp,cp,aY,aC,aO,Yeq,Ceq,B,localNext,
    by simpa only [List.append_nil] using frontNext.join (on_first_next_layer live _ _ _ _ localNext)⟩)

/-- The same execution, forgetting the retired-divisor extent. -/
theorem mounted_first_admission {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialIngress.FirstBlockState C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G) (wp : a.ws≠[])
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialIngress.serialFirstBlockTick live) s
      (.inner wire flag d w z (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩)) out t) :
    let m : Meta k := ⟨wire,flag,d,w,z,decide (p=2)⟩
    let extra : PackedHead := ⟨[],[]⟩
    let start := firstStart (C := C) (.prior s) extra
    let Y := normalize (EuclideanDomain.gcd W G)
    let blocks := PublicSquarefreeLayerFrame.semanticBlocks (W /ₘ Y)
    (∃ (v : F) (cap : ℕ), Y=1 ∧
      ChargedSegment (tick live) start (.innerDone ⟨m,extra,v,.done⟩) out cap ∧
      v.keep.y=bank ([1] : List (ZMod p)) ∧ v.keep.nextC=bank (a.cs++[1]) ∧
      v.block=⟨[],factorFrame (W,1)⟩ ∧ RetirementWords v ∧
      ∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ),
        v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j) ∨
    (∃ (v : F) (ev : List Bool) (cap : ℕ), Y≠1 ∧ G /ₘ Y=1 ∧
      ChargedSegment (tick live) start (.innerComplete ⟨m,extra,v,.done⟩) (out++ev) cap ∧
      v.keep.nextC=bank ([1] : List (ZMod p)) ∧
      v.block=⟨[],blocks.flatMap factorFrame++factorFrame (Y,2)⟩ ∧ v.count=⟨[],[]⟩ ∧
      ∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ),
        v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j) ∨
    (∃ (v : F) (ev : List Bool) (ys cs : List (ZMod p))
       (a₂ : PublicSquarefreeGcd.InnerAdmission p
          (PublicSerialNextLayer.startGcd ⟨.done,[],[]⟩ (PublicSquarefreeLayerTwo.hold v) extra extra)
          (ofDense (ys++[1])) (ofDense (cs++[1]))) (cap : ℕ),
      let fr : PublicSerialIngress.FramedState C k := .frame wire flag d w z false m.pad (.ready v)
      let n : PublicSerialNextLayer.State C k := .gcd wire flag d w z m.pad v.block
        (.run (.prior a₂.chain) ⟨bank (a₂.ws++[1]),bank (a₂.cs++[1])⟩)
      ys≠[] ∧ cs≠[] ∧ a₂.ws=ys ∧ a₂.cs=cs ∧ a₂.ports=a.ports ∧
      ofDense (ys++[1])=Y ∧ ofDense (cs++[1])=G /ₘ Y ∧
      v.block=⟨[],blocks.flatMap factorFrame⟩ ∧
      ChargedSegment (PublicSerialNextLayer.tick live) (.prior fr extra) n a₂.events
        (PublicSquarefreeLayerTwo.prepBudget v+a₂.cost) ∧
      ChargedSegment (tick live) start (nextLayerEntry n) ((out++ev)++a₂.events)
        (cap+(PublicSquarefreeLayerTwo.prepBudget v+a₂.cost))) := by
  rcases mounted_first_admission_with_spare live s wire flag d w z a wp out t H with
    ⟨v,cap,unit,T,Y,Cword,block,words,layout,_⟩ | others
  · exact Or.inl ⟨v,cap,unit,T,Y,Cword,block,words,layout⟩
  · exact Or.inr others

private def makeCarry (m : Meta k) (earlier : PackedHead)
    (r : PublicSquarefreeFirstQuotients.Result) : Carry k :=
  ⟨m,r.out.work.target,
    ⟨PublicSquarefreeLayerFrame.parked r,r.z,r.out.x,earlier,r.out.work.coefficient⟩,.ordinary⟩

private theorem from_prior (live : Lanes) (s : PublicSerialThirdQuotients.State C k)
    (m : Meta k) (earlier : PackedHead) (r : PublicSquarefreeFirstQuotients.Result)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialThirdQuotients.tick live) s
      (.quotient m.wire m.flag m.d m.w m.z m.pad earlier (.ready r)) out t) :
    ChargedSegment (tick live) (.prior s)
      (.residual (makeCarry m earlier r) (.first false)) out (t+1) := by
  let stop : PublicSerialThirdQuotients.State C k :=
    .quotient m.wire m.flag m.d m.w m.z m.pad earlier (.ready r)
  have F := before_prior_inlet live s stop out t H
  have G : ChargedSegment (tick live) (.prior stop) (.residual (makeCarry m earlier r) (.first false)) [] 1 :=
    ⟨1,by decide,by cases m; rfl⟩
  simpa only [List.append_nil] using F.join G

@[simp] private theorem factorAt_same (h : Carry k) : factorAt h h.v.z = h := by
  cases h with | mk m a v e => cases v; rfl
@[simp] private theorem factorAt_twice (h : Carry k) (p q : PackedHead) :
    factorAt (factorAt h p) q = factorAt h q := rfl
@[simp] private theorem factorAt_source (h : Carry k) (p : PackedHead) :
    (factorAt h p).v.z = p := rfl

private def finishFactor (h : Carry k) (x : PublicEuclidRotation.Scan) : State C k :=
  match x.mode with
  | .done .singleton => finishWrite h.m h.extra (factorAt h x.lane).v h.exit
  | .done .positive => .pack (factorAt h x.lane) .issue
  | _ => .outside (factorAt h x.lane)

private theorem factor_paid (live : Lanes) (h : Carry k) (p : ℕ) (b : PublicEuclidRotation.Shape)
    (E : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p))
      ⟨.first false,h.v.z⟩=(⟨.done b,h.v.z⟩,[])) :
    ChargedSegment (tick (C := C) live) (.factor h (.first false))
      (finishFactor h ⟨.done b,h.v.z⟩) [] (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1) := by
  have T := PublicSquarefreeLayerFrame.relayCharged (step := tick live) shapeTick
    (fun x => shapeReady x.mode) (fun x => State.factor (C := C) (factorAt h x.lane) x.mode)
    (finishFactor h) ?_ ?_ ?_ _ _ _ [] E rfl
  · simpa only [factorAt_same] using T
  · rintro ⟨q,b⟩ R
    cases q <;> first | (simp only [tick,factorAt_source,factorAt_twice]; done) | cases R
  · rintro ⟨q,b⟩ R
    cases q with
    | done a => cases a <;> rfl
    | _ => cases R
  · rintro ⟨q,b⟩ R
    cases q <;> first | rfl | cases R

private def packReady (x : PublicSquarefreeMultiplicity.Copy) : Bool :=
  match x.phase with | .ready | .bad => true | _ => false

private def afterPack (h : Carry k) (x : PublicSquarefreeMultiplicity.Copy) : State C k :=
  let v := packAt h x.word x.dest
  match x.phase with
  | .ready => .emit v.m v.extra (.seek v.v.keep v.v.z v.v.tags v.v.block v.v.count) v.exit
  | _ => .outside v

private theorem pack_paid (live : Lanes) (h : Carry k) (tag : ℕ) (positive : 0<tag) (bt : h.v.tags=⟨[],[]⟩)
    (V : WordBitView (pair h.m) ⟨[],tagBits tag⟩) :
    ∃ b, WordBitView b ⟨[],tagBits tag⟩ ∧
      ChargedSegment (tick (C := C) live) (.pack h .issue)
        (.emit (install h.m b) h.extra (.seek h.v.keep h.v.z ⟨[],natFrame tag⟩ h.v.block h.v.count) h.exit)
        [] (PublicSquarefreeMultiplicity.copyCost (tagBits tag).length+1) := by
  have B := tag_ne tag positive
  obtain ⟨b,hb,j,hj,J⟩ := PublicSquarefreeMultiplicity.copy_exact _ _ B V
  have S : packAt h (pair h.m) ⟨[],[]⟩ = h := by rw [← bt,packAt_same]
  refine ⟨b,hb,?_⟩
  have T := PublicSquarefreeLayerFrame.relayCharged (step := tick live)
    PublicSquarefreeMultiplicity.copyTick packReady
    (fun x => State.pack (C := C) (packAt h x.word x.dest) x.phase) (afterPack h)
    ?_ ?_ ?_ j _ _ [] J rfl
  · obtain ⟨q,hq,Q⟩ := T
    change execute (tick live) q (.pack (packAt h (pair h.m) ⟨[],[]⟩) .issue)=_ at Q
    rw [S] at Q
    exact ⟨q,by omega,by simpa only [afterPack,packAt,atPair,show packet (tagBits tag)=natFrame tag from rfl] using Q⟩
  · rintro ⟨ph,p,t⟩ H
    cases ph with
    | backSource a => cases a <;> simp only [tick,packAt_pair,packAt_tags,packAt_twice]
    | ready | bad => cases H
    | _ => simp only [tick,packAt_pair,packAt_tags,packAt_twice]
  · rintro ⟨ph,p,t⟩ H
    cases ph <;> first | rfl | cases H
  · rintro ⟨ph,p,t⟩ H
    cases ph <;> first | rfl | cases H

private def emitReady (x : PublicSquarefreeLayerTwoWire.State) : Bool :=
  match x with | .ready _ => true | _ => false

private theorem through_emitter (live : Lanes) (m : Meta k) (extra : PackedHead) (exit : WriteExit)
    (s : PublicSquarefreeLayerTwoWire.State) (r : F) (n : ℕ)
    (H : ChargedSegment (PublicSquarefreeLayerTwoWire.tickMode m.pad) s (.ready r) [] n) :
    ChargedSegment (tick (C := C) live) (.emit m extra s exit)
      (finishWrite m extra r exit) [] (n+1) := by
  obtain ⟨j,hj,J⟩ := H
  have T := PublicSquarefreeLayerFrame.relayCharged (step := tick live)
    (PublicSquarefreeLayerTwoWire.tickMode m.pad) emitReady (fun x => State.emit (C := C) m extra x exit)
    (fun x => match x with | .ready v => finishWrite m extra v exit | _ => .emit m extra x exit)
    ?_ ?_ ?_ j s (.ready r) [] J rfl
  · obtain ⟨t,ht,E⟩ := T
    exact ⟨t,by omega,E⟩
  · intro x H
    cases x <;> first | rfl | cases H
  · intro x H
    cases x <;> first | rfl | cases H
  · intro x H
    cases x <;> first | rfl | cases H

noncomputable def wireAfter {p : ℕ} (tag : ℕ) (emit : Bool) (before : List PackedCell) (Z : (ZMod p)[X]) [Fact p.Prime] :
    List PackedCell :=
  before++(if emit then factorFrame (Z,tag) else [])

def writeBudget {p : ℕ} (pad : Bool) (tag : ℕ) (emit : Bool) [Fact p.Prime] (before : List PackedCell) (zs : List (ZMod p)) : ℕ :=
  if emit then PublicSquarefreeMultiplicity.copyCost (tagBits tag).length+1+
    ((before.length+1)+(blockCost (tagBits tag) (words zs)+
      ((before++tapeBlockMode pad tag (words zs)).length+1)+1)+1)
  else 0

section LaterWriterMeter

open PublicSquarefreeBlockCodec

private theorem laterCounterSucc_length (bs : List Bool) :
    (Counter.succBits bs).length≤bs.length+1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [Counter.succBits,List.length_cons] <;> omega

private theorem laterCounterInc_le (bs : List Bool) : Counter.incCost bs≤2*bs.length+3 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [Counter.incCost,List.length_cons] <;> omega

private theorem laterCounterTally_length (ws : List (List Bool)) (bs : List Bool) :
    (Counter.tally ws bs).length≤bs.length+ws.length := by
  induction ws generalizing bs with
  | nil => simp [Counter.tally]
  | cons w ws ih =>
    change (Counter.tally ws (Counter.succBits bs)).length≤bs.length+(w::ws).length
    have A := ih (Counter.succBits bs)
    have B := laterCounterSucc_length bs
    simp only [List.length_cons]
    omega

private theorem laterCounterScan_le (ws : List (List Bool)) (bs : List Bool) (v N : ℕ)
    (rows : ∀ a∈ws,a.length≤v) (fit : bs.length+ws.length≤N) :
    Counter.scanCost ws bs ≤ ws.length*(v+1+(2*N+3)) := by
  induction ws generalizing bs with
  | nil => simp [Counter.scanCost]
  | cons a ws ih =>
    have H := rows a List.mem_cons_self
    have B := laterCounterSucc_length bs
    have I := laterCounterInc_le bs
    simp only [List.length_cons] at fit
    have F : (Counter.succBits bs).length+ws.length≤N := by omega
    have A := ih (Counter.succBits bs) (fun u hu => rows u (List.mem_cons_of_mem _ hu)) F
    let c := v+1+(2*N+3)
    change (a.length+1)+(Counter.incCost bs+Counter.scanCost ws (Counter.succBits bs)) ≤
      (a::ws).length*c
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (ws.length*c) c,← Nat.add_assoc]
    exact Nat.add_le_add (by dsimp only [c]; omega) A

private theorem laterCounterPacked_le (ws : List (List Bool)) (v : ℕ)
    (rows : ∀ a∈ws,a.length≤v) :
    (Counter.packed ws).length≤ws.length*(v+1) := by
  induction ws with
  | nil => simp [Counter.packed]
  | cons a ws ih =>
    have H := rows a List.mem_cons_self
    have A := ih (fun u hu => rows u (List.mem_cons_of_mem _ hu))
    change (packet a++Counter.packed ws).length≤(a::ws).length*(v+1)
    have P : (packet a).length=a.length+1 := by simp [packet]
    rw [List.length_append,P,List.length_cons,Nat.succ_mul]
    omega

private theorem laterWriterScalar_le (ws : List (List Bool)) (v : ℕ)
    (rows : ∀ a∈ws,a.length≤v) : Writer.scalarCost ws≤ws.length*(v+2) := by
  induction ws with
  | nil => simp [Writer.scalarCost]
  | cons a ws ih =>
    have H := rows a List.mem_cons_self
    have A := ih (fun u hu => rows u (List.mem_cons_of_mem _ hu))
    change a.length+2+Writer.scalarCost ws≤(a::ws).length*(v+2)
    rw [List.length_cons,Nat.succ_mul]
    omega

/-- Common budget for the real local writer at most N rows, at most T
tag bits, and at most B cells at its final left fence. -/
def laterWriterCap (p N T B : ℕ) : ℕ :=
  PublicSquarefreeMultiplicity.copyCost T+
    (T+N*(4*(rawWidth p+2)+2*N+5)+9)+2*B+5

private theorem laterBlockCost_le (ws : List (List Bool)) (tag : List Bool) (v : ℕ)
    (rows : ∀ a∈ws,a.length≤v) :
    blockCost tag ws≤tag.length+ws.length*(4*(v+2)+2*ws.length+5)+9 := by
  let ps := ws.map (·++[false])
  have plen : ps.length=ws.length := by simp only [ps,List.length_map]
  have P : ∀ a∈ps,a.length≤v+1 := by
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    simpa only [List.length_append,List.length_singleton] using Nat.add_le_add_right (rows u hu) 1
  have S := laterCounterScan_le ps [] (v+1) ws.length P (by simp only [plen,List.length_nil,Nat.zero_add,le_rfl])
  have L := laterCounterPacked_le ps (v+1) P
  have W := laterWriterScalar_le ws v rows
  have C : (rowCount ws).length≤ws.length := by
    change (Counter.tally ps []).length≤ws.length
    simpa only [plen,List.length_nil,Nat.zero_add] using laterCounterTally_length ps []
  rw [plen] at S L
  calc
    blockCost tag ws ≤ tag.length+ws.length*(v+1+1+(2*ws.length+3))+
        ws.length*(v+1+1)+ws.length*(v+1+1)+ws.length*(v+2)+ws.length+ws.length+9 := by
      change ((Counter.scanCost ps []+(1+((Counter.packed ps).length+1)))+1)+
        ((tag.length+1)+(((rowCount ws).length+1)+(((rowCount ws).length+1)+
          (Writer.scalarCost ws+(1+((Counter.packed ps).length+1)))))+1) ≤ _
      omega
    _ = _ := by ring

/-- Bound the existing writer/seek/rewind charge using the exact packed
frame at its actual caller. Suppressed unit output pays no writer. -/
theorem laterWriteBudget_le {p : ℕ} [Fact p.Prime] (pad emit : Bool) (tag N T B : ℕ)
    (before : List PackedCell) (zs : List (ZMod p)) (can : CanonicalDense zs)
    (hw : width p=rawWidth p+pad.toNat)
    (rows : zs.length≤N) (tagWidth : width tag≤T)
    (fence : (wireAfter tag emit before (ofDense zs)).length≤B) :
    writeBudget pad tag emit before zs≤laterWriterCap p N T B := by
  cases emit with
  | false => simp only [writeBudget,Bool.false_eq_true,ite_false,Nat.zero_le]
  | true =>
    have tagLen : (tagBits tag).length=width tag := canonicalBits_length _ _
    have W : ∀ a∈words zs,a.length≤rawWidth p := by
      intro a ha
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      exact (canonicalBits_length (rawWidth p) x.val).le
    have L : (words zs).length≤N := by simpa only [words,List.length_map] using rows
    have M : (words zs).length*(4*(rawWidth p+2)+2*(words zs).length+5)≤
        N*(4*(rawWidth p+2)+2*N+5) :=
      Nat.mul_le_mul L (by omega)
    have A := laterBlockCost_le (words zs) (tagBits tag) (rawWidth p) W
    rw [tagLen] at A
    have D : PublicSquarefreeMultiplicity.copyCost (tagBits tag).length≤
        PublicSquarefreeMultiplicity.copyCost T := by
      rw [tagLen]
      unfold PublicSquarefreeMultiplicity.copyCost
      omega
    simp only [wireAfter,ite_true] at fence
    have prior : before.length≤B := by
      simp only [List.length_append] at fence
      omega
    simp only [writeBudget,ite_true,block_exact_mode pad hw tag zs can,laterWriterCap]
    omega

end LaterWriterMeter

private theorem append_paid {p : ℕ} [Fact p.Prime] (live : Lanes) (h : Carry k)
    (tag : ℕ) (positive : 0<tag) (hw : width p=rawWidth p+h.m.pad.toNat)
    (before : List PackedCell) (zs : List (ZMod p)) (can : CanonicalDense zs)
    (Z : h.v.z=bank zs) (bt : h.v.tags=⟨[],[]⟩) (bc : h.v.count=⟨[],[]⟩) (bw : h.v.block=⟨[],before⟩)
    (V : WordBitView (pair h.m) ⟨[],tagBits tag⟩) :
    let r : F := ⟨h.v.keep,h.v.z,⟨(natFrame tag).reverse,[]⟩,
      ⟨[],wireAfter tag true before (ofDense zs)⟩,h.v.count⟩
    ∃ b, WordBitView b ⟨[],tagBits tag⟩ ∧
      ChargedSegment (tick (C := C) live) (.pack h .issue)
        (finishWrite (install h.m b) h.extra r h.exit) [] (writeBudget h.m.pad tag true before zs) := by
  dsimp only
  obtain ⟨b,hb,A⟩ := pack_paid (C := C) live h tag positive bt V
  have K := PublicSquarefreeLayerTwoWire.append_from_seek h.m.pad hw h.v.keep tag before zs can
  have B := through_emitter (C := C) live (install h.m b) h.extra h.exit _ _ _ K
  rw [Z,bw,bc] at A
  exact ⟨b,hb,by
    simpa only [Z,bc,wireAfter,Bool.true_eq,ite_true,writeBudget,List.nil_append,Nat.add_assoc] using A.join B⟩

/-- Both shape outcomes converge at the same carry state. Positive quotient
materializes the physical tag once, then uses the existing append receipt. -/
private theorem before_advance {p : ℕ} [Fact p.Prime] (live : Lanes) (h : Carry k) (tag : ℕ) (positive : 0<tag)
    (hw : width p=rawWidth p+h.m.pad.toNat) (before : List PackedCell) (zs : List (ZMod p))
    (can : CanonicalDense zs) (Z : h.v.z=bank zs)
    (bt : h.v.tags=⟨[],[]⟩) (bc : h.v.count=⟨[],[]⟩) (bw : h.v.block=⟨[],before⟩)
    (V : WordBitView (pair h.m) ⟨[],tagBits tag⟩) :
    let emit := PublicSquarefreeDisposition.useFirst zs
    let rr : F := ⟨h.v.keep,h.v.z,⟨(if emit then (natFrame tag).reverse else []),[]⟩,
      ⟨[],wireAfter tag emit before (ofDense zs)⟩,h.v.count⟩
    ∃ b, WordBitView b ⟨[],tagBits tag⟩ ∧
      ChargedSegment (tick (C := C) live) (.factor h (.first false))
        (finishWrite (install h.m b) h.extra rr h.exit) []
        ((shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+writeBudget h.m.pad tag emit before zs) := by
  dsimp only
  have E := (PublicSquarefreeLayerFrame.canonical_word_view zs can).1
  rw [← Z] at E
  cases T : PublicSquarefreeDisposition.useFirst zs with
  | false =>
    rw [T] at E
    have H := factor_paid (C := C) live h p .singleton (by simpa only [Bool.false_eq_true,ite_false] using E)
    have R : (⟨h.v.keep,h.v.z,⟨[],[]⟩,⟨[],wireAfter tag false before (ofDense zs)⟩,h.v.count⟩ : F)=h.v := by
      cases E' : h.v with
      | mk k z tags block count =>
        simp only [E'] at bt bw
        simp [wireAfter,bt,bw]
    exact ⟨pair h.m,V,by simpa only [T,writeBudget,Bool.false_eq_true,ite_false,install_same,R,finishFactor,factorAt_same,
      Nat.add_zero] using H⟩
  | true =>
    rw [T] at E
    have H := factor_paid (C := C) live h p .positive (by simpa only [ite_true] using E)
    obtain ⟨b,hb,A⟩ := append_paid (C := C) live h tag positive hw before zs can Z bt bc bw V
    have H' : ChargedSegment (tick (C := C) live) (.factor h (.first false)) (.pack h .issue) []
        (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1) := by
      simpa only [finishFactor,factorAt_same] using H
    exact ⟨b,hb,by simpa only [T,ite_true,List.nil_append] using H'.join A⟩

/-- Replay the proof of the old prefix only up to the actual bound.
A ready old state is idle, but its new wrapper is not. -/
private theorem on_next (live : Lanes) (s z : PublicSerialNextLayer.State C k)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialNextLayer.tick live) s z out t) :
    ChargedSegment (tick live) (.next s) (.next z) out t := by
  have idle (a : PublicSerialNextLayer.State C k) (A : (nextInlet a).isSome=true) :
      PublicSerialNextLayer.tick live a=(a,[]) := by
    cases a with
    | gcd wire flag d w z pad earlier q =>
      cases q <;> first | rfl | simp [nextInlet] at A
    | _ => simp [nextInlet] at A
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (nextInlet s).isSome) (PublicSerialNextLayer.tick live) (tick live)
    State.next idle (fun s hs => by cases D : nextInlet s with
      | none => simp [tick,D]
      | some v => simp [D] at hs) n s z out N
  exact ⟨j,hj.trans hn,J⟩


/-- Bill from the current owned quotient entry, including its already
charged quotient work, the literal local append if selected, tag carry,
retirement, and the next admission. No Euclid chain is run here. -/
def laterContinuationCost {p : ℕ} [Fact p.Prime] (pad : Bool) (tag t initCost : ℕ)
    (before : List PackedCell) (zs : List (ZMod p)) (oldCells nextCost : ℕ) : ℕ :=
  let emit := PublicSquarefreeDisposition.useFirst zs
  let past := if emit then (natFrame tag).reverse else []
  t+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+initCost+
    ((shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+writeBudget pad tag emit before zs)+
    (PublicSquarefreeMultiplicity.carryCost (tagBits tag)+1)+
    (past.length+2+(PublicRemainderSettle.wipeCost oldCells+1)+nextCost)

/-- A real quotient either appends the authenticated tag or suppresses the
unit block. Both branches advance the same physical pair and admit the next
Euclid chain, without a new tag authoring state or a second solve. -/
theorem continues {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (s : PublicSerialThirdQuotients.State C k) (before : List PackedCell)
    (r : PublicSquarefreeFirstQuotients.Result) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialThirdQuotients.tick live) s
      (.quotient m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩ (.ready r)) out t)
    (tag initCost : ℕ) (positive : 0<tag) (input : TagInput m C tag initCost)
    (O : PublicQuotientComplete.Ports) (l : ConductorLiveAccumulation.Layout) (i : ℕ)
    (as cs zs : List (ZMod p)) (ap : as≠[]) (cp : cs≠[]) (can : CanonicalDense zs)
    (row : r.out.row=PublicQuotientComplete.bankRow (p := p) O l i)
    (one : r.out.b=PublicQuotientComplete.oneWord p) (A : r.out.g=bank (as++[1]))
    (B : r.nextC=bank (cs++[1])) (Z : r.z=bank zs)
    (blank : r.out.work=PublicRemainderSecond.blank) (tags : r.out.x=⟨[],[]⟩)
    (hw : width p=rawWidth p+m.pad.toNat) (auth : PublicEuclidMonic.Spent p O.fixed) :
    let emit := PublicSquarefreeDisposition.useFirst zs
    let past := if emit then (natFrame tag).reverse else []
    let wire := wireAfter tag emit before (ofDense zs)
    let v : F := ⟨PublicSquarefreeLayerFrame.parked r,r.z,⟨past,[]⟩,⟨[],wire⟩,r.out.work.coefficient⟩
    let inletState := PublicSerialNextLayer.startGcd ⟨.done,[],[]⟩ (PublicSquarefreeLayerTwo.hold v)
      ⟨[],[]⟩ ⟨[],[]⟩
    ∃ (q : BaseBitPair) (a : PublicSquarefreeGcd.InnerAdmission p inletState
      (ofDense (as++[1])) (ofDense (cs++[1]))),
      WordBitView q ⟨[],tagBits (tag+1)⟩ ∧ a.ports=O ∧ a.ws=as ∧ a.cs=cs ∧
      ChargedSegment (tick live) (.prior s)
        (.next (.gcd m.wire m.flag m.d m.w (install m q).z m.pad ⟨[],wire⟩
          (.run (.prior a.chain) ⟨bank (as++[1]),bank (cs++[1])⟩)))
        (out++a.events) (laterContinuationCost m.pad tag t initCost before zs r.z.rest.length a.cost) ∧
      a.cost=PublicSquarefreeGcd.mountedAdmissionCost p (paddedCoefficients (as++[1])).length
        (paddedCoefficients (cs++[1])).length := by
  dsimp only
  let emit := PublicSquarefreeDisposition.useFirst zs
  let past := if emit then (natFrame tag).reverse else []
  let wire := wireAfter tag emit before (ofDense zs)
  let h := makeCarry m ⟨[],before⟩ r
  let v : F := ⟨PublicSquarefreeLayerFrame.parked r,r.z,⟨past,[]⟩,⟨[],wire⟩,r.out.work.coefficient⟩
  have P := from_prior live s m ⟨[],before⟩ r out t H
  have Pc : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p))
      ⟨.first false,h.v.keep.nextC⟩=(⟨.done .positive,h.v.keep.nextC⟩,[]) := by
    have E := (PublicSquarefreeLayerFrame.canonical_word_view (cs++[1])
      (PublicHigherDerivativeTrim.canonical_kept cs (1 : ZMod p) one_ne_zero)).1
    rw [show h.v.keep.nextC=bank (cs++[1]) from B]
    cases cs with
    | nil => exact (cp rfl).elim
    | cons c cs => simpa [PublicSquarefreeDisposition.useFirst] using E
  have S := residual_paid (C := C) live h p .positive Pc
  obtain ⟨b,hb,T⟩ := tag_entry live h tag initCost positive input
  have bc : (atPair h b).v.count=⟨[],[]⟩ := by
    simp only [h,makeCarry,atPair,blank,PublicRemainderSecond.blank]
  obtain ⟨b',hb',U⟩ := before_advance (C := C) live (atPair h b) tag positive hw before zs can Z tags bc rfl
    (by simpa only [atPair_pair] using hb)
  let h' : Carry k := ⟨install m b',r.out.work.target,v,.ordinary⟩
  have U' : ChargedSegment (tick (C := C) live) (.factor (atPair h b) (.first false))
      (.advance h' .carry) [] ((shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
        writeBudget m.pad tag emit before zs) := by
    simpa only [h',h,makeCarry,atPair,v,wire,past,emit,install_install,install_pad,finishWrite] using U
  obtain ⟨q,hq,V⟩ := advance_paid (C := C) live h' tag positive
    (by simpa only [h',pair_install] using hb')
  have pre : PublicSquarefreeLayerTwo.preflight v=true := by
    simp [v,PublicSquarefreeLayerFrame.parked,PublicSquarefreeLayerTwo.preflight,
      PublicSquarefreeGcd.virgin,Z,A,B,one,blank,PublicRemainderSecond.blank,bank,
      PublicQuotientComplete.oneWord]
  obtain ⟨a,aO,aW,aC,J,admission⟩ :=
    PublicSerialNextLayer.from_wipe_tag (C := C) live m.wire m.flag m.d m.w (install m q).z m.pad
      v O l i as cs ap cp row one A B pre past auth
  have eq : resume (C := C) (atPair h' q)=.prep m.wire m.flag m.d m.w (install m q).z m.pad
      (.wipeTag ⟨.erase,past,[]⟩ (PublicSquarefreeLayerTwo.hold v) v.z) ⟨[],[]⟩ := by
    simp [resume,h',v,atPair,install,blank,PublicRemainderSecond.blank,Function.update_idem]
  have F : ChargedSegment (tick (C := C) live) (.next (resume (atPair h' q)))
      (.next (.gcd m.wire m.flag m.d m.w (install m q).z m.pad ⟨[],wire⟩
        (.run (.prior a.chain) ⟨bank (as++[1]),bank (cs++[1])⟩)))
      a.events (past.length+2+(PublicRemainderSettle.wipeCost r.z.rest.length+1)+a.cost) := by
    rw [eq]
    exact on_next live _ _ _ _ J
  refine ⟨q,a,hq,aO,aW,aC,?_,?_⟩
  · simpa only [List.append_nil,emit,past,wire,laterContinuationCost] using
      ((((P.join S).join T).join U').join V).join F
  · simpa only [v,PublicSquarefreeLayerFrame.parked,A,B,bank] using admission

private theorem ownedQuotient_lift (live : Lanes) (m : Meta k) (earlier : PackedHead)
    (s : PublicSquarefreeFirstQuotients.State) (n : ℕ) :
    execute (PublicSerialThirdQuotients.tick (C := C) live) n
      (.quotient m.wire m.flag m.d m.w m.z m.pad earlier s) =
      let q := execute PublicSquarefreeFirstQuotients.tick n s
      (.quotient m.wire m.flag m.d m.w m.z m.pad earlier q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,PublicSerialThirdQuotients.tick,ih]

/-- Both owned quotient drives and their real retired normalization
lanes, with the widths returned by the existing metered GCD receipt. -/
def laterOwnedQuotientCost (p wPrefix cPrefix : ℕ) [Fact p.Prime] (ys : List (ZMod p)) : ℕ :=
  let w := PublicSquarefreeFirstQuotients.mountedWidth p
  PublicSquarefreeFirstQuotients.ownedCost p wPrefix cPrefix (paddedCoefficients ys).length
    ((ys.length+1)*(w+1)) w

private theorem later_owned_ready {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
    (nonunit : normalize (EuclideanDomain.gcd W G)≠1) :
    let Y := normalize (EuclideanDomain.gcd W G)
    ∃ (s : PublicSerialThirdQuotients.State C k) (r : PublicSquarefreeFirstQuotients.Result)
      (ys : List (ZMod p)) (last : PublicQuotientComplete.Terminal p) (ev : List Bool) (t q : ℕ),
      ChargedSegment (tick (C := C) live)
        (.next (.gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩
          (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩))) (.prior s) ev t ∧
      ChargedSegment (PublicSerialThirdQuotients.tick live) s
        (.quotient m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩ (.ready r)) [] q ∧
      PublicSquarefreeFirstQuotients.Outcome a.ports Y W G r ∧
      r.out.work=PublicRemainderSecond.blank ∧ (W /ₘ Y).Monic ∧ ys≠[] ∧ ofDense (ys++[1])=Y ∧
      r.out=PublicQuotientComplete.saved a.ports ys last ∧
      ∃ e : List Bool, e.length=PublicEuclidMonic.mountedWidth p ∧
        t=a.receipt.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1+1 ∧
        q=laterOwnedQuotientCost p a.ws.length a.cs.length ys := by
  dsimp only
  let Y := normalize (EuclideanDomain.gcd W G)
  have noUnit : normalize (EuclideanDomain.gcd a.left a.right)≠1 := a.gcd_eq ▸ nonunit
  obtain ⟨l,i,ys,retired,b,e,inv,ev,ht,retiredWidth,inverseWidth,hy,Yeq,E⟩ :=
    PublicSquarefreeFirstQuotients.gcd_owned_metered a.ports a.ws a.cs a.receipt a.auth noUnit
  obtain ⟨e₀,he₀,hWidth,_⟩ := a.auth
  have exponentWidth : e.length=PublicEuclidMonic.mountedWidth p := by
    have same := congrArg (fun h : WordHead => h.past.length) (ht.symm.trans he₀)
    change e.reverse.length=e₀.reverse.length at same
    simpa only [List.length_reverse,hWidth] using same
  have gp : ofDense (ys++[1])=Y := Yeq.trans a.gcd_eq
  have dvdW : ofDense (ys++[1]) ∣ ofDense (a.ws++[1]) := by
    rw [gp,a.w_eq,show Y=normalize (EuclideanDomain.gcd W G) from rfl,normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_left _ _
  have dvdC : ofDense (ys++[1]) ∣ ofDense (a.cs++[1]) := by
    rw [gp,a.c_eq,show Y=normalize (EuclideanDomain.gcd W G) from rfl,normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_right _ _
  let v := PublicSquarefreeFirstQuotients.owned a.ports l i a.ws a.cs ys retired b inv
  let old (s : PublicSquarefreeGcd.State) : PublicSerialNextLayer.State C k :=
    .gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩ s
  let start := PublicSquarefreeGcd.State.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩
  let q0 : PublicSerialThirdQuotients.State C k :=
    .quotient m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩ (PublicSquarefreeFirstQuotients.start v)
  let gc := a.receipt.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1
  obtain ⟨j,hj,J⟩ := E
  have P : ChargedSegment (PublicSerialNextLayer.tick live) (old start) (old (.ready v)) ev gc := by
    refine ⟨j,hj,?_⟩
    simp only [old,start,PublicSerialNextLayer.on_gcd,J,v]
  have gate : ChargedSegment (tick (C := C) live) (.next (old (.ready v))) (.prior q0) [] 1 := by
    refine ⟨1,by decide,?_⟩
    have H := PublicSquarefreeFirstQuotients.owned_preflight a.ports l i a.ws a.cs ys retired b inv
    simp [execute,tick,nextInlet,old,q0,v,H]
  obtain ⟨r,T,Hr,hBlank,hMonic,last,hs⟩ :=
    PublicSquarefreeFirstQuotients.both_from_owned_bounded a.ports l i a.ws a.cs ys hy
      e.reverse ht retired b inv dvdC dvdW
  rw [gp,a.w_eq,a.c_eq] at Hr
  rw [gp,a.w_eq] at hMonic
  obtain ⟨n,hn,N⟩ := T
  have Q : ChargedSegment (PublicSerialThirdQuotients.tick live) q0
      (.quotient m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩ (.ready r)) []
      (PublicSquarefreeFirstQuotients.ownedCost p a.ws.length a.cs.length
        (paddedCoefficients ys).length retired.length inv.length) := by
    refine ⟨n,hn,?_⟩
    simp only [q0,v,ownedQuotient_lift,N]
  refine ⟨q0,r,ys,last,ev,gc+1,_,by simpa only [List.append_nil,old,start] using
    ((on_next live _ _ _ _ P).join gate),Q,Hr,hBlank,hMonic,hy,gp,hs,e,exponentWidth,rfl,?_⟩
  simp only [laterOwnedQuotientCost,retiredWidth,inverseWidth]

private structure OwnedAt {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) (O : PublicQuotientComplete.Ports) (Y W G : (ZMod p)[X]) where
  start : PublicSerialThirdQuotients.State C k
  result : PublicSquarefreeFirstQuotients.Result
  ys : List (ZMod p)
  last : PublicQuotientComplete.Terminal p
  events : List Bool
  cost : ℕ
  reached : ChargedSegment (PublicSerialThirdQuotients.tick live) start
    (.quotient m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩ (.ready result)) events cost
  read : PublicSquarefreeFirstQuotients.Outcome O Y W G result
  clean : result.out.work=PublicRemainderSecond.blank
  monic : (W /ₘ Y).Monic
  positive : ys≠[]
  gcd_value : ofDense (ys++[1])=Y
  saved : result.out=PublicQuotientComplete.saved O ys last

private theorem after_owned_continue {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) (tag initCost : ℕ) (positive : 0<tag) (input : TagInput m C tag initCost)
    {entry : PublicSquarefreeGcd.State} {W G Y : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
    (R : OwnedAt (C := C) live m before a.ports Y W G)
    (nonunit : Y≠1) (more : G /ₘ Y≠1) (hw : width p=rawWidth p+m.pad.toNat) :
    ∃ (q : BaseBitPair) (zs : List (ZMod p)) (s' : PublicSquarefreeGcd.State)
      (a' : PublicSquarefreeGcd.InnerAdmission p s' Y (G /ₘ Y)) (cap : ℕ),
      WordBitView q ⟨[],tagBits (tag+1)⟩ ∧ ofDense zs=W /ₘ Y ∧ a'.ports=a.ports ∧
      (PublicSquarefreeDisposition.useFirst zs=true ↔ W /ₘ Y≠1) ∧ (G /ₘ Y).natDegree<G.natDegree ∧
      ChargedSegment (tick (C := C) live) (.prior R.start)
        (.next (.gcd m.wire m.flag m.d m.w (install m q).z m.pad
          ⟨[],wireAfter tag (PublicSquarefreeDisposition.useFirst zs) before (ofDense zs)⟩
          (.run (.prior a'.chain) ⟨bank (a'.ws++[1]),bank (a'.cs++[1])⟩)))
        (R.events++a'.events) cap ∧
      a'.ws=R.ys ∧
      a'.cost=PublicSquarefreeGcd.mountedAdmissionCost p (paddedCoefficients (a'.ws++[1])).length
        (paddedCoefficients (a'.cs++[1])).length ∧
      cap=laterContinuationCost m.pad tag R.cost initCost before zs
        (paddedCoefficients zs).length a'.cost ∧ CanonicalDense zs := by
  obtain ⟨q0,r,ys,last,ev,ownedCap,Q,Hr,hBlank,monic,hy,gp,hs⟩ := R
  have GM : G.Monic := a.c_eq ▸ PublicSquarefreeDivision.monic_dense a.cs
  have YM : Y.Monic := gp ▸ PublicSquarefreeDivision.monic_dense ys
  have mul := Polynomial.modByMonic_add_div G Y
  rw [Hr.zero.2,zero_add] at mul
  have hc : (G /ₘ Y).Monic := YM.of_mul_monic_left (mul.symm ▸ GM)
  obtain ⟨cs,canonical,word,poly⟩ := Hr.nextC
  obtain ⟨next,hnext⟩ := PublicSquarefreeGcd.leading_one_words cs
    (poly.symm ▸ hc) (ofDense_degree cs canonical)
  have B : r.nextC=bank (next++[1]) := by rwa [hnext] at word
  have Ceq : ofDense (next++[1])=G /ₘ Y := by rwa [hnext] at poly
  have cp : next≠[] := by
    rintro rfl
    have E₁ : ofDense ([1] : List (ZMod p))=1 := by
      ext k
      cases k <;> simp [ofDense,coeff_one]
    exact more (Ceq.symm.trans E₁)
  obtain ⟨zs,can,Z,Zeq⟩ := Hr.z
  have row : r.out.row=PublicQuotientComplete.bankRow (p := p) a.ports last.layout last.pos := by
    rw [hs]
    rfl
  have one : r.out.b=PublicQuotientComplete.oneWord p := by
    rw [hs]
    rfl
  have A : r.out.g=bank (ys++[1]) := by
    rw [hs]
    rfl
  obtain ⟨q,a₁,hq,aO,aW,aC,U,admission⟩ := continues live m q0 before r ev ownedCap Q
    tag initCost positive input a.ports last.layout last.pos ys next zs
    hy cp can row one A B Z hBlank Hr.remainderBlank hw a.auth
  have aqW : ofDense (a₁.ws++[1])=Y := by rw [aW,gp]
  have aqC : ofDense (a₁.cs++[1])=G /ₘ Y := by rw [aC,Ceq]
  let a' : PublicSquarefreeGcd.InnerAdmission p _ Y (G /ₘ Y) :=
    { a₁ with
      w_eq := aqW
      c_eq := aqC
      gcd_eq := a₁.gcd_eq.trans (congrArg₂ (fun W G => normalize (EuclideanDomain.gcd W G)) gp Ceq) }
  obtain ⟨clock,fit,M⟩ := U
  have I : PublicSquarefreeDisposition.useFirst zs=true ↔ W /ₘ Y≠1 :=
    Zeq ▸ PublicSquarefreeDisposition.useFirst_iff zs can (Zeq.symm ▸ monic)
  have D : Y.natDegree+(G /ₘ Y).natDegree=G.natDegree := by
    rw [← natDegree_mul YM.ne_zero hc.ne_zero,mul]
  have pos : 0<Y.natDegree := Nat.pos_of_ne_zero
    (fun h => nonunit (eq_one_of_monic_natDegree_zero YM h))
  have dec : (G /ₘ Y).natDegree<G.natDegree := by omega
  refine ⟨q,zs,_,a',laterContinuationCost m.pad tag ownedCap initCost before zs
    r.z.rest.length a₁.cost,hq,Zeq,aO,I,dec,⟨clock,fit,?_⟩,aW,?_,?_,can⟩
  · simpa only [a',aW,aC] using M
  · simpa only [a',aW,aC] using admission
  · simp only [Z,bank,a']

/-- At the actually admitted later GCD, finish the observed nonunit return,
then use its two owned quotient lanes and the existing occupied-tag path.
The reached bank is passed to the next Euclid launch with tag i+1. -/
theorem later_nonunit_continues {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) (tag : ℕ) (positive : 0<tag)
    (V : WordBitView (m.z.bank (thresholdWire 3)) ⟨[],tagBits tag⟩)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
    (nonunit : normalize (EuclideanDomain.gcd W G)≠1)
    (more : G /ₘ normalize (EuclideanDomain.gcd W G)≠1)
    (hw : width p=rawWidth p+m.pad.toNat) :
    let Y := normalize (EuclideanDomain.gcd W G)
    ∃ (q : BaseBitPair) (r : PublicSquarefreeFirstQuotients.Result) (zs : List (ZMod p))
      (s' : PublicSquarefreeGcd.State) (a' : PublicSquarefreeGcd.InnerAdmission p s' Y (G /ₘ Y))
      (ev : List Bool) (cap : ℕ),
      WordBitView q ⟨[],tagBits (tag+1)⟩ ∧
      PublicSquarefreeFirstQuotients.Outcome a.ports Y W G r ∧ ofDense zs=W /ₘ Y ∧ a'.ports=a.ports ∧
      (PublicSquarefreeDisposition.useFirst zs=true ↔ W /ₘ Y≠1) ∧ (G /ₘ Y).natDegree<G.natDegree ∧
      ChargedSegment (tick (C := C) live)
        (.next (.gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩
          (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩)))
        (.next (.gcd m.wire m.flag m.d m.w (install m q).z m.pad
          ⟨[],wireAfter tag (PublicSquarefreeDisposition.useFirst zs) before (ofDense zs)⟩
          (.run (.prior a'.chain) ⟨bank (a'.ws++[1]),bank (a'.cs++[1])⟩)))
        (ev++a'.events) cap ∧
      ∃ e : List Bool, e.length=PublicEuclidMonic.mountedWidth p ∧
        cap ≤ (PublicEuclidChain.spanBudget p (max (a.ws.length+1) (a.cs.length+1))+1+
          PublicEuclidMonic.divisorCost p (a'.ws.length+1) e+1+1)+
          laterContinuationCost m.pad tag (laterOwnedQuotientCost p a.ws.length a.cs.length a'.ws)
            0 before zs (paddedCoefficients zs).length
            (PublicSquarefreeGcd.mountedAdmissionCost p (paddedCoefficients (a'.ws++[1])).length
              (paddedCoefficients (a'.cs++[1])).length) ∧ CanonicalDense zs := by
  dsimp only
  obtain ⟨q0,r,ys,last,ev,t,ownedCap,P,Q,Hr,clean,monic,hy,Yeq,saved,e,width,tExact,ownedExact⟩ :=
    later_owned_ready (C := C) live m before a nonunit
  let O : OwnedAt (C := C) live m before a.ports
      (normalize (EuclideanDomain.gcd W G)) W G :=
    ⟨q0,r,ys,last,[],ownedCap,Q,Hr,clean,monic,hy,Yeq,saved⟩
  obtain ⟨q,zs,_,a',tail,hq,Z,aO,E,dec,U,nextY,admission,tailExact,can⟩ :=
    after_owned_continue live m before tag 0 positive (TagInput.live V) a O nonunit more hw
  have H := P.join U
  refine ⟨q,r,zs,_,a',ev,t+tail,hq,Hr,Z,aO,E,dec,?_,e,width,?_,can⟩
  · simpa only [O,List.nil_append] using H
  · change a'.ws=ys at nextY
    change tail=laterContinuationCost m.pad tag ownedCap 0 before zs
      (paddedCoefficients zs).length a'.cost at tailExact
    rw [tExact,tailExact,ownedExact,← nextY,admission]
    exact Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (Nat.add_le_add_right a.spanBound 1) _) 1) 1) _

/-- The measured tail of the exhausted filtration step on the owned
quotients. The optional block and the retained gcd block reuse the
actual local fence. There is no next admission in this bill. -/
noncomputable def laterExhaustionCost {p : ℕ} [Fact p.Prime] (pad : Bool) (tag t initCost : ℕ)
    (before : List PackedCell) (zs ys : List (ZMod p)) : ℕ :=
  let emit := PublicSquarefreeDisposition.useFirst zs
  let out := wireAfter tag emit before (ofDense zs)
  t+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+initCost+
    ((shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+writeBudget pad tag emit before zs)+
    (PublicSquarefreeMultiplicity.carryCost (tagBits tag)+1)+
    writeBudget pad (tag+1) true out (ys++[1])

/-- Same exhaustion bill with a common bounded writer charge for
the two actual appends. No fresh arithmetic or spare wipe is added. -/
def laterExhaustionWriterCap (p tag t initCost N T B : ℕ) : ℕ :=
  t+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+initCost+
    ((shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+laterWriterCap p N T B)+
    (PublicSquarefreeMultiplicity.carryCost (tagBits tag)+1)+laterWriterCap p N T B

private theorem laterExhaustionCost_le_writer {p : ℕ} [Fact p.Prime] (pad : Bool) (tag t initCost : ℕ)
    (before : List PackedCell) (zs ys : List (ZMod p)) (can : CanonicalDense zs)
    (hw : width p=rawWidth p+pad.toNat) :
    let emit := PublicSquarefreeDisposition.useFirst zs
    let out := wireAfter tag emit before (ofDense zs)
    let B := (out++factorFrame (ofDense (ys++[1]),tag+1)).length
    laterExhaustionCost pad tag t initCost before zs ys≤
      laterExhaustionWriterCap p tag t initCost (max zs.length (ys.length+1)) (width (tag+1)) B := by
  intro emit out B
  let N := max zs.length (ys.length+1)
  let T := width (tag+1)
  have old : out.length≤B := by simp only [B,List.length_append]; omega
  have next : (wireAfter (tag+1) true out (ofDense (ys++[1]))).length≤B := le_rfl
  have tagLe : width tag≤T := Nat.succ_le_succ (Nat.log_mono_right (Nat.le_succ tag))
  have A := laterWriteBudget_le pad emit tag N T B before zs can hw (le_max_left _ _) tagLe old
  have Y := PublicHigherDerivativeTrim.canonical_kept ys (1 : ZMod p) one_ne_zero
  have rows : (ys++[1]).length≤N := by
    simpa only [List.length_append,List.length_singleton,N] using (le_max_right zs.length (ys.length+1))
  have D := laterWriteBudget_le pad true (tag+1) N T B out (ys++[1]) Y hw rows (Nat.le_refl _) next
  let probe := shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1
  let carry := PublicSquarefreeMultiplicity.carryCost (tagBits tag)+1
  let bill := laterWriterCap p N T B
  change t+1+probe+initCost+(probe+writeBudget pad tag emit before zs)+carry+
      writeBudget pad (tag+1) true out (ys++[1])≤
    t+1+probe+initCost+(probe+bill)+carry+bill
  change writeBudget pad tag emit before zs≤bill at A
  change writeBudget pad (tag+1) true out (ys++[1])≤bill at D
  omega

private theorem after_owned_exhausted {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) (tag initCost : ℕ) (positive : 0<tag) (input : TagInput m C tag initCost)
    {W G Y : (ZMod p)[X]} {O : PublicQuotientComplete.Ports}
    (R : OwnedAt (C := C) live m before O Y W G)
    (stop : G /ₘ Y=1) (hw : width p=rawWidth p+m.pad.toNat) :
    ∃ (q : BaseBitPair) (zs : List (ZMod p)) (h : Carry k) (cap : ℕ),
      WordBitView q ⟨[],tagBits (tag+1)⟩ ∧ h.m=install m q ∧
      ofDense zs=W /ₘ Y ∧ (PublicSquarefreeDisposition.useFirst zs=true ↔ W /ₘ Y≠1) ∧
      h.v.keep.y=bank zs ∧ h.v.z=bank (R.ys++[1]) ∧ h.v.keep.nextC=bank ([1] : List (ZMod p)) ∧
      (∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ),
        h.v.keep.row=PublicQuotientComplete.bankRow (p := p) O l j) ∧ h.v.tags=⟨(natFrame (tag+1)).reverse,[]⟩ ∧
      h.v.block=⟨[],wireAfter tag (PublicSquarefreeDisposition.useFirst zs) before (W /ₘ Y) ++
        factorFrame (Y,tag+1)⟩ ∧
      ChargedSegment (tick (C := C) live) (.prior R.start) (.innerDone h) R.events cap ∧
      RetiredOutput h ∧ CanonicalDense zs ∧ h.v.keep.spare=⟨[],[]⟩ ∧
      cap=laterExhaustionCost m.pad tag R.cost initCost before zs R.ys := by
  obtain ⟨s,r,ys,last,ev,ownedCap,Q,Hr,clean,monic,_,Yeq,saved⟩ := R
  obtain ⟨cs,canC,Cword,Ceq⟩ := Hr.nextC
  have C₁ : ofDense cs=1 := Ceq.trans stop
  obtain ⟨cs₀,C₀⟩ := PublicSquarefreeGcd.leading_one_words cs
    (C₁.symm ▸ monic_one) (ofDense_degree cs canC)
  have D := ofDense_degree cs canC
  rw [C₁,C₀,natDegree_one] at D
  have emp : cs₀=[] := List.length_eq_zero_iff.mp (by simpa using D.symm)
  rw [C₀,emp] at Cword
  obtain ⟨zs,can,Z,Zeq⟩ := Hr.z
  have Yword : r.out.g=bank (ys++[1]) := by rw [saved]; rfl
  let h := makeCarry m ⟨[],before⟩ r
  let h₀ : Carry k := {h with exit := .retained}
  have E : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p))
      ⟨.first false,h.v.keep.nextC⟩=(⟨.done .singleton,h.v.keep.nextC⟩,[]) := by
    have can₁ := PublicHigherDerivativeTrim.canonical_kept [] (1 : ZMod p) one_ne_zero
    simpa [h,makeCarry,PublicSquarefreeLayerFrame.parked,Cword,PublicSquarefreeDisposition.useFirst]
      using (PublicSquarefreeLayerFrame.canonical_word_view ([1] : List (ZMod p)) can₁).1
  have S := residual_paid (C := C) live h p .singleton E
  obtain ⟨b,hb,T⟩ := tag_entry (C := C) live h₀ tag initCost positive input
  have count : (atPair h₀ b).v.count=⟨[],[]⟩ := by
    simp [h₀,h,makeCarry,atPair,clean,PublicRemainderSecond.blank]
  obtain ⟨b',hb',U⟩ := before_advance (C := C) live (atPair h₀ b) tag positive hw before zs can Z
    Hr.remainderBlank count rfl (by simpa only [atPair_pair] using hb)
  let out₀ := wireAfter tag (PublicSquarefreeDisposition.useFirst zs) before (ofDense zs)
  let past := if PublicSquarefreeDisposition.useFirst zs then (natFrame tag).reverse else []
  let h₁ : Carry k := ⟨install (atPair h₀ b).m b',h.extra,
    ⟨h.v.keep,r.z,⟨past,[]⟩,⟨[],out₀⟩,r.out.work.coefficient⟩,.retained⟩
  have U₁ : ChargedSegment (tick (C := C) live) (.factor (atPair h₀ b) (.first false))
      (.advance h₁ .carry) [] _ := U
  obtain ⟨b₁,hb₁,A⟩ := advance_paid (C := C) live h₁ tag positive
    (by simpa only [h₁,pair_install] using hb')
  let tail := tailCarry (atPair h₁ b₁)
  have A₁ : ChargedSegment (tick (C := C) live) (.advance h₁ .carry) (.pack tail .issue) [] _ := A
  have tags : tail.v.tags=⟨[],[]⟩ := by simp [tail,tailCarry,atPair,h₁,h,makeCarry,clean,PublicRemainderSecond.blank]
  have Vy : WordBitView (pair tail.m) ⟨[],tagBits (tag+1)⟩ := by
    simpa only [tail,tailCarry,atPair_pair] using hb₁
  obtain ⟨q,hq,B⟩ := append_paid (C := C) live tail (tag+1) (by omega) hw out₀ (ys++[1])
    (PublicHigherDerivativeTrim.canonical_kept ys (1 : ZMod p) one_ne_zero)
    Yword tags count rfl Vy
  let f : F := ⟨tail.v.keep,tail.v.z,⟨(natFrame (tag+1)).reverse,[]⟩,
    ⟨[],out₀++factorFrame (ofDense (ys++[1]),tag+1)⟩,tail.v.count⟩
  let result : Carry k := ⟨install tail.m q,tail.extra,f,.done⟩
  have I : PublicSquarefreeDisposition.useFirst zs=true ↔ W /ₘ Y≠1 :=
    Zeq ▸ PublicSquarefreeDisposition.useFirst_iff zs can (Zeq.symm ▸ monic)
  have H := (from_prior live s m ⟨[],before⟩ r ev ownedCap Q).join S
  have M := (((H.join T).join U₁).join A₁).join B
  let cap := laterExhaustionCost m.pad tag ownedCap initCost before zs ys
  have Mres : result.m=install m q := by
    simp [result,tail,tailCarry,atPair,h₁,h₀,h,makeCarry]
  have retired : RetiredOutput result :=
    ⟨rfl,count,retiredPairMeasured_at_frame result m q out₀ (ofDense (ys++[1])) (tag+1) Mres hq rfl⟩
  refine ⟨q,zs,result,cap,hq,Mres,Zeq,I,Z,Yword,Cword,⟨last.layout,last.pos,?_⟩,rfl,?_,
    ?_,retired,can,?_,rfl⟩
  · change r.out.row=_
    rw [saved]
    rfl
  · simp only [result,f,out₀,Zeq,Yeq]
  · simpa only [show tail.exit=.done from rfl,show tail.m.pad=m.pad from rfl,show (atPair h₀ b).m.pad=m.pad from rfl,
      finishWrite,wireAfter,Bool.true_eq,ite_true,List.append_nil,result,f,cap,laterExhaustionCost,out₀]
      using M
  · change r.out.work.divisor=⟨[],[]⟩
    rw [clean]; rfl

/-- If the actual second quotient is one, finish the later nonunit
round without launching another Euclid chain. The first quotient is
optional at tag i; the retained positive gcd is written at i+1. -/
theorem later_nonunit_exhausted {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) (tag : ℕ) (positive : 0<tag)
    (V : WordBitView (m.z.bank (thresholdWire 3)) ⟨[],tagBits tag⟩)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
    (nonunit : normalize (EuclideanDomain.gcd W G)≠1)
    (stop : G /ₘ normalize (EuclideanDomain.gcd W G)=1)
    (hw : width p=rawWidth p+m.pad.toNat) :
    let Y := normalize (EuclideanDomain.gcd W G)
    ∃ (q : BaseBitPair) (r : PublicSquarefreeFirstQuotients.Result) (zs ys : List (ZMod p))
      (h : Carry k) (ev : List Bool) (cap : ℕ),
      WordBitView q ⟨[],tagBits (tag+1)⟩ ∧ h.m=install m q ∧
      PublicSquarefreeFirstQuotients.Outcome a.ports Y W G r ∧
      ofDense zs=W /ₘ Y ∧ ofDense (ys++[1])=Y ∧
      (PublicSquarefreeDisposition.useFirst zs=true ↔ W /ₘ Y≠1) ∧
      h.v.keep.y=bank zs ∧ h.v.z=bank (ys++[1]) ∧
      h.v.keep.nextC=bank ([1] : List (ZMod p)) ∧
      (∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ),
        h.v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j) ∧ h.v.tags=⟨(natFrame (tag+1)).reverse,[]⟩ ∧
      h.v.block=⟨[],wireAfter tag (PublicSquarefreeDisposition.useFirst zs) before (W /ₘ Y) ++
        factorFrame (Y,tag+1)⟩ ∧
      ChargedSegment (tick (C := C) live)
        (.next (.gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩
          (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩)))
        (.innerDone h) ev cap ∧ RetiredOutput h ∧ CanonicalDense zs ∧ h.v.keep.spare=⟨[],[]⟩ ∧
      ∃ e : List Bool, e.length=PublicEuclidMonic.mountedWidth p ∧
        cap=(a.receipt.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1+1)+
          laterExhaustionCost m.pad tag (laterOwnedQuotientCost p a.ws.length a.cs.length ys)
            0 before zs ys ∧
        cap≤(a.receipt.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1+1)+
          laterExhaustionWriterCap p tag (laterOwnedQuotientCost p a.ws.length a.cs.length ys)
            0 (max zs.length (ys.length+1)) (width (tag+1)) h.v.block.rest.length := by
  dsimp only
  obtain ⟨s,r,ys,last,ev,t,ownedCap,P,Q,Hr,clean,monic,hy,Yeq,saved,e,width,tExact,ownedExact⟩ :=
    later_owned_ready (C := C) live m before a nonunit
  let O : OwnedAt (C := C) live m before a.ports
      (normalize (EuclideanDomain.gcd W G)) W G :=
    ⟨s,r,ys,last,[],ownedCap,Q,Hr,clean,monic,hy,Yeq,saved⟩
  obtain ⟨q,zs,h,tail,hq,hm,Z,E,y,z,C,row,tags,B,U,retired,can,spare,tailExact⟩ :=
    after_owned_exhausted live m before tag 0 positive (TagInput.live V) O stop hw
  change tail=laterExhaustionCost m.pad tag ownedCap 0 before zs ys at tailExact
  refine ⟨q,r,zs,ys,h,ev,t+tail,hq,hm,Hr,Z,Yeq,E,y,z,C,row,tags,B,
    by simpa only [O,List.append_nil] using P.join U,retired,can,spare,e,width,?_,?_⟩
  · rw [tExact,tailExact,ownedExact]
  · have H := laterExhaustionCost_le_writer m.pad tag
      (laterOwnedQuotientCost p a.ws.length a.cs.length ys) 0 before zs ys can hw
    have shape : h.v.block.rest.length=(wireAfter tag (PublicSquarefreeDisposition.useFirst zs)
        before (ofDense zs)++factorFrame (ofDense (ys++[1]),tag+1)).length := by
      simpa only [Z,Yeq] using congrArg (fun w : PackedHead => w.rest.length) B
    rw [tExact,tailExact,ownedExact,shape]
    exact Nat.add_le_add_left H _

private def unitValue {p : ℕ} [Fact p.Prime] {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G) (l : ConductorLiveAccumulation.Layout)
    (j : ℕ) (g : PackedHead) (b : WordHead) (u : ZMod p) : PublicSquarefreeGcd.Result :=
  ⟨⟨bank (a.ws++[1]),bank (a.cs++[1])⟩,
    ⟨PublicQuotientComplete.bankRow (p := p) a.ports l j,g,bank [u],b,
      ⟨bank ([1] : List (ZMod p)),⟨[],[]⟩,⟨[],[]⟩⟩⟩⟩

private theorem unit_ready_receipt {p : ℕ} [Fact p.Prime] (before : List PackedCell)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
    (unit : normalize (EuclideanDomain.gcd W G)=1) :
    ∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ) (g : PackedHead) (b : WordHead) (u : ZMod p),
      let v := unitValue a l j g b u
      ChargedSegment PublicSquarefreeGcd.tick
        (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩) (.ready v)
        [] (a.receipt.budget+1+PublicEuclidMonic.unitCost p+1) ∧
      PublicSquarefreeFirstQuotients.preflight v=false ∧ unitAdmissible ⟨[],before⟩ v=true ∧
      PublicEuclidChain.UnitRetiredFits p G.natDegree g b := by
  obtain ⟨l,j,g,b,u,H,spare⟩ :=
    PublicSquarefreeGcd.unit_return_bounded_with_spare a.ports a.ws a.cs a.receipt (a.gcd_eq.trans unit)
  have hx : paddedCoefficients [u]≠[] := by
    have L : (paddedCoefficients [u]).length=PublicEuclidMonic.mountedWidth p+1 := by
      rw [PublicRemainderFinite.paddedSpan]
      simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul]
      rfl
    intro N
    rw [N,List.length_nil] at L
    omega
  refine ⟨l,j,g,b,u,H,?_,?_,spare.mono a.divisorDegree_le_cDegree⟩
  · simp [unitValue,bank,PublicSquarefreeFirstQuotients.preflight,PublicSquarefreeGcd.virgin,hx]
  · simp [unitValue,bank,unitAdmissible,PublicSquarefreeGcd.virgin,hx]

/-- Finish the actual later unit GCD without an inner restart.
The scalar answer remains parked; the same occupied multiplicity is copied
to the returned blank tag head and the restored dividend is appended once. -/
theorem later_unit_finishes_with_spare {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) (tag : ℕ) (positive : 0<tag)
    (V : WordBitView (m.z.bank (thresholdWire 3)) ⟨[],tagBits tag⟩)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
    (unit : normalize (EuclideanDomain.gcd W G)=1) (wp : a.ws≠[])
    (hw : width p=rawWidth p+m.pad.toNat) :
    ∃ (q : BaseBitPair) (u : ZMod p) (h : Carry k),
      WordBitView q ⟨[],tagBits tag⟩ ∧ h.m=install m q ∧ h.extra=bank [u] ∧
      0<W.natDegree ∧ h.v.z=bank (a.ws++[1]) ∧
      h.v.keep.y=bank ([1] : List (ZMod p)) ∧ h.v.keep.nextC=bank (a.cs++[1]) ∧
      (∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ),
        h.v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j) ∧ h.v.count=⟨[],[]⟩ ∧ h.v.tags=⟨(natFrame tag).reverse,[]⟩ ∧
      h.v.block=⟨[],before++factorFrame (W,tag)⟩ ∧ h.exit=.done ∧
      ChargedSegment (tick (C := C) live)
        (.next (.gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩
          (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩)))
        (.innerDone h) []
        (a.receipt.budget+1+PublicEuclidMonic.unitCost p+1+1+
          writeBudget m.pad tag true before (a.ws++[1])) ∧
      PublicEuclidChain.UnitRetiredFits p G.natDegree h.v.keep.spare h.v.keep.b := by
  obtain ⟨l,i,g,b,u,H,blank,owned,spare⟩ := unit_ready_receipt before a unit
  let v := unitValue a l i g b u
  let old (s : PublicSquarefreeGcd.State) : PublicSerialNextLayer.State C k :=
    .gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩ s
  let start := PublicSquarefreeGcd.State.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩
  let h := unitCarry m ⟨[],before⟩ v
  obtain ⟨j,hj,J⟩ := H
  have P : ChargedSegment (PublicSerialNextLayer.tick live) (old start) (old (.ready v)) []
      (a.receipt.budget+1+PublicEuclidMonic.unitCost p+1) :=
    ⟨j,hj,by simp only [old,start,PublicSerialNextLayer.on_gcd,J,v]⟩
  have ht : (pair m false).current=true := by
    change (m.z.bank (thresholdWire 3) false).current=true
    rw [V.current false]
    cases E : tagBits tag with
    | nil => exact (tag_ne tag positive E).elim
    | cons a b => rfl
  have gate : ChargedSegment (tick (C := C) live) (.next (old (.ready v))) (.pack h .issue) [] 1 :=
    ⟨1,by decide,by
      simp [execute,tick,nextInlet,old,h,
        show PublicSquarefreeFirstQuotients.preflight v=false from blank,
        show unitAdmissible ⟨[],before⟩ v=true from owned,ht]⟩
  have can := PublicHigherDerivativeTrim.canonical_kept a.ws (1 : ZMod p) one_ne_zero
  obtain ⟨q,hq,B⟩ := append_paid (C := C) live h tag positive hw before (a.ws++[1]) can rfl rfl rfl rfl V
  let r : F := ⟨h.v.keep,bank (a.ws++[1]),⟨(natFrame tag).reverse,[]⟩,
    ⟨[],before++factorFrame (ofDense (a.ws++[1]),tag)⟩,⟨[],[]⟩⟩
  have D : 0<W.natDegree := by
    rw [← a.w_eq,ofDense_degree _ can]
    simpa [List.length_pos_iff] using wp
  refine ⟨q,u,⟨install m q,h.extra,r,.done⟩,hq,rfl,rfl,D,rfl,rfl,rfl,⟨l,i,rfl⟩,rfl,rfl,?_,rfl,?_,spare⟩
  · rw [← a.w_eq]
  · simpa only [finishWrite,wireAfter,Bool.true_eq,ite_true,List.nil_append,h,unitCarry,old,start,r,v,unitValue]
      using ((on_next live _ _ _ _ P).join gate).join B

/-- The same execution, forgetting the retired-divisor extent. -/
theorem later_unit_finishes {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) (tag : ℕ) (positive : 0<tag)
    (V : WordBitView (m.z.bank (thresholdWire 3)) ⟨[],tagBits tag⟩)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
    (unit : normalize (EuclideanDomain.gcd W G)=1) (wp : a.ws≠[])
    (hw : width p=rawWidth p+m.pad.toNat) :
    ∃ (q : BaseBitPair) (u : ZMod p) (h : Carry k),
      WordBitView q ⟨[],tagBits tag⟩ ∧ h.m=install m q ∧ h.extra=bank [u] ∧
      0<W.natDegree ∧ h.v.z=bank (a.ws++[1]) ∧
      h.v.keep.y=bank ([1] : List (ZMod p)) ∧ h.v.keep.nextC=bank (a.cs++[1]) ∧
      (∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ),
        h.v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j) ∧ h.v.count=⟨[],[]⟩ ∧ h.v.tags=⟨(natFrame tag).reverse,[]⟩ ∧
      h.v.block=⟨[],before++factorFrame (W,tag)⟩ ∧ h.exit=.done ∧
      ChargedSegment (tick (C := C) live)
        (.next (.gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩
          (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩)))
        (.innerDone h) []
        (a.receipt.budget+1+PublicEuclidMonic.unitCost p+1+1+
          writeBudget m.pad tag true before (a.ws++[1])) := by
  obtain ⟨q,u,h,word,M,X,deg,Z,Y,Cword,row,count,tags,block,exit,T,_⟩ :=
    later_unit_finishes_with_spare live m before tag positive V a unit wp hw
  exact ⟨q,u,h,word,M,X,deg,Z,Y,Cword,row,count,tags,block,exit,T⟩

private theorem finish_second_unit (live : Lanes) (m : Meta k)
    (s : PublicSerialSecondLayer.State C k) (v : F) (retired : PackedHead)
    (fresh : retired.past=[]) (kept : retired.rest≠[]) (guard : PublicSerialResidual.retiredGuard v=true)
    (ev : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialSecondLayer.tick live) s
      (.emit m.wire m.flag m.d m.w m.z m.pad retired (.ready v)) ev t) :
    ChargedSegment (tick (C := C) live) (.prior (.prior (.prior s)))
      (.innerDone ⟨m,retired,v,.done⟩) ev (t+1) := by
  let wrap (q : PublicSerialSecondLayer.State C k) : State C k := .prior (.prior (.prior q))
  let park (q : PublicSerialSecondLayer.State C k) := (tick live (wrap q)).1
  let secondReady : PublicSerialSecondLayer.State C k → Bool := fun q =>
    match q with | .emit _ _ _ _ _ _ _ (.ready _) => true | _ => false
  let ready : PublicSerialSecondLayer.State C k → Bool := fun q =>
    (earlierEndInlet (.prior (.prior q))).isSome || secondReady q
  let z : PublicSerialSecondLayer.State C k := .emit m.wire m.flag m.d m.w m.z m.pad retired (.ready v)
  have gate : tick live (wrap z)=(.innerDone ⟨m,retired,v,.done⟩,[]) := by
    simp [wrap,z,tick,priorInlet,earlierEndInlet,regularPriorInlet,secondUnitInlet,PublicSquarefreeGcd.virgin,fresh,kept,guard]
  obtain ⟨n,hn,N⟩ := H
  have K := PublicSquarefreeLayerFrame.relayCharged (step := tick live)
    (PublicSerialSecondLayer.tick live) ready wrap park ?_ ?_ ?_ n s z ev N rfl
  · obtain ⟨j,hj,J⟩ := K
    exact ⟨j,by omega,by simpa only [park,gate] using J⟩
  · intro q h
    cases A : earlierEndInlet (C := C) (.prior (.prior q)) with
    | some u =>
      change ((earlierEndInlet (C := C) (.prior (.prior q))).isSome ||
        secondReady q)=false at h
      rw [A] at h
      cases h
    | none =>
      simp only [wrap,tick,priorInlet,A]
      cases q <;> first | rfl | (rename_i q; cases q <;> first | rfl | cases h)
  · intro q h
    cases A : earlierEndInlet (C := C) (.prior (.prior q)) with
    | some u => simp only [wrap,park,tick,priorInlet,A]
    | none =>
      have B : secondReady q=true := by
        change ((earlierEndInlet (C := C) (.prior (.prior q))).isSome ||
          secondReady q)=true at h
        rw [A] at h
        exact h
      cases q <;> try contradiction
      rename_i wire flag d w z pad retired q
      cases q <;> try contradiction
      rename_i v
      let a : PublicSerialThirdQuotients.State C k := .prior (.prior (.emit wire flag d w z pad retired (.ready v)))
      change tick live (.prior a)=((tick live (.prior a)).1,[])
      cases D : priorInlet a with
      | some t => simp only [tick,D]
      | none =>
        have E := oldSecondReady_tick (C := C) live ⟨wire,flag,d,w,z,pad⟩ retired v
        simp only [tick,D,show PublicSerialThirdQuotients.tick live a=_ from E]
  · intro q h
    cases A : earlierEndInlet (C := C) (.prior (.prior q)) with
    | some u => exact earlier_second_idle live q (by simp only [A,Option.isSome_some])
    | none =>
      have B : secondReady q=true := by
        change ((earlierEndInlet (C := C) (.prior (.prior q))).isSome ||
          secondReady q)=true at h
        rw [A] at h
        exact h
      cases q with
      | emit _ _ _ _ _ _ _ q => cases q <;> first | rfl | cases B
      | _ => cases B

/-- The actual second unit result has already emitted tag two. Park the
same result and occupied scalar; there is no tag-three authoring step. -/
theorem second_unit_finishes_with_spare {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (s : PublicSerialNextLayer.State C k) (before : List PackedCell)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G) (wp : a.ws≠[])
    (unit : normalize (EuclideanDomain.gcd W G)=1) (hw : width p=rawWidth p+m.pad.toNat)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialNextLayer.tick live) s
      (.gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩
        (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩)) out t) :
    ∃ (v : F) (u : ZMod p),
      ChargedSegment (tick (C := C) live) (.prior (.prior (.prior (.prior s))))
        (.innerDone ⟨m,bank [u],v,.done⟩) out
        (t+(a.receipt.budget+1+PublicEuclidMonic.unitCost p+1)+1+
          PublicSquarefreeLayerTwoWire.positiveAppendBudget m.pad before (a.ws++[1])+1) ∧
      0<W.natDegree ∧ v.z=bank (a.ws++[1]) ∧ v.keep.y=bank ([1] : List (ZMod p)) ∧
      v.keep.nextC=bank (a.cs++[1]) ∧ v.keep.row.output=a.ports.normalized ∧
      v.block=⟨[],before++factorFrame (W,2)⟩ ∧ RetirementWords v ∧
      (∃ (l : ConductorLiveAccumulation.Layout) (i : ℕ),
        v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l i) ∧
      PublicEuclidChain.UnitRetiredFits p G.natDegree v.keep.spare v.keep.b := by
  obtain ⟨v,u,R,D,Z,Y,C,row,B,count,tag,Hrow,spare⟩ :=
    PublicSerialSecondLayer.serial_unit_second_layer_with_spare live s
    m.wire m.flag m.d m.w m.z m.pad before a.ports a.ws a.cs wp a.receipt (a.gcd_eq.trans unit) hw out t H
  have nonempty (b : ZMod p) : paddedCoefficients [b]≠[] := by
    have L := PublicRemainderFinite.paddedSpan [b]
    intro N
    simp [N] at L
  have clean : PublicSerialResidual.retiredGuard v=true := by
    simp [PublicSerialResidual.retiredGuard,Y,C,bank,nonempty]
  refine ⟨v,u,finish_second_unit live m (.prior s) v (bank [u]) rfl (nonempty u) clean out _ R,
    ?_,Z,Y,C,row,?_,⟨count,Or.inr ⟨2,by decide,tag⟩⟩,Hrow,spare.mono a.divisorDegree_le_cDegree⟩
  · rwa [a.w_eq] at D
  · rwa [a.w_eq] at B

/-- The same execution, forgetting the retired-divisor extent. -/
theorem second_unit_finishes {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (s : PublicSerialNextLayer.State C k) (before : List PackedCell)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G) (wp : a.ws≠[])
    (unit : normalize (EuclideanDomain.gcd W G)=1) (hw : width p=rawWidth p+m.pad.toNat)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialNextLayer.tick live) s
      (.gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩
        (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩)) out t) :
    ∃ (v : F) (u : ZMod p),
      ChargedSegment (tick (C := C) live) (.prior (.prior (.prior (.prior s))))
        (.innerDone ⟨m,bank [u],v,.done⟩) out
        (t+(a.receipt.budget+1+PublicEuclidMonic.unitCost p+1)+1+
          PublicSquarefreeLayerTwoWire.positiveAppendBudget m.pad before (a.ws++[1])+1) ∧
      0<W.natDegree ∧ v.z=bank (a.ws++[1]) ∧ v.keep.y=bank ([1] : List (ZMod p)) ∧
      v.keep.nextC=bank (a.cs++[1]) ∧ v.keep.row.output=a.ports.normalized ∧
      v.block=⟨[],before++factorFrame (W,2)⟩ ∧ RetirementWords v ∧
      ∃ (l : ConductorLiveAccumulation.Layout) (i : ℕ),
        v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l i := by
  obtain ⟨v,u,T,deg,Z,Y,Cword,row,block,words,layout,_⟩ :=
    second_unit_finishes_with_spare live m s before a wp unit hw out t H
  exact ⟨v,u,T,deg,Z,Y,Cword,row,block,words,layout⟩

private noncomputable def innerBlock {p : ℕ} [Fact p.Prime] (Z : (ZMod p)[X]) (tag : ℕ) :
    List ((ZMod p)[X] × ℕ) := if Z=1 then [] else [(Z,tag)]

private theorem wireAfter_innerBlock {p : ℕ} [Fact p.Prime] (tag : ℕ) (emit : Bool)
    (before : List PackedCell) (Z : (ZMod p)[X]) (H : emit=true ↔ Z≠1) :
    wireAfter tag emit before Z=before++(innerBlock Z tag).flatMap factorFrame := by
  cases emit
  · have E : Z=1 := by by_contra e; simpa using H.mpr e
    simp [wireAfter,innerBlock,E]
  · have E := H.mp rfl
    simp [wireAfter,innerBlock,E]

/-- The existing semantic filtration, unfolded once at an arbitrary tag. -/
private theorem inner_step_data {p : ℕ} [Fact p.Prime] (W G : (ZMod p)[X]) (tag : ℕ)
    (WM : W.Monic) (GM : G.Monic) (wp : W≠1)
    (YM : (normalize (EuclideanDomain.gcd W G)).Monic)
    (CM : (G /ₘ normalize (EuclideanDomain.gcd W G)).Monic) :
    let Y := normalize (EuclideanDomain.gcd W G)
    let tail := squarefreeInner Y (G /ₘ Y) (tag+1) YM CM
    let r := squarefreeInner W G tag WM GM
    (r.emitted,r.residual)=(innerBlock (W /ₘ Y) tag++tail.emitted,tail.residual) := by
  dsimp only
  rw [squarefreeInner.eq_def W G tag WM GM]
  simp only [dite_eq_right wp,id_eq]
  generalize squarefreeFiltrationStep W G WM GM wp = step
  obtain ⟨hy,hz,hc,hwy,hcy,dec,rec⟩ := step
  by_cases E : W /ₘ normalize (EuclideanDomain.gcd W G)=1 <;> simp [innerBlock,E]

private theorem inner_one_data {p : ℕ} [Fact p.Prime] (W G : (ZMod p)[X]) (tag : ℕ)
    (WM : W.Monic) (GM : G.Monic) (h : W=1) :
    let r := squarefreeInner W G tag WM GM
    (r.emitted,r.residual)=([],G) := by
  subst W
  simp [squarefreeInner.eq_def]

private theorem inner_unit_gcd_data {p : ℕ} [Fact p.Prime] (W G : (ZMod p)[X]) (tag : ℕ)
    (WM : W.Monic) (GM : G.Monic) (wp : W≠1) (u : normalize (EuclideanDomain.gcd W G)=1) :
    let r := squarefreeInner W G tag WM GM
    (r.emitted,r.residual)=([(W,tag)],G) := by
  obtain ⟨YM,_,CM,_,_,_,_⟩ := squarefreeFiltrationStep W G WM GM wp
  have E := Prod.mk.inj (inner_one_data _ _ (tag+1) YM CM u)
  dsimp only
  rw [inner_step_data W G tag WM GM wp YM CM]
  simp [E.1,E.2,u,innerBlock,wp]

private theorem firstTag_blank (m : Meta k) (I : TagInput m C 3 (writeCost 3+1)) :
    WordBitView (pair m) ⟨[],[]⟩ := by
  cases I with
  | first _ blank => exact blank

private def wrapThird (m : Meta k) (earlier : PackedHead) (s : PublicSquarefreeGcd.State) : State C k :=
  .prior (.prior (.next (.gcd m.wire m.flag m.d m.w m.z m.pad earlier s)))

private theorem third_unit_switch (live : Lanes) (m : Meta k) (earlier : PackedHead)
    (s : PublicSquarefreeGcd.State) (v : PublicSquarefreeGcd.Result) (n : ℕ)
    (H : ChargedSegment PublicSquarefreeGcd.tick s (.ready v) [] n)
    (vacant : (pair m false).current=false) (noQuotient : PublicSquarefreeFirstQuotients.preflight v=false)
    (owned : unitAdmissible earlier v=true) :
    ChargedSegment (tick (C := C) live) (wrapThird m earlier s)
      (startTag (unitCarry m earlier v)) [] (n+1) := by
  let wrap := wrapThird (C := C) m earlier
  let park (s : PublicSquarefreeGcd.State) := (tick live (wrap s)).1
  let test : PublicSquarefreeGcd.State → Bool := fun s => match s with | .ready _ => true | _ => false
  have B : tick (C := C) live (wrap (.ready v))=(startTag (unitCarry m earlier v),[]) := by
    simp [wrap,wrapThird,tick,priorInlet,earlierEndInlet,regularPriorInlet,secondUnitInlet,firstUnitInlet,noQuotient,owned,vacant]
  obtain ⟨t,ht,E⟩ := H
  have R := PublicSquarefreeLayerFrame.relayCharged (step := tick live)
    PublicSquarefreeGcd.tick test wrap park ?_ ?_ ?_ t s (.ready v) [] E rfl
  · obtain ⟨q,hq,Q⟩ := R
    exact ⟨q,by omega,by simpa only [park,B] using Q⟩
  · intro a ha
    cases a <;> first | rfl | cases ha
  · intro a ha
    cases a <;> cases ha
    rename_i r
    let old : PublicSerialThirdQuotients.State C k :=
      .prior (.next (.gcd m.wire m.flag m.d m.w m.z m.pad earlier (.ready r)))
    change tick live (.prior old) = ((tick live (.prior old)).1,[])
    cases D : priorInlet old with
    | some q => simp only [tick,D]
    | none =>
      simp only [tick,D,show PublicSerialThirdQuotients.tick live old=_ from oldReady_tick live m earlier r]
  · intro a ha
    cases a <;> first | rfl | cases ha

/-- At the real wrapped third admission, a unit answer leaves the caller
idle. Its original blank cutoff pair authors tag three once, then the
normal unit append finishes without opening either quotient. -/
theorem first_unit_finishes_with_spare {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) (input : TagInput m C 3 (writeCost 3+1))
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
    (unit : normalize (EuclideanDomain.gcd W G)=1) (wp : a.ws≠[])
    (hw : width p=rawWidth p+m.pad.toNat) :
    ∃ (q : BaseBitPair) (u : ZMod p) (h : Carry k),
      WordBitView q ⟨[],tagBits 3⟩ ∧ h.m=install m q ∧ h.extra=bank [u] ∧
      0<W.natDegree ∧ h.v.z=bank (a.ws++[1]) ∧
      h.v.keep.y=bank ([1] : List (ZMod p)) ∧ h.v.keep.nextC=bank (a.cs++[1]) ∧
      (∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ),
        h.v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j) ∧
      h.v.count=⟨[],[]⟩ ∧ h.v.tags=⟨(natFrame 3).reverse,[]⟩ ∧
      h.v.block=⟨[],before++factorFrame (W,3)⟩ ∧ h.exit=.done ∧
      ChargedSegment (tick (C := C) live)
        (wrapThird m ⟨[],before⟩ (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩))
        (.innerDone h) []
        (a.receipt.budget+1+PublicEuclidMonic.unitCost p+1+1+(writeCost 3+1)+
          writeBudget m.pad 3 true before (a.ws++[1])) ∧
      PublicEuclidChain.UnitRetiredFits p G.natDegree h.v.keep.spare h.v.keep.b := by
  obtain ⟨l,j,g,b,u,H,N,O,spare⟩ := unit_ready_receipt before a unit
  let v := unitValue a l j g b u
  let h := unitCarry m ⟨[],before⟩ v
  have V₀ := firstTag_blank m input
  have cold : (pair m false).current=false := by
    rw [V₀.current false]
    rfl
  have ready := third_unit_switch (C := C) live m ⟨[],before⟩ _ v _ H cold N O
  obtain ⟨q,hq,R⟩ := tag_entry (C := C) live h 3 (writeCost 3+1) (by decide) input
  have can := PublicHigherDerivativeTrim.canonical_kept a.ws (1 : ZMod p) one_ne_zero
  obtain ⟨q',hq',B⟩ := append_paid (C := C) live (atPair h q) 3 (by decide) hw before (a.ws++[1]) can
    rfl rfl rfl rfl (by simpa only [atPair_pair] using hq)
  let r : F := ⟨h.v.keep,bank (a.ws++[1]),⟨(natFrame 3).reverse,[]⟩,
    ⟨[],before++factorFrame (ofDense (a.ws++[1]),3)⟩,⟨[],[]⟩⟩
  have D : 0<W.natDegree := by
    rw [← a.w_eq,ofDense_degree _ can]
    simpa [List.length_pos_iff] using wp
  refine ⟨q',u,⟨install m q',h.extra,r,.done⟩,hq',rfl,rfl,D,rfl,rfl,rfl,⟨l,j,rfl⟩,rfl,rfl,?_,rfl,?_,spare⟩
  · rw [← a.w_eq]
  · simpa only [finishWrite,wireAfter,Bool.true_eq,ite_true,List.nil_append,atPair,h,unitCarry,r,v,unitValue,install_install,install_pad]
      using (ready.join R).join B

/-- The same execution, forgetting the retired-divisor extent. -/
theorem first_unit_finishes {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) (input : TagInput m C 3 (writeCost 3+1))
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
    (unit : normalize (EuclideanDomain.gcd W G)=1) (wp : a.ws≠[])
    (hw : width p=rawWidth p+m.pad.toNat) :
    ∃ (q : BaseBitPair) (u : ZMod p) (h : Carry k),
      WordBitView q ⟨[],tagBits 3⟩ ∧ h.m=install m q ∧ h.extra=bank [u] ∧
      0<W.natDegree ∧ h.v.z=bank (a.ws++[1]) ∧
      h.v.keep.y=bank ([1] : List (ZMod p)) ∧ h.v.keep.nextC=bank (a.cs++[1]) ∧
      (∃ (l : ConductorLiveAccumulation.Layout) (j : ℕ),
        h.v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j) ∧
      h.v.count=⟨[],[]⟩ ∧ h.v.tags=⟨(natFrame 3).reverse,[]⟩ ∧
      h.v.block=⟨[],before++factorFrame (W,3)⟩ ∧ h.exit=.done ∧
      ChargedSegment (tick (C := C) live)
        (wrapThird m ⟨[],before⟩ (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩))
        (.innerDone h) []
        (a.receipt.budget+1+PublicEuclidMonic.unitCost p+1+1+(writeCost 3+1)+
          writeBudget m.pad 3 true before (a.ws++[1])) := by
  obtain ⟨q,u,h,V,M,X,deg,Z,Y,Cword,row,count,tags,block,exit,T,_⟩ :=
    first_unit_finishes_with_spare live m before input a unit wp hw
  exact ⟨q,u,h,V,M,X,deg,Z,Y,Cword,row,count,tags,block,exit,T⟩

-- The same later owned-quotient return, with only its writer, retired
-- lanes and actually reached next admission widened to physical extents.
def laterContinuationWriterCap (p owned N T B : ℕ) : ℕ :=
  let probe := shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1
  let M := N*(PublicRecordedCut.mountedWidth p+1)
  owned+1+probe+(probe+laterWriterCap p N T B)+(2*T+5)+
    ((T+1)+2+(PublicRemainderSettle.wipeCost M+1)+
      PublicSquarefreeGcd.mountedAdmissionCost p M M)

private theorem laterCarryCost_le (bs : List Bool) :
    PublicSquarefreeMultiplicity.carryCost bs≤2*bs.length+4 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [PublicSquarefreeMultiplicity.carryCost,List.length_cons] <;> omega

theorem laterContinuationCost_le_writer {p : ℕ} [Fact p.Prime] (pad : Bool)
    (tag owned N T B : ℕ) (before : List PackedCell) (zs ys cs : List (ZMod p))
    (can : CanonicalDense zs) (hw : width p=rawWidth p+pad.toNat)
    (rowsZ : zs.length≤N) (rowsY : (ys++[1]).length≤N) (rowsC : (cs++[1]).length≤N)
    (tagWidth : width tag≤T)
    (fence : (wireAfter tag (PublicSquarefreeDisposition.useFirst zs) before (ofDense zs)).length≤B) :
    laterContinuationCost pad tag owned 0 before zs (paddedCoefficients zs).length
        (PublicSquarefreeGcd.mountedAdmissionCost p (paddedCoefficients (ys++[1])).length
          (paddedCoefficients (cs++[1])).length) ≤ laterContinuationWriterCap p owned N T B := by
  let emit := PublicSquarefreeDisposition.useFirst zs
  let probe := shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1
  let M := N*(PublicRecordedCut.mountedWidth p+1)
  let x := (paddedCoefficients (ys++[1])).length
  let y := (paddedCoefficients (cs++[1])).length
  have padded_le (xs : List (ZMod p)) (H : xs.length≤N) : (paddedCoefficients xs).length≤M := by
    rw [PublicRecordedCut.paddedSpan]
    exact Nat.mul_le_mul_right _ H
  have X : x≤M := padded_le _ rowsY
  have Y : y≤M := padded_le _ rowsC
  have admission : PublicSquarefreeGcd.mountedAdmissionCost p x y≤
      PublicSquarefreeGcd.mountedAdmissionCost p M M := by
    have H : min x y≤M := (min_le_left x y).trans X
    unfold PublicSquarefreeGcd.mountedAdmissionCost PublicSquarefreeGcd.copiedBudget
      PublicEuclidMonic.Copy.cost PublicRemainderDecision.compareCost
    rw [min_self]
    omega
  have retired : PublicRemainderSettle.wipeCost (paddedCoefficients zs).length≤
      PublicRemainderSettle.wipeCost M := by
    have H := padded_le zs rowsZ
    unfold PublicRemainderSettle.wipeCost
    omega
  have past : (if emit then (natFrame tag).reverse else []).length≤T+1 := by
    cases H : emit with
    | false => simp
    | true =>
      simpa [H,natFrame,packet,canonicalBits_length] using Nat.add_le_add_right tagWidth 1
  have carry : PublicSquarefreeMultiplicity.carryCost (tagBits tag)≤2*T+4 := by
    have H := laterCarryCost_le (tagBits tag)
    rw [show (tagBits tag).length=width tag from canonicalBits_length _ _] at H
    omega
  have writer := laterWriteBudget_le pad emit tag N T B before zs can hw rowsZ tagWidth fence
  change owned+1+probe+0+(probe+writeBudget pad tag emit before zs)+
      (PublicSquarefreeMultiplicity.carryCost (tagBits tag)+1)+
      ((if emit then (natFrame tag).reverse else []).length+2+
        (PublicRemainderSettle.wipeCost (paddedCoefficients zs).length+1)+
        PublicSquarefreeGcd.mountedAdmissionCost p x y) ≤
    owned+1+probe+(probe+laterWriterCap p N T B)+(2*T+5)+
      ((T+1)+2+(PublicRemainderSettle.wipeCost M+1)+
        PublicSquarefreeGcd.mountedAdmissionCost p M M)
  omega

private def laterOwnedUniformCap (p N : ℕ) : ℕ :=
  let w := PublicRecordedCut.mountedWidth p
  let M := N*(w+1)
  PublicSquarefreeFirstQuotients.ownedCost p (N-1) (N-1) M M w

private def laterNonunitHeadCap (p N : ℕ) : ℕ :=
  let w := PublicEuclidMonic.mountedWidth p
  PublicEuclidChain.spanBudget p N+1+
    PublicEuclidMonic.divisorCost p N (List.replicate w true)+1+1

/-- One physical ordinary step at a fixed coefficient-count and tag
ceiling. The bound includes at most two writers at the final fence. -/
def laterOrdinaryStepCap (p N J B : ℕ) : ℕ :=
  let T := width J
  let U := laterWriterCap p N T B
  max (PublicEuclidChain.spanBudget p N+1+PublicEuclidMonic.unitCost p+1+1+U)
    (laterNonunitHeadCap p N+(laterContinuationWriterCap p (laterOwnedUniformCap p N) N T B+U))

/-- A longer returned block can only increase the shared writer allowance. -/
theorem laterOrdinaryStepCap_mono_extent (p N J : ℕ) :
    Monotone (laterOrdinaryStepCap p N J) := by
  intro b B hb
  have writer : laterWriterCap p N (width J) b≤laterWriterCap p N (width J) B := by
    unfold laterWriterCap
    omega
  have nextWriter : laterContinuationWriterCap p (laterOwnedUniformCap p N) N (width J) b≤
      laterContinuationWriterCap p (laterOwnedUniformCap p N) N (width J) B := by
    unfold laterContinuationWriterCap
    dsimp only
    omega
  unfold laterOrdinaryStepCap
  dsimp only
  exact max_le_max (by omega) (by omega)

private theorem laterKeptDegree {p : ℕ} [Fact p.Prime] (xs : List (ZMod p)) :
    (ofDense (xs++[1])).natDegree=xs.length := by
  rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept xs (1 : ZMod p) one_ne_zero)]
  simp

private theorem laterController_mono (p : ℕ) {n N : ℕ} (H : n≤N) :
    PublicQuotientComplete.controllerBudget p n≤PublicQuotientComplete.controllerBudget p N := by
  let w := PublicRecordedCut.mountedWidth p
  let L := n*(w+1)
  let M := N*(w+1)
  have fit : L≤M := Nat.mul_le_mul_right _ H
  have passFit := PublicRemainderFinite.passBudget_mono p H
  have record : PublicQuotientResident.recordCost L L w L≤PublicQuotientResident.recordCost M M w M := by
    unfold PublicQuotientResident.recordCost PublicRemainderCancel.alignCost PublicQuotientFirst.Record.cost
    gcongr
  have stop : PublicQuotientComplete.terminalBudget p n≤PublicQuotientComplete.terminalBudget p N := by
    change 4+PublicHigherDerivativeTrim.trimCost w L L n≤4+PublicHigherDerivativeTrim.trimCost w M M N
    unfold PublicHigherDerivativeTrim.trimCost
    gcongr
  change n*(PublicRemainderFinite.passBudget p n+PublicQuotientResident.recordCost L L w L+1)+
      PublicQuotientComplete.terminalBudget p n≤
    N*(PublicRemainderFinite.passBudget p N+PublicQuotientResident.recordCost M M w M+1)+
      PublicQuotientComplete.terminalBudget p N
  exact Nat.add_le_add (Nat.mul_le_mul H (Nat.add_le_add_right (Nat.add_le_add passFit record) 1)) stop

private theorem laterOwned_le {p : ℕ} [Fact p.Prime] {wPrefix cPrefix N : ℕ}
    (ys : List (ZMod p)) (W : wPrefix+1≤N) (C : cPrefix+1≤N) (Y : ys.length+1≤N) :
    laterOwnedQuotientCost p wPrefix cPrefix ys≤laterOwnedUniformCap p N := by
  let w := PublicRecordedCut.mountedWidth p
  let M := N*(w+1)
  have prefixFit : (paddedCoefficients ys).length≤M := by
    rw [PublicRecordedCut.paddedSpan]
    exact Nat.mul_le_mul_right _ (by omega)
  have retired : (ys.length+1)*(w+1)≤M := Nat.mul_le_mul_right _ Y
  have wc : PublicQuotientComplete.controllerBudget p (wPrefix+1)≤
      PublicQuotientComplete.controllerBudget p (N-1+1) := laterController_mono p (by omega)
  have cc : PublicQuotientComplete.controllerBudget p (cPrefix+1)≤
      PublicQuotientComplete.controllerBudget p (N-1+1) := laterController_mono p (by omega)
  have rot := PublicEuclidChain.rotation_mono w (paddedCoefficients ys).length M prefixFit
  change PublicSquarefreeFirstQuotients.ownedCost p wPrefix cPrefix (paddedCoefficients ys).length
      ((ys.length+1)*(w+1)) w≤PublicSquarefreeFirstQuotients.ownedCost p (N-1) (N-1) M M w
  have wipe : PublicRemainderSettle.wipeCost ((ys.length+1)*(w+1))≤PublicRemainderSettle.wipeCost M := by
    unfold PublicRemainderSettle.wipeCost
    omega
  have guard : PublicSquarefreeDivision.guardBudget w (paddedCoefficients ys).length≤
      PublicSquarefreeDivision.guardBudget w M := Nat.add_le_add_right rot 1
  unfold PublicSquarefreeFirstQuotients.ownedCost
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add_right wipe 1) (PublicRemainderSettle.wipeCost w+1))
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add guard cc) 1) (Nat.add_le_add_right wc 1))

private theorem laterHead_le (p : ℕ) {cost rows N : ℕ} (e : List Bool)
    (gc : cost≤PublicEuclidChain.spanBudget p N) (row : rows≤N)
    (ew : e.length=PublicEuclidMonic.mountedWidth p) :
    cost+1+PublicEuclidMonic.divisorCost p rows e+1+1≤laterNonunitHeadCap p N := by
  have power := PublicQuotientRaw.power_cap (PublicEuclidMonic.mountedWidth p) e
  rw [ew] at power
  have divisor : PublicEuclidMonic.divisorCost p rows e≤
      PublicEuclidMonic.divisorCost p N (List.replicate (PublicEuclidMonic.mountedWidth p) true) := by
    unfold PublicEuclidMonic.divisorCost
    rw [ew,List.length_replicate]
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right gc 1) divisor) 1) 1

private theorem laterWriterCap_mono (p : ℕ) {n N t T B : ℕ} (hn : n≤N) (ht : t≤T) :
    laterWriterCap p n t B≤laterWriterCap p N T B := by
  unfold laterWriterCap PublicSquarefreeMultiplicity.copyCost
  gcongr

private theorem laterExhaustCap_le (p : ℕ) {tag q Q n N J B : ℕ}
    (hq : q≤Q) (hn : n≤N) (hj : tag+1≤J) :
    laterExhaustionWriterCap p tag q 0 n (width (tag+1)) B≤
      laterContinuationWriterCap p Q N (width J) B+laterWriterCap p N (width J) B := by
  have tag₁ : width (tag+1)≤width J := Nat.succ_le_succ (Nat.log_mono_right hj)
  have tag₀ : width tag≤width J := Nat.succ_le_succ (Nat.log_mono_right (by omega))
  have U := laterWriterCap_mono p (B := B) hn tag₁
  have C := laterCarryCost_le (tagBits tag)
  rw [show (tagBits tag).length=width tag from canonicalBits_length _ _] at C
  unfold laterExhaustionWriterCap laterContinuationWriterCap
  dsimp only
  omega

private theorem laterStep_le_repeat (g K : ℕ) : K≤(g+1)*K := by
  simpa only [Nat.one_mul] using Nat.mul_le_mul_right K (show 1≤g+1 by omega)

/-- Finish the actual already mounted ordinary admission. Induction uses
only the received next admission; the old semantic loop is a specification. -/
theorem later_finishes {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) (tag : ℕ) (positive : 0<tag)
    (V : WordBitView (m.z.bank (thresholdWire 3)) ⟨[],tagBits tag⟩)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G) (wp : a.ws≠[])
    (hw : width p=rawWidth p+m.pad.toNat) :
    let r := squarefreeInner W G tag (a.w_eq ▸ PublicSquarefreeDivision.monic_dense a.ws)
      (a.c_eq ▸ PublicSquarefreeDivision.monic_dense a.cs)
    ∃ (h : Carry k) (cs : List (ZMod p)) (l : ConductorLiveAccumulation.Layout) (j : ℕ)
      (ev : List Bool) (cap : ℕ),
      ChargedSegment (tick (C := C) live)
        (.next (.gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩
          (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩))) (.innerDone h) ev cap ∧
      h.v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j ∧
      h.v.block=⟨[],before++r.emitted.flatMap factorFrame⟩ ∧
      h.v.keep.nextC=bank (cs++[1]) ∧ ofDense (cs++[1])=r.residual ∧
      (cs≠[] → h.exit=.done ∧ h.v.keep.y=bank ([1] : List (ZMod p)) ∧
        RetirementWords h.v ∧ (∃ u : ZMod p, h.extra=bank [u]) ∧ RetiredPairMeasured h) ∧
      OffTagBank m.z h.m.z ∧ RetiredOutput h ∧
      (cs≠[] → PublicEuclidChain.UnitRetiredFits p G.natDegree h.v.keep.spare h.v.keep.b) ∧
      (∀ N J : ℕ, max (W.natDegree+1) (G.natDegree+1)≤N → tag+G.natDegree≤J →
        cap≤(G.natDegree+1)*laterOrdinaryStepCap p N J h.v.block.rest.length) := by
  dsimp only
  let WM : W.Monic := a.w_eq ▸ PublicSquarefreeDivision.monic_dense a.ws
  let GM : G.Monic := a.c_eq ▸ PublicSquarefreeDivision.monic_dense a.cs
  have one : ofDense ([1] : List (ZMod p))=1 := by
    ext n
    cases n <;> simp [ofDense,coeff_one]
  have wp' : W≠1 := by
    intro E
    have d := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept a.ws (1 : ZMod p) one_ne_zero)
    have d₀ := (congrArg natDegree (a.w_eq.trans E)).trans natDegree_one
    exact wp (List.length_eq_zero_iff.mp (by simpa using d.symm.trans d₀))
  have Wd : W.natDegree=a.ws.length :=
    (congrArg natDegree a.w_eq).symm.trans (laterKeptDegree a.ws)
  have Gd : G.natDegree=a.cs.length :=
    (congrArg natDegree a.c_eq).symm.trans (laterKeptDegree a.cs)
  have span (N : ℕ) (H : max (W.natDegree+1) (G.natDegree+1)≤N) :
      PublicEuclidChain.spanBudget p (max (a.ws.length+1) (a.cs.length+1))≤
        PublicEuclidChain.spanBudget p N := by
    apply PublicEuclidChain.spanBudget_mono
    simpa only [Wd,Gd] using H
  let Y := normalize (EuclideanDomain.gcd W G)
  by_cases u : Y=1
  · obtain ⟨q,x,h,word,hM,X,_,_,Yone,C,⟨l,j,row⟩,count,tagWord,B,ex,R,spare⟩ :=
      later_unit_finishes_with_spare (C := C) live m before tag positive V a u wp hw
    have D := Prod.mk.inj (inner_unit_gcd_data W G tag WM GM wp' u)
    refine ⟨h,a.cs,l,j,[],_,R,row,by simpa only [D.1,List.flatMap_cons,List.flatMap_nil,List.append_nil] using B,
      C,a.c_eq.trans D.2.symm,(fun _ => ⟨ex,Yone,⟨count,Or.inr ⟨tag,positive,tagWord⟩⟩,⟨x,X⟩,
        retiredPairMeasured_at_frame h m q before W tag hM word B⟩), hM.symm ▸ park_install m q,
      ⟨ex,count,retiredPairMeasured_at_frame h m q before W tag hM word B⟩,fun _ => spare,?_⟩
    intro N J hn hj
    have rows : (a.ws++[1]).length≤N := by
      simpa only [List.length_append,List.length_singleton,Wd] using (le_max_left (W.natDegree+1) (G.natDegree+1)).trans hn
    have tagFit : width tag≤width J := Nat.succ_le_succ (Nat.log_mono_right (by omega))
    have fence : (wireAfter tag true before (ofDense (a.ws++[1]))).length≤h.v.block.rest.length := by
      simpa only [wireAfter,Bool.true_eq,ite_true,a.w_eq,B] using
        (le_rfl : h.v.block.rest.length≤h.v.block.rest.length)
    have write := laterWriteBudget_le m.pad true tag N (width J) h.v.block.rest.length before (a.ws++[1])
      (PublicHigherDerivativeTrim.canonical_kept a.ws (1 : ZMod p) one_ne_zero) hw rows tagFit fence
    have gc := a.spanBound.trans (span N hn)
    let K := laterOrdinaryStepCap p N J h.v.block.rest.length
    have step : a.receipt.budget+1+PublicEuclidMonic.unitCost p+1+1+
        writeBudget m.pad tag true before (a.ws++[1])≤K := by
      calc
        _≤PublicEuclidChain.spanBudget p N+1+PublicEuclidMonic.unitCost p+1+1+
          laterWriterCap p N (width J) h.v.block.rest.length := by omega
        _≤K := le_max_left _ _
    exact step.trans (laterStep_le_repeat G.natDegree K)
  · obtain ⟨YM,ZM,CM,WY,GY,_,_⟩ := squarefreeFiltrationStep W G WM GM wp'
    have D := Prod.mk.inj (inner_step_data W G tag WM GM wp' YM CM)
    change Y * (W /ₘ Y)=W at WY
    change Y * (G /ₘ Y)=G at GY
    have Wsum : Y.natDegree+(W /ₘ Y).natDegree=W.natDegree := by
      rw [← natDegree_mul YM.ne_zero ZM.ne_zero,WY]
    have Gsum : Y.natDegree+(G /ₘ Y).natDegree=G.natDegree := by
      rw [← natDegree_mul YM.ne_zero CM.ne_zero,GY]
    by_cases done : G /ₘ Y=1
    · obtain ⟨q,r,zs,ys,h,ev,cap,_,hM,_,Z,Yeq,E,_,_,C,⟨l,j,row⟩,_,B,R,retired,can,_,e,ew,_,writer⟩ :=
        later_nonunit_exhausted (C := C) live m before tag positive V a u done hw
      have U : normalize (EuclideanDomain.gcd Y (G /ₘ Y))=1 := by
        rw [done]
        exact normalize_eq_one.mpr (isUnit_of_dvd_one (EuclideanDomain.gcd_dvd_right _ _))
      have K := Prod.mk.inj (inner_unit_gcd_data Y (G /ₘ Y) (tag+1) YM CM u U)
      simp only [Y] at K
      rw [wireAfter_innerBlock _ _ _ _ E] at B
      refine ⟨h,[],l,j,ev,cap,R,row,?_,C,?_,
        (fun no => (no rfl).elim),hM.symm ▸ park_install m q,retired,fun no => (no rfl).elim,?_⟩
      · simpa only [D.1,K.1,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
          using B
      · exact one.trans (D.2.trans (K.2.trans done)).symm
      · intro N J hn hj
        have Wcap := (le_max_left (W.natDegree+1) (G.natDegree+1)).trans hn
        have Gcap := (le_max_right (W.natDegree+1) (G.natDegree+1)).trans hn
        have Yd := laterKeptDegree ys
        rw [Yeq] at Yd
        change Y.natDegree=ys.length at Yd
        have Ycap : ys.length+1≤N := by omega
        have Zd := ofDense_degree zs can
        rw [Z] at Zd
        change (W /ₘ Y).natDegree=zs.length-1 at Zd
        have Zcap : zs.length≤N := by omega
        have ypos : 0<Y.natDegree := Nat.pos_of_ne_zero
          (fun h => u (eq_one_of_monic_natDegree_zero YM h))
        let B₀ := h.v.block.rest.length
        let K₀ := laterOrdinaryStepCap p N J B₀
        have Q := laterOwned_le (wPrefix := a.ws.length) (cPrefix := a.cs.length)
          ys (by rwa [← Wd]) (by rwa [← Gd]) Ycap
        have H := laterHead_le p e (a.spanBound.trans (span N hn)) Ycap ew
        have tail := laterExhaustCap_le p (B := B₀) Q
          (max_le_iff.mpr ⟨Zcap,Ycap⟩) (show tag+1≤J by omega)
        have step : cap≤K₀ := (writer.trans (Nat.add_le_add H tail)).trans
          (le_max_right _ _)
        exact step.trans (laterStep_le_repeat G.natDegree K₀)
    · obtain ⟨q,r,zs,_,a',ev,t,hq,_,Zeq,aO,E,dec,R,e,ew,meter,can⟩ :=
        later_nonunit_continues (C := C) live m before tag positive V a u done hw
      let m' := install m q
      let out₀ := wireAfter tag (PublicSquarefreeDisposition.useFirst zs) before (ofDense zs)
      have V' : WordBitView (m'.z.bank (thresholdWire 3)) ⟨[],tagBits (tag+1)⟩ := by
        change WordBitView (pair m') ⟨[],tagBits (tag+1)⟩
        simpa only [m',pair_install] using hq
      have wp₁ : a'.ws≠[] := by
        intro emp
        have L := a'.w_eq
        rw [emp] at L
        exact u (L.symm.trans one)
      obtain ⟨h,cs,l,j,ev',t',S,row,B,Cword,res,owned,park,retired,spare,bound⟩ :=
        later_finishes live m' out₀ (tag+1) (by omega) V' a' wp₁ hw
      have K : out₀=before++(innerBlock (W /ₘ Y) tag).flatMap factorFrame := by
        dsimp only [out₀]
        rw [Zeq,wireAfter_innerBlock _ _ _ _ E]
      refine ⟨h,cs,l,j,(ev++a'.events)++ev',t+t',R.join S,aO ▸ row,?_,Cword,res.trans D.2.symm,owned,(park_install m q).trans park,
        retired,(fun nz => (spare nz).mono (Nat.le_of_lt dec)),?_⟩
      · simpa only [D.1,K,List.flatMap_append,List.append_assoc] using B
      · intro N J hn hj
        have Wcap := (le_max_left (W.natDegree+1) (G.natDegree+1)).trans hn
        have Gcap := (le_max_right (W.natDegree+1) (G.natDegree+1)).trans hn
        have Zd := ofDense_degree zs can
        rw [Zeq] at Zd
        change (W /ₘ Y).natDegree=zs.length-1 at Zd
        have Zfit : zs.length≤N := by omega
        have Yd := laterKeptDegree a'.ws
        rw [a'.w_eq] at Yd
        change Y.natDegree=a'.ws.length at Yd
        have Yfit : a'.ws.length+1≤N := by omega
        have Cfit : max (Y.natDegree+1) ((G /ₘ Y).natDegree+1)≤N :=
          max_le_iff.mpr ⟨by omega,by omega⟩
        have tagFit : width tag≤width J := Nat.succ_le_succ (Nat.log_mono_right (by omega))
        let B₀ := h.v.block.rest.length
        let K₀ := laterOrdinaryStepCap p N J B₀
        have fence : out₀.length≤B₀ := by
          have F := congrArg (fun z : PackedHead => z.rest.length) B
          change B₀=(out₀++_).length at F
          rw [List.length_append] at F
          omega
        have Wnext : (a'.ws++[1]).length≤N := by simpa only [List.length_append,List.length_singleton] using Yfit
        have Cnext : (a'.cs++[1]).length≤N := by
          have d := laterKeptDegree a'.cs
          rw [a'.c_eq] at d
          simpa only [← d,List.length_append,List.length_singleton] using (le_max_right (Y.natDegree+1) ((G /ₘ Y).natDegree+1)).trans Cfit
        have localCap := laterContinuationCost_le_writer m.pad tag
          (laterOwnedQuotientCost p a.ws.length a.cs.length a'.ws) N (width J) B₀
          before zs a'.ws a'.cs can hw Zfit Wnext Cnext tagFit fence
        have Q := laterOwned_le (wPrefix := a.ws.length) (cPrefix := a.cs.length)
          a'.ws (by rwa [← Wd]) (by rwa [← Gd]) Yfit
        have uniform : laterContinuationWriterCap p (laterOwnedQuotientCost p a.ws.length a.cs.length a'.ws) N (width J) B₀≤
            laterContinuationWriterCap p (laterOwnedUniformCap p N) N (width J) B₀ := by
          simp only [laterContinuationWriterCap]
          omega
        have H := laterHead_le p e (span N hn) Yfit ew
        have step : t≤K₀ := (meter.trans (Nat.add_le_add H ((localCap.trans uniform).trans
          (Nat.le_add_right _ _)))).trans (le_max_right _ _)
        have rank : (G /ₘ Y).natDegree+1≤G.natDegree := Nat.succ_le_of_lt dec
        have tail := bound N J Cfit (by omega)
        calc
          t+t'≤K₀+((G /ₘ Y).natDegree+1)*K₀ := Nat.add_le_add step tail
          _≤K₀+G.natDegree*K₀ := Nat.add_le_add_left (Nat.mul_le_mul_right _ rank) _
          _=(G.natDegree+1)*K₀ := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm K₀ (G.natDegree*K₀)]
termination_by G.natDegree
decreasing_by exact dec

/-- Use the one real tag-three quotient receipt after the second-layer
handoff. Exhaustion takes its shared terminal path; the positive residual
takes the actual returned occupied admission into the ordinary induction.
The admitted prefix and tag-three authoring are counted once. The common
step cap still uses the actual final local block extent. -/
theorem first_nonunit_finishes {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (s : PublicSerialThirdAdmission.State C k) (before : List PackedCell)
    (input : TagInput m C 3 (writeCost 3+1))
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
    (nonunit : normalize (EuclideanDomain.gcd W G)≠1)
    (hw : width p=rawWidth p+m.pad.toNat) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialThirdAdmission.tick live) s
      (.next (.gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩
        (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩))) out t) :
    let sem := squarefreeInner W G 3 (a.w_eq ▸ PublicSquarefreeDivision.monic_dense a.ws)
      (a.c_eq ▸ PublicSquarefreeDivision.monic_dense a.cs)
    ∃ (h : Carry k) (cs : List (ZMod p)) (l : ConductorLiveAccumulation.Layout) (j : ℕ)
      (ev : List Bool) (cap : ℕ),
      ChargedSegment (tick (C := C) live) (.prior (.prior s)) (.innerDone h) ev cap ∧
      h.v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j ∧
      h.v.block=⟨[],before++sem.emitted.flatMap factorFrame⟩ ∧
      h.v.keep.nextC=bank (cs++[1]) ∧ ofDense (cs++[1])=sem.residual ∧
      (cs≠[] → h.exit=.done ∧ h.v.keep.y=bank ([1] : List (ZMod p)) ∧
        RetirementWords h.v ∧ (∃ u : ZMod p, h.extra=bank [u]) ∧ RetiredPairMeasured h) ∧
      OffTagBank m.z h.m.z ∧ RetiredOutput h ∧
      (cs≠[] → PublicEuclidChain.UnitRetiredFits p G.natDegree h.v.keep.spare h.v.keep.b) ∧
      (∀ N J : ℕ, max (W.natDegree+1) (G.natDegree+1)≤N → 3+G.natDegree≤J →
        cap≤t+(writeCost 3+1)+(G.natDegree+1)*laterOrdinaryStepCap p N J h.v.block.rest.length) := by
  dsimp only
  let Y := normalize (EuclideanDomain.gcd W G)
  obtain ⟨r,ys,retired,e,inv,ev,Q,Hr,clean,monic,hy,Yeq,⟨last,saved⟩,ew,rw₀,iw⟩ :=
    PublicSerialThirdQuotients.from_admitted live s m.wire m.flag m.d m.w m.z m.pad
      ⟨[],before⟩ a nonunit out t H
  let head := a.receipt.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1+1
  let own := laterOwnedQuotientCost p a.ws.length a.cs.length ys
  have inlet : ChargedSegment (PublicSerialThirdQuotients.tick live) (.prior s)
      (.quotient m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩ (.ready r)) (out++ev)
      (t+head+own) := by
    simpa only [head,own,laterOwnedQuotientCost,rw₀,iw,Nat.add_assoc] using Q
  let O : OwnedAt (C := C) live m before a.ports Y W G :=
    ⟨.prior s,r,ys,last,out++ev,t+head+own,inlet,Hr,clean,monic,hy,Yeq,saved⟩
  let WM : W.Monic := a.w_eq ▸ PublicSquarefreeDivision.monic_dense a.ws
  let GM : G.Monic := a.c_eq ▸ PublicSquarefreeDivision.monic_dense a.cs
  have one : ofDense ([1] : List (ZMod p))=1 := by
    ext n
    cases n <;> simp [ofDense,coeff_one]
  have wp : W≠1 := fun E =>
    nonunit (normalize_eq_one.mpr (isUnit_of_dvd_one (E ▸ EuclideanDomain.gcd_dvd_left W G)))
  obtain ⟨YM,ZM,CM,WY,GY,_,_⟩ := squarefreeFiltrationStep W G WM GM wp
  change Y * (W /ₘ Y)=W at WY
  change Y * (G /ₘ Y)=G at GY
  have Wsum : Y.natDegree+(W /ₘ Y).natDegree=W.natDegree := by
    rw [← natDegree_mul YM.ne_zero ZM.ne_zero,WY]
  have Gsum : Y.natDegree+(G /ₘ Y).natDegree=G.natDegree := by
    rw [← natDegree_mul YM.ne_zero CM.ne_zero,GY]
  have ypos : 0<Y.natDegree := Nat.pos_of_ne_zero
    (fun h => nonunit (eq_one_of_monic_natDegree_zero YM h))
  have Wd : W.natDegree=a.ws.length :=
    (congrArg natDegree a.w_eq).symm.trans (laterKeptDegree a.ws)
  have Gd : G.natDegree=a.cs.length :=
    (congrArg natDegree a.c_eq).symm.trans (laterKeptDegree a.cs)
  have Yd : Y.natDegree=ys.length :=
    (congrArg natDegree Yeq).symm.trans (laterKeptDegree ys)
  have sizing (N : ℕ) (H : max (W.natDegree+1) (G.natDegree+1)≤N) :
      ys.length+1≤N ∧ head≤laterNonunitHeadCap p N ∧ own≤laterOwnedUniformCap p N := by
    have A := (le_max_left (W.natDegree+1) (G.natDegree+1)).trans H
    have B := (le_max_right (W.natDegree+1) (G.natDegree+1)).trans H
    have Yfit : ys.length+1≤N := by omega
    have span : max (a.ws.length+1) (a.cs.length+1)≤N := by
      simpa only [Wd,Gd] using H
    exact ⟨Yfit,laterHead_le p e (a.spanBound.trans (PublicEuclidChain.spanBudget_mono p span)) Yfit ew,
      laterOwned_le (wPrefix := a.ws.length) (cPrefix := a.cs.length)
        ys (by rwa [← Wd]) (by rwa [← Gd]) Yfit⟩
  have writeRows (zs : List (ZMod p)) (can : CanonicalDense zs) (Z : ofDense zs=W /ₘ Y)
      {N : ℕ} (H : W.natDegree+1≤N) : zs.length≤N := by
    have D := ofDense_degree zs can
    rw [Z] at D
    change (W /ₘ Y).natDegree=zs.length-1 at D
    omega
  have D := Prod.mk.inj (inner_step_data W G 3 WM GM wp YM CM)
  by_cases stop : G /ₘ Y=1
  · obtain ⟨q,zs,h,cap,_,hM,Z,E,_,_,C,⟨l,j,row⟩,_,B,U,retired₁,can,_,exactCost⟩ :=
      after_owned_exhausted live m before 3 (writeCost 3+1) (by decide) input O stop hw
    have N : normalize (EuclideanDomain.gcd Y (G /ₘ Y))=1 := by
      rw [stop]
      exact normalize_eq_one.mpr (isUnit_of_dvd_one (EuclideanDomain.gcd_dvd_right _ _))
    have K := Prod.mk.inj (inner_unit_gcd_data Y (G /ₘ Y) 4 YM CM nonunit N)
    simp only [Y] at K
    refine ⟨h,[],l,j,out++ev,cap,U,row,?_,C,?_,(fun no => (no rfl).elim),hM.symm ▸ park_install m q,
      retired₁,(fun no => (no rfl).elim),?_⟩
    · have block := B
      rw [wireAfter_innerBlock _ _ _ _ E] at block
      simpa only [D.1,K.1,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
        using block
    · exact one.trans (D.2.trans (K.2.trans stop)).symm
    · intro N J hn hj
      obtain ⟨Yfit,Hfit,Ofit⟩ := sizing N hn
      have Zfit := writeRows zs can Z ((le_max_left (W.natDegree+1) (G.natDegree+1)).trans hn)
      let B₀ := h.v.block.rest.length
      let K₀ := laterOrdinaryStepCap p N J B₀
      have frame : B₀=(wireAfter 3 (PublicSquarefreeDisposition.useFirst zs) before (ofDense zs)++
          factorFrame (ofDense (ys++[1]),4)).length := by
        simpa only [Z,Yeq] using congrArg (fun w : PackedHead => w.rest.length) B
      have writer : laterExhaustionCost m.pad 3 own 0 before zs ys≤
          laterExhaustionWriterCap p 3 own 0 (max zs.length (ys.length+1)) (width 4) B₀ := by
        rw [frame]
        exact laterExhaustionCost_le_writer m.pad 3 own 0 before zs ys can hw
      have tail := laterExhaustCap_le p (B := B₀) Ofit
        (max_le_iff.mpr ⟨Zfit,Yfit⟩) (show 3+1≤J by omega)
      have step : head+laterExhaustionCost m.pad 3 own 0 before zs ys≤K₀ :=
        (Nat.add_le_add Hfit (writer.trans tail)).trans (le_max_right _ _)
      change cap=laterExhaustionCost m.pad 3 (t+head+own) (writeCost 3+1) before zs ys at exactCost
      have split : cap=t+(writeCost 3+1)+(head+laterExhaustionCost m.pad 3 own 0 before zs ys) := by
        rw [exactCost]
        simp only [laterExhaustionCost]; omega
      rw [split]
      exact Nat.add_le_add_left (step.trans (laterStep_le_repeat G.natDegree K₀)) _
  · obtain ⟨q,zs,_,a',cap,hq,Zeq,aO,E,dec,U,_,admission,exactCost,can⟩ :=
      after_owned_continue live m before 3 (writeCost 3+1) (by decide) input a O nonunit stop hw
    let m' := install m q
    let out₀ := wireAfter 3 (PublicSquarefreeDisposition.useFirst zs) before (ofDense zs)
    have V' : WordBitView (pair m') ⟨[],tagBits 4⟩ := by simpa only [m',pair_install] using hq
    have wp₁ : a'.ws≠[] := by
      intro emp
      have L := a'.w_eq
      rw [emp] at L
      exact nonunit (L.symm.trans one)
    obtain ⟨h,cs,l,j,ev',t',S,row,B,Cword,res,owned,park,retired₁,spare,bound⟩ :=
      later_finishes (C := C) live m' out₀ 4 (by decide) V' a' wp₁ hw
    have K : out₀=before++(innerBlock (W /ₘ Y) 3).flatMap factorFrame := by
      dsimp only [out₀]
      rw [Zeq,wireAfter_innerBlock _ _ _ _ E]
    refine ⟨h,cs,l,j,((out++ev)++a'.events)++ev',cap+t',U.join S,aO ▸ row,?_,Cword,res.trans D.2.symm,owned,(park_install m q).trans park,
        retired₁,(fun nz => (spare nz).mono (Nat.le_of_lt dec)),?_⟩
    · simpa only [D.1,K,List.flatMap_append,List.append_assoc] using B
    · intro N J hn hj
      obtain ⟨Yfit,Hfit,Ofit⟩ := sizing N hn
      have Zfit := writeRows zs can Zeq ((le_max_left (W.natDegree+1) (G.natDegree+1)).trans hn)
      have Gfit : (G /ₘ Y).natDegree+1≤N :=
        (Nat.add_le_add_right (Nat.le_of_lt dec) 1).trans ((le_max_right (W.natDegree+1) (G.natDegree+1)).trans hn)
      have nextFit : max (Y.natDegree+1) ((G /ₘ Y).natDegree+1)≤N :=
        max_le_iff.mpr ⟨by simpa only [Yd] using Yfit,Gfit⟩
      have WYfit : (a'.ws++[1]).length≤N := by
        have D := laterKeptDegree a'.ws
        rw [a'.w_eq] at D
        simpa only [D,List.length_append,List.length_singleton] using
          (le_max_left (Y.natDegree+1) ((G /ₘ Y).natDegree+1)).trans nextFit
      have CYfit : (a'.cs++[1]).length≤N := by
        have D := laterKeptDegree a'.cs
        rw [a'.c_eq] at D
        simpa only [D,List.length_append,List.length_singleton] using
          (le_max_right (Y.natDegree+1) ((G /ₘ Y).natDegree+1)).trans nextFit
      let B₀ := h.v.block.rest.length
      let K₀ := laterOrdinaryStepCap p N J B₀
      have fence : out₀.length≤B₀ := by
        have F := congrArg (fun z : PackedHead => z.rest.length) B
        change B₀=(out₀++_).length at F
        rw [List.length_append] at F
        omega
      have tagFit : width 3≤width J := Nat.succ_le_succ (Nat.log_mono_right (by omega))
      have writer := laterContinuationCost_le_writer m.pad 3 own N (width J) B₀
        before zs a'.ws a'.cs can hw Zfit WYfit CYfit tagFit fence
      have uniform : laterContinuationWriterCap p own N (width J) B₀≤
          laterContinuationWriterCap p (laterOwnedUniformCap p N) N (width J) B₀ := by
        simp only [laterContinuationWriterCap]
        omega
      have step := (Nat.add_le_add Hfit ((writer.trans uniform).trans
        (Nat.le_add_right _ (laterWriterCap p N (width J) B₀)))).trans
        (show laterNonunitHeadCap p N+(laterContinuationWriterCap p (laterOwnedUniformCap p N) N (width J) B₀+
          laterWriterCap p N (width J) B₀)≤K₀ from le_max_right _ _)
      change cap=laterContinuationCost m.pad 3 (t+head+own) (writeCost 3+1) before zs
        (paddedCoefficients zs).length a'.cost at exactCost
      have split : cap=t+(writeCost 3+1)+(head+laterContinuationCost m.pad 3 own 0 before zs
          (paddedCoefficients zs).length
          (PublicSquarefreeGcd.mountedAdmissionCost p (paddedCoefficients (a'.ws++[1])).length
            (paddedCoefficients (a'.cs++[1])).length)) := by
        rw [exactCost,admission]
        simp only [laterContinuationCost]; omega
      have first : cap≤t+(writeCost 3+1)+K₀ := by
        rw [split]
        exact Nat.add_le_add_left step _
      have rank : (G /ₘ Y).natDegree+1≤G.natDegree := Nat.succ_le_of_lt dec
      have tail := bound N J nextFit (by omega)
      calc
        cap+t'≤(t+(writeCost 3+1)+K₀)+((G /ₘ Y).natDegree+1)*K₀ := Nat.add_le_add first tail
        _≤(t+(writeCost 3+1)+K₀)+G.natDegree*K₀ := Nat.add_le_add_left (Nat.mul_le_mul_right _ rank) _
        _=t+(writeCost 3+1)+(G.natDegree+1)*K₀ := by
          simp only [Nat.add_mul,Nat.one_mul,Nat.add_comm,Nat.add_assoc]

private theorem on_admitted_third (live : Lanes) (s z : PublicSerialThirdAdmission.State C k)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialThirdAdmission.tick live) s z out t) :
    ChargedSegment (PublicSerialThirdQuotients.tick live) (.prior s) (.prior z) out t := by
  let ready : PublicSerialThirdAdmission.State C k → Bool := fun q =>
    match q with
    | .next (.gcd _ _ _ _ _ _ _ (.ready _)) => true
    | _ => false
  have idle (q : PublicSerialThirdAdmission.State C k) (h : ready q=true) :
      PublicSerialThirdAdmission.tick live q=(q,[]) := by
    cases q with
    | next q =>
      cases q with
      | gcd wire flag d w z pad earlier f => cases f <;> first | rfl | cases h
      | _ => cases h
    | _ => cases h
  have go (q : PublicSerialThirdAdmission.State C k) (h : ready q=false) :
      PublicSerialThirdQuotients.tick live (.prior q) =
        (.prior ((PublicSerialThirdAdmission.tick live q).1),
          (PublicSerialThirdAdmission.tick live q).2) := by
    cases q with
    | next q =>
      cases q with
      | gcd wire flag d w z pad earlier f => cases f <;> first | rfl | cases h
      | _ => rfl
    | _ => rfl
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch ready
    (PublicSerialThirdAdmission.tick live) (PublicSerialThirdQuotients.tick live)
    PublicSerialThirdQuotients.State.prior idle go n s z out N
  exact ⟨j,hj.trans hn,J⟩

private theorem right_factor_degree {p : ℕ} [Fact p.Prime] {Y R G : (ZMod p)[X]}
    (factor : Y*R=G) (monic : G.Monic) : R.natDegree≤G.natDegree :=
  Polynomial.natDegree_le_of_dvd ⟨Y,factor.symm.trans (mul_comm Y R)⟩ monic.ne_zero

/-- The filtration's initial divisor is a literal factor of the mounted
monic input. Its degree can use that input's original prefix ceiling. -/
theorem initializer_spare_degree {p : ℕ} [Fact p.Prime] (fs : List (ZMod p)) :
    (squarefreeInitialize p (ofDense (fs++[1]))
      (PublicSquarefreeDivision.monic_dense fs)).c.natDegree≤fs.length := by
  let f := ofDense (fs++[1])
  let mf := PublicSquarefreeDivision.monic_dense fs
  let init := squarefreeInitialize p f mf
  have D : f.natDegree=fs.length := by
    change (ofDense (fs++[1])).natDegree=fs.length
    rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept fs (1 : ZMod p) one_ne_zero)]
    simp
  exact (right_factor_degree init.reconstruct mf).trans D.le

private theorem kept_nonempty_ne_one {p : ℕ} [Fact p.Prime] {xs : List (ZMod p)}
    (nonempty : xs≠[]) : ofDense (xs++[1])≠1 := by
  intro h
  have d := laterKeptDegree xs
  rw [h,natDegree_one] at d
  exact nonempty (List.length_eq_zero_iff.mp d.symm)

/-- The nonunit third arm of the already admitted second filtration pair.
A unit at either solve, or exhaustion at the second step, does not take it. -/
def TagThreeNonunit {p : ℕ} [Fact p.Prime] (W G : (ZMod p)[X]) : Prop :=
  let Y := normalize (EuclideanDomain.gcd W G)
  let R := G /ₘ Y
  Y≠1 ∧ R≠1 ∧ normalize (EuclideanDomain.gcd Y R)≠1

/-- The actual second-to-third admission segment and the bound of its
original continuation. The admission budget is already part of `cap`. -/
def TagThreeNonunitCharge {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (n : PublicSerialNextLayer.State C k) (W G : (ZMod p)[X]) (h : Carry k) (cap : ℕ)
    (extra : ℕ → Prop := fun _ => True) : Prop :=
  ∃ (before : List PackedCell) (entry : PublicSquarefreeGcd.State)
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G) (events : List Bool) (admit : ℕ),
    ChargedSegment (PublicSerialThirdAdmission.tick live) (.prior (.prior n))
      (.next (.gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩
        (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩))) events admit ∧
    (∀ N J : ℕ, max (W.natDegree+1) (G.natDegree+1)≤N → 3+G.natDegree≤J →
      cap≤admit+(writeCost 3+1)+(G.natDegree+1)*laterOrdinaryStepCap p N J h.v.block.rest.length) ∧
    extra admit

/-- Finish the actual already reached second admission. Only one second
solve is performed. Its true nonunit return supplies the same frame and
one residual scan for either the terminal append or the third admission. -/
theorem mounted_second_finishes {p : ℕ} [Fact p.Prime] (live : Lanes) (m : Meta k)
    (before : List PackedCell) (blank : PublicHigherCutoffScale.TagPairBlank m.z)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G) (wp : a.ws≠[])
    (hw : width p=rawWidth p+m.pad.toNat) :
    let n : PublicSerialNextLayer.State C k := .gcd m.wire m.flag m.d m.w m.z m.pad ⟨[],before⟩
      (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩)
    let sem := squarefreeInner W G 2 (a.w_eq ▸ PublicSquarefreeDivision.monic_dense a.ws)
      (a.c_eq ▸ PublicSquarefreeDivision.monic_dense a.cs)
    ∃ (complete : Bool) (h : Carry k) (cs : List (ZMod p))
      (l : ConductorLiveAccumulation.Layout) (j : ℕ) (events : List Bool) (cap : ℕ),
      ChargedSegment (tick live) (nextLayerEntry n) (if complete then .innerComplete h else .innerDone h) events cap ∧
      h.v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j ∧
      h.v.block=⟨[],before++sem.emitted.flatMap factorFrame⟩ ∧
      h.v.keep.nextC=bank (cs++[1]) ∧ ofDense (cs++[1])=sem.residual ∧
      (complete=true → cs=[] ∧ h.v.count=⟨[],[]⟩ ∧ PublicHigherCutoffScale.TagPairBlank h.m.z) ∧
      (cs≠[] → h.exit=.done ∧ h.v.keep.y=bank ([1] : List (ZMod p)) ∧
        RetirementWords h.v ∧ (∃ u : ZMod p, h.extra=bank [u]) ∧ RetiredPairMeasured h) ∧
      OffTagBank m.z h.m.z ∧ (complete=false → RetiredOutput h) ∧
      (cs≠[] → PublicEuclidChain.UnitRetiredFits p G.natDegree h.v.keep.spare h.v.keep.b) ∧
      (¬TagThreeNonunit W G ∨
        TagThreeNonunit W G ∧ complete=false ∧ TagThreeNonunitCharge live m n
          (normalize (EuclideanDomain.gcd W G)) (G /ₘ normalize (EuclideanDomain.gcd W G)) h cap) := by
  intro n sem
  have I : ChargedSegment (PublicSerialNextLayer.tick live) n n [] 0 := ⟨0,by decide,rfl⟩
  let WM : W.Monic := a.w_eq ▸ PublicSquarefreeDivision.monic_dense a.ws
  let GM : G.Monic := a.c_eq ▸ PublicSquarefreeDivision.monic_dense a.cs
  have DW : W.natDegree=a.ws.length := by
    calc
      W.natDegree=(ofDense (a.ws++[1])).natDegree := congrArg Polynomial.natDegree a.w_eq.symm
      _=a.ws.length := by
        rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept a.ws (1 : ZMod p) one_ne_zero)]
        simp
  have W₁ : W≠1 := by
    intro e
    have E := (congrArg Polynomial.natDegree e).symm.trans DW
    exact wp (List.length_eq_zero_iff.mp (by simpa using E.symm))
  let Y := normalize (EuclideanDomain.gcd W G)
  let R := G /ₘ Y
  by_cases unit : Y=1
  · obtain ⟨v,u,S,_,_,V,C,_,B,stamp,⟨l,j,row⟩,spare⟩ :=
      second_unit_finishes_with_spare live m n before a wp unit hw [] 0 I
    have D := Prod.mk.inj (inner_unit_gcd_data W G 2 WM GM W₁ unit)
    refine ⟨false,⟨m,bank [u],v,.done⟩,a.cs,l,j,[],_,S,row,?_,C,a.c_eq.trans D.2.symm,
      (fun h => nomatch h),(fun _ => ⟨rfl,V,stamp,⟨u,rfl⟩,⟨[],blank,Nat.zero_le _⟩⟩),OffTagBank.refl m.z,
      (fun _ => ⟨rfl,stamp.1,⟨[],blank,Nat.zero_le _⟩⟩),fun _ => spare,
      Or.inl (fun arm => arm.1 unit)⟩
    simpa only [sem,D.1,List.flatMap_cons,List.flatMap_nil,List.append_nil] using B
  have Yd : normalize (EuclideanDomain.gcd (ofDense (a.ws++[1])) (ofDense (a.cs++[1])))=Y := by
    rw [a.w_eq,a.c_eq]
  have noUnit : normalize (EuclideanDomain.gcd (ofDense (a.ws++[1])) (ofDense (a.cs++[1])))≠1 :=
    fun h => unit (Yd.symm.trans h)
  obtain ⟨r,v,ys,zs,_,_,_,ev,S,run,keep,Zv,tags,Count,clean,yp,Yeq,⟨last,saved⟩,B⟩ :=
    PublicSerialSecondLayer.serial_nonunit_second_layer live n m.wire m.flag m.d m.w m.z m.pad before
      a.ports a.ws a.cs a.receipt a.auth (a.gcd_eq.trans Yd.symm) noUnit hw [] 0 I
  rw [clean,List.nil_append] at S
  rw [Yd] at Yeq
  rw [Yd,a.w_eq] at B
  obtain ⟨YM,_,RM,_,YR,_,_⟩ := squarefreeFiltrationStep W G WM GM W₁
  have residualDegree : R.natDegree≤G.natDegree := right_factor_degree YR GM
  have D := Prod.mk.inj (inner_step_data W G 2 WM GM W₁ YM RM)
  have Demit : sem.emitted=innerBlock (W /ₘ Y) 2++(squarefreeInner Y R 3 YM RM).emitted := D.1
  have Dres : sem.residual=(squarefreeInner Y R 3 YM RM).residual := D.2
  let block₂ := before++(PublicSquarefreeLayerTwoWire.optionalBlock (W /ₘ Y)).flatMap factorFrame
  have blockEq : block₂=before++(innerBlock (W /ₘ Y) 2).flatMap factorFrame := rfl
  have one : ofDense ([1] : List (ZMod p))=1 := by
    ext i
    cases i <;> simp [ofDense,coeff_one]
  obtain ⟨rows,canonical,word,poly⟩ := run.nextC
  have polyR : ofDense rows=R := by rwa [Yd,a.c_eq] at poly
  obtain ⟨cs,hcs⟩ := PublicSquarefreeGcd.leading_one_words rows (polyR.symm ▸ RM)
    (ofDense_degree rows canonical)
  have Cs : v.keep.nextC=bank (cs++[1]) := by
    rw [keep]; exact (by rwa [hcs] at word)
  have Ceq : ofDense (cs++[1])=R := by rwa [hcs] at polyR
  have V : v.keep.y=bank (ys++[1]) := by simp only [keep,PublicSquarefreeLayerFrame.parked,saved,PublicQuotientComplete.saved]
  have row : v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports last.layout last.pos := by
    simp only [keep,PublicSquarefreeLayerFrame.parked,saved,PublicQuotientComplete.saved]
  have Bone : v.keep.b=PublicQuotientComplete.oneWord p := by
    simp only [keep,PublicSquarefreeLayerFrame.parked,saved,PublicQuotientComplete.saved]
  have spare : v.keep.spare=⟨[],[]⟩ := by
    simp only [keep,PublicSquarefreeLayerFrame.parked,clean,PublicRemainderSecond.blank]
  obtain ⟨zRows,_,zWord,_⟩ := run.z
  have pre : PublicSquarefreeLayerTwo.preflight v=true := by
    simp [PublicSquarefreeLayerTwo.preflight,PublicSquarefreeGcd.virgin,
      spare,Count,Zv,zWord,V,Cs,Bone,bank,PublicQuotientComplete.oneWord]
  by_cases cp : cs=[]
  · have Rone : R=1 := by simpa [cp,one] using Ceq.symm
    have cv : v.keep.nextC=bank ([1] : List (ZMod p)) := by simpa [cp] using Cs
    obtain ⟨S',_⟩ := PublicSerialThirdAdmission.finish_from_second live (.prior n)
      m.wire m.flag m.d m.w m.z m.pad hw v block₂ ys yp V cv B Count pre tags ev _ S
    let r' : F := ⟨PublicSerialThirdAdmission.terminalPark v,v.keep.y,⟨(natFrame 3).reverse,[]⟩,
      ⟨[],block₂++factorFrame (ofDense (ys++[1]),3)⟩,⟨[],[]⟩⟩
    have T := finish_earlier live _ _ _ ev _ (on_admitted_third live _ _ ev _ S')
      (EarlierEnd.secondExhausted m r' v.tags)
    have U : normalize (EuclideanDomain.gcd Y R)=1 := by
      rw [Rone]; exact normalize_eq_one.mpr (isUnit_of_dvd_one (EuclideanDomain.gcd_dvd_right _ _))
    have D₃ := Prod.mk.inj (inner_unit_gcd_data Y R 3 YM RM unit U)
    refine ⟨true,⟨m,v.tags,r',.done⟩,[],last.layout,last.pos,ev,_,T,row,?_,cv,?_,
      (fun _ => ⟨rfl,rfl,blank⟩),(fun hn => (hn rfl).elim),OffTagBank.refl m.z,
      (fun e => nomatch e),fun hn => (hn rfl).elim,Or.inl (fun arm => arm.2.1 Rone)⟩
    · change r'.block=_
      simp only [r',blockEq,Yeq,Demit,D₃.1,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    · exact one.trans (Dres.trans (D₃.2.trans Rone)).symm
  have tag : TagInput m C 3 (writeCost 3+1) := .first rfl blank
  obtain ⟨a₃,aO,aY,aC,A,_⟩ := PublicSerialThirdAdmission.admit_from_second live (.prior n)
    m.wire m.flag m.d m.w m.z m.pad v a.ports last.layout last.pos ys cs yp cp row Bone V Cs pre tags a.auth ev _ S
  let n₃ (xs ys : List (ZMod p)) : PublicSerialNextLayer.State C k := .gcd m.wire m.flag m.d m.w m.z m.pad
    ⟨[],block₂⟩ (.run (.prior a₃.chain) ⟨bank (xs++[1]),bank (ys++[1])⟩)
  have N : n₃ ys cs=n₃ a₃.ws a₃.cs := by rw [aY,aC]
  rw [B] at A
  change ChargedSegment (PublicSerialThirdAdmission.tick live) (.prior (.prior n))
    (.next (n₃ ys cs)) (ev++a₃.events) _ at A
  rw [N] at A
  by_cases u : normalize (EuclideanDomain.gcd (ofDense (ys++[1])) (ofDense (cs++[1])))=1
  · obtain ⟨q,b,h,word,hM,e,_,_,y,c,⟨l,j,Hrow⟩,count,tagWord,block,exit,T,fit⟩ :=
      first_unit_finishes_with_spare live m block₂ tag a₃ u (by rwa [aY]) hw
    have spare : PublicEuclidChain.UnitRetiredFits p R.natDegree h.v.keep.spare h.v.keep.b := by
      simpa only [Ceq] using fit
    have P := before_prior_inlet live _ _ _ _ (on_admitted_third live _ _ _ _ A)
    change ChargedSegment (tick live) (nextLayerEntry n)
      (wrapThird m ⟨[],block₂⟩ (.run (.prior a₃.chain) ⟨bank (a₃.ws++[1]),bank (a₃.cs++[1])⟩))
      (ev++a₃.events) _ at P
    have both := P.join T
    have D₃ := Prod.mk.inj (inner_unit_gcd_data Y R 3 YM RM unit (by rwa [Yeq,Ceq] at u))
    refine ⟨false,h,cs,l,j,ev++a₃.events,_,by simpa using both,
      aO ▸ Hrow,?_,?_,Ceq.trans (Dres.trans D₃.2).symm,(fun e => nomatch e),
      (fun _ => ⟨exit,y,⟨count,Or.inr ⟨3,by decide,tagWord⟩⟩,⟨b,e⟩,
        retiredPairMeasured_at_frame h m q block₂ _ 3 hM word block⟩),hM.symm ▸ park_install m q,
      (fun _ => ⟨exit,count,retiredPairMeasured_at_frame h m q block₂ _ 3 hM word block⟩),
      fun _ => spare.mono residualDegree,
      Or.inl (fun arm => arm.2.2 (by simpa only [Yeq,Ceq] using u))⟩
    · simpa only [Demit,D₃.1,Yeq,blockEq,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.append_assoc] using block
    · rwa [aC] at c
  · obtain ⟨h,rs,l,j,out,cap,T,Hrow,Block,Cword,Cval,tail,park,retired,fit,bound⟩ :=
      first_nonunit_finishes live m (.prior (.prior n)) block₂ tag a₃ u hw _ _ A
    have bill : TagThreeNonunitCharge live m n (ofDense (ys++[1])) (ofDense (cs++[1])) h cap :=
      ⟨block₂,_,a₃,ev++a₃.events,_,A,bound,True.intro⟩
    have entered : TagThreeNonunit W G :=
      ⟨unit,(fun h => kept_nonempty_ne_one cp (Ceq.trans h)),
        fun h => u (by simpa only [Yeq,Ceq] using h)⟩
    have outputs (X P X' P' : (ZMod p)[X]) (x : X.Monic) (p₀ : P.Monic)
        (x' : X'.Monic) (p₀' : P'.Monic) (hx : X=X') (hp : P=P') :
        ((squarefreeInner X P 3 x p₀).emitted,(squarefreeInner X P 3 x p₀).residual) =
        ((squarefreeInner X' P' 3 x' p₀').emitted,(squarefreeInner X' P' 3 x' p₀').residual) := by
      subst X' P'
      rfl
    have D₃ := Prod.mk.inj (outputs _ _ Y R
      (a₃.w_eq ▸ PublicSquarefreeDivision.monic_dense a₃.ws)
      (a₃.c_eq ▸ PublicSquarefreeDivision.monic_dense a₃.cs) YM RM Yeq Ceq)
    refine ⟨false,h,rs,l,j,out,cap,T,aO ▸ Hrow,?_,Cword,?_,(fun e => nomatch e),tail,park,
      (fun _ => retired),?_,Or.inr ⟨entered,rfl,by simpa only [Yeq,Ceq] using bill⟩⟩
    · simpa only [Demit,← D₃.1,blockEq,List.flatMap_append,List.append_assoc] using Block
    · exact Cval.trans (D₃.2.trans Dres.symm)
    · intro nz
      have spare : PublicEuclidChain.UnitRetiredFits p R.natDegree h.v.keep.spare h.v.keep.b := by
        simpa only [Ceq] using fit nz
      exact spare.mono residualDegree

private theorem finish_initial_unit_frame (live : Lanes) (m : Meta k)
    (s : PublicSerialIngress.FirstBlockState C k) (v : F) (extra : PackedHead)
    (events : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialIngress.serialFirstBlockTick live) s
      (.unitBlock m.wire m.flag m.d m.w m.z m.pad (.ready v)) events t) :
    ChargedSegment (tick live) (firstStart (.prior s) extra)
      (.innerComplete ⟨m,extra,v,.done⟩) events (t+1) := by
  let wrap (q : PublicSerialIngress.FirstBlockState C k) := firstStart (.prior q) extra
  let ready : PublicSerialIngress.FirstBlockState C k → Bool := fun q =>
    match q with
    | .unitBlock _ _ _ _ _ _ (.ready _) => true
    | .inner _ _ _ _ _ (.ready _) => true
    | _ => false
  have idle (q : PublicSerialIngress.FirstBlockState C k) (h : ready q=true) :
      PublicSerialIngress.serialFirstBlockTick live q=(q,[]) := by
    cases q with
    | unitBlock wire flag d w z pad f => cases f <;> first | rfl | cases h
    | inner wire flag d w z f => cases f <;> first | rfl | cases h
    | prior => cases h
  have go (q : PublicSerialIngress.FirstBlockState C k) (h : ready q=false) :
      tick live (wrap q) =
        (wrap ((PublicSerialIngress.serialFirstBlockTick live q).1),
          (PublicSerialIngress.serialFirstBlockTick live q).2) := by
    cases q with
    | unitBlock wire flag d w z pad f => cases f <;> first | rfl | cases h
    | inner wire flag d w z f => cases f <;> first | rfl | cases h
    | prior => rfl
  let r : PublicSerialIngress.FirstBlockState C k :=
    .unitBlock m.wire m.flag m.d m.w m.z m.pad (.ready v)
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch ready
    (PublicSerialIngress.serialFirstBlockTick live) (tick live) wrap idle go n s r events N
  have P : ChargedSegment (tick live) (wrap s) (wrap r) events t := ⟨j,hj.trans hn,J⟩
  have T : ChargedSegment (tick live) (wrap r) (.innerComplete ⟨m,extra,v,.done⟩) [] 1 :=
    ⟨1,by decide,rfl⟩
  simpa only [List.append_nil] using P.join T

private theorem inner_outputs_congr {p : ℕ} [Fact p.Prime] (tag : ℕ)
    {W G Y R : (ZMod p)[X]} (WM : W.Monic) (GM : G.Monic) (YM : Y.Monic) (RM : R.Monic)
    (ew : W=Y) (eg : G=R) :
    ((squarefreeInner W G tag WM GM).emitted,(squarefreeInner W G tag WM GM).residual) =
      ((squarefreeInner Y R tag YM RM).emitted,(squarefreeInner Y R tag YM RM).residual) := by
  subst Y R
  rfl


/-- The exact nonunit-third applicability test measured from the first
filtration pair, not from an arbitrary returned block. -/
def OrdinaryTagThreeNonunit {p : ℕ} [Fact p.Prime] (W G : (ZMod p)[X]) : Prop :=
  let Y := normalize (EuclideanDomain.gcd W G)
  let R := G /ₘ Y
  Y≠1 ∧ R≠1 ∧ TagThreeNonunit Y R

/-- The old first leg and the old second-to-finish leg on their common
physical boundary, with the tag-three bound attached to the latter only. -/
def OrdinaryTagThreeNonunitCharge {p : ℕ} [Fact p.Prime] (live : Lanes)
    (W G : (ZMod p)[X]) (start stop : State C k) (h : Carry k)
    (events : List Bool) (cap : ℕ) (extra : ℕ → ℕ → Prop := fun _ _ => True) : Prop :=
  ∃ (m : Meta k) (n : PublicSerialNextLayer.State C k)
    (pre post : List Bool) (first second : ℕ),
    stop=.innerDone h ∧ events=pre++post ∧ cap=first+second ∧
    ChargedSegment (tick live) start (nextLayerEntry n) pre first ∧
    ChargedSegment (tick live) (nextLayerEntry n) (.innerDone h) post second ∧
    let Y := normalize (EuclideanDomain.gcd W G)
    let R := G /ₘ Y
    let Y₂ := normalize (EuclideanDomain.gcd Y R)
    TagThreeNonunitCharge live m n Y₂ (R /ₘ Y₂) h second (extra first)

/-- The nonunit initializer's actual first admission needs no raw front
end. The original first and second receipts give the entire ordinary
pass, with the old degree-decreasing continuation for later tags. -/
theorem mounted_ordinary_after_admission_with_park {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialIngress.FirstBlockState C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (blank : PublicHigherCutoffScale.TagPairBlank z)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G) (wp : a.ws≠[])
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialIngress.serialFirstBlockTick live) s
      (.inner wire flag d w z (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩)) out t) :
    let sem := squarefreeInner W G 1 (a.w_eq ▸ PublicSquarefreeDivision.monic_dense a.ws)
      (a.c_eq ▸ PublicSquarefreeDivision.monic_dense a.cs)
    ∃ (last : State C k) (carry : Carry k) (l : ConductorLiveAccumulation.Layout) (j : ℕ) (events : List Bool) (cap : ℕ),
      ChargedSegment (tick live) (firstStart (.prior s) ⟨[],[]⟩) last events cap ∧
      carry.v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j ∧
      carry.v.block=⟨[],sem.emitted.flatMap factorFrame⟩ ∧
      ((last=.innerComplete carry ∧ sem.residual=1 ∧ carry.v.keep.nextC=bank ([1] : List (ZMod p)) ∧
          carry.v.count=⟨[],[]⟩ ∧ PublicHigherCutoffScale.TagPairBlank carry.m.z) ∨
        ∃ cs : List (ZMod p), last=.innerDone carry ∧
          carry.v.keep.nextC=bank (cs++[1]) ∧ ofDense (cs++[1])=sem.residual ∧
          (cs≠[] → carry.exit=.done ∧ carry.v.keep.y=bank ([1] : List (ZMod p)) ∧
            RetirementWords carry.v ∧ RetiredPairMeasured carry ∧
            PublicEuclidChain.UnitRetiredFits p G.natDegree carry.v.keep.spare carry.v.keep.b)) ∧ OffTagBank z carry.m.z ∧
      (last=.innerDone carry → RetiredOutput carry) ∧
      (¬OrdinaryTagThreeNonunit W G ∨
        OrdinaryTagThreeNonunit W G ∧ OrdinaryTagThreeNonunitCharge live W G (firstStart (.prior s) ⟨[],[]⟩)
          last carry events cap) := by
  intro sem
  let m : Meta k := ⟨wire,flag,d,w,z,decide (p=2)⟩
  let extra : PackedHead := ⟨[],[]⟩
  let WM : W.Monic := a.w_eq ▸ PublicSquarefreeDivision.monic_dense a.ws
  let GM : G.Monic := a.c_eq ▸ PublicSquarefreeDivision.monic_dense a.cs
  let Y := normalize (EuclideanDomain.gcd W G)
  let R := G /ₘ Y
  have one : ofDense ([1] : List (ZMod p))=1 := by
    ext i
    cases i <;> simp [ofDense,coeff_one]
  have W₁ : W≠1 := by
    intro E
    have D := ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept a.ws (1 : ZMod p) one_ne_zero)
    have L := (congrArg natDegree (a.w_eq.trans E)).trans natDegree_one
    exact wp (List.length_eq_zero_iff.mp (by simpa using D.symm.trans L))
  have step := mounted_first_admission_with_spare live s wire flag d w z a wp out t H
  rcases step with ⟨v,cap,u,J,V,Cword,Bout,stamp,⟨l,j,row⟩,spare⟩ | tail
  · have D := Prod.mk.inj (inner_unit_gcd_data W G 1 WM GM W₁ u)
    refine ⟨_,⟨m,extra,v,.done⟩,l,j,_,cap,J,row,?_,
      Or.inr ⟨a.cs,rfl,Cword,a.c_eq.trans D.2.symm,fun _ => ⟨rfl,V,stamp,⟨[],blank,Nat.zero_le _⟩,spare⟩⟩,OffTagBank.refl z,
      (fun _ => ⟨rfl,stamp.1,⟨[],blank,Nat.zero_le _⟩⟩),Or.inl (fun arm => arm.1 u)⟩
    change v.block=⟨[],(squarefreeInner W G 1 WM GM).emitted.flatMap factorFrame⟩
    simpa only [D.1,List.flatMap_cons,List.flatMap_nil,List.append_nil] using Bout
  obtain ⟨YM,RM,eqStep⟩ := PublicSquarefreeFirst.first_inner_data W G WM GM W₁
  have Eq := Prod.mk.inj eqStep
  have em : sem.emitted=PublicSquarefreeFirst.firstBlock (W /ₘ Y)++
      (squarefreeInner Y R 2 YM RM).emitted := Eq.1
  have rem : sem.residual=(squarefreeInner Y R 2 YM RM).residual := Eq.2
  rcases tail with ⟨v,ev',cap,y₁,r₁,J,Cword,Bout,count,⟨l,j,row⟩⟩ |
    ⟨v,ev',us,gs',a₂,cap,up,cp,aY,_,aO₂,Yeq,Ceq,Bout,_,J⟩
  · have unit₂ : normalize (EuclideanDomain.gcd Y R)=1 := by
      rw [show R=1 from r₁]
      exact normalize_eq_one.mpr (isUnit_of_dvd_one (EuclideanDomain.gcd_dvd_right _ _))
    have D₂ := Prod.mk.inj (inner_unit_gcd_data Y R 2 YM RM y₁ unit₂)
    refine ⟨_,⟨m,extra,v,.done⟩,l,j,_,cap,J,row,?_,Or.inl ⟨rfl,rem.trans (D₂.2.trans r₁),Cword,count,blank⟩,
      OffTagBank.refl z,(fun h => nomatch h),Or.inl (fun arm => arm.2.1 r₁)⟩
    simpa only [em,D₂.1,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      PublicSquarefreeLayerFrame.semanticBlocks] using Bout
  · let before := (PublicSquarefreeFirst.firstBlock (W /ₘ Y)).flatMap factorFrame
    have J' := mounted_second_finishes (C := C) live m before blank a₂ (aY.symm ▸ up)
      (PublicSerialIngress.squarefree_output_width p)
    obtain ⟨done,carry,cs,l,j,ev₂,cap₂,T,row,B₂,Cword,Cval,complete,retained,park,retired,fit,paid⟩ := J'
    have transport := Prod.mk.inj (inner_outputs_congr 2
      (a₂.w_eq ▸ PublicSquarefreeDivision.monic_dense a₂.ws)
      (a₂.c_eq ▸ PublicSquarefreeDivision.monic_dense a₂.cs) YM RM Yeq Ceq)
    change ChargedSegment (tick live) (firstStart (.prior s) extra)
      (nextLayerEntry (.gcd m.wire m.flag m.d m.w m.z m.pad v.block
        (.run (.prior a₂.chain) ⟨bank (a₂.ws++[1]),bank (a₂.cs++[1])⟩))) _ _ at J
    rw [Bout] at J
    have joinRun := J.join T
    have blocks : carry.v.block=⟨[],sem.emitted.flatMap factorFrame⟩ := by
      have Emit := em.trans (congrArg ((PublicSquarefreeFirst.firstBlock (W /ₘ Y)) ++ ·) transport.1.symm)
      rw [Emit,List.flatMap_append]
      exact B₂
    have residual : ofDense (cs++[1])=sem.residual := Cval.trans (transport.2.trans rem.symm)
    refine ⟨_,carry,l,j,_,_,joinRun,aO₂ ▸ row,blocks,?_,park,?_,?_⟩
    · cases done
      · exact Or.inr ⟨cs,rfl,Cword,residual,fun h =>
          ⟨(retained h).1,(retained h).2.1,(retained h).2.2.1,(retained h).2.2.2.2,by
            have rel := (squarefreeFiltrationStep W G WM GM W₁).2.2.2.2.1
            have degree := right_factor_degree rel GM
            have spare : PublicEuclidChain.UnitRetiredFits p R.natDegree carry.v.keep.spare carry.v.keep.b := by
              simpa only [Ceq] using fit h
            exact spare.mono degree⟩⟩
      · obtain ⟨csnil,count,blank'⟩ := complete rfl
        rw [csnil,List.nil_append] at residual Cword
        exact Or.inl ⟨rfl,residual.symm.trans one,Cword,count,blank'⟩
    · cases done
      · exact fun _ => retired rfl
      · intro h
        cases h
    · rcases paid with early | ⟨entered,notDone,meter⟩
      · have early' : ¬TagThreeNonunit Y R := by simpa only [Yeq,Ceq] using early
        exact Or.inl (fun arm => early' arm.2.2)
      · have entered' : TagThreeNonunit Y R := by simpa only [Yeq,Ceq] using entered
        have arm : OrdinaryTagThreeNonunit W G :=
          ⟨(fun h => kept_nonempty_ne_one up (Yeq.trans h)),
            (fun h => kept_nonempty_ne_one cp (Ceq.trans h)),entered'⟩
        let n₂ : PublicSerialNextLayer.State C k := .gcd m.wire m.flag m.d m.w m.z m.pad
          ⟨[],before⟩ (.run (.prior a₂.chain) ⟨bank (a₂.ws++[1]),bank (a₂.cs++[1])⟩)
        refine Or.inr ⟨arm,m,n₂,(out++ev')++a₂.events,ev₂,
          cap+(PublicSquarefreeLayerTwo.prepBudget v+a₂.cost),cap₂,?_,rfl,rfl,J,?_,?_⟩
        · simp only [notDone,Bool.false_eq_true,ite_false]
        · simpa only [notDone,Bool.false_eq_true,ite_false] using T
        · change TagThreeNonunitCharge live m n₂ (normalize (EuclideanDomain.gcd Y R))
            (R /ₘ normalize (EuclideanDomain.gcd Y R)) carry cap₂
          simpa only [Yeq,Ceq] using meter

theorem mounted_ordinary_after_admission {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialIngress.FirstBlockState C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (blank : PublicHigherCutoffScale.TagPairBlank z)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G) (wp : a.ws≠[])
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialIngress.serialFirstBlockTick live) s
      (.inner wire flag d w z (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩)) out t) :
    let sem := squarefreeInner W G 1 (a.w_eq ▸ PublicSquarefreeDivision.monic_dense a.ws)
      (a.c_eq ▸ PublicSquarefreeDivision.monic_dense a.cs)
    ∃ (last : State C k) (carry : Carry k) (l : ConductorLiveAccumulation.Layout) (j : ℕ) (events : List Bool) (cap : ℕ),
      ChargedSegment (tick live) (firstStart (.prior s) ⟨[],[]⟩) last events cap ∧
      carry.v.keep.row=PublicQuotientComplete.bankRow (p := p) a.ports l j ∧
      carry.v.block=⟨[],sem.emitted.flatMap factorFrame⟩ ∧
      ((last=.innerComplete carry ∧ sem.residual=1 ∧ carry.v.keep.nextC=bank ([1] : List (ZMod p)) ∧
          carry.v.count=⟨[],[]⟩) ∨
        ∃ cs : List (ZMod p), last=.innerDone carry ∧
          carry.v.keep.nextC=bank (cs++[1]) ∧ ofDense (cs++[1])=sem.residual ∧
          (cs≠[] → carry.exit=.done ∧ carry.v.keep.y=bank ([1] : List (ZMod p)) ∧
            RetirementWords carry.v ∧ RetiredPair carry.m)) := by
  obtain ⟨last,h,l,j,events,cap,run,row,blocks,shape,_,_,_⟩ :=
    mounted_ordinary_after_admission_with_park live s wire flag d w z blank a wp out t H
  refine ⟨last,h,l,j,events,cap,run,row,blocks,?_⟩
  rcases shape with ⟨complete,residual,word,count,_⟩ | ⟨cs,done,word,residual,retired⟩
  · exact Or.inl ⟨complete,residual,word,count⟩
  · refine Or.inr ⟨cs,done,word,residual,?_⟩
    intro nonempty
    obtain ⟨exit,unit,words,pair,_⟩ := retired nonempty
    exact ⟨exit,unit,words,pair.forget⟩

/-- The actual positive-derivative raw wire completes its ordinary
squarefree pass. The original blank initial-unit reserve is distinct
from the encoded unit left by an exhausted inner filtration. -/
theorem serial_raw_positive_ordinary {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let fs := PublicQuotientRaw.normPrefix pre lead
    let F₀ := ofDense (fs++[1])
    let init := squarefreeInitialize p F₀ (PublicSquarefreeDivision.monic_dense fs)
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let s : PublicSerialIngress.FirstBlockState C k := .prior
      (.prior (.prior (PublicSerialIngress.serialShapeStart (PublicSerialIngress.wire ps raw) a b work))
        ⟨[],[]⟩) ⟨[],[]⟩
    ∃ (e : List Bool) (r₀ : PublicHigherNormalizeRows.Row) (z : WiredSchoolbookState k (Fin 6))
      (last : State C k) (carry : Carry k) (l : ConductorLiveAccumulation.Layout) (j : ℕ)
      (events : List Bool) (cap : ℕ),
      let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧ PublicHigherCutoffScale.TagPairBlank z ∧
      PublicHigherCutoffScale.RetainedScaleWithin C carry.m.z (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) ∧
      ChargedSegment (tick live) (firstStart (.prior s) ⟨[],[]⟩) last events cap ∧
      carry.v.keep.row=PublicQuotientComplete.bankRow (p := p) O l j ∧
      carry.v.block=⟨[],sem.emitted.flatMap factorFrame⟩ ∧
      ((last=.innerComplete carry ∧ sem.residual=1 ∧
        (carry.v.keep.nextC=⟨[],[]⟩ ∨ carry.v.keep.nextC=bank ([1] : List (ZMod p)))) ∨
        ∃ cs : List (ZMod p), last=.innerDone carry ∧
          carry.v.keep.nextC=bank (cs++[1]) ∧ ofDense (cs++[1])=sem.residual ∧
          (cs≠[] → carry.exit=.done ∧ carry.v.keep.y=bank ([1] : List (ZMod p)) ∧
            RetirementWords carry.v ∧ RetiredPair carry.m ∧
            PublicEuclidChain.UnitRetiredFits p pre.length carry.v.keep.spare carry.v.keep.b)) := by
  intro raw ps fs F₀ init sem s
  obtain ⟨e,r₀,events,xs,ys,z,_,_,_,_,origin,blank,scale,rawRun⟩ :=
    PublicSerialIngress.serial_raw_positive_first_admission (C := C) live hC pre lead h hl positive
      a b work X Y B hWork hCap hBank
  let wireH : WordHead := ⟨[],PublicSerialIngress.wire ps raw⟩
  let flag := PrimeFieldFactorization.PublicDispatcher.small C p pre.length
  let d := UnaryIndexTape.ready [] xs
  let w := UnaryIndexTape.ready [] ys
  let m : Meta k := ⟨wireH,flag,d,w,z,decide (p=2)⟩
  let extra : PackedHead := ⟨[],[]⟩
  have one : ofDense ([1] : List (ZMod p))=1 := by
    ext i
    cases i <;> simp [ofDense,coeff_one]
  rcases rawRun with ⟨ws,gs,_,ev,ad,aO,aW,_,wp,_,W,G,_,_,H⟩ | ⟨v,l,j,G,W,H,row,blankC,B,_⟩
  · let W₀ := ofDense (ws++[1])
    let G₀ := ofDense (gs++[1])
    let WM : W₀.Monic := PublicSquarefreeDivision.monic_dense ws
    let GM : G₀.Monic := PublicSquarefreeDivision.monic_dense gs
    have D := Prod.mk.inj (inner_outputs_congr 1 WM GM init.w_monic init.c_monic W G)
    obtain ⟨last,carry,l,j,ev',cap,run,row,blocks,shape,park,_,_⟩ :=
      mounted_ordinary_after_admission_with_park live s wireH flag d w z blank ad wp ((events++ev)++ad.events) _ H
    refine ⟨e,r₀,z,last,carry,l,j,ev',cap,origin,blank,park.retainedScaleWithin scale,run,aO ▸ row,?_,?_⟩
    · have emit : (squarefreeInner W₀ G₀ 1 WM GM).emitted=sem.emitted := D.1
      exact blocks.trans (congrArg (fun bs => (⟨[],bs.flatMap factorFrame⟩ : PackedHead)) emit)
    · rcases shape with ⟨done,residual,Cword,_,_⟩ | ⟨rs,done,Cword,residual,retired⟩
      · exact Or.inl ⟨done,D.2.symm.trans residual,Or.inr Cword⟩
      · refine Or.inr ⟨rs,done,Cword,residual.trans D.2,?_⟩
        intro nonempty
        obtain ⟨exit,unit,words,pair,fit⟩ := retired nonempty
        have degree : G₀.natDegree≤pre.length := by
          rw [show G₀=init.c from G]
          have bound : init.c.natDegree≤fs.length := initializer_spare_degree (p := p) fs
          exact bound.trans (by simp only [fs,PublicQuotientRaw.normPrefix,List.length_map,le_rfl])
        exact ⟨exit,unit,words,pair.forget,fit.mono degree⟩
  · have Fone : F₀≠1 := by
      intro E
      have pos : 0<F₀.derivative.natDegree := by
        simpa only [PublicQuotientRaw.normalized_rows pre lead hl] using positive
      simp [E] at pos
    have unit : normalize (EuclideanDomain.gcd init.w init.c)=1 := by
      rw [G]
      exact normalize_eq_one.mpr (isUnit_of_dvd_one (EuclideanDomain.gcd_dvd_right _ _))
    have D := Prod.mk.inj (inner_unit_gcd_data init.w init.c 1 init.w_monic init.c_monic
      (fun E => Fone (W.symm.trans E)) unit)
    have ready := finish_initial_unit_frame live m s v extra events _ H
    refine ⟨e,r₀,z,_,⟨m,extra,v,.done⟩,l,j,_,_,origin,blank,scale,ready,row,?_,
      Or.inl ⟨rfl,D.2.trans G,Or.inl blankC⟩⟩
    have Emit : sem.emitted=[(F₀,1)] := D.1.trans (congrArg (fun w => [(w,1)]) W)
    rw [Emit]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using B

private theorem on_stride (live : Lanes) (pad : Bool) (extra : PackedHead)
    (s : PublicSerialResidual.ResidualState C k) (t : ℕ) :
    execute (tick live) t (.stride pad extra s) =
      let q := execute (PublicSerialResidual.serialResidualTick live) t s
      (.stride pad extra q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

/-- At the actual ordinary stop, probe the real residual, pay the old
retired-unit wipe and stride, and park the scalar and pack mode literally.
Derivative zero follows from the original filtration residual. -/
theorem inner_done_stride {p : ℕ} [Fact p.Prime] (live : Lanes) (h : Carry k)
    (exit : h.exit=.done) (O : PublicQuotientComplete.Ports)
    (l : ConductorLiveAccumulation.Layout) (j : ℕ) (cs : List (ZMod p)) (cpos : cs≠[])
    (row : h.v.keep.row=PublicQuotientComplete.bankRow (p := p) O l j)
    (Y : h.v.keep.y=bank ([1] : List (ZMod p))) (Cs : h.v.keep.nextC=bank (cs++[1]))
    {F : (ZMod p)[X]} (hf : F.Monic) (init : SquarefreeInitialization p F)
    (same : ofDense (cs++[1])=(squarefreeInner init.w init.c 1 init.w_monic init.c_monic).residual) :
    let ys := denseCoefficientStride p (cs++[1])
    ChargedSegment (tick (C := C) live) (.innerDone h)
      (.stride h.m.pad h.extra (.stride h.m.wire h.m.flag h.m.d h.m.w h.m.z
        (PublicSerialResidual.residualKeep h.v) (.done (PublicSerialResidual.residualSource h.v) (bank ys)))) []
      (1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
        PublicSerialResidual.retiredStrideBudget p cs.length h.v.keep.nextC (bank ys)) ∧
    readPadded (bank ys).rest=some (ys.length-1,ofDense ys) ∧
      (ofDense (cs++[1])=ofDense ys^p ∧ (ofDense ys).natDegree<(ofDense (cs++[1])).natDegree) := by
  dsimp only
  have hz : (ofDense (cs++[1])).derivative=0 := by
    rw [same]
    exact squarefreeResidual_derivative_zero p hf init _
  have M : h.v.keep.row.frame.modulus =
      ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ := by
    rw [row]
    exact PublicNonmonicNormalizedLower.liveModulus l _ p j []
  have B : (selectRoles h.v.keep.row.frame.roles h.v.keep.row.frame.tapes).t2.rest=[] := by
    simp [row,PublicQuotientComplete.bankRow,ConductorLiveAccumulation.Layout.frame,
      cycleFrameAt,select_issue]
  have gate : ChargedSegment (tick (C := C) live) (.innerDone h) (.residual h (.first false)) [] 1 :=
    ⟨1,by decide,by simp [execute,tick,exit]⟩
  have probe : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p))
      ⟨.first false,h.v.keep.nextC⟩=(⟨.done .positive,h.v.keep.nextC⟩,[]) := by
    have H := (PublicSquarefreeLayerFrame.canonical_word_view (cs++[1])
      (PublicHigherDerivativeTrim.canonical_kept cs (1 : ZMod p) one_ne_zero)).1
    cases cs with
    | nil => exact (cpos rfl).elim
    | cons a cs => simpa [Cs,bank,PublicSquarefreeDisposition.useFirst] using H
  have clean : PublicSerialResidual.retiredGuard h.v=true := by
    have L := PublicRemainderFinite.paddedSpan ([1] : List (ZMod p))
    have ne : paddedCoefficients ([1] : List (ZMod p))≠[] := by
      intro N
      simp [N] at L
    simp [PublicSerialResidual.retiredGuard,Y,Cs,bank,ne]
  have S := residual_paid (C := C) live h p .positive probe
  simp only [finishResidual,exit,clean,ite_true] at S
  obtain ⟨⟨n,hn,N⟩,parse,power⟩ :=
    PublicSerialResidual.stride_from_retired_wipe (C := C) live h.m.wire h.m.flag h.m.d h.m.w h.m.z
      h.v cs cpos hz Y Cs M B
  have U : ChargedSegment (tick (C := C) live)
      (.stride h.m.pad h.extra (PublicSerialResidual.retiredWipe h.m.wire h.m.flag h.m.d h.m.w h.m.z h.v))
      (.stride h.m.pad h.extra (.stride h.m.wire h.m.flag h.m.d h.m.w h.m.z
        (PublicSerialResidual.residualKeep h.v)
        (.done (PublicSerialResidual.residualSource h.v) (bank (denseCoefficientStride p (cs++[1])))))) []
      (PublicSerialResidual.retiredStrideBudget p cs.length h.v.keep.nextC (bank (denseCoefficientStride p (cs++[1])))) :=
    ⟨n,hn,by rw [on_stride,N]⟩
  exact ⟨by simpa only [List.nil_append] using (gate.join S).join U,parse,power⟩


/-- The nonunit residual of the actual positive raw ordinary pass takes the
existing retired-unit wipe and stride. The original ordinary and stride
receipts refer to the same carry and add their charges only once. -/
theorem serial_raw_positive_residual_stride {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank)
    (nontrivial : let fs := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (fs++[1])) (PublicSquarefreeDivision.monic_dense fs)
      (squarefreeInner init.w init.c 1 init.w_monic init.c_monic).residual≠1) :
    let raw := PublicQuotientRaw.raw pre lead
    let ps := canonicalBits (rawWidth p+1) p
    let fs := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize p (ofDense (fs++[1])) (PublicSquarefreeDivision.monic_dense fs)
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let s : PublicSerialIngress.FirstBlockState C k := .prior
      (.prior (.prior (PublicSerialIngress.serialShapeStart (PublicSerialIngress.wire ps raw) a b work))
        ⟨[],[]⟩) ⟨[],[]⟩
    let start := firstStart (C := C) (.prior s) ⟨[],[]⟩
    ∃ (e : List Bool) (r₀ : PublicHigherNormalizeRows.Row) (z : WiredSchoolbookState k (Fin 6))
      (carry : Carry k) (cs : List (ZMod p)) (l : ConductorLiveAccumulation.Layout) (j : ℕ)
      (events : List Bool) (cap : ℕ),
      let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
      let ys := denseCoefficientStride p (cs++[1])
      let stop : State C k := .stride carry.m.pad carry.extra
        (.stride carry.m.wire carry.m.flag carry.m.d carry.m.w carry.m.z
          (PublicSerialResidual.residualKeep carry.v)
          (.done (PublicSerialResidual.residualSource carry.v) (bank ys)))
      let strideCap := 1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
        PublicSerialResidual.retiredStrideBudget p cs.length carry.v.keep.nextC (bank ys)
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧ PublicHigherCutoffScale.TagPairBlank z ∧
      PublicHigherCutoffScale.RetainedScaleWithin C carry.m.z (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) ∧
      carry.v.keep.row=PublicQuotientComplete.bankRow (p := p) O l j ∧
      carry.v.block=⟨[],sem.emitted.flatMap factorFrame⟩ ∧ carry.exit=.done ∧
      carry.v.keep.y=bank ([1] : List (ZMod p)) ∧ carry.v.keep.nextC=bank (cs++[1]) ∧ cs≠[] ∧
      RetirementWords carry.v ∧ RetiredPair carry.m ∧
      PublicEuclidChain.UnitRetiredFits p pre.length carry.v.keep.spare carry.v.keep.b ∧
      ofDense (cs++[1])=sem.residual ∧ sem.residual.derivative=0 ∧
      ChargedSegment (tick live) start (.innerDone carry) events cap ∧
      ChargedSegment (tick live) (.innerDone carry) stop [] strideCap ∧
      ChargedSegment (tick live) start stop events (cap+strideCap) ∧
      readPadded (bank ys).rest=some (ys.length-1,ofDense ys) ∧
      sem.residual=ofDense ys^p ∧ (ofDense ys).natDegree<sem.residual.natDegree := by
  intro raw ps fs init sem s start
  obtain ⟨e,r₀,z,last,carry,l,j,events,cap,origin,blank,scale,H,row,emitted,done⟩ :=
    serial_raw_positive_ordinary (C := C) live hC pre lead h hl positive a b work X Y B hWork hCap hBank
  rcases done with ⟨_,u,_⟩ | ⟨cs,atDone,Cs,residual,retired⟩
  · exact (nontrivial u).elim
  have cpos : cs≠[] := by
    intro N
    have one : ofDense ([1] : List (ZMod p))=1 := by
      ext i
      cases i <;> simp [ofDense,coeff_one]
    rw [N,List.nil_append,one] at residual
    exact nontrivial residual.symm
  obtain ⟨exit,unit,stamp,pairWord,spare⟩ := retired cpos
  rw [atDone] at H
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let hf : (ofDense (fs++[1])).Monic := PublicSquarefreeDivision.monic_dense fs
  obtain ⟨J,parsed,hPow,degree⟩ := inner_done_stride live carry exit O l j cs cpos
    row unit Cs hf init residual
  exact ⟨e,r₀,z,carry,cs,l,j,events,cap,origin,blank,scale,row,emitted,exit,unit,Cs,cpos,stamp,pairWord,spare,residual,
    squarefreeResidual_derivative_zero p hf init sem,H,J,by simpa only [List.append_nil] using H.join J,
    parsed,residual.symm.trans hPow,by simpa only [residual] using degree⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialThirdContinue
