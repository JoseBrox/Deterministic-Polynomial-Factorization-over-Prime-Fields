import FactorizationAlgebra.PublicSquarefreeLayerFrame
import FactorizationAlgebra.PublicSerialResidualRows
import FactorizationAlgebra.PublicHigherDerivativeTrim

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualTrim

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicQuotientComplete (bank)
open PublicSerialResidual (ResidualKeep)
open PublicHigherDerivativeTrim (extraBudget)
set_option autoImplicit false
variable {C k : ℕ}

inductive State (C k : ℕ) where
  | prior (s : PublicSerialResidualRows.State C k)
  | trim (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep)
      (s : PublicHigherDerivativeTrim.State)

private def inlet : PublicSerialResidualRows.State C k → Option (State C k)
  | .rows wire flag d w z h (.regular r op) =>
    some (.trim wire flag d w z h (.prior (.regular r op)))
  | _ => none

def tick (live : Lanes) : State C k → State C k × List Bool
  | .prior s =>
    match inlet s with
    | some a => (a,[])
    | none => let a := PublicSerialResidualRows.tick live s; (.prior a.1,a.2)
  | .trim wire flag d w z h s =>
    let a := PublicHigherDerivativeTrim.tick s
    (.trim wire flag d w z h a.1,a.2)

private theorem ready_prior (live : Lanes) (s : PublicSerialResidualRows.State C k)
    (H : (inlet s).isSome = true) : PublicSerialResidualRows.tick live s = (s,[]) := by
  cases s with
  | prior _ => simp [inlet] at H
  | wipe _ _ _ _ _ _ _ _ => simp [inlet] at H
  | rows wire flag d w z h s => cases s <;> first | rfl | simp [inlet] at H

private theorem on_trim (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep)
    (s : PublicHigherDerivativeTrim.State) (t : ℕ) :
    execute (tick (C := C) live) t (.trim wire flag d w z h s)=
      let q := execute PublicHigherDerivativeTrim.tick t s
      (.trim wire flag d w z h q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

/-- Consume the actual returned derivative rows from the restarted
regular path. Strip the high zero records on the same head; the
contracted dividend, earlier block and raw serial input stay parked. -/
theorem trim_from_regular {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialResidualRows.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep)
    (r : Row) (dcs : List (ZMod p)) (nz : ofDense dcs≠0) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialResidualRows.tick live) s
      (.rows wire flag d w z h (.regular r (bank dcs))) out t) :
    ∃ (gs : List (ZMod p)) (b : ZMod p) (k₀ : ℕ),
      b≠0 ∧ dcs=(gs++[b])++List.replicate k₀ 0 ∧ CanonicalDense (gs++[b]) ∧ ofDense (gs++[b])=ofDense dcs ∧
      ChargedSegment (tick live) (.prior s)
        (.trim wire flag d w z h (.ready r (bank (gs++[b])))) out
        (t+1+extraBudget p (bank dcs).rest.length (bank gs).rest.length k₀) := by
  obtain ⟨gs,b,k₀,hb,E⟩ := PublicHigherDerivativeTrim.highestNonzero dcs nz
  let a := PublicHigherDerivativeRows.State.regular r (bank dcs)
  let stop : PublicSerialResidualRows.State C k := .rows wire flag d w z h a
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨m,hm,K⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (inlet s).isSome) (PublicSerialResidualRows.tick live) (tick live)
    State.prior (ready_prior live) (fun s hs => by cases D : inlet s with
      | none => simp [tick,D]
      | some v => simp [D] at hs) j s stop out J
  have front : ChargedSegment (tick live) (.prior s) (.prior stop) out t := ⟨m,hm.trans hj,K⟩
  have gate : ChargedSegment (tick (C := C) live) (.prior stop)
      (.trim wire flag d w z h (.prior a)) [] 1 := ⟨1,by decide,rfl⟩
  have Z : ChargedSegment PublicHigherDerivativeRows.tick a
      (.regular r (bank ((gs++[b])++List.replicate k₀ 0))) [] 0 := by
    rw [← E]
    exact ⟨0,by decide,rfl⟩
  obtain ⟨q,hq,Q⟩ := PublicHigherDerivativeTrim.mounted_trim a r gs b hb k₀ [] 0 Z
  have tail : ChargedSegment (tick (C := C) live) (.trim wire flag d w z h (.prior a))
      (.trim wire flag d w z h (.ready r (bank (gs++[b])))) []
      (extraBudget p (bank dcs).rest.length (bank gs).rest.length k₀) :=
    ⟨q,by simpa only [E,Nat.zero_add,bank] using hq,by rw [on_trim,Q]; rfl⟩
  exact ⟨gs,b,k₀,hb,E,PublicHigherDerivativeTrim.canonical_kept gs b hb,
    by rw [E,PublicHigherDerivativeTrim.trailing_zeros],
    by simpa only [List.append_nil] using (front.join gate).join tail⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualTrim

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualCross

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicQuotientComplete (Ports bank bankRow)
open PublicSerialResidual (ResidualKeep restartRow)
open PublicRemainderSettle (Wipe)
open PublicEuclidRotation (Scan Shape shapeTick shapeCost)
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

structure SerialPark (k : ℕ) where
  wire : WordHead
  flag : Bool
  d : UnaryIndexTape.State
  w : UnaryIndexTape.State
  z : WiredSchoolbookState k (Fin 6)

/-- The old coefficient and serialized-factor source are not duplicated while being cleared. -/
structure Held where
  original : PackedHead
  spare : PackedHead
  tags : PackedHead
  block : PackedHead
  count : WordHead

def hold (h : ResidualKeep) : Held := ⟨h.original,h.spare,h.tags,h.block,h.count⟩

inductive State (C k : ℕ) where
  | prior (s : PublicSerialResidualTrim.State C k)
  | inspect (park : SerialPark k) (r : Row) (h : ResidualKeep) (s : Scan)
  | wipeWork (park : SerialPark k) (r : Row) (g : PackedHead) (h : Held)
      (cap : WordHead) (s : Wipe PackedCell)
  | wipeCap (park : SerialPark k) (r : Row) (g : PackedHead) (h : Held)
      (work : PackedHead) (s : Wipe Bool)
  | cross (park : SerialPark k) (h : Held) (s : PublicRemainderCancel.Call)
  | singleton (park : SerialPark k) (r : Row) (g : PackedHead) (h : ResidualKeep)
  | refused (park : SerialPark k) (r : Row) (g : PackedHead) (h : ResidualKeep)

private def inlet : PublicSerialResidualTrim.State C k → Option (State C k)
  | .trim wire flag d w z h (.ready r g) => some (.inspect ⟨wire,flag,d,w,z⟩ r h ⟨.first false,g⟩)
  | _ => none

private def afterInspect (park : SerialPark k) (r : Row) (h : ResidualKeep) (s : Scan) : State C k :=
  match s.mode with
  | .done .positive => .wipeWork park r s.lane (hold h) h.b ⟨.seek,h.w.past,h.w.rest⟩
  | .done .singleton => .singleton park r s.lane h
  | .done .bad => .refused park r s.lane h
  | _ => .inspect park r h s

private def afterWork (park : SerialPark k) (r : Row) (g : PackedHead) (h : Held)
    (cap : WordHead) (s : Wipe PackedCell) : State C k :=
  .wipeCap park r g h ⟨s.past,s.rest⟩ ⟨.seek,cap.past,cap.rest⟩

private def afterCap (park : SerialPark k) (r : Row) (g : PackedHead) (h : Held)
    (work : PackedHead) (s : Wipe Bool) : State C k :=
  .cross park h (.prior (.ready r g) work ⟨s.past,s.rest⟩)

def tick (live : Lanes) : State C k → State C k × List Bool
  | .prior s =>
    match inlet s with
    | some a => (a,[])
    | none => let q := PublicSerialResidualTrim.tick live s; (.prior q.1,q.2)
  | .inspect park r h s =>
    match s.mode with
    | .done _ => (afterInspect park r h s,[])
    | _ => let q := shapeTick s; (.inspect park r h q.1,q.2)
  | .wipeWork park r g h cap s =>
    match s.mode with
    | .done => (afterWork park r g h cap s,[])
    | _ => let q := PublicRemainderSettle.wipeTick s; (.wipeWork park r g h cap q.1,q.2)
  | .wipeCap park r g h work s =>
    match s.mode with
    | .done => (afterCap park r g h work s,[])
    | _ => let q := PublicRemainderSettle.wipeTick s; (.wipeCap park r g h work q.1,q.2)
  | .cross park h s =>
    let q := PublicRemainderCancel.callTick s
    (.cross park h q.1,q.2)
  | s@(.singleton ..) | s@(.refused ..) => (s,[])

private theorem ready_prior (live : Lanes) (s : PublicSerialResidualTrim.State C k)
    (H : (inlet s).isSome = true) : PublicSerialResidualTrim.tick live s = (s,[]) := by
  cases s with
  | prior _ => simp [inlet] at H
  | trim wire flag d w z h s => cases s <;> first | rfl | simp [inlet] at H

private theorem toInspect (live : Lanes) (s : PublicSerialResidualTrim.State C k)
    (v : SerialPark k) (r : Row) (h : ResidualKeep) (g : PackedHead)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialResidualTrim.tick live) s
      (.trim v.wire v.flag v.d v.w v.z h (.ready r g)) out t) :
    ChargedSegment (tick live) (.prior s) (.inspect v r h ⟨.first false,g⟩) out (t+1) := by
  let stop : PublicSerialResidualTrim.State C k := .trim v.wire v.flag v.d v.w v.z h (.ready r g)
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨m,hm,K⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (inlet s).isSome) (PublicSerialResidualTrim.tick live) (tick live)
    State.prior (ready_prior live) (fun s hs => by cases D : inlet s with
      | none => simp [tick,D]
      | some a => simp [D] at hs) j s stop out J
  have front : ChargedSegment (tick live) (.prior s) (.prior stop) out t := ⟨m,hm.trans hj,K⟩
  have gate : ChargedSegment (tick (C := C) live) (.prior stop)
      (.inspect v r h ⟨.first false,g⟩) [] 1 := by cases v; exact ⟨1,by decide,rfl⟩
  simpa only [List.append_nil] using front.join gate

private def shapeReady (s : Scan) : Bool :=
  match s.mode with | .done _ => true | _ => false

private theorem throughInspect (live : Lanes) (v : SerialPark k) (r : Row) (h : ResidualKeep)
    (a z : Scan) (n : ℕ) (E : execute shapeTick n a=(z,[])) (B : shapeReady z=true) :
    ChargedSegment (tick (C := C) live)
      (.inspect v r h a) (afterInspect v r h z) [] (n+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged shapeTick shapeReady
    (State.inspect (C := C) v r h) (afterInspect v r h) ?_ ?_ ?_ n a z [] E B
  all_goals
    rintro ⟨m,ps⟩ H
    cases m <;> first | rfl | cases H

private def wiped {α : Type} (s : Wipe α) : Bool :=
  match s.mode with | .done => true | _ => false

private def seekBudget {α : Type} (left right : List α) := (right.length+1)+(right.length+left.length+1)

private theorem seekWipe {α : Type} (left right : List α) :
    execute PublicRemainderSettle.wipeTick (seekBudget left right) ⟨.seek,left,right⟩ =
      (⟨.done,[],[]⟩,[]) := PublicRemainderSettle.wipe_from_split left right

private theorem throughWork (live : Lanes) (v : SerialPark k) (r : Row) (g : PackedHead)
    (h : Held) (cap : WordHead) (ps rs : List PackedCell) :
    ChargedSegment (tick (C := C) live)
      (.wipeWork v r g h cap ⟨.seek,ps,rs⟩)
      (.wipeCap v r g h ⟨[],[]⟩ ⟨.seek,cap.past,cap.rest⟩) [] (seekBudget ps rs+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick wiped
    (State.wipeWork (C := C) v r g h cap) (afterWork v r g h cap) ?_ ?_ ?_ _
    ⟨.seek,ps,rs⟩ ⟨.done,[],[]⟩ [] (seekWipe ps rs) rfl
  all_goals
    rintro ⟨mode,ps',rs'⟩ H
    cases mode <;> first | rfl | cases H

private theorem throughCap (live : Lanes) (v : SerialPark k) (r : Row) (g : PackedHead)
    (h : Held) (ps rs : List Bool) :
    ChargedSegment (tick (C := C) live) (.wipeCap v r g h ⟨[],[]⟩ ⟨.seek,ps,rs⟩)
      (.cross v h (.prior (.ready r g) ⟨[],[]⟩ ⟨[],[]⟩)) [] (seekBudget ps rs+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick wiped
    (State.wipeCap (C := C) v r g h ⟨[],[]⟩) (afterCap v r g h ⟨[],[]⟩) ?_ ?_ ?_ _
    ⟨.seek,ps,rs⟩ ⟨.done,[],[]⟩ [] (seekWipe ps rs) rfl
  all_goals
    rintro ⟨mode,ps',rs'⟩ H
    cases mode <;> first | rfl | cases H

private theorem onCross (live : Lanes) (v : SerialPark k) (h : Held)
    (s : PublicRemainderCancel.Call) (t : ℕ) :
    execute (tick (C := C) live) t (.cross v h s) =
      let q := execute PublicRemainderCancel.callTick t s
      (.cross v h q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

private theorem view {p : ℕ} [Fact p.Prime] (gs : List (ZMod p)) (b : ZMod p) (hb : b≠0) :
    let g := bank (gs++[b])
    execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)) ⟨.first false,g⟩ =
      (⟨.done (if gs.isEmpty then .singleton else .positive),g⟩,[]) := by
  have E := (PublicSquarefreeLayerFrame.canonical_word_view (gs++[b])
    (PublicHigherDerivativeTrim.canonical_kept gs b hb)).1
  cases gs <;> simpa [PublicSquarefreeDisposition.useFirst] using E

/-- A nonzero constant derivative is a genuine singleton, not a positive
Euclid inlet. The contracted polynomial and the accumulated output are untouched. -/
theorem singleton_from_trim {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialResidualTrim.State C k) (v : SerialPark k) (r : Row) (h : ResidualKeep)
    (b : ZMod p) (hb : b≠0) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialResidualTrim.tick live) s
      (.trim v.wire v.flag v.d v.w v.z h (.ready r (bank [b]))) out t) :
    IsUnit (Polynomial.C b : (ZMod p)[X]) ∧
    ChargedSegment (tick live) (.prior s) (.singleton v r (bank [b]) h) out
      (t+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)) := by
  have A := toInspect live s v r h (bank [b]) out t H
  have E : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p))
      ⟨.first false,bank [b]⟩=(⟨.done .singleton,bank [b]⟩,[]) := view [] b hb
  have B := throughInspect (C := C) live v r h _ _ _ E rfl
  refine ⟨(isUnit_iff_ne_zero.mpr hb).map Polynomial.C,?_⟩
  simpa only [afterInspect,List.append_nil] using A.join B

/-- The restarted positive derivative is the divisor in the same scheduled
cross cancellation. Both old lanes are wiped at their actual head positions. -/
theorem positive_from_trim {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialResidualTrim.State C k) (v : SerialPark k) (h : ResidualKeep)
    (O : Ports) (l : Layout) (i : ℕ) (hist : List Bool)
    (lo hi gs : List (ZMod p)) (b : ZMod p) (hb : b≠0) (pos : gs≠[])
    (LL : hi.length=(gs++[b]).length) (auth : O.fixed.spentExponent=⟨hist,[]⟩)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialResidualTrim.tick live) s
      (.trim v.wire v.flag v.d v.w v.z h
        (.ready (restartRow (bankRow (p := p) O l i) (bank (lo++hi))) (bank (gs++[b])))) out t) :
    let n := PublicRemainderCancel.mountedWidth p
    ∃ (l' : Layout) (i' : ℕ),
      ChargedSegment (tick live) (.prior s)
        (.cross v (hold h)
          (.ready (restartRow (bankRow (p := p) O l' i') (bank (lo++hi))) (bank (gs++[b]))
            (bank (PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b)) ⟨[],canonicalBits n b.val⟩)) out
        (t+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+(seekBudget h.w.past h.w.rest+1)+(seekBudget h.b.past h.b.rest+1)+
          PublicRemainderCancel.callCost n (bank (lo++hi)).rest.length (bank (gs++[b])).rest.length
            (lo++hi).length (gs++[b]).length (bank gs).rest.length) := by
  dsimp only
  let n := PublicRemainderCancel.mountedWidth p
  let r := restartRow (bankRow (p := p) O l i) (bank (lo++hi))
  let g := bank (gs++[b])
  have A := toInspect live s v r h g out t H
  have E : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)) ⟨.first false,g⟩=(⟨.done .positive,g⟩,[]) := by
    have B := view gs b hb
    cases gs <;> first | exact (pos rfl).elim | exact B
  have B := throughInspect (C := C) live v r h _ _ _ E rfl
  have W := throughWork (C := C) live v r g (hold h) h.b h.w.past h.w.rest
  have U := throughCap (C := C) live v r g (hold h) h.b.past h.b.rest
  let ready : PublicHigherDerivativeTrim.State := .ready r g
  have Z : ChargedSegment PublicHigherDerivativeTrim.tick ready ready [] 0 := ⟨0,by decide,rfl⟩
  obtain ⟨l',i',q,hq,Q⟩ := PublicRemainderCancel.mounted_cross ready l i O.word O.fixed O.original hist
    lo hi gs b pos LL auth [] 0 Z
  have X : ChargedSegment (tick (C := C) live)
      (.cross v (hold h) (.prior ready ⟨[],[]⟩ ⟨[],[]⟩))
      (.cross v (hold h)
        (.ready (restartRow (bankRow (p := p) O l' i') (bank (lo++hi))) g
          (bank (PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b)) ⟨[],canonicalBits n b.val⟩))
      [] (PublicRemainderCancel.callCost n (bank (lo++hi)).rest.length g.rest.length
        (lo++hi).length (gs++[b]).length (bank gs).rest.length) :=
    ⟨q,by simpa only [Nat.zero_add,bank,g] using hq,by rw [onCross,Q]; rfl⟩
  have P : ChargedSegment (tick (C := C) live) (.prior s)
      (.wipeWork v r g (hold h) h.b ⟨.seek,h.w.past,h.w.rest⟩) out (t+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)) := by
    simpa only [afterInspect,List.append_nil] using A.join B
  exact ⟨l',i',by simpa only [List.append_nil] using ((P.join W).join U).join X⟩


/-- Common positive cross allowance with the cap wipe debit separated
from the surrounding clock. -/
def regularPositiveCrossCostWithCap (p : ℕ) (work : PackedHead)
    (capDebit oldRows rows degree : ℕ) : ℕ :=
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let src := rows*(w+1)
  let d := rows-1
  let padded := d*(w+1)
  let kept := degree*(w+1)
  let high := degree+1
  let trim := d-high
  (1+(PublicHigherDerivativeGuard.guardCost w src rows+1))+
    (1+(PublicRemainderSettle.wipeCost (oldRows*(w+1))+1)+
      PublicHigherDerivativeRows.scanBudget w src d padded)+
    (1+PublicHigherDerivativeTrim.extraBudget p padded kept trim)+
    (1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
      (seekBudget work.past work.rest+1)+capDebit+
      PublicRemainderCancel.callCost (PublicRemainderCancel.mountedWidth p)
        src (high*(w+1)) rows high kept)

/-- Exact positive cross allowance from the actual split heads. -/
def regularPositiveCrossCost (p : ℕ) (work : PackedHead) (cap : WordHead)
    (oldRows rows degree : ℕ) : ℕ :=
  regularPositiveCrossCostWithCap p work (seekBudget cap.past cap.rest+1) oldRows rows degree

/-- A rewound old cap of canonical field width pays only its actual two
traversals and three fixed ticks. Nothing is remounted. -/
theorem regularPositiveCrossCost_capWidth (p : ℕ) (work : PackedHead) (cap : WordHead)
    (oldRows rows degree : ℕ) (past : cap.past=[])
    (width : cap.rest.length=PublicNonmonicPowerIngress.mountedWidth p) :
    regularPositiveCrossCost p work cap oldRows rows degree =
      regularPositiveCrossCostWithCap p work (2*PublicNonmonicPowerIngress.mountedWidth p+3)
        oldRows rows degree := by
  have paid : seekBudget cap.past cap.rest+1=2*PublicNonmonicPowerIngress.mountedWidth p+3 := by
    simp only [seekBudget,past,width,List.length_nil,Nat.add_zero]
    omega
  unfold regularPositiveCrossCost
  rw [paid]

/-- The selected regular branch is one exact restarted guard, then the
same rows, trim, and shape. A positive tag returns the first actual
fraction-free cross remainder; singleton has no cross segment. -/
theorem from_contracted_regular {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialResidual.ResidualState C k) (v : SerialPark k) (h : ResidualKeep)
    (O : Ports) (l : Layout) (i : ℕ) (old ys : List (ZMod p)) (a : ZMod p)
    (hist : List Bool) (auth : O.fixed.spentExponent=⟨hist,[]⟩)
    (regular : (!PublicHigherDerivativeGuard.derivativeSeen p 0 ((a::ys).map ZMod.val))=false)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialResidual.serialResidualTick live) s
      (.stride v.wire v.flag v.d v.w v.z h
        (.done (restartRow (bankRow (p := p) O l i) (bank old)) (bank (a::ys)))) out t) :
    ∃ (gs : List (ZMod p)) (b : ZMod p) (finish : State C k) (budget : ℕ),
      b≠0 ∧ ofDense (gs++[b])=(ofDense (a::ys)).derivative ∧
      ChargedSegment (tick live) (.prior (.prior (.prior (.prior s)))) finish out budget ∧
      ((gs=[] ∧ IsUnit (Polynomial.C b : (ZMod p)[X]) ∧ ∃ (l' : Layout) (i' : ℕ),
        finish=.singleton v (restartRow (bankRow (p := p) O l' i') (bank (a::ys))) (bank [b]) h) ∨
       (gs≠[] ∧ ∃ (lo hi : List (ZMod p)) (l' : Layout) (i' : ℕ),
        (a::ys)=lo++hi ∧ hi.length=(gs++[b]).length ∧
        let x := PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b
        normalize (EuclideanDomain.gcd ((ofDense (a::ys)).derivative) (ofDense x)) =
          normalize (EuclideanDomain.gcd (ofDense (a::ys)) ((ofDense (a::ys)).derivative)) ∧
        finish=.cross v (hold h)
          (.ready (restartRow (bankRow (p := p) O l' i') (bank (a::ys))) (bank (gs++[b])) (bank x)
            ⟨[],canonicalBits (PublicRemainderCancel.mountedWidth p) b.val⟩))) ∧
      (gs≠[] → budget=t+regularPositiveCrossCost p h.w h.b old.length (a::ys).length
        (ofDense (a::ys)).derivative.natDegree) := by
  let r := restartRow (bankRow (p := p) O l i) (bank old)
  have M : r.frame.modulus=⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ :=
    PublicNonmonicNormalizedLower.liveModulus l _ p i []
  have B : (selectRoles r.frame.roles r.frame.tapes).t2.rest=[] := by
    simp [r,restartRow,bankRow,Layout.frame,cycleFrameAt,select_issue]
  obtain ⟨guard,condition⟩ := PublicSerialResidual.restart_from_contracted live s
    v.wire v.flag v.d v.w v.z h r (a::ys) out t H M B
  rw [regular] at guard condition
  have nz : (ofDense (a::ys)).derivative≠0 := by
    intro e
    cases condition.mpr e
  obtain ⟨l₁,i₁,sem,packet,rows⟩ := PublicSerialResidualRows.regular_from_restarted live
    (.prior s) v.wire v.flag v.d v.w v.z h O l i old ys a hist auth out _ guard
  rw [packet] at rows
  let cs := PublicHigherDerivativeRows.coefficients 1 ys
  have nz₀ : ofDense cs≠0 := by rwa [show ofDense cs=(ofDense (a::ys)).derivative from sem]
  obtain ⟨gs,b,k₀,hb,shape,_,dg,trim⟩ := PublicSerialResidualTrim.trim_from_regular live
    (.prior (.prior s)) v.wire v.flag v.d v.w v.z h
    (restartRow (bankRow (p := p) O l₁ i₁) (bank (a::ys))) cs nz₀ out _ rows
  have derivative : ofDense (gs++[b])=(ofDense (a::ys)).derivative := dg.trans sem
  by_cases Z : gs=[]
  · subst gs
    obtain ⟨u,T⟩ := singleton_from_trim live (.prior (.prior (.prior s))) v _ h b hb out _ trim
    exact ⟨[],b,_,_,hb,derivative,T,Or.inl ⟨rfl,u,l₁,i₁,rfl⟩,fun h => (h rfl).elim⟩
  · have length_coefficients (j : ℕ) (as : List (ZMod p)) :
        (PublicHigherDerivativeRows.coefficients j as).length=as.length := by
      induction as generalizing j with
      | nil => rfl
      | cons c as ih => simp only [PublicHigherDerivativeRows.coefficients,List.length_cons,ih]
    have fits : (gs++[b]).length≤(a::ys).length := by
      calc
        (gs++[b]).length ≤ cs.length := by
          rw [shape]
          simp only [List.length_append]
          omega
        _ ≤ (a::ys).length := by
          simp only [cs,length_coefficients,List.length_cons]
          omega
    let gap := (a::ys).length-(gs++[b]).length
    let lo := (a::ys).take gap
    let hi := (a::ys).drop gap
    have split : (a::ys)=lo++hi := (List.take_append_drop gap (a::ys)).symm
    have LL : hi.length=(gs++[b]).length := by
      dsimp only [hi,gap]
      rw [List.length_drop]
      omega
    have Htrim := trim
    rw [split] at Htrim
    obtain ⟨l₂,i₂,T⟩ := positive_from_trim live (.prior (.prior (.prior s))) v h O l₁ i₁ hist
      lo hi gs b hb Z LL auth out _ Htrim
    rw [← split] at T
    have K := PublicRemainderCancel.cross_formula lo hi (gs++[b]) b LL
    rw [← split,derivative] at K
    have gcd := PublicRemainderCancel.normalized_gcd_preserved
      (ofDense (a::ys)) ((ofDense (a::ys)).derivative) b hb lo.length
    rw [← K] at gcd
    refine ⟨gs,b,_,_,hb,derivative,T,Or.inr ⟨Z,lo,hi,l₂,i₂,split,LL,gcd,rfl⟩,fun _ => ?_⟩
    have dEq : (ofDense (a::ys)).derivative.natDegree=gs.length := by
      rw [← derivative,ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept gs b hb)]
      simp only [List.length_append,List.length_singleton,Nat.add_sub_cancel]
    have kEq : k₀=ys.length-(gs.length+1) := by
      have e := congrArg List.length shape
      simp only [cs,length_coefficients,List.length_append,List.length_singleton,List.length_replicate] at e
      omega
    have span (xs : List (ZMod p)) :
        (bank xs).rest.length=xs.length*(PublicNonmonicPowerIngress.mountedWidth p+1) :=
      PublicRemainderFinite.paddedSpan xs
    simp only [regularPositiveCrossCost,regularPositiveCrossCostWithCap,dEq,span,cs,length_coefficients,restartRow,
      List.length_cons,List.length_append,List.length_nil,Nat.zero_add,Nat.add_sub_cancel,kEq,Nat.add_assoc]

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualCross
