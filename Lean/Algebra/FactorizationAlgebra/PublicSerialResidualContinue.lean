import FactorizationAlgebra.PublicSerialResidualCross
import FactorizationAlgebra.PublicQuotientRaw
import FactorizationAlgebra.PublicSerialThirdContinue

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualContinue

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicQuotientComplete (Ports bank bankRow)
open PublicSerialResidual (residualKeep restartRow)
open PublicSerialResidualCross (Held SerialPark hold)
open PublicRemainderSettle (Wipe)
open PublicRemainderSecond (Workspace)
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

/-- The original public raw wire with the already-reserved blank heads. -/
private abbrev rawOrdinaryStart (ps raw : List Bool) (a b : BaseBitPair)
    (work : PublicHigherCutoffOperands.Work k) : PublicSerialThirdContinue.State C k :=
  PublicSerialThirdContinue.firstStart
    (.prior (.prior (.prior (.prior (PublicSerialIngress.serialShapeStart
      (PublicSerialIngress.wire ps raw) a b work)) ⟨[],[]⟩) ⟨[],[]⟩)) ⟨[],[]⟩

/-- Only an old unit-layer result on the actual residual stride route may lend its
retired lanes. The certificate is erased; it does not retain a second bank. -/
inductive Retired (C : ℕ) (live : Lanes) (v : SerialPark k) : Held → Prop where
  | fromUnit {p : ℕ} [Fact p.Prime] (s : PublicSerialIngress.FirstBlockState C k)
      (old : PublicSquarefreeLayerFrame.Result) (r : Row) (root : PackedHead)
      (out : List Bool) (t : ℕ)
      (Y : old.keep.y = bank ([1] : List (ZMod p))) (count : old.count = ⟨[],[]⟩)
      (H : ChargedSegment (PublicSerialResidual.serialResidualTick live) (.prior (.prior s))
        (.stride v.wire v.flag v.d v.w v.z (residualKeep old) (.done r root)) out t) :
      Retired C live v (hold (residualKeep old))
  | fromOrdinary {p : ℕ} [Fact p.Prime] {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
      (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
      (m : PublicSerialThirdContinue.Meta k) (before : PackedHead)
      (old : PublicSerialThirdContinue.Carry k) (root : PackedHead)
      (samePark : v=⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩)
      (Y : old.v.keep.y=bank ([1] : List (ZMod p))) (count : old.v.count=⟨[],[]⟩)
      (spentTag : old.v.tags.rest=[]) (out : List Bool) (t u : ℕ)
      (H : ChargedSegment (PublicSerialThirdContinue.tick (C := C) live)
        (.next (.gcd m.wire m.flag m.d m.w m.z m.pad before
          (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩))) (.innerDone old) out t)
      (J : ChargedSegment (PublicSerialThirdContinue.tick (C := C) live) (.innerDone old)
        (.stride old.m.pad old.extra (.stride old.m.wire old.m.flag old.m.d old.m.w old.m.z
          (residualKeep old.v) (.done (PublicSerialResidual.residualSource old.v) root))) [] u) :
      Retired C live v (hold (residualKeep old.v))
  | fromRawOrdinary {p : ℕ} [Fact p.Prime] (modulus raw : List Bool) (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
      (old : PublicSerialThirdContinue.Carry k) (root : PackedHead)
      (samePark : v=⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩)
      (unit : old.v.keep.y=bank ([1] : List (ZMod p)))
      (words : PublicSerialThirdContinue.RetirementWords old.v) (out : List Bool) (t u : ℕ)
      (H : ChargedSegment (PublicSerialThirdContinue.tick (C := C) live)
        (rawOrdinaryStart modulus raw a b work) (.innerDone old) out t)
      (J : ChargedSegment (PublicSerialThirdContinue.tick (C := C) live) (.innerDone old)
        (.stride old.m.pad old.extra (.stride old.m.wire old.m.flag old.m.d old.m.w old.m.z
          (residualKeep old.v) (.done (PublicSerialResidual.residualSource old.v) root))) [] u) :
      Retired C live v (hold (residualKeep old.v))

theorem Retired.count_blank {live : Lanes} {v : SerialPark k} {h : Held}
    (R : Retired C live v h) : h.count = ⟨[],[]⟩ := by
  cases R <;> first
    | simpa only [hold,residualKeep] using ‹_›
    | exact (‹PublicSerialThirdContinue.RetirementWords _›).1

abbrev Park (k : ℕ) := SerialPark k × PackedHead × PackedHead
private def keepOnly (v : SerialPark k) (h : Held) : Park k := (v,h.original,h.block)

inductive State (C k : ℕ) (live : Lanes) where
  | openingRows (v : SerialPark k) (h : Held) (r : Row) (g x : PackedHead) (b : WordHead)
  | decidingRows (v : SerialPark k) (h : Held) (q : PublicRemainderDecision.State)
  | spare (park : Park k) (q : PublicRemainderDecision.State)
      (tags : PackedHead) (count : WordHead) (s : Wipe PackedCell)
  | tags (park : Park k) (q : PublicRemainderDecision.State)
      (target : PackedHead) (count : WordHead) (s : Wipe PackedCell)
  | chain (park : Park k) (s : PublicEuclidChain.State)
  | refused (park : Park k) (q : PublicRemainderDecision.State) (w : Workspace)

/-- Compatibility at proof boundaries. The actual row step never inspects
the ancestry; the reclaim theorems use it to authenticate the owned lanes. -/
abbrev State.opening {live : Lanes} (v : SerialPark k) (h : Held)
    (_permit : Retired C live v h) (r : Row) (g x : PackedHead) (b : WordHead) : State C k live :=
  .openingRows v h r g x b

abbrev State.deciding {live : Lanes} (v : SerialPark k) (h : Held)
    (_permit : Retired C live v h) (q : PublicRemainderDecision.State) : State C k live :=
  .decidingRows v h q

private def beginReclaim (v : SerialPark k) (h : Held)
    (q : PublicRemainderDecision.State) (live : Lanes) : State C k live :=
  .spare (keepOnly v h) q h.tags h.count ⟨.seek,h.spare.past,h.spare.rest⟩

private def decisionReady : PublicRemainderDecision.State → Bool
  | .ready .. | .zero .. => true
  | _ => false

private def afterSpare (park : Park k) (q : PublicRemainderDecision.State)
    (tags : PackedHead) (count : WordHead) (s : Wipe PackedCell) (live : Lanes) : State C k live :=
  .tags park q ⟨s.past,s.rest⟩ count ⟨.seek,tags.past,tags.rest⟩

private def afterTags (park : Park k) (q : PublicRemainderDecision.State)
    (target : PackedHead) (count : WordHead) (s : Wipe PackedCell) (live : Lanes) : State C k live :=
  let work : Workspace := ⟨target,⟨s.past,s.rest⟩,count⟩
  match PublicRemainderSettle.exit work q with
  | some (s@(.ready ..)) | some (s@(.zero ..)) => .chain park (.remainder (.upstream s))
  | _ => .refused park q work

/-- Only ready or zero at the authenticated unit-origin classifier has an
erasing exit. Malformed and pure remain in Decision. -/
def tick (live : Lanes) : State C k live → State C k live × List Bool
  | .openingRows v h r g x b =>
      (.decidingRows v h (PublicRemainderSettle.admit r g x b),[])
  | .decidingRows v h q =>
      if decisionReady q then (beginReclaim v h q live,[])
      else let u := PublicRemainderDecision.tick q; (.decidingRows v h u.1,u.2)
  | .spare park q tags count s =>
    match s.mode with
    | .done => (afterSpare park q tags count s live,[])
    | _ => let u := PublicRemainderSettle.wipeTick s; (.spare park q tags count u.1,u.2)
  | .tags park q target count s =>
    match s.mode with
    | .done => (afterTags park q target count s live,[])
    | _ => let u := PublicRemainderSettle.wipeTick s; (.tags park q target count u.1,u.2)
  | .chain park s =>
    let u := PublicEuclidChain.tick s
    (.chain park u.1,u.2)
  | z@(.refused ..) => (z,[])

private def wiped (s : Wipe PackedCell) : Bool :=
  match s.mode with | .done => true | _ => false

def reclaimClock (ps rs : List PackedCell) : ℕ := (rs.length+1)+(rs.length+ps.length+1)+1

def reclaimBudget (h : Held) : ℕ :=
  1+reclaimClock h.spare.past h.spare.rest+reclaimClock h.tags.past h.tags.rest

/-- Bound the spare term of the existing reclaim segment; the gate
and the actual stale tag charge are still explicit. -/
theorem reclaimBudget_spare_le {p d : ℕ} (h : Held)
    (fit : PublicEuclidChain.UnitSpareFits p d h.spare) :
    reclaimBudget h ≤ 1+(2*((d+1)*(PublicEuclidChain.mountedWidth p+1))+3)+
      reclaimClock h.tags.past h.tags.rest := by
  have wipe : reclaimClock h.spare.past h.spare.rest ≤
      2*((d+1)*(PublicEuclidChain.mountedWidth p+1))+3 := by
    rw [fit.1]
    simp only [reclaimClock,List.length_nil,Nat.add_zero]
    have extent := fit.2
    omega
  exact Nat.add_le_add_right (Nat.add_le_add_left wipe 1) _

/-- The non-reclamation part is the bill from the chosen actual
zero or positive classification, not the time of a second execution. -/
def ReclaimIncluded (h : Held) (cap : ℕ) : Prop :=
  ∃ core : ℕ, cap=core+reclaimBudget h

private theorem throughSpare (live : Lanes) (park : Park k) (q : PublicRemainderDecision.State)
    (tags : PackedHead) (count : WordHead) (ps rs : List PackedCell) :
    ChargedSegment (tick (C := C) live) (.spare park q tags count ⟨.seek,ps,rs⟩)
      (.tags park q ⟨[],[]⟩ count ⟨.seek,tags.past,tags.rest⟩) [] (reclaimClock ps rs) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick wiped
    (State.spare park q tags count) (fun s => afterSpare park q tags count s live)
    ?_ ?_ ?_ _ ⟨.seek,ps,rs⟩ ⟨.done,[],[]⟩ [] (PublicRemainderSettle.wipe_from_split ps rs) rfl
  all_goals
    rintro ⟨mode,l,r⟩ H
    cases mode <;> first | rfl | cases H

private theorem throughTags (live : Lanes) (park : Park k) (q : PublicRemainderDecision.State)
    (ps rs : List PackedCell) :
    ChargedSegment (tick (C := C) live) (.tags park q ⟨[],[]⟩ ⟨[],[]⟩ ⟨.seek,ps,rs⟩)
      (afterTags park q ⟨[],[]⟩ ⟨[],[]⟩ ⟨.done,[],[]⟩ live) [] (reclaimClock ps rs) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick wiped
    (State.tags park q ⟨[],[]⟩ ⟨[],[]⟩) (fun s => afterTags park q ⟨[],[]⟩ ⟨[],[]⟩ s live)
    ?_ ?_ ?_ _ ⟨.seek,ps,rs⟩ ⟨.done,[],[]⟩ [] (PublicRemainderSettle.wipe_from_split ps rs) rfl
  all_goals
    rintro ⟨mode,l,r⟩ H
    cases mode <;> first | rfl | cases H

private theorem settle_classified (live : Lanes) (v : SerialPark k) (h : Held)
    (E : h.count=⟨[],[]⟩) (q : PublicRemainderDecision.State)
    (s : PublicRemainderSettle.State) (ready : decisionReady q=true)
    (exit : afterTags (C := C) (keepOnly v h) q ⟨[],[]⟩ ⟨[],[]⟩ ⟨.done,[],[]⟩ live =
      .chain (keepOnly v h) (.remainder (.upstream s))) :
    ChargedSegment (tick (C := C) live) (.decidingRows v h q)
      (.chain (v,h.original,h.block) (.remainder (.upstream s))) [] (reclaimBudget h) := by
  let park := keepOnly v h
  have A : ChargedSegment (tick (C := C) live) (.decidingRows v h q)
      (.spare park q h.tags h.count ⟨.seek,h.spare.past,h.spare.rest⟩) [] 1 :=
    ⟨1,by decide,by simp [execute,tick,ready,beginReclaim,park]⟩
  have B := throughSpare (C := C) live park q h.tags h.count h.spare.past h.spare.rest
  have AB := A.join B
  rw [E] at AB
  have D := throughTags (C := C) live (keepOnly v h) q h.tags.past h.tags.rest
  rw [exit] at D
  simpa only [reclaimBudget,List.nil_append,park,keepOnly] using AB.join D

/-- Reclaim the two actual retired heads. The blank third lane is loaned
unchanged. The final row is Settle.exit, not another classifier admission. -/
theorem settle_ready_of_blank (live : Lanes) (v : SerialPark k) (h : Held)
    (blankCount : h.count=⟨[],[]⟩) (tag : PublicRemainderDecision.Tag)
    (r : Row) (g x : PackedHead) (b : WordHead) :
    ChargedSegment (tick (C := C) live) (.decidingRows v h (.ready tag r g x b))
      (.chain (v,h.original,h.block) (.remainder (.upstream (.ready tag r g x b PublicRemainderSecond.blank))))
      [] (reclaimBudget h) :=
  settle_classified (C := C) live v h blankCount _ _ rfl rfl

theorem settle_ready (live : Lanes) (v : SerialPark k) (h : Held)
    (permit : Retired C live v h) (tag : PublicRemainderDecision.Tag)
    (r : Row) (g x : PackedHead) (b : WordHead) :
    ChargedSegment (tick live) (.deciding v h permit (.ready tag r g x b))
      (.chain (v,h.original,h.block) (.remainder (.upstream (.ready tag r g x b PublicRemainderSecond.blank))))
      [] (reclaimBudget h) :=
  settle_ready_of_blank (C := C) live v h permit.count_blank tag r g x b

private theorem classify_prefix (live : Lanes) (v : SerialPark k) (h : Held)
    (r : Row) (g x : PackedHead) (b : WordHead)
    (q : PublicRemainderDecision.State) (n : ℕ)
    (H : ChargedSegment PublicRemainderDecision.tick (.prior (.ready r g x b)) q [] n)
    (different : q ≠ .prior (.ready r g x b)) :
    ChargedSegment (tick (C := C) live) (.openingRows v h r g x b) (.decidingRows v h q) [] n := by
  obtain ⟨j,hj,J⟩ := H
  cases j with
  | zero => exact (different (congrArg Prod.fst J).symm).elim
  | succ j =>
    let a := PublicRemainderSettle.admit r g x b
    have e : PublicRemainderDecision.tick (.prior (.ready r g x b)) = (a,[]) := rfl
    simp only [execute.eq_2,e,List.nil_append] at J
    have A : ChargedSegment (tick (C := C) live) (.openingRows v h r g x b)
        (.decidingRows v h a) [] 1 := ⟨1,by decide,rfl⟩
    obtain ⟨m,hm,K⟩ := PublicHigherCutoffFourth.before_switch
      decisionReady PublicRemainderDecision.tick (tick (C := C) live) (State.decidingRows v h)
      (fun z hz => by cases z <;> first | rfl | cases hz)
      (fun z hz => by simp only [tick,hz,Bool.false_eq_true,ite_false]) j a q [] J
    have B : ChargedSegment (tick (C := C) live) (.decidingRows v h a)
        (.decidingRows v h q) [] j := ⟨m,hm,K⟩
    obtain ⟨u,hu,E⟩ := A.join B
    exact ⟨u,by omega,by simpa only [List.nil_append] using E⟩

section Field
variable {p : ℕ} [Fact p.Prime]

/-- Classify the genuine cross result once. The nonzero branch pays the exact
retirement and reaches the existing upstream Euclid entry. The zero receipt
ends at the real classified control, before any reclamation. -/
theorem cross_to_settle_of_blank (live : Lanes) (v : SerialPark k) (h : Held)
    (blankCount : h.count=⟨[],[]⟩) (O : Ports) (l : Layout) (i : ℕ)
    (ps gs cs : List (ZMod p)) (b : ZMod p) (hb : b≠0) (ne : cs≠[]) :
    let r := restartRow (bankRow (p := p) O l i) (bank ps)
    let g := bank (gs++[b])
    let f : WordHead := ⟨[],canonicalBits (PublicRemainderDecision.mountedWidth p) b.val⟩
    let start := State.openingRows v h r g (bank cs) f
    (ofDense cs=0 ∧ ChargedSegment (tick (C := C) live) start
        (.decidingRows v h (.zero r g ⟨[],[]⟩ f)) []
        (PublicRemainderDecision.zeroCostTotal p cs.length)) ∨
    (ofDense cs≠0 ∧ ∃ (pre : List (ZMod p)) (a : ZMod p) (j : ℕ),
      let tag := if (ofDense cs).natDegree < (ofDense (gs++[b])).natDegree
        then PublicRemainderDecision.Tag.smaller else .again
      let x := bank (pre++[a])
      a≠0 ∧ cs=(pre++[a])++List.replicate j 0 ∧
      ChargedSegment (tick (C := C) live) start
        (.chain (v,h.original,h.block) (.remainder (.upstream (.ready tag r g x f PublicRemainderSecond.blank)))) []
        (PublicRemainderDecision.finishCost p cs.length (bank pre).rest.length j x.rest.length
          g.rest.length+reclaimBudget h) ∧ readPadded x.rest=some (pre.length,ofDense cs)) := by
  dsimp only
  let r := restartRow (bankRow (p := p) O l i) (bank ps)
  let g := bank (gs++[b])
  let f : WordHead := ⟨[],canonicalBits (PublicRemainderDecision.mountedWidth p) b.val⟩
  let q : PublicRemainderCancel.Call := .ready r g (bank cs) f
  have E : ChargedSegment PublicRemainderCancel.callTick q q [] 0 := ⟨0,by decide,rfl⟩
  have M : r.frame.modulus=⟨[],canonicalBits (PublicRemainderDecision.mountedWidth p) p⟩ :=
    PublicNonmonicNormalizedLower.liveModulus l _ p i []
  rcases PublicRemainderDecision.finish_classification q r f cs (gs++[b]) ne
      (PublicHigherDerivativeTrim.canonical_kept gs b hb) [] 0 M E with
    ⟨zero,J⟩ | ⟨nz,pre,a,j,ha,rows,J,read⟩
  · have S := classify_prefix (C := C) live v h r g (bank cs) f _ _ J (by intro Z; cases Z)
    exact Or.inl ⟨zero,by simpa only [Nat.zero_add,r,g,f,bank] using S⟩
  · have S := classify_prefix (C := C) live v h r g (bank cs) f _ _ J (by intro Z; cases Z)
    let t := if (ofDense cs).natDegree < (ofDense (gs++[b])).natDegree
      then PublicRemainderDecision.Tag.smaller else .again
    have T := settle_ready_of_blank (C := C) live v h blankCount t r g (bank (pre++[a])) f
    exact Or.inr ⟨nz,pre,a,j,ha,rows,
      by simpa only [Nat.zero_add,List.nil_append,r,g,f,bank] using S.join T,read⟩

theorem cross_to_settle (live : Lanes) (v : SerialPark k) (h : Held)
    (permit : Retired C live v h) (O : Ports) (l : Layout) (i : ℕ)
    (ps gs cs : List (ZMod p)) (b : ZMod p) (hb : b≠0) (ne : cs≠[]) :
    let r := restartRow (bankRow (p := p) O l i) (bank ps)
    let g := bank (gs++[b])
    let f : WordHead := ⟨[],canonicalBits (PublicRemainderDecision.mountedWidth p) b.val⟩
    let start := State.opening v h permit r g (bank cs) f
    (ofDense cs=0 ∧ ChargedSegment (tick live) start
        (.deciding v h permit (.zero r g ⟨[],[]⟩ f)) []
        (PublicRemainderDecision.zeroCostTotal p cs.length)) ∨
    (ofDense cs≠0 ∧ ∃ (pre : List (ZMod p)) (a : ZMod p) (j : ℕ),
      let tag := if (ofDense cs).natDegree < (ofDense (gs++[b])).natDegree
        then PublicRemainderDecision.Tag.smaller else .again
      let x := bank (pre++[a])
      a≠0 ∧ cs=(pre++[a])++List.replicate j 0 ∧
      ChargedSegment (tick live) start
        (.chain (v,h.original,h.block) (.remainder (.upstream (.ready tag r g x f PublicRemainderSecond.blank)))) []
        (PublicRemainderDecision.finishCost p cs.length (bank pre).rest.length j x.rest.length
          g.rest.length+reclaimBudget h) ∧ readPadded x.rest=some (pre.length,ofDense cs)) :=
  cross_to_settle_of_blank (C := C) live v h permit.count_blank O l i ps gs cs b hb ne

private theorem on_chain (live : Lanes) (park : Park k) (s : PublicEuclidChain.State) (n : ℕ) :
    execute (tick (C := C) live) n (.chain park s) =
      let q := execute PublicEuclidChain.tick n s
      (.chain park q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

/-- The active normalized-input port is the contracted root already on the
row. This descriptor neither remounts it nor replaces the older parked F. -/
def rootPorts (O : Ports) (root : PackedHead) : Ports := {O with normalized := root}

theorem from_settled_nonzero (live : Lanes) (v : SerialPark k) (h : Held)
    (O : Ports) (root : PackedHead) (l : Layout) (i : ℕ) (gs pre : List (ZMod p)) (b a : ZMod p)
    (hg : gs≠[]) (hb : b≠0) (ha : a≠0) (hist : List Bool)
    (spent : O.fixed.spentExponent=⟨hist,[]⟩) (T : (ZMod p)[X])
    (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b])) (ofDense (pre++[a])))=T)
    (N : ℕ) (divSpan : (gs++[b]).length≤N) (remSpan : (pre++[a]).length≤N) :
    let O' := rootPorts O root
    let tag := if (ofDense (pre++[a])).natDegree < (ofDense (gs++[b])).natDegree
      then PublicRemainderDecision.Tag.smaller else .again
    let s : PublicRemainderSettle.State := .ready tag (bankRow (p := p) O' l i)
      (bank (gs++[b])) (bank (pre++[a])) ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩ PublicRemainderSecond.blank
    ∃ z F, ChargedSegment (tick (C := C) live)
      (.chain (v,h.original,h.block) (.remainder (.upstream s))) (.chain (v,h.original,h.block) (.done z)) []
      (2+(PublicQuotientRaw.rotationBound p N+PublicEuclidChain.spanBudget p N)) ∧
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized z F ∧ normalize F=T := by
  dsimp only
  let O' := rootPorts O root
  let tag := if (ofDense (pre++[a])).natDegree < (ofDense (gs++[b])).natDegree
    then PublicRemainderDecision.Tag.smaller else .again
  let s : PublicRemainderSettle.State := .ready tag (bankRow (p := p) O' l i)
    (bank (gs++[b])) (bank (pre++[a])) ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩ PublicRemainderSecond.blank
  have H : ChargedSegment PublicRemainderSettle.tick s s [] 0 := ⟨0,by decide,rfl⟩
  obtain ⟨z,F,⟨j,hj,J⟩,phys,eq⟩ :=
    PublicQuotientRaw.continue_classified_bounded O' l i gs pre b a hg hb ha (s := s) H hist
      spent T target N divSpan remSpan
  exact ⟨z,F,⟨j,by simpa only [Nat.zero_add] using hj,by rw [on_chain,J]⟩,phys,eq⟩

/-- Continue from the literal classified-zero control. The original two
Euclid rows take the settled zero to its genuine retained-divisor stop. -/
theorem finish_classified_zero_of_blank (live : Lanes) (v : SerialPark k) (h : Held)
    (blankCount : h.count=⟨[],[]⟩) (O : Ports) (root : PackedHead) (l : Layout) (i : ℕ)
    (gs : List (ZMod p)) (b : ZMod p) (hg : gs≠[]) (hb : b≠0) :
    let O' := rootPorts O root
    let r := bankRow (p := p) O' l i
    let g := bank (gs++[b])
    let f : WordHead := ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩
    let stop := PublicEuclidChain.Stop.divisor r g ⟨[],[]⟩ f PublicRemainderSecond.blank
    ChargedSegment (tick (C := C) live) (.decidingRows v h (.zero r g ⟨[],[]⟩ f))
      (.chain (v,h.original,h.block) (.done stop)) [] (reclaimBudget h+2) ∧
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized stop (ofDense (gs++[b])) := by
  dsimp only
  let r := bankRow (p := p) (rootPorts O root) l i
  let g := bank (gs++[b])
  let f : WordHead := ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩
  let z : PublicRemainderSettle.State := .zero r g ⟨[],[]⟩ f PublicRemainderSecond.blank
  have A := settle_classified (C := C) live v h blankCount (.zero r g ⟨[],[]⟩ f) z rfl rfl
  have B : ChargedSegment (tick (C := C) live)
      (.chain (v,h.original,h.block) (.remainder (.upstream z)))
      (.chain (v,h.original,h.block) (.done (.divisor r g ⟨[],[]⟩ f PublicRemainderSecond.blank)))
      [] 2 := ⟨2,by decide,rfl⟩
  exact ⟨by simpa only [List.nil_append] using A.join B,.divisor l i gs b hg hb⟩

theorem finish_classified_zero (live : Lanes) (v : SerialPark k) (h : Held)
    (permit : Retired C live v h) (O : Ports) (root : PackedHead) (l : Layout) (i : ℕ)
    (gs : List (ZMod p)) (b : ZMod p) (hg : gs≠[]) (hb : b≠0) :
    let O' := rootPorts O root
    let r := bankRow (p := p) O' l i
    let g := bank (gs++[b])
    let f : WordHead := ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩
    let stop := PublicEuclidChain.Stop.divisor r g ⟨[],[]⟩ f PublicRemainderSecond.blank
    ChargedSegment (tick live) (.deciding v h permit (.zero r g ⟨[],[]⟩ f))
      (.chain (v,h.original,h.block) (.done stop)) [] (reclaimBudget h+2) ∧
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized stop (ofDense (gs++[b])) :=
  finish_classified_zero_of_blank (C := C) live v h permit.count_blank O root l i gs b hg hb

/-- The same mounted classifier and paid cleanup reach the common Euclid
done interface in the zero branch, with the original normalized-gcd value. -/
theorem finish_zero_cross_of_blank (live : Lanes) (v : SerialPark k) (h : Held)
    (blankCount : h.count=⟨[],[]⟩) (O : Ports) (l : Layout) (i : ℕ)
    (ps gs cs : List (ZMod p)) (b : ZMod p) (hg : gs≠[]) (hb : b≠0) (ne : cs≠[])
    (zero : ofDense cs=0) (T : (ZMod p)[X])
    (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b])) (ofDense cs))=T) :
    let O' := rootPorts O (bank ps)
    let r := bankRow (p := p) O' l i
    let g := bank (gs++[b])
    let f : WordHead := ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩
    let stop := PublicEuclidChain.Stop.divisor r g ⟨[],[]⟩ f PublicRemainderSecond.blank
    ChargedSegment (tick (C := C) live) (.openingRows v h r g (bank cs) f)
      (.chain (v,h.original,h.block) (.done stop)) []
      (PublicRemainderDecision.zeroCostTotal p cs.length+reclaimBudget h+2) ∧
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized stop (ofDense (gs++[b])) ∧
      normalize (ofDense (gs++[b]))=T := by
  dsimp only
  cases cross_to_settle_of_blank (C := C) live v h blankCount O l i ps gs cs b hb ne with
  | inl Z =>
    obtain ⟨_,H⟩ := Z
    obtain ⟨J,phys⟩ := finish_classified_zero_of_blank (C := C) live v h blankCount O (bank ps) l i gs b hg hb
    have width : PublicQuotientRaw.width p = PublicRemainderDecision.mountedWidth p := rfl
    exact ⟨by simpa only [List.nil_append,Nat.add_assoc,rootPorts,restartRow,bankRow,width] using H.join J,
      phys,by simpa only [zero,EuclideanDomain.gcd_zero_right] using target⟩
  | inr N => exact (N.1 zero).elim

theorem finish_zero_cross (live : Lanes) (v : SerialPark k) (h : Held)
    (permit : Retired C live v h) (O : Ports) (l : Layout) (i : ℕ)
    (ps gs cs : List (ZMod p)) (b : ZMod p) (hg : gs≠[]) (hb : b≠0) (ne : cs≠[])
    (zero : ofDense cs=0) (T : (ZMod p)[X])
    (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b])) (ofDense cs))=T) :
    let O' := rootPorts O (bank ps)
    let r := bankRow (p := p) O' l i
    let g := bank (gs++[b])
    let f : WordHead := ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩
    let stop := PublicEuclidChain.Stop.divisor r g ⟨[],[]⟩ f PublicRemainderSecond.blank
    ChargedSegment (tick live) (.opening v h permit r g (bank cs) f)
      (.chain (v,h.original,h.block) (.done stop)) []
      (PublicRemainderDecision.zeroCostTotal p cs.length+reclaimBudget h+2) ∧
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized stop (ofDense (gs++[b])) ∧
      normalize (ofDense (gs++[b]))=T :=
  finish_zero_cross_of_blank (C := C) live v h permit.count_blank O l i ps gs cs b hg hb ne zero T target

/-- The nonzero cross-result branch reaches the original bounded Euclid stop
on one tick function, without a second classification or external mounting.
The degree-span bound is the caller's, before trimming. -/
theorem finish_positive_cross_of_blank (live : Lanes) (v : SerialPark k) (h : Held)
    (blankCount : h.count=⟨[],[]⟩) (O : Ports) (l : Layout) (i : ℕ)
    (ps gs cs : List (ZMod p)) (b : ZMod p) (hg : gs≠[]) (hb : b≠0)
    (nz : ofDense cs≠0) (hist : List Bool) (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (T : (ZMod p)[X]) (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b])) (ofDense cs))=T)
    (N : ℕ) (divSpan : (gs++[b]).length≤N) (rawSpan : cs.length≤N) :
    let O' := rootPorts O (bank ps)
    let r := bankRow (p := p) O' l i
    let g := bank (gs++[b])
    let f : WordHead := ⟨[],canonicalBits (PublicRemainderDecision.mountedWidth p) b.val⟩
    ∃ (pre : List (ZMod p)) (a : ZMod p) (j : ℕ) (z : PublicEuclidChain.Stop) (F : (ZMod p)[X]),
      a≠0 ∧ cs=(pre++[a])++List.replicate j 0 ∧
      ChargedSegment (tick (C := C) live) (.openingRows v h r g (bank cs) f)
        (.chain (v,h.original,h.block) (.done z)) []
        (PublicRemainderDecision.finishCost p cs.length (bank pre).rest.length j (bank (pre++[a])).rest.length
          g.rest.length+reclaimBudget h+(2+(PublicQuotientRaw.rotationBound p N+PublicEuclidChain.spanBudget p N))) ∧
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized z F ∧ normalize F=T := by
  dsimp only
  have ne : cs≠[] := by intro e; subst cs; exact nz rfl
  cases cross_to_settle_of_blank (C := C) live v h blankCount O l i ps gs cs b hb ne with
  | inl Z => exact (nz Z.1).elim
  | inr P =>
    obtain ⟨_,pre,a,j,ha,rows,H,_⟩ := P
    have same : ofDense cs = ofDense (pre++[a]) :=
      by rw [rows]; exact PublicHigherDerivativeTrim.trailing_zeros (pre++[a]) j
    have span : (pre++[a]).length≤N := by
      have ns := congrArg List.length rows
      simp only [List.length_append,List.length_replicate] at ns
      simp only [List.length_append]
      omega
    obtain ⟨z,F,J,physical,eq⟩ := from_settled_nonzero (C := C) live v h O (bank ps) l i
      gs pre b a hg hb ha hist spent T (same ▸ target) N divSpan span
    rw [same] at H
    exact ⟨pre,a,j,z,F,ha,rows,by simpa only [List.nil_append,rootPorts,restartRow,bankRow] using H.join J,physical,eq⟩

theorem finish_positive_cross (live : Lanes) (v : SerialPark k) (h : Held)
    (permit : Retired C live v h) (O : Ports) (l : Layout) (i : ℕ)
    (ps gs cs : List (ZMod p)) (b : ZMod p) (hg : gs≠[]) (hb : b≠0)
    (nz : ofDense cs≠0) (hist : List Bool) (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (T : (ZMod p)[X]) (target : normalize (EuclideanDomain.gcd (ofDense (gs++[b])) (ofDense cs))=T)
    (N : ℕ) (divSpan : (gs++[b]).length≤N) (rawSpan : cs.length≤N) :
    let O' := rootPorts O (bank ps)
    let r := bankRow (p := p) O' l i
    let g := bank (gs++[b])
    let f : WordHead := ⟨[],canonicalBits (PublicRemainderDecision.mountedWidth p) b.val⟩
    ∃ (pre : List (ZMod p)) (a : ZMod p) (j : ℕ) (z : PublicEuclidChain.Stop) (F : (ZMod p)[X]),
      a≠0 ∧ cs=(pre++[a])++List.replicate j 0 ∧
      ChargedSegment (tick live) (.opening v h permit r g (bank cs) f)
        (.chain (v,h.original,h.block) (.done z)) []
        (PublicRemainderDecision.finishCost p cs.length (bank pre).rest.length j (bank (pre++[a])).rest.length
          g.rest.length+reclaimBudget h+(2+(PublicQuotientRaw.rotationBound p N+PublicEuclidChain.spanBudget p N))) ∧
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized z F ∧ normalize F=T :=
  finish_positive_cross_of_blank (C := C) live v h permit.count_blank O l i ps gs cs b hg hb nz hist spent T target N divSpan rawSpan

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualContinue

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualCross

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicQuotientComplete (Ports bank bankRow)
open PublicSerialResidual (residualKeep residualSource restartRow)
open PublicSerialResidualContinue (Retired)
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

/-- The actual outer unit-result emits tag one and ends that inner sequence.
Its one contracted packet and saved layout feed the regular cross without
another mount, old solve, or reinitialization of the parked heads. -/
theorem from_unit_first_regular {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialIngress.FirstBlockState C k) (v : SerialPark k) (O : Ports)
    (ws cs : List (ZMod p)) (wpos : ws ≠ []) (cpos : cs ≠ [])
    {F : (ZMod p)[X]} (hf : F.Monic) (init : SquarefreeInitialization p F)
    (iw : init.w=ofDense (ws++[1])) (ic : init.c=ofDense (cs++[1]))
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (same : normalize (EuclideanDomain.gcd R G) =
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (unit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) = 1)
    (hist : List Bool) (auth : O.fixed.spentExponent=⟨hist,[]⟩)
    (regular : (!PublicHigherDerivativeGuard.derivativeSeen p 0
      ((denseCoefficientStride p (cs++[1])).map ZMod.val))=false)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialIngress.serialFirstBlockTick live) s
      (.inner v.wire v.flag v.d v.w v.z (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩)) out t) :
    let yp := denseCoefficientStride p (cs++[1])
    ∃ (old : PublicSquarefreeLayerFrame.Result) (l : Layout) (i t₀ : ℕ)
      (gs : List (ZMod p)) (b : ZMod p) (finish : State C k) (budget : ℕ),
      old.keep.row=bankRow (p := p) O l i ∧
      old.keep.y=bank ([1] : List (ZMod p)) ∧ old.count=⟨[],[]⟩ ∧
      (residualKeep old).original=O.normalized ∧
      (∀ tail, readFactors 1 ((residualKeep old).block.rest++tail)=some ([(ofDense (ws++[1]),1)],tail)) ∧
      ChargedSegment (PublicSerialResidual.serialResidualTick live) (.prior (.prior s))
        (.stride v.wire v.flag v.d v.w v.z (residualKeep old)
          (.done (restartRow (bankRow (p := p) O l i) (bank (cs++[1]))) (bank yp))) out t₀ ∧
      Retired C live v (hold (residualKeep old)) ∧
      readPadded (bank yp).rest=some (yp.length-1,ofDense yp) ∧
      (ofDense (cs++[1])=ofDense yp^p ∧ (ofDense yp).natDegree<(ofDense (cs++[1])).natDegree) ∧
      b≠0 ∧ ofDense (gs++[b])=(ofDense yp).derivative ∧
      ChargedSegment (tick live) (.prior (.prior (.prior (.prior (.prior (.prior s)))))) finish out budget ∧
      ((gs=[] ∧ IsUnit (Polynomial.C b : (ZMod p)[X]) ∧ ∃ (l' : Layout) (i' : ℕ),
        finish=.singleton v (restartRow (bankRow (p := p) O l' i') (bank yp)) (bank [b]) (residualKeep old)) ∨
       (gs≠[] ∧ ∃ (lo hi : List (ZMod p)) (l' : Layout) (i' : ℕ),
        yp=lo++hi ∧ hi.length=(gs++[b]).length ∧
        let x := PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b
        normalize (EuclideanDomain.gcd ((ofDense yp).derivative) (ofDense x)) =
          normalize (EuclideanDomain.gcd (ofDense yp) ((ofDense yp).derivative)) ∧
        finish=.cross v (hold (residualKeep old))
          (.ready (restartRow (bankRow (p := p) O l' i') (bank yp)) (bank (gs++[b])) (bank x)
            ⟨[],canonicalBits (PublicRemainderCancel.mountedWidth p) b.val⟩))) := by
  dsimp only
  let yp := denseCoefficientStride p (cs++[1])
  obtain ⟨old,stride,emit,retired,count,original,Cs,read,power,_,_,l,i,layout⟩ :=
    PublicSerialResidual.serial_unit_first_and_residual live s v.wire v.flag v.d v.w v.z O ws cs
      wpos cpos hf init iw ic E same unit out t H
  have source : residualSource old=restartRow (bankRow (p := p) O l i) (bank (cs++[1])) := by
    change old.keep.nextC=bank (cs++[1]) at Cs
    simp only [residualSource,restartRow,layout,Cs]
  rw [source] at stride
  have S : ChargedSegment (PublicSerialResidual.serialResidualTick live) (.prior (.prior s))
      (.stride v.wire v.flag v.d v.w v.z (residualKeep old)
        (.done (restartRow (bankRow (p := p) O l i) (bank (cs++[1]))) (bank yp))) out _ := stride
  have ne : yp≠[] := by
    intro N
    change (!PublicHigherDerivativeGuard.derivativeSeen p 0 (yp.map ZMod.val))=false at regular
    simp [N,PublicHigherDerivativeGuard.derivativeSeen] at regular
  obtain ⟨a,ys,words⟩ := List.exists_cons_of_ne_nil ne
  have Hrun := S
  rw [words] at Hrun
  change (!PublicHigherDerivativeGuard.derivativeSeen p 0 (yp.map ZMod.val))=false at regular
  rw [words] at regular
  obtain ⟨gs,b,finish,budget,hb,D,T,U,_⟩ := from_contracted_regular live (.prior (.prior s)) v
    (residualKeep old) O l i (cs++[1]) ys a hist auth regular out _ Hrun
  rw [← words] at D U
  have permit : Retired C live v (hold (residualKeep old)) :=
    .fromUnit (p := p) s old _ _ out _ retired count S
  exact ⟨old,l,i,_,gs,b,finish,budget,layout,retired,count,original,emit,S,permit,read,power,hb,D,T,U⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualCross

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualContinue

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row)
open PublicQuotientComplete (Ports bank bankRow)
open PublicSerialResidual (residualKeep residualSource restartRow)
open PublicSerialResidualCross (Held SerialPark hold)
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

private abbrev Extras := Bool × PackedHead

def keepTick {A : Type} (f : A → A × List Bool) : Extras × A → (Extras × A) × List Bool
  | (p,s) => let q := f s; ((p,q.1),q.2)

private theorem keepRun {A : Type} (f : A → A × List Bool) (p : Extras)
    (s : A) (n : ℕ) :
    execute (keepTick f) n (p,s) = let q := execute f n s; ((p,q.1),q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,keepTick,ih]

private theorem keepSegment {A : Type} {f : A → A × List Bool} (p : Extras)
    {s z : A} {ev : List Bool} {n : ℕ} (H : ChargedSegment f s z ev n) :
    ChargedSegment (keepTick f) (p,s) (p,z) ev n := by
  obtain ⟨j,hj,J⟩ := H
  exact ⟨j,hj,by rw [keepRun,J]⟩

abbrev AtCross (C k : ℕ) := Sum (PublicSerialThirdContinue.State C k)
  (Extras × PublicSerialResidualCross.State C k)

private def crossStart (s : PublicSerialResidual.ResidualState C k) : PublicSerialResidualCross.State C k :=
  .prior (.prior (.prior (.prior s)))

private def reachedStride : PublicSerialThirdContinue.State C k →
    Option (Extras × PublicSerialResidualCross.State C k)
  | .stride pad extra (r@(.stride _ _ _ _ _ _ (.done ..))) => some ((pad,extra),crossStart r)
  | _ => none

/-- Only the finished actual contracted packet changes controller. Both
already resident parked heads are passed unchanged through the old ticks. -/
def crossTick (live : Lanes) : AtCross C k → AtCross C k × List Bool
  | .inl s => match reachedStride s with
    | some u => (.inr u,[])
    | none => let q := PublicSerialThirdContinue.tick live s; (.inl q.1,q.2)
  | .inr p => let q := keepTick (PublicSerialResidualCross.tick live) p; (.inr q.1,q.2)

private theorem on_cross (live : Lanes) (p : Extras × PublicSerialResidualCross.State C k) (n : ℕ) :
    execute (crossTick live) n (.inr p) =
      let q := execute (keepTick (PublicSerialResidualCross.tick live)) n p; (.inr q.1,q.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,crossTick,ih]

theorem regular_cross_at_stride {p : ℕ} [Fact p.Prime] (live : Lanes)
    (pad : Bool) (extra : PackedHead) (v : SerialPark k) (h : PublicSerialResidual.ResidualKeep)
    (r : Row) (root : PackedHead) (O : Ports) (l : Layout) (i : ℕ)
    (old ps : List (ZMod p)) (hist : List Bool)
    (row : r=restartRow (bankRow (p := p) O l i) (bank old))
    (rootEq : root=bank ps)
    (auth : O.fixed.spentExponent=⟨hist,[]⟩)
    (reg : (!PublicHigherDerivativeGuard.derivativeSeen p 0 (ps.map ZMod.val))=false) :
    let s : PublicSerialResidual.ResidualState C k :=
      .stride v.wire v.flag v.d v.w v.z h (.done r root)
    ∃ (gs : List (ZMod p)) (b : ZMod p) (finish : PublicSerialResidualCross.State C k) (cap : ℕ),
      b≠0 ∧ ofDense (gs++[b])=(ofDense ps).derivative ∧
      ChargedSegment (crossTick live) (.inl (.stride pad extra s))
        (.inr ((pad,extra),finish)) [] (1+cap) ∧
      ((gs=[] ∧ IsUnit (Polynomial.C b : (ZMod p)[X]) ∧ ∃ (l' : Layout) (i' : ℕ),
        finish=.singleton v (restartRow (bankRow (p := p) O l' i') (bank ps)) (bank [b]) h) ∨
       (gs≠[] ∧ ∃ (lo hi : List (ZMod p)) (l' : Layout) (i' : ℕ),
        ps=lo++hi ∧ hi.length=(gs++[b]).length ∧
        let x := PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b
        normalize (EuclideanDomain.gcd ((ofDense ps).derivative) (ofDense x)) =
          normalize (EuclideanDomain.gcd (ofDense ps) ((ofDense ps).derivative)) ∧
        finish=.cross v (hold h)
          (.ready (restartRow (bankRow (p := p) O l' i') (bank ps)) (bank (gs++[b])) (bank x)
            ⟨[],canonicalBits (PublicRemainderCancel.mountedWidth p) b.val⟩))) ∧
      (gs≠[] → cap=PublicSerialResidualCross.regularPositiveCrossCost p h.w h.b old.length ps.length
        (ofDense ps).derivative.natDegree) := by
  dsimp only
  subst r root
  let s : PublicSerialResidual.ResidualState C k :=
    .stride v.wire v.flag v.d v.w v.z h (.done (restartRow (bankRow (p := p) O l i) (bank old)) (bank ps))
  have ne : ps≠[] := by
    intro N
    simp [N,PublicHigherDerivativeGuard.derivativeSeen] at reg
  obtain ⟨c,ys,rfl⟩ := List.exists_cons_of_ne_nil ne
  have E : ChargedSegment (PublicSerialResidual.serialResidualTick live) s
      (.stride v.wire v.flag v.d v.w v.z h
        (.done (restartRow (bankRow (p := p) O l i) (bank old)) (bank (c::ys)))) [] 0 :=
    ⟨0,by decide,rfl⟩
  obtain ⟨gs,b,finish,cap,hb,D,Run,shape,paid⟩ := PublicSerialResidualCross.from_contracted_regular live s v h
    O l i old ys c hist auth reg [] 0 E
  let pack := (pad,extra)
  have A : ChargedSegment (crossTick live) (.inl (.stride pad extra s))
      (.inr (pack,crossStart s)) [] 1 := ⟨1,by decide,rfl⟩
  obtain ⟨n,hn,N⟩ := keepSegment pack Run
  have B : ChargedSegment (crossTick live) (.inr (pack,crossStart s))
      (.inr (pack,finish)) [] cap := ⟨n,hn,by rw [on_cross]; simp only [crossStart,N]⟩
  exact ⟨gs,b,finish,cap,hb,D,by simpa only [List.nil_append] using A.join B,shape,
    by simpa only [Nat.zero_add] using paid⟩

/-- From the literal later stride fence, execute the existing regular restart
and cross; do not replay the ordinary prefix or reclaim its occupied scalar. -/
theorem later_stride_cross {p : ℕ} [Fact p.Prime] (live : Lanes)
    {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : PublicSquarefreeGcd.InnerAdmission p entry W G)
    (m : PublicSerialThirdContinue.Meta k) (before : PackedHead)
    (old : PublicSerialThirdContinue.Carry k) (l : Layout) (i : ℕ)
    (cs ps : List (ZMod p))
    (row : old.v.keep.row=bankRow (p := p) a.ports l i)
    (Cs : old.v.keep.nextC=bank (cs++[1]))
    (Y : old.v.keep.y=bank ([1] : List (ZMod p))) (count : old.v.count=⟨[],[]⟩)
    (spentTag : old.v.tags.rest=[])
    (reg : (!PublicHigherDerivativeGuard.derivativeSeen p 0 (ps.map ZMod.val))=false)
    (out : List Bool) (t u : ℕ)
    (H : ChargedSegment (PublicSerialThirdContinue.tick (C := C) live)
      (.next (.gcd m.wire m.flag m.d m.w m.z m.pad before
        (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩))) (.innerDone old) out t)
    (J : ChargedSegment (PublicSerialThirdContinue.tick (C := C) live) (.innerDone old)
      (.stride old.m.pad old.extra (.stride old.m.wire old.m.flag old.m.d old.m.w old.m.z
        (residualKeep old.v) (.done (residualSource old.v) (bank ps)))) [] u) :
    let v : SerialPark k := ⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩
    let h := residualKeep old.v
    let s : PublicSerialResidual.ResidualState C k :=
      .stride v.wire v.flag v.d v.w v.z h (.done (residualSource old.v) (bank ps))
    Retired C live v (hold h) ∧
    ∃ (gs : List (ZMod p)) (b : ZMod p) (finish : PublicSerialResidualCross.State C k) (cap : ℕ),
      b≠0 ∧ ofDense (gs++[b])=(ofDense ps).derivative ∧
      ChargedSegment (crossTick live) (.inl (.stride old.m.pad old.extra s))
        (.inr ((old.m.pad,old.extra),finish)) [] (1+cap) ∧
      ((gs=[] ∧ IsUnit (Polynomial.C b : (ZMod p)[X]) ∧ ∃ (l' : Layout) (i' : ℕ),
        finish=.singleton v (restartRow (bankRow (p := p) a.ports l' i') (bank ps)) (bank [b]) h) ∨
       (gs≠[] ∧ ∃ (lo hi : List (ZMod p)) (l' : Layout) (i' : ℕ),
        ps=lo++hi ∧ hi.length=(gs++[b]).length ∧
        let x := PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b
        normalize (EuclideanDomain.gcd ((ofDense ps).derivative) (ofDense x)) =
          normalize (EuclideanDomain.gcd (ofDense ps) ((ofDense ps).derivative)) ∧
        finish=.cross v (hold h)
          (.ready (restartRow (bankRow (p := p) a.ports l' i') (bank ps)) (bank (gs++[b])) (bank x)
            ⟨[],canonicalBits (PublicRemainderCancel.mountedWidth p) b.val⟩))) := by
  dsimp only
  constructor
  · exact .fromOrdinary a m before old (bank ps) rfl Y count spentTag out t u H J
  obtain ⟨exp,auth,_,_⟩ := a.auth
  obtain ⟨gs,b,finish,cap,hb,D,Run,shape,_⟩ := regular_cross_at_stride (C := C) live old.m.pad old.extra
    ⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩ (residualKeep old.v)
    (residualSource old.v) (bank ps) a.ports l i (cs++[1]) ps exp.reverse
    (by simp only [residualSource,restartRow,row,Cs]) rfl auth reg
  exact ⟨gs,b,finish,cap,hb,D,Run,shape⟩

private theorem through_raw_stride (live : Lanes)
    (s z : PublicSerialThirdContinue.State C k) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialThirdContinue.tick live) s z out t) :
    ChargedSegment (crossTick live) (.inl s) (.inl z) out t := by
  have idle (q : PublicSerialThirdContinue.State C k) (h : (reachedStride q).isSome=true) :
      PublicSerialThirdContinue.tick live q=(q,[]) := by
    cases q with
    | stride pad extra r =>
      cases r with
      | stride wire flag d w z h₀ f => cases f <;> first | rfl | cases h
      | _ => cases h
    | _ => cases h
  have go (q : PublicSerialThirdContinue.State C k) (h : (reachedStride q).isSome=false) :
      crossTick live (.inl q) =
        (.inl ((PublicSerialThirdContinue.tick live q).1),(PublicSerialThirdContinue.tick live q).2) := by
    cases E : reachedStride q with
    | none => simp [crossTick,E]
    | some r => simp [E] at h
  obtain ⟨n,hn,N⟩ := H
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch (fun q => (reachedStride q).isSome)
    (PublicSerialThirdContinue.tick live) (crossTick live) Sum.inl idle go n s z out N
  exact ⟨j,hj.trans hn,J⟩

/-- Continue the real raw ordinary and stride receipts at the existing
regular fence. The singleton sibling still has no cross or settle step. -/
theorem raw_stride_regular_cross {p : ℕ} [Fact p.Prime] (live : Lanes)
    (modulus raw : List Bool) (left right : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (old : PublicSerialThirdContinue.Carry k) (O : Ports) (l : Layout) (i : ℕ)
    (cs ps : List (ZMod p)) (hist : List Bool)
    (row : old.v.keep.row=bankRow (p := p) O l i)
    (Cs : old.v.keep.nextC=bank (cs++[1]))
    (auth : O.fixed.spentExponent=⟨hist,[]⟩)
    (unit : old.v.keep.y=bank ([1] : List (ZMod p)))
    (words : PublicSerialThirdContinue.RetirementWords old.v)
    (reg : (!PublicHigherDerivativeGuard.derivativeSeen p 0 (ps.map ZMod.val))=false)
    (out : List Bool) (t u : ℕ)
    (H : ChargedSegment (PublicSerialThirdContinue.tick (C := C) live)
      (rawOrdinaryStart modulus raw left right work) (.innerDone old) out t)
    (J : ChargedSegment (PublicSerialThirdContinue.tick (C := C) live) (.innerDone old)
      (.stride old.m.pad old.extra (.stride old.m.wire old.m.flag old.m.d old.m.w old.m.z
        (residualKeep old.v) (.done (residualSource old.v) (bank ps)))) [] u) :
    let v : SerialPark k := ⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩
    let h := residualKeep old.v
    Retired C live v (hold h) ∧
    ∃ (gs : List (ZMod p)) (b : ZMod p) (finish : PublicSerialResidualCross.State C k) (cap : ℕ),
      b≠0 ∧ ofDense (gs++[b])=(ofDense ps).derivative ∧
      ChargedSegment (crossTick live) (.inl (rawOrdinaryStart modulus raw left right work))
        (.inr ((old.m.pad,old.extra),finish)) out (t+u+(1+cap)) ∧
      ((gs=[] ∧ IsUnit (Polynomial.C b : (ZMod p)[X]) ∧ ∃ (l' : Layout) (i' : ℕ),
        finish=.singleton v (restartRow (bankRow (p := p) O l' i') (bank ps)) (bank [b]) h) ∨
       (gs≠[] ∧ ∃ (lo hi : List (ZMod p)) (l' : Layout) (i' : ℕ),
        ps=lo++hi ∧ hi.length=(gs++[b]).length ∧
        let x := PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b
        normalize (EuclideanDomain.gcd ((ofDense ps).derivative) (ofDense x)) =
          normalize (EuclideanDomain.gcd (ofDense ps) ((ofDense ps).derivative)) ∧
        finish=.cross v (hold h)
          (.ready (restartRow (bankRow (p := p) O l' i') (bank ps)) (bank (gs++[b])) (bank x)
            ⟨[],canonicalBits (PublicRemainderCancel.mountedWidth p) b.val⟩))) := by
  dsimp only
  constructor
  · exact .fromRawOrdinary modulus raw left right work old (bank ps) rfl unit words out t u H J
  obtain ⟨gs,b,finish,cap,hb,D,Run,shape,_⟩ := regular_cross_at_stride (C := C)
    live old.m.pad old.extra ⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩ (residualKeep old.v) (residualSource old.v) (bank ps) O l i (cs++[1]) ps hist
    (by simp only [residualSource,restartRow,row,Cs]) rfl auth reg
  have front := through_raw_stride live _ _ _ _ (H.join J)
  exact ⟨gs,b,finish,cap,hb,D,by simpa only [List.append_nil] using front.join Run,shape⟩

/-- The non-reclamation part of the actual zero or positive settlement.
The reclaim allowance remains the one for the original two held heads. -/
def settleCoreCap (p rows : ℕ) : ℕ :=
  let cells := rows*(PublicRemainderDecision.mountedWidth p+1)
  max (PublicRemainderDecision.zeroCostTotal p rows+2)
    (PublicRemainderDecision.finishCost p rows cells rows cells cells+
      (2+(PublicQuotientRaw.rotationBound p rows+PublicEuclidChain.spanBudget p rows)))

/-- The actual cross-ready constructor gives all fields for the existing
classification admission. Both zero and nonzero run its original paid rows.
This does not merge or rerun the previous Cross or ordinary controller. -/
theorem settle_reached_cross_of_blank {p : ℕ} [Fact p.Prime] (live : Lanes)
    (pad : Bool) (extra : PackedHead) (v : SerialPark k) (h : Held)
    (blankCount : h.count=⟨[],[]⟩) (O : Ports) (l : Layout) (i : ℕ)
    (ps lo hi gs : List (ZMod p)) (b : ZMod p) (hg : gs≠[]) (hb : b≠0)
    (split : ps=lo++hi) (span : hi.length=(gs++[b]).length) (hist : List Bool)
    (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (D : ofDense (gs++[b])=(ofDense ps).derivative)
    (G : normalize (EuclideanDomain.gcd ((ofDense ps).derivative)
        (ofDense (PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b))) =
      normalize (EuclideanDomain.gcd (ofDense ps) ((ofDense ps).derivative))) :
    let O' := rootPorts O (bank ps)
    let r := restartRow (bankRow (p := p) O l i) (bank ps)
    let g := bank (gs++[b])
    let f : WordHead := ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩
    let x := bank (PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b)
    ∃ (stop : PublicEuclidChain.Stop) (P : (ZMod p)[X]) (cap : ℕ),
      ChargedSegment (keepTick (tick (C := C) live)) ((pad,extra),.openingRows v h r g x f)
        ((pad,extra),.chain (v,h.original,h.block) (.done stop)) [] cap ∧
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized stop P ∧
      normalize P=normalize (EuclideanDomain.gcd (ofDense ps) ((ofDense ps).derivative)) ∧
      (∃ core : ℕ, cap=core+reclaimBudget h ∧ core≤settleCoreCap p ps.length) := by
  dsimp only
  let cs := PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b
  let target := normalize (EuclideanDomain.gcd (ofDense ps) ((ofDense ps).derivative))
  have T : normalize (EuclideanDomain.gcd (ofDense (gs++[b])) (ofDense cs))=target := by
    rw [D]
    exact G
  have dSpan : (gs++[b]).length≤ps.length := by
    rw [← span,split,List.length_append]
    omega
  have len : cs.length=ps.length := by
    simp only [cs,PublicRemainderCancel.crossCoeffs,split,List.length_append,List.length_zipWith,
      List.length_map,span,Nat.min_self]
  have ne : cs≠[] := by
    intro N
    rw [N,List.length_nil] at len
    simp only [List.length_append,List.length_cons,List.length_nil] at dSpan
    omega
  by_cases Z : ofDense cs=0
  · have R := finish_zero_cross_of_blank (C := C) live v h blankCount O l i ps gs cs b hg hb ne Z target T
    refine ⟨_,_,_,keepSegment (pad,extra) R.1,R.2.1,R.2.2,?_⟩
    refine ⟨PublicRemainderDecision.zeroCostTotal p cs.length+2,by omega,?_⟩
    rw [len]
    exact le_max_left _ _
  · obtain ⟨pre,a,j,stop,P,_,rows,R,physical,eq⟩ :=
      finish_positive_cross_of_blank (C := C) live v h blankCount O l i ps gs cs b hg hb Z hist spent target T ps.length dSpan len.le
    refine ⟨stop,P,_,keepSegment (pad,extra) R,physical,eq,?_⟩
    let w := PublicRemainderDecision.mountedWidth p
    let cells := ps.length*(w+1)
    have count := congrArg List.length rows
    simp only [len,List.length_append,List.length_singleton,List.length_replicate] at count
    have dropFit : j≤ps.length := by omega
    have packedFit (xs : List (ZMod p)) (fit : xs.length≤ps.length) :
        (bank xs).rest.length≤cells := by
      change (paddedCoefficients xs).length≤cells
      rw [PublicRemainderFinite.paddedSpan]
      exact Nat.mul_le_mul_right _ fit
    have preFit := packedFit pre (by omega)
    have keptFit := packedFit (pre++[a]) (by simp only [List.length_append,List.length_singleton]; omega)
    have dropped := Nat.mul_le_mul_right (PublicHigherDerivativeTrim.zeroCost w) dropFit
    have trimFit : PublicRemainderDecision.tailCost w (bank pre).rest.length j≤
        PublicRemainderDecision.tailCost w cells ps.length := by
      unfold PublicRemainderDecision.tailCost
      omega
    have compareFit : PublicRemainderDecision.compareCost (bank (pre++[a])).rest.length
        (bank (gs++[b])).rest.length≤PublicRemainderDecision.compareCost cells cells := by
      have least := (min_le_left (bank (pre++[a])).rest.length (bank (gs++[b])).rest.length).trans keptFit
      unfold PublicRemainderDecision.compareCost
      rw [min_self]
      omega
    have finishFit : PublicRemainderDecision.finishCost p cs.length (bank pre).rest.length j
        (bank (pre++[a])).rest.length (bank (gs++[b])).rest.length≤
        PublicRemainderDecision.finishCost p ps.length cells ps.length cells cells := by
      simpa only [PublicRemainderDecision.finishCost,len,w] using
        Nat.add_le_add (Nat.add_le_add_left (Nat.add_le_add_right trimFit 1) (PublicRemainderDecision.admitCost p ps.length))
          (Nat.add_le_add_right compareFit 1)
    let chain := 2+(PublicQuotientRaw.rotationBound p ps.length+PublicEuclidChain.spanBudget p ps.length)
    refine ⟨PublicRemainderDecision.finishCost p cs.length (bank pre).rest.length j (bank (pre++[a])).rest.length
      (bank (gs++[b])).rest.length+chain,by dsimp only [chain]; omega,?_⟩
    exact (Nat.add_le_add_right finishFit chain).trans (le_max_right _ _)


theorem settle_reached_cross {p : ℕ} [Fact p.Prime] (live : Lanes)
    (pad : Bool) (extra : PackedHead) (v : SerialPark k) (h : Held)
    (permit : Retired C live v h) (O : Ports) (l : Layout) (i : ℕ)
    (ps lo hi gs : List (ZMod p)) (b : ZMod p) (hg : gs≠[]) (hb : b≠0)
    (split : ps=lo++hi) (span : hi.length=(gs++[b]).length) (hist : List Bool)
    (spent : O.fixed.spentExponent=⟨hist,[]⟩)
    (D : ofDense (gs++[b])=(ofDense ps).derivative)
    (G : normalize (EuclideanDomain.gcd ((ofDense ps).derivative)
        (ofDense (PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b))) =
      normalize (EuclideanDomain.gcd (ofDense ps) ((ofDense ps).derivative))) :
    let O' := rootPorts O (bank ps)
    let r := restartRow (bankRow (p := p) O l i) (bank ps)
    let g := bank (gs++[b])
    let f : WordHead := ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩
    let x := bank (PublicRemainderCancel.crossCoeffs lo hi (gs++[b]) b)
    ∃ (stop : PublicEuclidChain.Stop) (P : (ZMod p)[X]) (cap : ℕ),
      ChargedSegment (keepTick (tick live)) ((pad,extra),.opening v h permit r g x f)
        ((pad,extra),.chain (v,h.original,h.block) (.done stop)) [] cap ∧
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized stop P ∧
      normalize P=normalize (EuclideanDomain.gcd (ofDense ps) ((ofDense ps).derivative)) := by
  obtain ⟨stop,P,cap,H,physical,gcd,_⟩ :=
    settle_reached_cross_of_blank (C := C) live pad extra v h permit.count_blank O l i ps lo hi gs b hg hb split span hist spent D G
  exact ⟨stop,P,cap,H,physical,gcd⟩

abbrev AtSettle (C k : ℕ) (live : Lanes) :=
  Sum (AtCross C k) (Extras × State C k live)

private def settleInlet (live : Lanes) : AtCross C k → Option (Extras × State C k live)
  | .inr (extras,.cross v h (.ready r g x b)) =>
    let q := tick live (.openingRows v h r g x b)
    some (extras,q.1)
  | _ => none

/-- Take the paid opening step directly from the actual Cross-ready row.
The stopped singleton and pure siblings never enter this inlet. -/
def rawSettleTick (live : Lanes) : AtSettle C k live → AtSettle C k live × List Bool
  | .inl s => match settleInlet live s with
    | some a => (.inr a,[])
    | none => let q := crossTick live s; (.inl q.1,q.2)
  | .inr p => let q := keepTick (tick live) p; (.inr q.1,q.2)

private theorem through_cross_ready (live : Lanes) {s z : AtCross C k} {out : List Bool} {n : ℕ}
    (H : ChargedSegment (crossTick live) s z out n) :
    ChargedSegment (rawSettleTick live) (.inl s) (.inl z) out n := by
  have idle (q : AtCross C k) (W : (settleInlet live q).isSome=true) :
      crossTick live q=(q,[]) := by
    rcases q with a | ⟨extras,c⟩
    · cases W
    cases c with
    | cross _ _ call => cases call <;> first | rfl | cases W
    | _ => cases W
  have go (q : AtCross C k) (W : (settleInlet live q).isSome=false) :
      rawSettleTick live (.inl q) = (.inl (crossTick live q).1,(crossTick live q).2) := by
    cases E : settleInlet live q with
    | none => simp only [rawSettleTick,E]
    | some => simp [E] at W
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨u,hu,U⟩ := PublicHigherCutoffFourth.before_switch
    (fun q => (settleInlet live q).isSome) (crossTick live) (rawSettleTick live) Sum.inl idle go j s z out J
  exact ⟨u,hu.trans hj,U⟩

private theorem on_settle (live : Lanes) (p : Extras × State C k live) (n : ℕ) :
    execute (rawSettleTick live) n (.inr p) =
      let q := execute (keepTick (tick live)) n p; (.inr q.1,q.2) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,rawSettleTick,ih]

private theorem receive_ready (live : Lanes) (extras : Extras) (v : SerialPark k) (h : Held)
    (r : Row) (g x : PackedHead) (b : WordHead) (stop : PublicEuclidChain.Stop) {n : ℕ}
    (H : ChargedSegment (keepTick (tick (C := C) live)) (extras,.openingRows v h r g x b)
      (extras,.chain (v,h.original,h.block) (.done stop)) [] n) :
    ChargedSegment (rawSettleTick (C := C) live) (.inl (.inr (extras,.cross v h (.ready r g x b))))
      (.inr (extras,.chain (v,h.original,h.block) (.done stop))) [] n := by
  obtain ⟨j,hj,J⟩ := H
  cases j with
  | zero => cases (congrArg (fun x => x.1.2) J)
  | succ j =>
    let a : Extras × State C k live :=
      (extras,.decidingRows v h (PublicRemainderSettle.admit r g x b))
    have step : rawSettleTick (C := C) live (.inl (.inr (extras,.cross v h (.ready r g x b)))) =
        (.inr a,[]) := rfl
    have Q : execute (keepTick (tick live)) j a =
        ((extras,.chain (v,h.original,h.block) (.done stop)),[]) := by
      simpa only [execute.eq_2,keepTick,tick,a,List.nil_append] using J
    exact ⟨j+1,hj,by simp only [execute.eq_2,step,on_settle,Q,List.nil_append]⟩

/-- Start at a received, idle stride on the same board. The actual row fixes
both normalized input and modulus; the actual reclaimed count bounds the
old settle path. There is no assumption of a new raw admission. -/
theorem regular_settled_at_stride {p : ℕ} [Fact p.Prime] (live : Lanes)
    (pad : Bool) (extra : PackedHead) (v : SerialPark k) (h : PublicSerialResidual.ResidualKeep)
    (r : Row) (root : PackedHead) (O : Ports) (l : Layout) (i : ℕ)
    (old ps : List (ZMod p)) (hist : List Bool)
    (row : r=restartRow (bankRow (p := p) O l i) (bank old))
    (rootEq : root=bank ps) (auth : O.fixed.spentExponent=⟨hist,[]⟩)
    (count : h.count=⟨[],[]⟩) (positive : 0 < (ofDense ps).derivative.natDegree) :
    let s : PublicSerialResidual.ResidualState C k :=
      .stride v.wire v.flag v.d v.w v.z h (.done r root)
    let O' := rootPorts O (bank ps)
    ∃ (stop : PublicEuclidChain.Stop) (P : (ZMod p)[X]) (cross settle : ℕ),
      ChargedSegment (rawSettleTick live) (.inl (.inl (.stride pad extra s)))
        (.inr ((pad,extra),.chain (v,h.original,h.block) (.done stop)))
        [] ((1+cross)+settle) ∧
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized stop P ∧
      normalize P=normalize (EuclideanDomain.gcd (ofDense ps) ((ofDense ps).derivative)) ∧
      (∃ core : ℕ, settle=core+reclaimBudget (hold h) ∧ core≤settleCoreCap p ps.length) ∧
      cross=PublicSerialResidualCross.regularPositiveCrossCost p h.w h.b old.length ps.length
        (ofDense ps).derivative.natDegree := by
  dsimp only
  have reg : (!PublicHigherDerivativeGuard.derivativeSeen p 0 (ps.map ZMod.val))=false := by
    cases E : PublicHigherDerivativeGuard.derivativeSeen p 0 (ps.map ZMod.val) with
    | true => rfl
    | false =>
      have Z := (PublicHigherDerivativeGuard.derivative_zero ps).1 E
      simp only [Z,natDegree_zero,Nat.lt_irrefl] at positive
  obtain ⟨gs,b,finish,cross,hb,D,Run,shape,paid⟩ := regular_cross_at_stride (C := C) live
    pad extra v h r root O l i old ps hist row rootEq auth reg
  have dg := PublicFactorInputCodec.ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept gs b hb)
  rcases shape with ⟨empty,_⟩ | ⟨nonempty,lo,hi,l',i',split,span,G,fin⟩
  · rw [← D, dg, empty] at positive
    simp at positive
  · subst finish
    have count' : (hold h).count=⟨[],[]⟩ := count
    obtain ⟨stop,P,settle,S,phys,value,bill⟩ := settle_reached_cross_of_blank (C := C) live pad extra _ _
      count' O l' i' ps lo hi gs b nonempty hb split span hist auth D G
    have A := through_cross_ready live Run
    have B := receive_ready live _ _ _ _ _ _ _ stop S
    exact ⟨stop,P,cross,settle,by simpa only [List.nil_append,hold] using A.join B,phys,value,bill,paid nonempty⟩

/-- One measured run on the original raw board through regular positive
Cross and its owned settlement. The opening tick is the switch itself. -/
theorem raw_stride_regular_settled {p : ℕ} [Fact p.Prime] (live : Lanes)
    (modulus raw : List Bool) (left right : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (old : PublicSerialThirdContinue.Carry k) (O : Ports) (l : Layout) (i : ℕ)
    (cs ps : List (ZMod p)) (hist : List Bool)
    (row : old.v.keep.row=bankRow (p := p) O l i)
    (Cs : old.v.keep.nextC=bank (cs++[1]))
    (auth : O.fixed.spentExponent=⟨hist,[]⟩)
    (unit : old.v.keep.y=bank ([1] : List (ZMod p)))
    (words : PublicSerialThirdContinue.RetirementWords old.v)
    (positive : 0 < (ofDense ps).derivative.natDegree)
    (out : List Bool) (t u : ℕ)
    (H : ChargedSegment (PublicSerialThirdContinue.tick (C := C) live)
      (rawOrdinaryStart modulus raw left right work) (.innerDone old) out t)
    (J : ChargedSegment (PublicSerialThirdContinue.tick (C := C) live) (.innerDone old)
      (.stride old.m.pad old.extra (.stride old.m.wire old.m.flag old.m.d old.m.w old.m.z
        (residualKeep old.v) (.done (residualSource old.v) (bank ps)))) [] u) :
    let v : SerialPark k := ⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩
    let h := hold (residualKeep old.v)
    let O' := rootPorts O (bank ps)
    ∃ (stop : PublicEuclidChain.Stop) (P : (ZMod p)[X]) (cross settle : ℕ),
      ChargedSegment (rawSettleTick (C := C) live) (.inl (.inl (rawOrdinaryStart modulus raw left right work)))
        (.inr ((old.m.pad,old.extra),.chain (v,h.original,h.block) (.done stop)))
        out (t+u+(1+cross)+settle) ∧
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized stop P ∧
      normalize P=normalize (EuclideanDomain.gcd (ofDense ps) ((ofDense ps).derivative)) ∧
      ReclaimIncluded h settle := by
  dsimp only
  have permit : Retired C live
      ⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩ (hold (residualKeep old.v)) :=
    .fromRawOrdinary modulus raw left right work old (bank ps) rfl unit words out t u H J
  obtain ⟨stop,P,cross,settle,tail,phys,value,⟨core,bill,_⟩,_⟩ := regular_settled_at_stride (C := C) live
    old.m.pad old.extra ⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩ (residualKeep old.v) (residualSource old.v) (bank ps) O l i (cs++[1]) ps hist
    (by simp only [residualSource,restartRow,row,Cs]) rfl auth permit.count_blank positive
  have cross := through_raw_stride live _ _ _ _ (H.join J)
  have front := through_cross_ready live cross
  exact ⟨stop,P,_,_,by simpa only [List.append_nil,Nat.add_assoc,hold] using front.join tail,phys,value,⟨core,bill⟩⟩

/-- The extra packed head is transferred from its retired role to the
initializer. The old original and block stay in their separate Park. -/
inductive RestartInitializer (C k : ℕ) (live : Lanes) where
  | prior (s : AtSettle C k live)
  | reclaim (pad : Bool) (park : Park k) (s : PublicEuclidChain.Stop) (w : PublicRemainderSettle.Wipe PackedCell)
  | quotient (pad : Bool) (park : Park k) (s : PublicQuotientLoop.State)

private def restartInitInlet {live : Lanes} :
    AtSettle C k live → Option (RestartInitializer C k live)
  | .inr ((pad,q),.chain park (.done (s@(.unit ..))))
  | .inr ((pad,q),.chain park (.done (s@(.divisor ..)))) =>
    some (.reclaim pad park s ⟨.seek,q.past,q.rest⟩)
  | _ => none

private def restartQuotient (s : PublicEuclidChain.Stop) (q : PackedHead) : PublicQuotientLoop.State :=
  .run (.first (.prior (.prior (PublicEuclidMonic.admit s)) q))

def restartInitializerTick (live : Lanes) :
    RestartInitializer C k live → RestartInitializer C k live × List Bool
  | .prior s => match restartInitInlet s with
    | some q => (q,[])
    | none => let q := rawSettleTick live s; (.prior q.1,q.2)
  | .reclaim pad park s w => match w.mode with
    | .done => (.quotient pad park (restartQuotient s ⟨w.past,w.rest⟩),[])
    | _ => let q := PublicRemainderSettle.wipeTick w; (.reclaim pad park s q.1,q.2)
  | .quotient pad park s =>
    let q := PublicQuotientLoop.tick s
    (.quotient pad park q.1,q.2)

private def extraClearCost (q : PackedHead) : ℕ :=
  (q.rest.length+1)+(q.rest.length+q.past.length+1)

def restartReserveCost (q : PackedHead) : ℕ := 1+(extraClearCost q+1)

private theorem retire_extra (live : Lanes) (pad : Bool) (park : Park k)
    (stop : PublicEuclidChain.Stop) (q : PackedHead) :
    ChargedSegment (restartInitializerTick (C := C) live)
      (.reclaim pad park stop ⟨.seek,q.past,q.rest⟩)
      (.quotient pad park (restartQuotient stop ⟨[],[]⟩)) [] (extraClearCost q+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick wiped
    (RestartInitializer.reclaim (C := C) (live := live) pad park stop)
    (fun w => RestartInitializer.quotient pad park (restartQuotient stop ⟨w.past,w.rest⟩))
    ?_ ?_ ?_ _ ⟨.seek,q.past,q.rest⟩ ⟨.done,[],[]⟩ []
    (PublicRemainderSettle.wipe_from_split q.past q.rest) rfl
  all_goals
    rintro ⟨m,ps,rs⟩ E
    cases m <;> first | rfl | cases E

private theorem on_restart_quotient (live : Lanes) (pad : Bool) (park : Park k)
    (s : PublicQuotientLoop.State) (n : ℕ) :
    execute (restartInitializerTick (C := C) live) n (.quotient pad park s) =
      let q := execute PublicQuotientLoop.tick n s; (.quotient pad park q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,restartInitializerTick,ih]

private theorem before_restart_initializer (live : Lanes) {start stop : AtSettle C k live}
    {out : List Bool} {t : ℕ} (H : ChargedSegment (rawSettleTick live) start stop out t) :
    ChargedSegment (restartInitializerTick live) (.prior start) (.prior stop) out t := by
  have idle (s : AtSettle C k live) (E : (restartInitInlet s).isSome=true) :
      rawSettleTick live s=(s,[]) := by
    rcases s with a | ⟨⟨b,q⟩,s⟩
    · cases E
    cases s with
    | chain _ s => cases s <;> first | rfl | cases E
    | _ => cases E
  have go (s : AtSettle C k live) (E : (restartInitInlet s).isSome=false) :
      restartInitializerTick live (.prior s) =
        (.prior (rawSettleTick live s).1,(rawSettleTick live s).2) := by
    cases W : restartInitInlet s with
    | none => simp only [restartInitializerTick,W]
    | some => simp [W] at E
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨n,hn,N⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (restartInitInlet s).isSome) (rawSettleTick live) (restartInitializerTick live)
    RestartInitializer.prior idle go j start stop out J
  exact ⟨n,hn.trans hj,N⟩

private theorem restart_from_stop (live : Lanes) {start : AtSettle C k live}
    (pad : Bool) (park : Park k) (stop : PublicEuclidChain.Stop) (extra : PackedHead)
    (ready : restartInitInlet (live := live) (.inr ((pad,extra),.chain park (.done stop))) =
      some (RestartInitializer.reclaim (C := C) pad park stop ⟨.seek,extra.past,extra.rest⟩))
    {out ev : List Bool} {t cap : ℕ} {z : PublicQuotientLoop.State}
    (H : ChargedSegment (rawSettleTick live) start (.inr ((pad,extra),.chain park (.done stop))) out t)
    (Q : ChargedSegment PublicQuotientLoop.tick (restartQuotient stop ⟨[],[]⟩) z ev cap) :
    ChargedSegment (restartInitializerTick live) (.prior start) (.quotient pad park z)
      (out++ev) (t+restartReserveCost extra+cap) := by
  have front := before_restart_initializer live H
  have gate : ChargedSegment (restartInitializerTick (C := C) live)
      (.prior (.inr ((pad,extra),.chain park (.done stop))))
      (.reclaim pad park stop ⟨.seek,extra.past,extra.rest⟩) [] 1 := by
    refine ⟨1,by decide,?_⟩
    simp [execute,restartInitializerTick,ready]
  obtain ⟨k,hk,K⟩ := Q
  have tail : ChargedSegment (restartInitializerTick (C := C) live)
      (.quotient pad park (restartQuotient stop ⟨[],[]⟩)) (.quotient pad park z) ev cap :=
    ⟨k,hk,by rw [on_restart_quotient,K]⟩
  simpa only [restartReserveCost,List.append_nil,Nat.add_assoc] using
    ((front.join gate).join (retire_extra live pad park stop extra)).join tail

/-- The same paid divider or unit initializer consumes any real settled endpoint. -/
theorem settled_initializer {p : ℕ} [Fact p.Prime] (live : Lanes)
    {start : AtSettle C k live} (pad : Bool) (extra : PackedHead) (park : Park k)
    (O : Ports) (fs : List (ZMod p))
    (stop : PublicEuclidChain.Stop) (P : (ZMod p)[X]) (e : List Bool)
    (auth : O.fixed.spentExponent=⟨e.reverse,[]⟩) (power : ResultReissue.exponentFold e 0=p-2)
    (phys : PublicEuclidChain.Physical O.word O.fixed O.original (bank (fs++[1])) stop P)
    (gcd : normalize P = normalize (EuclideanDomain.gcd (ofDense (fs++[1])) (ofDense (fs++[1])).derivative))
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (rawSettleTick live) start
      (.inr ((pad,extra),.chain park (.done stop))) out t) :
    let R := rootPorts O (bank (fs++[1]))
    let F := ofDense (fs++[1])
    let init := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    let start := RestartInitializer.prior start
    (∃ (gs cs : List (ZMod p)) (q : PublicQuotientComplete.Terminal p) (ev : List Bool),
      ChargedSegment (restartInitializerTick live) start
        (.quotient pad park (.emit (.ready (PublicQuotientComplete.saved R gs q) (bank cs))))
        (out++ev) (t+restartReserveCost extra+
          PublicQuotientFresh.divisorToEmitBudget p (fs.length+1) (gs.length+1) e) ∧
      (PublicQuotientComplete.saved R gs q).row.output=bank (fs++[1]) ∧
      CanonicalDense cs ∧ gs≠[] ∧ ofDense (gs++[1])=init.c ∧ ofDense cs=init.w) ∨
    (∃ (l : Layout) (i : ℕ) (b : WordHead),
      let retired := match stop with | .unit _ g _ _ _ => g.rest.length | _ => 0
      ChargedSegment (restartInitializerTick live) start
        (.quotient pad park (.emit (.unit (PublicQuotientUnit.unitSaved R l i fs b) ⟨[],[]⟩)))
        out (t+restartReserveCost extra+
          (PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired+1)) ∧
      init.c=1 ∧ init.w=F) := by
  dsimp only
  let R := rootPorts O (bank (fs++[1]))
  have hout : R.normalized=bank (fs++[1]) := rfl
  cases phys with
  | divisor l i oldGs b hgs hb =>
    let G := ofDense ((oldGs.map (· * b⁻¹))++[1])
    have A : G = normalize (ofDense (oldGs++[b])) := by
      simpa only [G,List.map_append,List.map_cons,List.map_nil,mul_inv_cancel₀ hb] using
        PublicEuclidMonic.normalized_dense oldGs b hb
    have B := PublicSquarefreeDivision.initializer_inputs (ofDense (fs++[1])) G
      (PublicSquarefreeDivision.monic_dense fs) (A.trans gcd)
    have dvd : G ∣ ofDense (fs++[1]) :=
      (modByMonic_eq_zero_iff_dvd (PublicSquarefreeDivision.monic_dense _)).mp B.2.2.1
    obtain ⟨ev,q,cs,j,hj,J,K,_,value,_,_⟩ :=
      PublicQuotientFresh.from_euclid_divisor_bounded R l i fs oldGs b hgs hb e auth power hout dvd
    have S := restart_from_stop live pad _ _ extra rfl H ⟨j,hj,J⟩
    exact Or.inl ⟨_,cs,q,ev,by simpa only [List.length_map] using S,hout,K,
      by simpa using hgs,B.1.symm,value.trans B.2.1.symm⟩
  | unit l i oldG b a ha =>
    have A : (1 : (ZMod p)[X]) = normalize (EuclideanDomain.gcd
        (ofDense (fs++[1])) (ofDense (fs++[1])).derivative) :=
      (normalize_eq_one.mpr ((isUnit_iff_ne_zero.mpr ha).map Polynomial.C)).symm.trans gcd
    have B := PublicSquarefreeDivision.initializer_inputs (ofDense (fs++[1])) 1
      (PublicSquarefreeDivision.monic_dense fs) A
    have E := PublicQuotientUnit.from_owned_unit_bounded R l i fs oldG b a hout
    have Q : ChargedSegment PublicQuotientLoop.tick (PublicQuotientUnit.unitInlet R l i fs b)
        (.emit (.unit (PublicQuotientUnit.unitSaved R l i fs b) ⟨[],[]⟩)) [] 1 :=
      ⟨1,by decide,rfl⟩
    have S := restart_from_stop live pad _ _ extra rfl H (E.join Q)
    exact Or.inr ⟨l,i,b,by simpa only [List.append_nil,Nat.add_assoc] using S,
      B.1,B.2.1.trans (divByMonic_one _)⟩


/-- After the actual settled positive contracted branch, recycle exactly the
old extra lane for the initializer. This receipt owns the new emitted word,
not a new inner-layer reserve. The old prefix and original stay parked. -/
theorem raw_settled_initializer {p : ℕ} [Fact p.Prime] (live : Lanes)
    (modulus raw : List Bool) (left right : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (old : PublicSerialThirdContinue.Carry k) (O : Ports) (fs : List (ZMod p))
    (stop : PublicEuclidChain.Stop) (P : (ZMod p)[X]) (e : List Bool)
    (auth : O.fixed.spentExponent=⟨e.reverse,[]⟩) (power : ResultReissue.exponentFold e 0=p-2)
    (phys : PublicEuclidChain.Physical O.word O.fixed O.original (bank (fs++[1])) stop P)
    (gcd : normalize P = normalize (EuclideanDomain.gcd (ofDense (fs++[1])) (ofDense (fs++[1])).derivative))
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (rawSettleTick (C := C) live)
      (.inl (.inl (rawOrdinaryStart modulus raw left right work)))
      (.inr ((old.m.pad,old.extra),.chain
        (⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩,
          (residualKeep old.v).original,(residualKeep old.v).block) (.done stop))) out t) :
    let park : Park k := (⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩,
      (residualKeep old.v).original,(residualKeep old.v).block)
    let R := rootPorts O (bank (fs++[1]))
    let F := ofDense (fs++[1])
    let init := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    let start := RestartInitializer.prior (.inl (.inl (rawOrdinaryStart (C := C) modulus raw left right work)))
    (∃ (gs cs : List (ZMod p)) (q : PublicQuotientComplete.Terminal p) (ev : List Bool),
      ChargedSegment (restartInitializerTick live) start
        (.quotient old.m.pad park (.emit (.ready (PublicQuotientComplete.saved R gs q) (bank cs))))
        (out++ev) (t+restartReserveCost old.extra+
          PublicQuotientFresh.divisorToEmitBudget p (fs.length+1) (gs.length+1) e) ∧
      (PublicQuotientComplete.saved R gs q).row.output=bank (fs++[1]) ∧
      CanonicalDense cs ∧ gs≠[] ∧ ofDense (gs++[1])=init.c ∧ ofDense cs=init.w) ∨
    (∃ (l : Layout) (i : ℕ) (b : WordHead),
      let retired := match stop with | .unit _ g _ _ _ => g.rest.length | _ => 0
      ChargedSegment (restartInitializerTick live) start
        (.quotient old.m.pad park (.emit (.unit (PublicQuotientUnit.unitSaved R l i fs b) ⟨[],[]⟩)))
        out (t+restartReserveCost old.extra+
          (PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired+1)) ∧
      init.c=1 ∧ init.w=F) := by
  exact settled_initializer live old.m.pad old.extra
    (⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩,(residualKeep old.v).original,(residualKeep old.v).block)
    O fs stop P e auth power phys gcd out t H

/-- The nonzero constant derivative goes to the actual absorbed Cross
singleton. It neither enters the positive Euclidean lane nor creates an
initializer reply. -/
theorem singleton_at_stride {p : ℕ} [Fact p.Prime] (live : Lanes)
    (pad : Bool) (extra : PackedHead) (v : SerialPark k) (h : PublicSerialResidual.ResidualKeep)
    (r : Row) (root : PackedHead) (O : Ports) (l : Layout) (i : ℕ)
    (old ps : List (ZMod p)) (hist : List Bool)
    (row : r=restartRow (bankRow (p := p) O l i) (bank old))
    (rootEq : root=bank ps) (auth : O.fixed.spentExponent=⟨hist,[]⟩)
    (nonzero : (ofDense ps).derivative≠0) (constant : (ofDense ps).derivative.natDegree=0) :
    let s : PublicSerialResidual.ResidualState C k :=
      .stride v.wire v.flag v.d v.w v.z h (.done r root)
    ∃ (l' : Layout) (i' : ℕ) (b : ZMod p) (cross : ℕ),
      IsUnit (ofDense ps).derivative ∧
      ChargedSegment (restartInitializerTick live) (.prior (.inl (.inl (.stride pad extra s))))
        (.prior (.inl (.inr ((pad,extra),
          .singleton v (restartRow (bankRow (p := p) O l' i') (bank ps)) (bank [b]) h))))
        [] (1+cross) := by
  dsimp only
  have reg : (!PublicHigherDerivativeGuard.derivativeSeen p 0 (ps.map ZMod.val))=false := by
    cases E : PublicHigherDerivativeGuard.derivativeSeen p 0 (ps.map ZMod.val) with
    | true => rfl
    | false => exact (nonzero ((PublicHigherDerivativeGuard.derivative_zero ps).1 E)).elim
  obtain ⟨gs,b,finish,cross,hb,D,Run,shape,_⟩ := regular_cross_at_stride (C := C) live
    pad extra v h r root O l i old ps hist row rootEq auth reg
  have dg := PublicFactorInputCodec.ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept gs b hb)
  have gslen : gs.length=0 := by
    rw [← D,dg] at constant
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel] using constant
  have empty := List.length_eq_zero_iff.mp gslen
  rcases shape with ⟨_,u,l',i',fin⟩ | ⟨ne,_⟩
  · subst finish
    have same : ofDense [b]=Polynomial.C b := by
      ext j
      cases j <;> simp [ofDense,coeff_C]
    rw [empty,List.nil_append,same] at D
    exact ⟨l',i',b,cross,D ▸ u,before_restart_initializer live (through_cross_ready live Run)⟩
  · exact (ne empty).elim

/-- The issued packed read fixes the actual top entry of the contracted
word. Monicity of the old residual does not licence a new serialization. -/
theorem contracted_monic_packet {p : ℕ} [Fact p.Prime] (S : (ZMod p)[X])
    (ys : List (ZMod p)) (hm : S.Monic)
    (read : readPadded (bank ys).rest=some (ys.length-1,ofDense ys)) (raised : S=ofDense ys^p) :
    ys=ys.dropLast++[1] ∧ ofDense ys=Polynomial.contract p S := by
  let f := ofDense ys
  have hp : p.Prime := Fact.out
  have E : Polynomial.expand (ZMod p) p f=S := by
    rw [raised]
    simpa only [ZMod.frobenius_zmod,Polynomial.map_id] using Polynomial.map_frobenius_expand p f
  have M : f.Monic := (Polynomial.monic_expand_iff hp.pos).1 (E.symm ▸ hm)
  have D : f.natDegree=ys.length-1 := PublicFactorInputCodec.readPadded_degree read
  have N : ys≠[] := by
    intro W
    apply M.ne_zero
    dsimp [f]
    rw [W]
    ext i
    rfl
  have top : ys.getLast N=1 := by
    change ys[f.natDegree]?.getD 0=1 at M
    have I : ys.length-1<ys.length := by cases ys <;> simp_all
    rw [D,List.getElem?_eq_getElem I,Option.getD_some,← List.getLast_eq_getElem N] at M
    exact M
  refine ⟨by simpa only [top] using (List.dropLast_append_getLast N).symm,?_⟩
  rw [← E,Polynomial.contract_expand p hp.ne_zero]

/-- The received regular root feeds the existing quotient initializer
on the same reparked row and global fence, whether the next gcd is a
unit or a divisor. The blank count is the actual returned lane. -/
theorem initializer_at_regular_stride {p : ℕ} [Fact p.Prime] (live : Lanes)
    (pad : Bool) (extra : PackedHead) (v : SerialPark k) (h : PublicSerialResidual.ResidualKeep)
    (r : Row) (root : PackedHead) (O : Ports) (l : Layout) (i : ℕ)
    (old ys : List (ZMod p)) (e : List Bool)
    (row : r=restartRow (bankRow (p := p) O l i) (bank old))
    (rootEq : root=bank ys) (auth : O.fixed.spentExponent=⟨e.reverse,[]⟩)
    (power : ResultReissue.exponentFold e 0=p-2)
    (blank : h.count=⟨[],[]⟩) (positive : 0 < (ofDense ys).derivative.natDegree)
    (S : (ZMod p)[X]) (hm : S.Monic)
    (read : readPadded (bank ys).rest=some (ys.length-1,ofDense ys)) (raised : S=ofDense ys^p) :
    let fs := ys.dropLast
    let R := rootPorts O (bank (fs++[1]))
    let F := ofDense (fs++[1])
    let init := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    let park : Park k := (v,h.original,h.block)
    let s : PublicSerialResidual.ResidualState C k := .stride v.wire v.flag v.d v.w v.z h (.done r root)
    let start : RestartInitializer C k live := .prior (.inl (.inl (.stride pad extra s)))
    ys=fs++[1] ∧ F=Polynomial.contract p S ∧
    ∃ (stop : PublicEuclidChain.Stop) (cross settle : ℕ),
      (∃ core : ℕ, settle=core+reclaimBudget (hold h) ∧ core≤settleCoreCap p ys.length) ∧
      cross=PublicSerialResidualCross.regularPositiveCrossCost p h.w h.b old.length ys.length
        (ofDense ys).derivative.natDegree ∧
      ((∃ (gs cs : List (ZMod p)) (q : PublicQuotientComplete.Terminal p) (ev : List Bool),
        ChargedSegment (restartInitializerTick live) start
          (.quotient pad park (.emit (.ready (PublicQuotientComplete.saved R gs q) (bank cs))))
          ev (((1+cross)+settle)+restartReserveCost extra+
            PublicQuotientFresh.divisorToEmitBudget p (fs.length+1) (gs.length+1) e) ∧
        (PublicQuotientComplete.saved R gs q).row.output=bank (fs++[1]) ∧
        CanonicalDense cs ∧ gs≠[] ∧ ofDense (gs++[1])=init.c ∧ ofDense cs=init.w) ∨
      (∃ (l' : Layout) (i' : ℕ) (b : WordHead),
        let retired := match stop with | .unit _ g _ _ _ => g.rest.length | _ => 0
        ChargedSegment (restartInitializerTick live) start
          (.quotient pad park (.emit (.unit (PublicQuotientUnit.unitSaved R l' i' fs b) ⟨[],[]⟩))) []
          (((1+cross)+settle)+restartReserveCost extra+
            (PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired+1)) ∧
        init.c=1 ∧ init.w=F)) := by
  intro fs R F init park s start
  obtain ⟨split,hroot⟩ := contracted_monic_packet S ys hm read raised
  obtain ⟨stop,P,cross,settle,H,physical,gcd,bill,crossExact⟩ := regular_settled_at_stride live pad extra v h r root O l i
    old ys e.reverse row rootEq auth blank positive
  have E : ys=fs++[1] := split
  rw [E] at physical gcd
  refine ⟨E,?_,stop,cross,settle,bill,crossExact,?_⟩
  · rw [← show ofDense ys=F by rw [E]]
    exact hroot
  · simpa only [List.nil_append] using
      settled_initializer (C := C) live pad extra park O fs stop P e auth power physical gcd [] _ H

/-- On the positive-degree contracted derivative branch, continue the same
raw ordinary residual through its settled initializer. Source monicity and
the exponent, packet and old output prefix all come from that one raw run. -/
theorem serial_raw_contracted_initializer {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank)
    (contractedPositive : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      0 < (Polynomial.contract p sem.residual).derivative.natDegree) :
    let modulus := canonicalBits (rawWidth p+1) p
    let raw := PublicQuotientRaw.raw pre lead
    let pre' := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let start := RestartInitializer.prior (.inl (.inl (rawOrdinaryStart (C := C) modulus raw a b work)))
    ∃ (e : List Bool) (r₀ : Row) (old : PublicSerialThirdContinue.Carry k)
      (cs fs : List (ZMod p)) (stop : PublicEuclidChain.Stop) (events : List Bool) (settled : ℕ),
      let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
      let R := rootPorts O (bank (fs++[1]))
      let park : Park k := (⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩,
        (residualKeep old.v).original,(residualKeep old.v).block)
      let F := ofDense (fs++[1])
      let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧
      old.v.block=⟨[],sem.emitted.flatMap factorFrame⟩ ∧ old.v.keep.nextC=bank (cs++[1]) ∧
      PublicSerialThirdContinue.RetiredPair old.m ∧ PublicHigherCutoffScale.RetainedScaleWithin C old.m.z (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) ∧
      denseCoefficientStride p (cs++[1])=fs++[1] ∧ F=Polynomial.contract p sem.residual ∧
      (let h := hold (residualKeep old.v)
       ReclaimIncluded h settled ∧ reclaimBudget h ≤
         1+(2*((pre.length+1)*(PublicEuclidChain.mountedWidth p+1))+3)+
           reclaimClock h.tags.past h.tags.rest ∧ PublicEuclidChain.UnitCapFits p old.v.keep.b) ∧
      ((∃ (gs ws : List (ZMod p)) (q : PublicQuotientComplete.Terminal p) (ev : List Bool),
        ChargedSegment (restartInitializerTick live) start
          (.quotient old.m.pad park (.emit (.ready (PublicQuotientComplete.saved R gs q) (bank ws))))
          (events++ev) (settled+restartReserveCost old.extra+
            PublicQuotientFresh.divisorToEmitBudget p (fs.length+1) (gs.length+1) e) ∧
        (PublicQuotientComplete.saved R gs q).row.output=bank (fs++[1]) ∧
        CanonicalDense ws ∧ gs≠[] ∧ ofDense (gs++[1])=next.c ∧ ofDense ws=next.w) ∨
      (∃ (l : Layout) (i : ℕ) (b : WordHead),
        let retired := match stop with | .unit _ g _ _ _ => g.rest.length | _ => 0
        ChargedSegment (restartInitializerTick live) start
          (.quotient old.m.pad park (.emit (.unit (PublicQuotientUnit.unitSaved R l i fs b) ⟨[],[]⟩)))
          events (settled+restartReserveCost old.extra+
            (PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired+1)) ∧
        next.c=1 ∧ next.w=F)) := by
  intro modulus raw pre' init sem start
  change 0<(Polynomial.contract p sem.residual).derivative.natDegree at contractedPositive
  have nontrivial : sem.residual≠1 := by
    intro E
    rw [E,← Polynomial.C_1,Polynomial.contract_C,Polynomial.derivative_C,Polynomial.natDegree_zero]
      at contractedPositive
    exact (Nat.lt_irrefl 0) contractedPositive
  obtain ⟨e,r₀,_,old,cs,l,j,events,_,origin,_,scale,row,block,_,unit,Cs,_,words,pairWord,spare,_,_,H,J,_,parsed,raised,_⟩ :=
    PublicSerialThirdContinue.serial_raw_positive_residual_stride (C := C) live hC pre lead h hl
      positive a b work X Y B hWork hCap hBank nontrivial
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let ys := denseCoefficientStride p (cs++[1])
  let fs := ys.dropLast
  have auth : O.fixed.spentExponent=⟨e.reverse,[]⟩ := rfl
  have power : ResultReissue.exponentFold e 0=p-2 := by
    obtain ⟨_,_,_,_,folded,_,_⟩ := origin
    exact folded
  obtain ⟨word,root⟩ := contracted_monic_packet sem.residual ys sem.residual_monic parsed raised
  have main : 0<(ofDense ys).derivative.natDegree := by rw [root]; exact contractedPositive
  obtain ⟨stop,P,cross,settle,run,physical,gcd,bill⟩ := raw_stride_regular_settled (C := C) live modulus raw a b work
    old O l j cs ys e.reverse row Cs auth unit words main events _ _ H J
  have split : ys=fs++[1] := word
  rw [split] at physical gcd
  have emitted := raw_settled_initializer (C := C) live modulus raw a b work old O fs stop P e auth power
    physical gcd events _ run
  have cap := reclaimBudget_spare_le (hold (residualKeep old.v)) spare.1
  obtain ⟨core,bill⟩ := bill
  have included : ∀ t u : ℕ, ReclaimIncluded (hold (residualKeep old.v)) (t+u+(1+cross)+settle) := by
    intro t u
    exact ⟨t+u+(1+cross)+core,by simp only [bill,Nat.add_assoc]⟩
  exact ⟨e,r₀,old,cs,fs,stop,events,_,origin,block,Cs,pairWord,scale,split,by rw [← split,root],
    ⟨included _ _,cap,spare.2⟩,emitted⟩


/-- The contracted unit path loans its root, modulus, guide, count
and earlier output to the scaled writer. These are the other actual
heads; none is lent to it a second time. -/
structure ContractedPrimeHold (k : ℕ) where
  park : SerialPark k
  original : PackedHead
  row : PublicSerialIngress.PureOnceBlockRowHold
  contracted : PackedHead
  gcd : PackedHead
  inverse : WordHead
  quotient : PackedHead
  spare : PackedHead

private def contractedPrimeHold (v : SerialPark k) (original : PackedHead)
    (r : PublicQuotientTerminal.Saved) (q : PackedHead) : ContractedPrimeHold k :=
  ⟨v,original,⟨r.row.frame.roles,r.row.frame.tapes,r.row.frame.multiplier,r.row.frame.here,
    r.row.master,r.row.input,r.row.fixed⟩,r.row.output,r.g,r.b,q,r.work.target⟩

/-- On the nonunit arm the outer original moves into the inner row
and the contracted word goes to the wipe. The unit arm uses the
earlier output head directly, without writing an unscaled block. -/
inductive ContractedFirst (C k : ℕ) (live : Lanes) where
  | prior (s : RestartInitializer C k live)
  | wipe (pad : Bool) (v : SerialPark k) (earlier : PackedHead)
      (s : PublicQuotientTerminal.State) (w : PublicRemainderSettle.Wipe PackedCell)
  | layer (pad : Bool) (earlier : PackedHead) (s : PublicSerialIngress.FirstBlockState C k)
  | primeSeek (pad : Bool) (h : ContractedPrimeHold k) (root : PackedHead)
      (modulus : WordHead) (guide : List Cell) (bank : PublicRemainderSecond.Workspace)
  | primeBlock (pad : Bool) (h : ContractedPrimeHold k)
      (s : PublicSquarefreeBlockCodec.MountedPrimeBlock.State)

private def moveOriginal (r : PublicQuotientTerminal.Saved) (original : PackedHead) :
    PublicQuotientTerminal.Saved := {r with row := restartRow r.row original}

private def contractedFirstInlet {live : Lanes} :
    RestartInitializer C k live → Option (ContractedFirst C k live)
  | .quotient pad (v,original,earlier) (.emit (.ready r q)) =>
    some (.wipe pad v earlier (.ready (moveOriginal r original) q) ⟨.seek,r.row.output.past,r.row.output.rest⟩)
  | .quotient pad (v,original,earlier) (.emit (.unit r q)) =>
    some (.primeSeek pad (contractedPrimeHold v original r q)
      r.x r.row.frame.modulus r.row.frame.left ⟨earlier,r.work.divisor,r.work.coefficient⟩)
  | _ => none

private def issuedSquarefree (v : SerialPark k) (s : PublicQuotientTerminal.State) :
    PublicSerialIngress.SquarefreeState C k := .quotient v.wire v.flag v.d v.w v.z (.emit s)

def contractedFirstTick (live : Lanes) :
    ContractedFirst C k live → ContractedFirst C k live × List Bool
  | .prior s => match contractedFirstInlet s with
    | some q => (q,[])
    | none => let q := restartInitializerTick live s; (.prior q.1,q.2)
  | .wipe pad v earlier s w => match w.mode with
    | .done => (.layer pad earlier (.prior (issuedSquarefree v s) ⟨w.past,w.rest⟩),[])
    | _ => let q := PublicRemainderSettle.wipeTick w; (.wipe pad v earlier s q.1,q.2)
  | .layer pad earlier s =>
    let q := PublicSerialIngress.serialFirstBlockTick live s
    (.layer pad earlier q.1,q.2)
  | .primeSeek pad h root modulus guide bank =>
    match bank.target.rest with
    | c::cs => (.primeSeek pad h root modulus guide
        {bank with target := ⟨c::bank.target.past,cs⟩},[])
    | [] => (.primeBlock pad h (.start root modulus guide bank),[])
  | .primeBlock pad h s =>
    let q := PublicSquarefreeBlockCodec.MountedPrimeBlock.tick s
    (.primeBlock pad h q.1,q.2)

def contractedReparkCost (r : PackedHead) : ℕ := 1+(extraClearCost r+1)

private theorem through_contracted_wipe (live : Lanes) (pad : Bool) (v : SerialPark k) (earlier : PackedHead)
    (s : PublicQuotientTerminal.State) (r : PackedHead) :
    ChargedSegment (contractedFirstTick (C := C) live)
      (.wipe pad v earlier s ⟨.seek,r.past,r.rest⟩)
      (.layer pad earlier (.prior (issuedSquarefree v s) ⟨[],[]⟩)) [] (extraClearCost r+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick wiped
    (ContractedFirst.wipe (C := C) (live := live) pad v earlier s)
    (fun w => ContractedFirst.layer pad earlier (.prior (issuedSquarefree v s) ⟨w.past,w.rest⟩))
    ?_ ?_ ?_ _ ⟨.seek,r.past,r.rest⟩ ⟨.done,[],[]⟩ []
    (PublicRemainderSettle.wipe_from_split r.past r.rest) rfl
  all_goals
    rintro ⟨m,ps,rs⟩ E
    cases m <;> first | rfl | cases E

private theorem on_contracted_first (live : Lanes) (pad : Bool) (earlier : PackedHead)
    (s : PublicSerialIngress.FirstBlockState C k) (n : ℕ) :
    execute (contractedFirstTick live) n (.layer pad earlier s) =
      let q := execute (PublicSerialIngress.serialFirstBlockTick live) n s
      (.layer pad earlier q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,contractedFirstTick,ih]

private theorem contracted_first_prefix (live : Lanes) {start : RestartInitializer C k live}
    (pad : Bool) (park : Park k) (before : PublicQuotientTerminal.State)
    {out : List Bool} {t : ℕ}
    (H : ChargedSegment (restartInitializerTick live) start (.quotient pad park (.emit before)) out t) :
    ChargedSegment (contractedFirstTick live) (.prior start)
      (.prior (.quotient pad park (.emit before))) out t := by
  have idle (s : RestartInitializer C k live) (E : (contractedFirstInlet s).isSome=true) :
      restartInitializerTick live s=(s,[]) := by
    cases s with
    | quotient pad park q =>
      cases q with
      | run a => cases E
      | emit a => cases a <;> first | rfl | cases E
    | _ => cases E
  have go (s : RestartInitializer C k live) (E : (contractedFirstInlet s).isSome=false) :
      contractedFirstTick live (.prior s) =
        (.prior (restartInitializerTick live s).1,(restartInitializerTick live s).2) := by
    cases R : contractedFirstInlet s with
    | none => simp only [contractedFirstTick,R]
    | some => simp [R] at E
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨n,hn,N⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (contractedFirstInlet s).isSome) (restartInitializerTick live) (contractedFirstTick live)
    ContractedFirst.prior idle go j _ _ out J
  exact ⟨n,hn.trans hj,N⟩

private theorem contracted_first_from_emit (live : Lanes) {start : RestartInitializer C k live}
    (pad : Bool) (park : Park k) (before after : PublicQuotientTerminal.State) (r : PackedHead)
    (ready : contractedFirstInlet (.quotient pad park (.emit before)) =
      some (ContractedFirst.wipe (C := C) (live := live) pad park.1 park.2.2 after ⟨.seek,r.past,r.rest⟩))
    {out ev : List Bool} {t cap : ℕ} {z : PublicSerialIngress.FirstBlockState C k}
    (H : ChargedSegment (restartInitializerTick live) start (.quotient pad park (.emit before)) out t)
    (Q : ChargedSegment (PublicSerialIngress.serialFirstBlockTick live)
      (.prior (issuedSquarefree park.1 after) ⟨[],[]⟩) z ev cap) :
    ChargedSegment (contractedFirstTick live) (.prior start) (.layer pad park.2.2 z)
      (out++ev) (t+contractedReparkCost r+cap) := by
  have front := contracted_first_prefix live pad park before H
  have gate : ChargedSegment (contractedFirstTick (C := C) live)
      (.prior (.quotient pad park (.emit before)))
      (.wipe pad park.1 park.2.2 after ⟨.seek,r.past,r.rest⟩) [] 1 := by
    refine ⟨1,by decide,?_⟩
    simp [execute,contractedFirstTick,ready]
  obtain ⟨k,hk,K⟩ := Q
  have tail : ChargedSegment (contractedFirstTick live)
      (.layer pad park.2.2 (.prior (issuedSquarefree park.1 after) ⟨[],[]⟩)) (.layer pad park.2.2 z) ev cap :=
    ⟨k,hk,by rw [on_contracted_first,K]⟩
  simpa only [contractedReparkCost,List.append_nil,Nat.add_assoc] using
    ((front.join gate).join (through_contracted_wipe live pad park.1 park.2.2 after r)).join tail

private theorem contracted_prime_seek (live : Lanes) (pad : Bool) (h : ContractedPrimeHold k)
    (root : PackedHead) (modulus : WordHead) (guide : List Cell) (tags : PackedHead)
    (count : WordHead) (before past : List PackedCell) :
    execute (contractedFirstTick (C := C) live) (before.length+1)
      (.primeSeek pad h root modulus guide ⟨⟨past,before⟩,tags,count⟩) =
      (.primeBlock pad h (.start root modulus guide ⟨⟨before.reverse++past,[]⟩,tags,count⟩),[]) := by
  induction before generalizing past with
  | nil => rfl
  | cons c cs ih =>
    have step : contractedFirstTick (C := C) live
        (.primeSeek pad h root modulus guide ⟨⟨past,c::cs⟩,tags,count⟩) =
        (.primeSeek pad h root modulus guide ⟨⟨c::past,cs⟩,tags,count⟩,[]) := rfl
    rw [List.length_cons,execute.eq_2]
    simp only [step,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem contracted_prime_execute (live : Lanes) (pad : Bool) (h : ContractedPrimeHold k)
    (s : PublicSquarefreeBlockCodec.MountedPrimeBlock.State) (n : ℕ) :
    execute (contractedFirstTick (C := C) live) n (.primeBlock pad h s) =
      let q := execute PublicSquarefreeBlockCodec.MountedPrimeBlock.tick n s
      (.primeBlock pad h q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,contractedFirstTick,ih]

private theorem contracted_prime_from_emit (live : Lanes) {start : RestartInitializer C k live}
    (pad : Bool) (v : SerialPark k) (original earlier : PackedHead)
    (r : PublicQuotientTerminal.Saved) (q : PackedHead)
    {out : List Bool} {t budget : ℕ} {stop : PublicSquarefreeBlockCodec.MountedPrimeBlock.State}
    (H : ChargedSegment (restartInitializerTick live) start
      (.quotient pad (v,original,earlier) (.emit (.unit r q))) out t)
    (Q : ChargedSegment PublicSquarefreeBlockCodec.MountedPrimeBlock.tick
      (.start r.x r.row.frame.modulus r.row.frame.left
        ⟨⟨earlier.rest.reverse++earlier.past,[]⟩,r.work.divisor,r.work.coefficient⟩) stop [] budget) :
    ChargedSegment (contractedFirstTick live) (.prior start)
      (.primeBlock pad (contractedPrimeHold v original r q) stop) out
      (t+(1+(earlier.rest.length+1)+budget)) := by
  let h := contractedPrimeHold v original r q
  let after := PublicSquarefreeBlockCodec.MountedPrimeBlock.State.start
    r.x r.row.frame.modulus r.row.frame.left
    ⟨⟨earlier.rest.reverse++earlier.past,[]⟩,r.work.divisor,r.work.coefficient⟩
  have front := contracted_first_prefix live pad (v,original,earlier) (.unit r q) H
  have gate : ChargedSegment (contractedFirstTick (C := C) live)
      (.prior (.quotient pad (v,original,earlier) (.emit (.unit r q))))
      (.primeSeek pad h r.x r.row.frame.modulus r.row.frame.left
        ⟨earlier,r.work.divisor,r.work.coefficient⟩) [] 1 := ⟨1,by decide,rfl⟩
  have seek : ChargedSegment (contractedFirstTick (C := C) live)
      (.primeSeek pad h r.x r.row.frame.modulus r.row.frame.left
        ⟨earlier,r.work.divisor,r.work.coefficient⟩)
      (.primeBlock pad h after) [] (earlier.rest.length+1) :=
    ⟨_,Nat.le_refl _,contracted_prime_seek live pad h r.x r.row.frame.modulus r.row.frame.left
      r.work.divisor r.work.coefficient earlier.rest earlier.past⟩
  obtain ⟨j,hj,J⟩ := Q
  have write : ChargedSegment (contractedFirstTick (C := C) live) (.primeBlock pad h after)
      (.primeBlock pad h stop) [] budget := ⟨j,hj,by rw [contracted_prime_execute,J]⟩
  simpa only [List.append_nil,Nat.add_assoc] using front.join ((gate.join seek).join write)

set_option maxHeartbeats 450000 in
/-- The regular contracted pass consumes its actual initializer emission.
The nonunit arm enters the ordinary inner controller. The unit arm
appends the canonical tag-p block to the old output, without writing
an internal tag-one block or rewinding the final result. -/
theorem serial_raw_contracted_first_admission {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank)
    (contractedPositive : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      0 < (Polynomial.contract p sem.residual).derivative.natDegree) :
    let modulus := canonicalBits (rawWidth p+1) p
    let raw := PublicQuotientRaw.raw pre lead
    let pre' := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let start := ContractedFirst.prior
      (.prior (.inl (.inl (rawOrdinaryStart (C := C) modulus raw a b work))))
    ∃ (e : List Bool) (r₀ : Row) (old : PublicSerialThirdContinue.Carry k)
      (cs fs : List (ZMod p)) (stop : PublicEuclidChain.Stop) (events : List Bool) (settled : ℕ),
      let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
      let R := rootPorts O (bank (fs++[1]))
      let kept := rootPorts O (residualKeep old.v).original
      let earlier := (residualKeep old.v).block
      let m := old.m
      let F := ofDense (fs++[1])
      let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
      let base := settled+restartReserveCost old.extra
      let wipe := contractedReparkCost (bank (fs++[1]))
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧
      earlier=⟨[],sem.emitted.flatMap factorFrame⟩ ∧
      denseCoefficientStride p (cs++[1])=fs++[1] ∧ F=Polynomial.contract p sem.residual ∧
      ((∃ (ws gs : List (ZMod p)) (q : PublicQuotientComplete.Terminal p) (ev : List Bool)
        (j : PublicSquarefreeGcd.InnerAdmission p
          (PublicSquarefreeGcd.start (PublicQuotientComplete.saved kept gs q) (bank (ws++[1])) ⟨[],[]⟩)
          (ofDense (ws++[1])) (ofDense (gs++[1]))),
        j.ports=kept ∧ j.ws=ws ∧ j.cs=gs ∧ ws≠[] ∧ gs≠[] ∧
        ofDense (gs++[1])=next.c ∧ ofDense (ws++[1])=next.w ∧
        j.cost=PublicSquarefreeGcd.mountedAdmissionCost p (paddedCoefficients (ws++[1])).length
          (paddedCoefficients (gs++[1])).length ∧
        ChargedSegment (contractedFirstTick live) start (.layer m.pad earlier
          (.inner m.wire m.flag m.d m.w m.z (.run (.prior j.chain) ⟨bank (j.ws++[1]),bank (j.cs++[1])⟩)))
          ((events++ev)++j.events) (base+
            PublicQuotientFresh.divisorToEmitBudget p (fs.length+1) (gs.length+1) e+wipe+(1+j.cost))) ∨
      (∃ (l : Layout) (i : ℕ) (b : WordHead),
        let r := PublicQuotientUnit.unitSaved R l i fs b
        let v : SerialPark k := ⟨m.wire,m.flag,m.d,m.w,m.z⟩
        let retired := match stop with | .unit _ g _ _ _ => g.rest.length | _ => 0
        let pay := PublicQuotientUnit.ownedUnitCost p (paddedCoefficients (fs++[1])).length retired
        next.c=1 ∧ next.w=F ∧
        ChargedSegment (contractedFirstTick live) start
          (.primeBlock m.pad (contractedPrimeHold v (residualKeep old.v).original r ⟨[],[]⟩)
            (.write (decide (p=2)) r.row.frame.modulus r.row.frame.left
              ⟨.done,r.x,r.work.divisor,r.work.coefficient,
                ⟨(factorFrame (F,p)).reverse++earlier.rest.reverse,[]⟩⟩)) events
          (base+(pay+1)+(1+(earlier.rest.length+1)+PublicSerialIngress.pureOnceBlockCost (fs++[1]))))) := by
  intro modulus raw pre' init sem start
  change 0<(Polynomial.contract p sem.residual).derivative.natDegree at contractedPositive
  obtain ⟨e,r₀,old,cs,fs,stop,events,settled,origin,earlier_eq,_,_,_,word,root,_,emitted⟩ :=
    serial_raw_contracted_initializer live hC pre lead h hl positive a b work X Y B hWork hCap hBank
      contractedPositive
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let R := rootPorts O (bank (fs++[1]))
  let kept := rootPorts O (residualKeep old.v).original
  let m := old.m
  let v : SerialPark k := ⟨m.wire,m.flag,m.d,m.w,m.z⟩
  let F := ofDense (fs++[1])
  let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
  have dpos : 0<F.derivative.natDegree := by
    rw [show F=Polynomial.contract p sem.residual from root]
    exact contractedPositive
  have d0 : F.derivative≠0 := by intro E; simp [E] at dpos
  have Fpos : F.natDegree≠0 := by
    intro E
    exact d0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero E,Polynomial.derivative_C])
  refine ⟨e,r₀,old,cs,fs,stop,events,settled,origin,earlier_eq,word,root,?_⟩
  rcases emitted with ⟨gs,qs,q,ev,H,_,can,gp,G,W⟩ | ⟨l,i,b,H,G,W⟩
  · have auth : PublicEuclidMonic.Spent p kept.fixed := by
      obtain ⟨_,_,_,_,power,len,_⟩ := origin
      exact ⟨e,rfl,len,power⟩
    obtain ⟨ws,rows⟩ := PublicSquarefreeGcd.leading_one_words qs (W.symm ▸ next.w_monic)
      (ofDense_degree qs can)
    rw [rows] at H W
    have wp : ws≠[] := by
      intro E
      have Wone : next.w=1 := by
        rw [E,List.nil_append] at W
        rw [← W]
        ext n
        cases n <;> simp [ofDense,coeff_one]
      have cF : next.c=F := by simpa only [Wone,one_mul] using next.reconstruct
      have dvd : next.c ∣ F.derivative := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
      rw [cF] at dvd
      exact (not_lt.mpr (Polynomial.natDegree_le_of_dvd dvd d0)) (Polynomial.natDegree_derivative_lt Fpos)
    let s : PublicSerialIngress.SquarefreeState C k :=
      issuedSquarefree v (.ready (PublicQuotientComplete.saved kept gs q) (bank (ws++[1])))
    have S : ChargedSegment (PublicSerialIngress.serialSquarefreeTick live) s s [] 0 := ⟨0,by decide,rfl⟩
    obtain ⟨j,jO,jW,jC,_,cost,J⟩ := PublicSerialIngress.serial_nonunit_inner_admit live s m.wire m.flag m.d m.w m.z
      kept q ws gs wp gp auth [] 0 S
    have E := contracted_first_from_emit live m.pad _ _ _ (bank (fs++[1])) rfl H J
    exact Or.inl ⟨ws,gs,q,ev,j,jO,jW,jC,wp,gp,G,W,cost,
      by simpa only [Nat.zero_add,List.nil_append,jW,jC] using E⟩
  · let r := PublicQuotientUnit.unitSaved R l i fs b
    let earlier := (residualKeep old.v).block
    let n := PublicNonmonicPowerIngress.mountedWidth p
    have left : earlier.past=[] := congrArg PackedHead.past earlier_eq
    have can := PublicHigherDerivativeTrim.canonical_kept fs (1 : ZMod p) one_ne_zero
    have src : r.x=bank (fs++[1]) := rfl
    have mu : r.row.frame.modulus=⟨[],canonicalBits n p⟩ :=
      PublicNonmonicNormalizedLower.liveModulus l n p i []
    have guide : r.row.frame.left=[.start] := rfl
    have count : r.work.coefficient=⟨[],[]⟩ := rfl
    have D := PublicSquarefreeBlockCodec.MountedPrimeBlock.mounted (fs++[1]) can
      r.work.divisor earlier.rest.reverse
    have Q : ChargedSegment PublicSquarefreeBlockCodec.MountedPrimeBlock.tick
        (.start r.x r.row.frame.modulus r.row.frame.left
          ⟨⟨earlier.rest.reverse++earlier.past,[]⟩,r.work.divisor,r.work.coefficient⟩)
        (.write (decide (p=2)) r.row.frame.modulus r.row.frame.left
          ⟨.done,r.x,r.work.divisor,r.work.coefficient,
            ⟨(factorFrame (F,p)).reverse++earlier.rest.reverse,[]⟩⟩) []
        (PublicSerialIngress.pureOnceBlockCost (fs++[1])) := by
      simpa only [src,mu,guide,count,left,List.append_nil,n,F,PublicSerialIngress.pureOnceBlockCost] using D
    exact Or.inr ⟨l,i,b,G,W,
      contracted_prime_from_emit live m.pad v (residualKeep old.v).original earlier r ⟨[],[]⟩ H Q⟩


/-- The extra slot is mounted once at the outer startup. None of the
older raw/settlement controllers receives it as an auxiliary lane. -/
structure OrdinaryRepark (k : ℕ) where
  pad : Bool
  v : SerialPark k
  earlier : PackedHead
  issued : PublicQuotientTerminal.State
  added : PackedHead
  reserve : PackedHead

private def OrdinaryRepark.pair (a : OrdinaryRepark k) : BaseBitPair :=
  a.v.z.bank (PublicHigherCutoffScale.thresholdWire 3)

private def OrdinaryRepark.install (a : OrdinaryRepark k) (p : BaseBitPair) : OrdinaryRepark k :=
  {a with v := {a.v with z := {a.v.z with
    bank := Function.update a.v.z.bank (PublicHigherCutoffScale.thresholdWire 3) p}}}

@[simp] private theorem OrdinaryRepark.pair_install (a : OrdinaryRepark k) (p : BaseBitPair) :
    (a.install p).pair=p := by simp [OrdinaryRepark.pair,OrdinaryRepark.install]

@[simp] private theorem OrdinaryRepark.install_same (a : OrdinaryRepark k) :
    a.install a.pair=a := by simp [OrdinaryRepark.pair,OrdinaryRepark.install]

@[simp] private theorem OrdinaryRepark.install_install (a : OrdinaryRepark k) (p q : BaseBitPair) :
    (a.install p).install q=a.install q := by simp [OrdinaryRepark.install,Function.update_idem]

@[simp] private theorem OrdinaryRepark.install_pad (a : OrdinaryRepark k) (p : BaseBitPair) :
    (a.install p).pad=a.pad := rfl

@[simp] private theorem OrdinaryRepark.install_earlier (a : OrdinaryRepark k) (p : BaseBitPair) :
    (a.install p).earlier=a.earlier := rfl

private def OrdinaryRepark.start (a : OrdinaryRepark k) : PublicSerialThirdContinue.State C k :=
  PublicSerialThirdContinue.firstStart (.prior (.prior (issuedSquarefree a.v a.issued) a.added)) a.reserve

inductive ContractedOrdinary (C k : ℕ) (live : Lanes) where
  | front (reserve : PackedHead) (s : RestartInitializer C k live)
  | prepare (reserve : PackedHead) (s : ContractedFirst C k live)
  | reset (a : OrdinaryRepark k) (phase : FlatBaseWipeLanePhase)
  | ordinary (pad : Bool) (earlier : PackedHead) (s : PublicSerialThirdContinue.State C k)

def contractedOrdinaryTick (live : Lanes) :
    ContractedOrdinary C k live → ContractedOrdinary C k live × List Bool
  | .front reserve s => match contractedFirstInlet s with
    | some q => (.prepare reserve q,[])
    | none => let q := restartInitializerTick live s; (.front reserve q.1,q.2)
  | .prepare reserve s@(.wipe pad v earlier e w) => match w.mode with
    | .done => (.reset ⟨pad,v,earlier,e,⟨w.past,w.rest⟩,reserve⟩ .gather,[])
    | _ => let q := contractedFirstTick live s; (.prepare reserve q.1,q.2)
  | .prepare reserve s =>
    let q := contractedFirstTick live s
    (.prepare reserve q.1,q.2)
  | .reset a .ready => (.ordinary a.pad a.earlier a.start,[])
  | .reset a ph =>
    let q := flatBaseWipeLaneTick ⟨ph,a.pair⟩
    (.reset (a.install q.1.pair) q.1.phase,q.2)
  | .ordinary pad earlier s =>
    let q := PublicSerialThirdContinue.tick live s
    (.ordinary pad earlier q.1,q.2)

private theorem ordinary_front (live : Lanes) {start : RestartInitializer C k live}
    (reserve : PackedHead) (pad : Bool) (park : Park k) (before : PublicQuotientTerminal.State)
    {out : List Bool} {t : ℕ}
    (H : ChargedSegment (restartInitializerTick live) start (.quotient pad park (.emit before)) out t) :
    ChargedSegment (contractedOrdinaryTick live) (.front reserve start)
      (.front reserve (.quotient pad park (.emit before))) out t := by
  have idle (s : RestartInitializer C k live) (E : (contractedFirstInlet s).isSome=true) :
      restartInitializerTick live s=(s,[]) := by
    cases s with
    | quotient pad park q =>
      cases q with
      | run a => cases E
      | emit a => cases a <;> first | rfl | cases E
    | _ => cases E
  have go (s : RestartInitializer C k live) (E : (contractedFirstInlet s).isSome=false) :
      contractedOrdinaryTick live (.front reserve s) =
        (.front reserve (restartInitializerTick live s).1,(restartInitializerTick live s).2) := by
    cases R : contractedFirstInlet s with
    | none => simp only [contractedOrdinaryTick,R]
    | some => simp [R] at E
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨n,hn,N⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (contractedFirstInlet s).isSome) (restartInitializerTick live) (contractedOrdinaryTick live)
    (.front reserve) idle go j _ _ out J
  exact ⟨n,hn.trans hj,N⟩

private theorem ordinary_repark_wipe (live : Lanes) (a : OrdinaryRepark k) (r : PackedHead) :
    ChargedSegment (contractedOrdinaryTick (C := C) live)
      (.prepare a.reserve (.wipe a.pad a.v a.earlier a.issued ⟨.seek,r.past,r.rest⟩))
      (.reset {a with added := ⟨[],[]⟩} .gather) [] (extraClearCost r+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick wiped
    (fun w => ContractedOrdinary.prepare (C := C) (live := live) a.reserve (.wipe a.pad a.v a.earlier a.issued w))
    (fun w => ContractedOrdinary.reset {a with added := ⟨w.past,w.rest⟩} .gather)
    ?_ ?_ ?_ _ ⟨.seek,r.past,r.rest⟩ ⟨.done,[],[]⟩ []
    (PublicRemainderSettle.wipe_from_split r.past r.rest) rfl
  all_goals
    rintro ⟨m,ps,rs⟩ E
    cases m <;> first | rfl | cases E

private theorem ordinary_reset (live : Lanes) (a : OrdinaryRepark k) (bs : List Bool)
    (view : WordBitView a.pair ⟨[],bs⟩) :
    ∃ q, WordBitView q ⟨[],[]⟩ ∧
      ChargedSegment (contractedOrdinaryTick (C := C) live) (.reset a .gather)
        (.ordinary a.pad a.earlier (a.install q).start) [] (eraseCost ([] : List Bool) bs+1) := by
  obtain ⟨q,E,V⟩ := flatBaseWipeEraseRun a.pair [] bs view
  refine ⟨q,V,?_⟩
  have D : ChargedSegment (contractedOrdinaryTick (C := C) live) (.reset (a.install a.pair) .gather)
      (.ordinary (a.install q).pad (a.install q).earlier (a.install q).start)
      [] (eraseCost ([] : List Bool) bs+1) := by
    refine PublicSquarefreeLayerFrame.relayCharged flatBaseWipeLaneTick
      (fun r => match r.phase with | .ready => true | _ => false)
      (fun r => ContractedOrdinary.reset (a.install r.pair) r.phase)
      (fun r => .ordinary (a.install r.pair).pad (a.install r.pair).earlier (a.install r.pair).start)
      ?_ ?_ ?_ _ ⟨.gather,a.pair⟩ ⟨.ready,q⟩ [] E rfl
    · rintro ⟨phase,pair⟩ H
      cases phase with
      | ready => cases H
      | _ => simp only [contractedOrdinaryTick,OrdinaryRepark.pair_install,OrdinaryRepark.install_install]
    · rintro ⟨phase,pair⟩ H
      cases phase <;> first | rfl | cases H
    · rintro ⟨phase,pair⟩ H
      cases phase <;> first | rfl | cases H
  simpa only [OrdinaryRepark.install_same,OrdinaryRepark.install_pad,OrdinaryRepark.install_earlier] using D

private theorem on_ordinary (live : Lanes) (pad : Bool) (earlier : PackedHead)
    (s : PublicSerialThirdContinue.State C k) (n : ℕ) :
    execute (contractedOrdinaryTick live) n (.ordinary pad earlier s) =
      let q := execute (PublicSerialThirdContinue.tick live) n s
      (.ordinary pad earlier q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,contractedOrdinaryTick,ih]

/-- A proof-only outer prefix ending at the already mounted ordinary
entry. The guarded branch keeps its original local receipt and exact
split of the aggregate emissions and allowance. -/
def OrdinaryTagThreePrefix {p : ℕ} [Fact p.Prime] {σ : Type} (live : Lanes)
    (step : σ → σ × List Bool) (start : σ) (wrap : PublicSerialThirdContinue.State C k → σ)
    (W G : (ZMod p)[X]) (last : PublicSerialThirdContinue.State C k)
    (h : PublicSerialThirdContinue.Carry k) (events : List Bool) (cap : ℕ)
    (extra : ℕ → ℕ → ℕ → Prop := fun _ _ _ => True) : Prop :=
  ¬PublicSerialThirdContinue.OrdinaryTagThreeNonunit W G ∨
    PublicSerialThirdContinue.OrdinaryTagThreeNonunit W G ∧
    ∃ (innerStart : PublicSerialThirdContinue.State C k) (pre post : List Bool) (outer core : ℕ),
      events=pre++post ∧ cap=outer+core ∧
      ChargedSegment step start (wrap innerStart) pre outer ∧
      PublicSerialThirdContinue.OrdinaryTagThreeNonunitCharge live W G innerStart last h post core (extra outer)

/-- Consume the literal nonunit initializer emission on the existing controller.
The reserve and previous (possibly right-fenced) output are the supplied heads.
Only the ordinary tag pair can change; the returned block starts empty and has
local, unscaled tags. The same proof handles first and resident rounds. -/
theorem contracted_nonunit_from_issued {p : ℕ} [Fact p.Prime] (live : Lanes)
    (reserve : PackedHead) (reserveBlank : reserve=⟨[],[]⟩) (pad : Bool) (held : Park k)
    (R : Ports) (fs gs cs : List (ZMod p)) (q : PublicQuotientComplete.Terminal p)
    (root : R.normalized=bank (fs++[1])) (can : CanonicalDense cs) (gp : gs≠[])
    (G : ofDense (gs++[1])=(squarefreeInitialize p (ofDense (fs++[1]))
      (PublicSquarefreeDivision.monic_dense fs)).c)
    (W : ofDense cs=(squarefreeInitialize p (ofDense (fs++[1]))
      (PublicSquarefreeDivision.monic_dense fs)).w)
    (d0 : (ofDense (fs++[1])).derivative≠0) (auth : PublicEuclidMonic.Spent p R.fixed)
    (bits : List Bool)
    (view : WordBitView (held.1.z.bank (PublicHigherCutoffScale.thresholdWire 3)) ⟨[],bits⟩) :
    let kept := rootPorts R held.2.1
    let F := ofDense (fs++[1])
    let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
    ∃ (last : PublicSerialThirdContinue.State C k) (carry : PublicSerialThirdContinue.Carry k)
      (l : Layout) (i : ℕ) (events : List Bool) (cap : ℕ),
      ChargedSegment (contractedOrdinaryTick live)
        (.front reserve (.quotient pad held (.emit (.ready (PublicQuotientComplete.saved R gs q) (bank cs)))))
        (.ordinary pad held.2.2 last) events
        (contractedReparkCost (bank (fs++[1]))+(eraseCost ([] : List Bool) bits+1)+cap) ∧
      carry.v.keep.row=bankRow (p := p) kept l i ∧
      carry.v.block=⟨[],inner.emitted.flatMap factorFrame⟩ ∧
      PublicSerialThirdContinue.OffTagBank held.1.z carry.m.z ∧
      ((last=.innerComplete carry ∧ inner.residual=1 ∧
          carry.v.keep.nextC=bank ([1] : List (ZMod p)) ∧ carry.v.count=⟨[],[]⟩ ∧
          PublicHigherCutoffScale.TagPairBlank carry.m.z) ∨
        ∃ cs' : List (ZMod p), last=.innerDone carry ∧
          carry.v.keep.nextC=bank (cs'++[1]) ∧ ofDense (cs'++[1])=inner.residual ∧
          (cs'≠[] → carry.exit=.done ∧ carry.v.keep.y=bank ([1] : List (ZMod p)) ∧
            PublicSerialThirdContinue.RetirementWords carry.v ∧ PublicSerialThirdContinue.RetiredPairMeasured carry ∧
            PublicEuclidChain.UnitRetiredFits p fs.length carry.v.keep.spare carry.v.keep.b)) ∧
      (last=.innerDone carry → PublicSerialThirdContinue.RetiredOutput carry) ∧
      OrdinaryTagThreePrefix live (contractedOrdinaryTick live)
        (.front reserve (.quotient pad held (.emit (.ready (PublicQuotientComplete.saved R gs q) (bank cs)))))
        (fun q => .ordinary pad held.2.2 q) next.w next.c last carry events
        (contractedReparkCost (bank (fs++[1]))+(eraseCost ([] : List Bool) bits+1)+cap) := by
  intro kept F next inner
  subst reserve
  obtain ⟨ws,rows⟩ := PublicSquarefreeGcd.leading_one_words cs (W.symm ▸ next.w_monic)
    (ofDense_degree cs can)
  rw [rows] at W ⊢
  have Fpos : F.natDegree≠0 := by
    intro E
    exact d0 (by rw [show ofDense (fs++[1])=F from rfl,Polynomial.eq_C_of_natDegree_eq_zero E,
      Polynomial.derivative_C])
  have wp : ws≠[] := by
    intro E
    have Wone : next.w=1 := by
      rw [E,List.nil_append] at W
      rw [← W]
      ext n
      cases n <;> simp [ofDense,coeff_one]
    have cF : next.c=F := by simpa only [Wone,one_mul] using next.reconstruct
    have dvd : next.c ∣ F.derivative := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
    rw [cF] at dvd
    exact (not_lt.mpr (Polynomial.natDegree_le_of_dvd dvd d0)) (Polynomial.natDegree_derivative_lt Fpos)
  let before : PublicQuotientTerminal.State := .ready (PublicQuotientComplete.saved R gs q) (bank (ws++[1]))
  let after : PublicQuotientTerminal.State := .ready (PublicQuotientComplete.saved kept gs q) (bank (ws++[1]))
  let A : OrdinaryRepark k := ⟨pad,held.1,held.2.2,after,⟨[],[]⟩,⟨[],[]⟩⟩
  have gate : ChargedSegment (contractedOrdinaryTick (C := C) live)
      (.front ⟨[],[]⟩ (.quotient pad held (.emit before)))
      (.prepare A.reserve (.wipe A.pad A.v A.earlier A.issued
        ⟨.seek,R.normalized.past,R.normalized.rest⟩)) [] 1 := ⟨1,by decide,rfl⟩
  have repark := ordinary_repark_wipe (C := C) live A R.normalized
  obtain ⟨pair,blank,reset⟩ := ordinary_reset (C := C) live A bits view
  let v' := (A.install pair).v
  let s : PublicSerialIngress.SquarefreeState C k := issuedSquarefree v' after
  have S : ChargedSegment (PublicSerialIngress.serialSquarefreeTick live) s s [] 0 := ⟨0,by decide,rfl⟩
  obtain ⟨j,jO,jW,jC,_,_,J⟩ := PublicSerialIngress.serial_nonunit_inner_admit live s
    v'.wire v'.flag v'.d v'.w v'.z kept q ws gs wp gp auth [] 0 S
  have blank' : PublicHigherCutoffScale.TagPairBlank v'.z := by
    change WordBitView (A.install pair).pair ⟨[],[]⟩
    simpa only [OrdinaryRepark.pair_install] using blank
  obtain ⟨last,carry,l,i,ev,cap,J',row,blocks,shape,off,retiredOutput,tagThree⟩ :=
    PublicSerialThirdContinue.mounted_ordinary_after_admission_with_park live (.prior s ⟨[],[]⟩)
      v'.wire v'.flag v'.d v'.w v'.z blank' j (jW.symm ▸ wp) ([]++j.events) (0+1+j.cost)
      (by simpa only [jW,jC] using J)
  obtain ⟨n,hn,N⟩ := J'
  have joined : ChargedSegment (contractedOrdinaryTick (C := C) live)
      (.ordinary A.pad A.earlier (A.install pair).start) (.ordinary A.pad A.earlier last) ev cap :=
    ⟨n,hn,by rw [on_ordinary]; rw [show (A.install pair).start =
      PublicSerialThirdContinue.firstStart (.prior (.prior s ⟨[],[]⟩)) ⟨[],[]⟩ from rfl,N]⟩
  have prepTrace := (gate.join repark).join reset
  have run := prepTrace.join joined
  have outputs (W₀ G₀ W₁ G₁ : (ZMod p)[X]) (w₀ : W₀.Monic) (g₀ : G₀.Monic)
      (w₁ : W₁.Monic) (g₁ : G₁.Monic) (w : W₀=W₁) (g : G₀=G₁) :
      (squarefreeInner W₀ G₀ 1 w₀ g₀).emitted=(squarefreeInner W₁ G₁ 1 w₁ g₁).emitted ∧
      (squarefreeInner W₀ G₀ 1 w₀ g₀).residual=(squarefreeInner W₁ G₁ 1 w₁ g₁).residual := by
    subst W₁ G₁
    exact ⟨rfl,rfl⟩
  have transport := outputs _ _ next.w next.c
    (PublicSquarefreeDivision.monic_dense ws) (PublicSquarefreeDivision.monic_dense gs)
    next.w_monic next.c_monic W G
  have savedRow : carry.v.keep.row=bankRow (p := p) kept l i := by simpa only [jO] using row
  have resetPark : PublicSerialThirdContinue.OffTagBank held.1.z v'.z := by
    intro i ne
    change Function.update held.1.z.bank (PublicHigherCutoffScale.thresholdWire 3) pair i=held.1.z.bank i
    exact Function.update_of_ne ne pair held.1.z.bank
  refine ⟨last,carry,l,i,ev,cap,?_,savedRow,?_,resetPark.trans off,?_,retiredOutput,?_⟩
  · simpa only [root,contractedReparkCost,List.nil_append] using run
  · exact blocks.trans (congrArg (fun fs => (⟨[],fs.flatMap factorFrame⟩ : PackedHead)) transport.1)
  · rcases shape with ⟨done,residual,Cword,count,tagBlank⟩ | ⟨cs',done,Cword,residual,retired⟩
    · exact Or.inl ⟨done,transport.2.symm.trans residual,Cword,count,tagBlank⟩
    · refine Or.inr ⟨cs',done,Cword,residual.trans transport.2,?_⟩
      intro nz
      obtain ⟨exit,Y,word,pair,spare⟩ := retired nz
      have degree : (ofDense (gs++[1])).natDegree≤fs.length := by
        rw [G]
        exact PublicSerialThirdContinue.initializer_spare_degree fs
      exact ⟨exit,Y,word,pair,spare.mono degree⟩
  · rcases tagThree with early | ⟨armed,bill⟩
    · exact Or.inl (by simpa only [W,G] using early)
    · refine Or.inr ⟨by simpa only [W,G] using armed,(A.install pair).start,[],ev,
        contractedReparkCost (bank (fs++[1]))+(eraseCost ([] : List Bool) bits+1),cap,
        rfl,rfl,?_,?_⟩
      · simpa only [root,contractedReparkCost,List.nil_append] using prepTrace
      · simpa only [show (A.install pair).start =
          PublicSerialThirdContinue.firstStart (.prior (.prior s ⟨[],[]⟩)) ⟨[],[]⟩ from rfl,W,G] using bill

set_option maxHeartbeats 550000 in
/-- Whole ordinary nonunit contracted pass on the same board. The
prefix is still in the outer frame; the returned block uses local,
unscaled multiplicities. No subsequent scaled append is performed. -/
theorem serial_raw_contracted_ordinary {p : ℕ} [Fact p.Prime] (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank)
    (contractedPositive : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      0 < (Polynomial.contract p sem.residual).derivative.natDegree)
    (contractedNonunit : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      let F := Polynomial.contract p sem.residual
      normalize (EuclideanDomain.gcd F F.derivative)≠1) :
    let modulus := canonicalBits (rawWidth p+1) p
    let raw := PublicQuotientRaw.raw pre lead
    let pre' := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize p (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let start := ContractedOrdinary.front ⟨[],[]⟩
      (.prior (.inl (.inl (rawOrdinaryStart (C := C) modulus raw a b work))))
    ∃ (e : List Bool) (r₀ : Row) (old : PublicSerialThirdContinue.Carry k) (fs : List (ZMod p))
      (last : PublicSerialThirdContinue.State C k) (carry : PublicSerialThirdContinue.Carry k)
      (l : Layout) (i : ℕ) (events : List Bool) (cap : ℕ),
      let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
      let kept := rootPorts O (residualKeep old.v).original
      let F := ofDense (fs++[1])
      let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
      let inner := squarefreeInner next.w next.c 1 next.w_monic next.c_monic
      let earlier := (residualKeep old.v).block
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧
      earlier=⟨[],sem.emitted.flatMap factorFrame⟩ ∧ F=Polynomial.contract p sem.residual ∧
      fs.length≤pre.length ∧ ChargedSegment (contractedOrdinaryTick live) start (.ordinary old.m.pad earlier last) events cap ∧
      carry.v.keep.row=bankRow (p := p) kept l i ∧
      carry.v.block=⟨[],inner.emitted.flatMap factorFrame⟩ ∧
      PublicHigherCutoffScale.RetainedScaleWithin C carry.m.z (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) ∧
      ((last=.innerComplete carry ∧ inner.residual=1 ∧
          carry.v.keep.nextC=bank ([1] : List (ZMod p)) ∧ carry.v.count=⟨[],[]⟩ ∧
          PublicHigherCutoffScale.TagPairBlank carry.m.z) ∨
        ∃ cs : List (ZMod p), last=.innerDone carry ∧
          carry.v.keep.nextC=bank (cs++[1]) ∧ ofDense (cs++[1])=inner.residual ∧
          (cs≠[] → carry.exit=.done ∧ carry.v.keep.y=bank ([1] : List (ZMod p)) ∧
            PublicSerialThirdContinue.RetirementWords carry.v ∧ PublicSerialThirdContinue.RetiredPairMeasured carry ∧
            PublicEuclidChain.UnitRetiredFits p pre.length carry.v.keep.spare carry.v.keep.b)) := by
  intro modulus raw pre' init sem start
  change 0<(Polynomial.contract p sem.residual).derivative.natDegree at contractedPositive
  change normalize (EuclideanDomain.gcd (Polynomial.contract p sem.residual)
    (Polynomial.contract p sem.residual).derivative)≠1 at contractedNonunit
  obtain ⟨e,r₀,old,_,fs,stop,events,settled,origin,earlier,_,pairWord,scale,_,root,_,emitted⟩ :=
    serial_raw_contracted_initializer live hC pre lead h hl positive a b work X Y B hWork hCap hBank
      contractedPositive
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let R := rootPorts O (bank (fs++[1]))
  let v : SerialPark k := ⟨old.m.wire,old.m.flag,old.m.d,old.m.w,old.m.z⟩
  let park : Park k := (v,(residualKeep old.v).original,(residualKeep old.v).block)
  let F := ofDense (fs++[1])
  let next := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
  rcases emitted with ⟨gs,qs,q,ev,H,_,can,gp,G,W⟩ | ⟨l,i,b,H,G,W⟩
  · have auth : PublicEuclidMonic.Spent p R.fixed := by
      obtain ⟨_,_,_,_,power,len,_⟩ := origin
      exact ⟨e,rfl,len,power⟩
    have d0 : F.derivative≠0 := by
      intro E
      rw [show Polynomial.contract p sem.residual=F from root.symm,E] at contractedPositive
      simp at contractedPositive
    obtain ⟨bits,view⟩ := pairWord
    obtain ⟨last,carry,l,i,ev',cap',tail,savedRow,blocks,off,shape,_,_⟩ :=
      contracted_nonunit_from_issued live ⟨[],[]⟩ rfl old.m.pad park R fs gs qs q
        rfl can gp G W d0 auth bits view
    let before : PublicQuotientTerminal.State := .ready (PublicQuotientComplete.saved R gs q) (bank qs)
    have Hfront := ordinary_front live ⟨[],[]⟩ old.m.pad park before H
    let f := ofDense (pre'++[1])
    have beforeDegree : f.natDegree=pre.length := by
      change (ofDense (pre'++[1])).natDegree=pre.length
      rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept pre' (1 : ZMod p) one_ne_zero)]
      simp [pre',PublicQuotientRaw.normPrefix]
    have beforePositive : 0<f.natDegree := by rw [beforeDegree]; omega
    obtain ⟨_,_,lower,_⟩ := squarefreeResidual_contract p (PublicSquarefreeDivision.monic_dense pre') beforePositive init sem
    have contractedDegree : F.natDegree=fs.length := by
      change (ofDense (fs++[1])).natDegree=fs.length
      rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept fs (1 : ZMod p) one_ne_zero)]
      simp
    change (Polynomial.contract p sem.residual).natDegree<f.natDegree at lower
    rw [← root] at lower
    change F.natDegree<f.natDegree at lower
    rw [contractedDegree,beforeDegree] at lower
    refine ⟨e,r₀,old,fs,last,carry,l,i,_,_,origin,earlier,root,lower.le,Hfront.join tail,
      savedRow,blocks,off.retainedScaleWithin scale,?_⟩
    rcases shape with terminal | ⟨rest,done,Cword,residual,owned⟩
    · exact Or.inl terminal
    · refine Or.inr ⟨rest,done,Cword,residual,?_⟩
      intro nz
      obtain ⟨exit,Y,word,pair,spare⟩ := owned nz
      exact ⟨exit,Y,word,pair,spare.mono lower.le⟩
  · have K : normalize (EuclideanDomain.gcd F F.derivative)=1 := G
    have EE := congrArg (fun f => normalize (EuclideanDomain.gcd f f.derivative)) root
    exact (contractedNonunit (EE.symm.trans K)).elim

namespace PackedRecordRelay

open PublicHigherDerivativeGuard (decBorrow decWord decValue decLength)

/-- A tag port owns its context between records, and receives exactly two
current packed heads. The shared body never interprets its context. -/
inductive TagMode where | more | done | bad

structure TagReply (σ : Type) where
  mode : TagMode
  held : σ
  source : PackedHead
  out : PackedHead

abbrev TagTick (σ : Type) := σ → PackedHead → PackedHead → TagReply σ

inductive Mode where
  | between | tag | width (nonzero : Bool) | widthBack | coeff (seen : Bool)
  | subtract (borrow nonzero : Bool) | subtractBack (clear : Bool) | done | bad

structure State (σ : Type) where
  mode : Mode
  held : σ
  source : PackedHead
  out : PackedHead
  count : WordHead

/-- Only tag and count words are interpreted. Coefficient cells are
copied unchanged, and neither packed head is ever rewound. -/
def tick {σ : Type} (port : TagTick σ) (s : State σ) : State σ × List Bool :=
  let v := match s.mode with
  | .between =>
    match s.source.rest with
    | [] => {s with mode := .done}
    | .sep::_ => {s with mode := .bad}
    | .data _::_ => {s with mode := .tag}
  | .tag =>
    let q := port s.held s.source s.out
    ⟨(match q.mode with | .more => .tag | .done => .width false | .bad => .bad),
      q.held,q.source,q.out,s.count⟩
  | .width seen =>
    match s.source.rest,s.out.rest,s.count.rest with
    | .data b::rs,[],[] => ⟨.width (seen || b),s.held,⟨.data b::s.source.past,rs⟩,
        ⟨.data b::s.out.past,[]⟩,s.count.advance b []⟩
    | .sep::rs,[],[] =>
      if seen then ⟨.widthBack,s.held,⟨.sep::s.source.past,rs⟩,⟨.sep::s.out.past,[]⟩,s.count⟩
      else {s with mode := .bad}
    | _,_,_ => {s with mode := .bad}
  | .widthBack =>
    match s.count.past with
    | b::bs => {s with count := ⟨bs,b::s.count.rest⟩}
    | [] => {s with mode := .coeff false}
  | .coeff seen =>
    match s.source.rest,s.out.rest with
    | .data b::rs,[] => ⟨.coeff true,s.held,⟨.data b::s.source.past,rs⟩,
        ⟨.data b::s.out.past,[]⟩,s.count⟩
    | .sep::rs,[] =>
      if seen then ⟨.subtract true false,s.held,⟨.sep::s.source.past,rs⟩,⟨.sep::s.out.past,[]⟩,s.count⟩
      else {s with mode := .bad}
    | _,_ => {s with mode := .bad}
  | .subtract b seen =>
    match s.count.rest with
    | x::xs =>
      let y := Bool.xor x b
      {s with mode := .subtract (!x && b) (seen || y), count := s.count.advance y xs}
    | [] => {s with mode := if b then .bad else .subtractBack (!seen)}
  | .subtractBack clear =>
    match s.count.past with
    | b::bs => {s with count := ⟨bs,if clear then [] else b::s.count.rest⟩}
    | [] => {s with mode := if clear then .between else .coeff false}
  | .done | .bad => s
  (v,[])

/-- Characteristic two needs only the pending prefix bit. The word
itself remains on the original packed source until it is copied. -/
def doubleTag : TagTick Bool
  | false,src,out =>
    match src.rest,out.rest with
    | .data _::_,[] => ⟨.more,true,src,⟨.data false::out.past,[]⟩⟩
    | _,_ => ⟨.bad,false,src,out⟩
  | true,src,out =>
    match src.rest,out.rest with
    | .data b::rs,[] => ⟨.more,true,⟨.data b::src.past,rs⟩,⟨.data b::out.past,[]⟩⟩
    | .sep::rs,[] => ⟨.done,false,⟨.sep::src.past,rs⟩,⟨.sep::out.past,[]⟩⟩
    | _,_ => ⟨.bad,true,src,out⟩

private theorem next {σ : Type} {port : TagTick σ} {s z : State σ}
    (h : tick port s=(z,[])) (n : ℕ) :
    execute (tick port) (n+1) s=execute (tick port) n z := by
  simp only [execute.eq_2,h,List.nil_append]


-- The header and the elementary counter operations are shared by the old
-- record relay and the one-record receiver. A wrapper is allowed to switch
-- only outside the corresponding elementary operations.
private def inHeader {σ : Type} (s : State σ) : Prop :=
  match s.mode with | .tag | .width _ | .widthBack => True | _ => False

private def inBody {σ : Type} (s : State σ) : Prop :=
  match s.mode,s.source.rest with
  | .coeff _,.data _::_ | .subtract ..,_ | .subtractBack _,_ => True
  | _,_ => False

private def Follows {σ T : Type} (P : State σ → Prop) (port : TagTick σ)
    (f : T → T × List Bool) (wrap : State σ → T) : Prop :=
  ∀ a, P a → f (wrap a) = (wrap (tick port a).1,(tick port a).2)

private theorem follow_next {σ T : Type} {P : State σ → Prop} {port : TagTick σ}
    {f : T → T × List Bool} {wrap : State σ → T} {a b : State σ}
    (F : Follows P port f wrap) (H : tick port a=(b,[])) (h : P a) (n : ℕ) :
    execute f (n+1) (wrap a)=execute f n (wrap b) := by
  have E := F a h
  rw [H] at E
  simp only [execute.eq_2,E,List.nil_append]

private theorem follow_one {σ T : Type} {P : State σ → Prop} {port : TagTick σ}
    {f : T → T × List Bool} {wrap : State σ → T} {a b : State σ}
    (F : Follows P port f wrap) (h : P a) (H : tick port a=(b,[])) :
    execute f 1 (wrap a)=(wrap b,[]) :=
  follow_next F H h 0


private theorem load_count {σ T : Type} (port : TagTick σ) (held : σ)
    {f : T → T × List Bool} {wrap : State σ → T}
    (follow : Follows inHeader port f wrap)
    (bits cs : List Bool) (past tail out : List PackedCell) (seen : Bool)
    (pos : (seen || bits.any id) = true) :
    execute f (bits.length+1)
      (wrap ⟨.width seen,held,⟨past,packet bits++tail⟩,⟨out,[]⟩,⟨cs,[]⟩⟩) =
      (wrap ⟨.widthBack,held,⟨(packet bits).reverse++past,tail⟩,
        ⟨(packet bits).reverse++out,[]⟩,⟨bits.reverse++cs,[]⟩⟩,[]) := by
  induction bits generalizing cs past out seen with
  | nil =>
    have H : seen=true := by simpa using pos
    subst seen
    exact follow_one follow (by trivial) rfl
  | cons b bs ih =>
    have H : tick port ⟨.width seen,held,⟨past,packet (b::bs)++tail⟩,⟨out,[]⟩,⟨cs,[]⟩⟩=
        (⟨.width (seen || b),held,⟨.data b::past,packet bs++tail⟩,⟨.data b::out,[]⟩,⟨b::cs,[]⟩⟩,[]) := rfl
    have B : ((seen || b) || bs.any id) = true := by
      simpa only [List.any_cons,id_eq,Bool.or_assoc] using pos
    rw [List.length_cons,follow_next follow H (by trivial)]
    simpa [packet,List.reverse_cons,List.reverse_append,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc] using ih (b::cs) (.data b::past) (.data b::out) (seen || b) B

private theorem restore_count {σ T : Type} (port : TagTick σ) (held : σ)
    {f : T → T × List Bool} {wrap : State σ → T}
    (follow : Follows inHeader port f wrap) (src out : PackedHead)
    (ps rs : List Bool) :
    execute f (ps.length+1) (wrap ⟨.widthBack,held,src,out,⟨ps,rs⟩⟩) =
      (wrap ⟨.coeff false,held,src,out,⟨[],ps.reverse++rs⟩⟩,[]) := by
  induction ps generalizing rs with
  | nil => exact follow_one follow (by trivial) rfl
  | cons b bs ih =>
    have H : tick port ⟨.widthBack,held,src,out,⟨b::bs,rs⟩⟩ =
        (⟨.widthBack,held,src,out,⟨bs,b::rs⟩⟩,[]) := rfl
    rw [List.length_cons,follow_next follow H True.intro]
    simpa [List.reverse_cons,List.append_assoc] using ih (b::rs)

/-- Copy the data bits without moving the still-current delimiter. -/
private theorem copy_coeff_data {σ T : Type} (port : TagTick σ) (held : σ)
    {f : T → T × List Bool} {wrap : State σ → T}
    (follow : Follows inBody port f wrap) (cnt : WordHead)
    (bits : List Bool) (past tail out : List PackedCell) (seen : Bool) (ok : seen=true ∨ bits≠[]) :
    execute f bits.length
      (wrap ⟨.coeff seen,held,⟨past,packet bits++tail⟩,⟨out,[]⟩,cnt⟩) =
      (wrap ⟨.coeff true,held,⟨(bits.map PackedCell.data).reverse++past,.sep::tail⟩,
        ⟨(bits.map PackedCell.data).reverse++out,[]⟩,cnt⟩,[]) := by
  induction bits generalizing past out seen with
  | nil =>
    have h := ok.resolve_right (by simp)
    subst seen
    rfl
  | cons b bs ih =>
    have H : tick port ⟨.coeff seen,held,⟨past,packet (b::bs)++tail⟩,⟨out,[]⟩,cnt⟩ =
        (⟨.coeff true,held,⟨.data b::past,packet bs++tail⟩,⟨.data b::out,[]⟩,cnt⟩,[]) := rfl
    have B : inBody (⟨.coeff seen,held,⟨past,packet (b::bs)++tail⟩,⟨out,[]⟩,cnt⟩ : State σ) := trivial
    rw [List.length_cons,follow_next follow H B]
    simpa [List.reverse_cons,List.append_assoc] using ih (.data b::past) (.data b::out) true (Or.inl rfl)

private theorem copy_coeff {σ : Type} (port : TagTick σ) (held : σ) (cnt : WordHead)
    (bits : List Bool) (past tail out : List PackedCell) (seen : Bool) (ok : seen=true ∨ bits≠[]) :
    execute (tick port) (bits.length+1)
      ⟨.coeff seen,held,⟨past,packet bits++tail⟩,⟨out,[]⟩,cnt⟩ =
      (⟨.subtract true false,held,⟨(packet bits).reverse++past,tail⟩,
        ⟨(packet bits).reverse++out,[]⟩,cnt⟩,[]) := by
  have D := copy_coeff_data port held (f := tick port) (wrap := id) (fun _ _ => rfl) cnt bits past tail out seen ok
  simp only [id_eq] at D
  rw [execute_add,D]
  simp only [execute.eq_2,execute.eq_1,List.nil_append,packet,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.singleton_append]
  rfl


private theorem subtract_count {σ T : Type} (port : TagTick σ) (held : σ)
    {f : T → T × List Bool} {wrap : State σ → T}
    (follow : Follows inBody port f wrap) (src out : PackedHead)
    (bits ps : List Bool) (b seen : Bool) (ok : decBorrow bits b=false) :
    execute f (bits.length+1) (wrap ⟨.subtract b seen,held,src,out,⟨ps,bits⟩⟩) =
      (wrap ⟨.subtractBack (!(seen || (decWord bits b).any id)),held,src,out,
        ⟨(decWord bits b).reverse++ps,[]⟩⟩,[]) := by
  induction bits generalizing ps b seen with
  | nil =>
    change b=false at ok
    subst b
    apply follow_one follow (by trivial)
    cases seen <;> rfl
  | cons x xs ih =>
    let y := Bool.xor x b
    have H : tick port ⟨.subtract b seen,held,src,out,⟨ps,x::xs⟩⟩ =
        (⟨.subtract (!x && b) (seen || y),held,src,out,⟨y::ps,xs⟩⟩,[]) := rfl
    rw [List.length_cons,follow_next follow H (by trivial)]
    simpa only [decWord,List.any_cons,id_eq,List.reverse_cons,List.append_assoc,List.singleton_append,
      Bool.or_assoc,y] using ih (y::ps) (!x && b) (seen || y) ok

private theorem return_count {σ T : Type} (port : TagTick σ) (held : σ)
    {f : T → T × List Bool} {wrap : State σ → T}
    (follow : Follows inBody port f wrap) (src out : PackedHead)
    (ps rs : List Bool) (erase : Bool) (H : erase=true → rs=[]) :
    execute f (ps.length+1) (wrap ⟨.subtractBack erase,held,src,out,⟨ps,rs⟩⟩) =
      (wrap ⟨if erase then .between else .coeff false,held,src,out,
        ⟨[],if erase then [] else ps.reverse++rs⟩⟩,[]) := by
  induction ps generalizing rs with
  | nil =>
    cases erase
    · exact follow_one follow (by trivial) rfl
    · rw [H rfl]
      exact follow_one follow (by trivial) rfl
  | cons b bs ih =>
    have T : tick port ⟨.subtractBack erase,held,src,out,⟨b::bs,rs⟩⟩ =
        (⟨.subtractBack erase,held,src,out,⟨bs,if erase then [] else b::rs⟩⟩,[]) := rfl
    rw [List.length_cons,follow_next follow T (by trivial),ih _ (by intro e; rw [e]; rfl)]
    cases erase <;> simp [List.reverse_cons,List.append_assoc]

private theorem any_bits (bits : List Bool) : bits.any id = false ↔ represented id bits=0 := by
  induction bits with
  | nil => simp [represented]
  | cons b bs ih => cases b <;> simp [represented,bitN,ih]

private theorem pred_count (bits : List Bool) {n : ℕ} (H : represented id bits=n+1) :
    decBorrow bits true=false ∧ represented id (decWord bits true)=n := by
  have E := decValue bits true
  have B := represented_lt id (decWord bits true)
  rw [decLength] at B
  by_cases K : decBorrow bits true=true
  · simp [H,K,bitN] at E
    omega
  · have K' : decBorrow bits true=false := Bool.eq_false_iff.mpr K
    simp [H,K',bitN] at E
    exact ⟨K',by omega⟩

private theorem count_nonzero (bits : List Bool) {n : ℕ} (H : represented id bits=n+1) :
    bits.any id = true := by
  cases E : bits.any id with
  | true => rfl
  | false => have P := (any_bits bits).mp E; omega


def bodyCost {p : ℕ} [Fact p.Prime] (w : ℕ) : List (ZMod p) → ℕ
  | [] => 0
  | _::cs => ((width p+1)+(w+1)+(w+1))+bodyCost w cs

private def bodyMode {p : ℕ} (cs : List (ZMod p)) : Mode :=
  if cs.isEmpty then .between else .coeff false

private theorem copy_body {σ : Type} (port : TagTick σ) (held : σ) {p : ℕ} [Fact p.Prime]
    (cs : List (ZMod p)) (bits : List Bool) (past tail out : List PackedCell)
    (value : represented id bits=cs.length) :
    execute (tick port) (bodyCost bits.length cs)
      ⟨bodyMode cs,held,⟨past,cs.flatMap scalarFrame++tail⟩,⟨out,[]⟩,
        ⟨[],if cs.isEmpty then [] else bits⟩⟩ =
      (⟨.between,held,⟨(cs.flatMap scalarFrame).reverse++past,tail⟩,
        ⟨(cs.flatMap scalarFrame).reverse++out,[]⟩,⟨[],[]⟩⟩,[]) := by
  induction cs generalizing bits past out with
  | nil => rfl
  | cons x cs ih =>
    let bs := canonicalBits (width p) x.val
    let tail' := cs.flatMap scalarFrame++tail
    let src : PackedHead := ⟨(scalarFrame x).reverse++past,tail'⟩
    let dst : PackedHead := ⟨(scalarFrame x).reverse++out,[]⟩
    let dec := decWord bits true
    have lengthB : bs.length=width p := canonicalBits_length _ _
    have nonempty : bs≠[] := by
      intro E
      rw [E,List.length_nil] at lengthB
      exact Nat.succ_ne_zero _ lengthB.symm
    have A := copy_coeff port held ⟨[],bits⟩ bs past tail' out false (Or.inr nonempty)
    have D := pred_count bits (by simpa only [List.length_cons] using value)
    have B := subtract_count port held (f := tick port) (wrap := id) (fun _ _ => rfl) src dst bits [] true false D.1
    have E : dec.any id = !cs.isEmpty := by
      cases cs with
      | nil => exact (any_bits dec).2 D.2
      | cons a cs => exact count_nonzero dec D.2
    have M : (decWord bits true).length=bits.length := decLength bits true
    have S := return_count port held (f := tick port) (wrap := id) (fun _ _ => rfl) src dst dec.reverse [] cs.isEmpty (by intros; rfl)
    rw [List.length_reverse] at S
    change dec.length=bits.length at M
    rw [M] at S
    simp only [List.reverse_reverse,Bool.false_or,List.append_nil] at B S
    rw [show (decWord bits true).any id= !cs.isEmpty from E,Bool.not_not] at B
    have T := ih dec ((scalarFrame x).reverse++past) ((scalarFrame x).reverse++out) D.2
    rw [M] at T
    rw [show packet bs=scalarFrame x from rfl,lengthB] at A
    simp only [id_eq] at B S
    dsimp only [src,dst,tail',dec] at A B S T
    simp only [bodyMode] at T
    simp only [List.flatMap_cons,bodyCost,bodyMode,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.append_assoc]
    simp only [execute_add,A,B,S,T,List.nil_append,List.reverse_append,List.append_assoc]

def recordBodyCost {p : ℕ} [Fact p.Prime] (cs : List (ZMod p)) : ℕ :=
  let w := width cs.length
  (w+1)+(w+1)+bodyCost w cs

/-- The selected tag stage has already returned the original count. The
subsequent stream path is independent of the tag implementation. -/
theorem append_body {σ : Type} (port : TagTick σ) (held : σ) {p : ℕ} [Fact p.Prime]
    (cs : List (ZMod p)) (nonempty : cs≠[]) (past tail out : List PackedCell) :
    let b := natFrame cs.length++cs.flatMap scalarFrame
    execute (tick port) (recordBodyCost cs)
      ⟨.width false,held,⟨past,b++tail⟩,⟨out,[]⟩,⟨[],[]⟩⟩ =
      (⟨.between,held,⟨b.reverse++past,tail⟩,⟨b.reverse++out,[]⟩,⟨[],[]⟩⟩,[]) := by
  intro b
  let bits := canonicalBits (width cs.length) cs.length
  let tail' := cs.flatMap scalarFrame++tail
  have E : represented id bits=cs.length := readCanonicalBits _ _
    (Nat.lt_pow_succ_log_self (by decide : 1<2) _)
  have lengthB : bits.length=width cs.length := canonicalBits_length _ _
  have B : (false || bits.any id)=true := by
    have pos := List.length_pos_iff.mpr nonempty
    simp only [Bool.false_or]
    exact count_nonzero bits (show represented id bits=(cs.length-1)+1 by omega)
  have A := load_count port held (f := tick port) (wrap := id) (fun _ _ => rfl) bits [] past tail' out false B
  have R := restore_count port held (f := tick port) (wrap := id) (fun _ _ => rfl) ⟨(packet bits).reverse++past,tail'⟩ ⟨(packet bits).reverse++out,[]⟩
    bits.reverse []
  have C := copy_body port held cs bits ((packet bits).reverse++past) tail
    ((packet bits).reverse++out) E
  have N : cs.isEmpty=false := List.isEmpty_eq_false_iff.mpr nonempty
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,lengthB] at A R
  simp only [lengthB,bodyMode,N,Bool.false_eq_true,ite_false] at C
  simp only [id_eq] at A R
  dsimp only [tail'] at A R
  dsimp only [recordBodyCost,b]
  rw [show natFrame cs.length=packet bits from rfl]
  simp only [execute_add,List.append_assoc,A,R,C,List.nil_append,List.reverse_append]


private theorem double_frame {m : ℕ} (hm : 0<m) :
    natFrame (2*m)=.data false::natFrame m := by
  have hi : m<2^(width m) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
  have lo : 2^(Nat.log 2 m)≤m := Nat.pow_log_le_self _ hm.ne'
  have lo' : 2^(Nat.log 2 m+1)≤2*m := by rw [pow_succ]; omega
  have hi' : 2*m<2^((Nat.log 2 m+1)+1) := by
    rw [pow_succ]
    change m<2^(Nat.log 2 m+1) at hi
    omega
  have W : width (2*m)=width m+1 := by
    unfold width
    rw [Nat.log_eq_of_pow_le_of_lt_pow lo' hi']
  have D : canonicalBits (width (2*m)) (2*m)=false::canonicalBits (width m) m := by
    apply sameBits
    · simp [W,canonicalBits_length]
    · have h : 2*m<2^width (2*m) := Nat.lt_pow_succ_log_self (by decide : 1<2) _
      rw [readCanonicalBits _ _ h]
      simp [represented,bitN,readCanonicalBits _ _ hi]
  simp only [natFrame,D]
  rfl

private theorem double_tag_copy {T : Type} {f : T → T × List Bool} {wrap : State Bool → T}
    (follow : Follows inHeader doubleTag f wrap) (bits : List Bool) (past tail out : List PackedCell) :
    execute f (bits.length+1)
      (wrap ⟨.tag,true,⟨past,packet bits++tail⟩,⟨out,[]⟩,⟨[],[]⟩⟩) =
      (wrap ⟨.width false,false,⟨(packet bits).reverse++past,tail⟩,
        ⟨(packet bits).reverse++out,[]⟩,⟨[],[]⟩⟩,[]) := by
  induction bits generalizing past out with
  | nil => exact follow_one follow (by trivial) rfl
  | cons b bs ih =>
    have H : tick doubleTag ⟨.tag,true,⟨past,packet (b::bs)++tail⟩,⟨out,[]⟩,⟨[],[]⟩⟩ =
        (⟨.tag,true,⟨.data b::past,packet bs++tail⟩,⟨.data b::out,[]⟩,⟨[],[]⟩⟩,[]) := rfl
    rw [List.length_cons,follow_next follow H (by trivial)]
    simpa [packet,List.reverse_cons,List.reverse_append,List.map_append,List.map_cons,List.map_nil,
      List.append_assoc] using ih (.data b::past) (.data b::out)

private theorem double_tag (m : ℕ) (pos : 0<m) (past tail out : List PackedCell) :
    execute (tick doubleTag) ((width m+1)+2)
      ⟨.between,false,⟨past,natFrame m++tail⟩,⟨out,[]⟩,⟨[],[]⟩⟩ =
      (⟨.width false,false,⟨(natFrame m).reverse++past,tail⟩,
        ⟨(natFrame (2*m)).reverse++out,[]⟩,⟨[],[]⟩⟩,[]) := by
  let bits := canonicalBits (width m) m
  have L : bits.length=width m := canonicalBits_length _ _
  have ne : bits≠[] := by
    intro N
    rw [N,List.length_nil] at L
    exact Nat.succ_ne_zero _ L.symm
  have F : tick doubleTag ⟨.between,false,⟨past,natFrame m++tail⟩,⟨out,[]⟩,⟨[],[]⟩⟩=
      (⟨.tag,false,⟨past,natFrame m++tail⟩,⟨out,[]⟩,⟨[],[]⟩⟩,[]) := by
    change tick doubleTag ⟨.between,false,⟨past,packet bits++tail⟩,⟨out,[]⟩,⟨[],[]⟩⟩=_
    cases H : bits with
    | nil => exact (ne H).elim
    | cons b bs => simp only [natFrame,← show bits=canonicalBits (width m) m from rfl,H]; rfl
  have G : tick doubleTag ⟨.tag,false,⟨past,natFrame m++tail⟩,⟨out,[]⟩,⟨[],[]⟩⟩=
      (⟨.tag,true,⟨past,natFrame m++tail⟩,⟨.data false::out,[]⟩,⟨[],[]⟩⟩,[]) := by
    change tick doubleTag ⟨.tag,false,⟨past,packet bits++tail⟩,⟨out,[]⟩,⟨[],[]⟩⟩=_
    cases H : bits with
    | nil => exact (ne H).elim
    | cons b bs => simp only [natFrame,← show bits=canonicalBits (width m) m from rfl,H]; rfl
  have B := double_tag_copy (f := tick doubleTag) (wrap := id) (fun _ _ => rfl) bits past tail (.data false::out)
  simp only [id_eq] at B
  rw [L] at B
  rw [next F,next G,double_frame pos]
  simpa only [natFrame,bits,List.reverse_cons,List.append_assoc,List.singleton_append] using B

def doubleCost {p : ℕ} [Fact p.Prime] : List ((ZMod p)[X]×ℕ) → ℕ
  | [] => 1
  | (f,m)::rs => (((width m+1)+2)+recordBodyCost (dense f))+doubleCost rs

/-- All records on the local fence are relayed in their original order.
The count scratch is cleared between records and at the final fence. -/
theorem append_double {p : ℕ} [Fact p.Prime] (rs : List ((ZMod p)[X]×ℕ))
    (positive : ∀ a∈rs,0<a.2) (past out : List PackedCell) :
    let localCells := rs.flatMap factorFrame
    let scaled := (rs.map (fun a => (a.1,2*a.2))).flatMap factorFrame
    execute (tick doubleTag) (doubleCost rs)
      ⟨.between,false,⟨past,localCells⟩,⟨out,[]⟩,⟨[],[]⟩⟩ =
      (⟨.done,false,⟨localCells.reverse++past,[]⟩,⟨scaled.reverse++out,[]⟩,⟨[],[]⟩⟩,[]) := by
  dsimp only
  induction rs generalizing past out with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨f,m⟩ := a
    have H := positive (f,m) List.mem_cons_self
    have hR : ∀ a∈rs,0<a.2 := fun a ha => positive a (List.mem_cons_of_mem _ ha)
    let tail := rs.flatMap factorFrame
    let body := natFrame (dense f).length++(dense f).flatMap scalarFrame
    have A := double_tag m H past (body++tail) out
    have N : dense f≠[] := by
      intro E
      have L := List.length_ofFn (f := fun i : Fin (f.natDegree+1) => f.coeff i)
      change (dense f).length=f.natDegree+1 at L
      simp [E] at L
    have B := append_body (p := p) doubleTag false (dense f) N ((natFrame m).reverse++past)
      tail ((natFrame (2*m)).reverse++out)
    have C := ih hR ((factorFrame (f,m)).reverse++past) ((factorFrame (f,2*m)).reverse++out)
    simp only [doubleCost,List.flatMap_cons,List.map_cons,factorFrame,List.append_assoc]
    simp only [body,tail,List.append_assoc] at A B
    rw [execute_add,execute_add,A]
    simp only [List.nil_append]
    rw [B]
    simp only [List.nil_append]
    simpa only [factorFrame,List.reverse_append,List.append_assoc] using C

namespace ReceiveOne

/-- Only the original prime ruler and routing decision remain parked. -/
structure Ruler where
  modulus : WordHead
  flag : Bool

inductive Machine where
  | header (r : Ruler) (dense : PackedHead) (a : State Bool)
  | body (keepPad : Bool) (r : Ruler) (headerOut : PackedHead) (a : State Bool)
  | separator (keepPad : Bool) (r : Ruler) (headerOut : PackedHead) (a : State Bool)
  | rewind (r : Ruler) (headerOut source dense : PackedHead) (count : WordHead)
  | done (r : Ruler) (headerOut source dense : PackedHead) (count : WordHead)

private def driveHeader (r : Ruler) (dense : PackedHead) (a : State Bool) : Machine × List Bool :=
  let b := tick doubleTag a
  (.header r dense b.1,b.2)

private def driveBody (keepPad : Bool) (r : Ruler) (headerOut : PackedHead) (a : State Bool) : Machine × List Bool :=
  let b := tick doubleTag a
  (.body keepPad r headerOut b.1,b.2)

/-- Receive just one record. After the tag and count, one paid switch
loans the coefficient head. At an odd-prime scalar fence, pad before
the original separator tick, without advancing the source or count. -/
def step : Machine → Machine × List Bool
  | .header r dense a =>
    match a.mode with
    | .coeff false =>
      (.body (r.modulus.rest.head? == some false) r a.out {a with out := dense},[])
    | _ => driveHeader r dense a
  | .body keepPad r headerOut a =>
    match a.mode,a.source.rest,a.out.rest with
    | .between,_,_ => (.rewind r headerOut a.source a.out a.count,[])
    | .coeff true,.sep::_,[] =>
      if keepPad then driveBody keepPad r headerOut a else
        (.separator keepPad r headerOut {a with out := ⟨.data false::a.out.past,[]⟩},[])
    | _,_,_ => driveBody keepPad r headerOut a
  | .separator keepPad r headerOut a => driveBody keepPad r headerOut a
  | .rewind r headerOut source dense count =>
    match dense.past with
    | c::cs => (.rewind r headerOut source ⟨cs,c::dense.rest⟩ count,[])
    | [] => (.done r headerOut source dense count,[])
  | s@(.done ..) => (s,[])

/-- Both destination heads and the count have already been cleared
by their owners. No global seek or source rewind belongs to this step. -/
def start (r : Ruler) (source headerOut dense : PackedHead) (count : WordHead) : Machine :=
  .header r dense ⟨.tag,true,source,headerOut,count⟩

private theorem follows_header (r : Ruler) (dense : PackedHead) :
    Follows inHeader doubleTag step (.header r dense) := by
  rintro ⟨mode,held,source,out,count⟩ h
  cases mode <;> first | rfl | cases h

private theorem follows_body (keepPad : Bool) (r : Ruler) (headerOut : PackedHead) :
    Follows inBody doubleTag step (.body keepPad r headerOut) := by
  rintro ⟨mode,held,⟨past,rest⟩,out,count⟩ h
  cases mode <;> try first | rfl | cases h
  rename_i seen
  cases seen
  · rfl
  · cases rest with
    | nil => rfl
    | cons x xs => cases x <;> first | rfl | cases h

private theorem step_next {a b : Machine} (h : step a=(b,[])) (n : ℕ) :
    execute step (n+1) a=execute step n b := by
  simp only [execute.eq_2,h,List.nil_append]

private theorem pad_bits {p : ℕ} [Fact p.Prime] (a : ZMod p) (keepPad : Bool)
    (hw : width p=rawWidth p+keepPad.toNat) :
    canonicalBits (width p) a.val ++ (if keepPad then [] else [false]) = rawWord a++[false] := by
  cases keepPad with
  | false =>
    have H : width p=rawWidth p := by simpa using hw
    simp [H,rawWord]
  | true =>
    have H : width p=PublicNonmonicPowerIngress.mountedWidth p := hw
    simpa only [ite_true,List.append_nil,H] using (PublicNonmonicPowerIngress.padded_word a).symm

private theorem copy_scalar {p : ℕ} [Fact p.Prime] (keepPad : Bool) (r : Ruler) (headerOut : PackedHead)
    (hw : width p=rawWidth p+keepPad.toNat) (held : Bool)
    (cnt : WordHead) (a : ZMod p) (past tail out : List PackedCell) :
    execute step (width p+(if keepPad then 1 else 2))
      (.body keepPad r headerOut ⟨.coeff false,held,⟨past,scalarFrame a++tail⟩,⟨out,[]⟩,cnt⟩) =
      (.body keepPad r headerOut ⟨.subtract true false,held,⟨(scalarFrame a).reverse++past,tail⟩,
        ⟨(packet (rawWord a++[false])).reverse++out,[]⟩,cnt⟩,[]) := by
  let bs := canonicalBits (width p) a.val
  have B : bs.length=width p := canonicalBits_length _ _
  have N : bs≠[] := by
    intro E
    rw [E,List.length_nil] at B
    exact Nat.succ_ne_zero _ B.symm
  have H := copy_coeff_data doubleTag held (follows_body keepPad r headerOut) cnt bs past tail out false (Or.inr N)
  have S : packet bs=scalarFrame a := rfl
  rw [S,B] at H
  let pad := if keepPad then [] else [false]
  have srcForm : (scalarFrame a).reverse++past = .sep::(bs.map PackedCell.data).reverse++past := by
    rw [← S]
    simp [packet,List.reverse_append]
  have value : bs++pad=rawWord a++[false] := pad_bits a keepPad hw
  have dstForm : (packet (rawWord a++[false])).reverse++out =
      .sep::((pad.map PackedCell.data).reverse++(bs.map PackedCell.data).reverse++out) := by
    rw [← value]
    simp [packet,List.reverse_append,List.map_append,List.append_assoc]
  have last : execute step (if keepPad then 1 else 2)
      (.body keepPad r headerOut ⟨.coeff true,held,⟨(bs.map PackedCell.data).reverse++past,.sep::tail⟩,
        ⟨(bs.map PackedCell.data).reverse++out,[]⟩,cnt⟩) =
      (.body keepPad r headerOut ⟨.subtract true false,held,
        ⟨.sep::(bs.map PackedCell.data).reverse++past,tail⟩,
        ⟨.sep::((pad.map PackedCell.data).reverse++(bs.map PackedCell.data).reverse++out),[]⟩,cnt⟩,[]) := by
    cases keepPad <;> rfl
  rw [execute_add,H,srcForm,dstForm]
  simpa only [List.nil_append] using last


private def paddedBodyCost {p : ℕ} (keepPad : Bool) (w : ℕ) : List (ZMod p) → ℕ
  | [] => 0
  | _::cs => ((width p+(if keepPad then 1 else 2))+(w+1)+(w+1))+paddedBodyCost keepPad w cs

private theorem copy_padded_body {p : ℕ} [Fact p.Prime] (keepPad : Bool)
    (r : Ruler) (headerOut : PackedHead) (hw : width p=rawWidth p+keepPad.toNat)
    (cs : List (ZMod p)) (bits : List Bool) (past tail out : List PackedCell)
    (value : represented id bits=cs.length) :
    execute step (paddedBodyCost keepPad bits.length cs)
      (.body keepPad r headerOut ⟨bodyMode cs,false,⟨past,cs.flatMap scalarFrame++tail⟩,⟨out,[]⟩,
        ⟨[],if cs.isEmpty then [] else bits⟩⟩) =
      (.body keepPad r headerOut ⟨.between,false,⟨(cs.flatMap scalarFrame).reverse++past,tail⟩,
        ⟨(paddedCoefficients cs).reverse++out,[]⟩,⟨[],[]⟩⟩,[]) := by
  induction cs generalizing bits past out with
  | nil => rfl
  | cons x cs ih =>
    let tail' := cs.flatMap scalarFrame++tail
    let src : PackedHead := ⟨(scalarFrame x).reverse++past,tail'⟩
    let dst : PackedHead := ⟨(packet (rawWord x++[false])).reverse++out,[]⟩
    let dec := decWord bits true
    have A := copy_scalar keepPad r headerOut hw false ⟨[],bits⟩ x past tail' out
    have D := pred_count bits (by simpa only [List.length_cons] using value)
    have B := subtract_count doubleTag false (follows_body keepPad r headerOut) src dst bits [] true false D.1
    have E : dec.any id = !cs.isEmpty := by
      cases cs with
      | nil => exact (any_bits dec).2 D.2
      | cons a cs => exact count_nonzero dec D.2
    have M : (decWord bits true).length=bits.length := decLength bits true
    have S := return_count doubleTag false (follows_body keepPad r headerOut) src dst dec.reverse [] cs.isEmpty (by intros; rfl)
    rw [List.length_reverse] at S
    change dec.length=bits.length at M
    rw [M] at S
    simp only [List.reverse_reverse,Bool.false_or,List.append_nil] at B S
    rw [show (decWord bits true).any id= !cs.isEmpty from E,Bool.not_not] at B
    have T := ih dec ((scalarFrame x).reverse++past) ((packet (rawWord x++[false])).reverse++out) D.2
    rw [M] at T
    dsimp only [src,dst,tail',dec] at A B S T
    simp only [bodyMode] at T
    change execute step _ (.body keepPad r headerOut ⟨bodyMode (x::cs),false,
        ⟨past,(scalarFrame x++cs.flatMap scalarFrame)++tail⟩,⟨out,[]⟩,_⟩) =
      (.body keepPad r headerOut ⟨.between,false,⟨(scalarFrame x++cs.flatMap scalarFrame).reverse++past,tail⟩,
        ⟨(packet (rawWord x++[false])++paddedCoefficients cs).reverse++out,[]⟩,⟨[],[]⟩⟩,[])
    simp only [paddedBodyCost,bodyMode,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.append_assoc]
    simp only [execute_add,A,B,S,T,List.nil_append,List.reverse_append,List.append_assoc]

private theorem rewind_dense (r : Ruler) (headerOut source : PackedHead) (count : WordHead)
    (ps rs : List PackedCell) :
    execute step (ps.length+1) (.rewind r headerOut source ⟨ps,rs⟩ count) =
      (.done r headerOut source ⟨[],ps.reverse++rs⟩ count,[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,step_next (show step (.rewind r headerOut source ⟨x::xs,rs⟩ count) =
      (.rewind r headerOut source ⟨xs,x::rs⟩ count,[]) from rfl)]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (x::rs)

def cost {p : ℕ} [Fact p.Prime] (keepPad : Bool) (m : ℕ) (cs : List (ZMod p)) : ℕ :=
  (width m+1)+(width cs.length+1)+(width cs.length+1)+1+
    paddedBodyCost keepPad (width cs.length) cs+1+((paddedCoefficients cs).length+1)

/-- Consume the literal first record, keeping the suffix on the same
source. The two metadata frames and the padded coefficient bank are
real tape writes; only the dense destination is rewound. -/
theorem mounted {p : ℕ} [Fact p.Prime] (r : Ruler)
    (low : (r.modulus.rest.head? == some false)=decide (p=2))
    (g : (ZMod p)[X]) (m : ℕ) (past tail : List PackedCell) :
    let cs := dense g
    ChargedSegment step (start r ⟨past,factorFrame (g,m)++tail⟩ ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      (.done r ⟨(natFrame m++natFrame cs.length).reverse,[]⟩
        ⟨(factorFrame (g,m)).reverse++past,tail⟩ (bank cs) ⟨[],[]⟩)
      [] (cost (decide (p=2)) m cs) := by
  intro cs
  let head := natFrame m++natFrame cs.length
  let headerOut : PackedHead := ⟨head.reverse,[]⟩
  let src : PackedHead := ⟨head.reverse++past,cs.flatMap scalarFrame++tail⟩
  let tag := canonicalBits (width m) m
  let n := canonicalBits (width cs.length) cs.length
  have N : cs≠[] := by
    intro E
    have L : cs.length=g.natDegree+1 := by simp [cs,dense]
    rw [E,List.length_nil] at L
    exact Nat.succ_ne_zero _ L.symm
  have hn : represented id n=cs.length := readCanonicalBits _ _
    (Nat.lt_pow_succ_log_self (by decide : 1<2) _)
  have positive : (false || n.any id)=true := by
    have pos := List.length_pos_iff.mpr N
    simp only [Bool.false_or]
    exact count_nonzero n (show represented id n=(cs.length-1)+1 by omega)
  have A := double_tag_copy (follows_header r ⟨[],[]⟩) tag past
    (natFrame cs.length++cs.flatMap scalarFrame++tail) []
  have B := load_count doubleTag false (follows_header r ⟨[],[]⟩) n []
    ((natFrame m).reverse++past) (cs.flatMap scalarFrame++tail) (natFrame m).reverse false positive
  have E := restore_count doubleTag false (follows_header r ⟨[],[]⟩) src headerOut n.reverse []
  have lengthTag : tag.length=width m := canonicalBits_length _ _
  have lengthN : n.length=width cs.length := canonicalBits_length _ _
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,lengthTag,lengthN] at A B E
  let pad := decide (p=2)
  let a : State Bool := ⟨.coeff false,false,src,headerOut,⟨[],n⟩⟩
  let b : State Bool := {a with out := ⟨[],[]⟩}
  have gate : step (.header r ⟨[],[]⟩ a)=(.body pad r headerOut b,[]) := by
    change (Machine.body (r.modulus.rest.head? == some false) r headerOut b,([] : List Bool)) = _
    rw [low]
  have hw : width p=rawWidth p+pad.toNat := PublicSerialIngress.squarefree_output_width p
  have H := copy_padded_body pad r headerOut hw cs n (head.reverse++past) tail [] hn
  have nempty : cs.isEmpty=false := List.isEmpty_eq_false_iff.mpr N
  simp only [bodyMode,nempty,lengthN,List.append_nil] at H
  let finish : State Bool := ⟨.between,false,⟨(factorFrame (g,m)).reverse++past,tail⟩,
    ⟨(paddedCoefficients cs).reverse,[]⟩,⟨[],[]⟩⟩
  let final := Machine.done r headerOut finish.source (bank cs) ⟨[],[]⟩
  have BB : execute step (width cs.length+1)
      (.header r ⟨[],[]⟩ ⟨.width false,false,⟨(natFrame m).reverse++past,
        (natFrame cs.length++cs.flatMap scalarFrame)++tail⟩,⟨(natFrame m).reverse,[]⟩,⟨[],[]⟩⟩) =
      (.header r ⟨[],[]⟩ ⟨.widthBack,false,src,headerOut,⟨n.reverse,[]⟩⟩,[]) := by
    simpa only [src,headerOut,head,natFrame,n,List.reverse_append,List.append_assoc] using B
  have EE : execute step (width cs.length+1)
      (.header r ⟨[],[]⟩ ⟨.widthBack,false,src,headerOut,⟨n.reverse,[]⟩⟩) =
      (.header r ⟨[],[]⟩ a,[]) := E
  have HH : execute step (paddedBodyCost pad (width cs.length) cs) (.body pad r headerOut b) =
      (.body pad r headerOut finish,[]) := by
    simpa only [a,b,src,head,finish,factorFrame,cs,List.reverse_append,List.append_assoc] using! H
  have G : execute step 1 (.header r ⟨[],[]⟩ a)=(.body pad r headerOut b,[]) := step_next gate 0
  have Q : execute step 1 (.body pad r headerOut finish) =
      (.rewind r headerOut finish.source finish.out ⟨[],[]⟩,[]) := rfl
  have W : execute step ((paddedCoefficients cs).length+1)
      (.rewind r headerOut finish.source finish.out ⟨[],[]⟩)=(final,[]) := by
    simpa only [finish,final,bank,List.reverse_reverse,List.length_reverse,List.append_nil] using
      rewind_dense r headerOut finish.source ⟨[],[]⟩ (paddedCoefficients cs).reverse []
  have AA : execute step (width m+1) (start r ⟨past,factorFrame (g,m)++tail⟩ ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩) =
      (.header r ⟨[],[]⟩ ⟨.width false,false,⟨(natFrame m).reverse++past,
        (natFrame cs.length++cs.flatMap scalarFrame)++tail⟩,⟨(natFrame m).reverse,[]⟩,⟨[],[]⟩⟩,[]) := by
    simpa only [start,factorFrame,cs,natFrame,tag,List.append_assoc] using A
  refine ⟨_,Nat.le_refl _,?_⟩
  change execute step (cost pad m cs) _ = (final,[])
  simp only [cost,execute_add,AA,BB,EE,G,HH,Q,W,List.nil_append]

end ReceiveOne

end PackedRecordRelay

/-- The nonloaned fields of the actual completed local branch. -/
structure ContractedDoubleHold (k : ℕ) where
  pad : Bool
  savedMeta : PublicSerialThirdContinue.Meta k
  extra : PackedHead
  keep : PublicSquarefreeLayerFrame.Keep
  factor : PackedHead
  staleTag : PackedHead
  exit : PublicSerialThirdContinue.WriteExit

private def holdDouble (pad : Bool) (c : PublicSerialThirdContinue.Carry k) : ContractedDoubleHold k :=
  ⟨pad,c.m,c.extra,c.v.keep,c.v.z,c.v.tags,c.exit⟩

inductive ContractedDouble (C k : ℕ) (live : Lanes) where
  | prior (s : ContractedOrdinary C k live)
  | seek (pad : Bool) (c : PublicSerialThirdContinue.Carry k) (out : PackedHead)
  | relay (h : ContractedDoubleHold k) (s : PackedRecordRelay.State Bool)

private def doubleInlet {live : Lanes} :
    ContractedOrdinary C k live → Option (ContractedDouble C k live)
  | .ordinary pad earlier (.innerComplete carry) =>
    if PublicSerialIngress.squarefreeKeepPad carry.v.keep.row
    then some (.seek pad carry earlier) else none
  | _ => none

/-- Only the absorbed binary-field completion opens the two real
output heads. The original controller on every other branch is unchanged. -/
def contractedDoubleTick (live : Lanes) :
    ContractedDouble C k live → ContractedDouble C k live × List Bool
  | .prior s =>
    match doubleInlet s with
    | some q => (q,[])
    | none => let q := contractedOrdinaryTick live s; (.prior q.1,q.2)
  | .seek pad c out =>
    match out.rest with
    | a::as => (.seek pad c ⟨a::out.past,as⟩,[])
    | [] => (.relay (holdDouble pad c) ⟨.between,false,c.v.block,out,c.v.count⟩,[])
  | .relay h s =>
    let q := PackedRecordRelay.tick PackedRecordRelay.doubleTag s
    (.relay h q.1,q.2)

private theorem on_double_relay (live : Lanes) (h : ContractedDoubleHold k)
    (s : PackedRecordRelay.State Bool) (n : ℕ) :
    execute (contractedDoubleTick (C := C) live) n (.relay h s) =
      let q := execute (PackedRecordRelay.tick PackedRecordRelay.doubleTag) n s
      (.relay h q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,contractedDoubleTick,ih]

private theorem seek_double (live : Lanes) (pad : Bool) (c : PublicSerialThirdContinue.Carry k)
    (before past : List PackedCell) :
    execute (contractedDoubleTick (C := C) live) (before.length+1) (.seek pad c ⟨past,before⟩) =
      (.relay (holdDouble pad c) ⟨.between,false,c.v.block,⟨before.reverse++past,[]⟩,c.v.count⟩,[]) := by
  induction before generalizing past with
  | nil => rfl
  | cons a as ih =>
    have H : contractedDoubleTick (C := C) live (.seek pad c ⟨past,a::as⟩)=
        (.seek pad c ⟨a::past,as⟩,[]) := rfl
    rw [List.length_cons,execute.eq_2]
    simp only [H,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append]

/-- Consume the actual completed output on the original two heads.
The receiver uses the exact finished coefficient count, not a new
scratch lane. The charge includes one old-prefix seek, not a rewind. -/
theorem contracted_complete_double (live : Lanes)
    {start : ContractedOrdinary C k live} (pad : Bool) (earlier : PackedHead)
    (c : PublicSerialThirdContinue.Carry k)
    (O : Ports) (l : Layout) (i : ℕ) (before : List PackedCell)
    (rs : List ((ZMod 2)[X]×ℕ)) (tags : ∀ a∈rs,0<a.2) (events : List Bool) (t : ℕ)
    (run : ChargedSegment (contractedOrdinaryTick live) start
      (.ordinary pad earlier (.innerComplete c)) events t)
    (row : c.v.keep.row=bankRow (p := 2) O l i)
    (prev : earlier=⟨[],before⟩) (localWord : c.v.block=⟨[],rs.flatMap factorFrame⟩)
    (count : c.v.count=⟨[],[]⟩) :
    let scaled := (rs.map (fun a => (a.1,2*a.2))).flatMap factorFrame
    ChargedSegment (contractedDoubleTick live) (.prior start)
      (.relay (holdDouble pad c) ⟨.done,false,⟨(rs.flatMap factorFrame).reverse,[]⟩,
        ⟨scaled.reverse++before.reverse,[]⟩,⟨[],[]⟩⟩) events
      (t+1+(before.length+1)+PackedRecordRelay.doubleCost rs) := by
  let stop : ContractedOrdinary C k live := .ordinary pad earlier (.innerComplete c)
  let test (s : ContractedOrdinary C k live) := (doubleInlet s).isSome
  have idle (s : ContractedOrdinary C k live) (H : test s=true) :
      contractedOrdinaryTick live s=(s,[]) := by
    cases s with
    | ordinary _ _ s => cases s <;> first | rfl | simp [test,doubleInlet] at H
    | front _ _ | prepare _ _ | reset _ _ => simp [test,doubleInlet] at H
  have go (s : ContractedOrdinary C k live) (H : test s=false) :
      contractedDoubleTick live (.prior s)=
        (.prior (contractedOrdinaryTick live s).1,(contractedOrdinaryTick live s).2) := by
    cases D : doubleInlet s with
    | none => simp [contractedDoubleTick,D]
    | some _ => simp [test,D] at H
  obtain ⟨n,hn,N⟩ := run
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch test
    (contractedOrdinaryTick live) (contractedDoubleTick live) ContractedDouble.prior idle go n start stop events N
  have front : ChargedSegment (contractedDoubleTick live) (.prior start) (.prior stop) events t :=
    ⟨j,hj.trans hn,J⟩
  have p2 : PublicSerialIngress.squarefreeKeepPad c.v.keep.row=true := by rw [row];rfl
  have gate : ChargedSegment (contractedDoubleTick (C := C) live) (.prior stop) (.seek pad c earlier) [] 1 :=
    ⟨1,by decide,by simp [execute,contractedDoubleTick,stop,doubleInlet,p2]⟩
  have seek : ChargedSegment (contractedDoubleTick (C := C) live) (.seek pad c earlier)
      (.relay (holdDouble pad c) ⟨.between,false,c.v.block,⟨before.reverse,[]⟩,c.v.count⟩)
      [] (before.length+1) := ⟨_,Nat.le_refl _,by
    simpa only [prev,List.append_nil] using seek_double live pad c before []⟩
  let scaled := (rs.map (fun a => (a.1,2*a.2))).flatMap factorFrame
  have write : ChargedSegment (contractedDoubleTick (C := C) live)
      (.relay (holdDouble pad c) ⟨.between,false,c.v.block,⟨before.reverse,[]⟩,c.v.count⟩)
      (.relay (holdDouble pad c) ⟨.done,false,⟨(rs.flatMap factorFrame).reverse,[]⟩,
        ⟨scaled.reverse++before.reverse,[]⟩,⟨[],[]⟩⟩) [] (PackedRecordRelay.doubleCost rs) := by
    refine ⟨_,Nat.le_refl _,?_⟩
    rw [on_double_relay,localWord,count]
    have K := PackedRecordRelay.append_double rs tags [] before.reverse
    simp only [List.append_nil] at K
    rw [K]
  simpa only [List.append_nil,scaled] using ((front.join gate).join seek).join write

/-- Actual ordinary emitted tags are positive, independently of the
later writer selected to rescale them. -/
theorem initialOrdinaryTagsPositive {p : ℕ} [Fact p.Prime] (fs : List (ZMod p)) :
    let n := squarefreeInitialize p (ofDense (fs++[1])) (PublicSquarefreeDivision.monic_dense fs)
    let inner := squarefreeInner n.w n.c 1 n.w_monic n.c_monic
    ∀ v ∈ inner.emitted, 0 < v.2 := by
  intro n inner v hv
  obtain ⟨monic,notOne⟩ := inner.emitted_monic v hv
  have degree : 0<v.1.natDegree := by
    by_contra! h
    exact notOne (Polynomial.eq_one_of_monic_natDegree_zero monic (Nat.eq_zero_of_le_zero h))
  obtain ⟨q,hq,dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos degree
  have small : multiplicity q n.w≤1 := by rw [n.w_multiplicity q hq]; split <;> omega
  have tag := inner.tags q hq.prime small v hv dvd
  omega

/-- The same raw entry with its original fixed startup reserve, for
a consumer borrowing the completed ordinary output. -/
abbrev rawContractedOrdinaryStart {live : Lanes} (modulus raw : List Bool)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k) : ContractedOrdinary C k live :=
  .front ⟨[],[]⟩ (.prior (.inl (.inl (rawOrdinaryStart (C := C) modulus raw a b work))))

/-- The actual raw nonunit-contracted observation supplies both heads
and the returned blank count. Only an observed complete branch obtains
the scaled append; a further residual is not called a complete output. -/
theorem serial_raw_contracted_complete_double (live : Lanes)
    (hC : 1 ≤ C) (pre : List (ZMod 2)) (lead : ZMod 2) (h : 2 ≤ pre.length) (hl : lead≠0)
    (positive : 0 < (ofDense (PublicHigherDerivativeGuard.normalizedCoeffs pre lead)).derivative.natDegree)
    (a b : BaseBitPair) (work : PublicHigherCutoffOperands.Work k)
    (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (work.pair j) ⟨[],[]⟩)
    (hWork : live.work=⟨[],[]⟩) (hCap : live.cap=⟨[],[]⟩)
    (hBank : live.bank=PublicRemainderSecond.blank)
    (contractedPositive : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize 2 (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      0 < (Polynomial.contract 2 sem.residual).derivative.natDegree)
    (contractedNonunit : let pre' := PublicQuotientRaw.normPrefix pre lead
      let init := squarefreeInitialize 2 (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
      let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
      let F := Polynomial.contract 2 sem.residual
      normalize (EuclideanDomain.gcd F F.derivative)≠1) :
    let modulus := canonicalBits (rawWidth 2+1) 2
    let raw := PublicQuotientRaw.raw pre lead
    let pre' := PublicQuotientRaw.normPrefix pre lead
    let init := squarefreeInitialize 2 (ofDense (pre'++[1])) (PublicSquarefreeDivision.monic_dense pre')
    let sem := squarefreeInner init.w init.c 1 init.w_monic init.c_monic
    let start := ContractedOrdinary.front ⟨[],[]⟩
      (.prior (.inl (.inl (rawOrdinaryStart (C := C) modulus raw a b work))))
    ∃ (e : List Bool) (r₀ : Row) (old : PublicSerialThirdContinue.Carry k) (fs : List (ZMod 2))
      (last : PublicSerialThirdContinue.State C k) (carry : PublicSerialThirdContinue.Carry k)
      (events : List Bool) (cap : ℕ),
      let F := ofDense (fs++[1])
      let n := squarefreeInitialize 2 F (PublicSquarefreeDivision.monic_dense fs)
      let inner := squarefreeInner n.w n.c 1 n.w_monic n.c_monic
      let before := sem.emitted.flatMap factorFrame
      let scaled := (inner.emitted.map (fun a => (a.1,2*a.2))).flatMap factorFrame
      PublicHigherDerivativeRoute.Origin pre lead e r₀ ∧ F=Polynomial.contract 2 sem.residual ∧
      ChargedSegment (contractedOrdinaryTick live) start
        (.ordinary old.m.pad (residualKeep old.v).block last) events cap ∧
      (last=.innerComplete carry → inner.residual=1 ∧
        ChargedSegment (contractedDoubleTick live) (.prior start)
          (.relay (holdDouble old.m.pad carry)
            ⟨.done,false,⟨(inner.emitted.flatMap factorFrame).reverse,[]⟩,
              ⟨scaled.reverse++before.reverse,[]⟩,⟨[],[]⟩⟩) events
          (cap+1+(before.length+1)+PackedRecordRelay.doubleCost inner.emitted)) := by
  intro modulus raw pre' init sem start
  obtain ⟨e,r₀,old,fs,last,carry,l,i,events,cap,origin,earlier,root,_,run,row,blocks,_,shape⟩ :=
    serial_raw_contracted_ordinary live hC pre lead h hl positive a b work X Y B hWork hCap hBank
      contractedPositive contractedNonunit
  let F := ofDense (fs++[1])
  let n := squarefreeInitialize 2 F (PublicSquarefreeDivision.monic_dense fs)
  let inner := squarefreeInner n.w n.c 1 n.w_monic n.c_monic
  let O := PublicQuotientRaw.rawPorts pre lead e r₀.master
  let kept := rootPorts O (residualKeep old.v).original
  refine ⟨e,r₀,old,fs,last,carry,events,cap,origin,root,run,?_⟩
  intro complete
  rcases shape with ⟨_,residual,_,count,_⟩ | ⟨cs,done,_,_,_⟩
  · have tags := initialOrdinaryTagsPositive fs
    rw [complete] at run
    exact ⟨residual,contracted_complete_double live old.m.pad (residualKeep old.v).block carry kept l i
      (sem.emitted.flatMap factorFrame) inner.emitted tags events cap run row earlier blocks count⟩
  · rw [complete] at done
    cases done

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualContinue

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualContinue.PackedRecordRelay

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec

/-- Inclusive of a tag stage's entry tick, body/count work and final EOF. -/
def appendCost {p : ℕ} [Fact p.Prime] (tagCost : ℕ → ℕ) :
    List ((ZMod p)[X] × ℕ) → ℕ
  | [] => 1
  | (f,m)::rs => (tagCost m + recordBodyCost (dense f)) + appendCost tagCost rs

/-- One tag port is borrowed for every record; the common body leaves its
returned owner untouched. The initial and final packed fences are explicit. -/
theorem append_records {σ : Type} (port : TagTick σ) (ok : σ → Prop)
    (scale tagCost : ℕ → ℕ)
    (tag : ∀ held, ok held → ∀ m : ℕ, 0 < m → ∀ past tail out : List PackedCell,
      ∃ next, ok next ∧
        ChargedSegment (tick port)
          ⟨.between,held,⟨past,natFrame m++tail⟩,⟨out,[]⟩,⟨[],[]⟩⟩
          ⟨.width false,next,⟨(natFrame m).reverse++past,tail⟩,
            ⟨(natFrame (scale m)).reverse++out,[]⟩,⟨[],[]⟩⟩ [] (tagCost m))
    {p : ℕ} [Fact p.Prime] (rs : List ((ZMod p)[X] × ℕ))
    (positive : ∀ a∈rs, 0 < a.2) (held : σ) (ready : ok held) (past out : List PackedCell) :
    let localCells := rs.flatMap factorFrame
    let scaled := (rs.map (fun a => (a.1,scale a.2))).flatMap factorFrame
    ∃ next, ok next ∧
      ChargedSegment (tick port) ⟨.between,held,⟨past,localCells⟩,⟨out,[]⟩,⟨[],[]⟩⟩
        ⟨.done,next,⟨localCells.reverse++past,[]⟩,⟨scaled.reverse++out,[]⟩,⟨[],[]⟩⟩
        [] (appendCost tagCost rs) := by
  dsimp only
  induction rs generalizing held past out with
  | nil => exact ⟨held,ready,1,Nat.le_refl 1,rfl⟩
  | cons a rs ih =>
    obtain ⟨f,m⟩ := a
    have H := positive (f,m) List.mem_cons_self
    have hR : ∀ a∈rs,0<a.2 := fun a ha => positive a (List.mem_cons_of_mem _ ha)
    let tail := rs.flatMap factorFrame
    let body := natFrame (dense f).length++(dense f).flatMap scalarFrame
    obtain ⟨next,hnext,A⟩ := tag held ready m H past (body++tail) out
    have N : dense f≠[] := by
      intro E
      have L := List.length_ofFn (f := fun i : Fin (f.natDegree+1) => f.coeff i)
      change (dense f).length=f.natDegree+1 at L
      simp [E] at L
    let src := (natFrame m).reverse++past
    let dst := (natFrame (scale m)).reverse++out
    have B : ChargedSegment (tick port)
        ⟨.width false,next,⟨src,body++tail⟩,⟨dst,[]⟩,⟨[],[]⟩⟩
        ⟨.between,next,⟨body.reverse++src,tail⟩,⟨body.reverse++dst,[]⟩,⟨[],[]⟩⟩
        [] (recordBodyCost (dense f)) :=
      ⟨_,Nat.le_refl _,append_body port next (dense f) N src tail dst⟩
    obtain ⟨z,hz,D⟩ := ih hR next hnext (body.reverse++src) (body.reverse++dst)
    refine ⟨z,hz,?_⟩
    simpa only [appendCost,List.flatMap_cons,List.map_cons,factorFrame,List.append_assoc,
      List.reverse_append,List.nil_append,body,tail,src,dst] using (A.join B).join D

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualContinue.PackedRecordRelay
