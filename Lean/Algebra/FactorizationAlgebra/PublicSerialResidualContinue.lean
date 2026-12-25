import FactorizationAlgebra.PublicSerialResidualCross
import FactorizationAlgebra.PublicQuotientRaw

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

theorem Retired.count_blank {live : Lanes} {v : SerialPark k} {h : Held}
    (R : Retired C live v h) : h.count = ⟨[],[]⟩ := by cases R; assumption

abbrev Park (k : ℕ) := SerialPark k × PackedHead × PackedHead
private def keepOnly (v : SerialPark k) (h : Held) : Park k := (v,h.original,h.block)

inductive State (C k : ℕ) (live : Lanes) where
  | opening (v : SerialPark k) (h : Held) (permit : Retired C live v h)
      (r : Row) (g x : PackedHead) (b : WordHead)
  | deciding (v : SerialPark k) (h : Held) (permit : Retired C live v h)
      (q : PublicRemainderDecision.State)
  | spare (park : Park k) (q : PublicRemainderDecision.State)
      (tags : PackedHead) (count : WordHead) (s : Wipe PackedCell)
  | tags (park : Park k) (q : PublicRemainderDecision.State)
      (target : PackedHead) (count : WordHead) (s : Wipe PackedCell)
  | chain (park : Park k) (s : PublicEuclidChain.State)
  | refused (park : Park k) (q : PublicRemainderDecision.State) (w : Workspace)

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
  | .opening v h permit r g x b =>
      (.deciding v h permit (PublicRemainderSettle.admit r g x b),[])
  | .deciding v h permit q =>
      if decisionReady q then (beginReclaim v h q live,[])
      else let u := PublicRemainderDecision.tick q; (.deciding v h permit u.1,u.2)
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
    (permit : Retired C live v h) (q : PublicRemainderDecision.State)
    (s : PublicRemainderSettle.State) (ready : decisionReady q=true)
    (exit : afterTags (C := C) (keepOnly v h) q ⟨[],[]⟩ ⟨[],[]⟩ ⟨.done,[],[]⟩ live =
      .chain (keepOnly v h) (.remainder (.upstream s))) :
    ChargedSegment (tick live) (.deciding v h permit q)
      (.chain (v,h.original,h.block) (.remainder (.upstream s))) [] (reclaimBudget h) := by
  let park := keepOnly v h
  have E := permit.count_blank
  have A : ChargedSegment (tick live) (.deciding v h permit q)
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
theorem settle_ready (live : Lanes) (v : SerialPark k) (h : Held)
    (permit : Retired C live v h) (tag : PublicRemainderDecision.Tag)
    (r : Row) (g x : PackedHead) (b : WordHead) :
    ChargedSegment (tick live) (.deciding v h permit (.ready tag r g x b))
      (.chain (v,h.original,h.block) (.remainder (.upstream (.ready tag r g x b PublicRemainderSecond.blank))))
      [] (reclaimBudget h) :=
  settle_classified live v h permit _ _ rfl rfl

private theorem classify_prefix (live : Lanes) (v : SerialPark k) (h : Held)
    (permit : Retired C live v h) (r : Row) (g x : PackedHead) (b : WordHead)
    (q : PublicRemainderDecision.State) (n : ℕ)
    (H : ChargedSegment PublicRemainderDecision.tick (.prior (.ready r g x b)) q [] n)
    (different : q ≠ .prior (.ready r g x b)) :
    ChargedSegment (tick live) (.opening v h permit r g x b) (.deciding v h permit q) [] n := by
  obtain ⟨j,hj,J⟩ := H
  cases j with
  | zero => exact (different (congrArg Prod.fst J).symm).elim
  | succ j =>
    let a := PublicRemainderSettle.admit r g x b
    have e : PublicRemainderDecision.tick (.prior (.ready r g x b)) = (a,[]) := rfl
    simp only [execute.eq_2,e,List.nil_append] at J
    have A : ChargedSegment (tick live) (.opening v h permit r g x b)
        (.deciding v h permit a) [] 1 := ⟨1,by decide,rfl⟩
    obtain ⟨m,hm,K⟩ := PublicHigherCutoffFourth.before_switch
      decisionReady PublicRemainderDecision.tick (tick live) (State.deciding v h permit)
      (fun z hz => by cases z <;> first | rfl | cases hz)
      (fun z hz => by simp only [tick,hz,Bool.false_eq_true,ite_false]) j a q [] J
    have B : ChargedSegment (tick live) (.deciding v h permit a)
        (.deciding v h permit q) [] j := ⟨m,hm,K⟩
    obtain ⟨u,hu,E⟩ := A.join B
    exact ⟨u,by omega,by simpa only [List.nil_append] using E⟩

section Field
variable {p : ℕ} [Fact p.Prime]

/-- Classify the genuine cross result once. The nonzero branch pays the exact
retirement and reaches the existing upstream Euclid entry. The zero receipt
ends at the real classified control, before any reclamation. -/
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
  · have S := classify_prefix live v h permit r g (bank cs) f _ _ J (by intro Z; cases Z)
    exact Or.inl ⟨zero,by simpa only [Nat.zero_add,r,g,f,bank] using S⟩
  · have S := classify_prefix live v h permit r g (bank cs) f _ _ J (by intro Z; cases Z)
    let t := if (ofDense cs).natDegree < (ofDense (gs++[b])).natDegree
      then PublicRemainderDecision.Tag.smaller else .again
    have T := settle_ready live v h permit t r g (bank (pre++[a])) f
    exact Or.inr ⟨nz,pre,a,j,ha,rows,
      by simpa only [Nat.zero_add,List.nil_append,r,g,f,bank] using S.join T,read⟩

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
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized stop (ofDense (gs++[b])) := by
  dsimp only
  let r := bankRow (p := p) (rootPorts O root) l i
  let g := bank (gs++[b])
  let f : WordHead := ⟨[],canonicalBits (PublicQuotientRaw.width p) b.val⟩
  let z : PublicRemainderSettle.State := .zero r g ⟨[],[]⟩ f PublicRemainderSecond.blank
  have A := settle_classified live v h permit (.zero r g ⟨[],[]⟩ f) z rfl rfl
  have B : ChargedSegment (tick (C := C) live)
      (.chain (v,h.original,h.block) (.remainder (.upstream z)))
      (.chain (v,h.original,h.block) (.done (.divisor r g ⟨[],[]⟩ f PublicRemainderSecond.blank)))
      [] 2 := ⟨2,by decide,rfl⟩
  exact ⟨by simpa only [List.nil_append] using A.join B,.divisor l i gs b hg hb⟩

/-- The same mounted classifier and paid cleanup reach the common Euclid
done interface in the zero branch, with the original normalized-gcd value. -/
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
      normalize (ofDense (gs++[b]))=T := by
  dsimp only
  cases cross_to_settle live v h permit O l i ps gs cs b hb ne with
  | inl Z =>
    obtain ⟨_,H⟩ := Z
    obtain ⟨J,phys⟩ := finish_classified_zero live v h permit O (bank ps) l i gs b hg hb
    have width : PublicQuotientRaw.width p = PublicRemainderDecision.mountedWidth p := rfl
    exact ⟨by simpa only [List.nil_append,Nat.add_assoc,rootPorts,restartRow,bankRow,width] using H.join J,
      phys,by simpa only [zero,EuclideanDomain.gcd_zero_right] using target⟩
  | inr N => exact (N.1 zero).elim

/-- The nonzero cross-result branch reaches the original bounded Euclid stop
on one tick function, without a second classification or external mounting.
The degree-span bound is the caller's, before trimming. -/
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
      PublicEuclidChain.Physical O'.word O'.fixed O'.original O'.normalized z F ∧ normalize F=T := by
  dsimp only
  have ne : cs≠[] := by intro e; subst cs; exact nz rfl
  cases cross_to_settle live v h permit O l i ps gs cs b hb ne with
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
  obtain ⟨gs,b,finish,budget,hb,D,T,U⟩ := from_contracted_regular live (.prior (.prior s)) v
    (residualKeep old) O l i (cs++[1]) ys a hist auth regular out _ Hrun
  rw [← words] at D U
  have permit : Retired C live v (hold (residualKeep old)) :=
    .fromUnit (p := p) s old _ _ out _ retired count S
  exact ⟨old,l,i,_,gs,b,finish,budget,layout,retired,count,original,emit,S,permit,read,power,hb,D,T,U⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualCross
