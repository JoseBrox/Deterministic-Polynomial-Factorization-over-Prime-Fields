import FactorizationAlgebra.PublicSerialSecondLayer

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialThirdAdmission

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicEuclidRotation (Scan ShapeMode shapeTick shapeCost)
open PublicQuotientComplete (Ports Terminal bank bankRow saved oneWord)
open PublicRemainderSettle (wipeCost)
open ConductorLiveAccumulation (Layout)
open PublicSquarefreeGcd (virgin InnerAdmission)
open PublicSquarefreeLayerTwo (hold)
open PublicSquarefreeBlockCodec (words tagBits blockCost tapeBlockMode)
set_option autoImplicit false
variable {C k : ℕ}

abbrev Frame := PublicSquarefreeLayerFrame.Result

inductive State (C k : ℕ) where
  | prior (s : PublicSerialSecondLayer.State C k)
  | inspect (mode : ShapeMode) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (pad : Bool) (retired : PackedHead) (v : Frame)
  | next (s : PublicSerialNextLayer.State C k)
  | tail (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (pad : Bool) (retired : PackedHead) (v : Frame)
  | finish (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (pad : Bool) (oldTags : PackedHead)
      (s : PublicSquarefreeLayerTwoWire.State)
  | refused (v : Frame)

private def inlet : PublicSerialSecondLayer.State C k → Option (State C k)
  | .emit wire flag d w z pad retired (.ready v) =>
    if virgin retired && v.tags.rest.isEmpty && PublicSquarefreeLayerTwo.preflight v then
      some (.inspect (.first false) wire flag d w z pad retired v)
    else none
  | _ => none

private def onLane (v : Frame) (p : PackedHead) : Frame :=
  {v with keep := {v.keep with nextC := p}}

private def afterInspect (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (pad : Bool) (retired : PackedHead)
    (v : Frame) (s : Scan) : State C k :=
  let v := onLane v s.lane
  match s.mode with
  | .done .positive => .next (.prep wire flag d w z pad
      (.wipeTag ⟨.erase,v.tags.past,[]⟩ (hold v) v.z) retired)
  | .done .singleton => .tail wire flag d w z pad retired v
  | .done .bad => .refused v
  | m => .inspect m wire flag d w z pad retired v

def terminalPark (v : Frame) : PublicSquarefreeLayerFrame.Keep :=
  ⟨v.keep.row,v.z,v.keep.b,v.keep.nextC,v.keep.spare⟩

/-- After the real second-layer emitter the old multiplicity packet has
no unread suffix. Reclaim it without rerunning the fixed tag decoder. -/
def tick (live : Lanes) : State C k → State C k × List Bool
  | .prior s =>
    match inlet s with
    | some v => (v,[])
    | none => let q := PublicSerialSecondLayer.tick live s; (.prior q.1,q.2)
  | .inspect m wire flag d w z pad retired v =>
    match m with
    | .done _ => (afterInspect wire flag d w z pad retired v ⟨m,v.keep.nextC⟩,[])
    | _ =>
      let q := shapeTick ⟨m,v.keep.nextC⟩
      (.inspect q.1.mode wire flag d w z pad retired (onLane v q.1.lane),q.2)
  | .next s => let q := PublicSerialNextLayer.tick live s; (.next q.1,q.2)
  | .tail wire flag d w z pad retired v =>
    if virgin retired then
      (.finish wire flag d w z pad v.tags
        (.tag ⟨.twoHigh,⟨[.data true],[]⟩⟩ (terminalPark v) v.keep.y v.block v.count),[])
    else (.refused v,[])
  | .finish wire flag d w z pad oldTags s =>
    let q := PublicSquarefreeLayerTwoWire.tickMode pad s
    (.finish wire flag d w z pad oldTags q.1,q.2)
  | s@(.refused _) => (s,[])

private theorem ready_prior (live : Lanes) (s : PublicSerialSecondLayer.State C k)
    (H : (inlet s).isSome = true) : PublicSerialSecondLayer.tick live s = (s,[]) := by
  cases s with
  | prior _ => simp [inlet] at H
  | quotient _ _ _ _ _ _ _ _ => simp [inlet] at H
  | emit _ _ _ _ _ _ _ s => cases s <;> first | rfl | simp [inlet] at H

private def shapeReady (s : Scan) : Bool :=
  match s.mode with | .done _ => true | _ => false

private theorem inspect_from (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool) (retired : PackedHead)
    (v : Frame) (a b : Scan) (n : ℕ)
    (E : execute shapeTick n a=(b,[])) (B : shapeReady b=true) :
    ChargedSegment (tick (C := C) live)
      (.inspect a.mode wire flag d w z pad retired (onLane v a.lane))
      (afterInspect wire flag d w z pad retired v b) [] (n+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged shapeTick shapeReady
    (fun s => State.inspect (C := C) s.mode wire flag d w z pad retired (onLane v s.lane))
    (afterInspect wire flag d w z pad retired v) ?_ ?_ ?_ n a b [] E B
  all_goals
    rintro ⟨m,ps⟩ H
    cases m <;> first | rfl | cases H

private theorem on_next (live : Lanes) (s : PublicSerialNextLayer.State C k) (t : ℕ) :
    execute (tick live) t (.next s) =
      let q := execute (PublicSerialNextLayer.tick live) t s
      (.next q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

private theorem inspect_second (live : Lanes)
    (s : PublicSerialSecondLayer.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (v : Frame) (pre : PublicSquarefreeLayerTwo.preflight v=true) (T : v.tags.rest=[])
    (out : List Bool) (t n : ℕ) (b : Scan)
    (H : ChargedSegment (PublicSerialSecondLayer.tick live) s
      (.emit wire flag d w z pad ⟨[],[]⟩ (.ready v)) out t)
    (E : execute shapeTick n ⟨.first false,v.keep.nextC⟩=(b,[]))
    (B : shapeReady b=true) :
    ChargedSegment (tick live) (.prior s)
      (afterInspect wire flag d w z pad ⟨[],[]⟩ v b) out (t+1+(n+1)) := by
  let stop : PublicSerialSecondLayer.State C k := .emit wire flag d w z pad ⟨[],[]⟩ (.ready v)
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨m,hm,M⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (inlet s).isSome) (PublicSerialSecondLayer.tick live) (tick live)
    State.prior (ready_prior live) (fun s hs => by cases D : inlet s with
      | none => simp [tick,D]
      | some x => simp [D] at hs) j s stop out J
  have front : ChargedSegment (tick live) (.prior s) (.prior stop) out t := ⟨m,hm.trans hj,M⟩
  have gate : ChargedSegment (tick (C := C) live) (.prior stop)
      (.inspect (.first false) wire flag d w z pad ⟨[],[]⟩ v) [] 1 :=
    ⟨1,by decide,by simp [execute,tick,inlet,stop,T,pre,virgin]⟩
  have I := inspect_from (C := C) live wire flag d w z pad ⟨[],[]⟩ v
    ⟨.first false,v.keep.nextC⟩ b n E B
  simpa only [onLane,List.append_nil] using ((front.join gate).join I)

private theorem on_finish (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (pad : Bool) (tags : PackedHead) (s : PublicSquarefreeLayerTwoWire.State) (n : ℕ) :
    execute (tick (C := C) live) n (.finish wire flag d w z pad tags s) =
      let q := execute (PublicSquarefreeLayerTwoWire.tickMode pad) n s
      (.finish wire flag d w z pad tags q.1,q.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

/-- At the real second return the retained residual is one. Emit the
live positive retained factor without starting another GCD. -/
theorem finish_from_second {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialSecondLayer.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (pad : Bool) (hw : width p=rawWidth p+pad.toNat)
    (v : Frame) (before : List PackedCell) (ys : List (ZMod p)) (yp : ys ≠ [])
    (Y : v.keep.y=bank (ys++[1])) (Cs : v.keep.nextC=bank ([1] : List (ZMod p)))
    (rew : v.block=⟨[],before⟩) (count : v.count=⟨[],[]⟩)
    (pre : PublicSquarefreeLayerTwo.preflight v=true) (T : v.tags.rest=[])
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialSecondLayer.tick live) s
      (.emit wire flag d w z pad ⟨[],[]⟩ (.ready v)) out t) :
    let ws := words (ys++[1])
    let output := before++factorFrame (ofDense (ys++[1]),3)
    let r : Frame := ⟨terminalPark v,v.keep.y,⟨(natFrame 3).reverse,[]⟩,⟨[],output⟩,⟨[],[]⟩⟩
    ChargedSegment (tick live) (.prior s)
      (.finish wire flag d w z pad v.tags (.ready r)) out
      ((t+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1))+8+
        ((before.length+1)+(blockCost (tagBits 3) ws+
          ((before++tapeBlockMode pad 3 ws).length+1)+1))) ∧
    0 < (ofDense (ys++[1])).natDegree := by
  dsimp only
  let fin : Scan := ⟨.done .singleton,v.keep.nextC⟩
  have E : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p))
      ⟨.first false,v.keep.nextC⟩=(fin,[]) := by
    have can := PublicHigherDerivativeTrim.canonical_kept [] (1 : ZMod p) one_ne_zero
    simpa [fin,Cs,PublicSquarefreeDisposition.useFirst] using
      (PublicSquarefreeLayerFrame.canonical_word_view ([1] : List (ZMod p)) can).1
  have H' : ChargedSegment (tick live) (.prior s)
      (.tail wire flag d w z pad ⟨[],[]⟩ v) out
        (t+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)) := by
    simpa [afterInspect,onLane,fin] using
      inspect_second live s wire flag d w z pad v pre T out t _ fin H E rfl
  have S : ChargedSegment (tick (C := C) live) (.tail wire flag d w z pad ⟨[],[]⟩ v)
      (.finish wire flag d w z pad v.tags
        (.seek (terminalPark v) v.keep.y ⟨[],natFrame 3⟩ v.block v.count)) [] 8 :=
    ⟨8,by decide,rfl⟩
  have can := PublicHigherDerivativeTrim.canonical_kept ys (1 : ZMod p) one_ne_zero
  have W := PublicSquarefreeLayerTwoWire.append_from_seek pad hw (terminalPark v) 3 before (ys++[1]) can
  obtain ⟨j,J,K⟩ := W
  have A : ChargedSegment (tick (C := C) live)
      (.finish wire flag d w z pad v.tags
        (.seek (terminalPark v) v.keep.y ⟨[],natFrame 3⟩ v.block v.count))
      (.finish wire flag d w z pad v.tags
        (.ready ⟨terminalPark v,v.keep.y,⟨(natFrame 3).reverse,[]⟩,
          ⟨[],before++factorFrame (ofDense (ys++[1]),3)⟩,⟨[],[]⟩⟩)) []
      ((before.length+1)+(blockCost (tagBits 3) (words (ys++[1]))+
        ((before++tapeBlockMode pad 3 (words (ys++[1]))).length+1)+1)) :=
    ⟨j,J,by rw [Y,rew,count,on_finish,K]⟩
  refine ⟨by simpa only [List.append_nil] using (H'.join S).join A,?_⟩
  rw [ofDense_degree _ can]
  simpa using List.length_pos_iff.mpr yp

/-- At the actual second output, continue from the retained masters,
the old output block, and the same arithmetic bank. The exact retired
target supplies the extra blank, not a fifth packed workspace. -/
theorem admit_from_second {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialSecondLayer.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (v : Frame) (O : Ports) (l : Layout) (i : ℕ) (ys cs : List (ZMod p))
    (yp : ys ≠ []) (cp : cs ≠ []) (row : v.keep.row=bankRow (p := p) O l i)
    (one : v.keep.b=oneWord p) (Y : v.keep.y=bank (ys++[1])) (Cs : v.keep.nextC=bank (cs++[1]))
    (pre : PublicSquarefreeLayerTwo.preflight v=true) (T : v.tags.rest=[])
    (auth : PublicEuclidMonic.Spent p O.fixed) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialSecondLayer.tick live) s
      (.emit wire flag d w z pad ⟨[],[]⟩ (.ready v)) out t) :
    let inletState := PublicSerialNextLayer.startGcd ⟨.done,[],[]⟩ (hold v) ⟨[],[]⟩ ⟨[],[]⟩
    ∃ a : InnerAdmission p inletState (ofDense (ys++[1])) (ofDense (cs++[1])),
      a.ports=O ∧ a.ws=ys ∧ a.cs=cs ∧
      ChargedSegment (tick live) (.prior s)
        (.next (.gcd wire flag d w z pad v.block (.run (.prior a.chain) ⟨bank (ys++[1]),bank (cs++[1])⟩)))
        (out++a.events) (t+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
          (v.tags.past.length+2+(wipeCost v.z.rest.length+1)+a.cost)) ∧
      a.cost=PublicSquarefreeGcd.mountedAdmissionCost p v.keep.y.rest.length v.keep.nextC.rest.length := by
  dsimp only
  let start : Scan := ⟨.first false,v.keep.nextC⟩
  let fin : Scan := ⟨.done .positive,v.keep.nextC⟩
  have E : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)) start=(fin,[]) := by
    have can := PublicHigherDerivativeTrim.canonical_kept cs (1 : ZMod p) one_ne_zero
    have S := (PublicSquarefreeLayerFrame.canonical_word_view (cs++[1]) can).1
    cases cs with
    | nil => exact (cp rfl).elim
    | cons c cs => simpa [start,fin,Cs,PublicSquarefreeDisposition.useFirst] using S
  let mid : PublicSerialNextLayer.State C k :=
    .prep wire flag d w z pad (.wipeTag ⟨.erase,v.tags.past,[]⟩ (hold v) v.z) ⟨[],[]⟩
  have choose : ChargedSegment (tick live) (.prior s)
      (.next mid) out (t+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)) := by
    simpa [afterInspect,onLane,fin,mid] using
      inspect_second live s wire flag d w z pad v pre T out t _ fin H E rfl
  obtain ⟨a,aport,ay,ac,⟨q,hq,Q⟩,hcost⟩ :=
    PublicSerialNextLayer.from_wipe_tag (C := C) live wire flag d w z pad
      v O l i ys cs yp cp row one Y Cs pre v.tags.past auth
  have next : ChargedSegment (tick live) (.next mid)
      (.next (.gcd wire flag d w z pad v.block (.run (.prior a.chain) ⟨bank (ys++[1]),bank (cs++[1])⟩)))
      a.events (v.tags.past.length+2+(wipeCost v.z.rest.length+1)+a.cost) :=
    ⟨q,hq,by rw [on_next,Q]⟩
  exact ⟨a,aport,ay,ac,choose.join next,hcost⟩

/-- The nonunit second layer can advance to an actual third Euclid
launch using the same two quotient masters and already emitted block.
The retained sum of degrees pays the same decreasing span. -/
theorem serial_second_then_next {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialNextLayer.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (before : List PackedCell) (O : Ports) (ws cs : List (ZMod p)) (wpos : ws ≠ [])
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (auth : PublicEuclidMonic.Spent p O.fixed)
    (same : normalize (EuclideanDomain.gcd R G) =
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (nonunit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) ≠ 1)
    (more : ofDense (cs++[1]) /ₘ
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) ≠ 1)
    (hw : width p=rawWidth p+pad.toNat) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialNextLayer.tick live) s
      (.gcd wire flag d w z pad ⟨[],before⟩ (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩))
      out t) :
    let W := ofDense (ws++[1])
    let C₀ := ofDense (cs++[1])
    let Y := normalize (EuclideanDomain.gcd W C₀)
    let C₁ := C₀ /ₘ Y
    ∃ (v : Frame) (ys zs next : List (ZMod p)) (retired : List PackedCell) (e inv ev : List Bool)
      (a : InnerAdmission p (PublicSerialNextLayer.startGcd ⟨.done,[],[]⟩ (hold v) ⟨[],[]⟩ ⟨[],[]⟩)
        (ofDense (ys++[1])) (ofDense (next++[1]))),
      ChargedSegment (tick live) (.prior (.prior s))
        (.next (.gcd wire flag d w z pad v.block
          (.run (.prior a.chain) ⟨bank (ys++[1]),bank (next++[1])⟩))) ((out++ev)++a.events)
        (t+(E.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1)+1+
          PublicSquarefreeFirstQuotients.ownedCost p ws.length cs.length (paddedCoefficients ys).length
            retired.length inv.length+1+PublicSquarefreeLayerTwoWire.appendBudget pad before zs+
          1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
            (v.tags.past.length+2+(wipeCost v.z.rest.length+1)+a.cost)) ∧
      v.block=⟨[],before++(PublicSquarefreeLayerTwoWire.optionalBlock (W /ₘ Y)).flatMap factorFrame⟩ ∧
      a.ports=O ∧ a.ws=ys ∧ a.cs=next ∧ ofDense (ys++[1])=Y ∧ ofDense (next++[1])=C₁ ∧
      a.receipt.budget ≤ PublicEuclidChain.spanBudget p (max (ys.length+1) (next.length+1)) ∧
      max (ys.length+1) (next.length+1) ≤ C₀.natDegree ∧
      Y.natDegree+C₁.natDegree=C₀.natDegree ∧
      Y.natDegree+C₁.natDegree<W.natDegree+C₀.natDegree := by
  dsimp only
  let W := ofDense (ws++[1])
  let C₀ := ofDense (cs++[1])
  let Y := normalize (EuclideanDomain.gcd W C₀)
  let C₁ := C₀ /ₘ Y
  obtain ⟨r,v,ys,zs,retired,e,inv,ev,S,run,keep,Zv,tags,Count,clean,yp,Yeq,⟨last,hs⟩,block⟩ :=
    PublicSerialSecondLayer.serial_nonunit_second_layer live s wire flag d w z pad before O ws cs
      E auth same nonunit hw out t H
  have DW : W.natDegree=ws.length := by
    rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept ws (1 : ZMod p) one_ne_zero)]
    simp
  have W₁ : W≠1 := by intro h; rw [h,natDegree_one] at DW; exact wpos (List.length_eq_zero_iff.mp DW.symm)
  obtain ⟨hy,_,hc,_,prod,progress,_⟩ := squarefreeFiltrationStep W C₀
    (PublicSquarefreeDivision.monic_dense _) (PublicSquarefreeDivision.monic_dense _) W₁
  obtain ⟨rows,canonical,word,poly⟩ := run.nextC
  obtain ⟨next,hnext⟩ := PublicSquarefreeGcd.leading_one_words rows (poly.symm ▸ hc) (ofDense_degree rows canonical)
  have Nextv : v.keep.nextC=bank (next++[1]) := by
    rw [keep]; exact (by rwa [hnext] at word)
  have Ceq : ofDense (next++[1])=C₁ := by rwa [hnext] at poly
  have cp : next≠[] := by
    rintro rfl
    have monoOne : ofDense ([1] : List (ZMod p))=1 := by
      ext j
      cases j <;> simp [ofDense,coeff_one]
    exact more (Ceq.symm.trans monoOne)
  have Yv : v.keep.y=bank (ys++[1]) := by simp only [keep,PublicSquarefreeLayerFrame.parked,hs,saved]
  have row : v.keep.row=bankRow (p := p) O last.layout last.pos := by
    simp only [keep,PublicSquarefreeLayerFrame.parked,hs,saved]
  have one : v.keep.b=oneWord p := by simp only [keep,PublicSquarefreeLayerFrame.parked,hs,saved]
  have Spare : v.keep.spare=⟨[],[]⟩ := by
    simp only [keep,PublicSquarefreeLayerFrame.parked,clean,PublicRemainderSecond.blank]
  obtain ⟨zRows,_,zWord,_⟩ := run.z
  have pre : PublicSquarefreeLayerTwo.preflight v=true := by
    simp [PublicSquarefreeLayerTwo.preflight,PublicSquarefreeGcd.virgin,
      Spare,Count,Zv,zWord,Yv,Nextv,one,bank,oneWord]
  rw [clean] at S
  obtain ⟨a,aO,aY,aC,A,_⟩ := admit_from_second live (.prior s) wire flag d w z pad
    v O last.layout last.pos ys next yp cp row one Yv Nextv pre tags auth (out++ev) _ S
  have sum : Y.natDegree+C₁.natDegree=C₀.natDegree := by
    rw [← natDegree_mul hy.ne_zero hc.ne_zero,prod]
  have DY : Y.natDegree=ys.length := by
    change ofDense (ys++[1])=Y at Yeq
    rw [← Yeq,ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept ys (1 : ZMod p) one_ne_zero)]
    simp
  have DC : C₁.natDegree=next.length := by
    rw [← Ceq,ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept next (1 : ZMod p) one_ne_zero)]
    simp
  have K : max (ys.length+1) (next.length+1) ≤ C₀.natDegree := by
    have hypos := List.length_pos_iff.mpr yp
    have hcpos := List.length_pos_iff.mpr cp
    omega
  have Span := a.spanBound
  rw [aY,aC] at Span
  exact ⟨v,ys,zs,next,retired,e,inv,ev,a,A,block,aO,aY,aC,Yeq,Ceq,Span,K,sum,progress⟩

/-- If the second nonunit solve exhausts the residual, its genuine
next-C packet is one. The second output and the terminal factor
are appended in order on the original wire. -/
theorem serial_second_then_tail {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialNextLayer.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (before : List PackedCell) (O : Ports) (ws cs : List (ZMod p))
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (auth : PublicEuclidMonic.Spent p O.fixed)
    (same : normalize (EuclideanDomain.gcd R G) =
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (nonunit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) ≠ 1)
    (stop : ofDense (cs++[1]) /ₘ
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) = 1)
    (hw : width p=rawWidth p+pad.toNat) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialNextLayer.tick live) s
      (.gcd wire flag d w z pad ⟨[],before⟩ (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩))
      out t) :
    let W := ofDense (ws++[1])
    let Y := normalize (EuclideanDomain.gcd W (ofDense (cs++[1])))
    let before' := before++(PublicSquarefreeLayerTwoWire.optionalBlock (W /ₘ Y)).flatMap factorFrame
    ∃ (v r : Frame) (ys zs : List (ZMod p)) (retired : List PackedCell) (e inv ev : List Bool),
      (let t₂ := t+(E.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1)+1+
          PublicSquarefreeFirstQuotients.ownedCost p ws.length cs.length (paddedCoefficients ys).length
            retired.length inv.length+1+PublicSquarefreeLayerTwoWire.appendBudget pad before zs
       let w₃ := words (ys++[1])
       ChargedSegment (tick live) (.prior (.prior s))
         (.finish wire flag d w z pad v.tags (.ready r)) (out++ev)
         ((t₂+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1))+8+
           ((before'.length+1)+(blockCost (tagBits 3) w₃+
             ((before'++tapeBlockMode pad 3 w₃).length+1)+1)))) ∧
      r.block=⟨[],before'++factorFrame (Y,3)⟩ ∧ r.z=bank (ys++[1]) ∧ r.count=⟨[],[]⟩ ∧
      ofDense (ys++[1])=Y ∧ 0 < Y.natDegree := by
  dsimp only
  obtain ⟨r,v,ys,zs,retired,e,inv,ev,S,run,keep,Zv,tags,Count,clean,yp,Yeq,⟨last,hs⟩,B⟩ :=
    PublicSerialSecondLayer.serial_nonunit_second_layer live s wire flag d w z pad before O ws cs
      E auth same nonunit hw out t H
  obtain ⟨rows,canonical,word,poly⟩ := run.nextC
  have P : ofDense rows=1 := poly.trans stop
  have M : (ofDense rows).Monic := P.symm ▸ monic_one
  obtain ⟨next,hnext⟩ := PublicSquarefreeGcd.leading_one_words rows M (ofDense_degree rows canonical)
  have D : rows.length-1=0 := by
    rw [← ofDense_degree rows canonical,P,natDegree_one]
  rw [hnext] at D
  have Z : next=[] := by simpa using D
  rw [Z] at hnext
  have Nextv : v.keep.nextC=bank ([1] : List (ZMod p)) := by
    rw [keep]; exact (by rwa [hnext] at word)
  have Yv : v.keep.y=bank (ys++[1]) := by simp only [keep,PublicSquarefreeLayerFrame.parked,hs,saved]
  have one : v.keep.b=oneWord p := by simp only [keep,PublicSquarefreeLayerFrame.parked,hs,saved]
  have Spare : v.keep.spare=⟨[],[]⟩ := by
    simp only [keep,PublicSquarefreeLayerFrame.parked,clean,PublicRemainderSecond.blank]
  obtain ⟨zRows,_,zWord,_⟩ := run.z
  have pre : PublicSquarefreeLayerTwo.preflight v=true := by
    simp [PublicSquarefreeLayerTwo.preflight,PublicSquarefreeGcd.virgin,
      Spare,Count,Zv,zWord,Yv,Nextv,one,bank,oneWord]
  rw [clean] at S
  obtain ⟨J,Hpos⟩ := finish_from_second live (.prior s) wire flag d w z pad hw
    v _ ys yp Yv Nextv B Count pre tags _ _ S
  refine ⟨v,_,ys,zs,retired,e,inv,ev,J,?_,Yv, rfl,Yeq,?_⟩
  · rw [Yeq]
  · rwa [Yeq] at Hpos

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialThirdAdmission
