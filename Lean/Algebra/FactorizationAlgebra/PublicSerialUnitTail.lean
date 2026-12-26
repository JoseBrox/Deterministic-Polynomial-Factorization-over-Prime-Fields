import FactorizationAlgebra.PublicSerialNextLayer
import FactorizationAlgebra.PublicSquarefreeLayerTwoWire

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialUnitTail

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicSerialIngress (FramedState serialFramedTick)
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicQuotientComplete (bank)
open PublicEuclidRotation (Scan ShapeMode shapeTick shapeCost)
open PublicSquarefreeBlockCodec
open PublicSquarefreeLayerFrame (Result)
set_option autoImplicit false
variable {C k : ℕ}

inductive State (C k : ℕ) where
  | prior (s : FramedState C k) (reserved : PackedHead)
  | inspect (mode : ShapeMode) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool) (v : Result) (reserved : PackedHead)
  | append (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
      (s : PublicSquarefreeLayerTwoWire.State) (reserved : PackedHead)
  | next (s : PublicSerialNextLayer.State C k)

/-- The old quotient z is parked, not treated as a new GCD input.
The only owned y head goes to the writer; no alias is carried in Keep. -/
def terminalPark (v : Result) : PublicSquarefreeLayerFrame.Keep :=
  ⟨v.keep.row,v.z,v.keep.b,v.keep.nextC,v.keep.spare⟩

private def inlet (extra : PackedHead) : FramedState C k → Option (State C k)
  | .frame wire flag d w z false keepPad (.ready v) =>
    if v.keep.nextC.past.isEmpty && v.keep.y.past.isEmpty && v.block.past.isEmpty &&
        v.count.past.isEmpty && v.count.rest.isEmpty then
      some (.inspect (.first false) wire flag d w z keepPad v extra)
    else none
  | _ => none

private def onLane (v : Result) (p : PackedHead) : Result :=
  {v with keep := {v.keep with nextC := p}}

private def afterInspect (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool) (v : Result) (extra : PackedHead)
    (s : Scan) : State C k :=
  let v := onLane v s.lane
  match s.mode with
  | .done .singleton => .append wire flag d w z keepPad
      (.seek (terminalPark v) v.keep.y v.tags v.block v.count) extra
  | .done .positive => .next (.prior (.frame wire flag d w z false keepPad (.ready v)) extra)
  | m => .inspect m wire flag d w z keepPad v extra

/-- The real c′ head decides whether to append the still-unread tag
or continue the next GCD. No terminal branch copies or divides y. -/
def tick (live : Lanes) : State C k → State C k × List Bool
  | .prior s extra =>
    match inlet extra s with
    | some v => (v,[])
    | none => let v := serialFramedTick live s; (.prior v.1 extra,v.2)
  | .inspect m wire flag d w z keepPad v extra =>
    match m with
    | .done _ => (afterInspect wire flag d w z keepPad v extra ⟨m,v.keep.nextC⟩,[])
    | _ => let q := shapeTick ⟨m,v.keep.nextC⟩
           (.inspect q.1.mode wire flag d w z keepPad (onLane v q.1.lane) extra,q.2)
  | .append wire flag d w z keepPad s extra =>
    let q := PublicSquarefreeLayerTwoWire.tickMode keepPad s
    (.append wire flag d w z keepPad q.1 extra,q.2)
  | .next s => let q := PublicSerialNextLayer.tick live s; (.next q.1,q.2)

private theorem ready_prior (live : Lanes) (extra : PackedHead) (s : FramedState C k)
    (H : (inlet extra s).isSome = true) : serialFramedTick live s = (s,[]) := by
  cases s with
  | prior _ => simp [inlet] at H
  | unitWipe _ _ _ _ _ _ _ => simp [inlet] at H
  | frame wire flag d w z fromUnit keepPad f =>
    cases fromUnit <;> cases f <;> first | rfl | simp [inlet] at H

private def shapeReady (s : Scan) : Bool :=
  match s.mode with | .done _ => true | _ => false

private theorem inspect_from (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
    (v : Result) (extra : PackedHead) (a b : Scan) (n : ℕ)
    (E : execute shapeTick n a=(b,[])) (B : shapeReady b=true) :
    ChargedSegment (tick (C := C) live)
      (.inspect a.mode wire flag d w z keepPad (onLane v a.lane) extra)
      (afterInspect wire flag d w z keepPad v extra b) [] (n+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged shapeTick shapeReady
    (fun s => State.inspect (C := C) s.mode wire flag d w z keepPad (onLane v s.lane) extra)
    (afterInspect wire flag d w z keepPad v extra) ?_ ?_ ?_ n a b [] E B
  all_goals
    rintro ⟨m,ps⟩ H
    cases m <;> first | rfl | cases H

private theorem on_append (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
    (s : PublicSquarefreeLayerTwoWire.State) (extra : PackedHead) (t : ℕ) :
    execute (tick (C := C) live) t (.append wire flag d w z keepPad s extra)=
      let q := execute (PublicSquarefreeLayerTwoWire.tickMode keepPad) t s
      (.append wire flag d w z keepPad q.1 extra,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

/-- At the actual unit-c′ return, append y at the existing tag two.
The old block is only traversed to the right fence and rewound again. -/
theorem serial_unit_next_tail {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : FramedState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
    (hw : width p=rawWidth p+keepPad.toNat)
    (v : Result) (ys : List (ZMod p)) (Y : v.keep.y=bank (ys++[1]))
    (unit : v.keep.nextC=bank ([1] : List (ZMod p)))
    (tag : v.tags.rest=natFrame 2) (rew : v.block.past=[]) (count : v.count=⟨[],[]⟩)
    (extra : PackedHead) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialFramedTick live) s (.frame wire flag d w z false keepPad (.ready v)) out t) :
    let wireOut := v.block.rest++factorFrame (ofDense (ys++[1]),2)
    let ws := words (ys++[1])
    ∃ r : Result,
      ChargedSegment (tick live) (.prior s extra)
        (.append wire flag d w z keepPad (.ready r) extra) out
        (t+1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+
          (v.block.rest.length+1)+(blockCost (tagBits 2) ws+(wireOut.length+1)+1)) ∧
      r.keep=terminalPark v ∧ r.z=v.keep.y ∧ r.block=⟨[],wireOut⟩ ∧ r.count=⟨[],[]⟩ := by
  dsimp only
  let stop : FramedState C k := .frame wire flag d w z false keepPad (.ready v)
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨m,hm,M⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (inlet extra s).isSome) (serialFramedTick live) (tick live)
    (fun s => State.prior s extra) (ready_prior live extra)
    (fun s hs => by cases D : inlet extra s with
      | none => simp [tick,D]
      | some x => simp [D] at hs) j s stop out J
  have front : ChargedSegment (tick live) (.prior s extra) (.prior stop extra) out t :=
    ⟨m,hm.trans hj,M⟩
  have gate : ChargedSegment (tick live) (.prior stop extra)
      (.inspect (.first false) wire flag d w z keepPad v extra) [] 1 :=
    ⟨1,by decide,by simp [execute,tick,inlet,stop,Y,unit,bank,rew,count]⟩
  let a := (⟨.first false,v.keep.nextC⟩ : Scan)
  let b := (⟨.done .singleton,v.keep.nextC⟩ : Scan)
  have E : execute shapeTick (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)) a=(b,[]) := by
    have can1 := PublicHigherDerivativeTrim.canonical_kept ([] : List (ZMod p)) 1 one_ne_zero
    have S := (PublicSquarefreeLayerFrame.canonical_word_view ([1] : List (ZMod p)) can1).1
    simpa [a,b,unit,PublicSquarefreeDisposition.useFirst] using S
  have chose := inspect_from (C := C) live wire flag d w z keepPad v extra a b _ E rfl
  have pre : ChargedSegment (tick live) (.inspect (.first false) wire flag d w z keepPad v extra)
      (.append wire flag d w z keepPad (.seek (terminalPark v) v.keep.y v.tags v.block v.count) extra)
      [] (shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1) := chose
  let before := v.block.rest
  let ws := words (ys++[1])
  let h := terminalPark v
  have P : v.block=⟨[],before⟩ := by
    rcases E : v.block with ⟨pa,re⟩
    have H : pa=[] := by simpa only [E] using rew
    simpa only [before,E] using congrArg (fun x => PackedHead.mk x re) H
  have T : v.tags=⟨v.tags.past,packet (tagBits 2)⟩ := by
    rcases E : v.tags with ⟨pa,re⟩
    have H : re=packet (tagBits 2) := by
      rw [← show natFrame 2=packet (tagBits 2) by rfl]
      simpa only [E] using tag
    exact congrArg (fun x => PackedHead.mk pa x) H
  have can := PublicHigherDerivativeTrim.canonical_kept ys (1 : ZMod p) one_ne_zero
  obtain ⟨_,Words,good⟩ := PublicSquarefreeLayerFrame.canonical_word_view (ys++[1]) can
  have S := PublicSquarefreeLayerTwoWire.seek_wire_mode keepPad before [] h v.keep.y v.tags v.count
  have seek : ChargedSegment (tick (C := C) live)
      (.append wire flag d w z keepPad (.seek h v.keep.y v.tags v.block v.count) extra)
      (.append wire flag d w z keepPad
        (.append (.count ⟨.scan,v.keep.y,v.count⟩ h v.tags ⟨before.reverse,[]⟩)) extra)
      [] (before.length+1) := by
    refine ⟨_,Nat.le_refl _,?_⟩
    rw [P,on_append (C := C) live wire flag d w z keepPad _ extra _,S,List.append_nil]
  have W := PublicSquarefreeLayerFrame.append_frame_mode_history keepPad h (tagBits 2)
    ws good before [] v.tags.past
  change ChargedSegment _ _ _ _ _ at W
  rw [show Writer.padded ws = paddedCoefficients (ys++[1]) from Words] at W
  have F := PublicSquarefreeBlockCodec.block_exact_mode keepPad hw 2 (ys++[1]) can
  change Writer.cellsMode keepPad (tagBits 2) (PublicSquarefreeBlockCodec.rowCount ws) ws=
    factorFrame (ofDense (ys++[1]),2) at F
  rw [F] at W
  let r : Result := ⟨h,v.keep.y,⟨(packet (tagBits 2)).reverse++v.tags.past,[]⟩,
    ⟨[],before++factorFrame (ofDense (ys++[1]),2)⟩,⟨[],[]⟩⟩
  have W' : ChargedSegment (PublicSquarefreeLayerFrame.tickMode keepPad)
      (.count ⟨.scan,v.keep.y,v.count⟩ h v.tags ⟨before.reverse,[]⟩) (.ready r)
      [] (blockCost (tagBits 2) ws+((before++factorFrame (ofDense (ys++[1]),2)).length+1)) := by
    dsimp only [r]
    rw [Y,count,T]
    simpa only [bank,List.append_nil] using W
  obtain ⟨k,hk,K⟩ := PublicSquarefreeLayerTwoWire.lift_append_mode keepPad _ r _ W'
  have appendRun : ChargedSegment (tick (C := C) live)
      (.append wire flag d w z keepPad
        (.append (.count ⟨.scan,v.keep.y,v.count⟩ h v.tags ⟨before.reverse,[]⟩)) extra)
      (.append wire flag d w z keepPad (.ready r) extra) []
      (blockCost (tagBits 2) ws+((before++factorFrame (ofDense (ys++[1]),2)).length+1)+1) :=
    ⟨k,hk,by rw [on_append (C := C) live wire flag d w z keepPad _ extra k,K]⟩
  exact ⟨r,by simpa only [List.append_nil] using ((((front.join gate).join pre).join seek).join appendRun),
    rfl,rfl,rfl,rfl⟩

/-- If the authentic first filtration leaves c′=1, the public driver
finishes by appending y with the original next multiplicity. -/
theorem serial_first_then_unit_tail {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialIngress.FirstBlockState C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (O : PublicQuotientComplete.Ports)
    (ws cs : List (ZMod p))
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (auth : PublicEuclidMonic.Spent p O.fixed)
    (same : normalize (EuclideanDomain.gcd R G) =
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (nonunit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) ≠ 1)
    (unit : ofDense (cs++[1]) /ₘ
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) = 1)
    (extra : PackedHead) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialIngress.serialFirstBlockTick live) s
      (.inner wire flag d w z (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩)) out t) :
    let W := ofDense (ws++[1])
    let C₀ := ofDense (cs++[1])
    let Y := normalize (EuclideanDomain.gcd W C₀)
    let blocks := PublicSquarefreeLayerFrame.semanticBlocks (W /ₘ Y)
    let bs := blocks++[(Y,2)]
    ∃ (v r : Result) (ys zs : List (ZMod p)) (retired : List PackedCell) (e inv ev : List Bool),
      ChargedSegment (tick live) (.prior (.prior s) extra)
        (.append wire flag d w z (decide (p=2)) (.ready r) extra) (out++ev)
        (t+(E.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1)+1+
          (PublicSquarefreeFirstQuotients.ownedCost p ws.length cs.length
            (paddedCoefficients ys).length retired.length inv.length+1+
            PublicSquarefreeLayerFrame.budgetMode (decide (p=2)) p zs)+
          1+(shapeCost (PublicSquarefreeLayerFrame.mountedWidth p)+1)+(v.block.rest.length+1)+
          (blockCost (tagBits 2) (words (ys++[1]))+((bs.flatMap factorFrame).length+1)+1)) ∧
      r.keep=terminalPark v ∧ r.z=bank (ys++[1]) ∧ r.block=⟨[],bs.flatMap factorFrame⟩ ∧
      (∀ tail, readFactors bs.length (r.block.rest++tail)=some (bs,tail)) := by
  dsimp only
  let W := ofDense (ws++[1])
  let C₀ := ofDense (cs++[1])
  let Y := normalize (EuclideanDomain.gcd W C₀)
  let blocks := PublicSquarefreeLayerFrame.semanticBlocks (W /ₘ Y)
  let bs := blocks++[(Y,2)]
  obtain ⟨r₀,v,ys,zs,retired,e,inv,ev,S,run,Hyr,Hcr,_,block,_,_,_,_,Yv,_,Count,_,tags⟩ :=
    PublicSerialIngress.serial_nonunit_first_layer live s wire flag d w z O ws cs E auth same nonunit out t H
  have Yeq : ofDense (ys++[1])=Y := by
    obtain ⟨rs,can,B,V⟩ := run.y
    have read := readPadded_padded rs can
    change readPadded (bank rs).rest = _ at read
    rw [← B,Hyr.symm.trans Yv] at read
    have mon := PublicHigherDerivativeTrim.canonical_kept ys (1 : ZMod p) one_ne_zero
    have read' := readPadded_padded (ys++[1]) mon
    change readPadded (paddedCoefficients (ys++[1]))=some _ at read
    rw [read'] at read
    exact (congrArg Prod.snd (Option.some.inj read)).trans V
  have Cv : v.keep.nextC=bank ([1] : List (ZMod p)) := by
    obtain ⟨xs,can,word,poly⟩ := run.nextC
    have P := poly.trans unit
    obtain ⟨pre,X⟩ := PublicSquarefreeGcd.leading_one_words xs (P.symm ▸ monic_one) (ofDense_degree xs can)
    have D := ofDense_degree xs can
    rw [P,natDegree_one,X] at D
    have Z : pre=[] := by simpa using D.symm
    rw [X,Z,List.nil_append] at word
    exact Hcr.trans word
  have rew : v.block.past=[] := congrArg PackedHead.past block
  obtain ⟨r,U,K,Z,B,_⟩ := serial_unit_next_tail live (.prior s) wire flag d w z (decide (p=2))
    (PublicSerialIngress.squarefree_output_width p) v ys Yv Cv tags rew Count extra (out++ev) _ S
  have bw : v.block.rest++factorFrame (ofDense (ys++[1]),2)=bs.flatMap factorFrame := by
    rw [show v.block.rest=blocks.flatMap factorFrame from congrArg PackedHead.rest block,Yeq]
    simp [bs]
  rw [bw] at U B
  refine ⟨v,r,ys,zs,retired,e,inv,ev,?_,K,Z.trans Yv,B,?_⟩
  · simpa only [Nat.add_assoc] using U
  · intro l
    rw [B]
    apply readFactors_frames
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · change a ∈ PublicSquarefreeFirst.firstBlock (W /ₘ Y) at h
      by_cases Z : W /ₘ Y=1
      · simp [PublicSquarefreeFirst.firstBlock,Z] at h
      · have := List.mem_singleton.mp (by simpa [PublicSquarefreeFirst.firstBlock,Z] using h)
        rw [this]
        exact Nat.succ_pos 0
    · rw [List.mem_singleton.mp h]
      exact Nat.succ_pos 1

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialUnitTail
