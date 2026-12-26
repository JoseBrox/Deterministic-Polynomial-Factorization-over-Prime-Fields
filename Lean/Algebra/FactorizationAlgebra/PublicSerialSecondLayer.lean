import FactorizationAlgebra.PublicSerialNextLayer
import FactorizationAlgebra.PublicSquarefreeLayerTwoWire

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialSecondLayer

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicQuotientComplete (Ports Terminal bank bankRow oneWord)
open PublicSquarefreeGcd (InnerAdmission)
open PublicSquarefreeFirstQuotients (Outcome owned ownedCost)
set_option autoImplicit false
variable {C k : ℕ}

inductive State (C k : ℕ) where
  | prior (s : PublicSerialNextLayer.State C k)
  | quotient (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
      (earlier : PackedHead) (s : PublicSquarefreeFirstQuotients.State)
  | emit (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
      (retired : PackedHead) (s : PublicSquarefreeLayerTwoWire.State)

def unitPark (v : PublicSquarefreeGcd.Result) : PublicSquarefreeLayerFrame.Keep :=
  ⟨v.answer.row,v.answer.workspace.target,v.answer.b,v.restored.c,v.answer.g⟩

private def inlet : PublicSerialNextLayer.State C k → Option (State C k)
  | .gcd wire flag d w z pad earlier (.ready v) =>
    if PublicSquarefreeFirstQuotients.preflight v then
      some (.quotient wire flag d w z pad earlier (PublicSquarefreeFirstQuotients.start v))
    else if PublicSquarefreeGcd.virgin v.answer.workspace.divisor && !v.answer.x.rest.isEmpty then
      some (.emit wire flag d w z pad v.answer.x
        (PublicSquarefreeLayerTwoWire.tagLaunch (unitPark v) v.restored.w
          v.answer.workspace.divisor earlier v.answer.workspace.coefficient))
    else none
  | _ => none

def tick (live : Lanes) : State C k → State C k × List Bool
  | .prior s =>
    match inlet s with
    | some v => (v,[])
    | none => let v := PublicSerialNextLayer.tick live s; (.prior v.1,v.2)
  | .quotient wire flag d w z pad earlier (.ready v) =>
    (.emit wire flag d w z pad v.out.work.target
      (.shape ⟨.first false,v.z⟩ (PublicSquarefreeLayerFrame.parked v) v.out.x earlier
        v.out.work.coefficient),[])
  | .quotient wire flag d w z pad earlier s =>
    let v := PublicSquarefreeFirstQuotients.tick s
    (.quotient wire flag d w z pad earlier v.1,v.2)
  | .emit wire flag d w z pad retired s =>
    let v := PublicSquarefreeLayerTwoWire.tickMode pad s
    (.emit wire flag d w z pad retired v.1,v.2)

private theorem ready_prior (live : Lanes) (s : PublicSerialNextLayer.State C k)
    (H : (inlet s).isSome = true) : PublicSerialNextLayer.tick live s = (s,[]) := by
  cases s with
  | prior _ _ => simp [inlet] at H
  | prep _ _ _ _ _ _ _ _ => simp [inlet] at H
  | gcd wire flag d w z pad earlier s =>
    cases s <;> first | rfl | simp [inlet] at H

private def quotientReady (s : PublicSquarefreeFirstQuotients.State) : Bool :=
  match s with | .ready _ => true | _ => false

private theorem on_quotient (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (earlier : PackedHead) (s : PublicSquarefreeFirstQuotients.State)
    (r : PublicSquarefreeFirstQuotients.Result) (n : ℕ)
    (H : ChargedSegment PublicSquarefreeFirstQuotients.tick s (.ready r) [] n) :
    ChargedSegment (tick (C := C) live) (.quotient wire flag d w z pad earlier s)
      (.quotient wire flag d w z pad earlier (.ready r)) [] n := by
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨m,hm,M⟩ := PublicHigherCutoffFourth.before_switch quotientReady
    PublicSquarefreeFirstQuotients.tick (tick (C := C) live) (.quotient wire flag d w z pad earlier)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    j s (.ready r) [] J
  exact ⟨m,hm.trans hj,M⟩

private theorem on_emit (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (retired : PackedHead) (s : PublicSquarefreeLayerTwoWire.State) (t : ℕ) :
    execute (tick (C := C) live) t (.emit wire flag d w z pad retired s)=
      let q := execute (PublicSquarefreeLayerTwoWire.tickMode pad) t s
      (.emit wire flag d w z pad retired q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

/-- Consume the actual second Euclid chain and split the two preserved
masters with its returned monic GCD. No divisibility between those masters
is assumed. The first emitted block stays parked throughout. -/
theorem serial_second_quotients {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialNextLayer.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (earlier : PackedHead) (O : Ports) (ws cs : List (ZMod p))
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (auth : PublicEuclidMonic.Spent p O.fixed)
    (same : normalize (EuclideanDomain.gcd R G) =
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (nonunit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) ≠ 1)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialNextLayer.tick live) s
      (.gcd wire flag d w z pad earlier (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩))
      out t) :
    ∃ (r : PublicSquarefreeFirstQuotients.Result)
      (ys : List (ZMod p)) (retired : List PackedCell) (e inv ev : List Bool),
      ChargedSegment (tick live) (.prior s) (.quotient wire flag d w z pad earlier (.ready r)) (out++ev)
        (t+(E.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1)+1+
          ownedCost p ws.length cs.length (paddedCoefficients ys).length retired.length inv.length) ∧
      Outcome O (normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
        (ofDense (ws++[1])) (ofDense (cs++[1])) r ∧
      r.out.work=PublicRemainderSecond.blank ∧
      (ofDense (ws++[1]) /ₘ normalize (EuclideanDomain.gcd
        (ofDense (ws++[1])) (ofDense (cs++[1])))).Monic ∧ ys≠[] ∧
      (ofDense (ys++[1])=normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1])))) ∧
      ∃ last : Terminal p, r.out=PublicQuotientComplete.saved O ys last := by
  have noUnit : normalize (EuclideanDomain.gcd R G) ≠ 1 := same ▸ nonunit
  obtain ⟨l,i,ys,retired,b,e,inv,ev,ht,sz,hi,hy,Y,P⟩ :=
    PublicSquarefreeFirstQuotients.gcd_owned_metered O ws cs E auth noUnit
  have gp := Y.trans same
  have A : ofDense (ys++[1]) ∣ ofDense (ws++[1]) := by
    rw [gp,normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_left _ _
  have B : ofDense (ys++[1]) ∣ ofDense (cs++[1]) := by
    rw [gp,normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_right _ _
  let r₀ := owned O l i ws cs ys retired b inv
  let k₀ := E.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1
  let stop : PublicSerialNextLayer.State C k := .gcd wire flag d w z pad earlier (.ready r₀)
  obtain ⟨a,ha,pa⟩ := P
  have I : ChargedSegment (PublicSerialNextLayer.tick (C := C) live)
      (.gcd wire flag d w z pad earlier (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩))
      stop ev k₀ := ⟨a,ha,by rw [PublicSerialNextLayer.on_gcd,pa]⟩
  obtain ⟨b₀,hb,E₀⟩ := H.join I
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (inlet s).isSome) (PublicSerialNextLayer.tick live) (tick live)
    State.prior (ready_prior live) (fun s hs => by cases D : inlet s with
      | none => simp [tick,D]
      | some v => simp [D] at hs) b₀ s stop (out++ev) E₀
  have front : ChargedSegment (tick live) (.prior s) (.prior stop) (out++ev) (t+k₀) :=
    ⟨j,hj.trans hb,J⟩
  let q₀ := PublicSquarefreeFirstQuotients.start r₀
  have gate : ChargedSegment (tick live) (.prior stop)
      (.quotient wire flag d w z pad earlier q₀) [] 1 := by
    refine ⟨1,by decide,?_⟩
    have pre : PublicSquarefreeFirstQuotients.preflight r₀=true :=
      PublicSquarefreeFirstQuotients.owned_preflight O l i ws cs ys retired b inv
    simp [execute,tick,inlet,stop,pre,q₀]
  obtain ⟨r,T,Hr,hBlank,hMonic,last,hs⟩ :=
    PublicSquarefreeFirstQuotients.both_from_owned_bounded O l i ws cs ys hy e.reverse ht retired b inv B A
  have tail : ChargedSegment (tick (C := C) live)
      (.quotient wire flag d w z pad earlier q₀)
      (.quotient wire flag d w z pad earlier (.ready r)) []
      (ownedCost p ws.length cs.length (paddedCoefficients ys).length retired.length inv.length) :=
    on_quotient live wire flag d w z pad earlier q₀ r _ T
  rw [gp] at Hr hMonic
  exact ⟨r,ys,retired,e,inv,ev,by simpa only [k₀,List.append_nil] using (front.join gate).join tail,
    Hr,hBlank,hMonic,hy,gp,last,hs⟩

/-- Append the nontrivial second quotient to the original block, or leave
that block untouched when the quotient is one. The emitted result
retains the actual updated residual independently of the blank work bank. -/
theorem append_second_quotient {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialNextLayer.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (before : List PackedCell) (O : Ports) (Y W G : (ZMod p)[X])
    (r : PublicSquarefreeFirstQuotients.Result)
    (Hr : Outcome O Y W G r) (clean : r.out.work=PublicRemainderSecond.blank)
    (monic : (W /ₘ Y).Monic) (hw : width p=rawWidth p+pad.toNat)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (tick live) (.prior s) (.quotient wire flag d w z pad ⟨[],before⟩ (.ready r)) out t) :
    ∃ (v : PublicSquarefreeLayerFrame.Result) (zs : List (ZMod p)),
      ChargedSegment (tick live) (.prior s) (.emit wire flag d w z pad r.out.work.target (.ready v)) out
        (t+1+PublicSquarefreeLayerTwoWire.appendBudget pad before zs) ∧
      v.keep=PublicSquarefreeLayerFrame.parked r ∧ v.z=r.z ∧ v.tags.rest=[] ∧ v.count=⟨[],[]⟩ ∧
      v.block=⟨[],before++(PublicSquarefreeLayerTwoWire.optionalBlock (W /ₘ Y)).flatMap factorFrame⟩ := by
  obtain ⟨zs,can,word,hz⟩ := Hr.z
  let h := PublicSquarefreeLayerFrame.parked r
  let a : PublicSquarefreeLayerTwoWire.State :=
    .shape ⟨.first false,bank zs⟩ h ⟨[],[]⟩ ⟨[],before⟩ ⟨[],[]⟩
  let v : PublicSquarefreeLayerFrame.Result := ⟨h,bank zs,
    ⟨if PublicSquarefreeDisposition.useFirst zs then (natFrame 2).reverse else [],[]⟩,
    ⟨[],before++(PublicSquarefreeLayerTwoWire.optionalBlock (ofDense zs)).flatMap factorFrame⟩,⟨[],[]⟩⟩
  have gate : ChargedSegment (tick (C := C) live)
      (.quotient wire flag d w z pad ⟨[],before⟩ (.ready r)) (.emit wire flag d w z pad r.out.work.target a) [] 1 := by
    refine ⟨1,by decide,?_⟩
    simp [execute,tick,a,h,word,Hr.remainderBlank,clean,PublicRemainderSecond.blank]
  obtain ⟨n,hn,N⟩ := PublicSquarefreeLayerTwoWire.append_from_heads pad hw h before zs can (hz.symm ▸ monic)
  have tail : ChargedSegment (tick (C := C) live) (.emit wire flag d w z pad r.out.work.target a)
      (.emit wire flag d w z pad r.out.work.target (.ready v)) [] (PublicSquarefreeLayerTwoWire.appendBudget pad before zs) :=
    ⟨n,hn,by rw [on_emit,N]⟩
  exact ⟨v,zs,by simpa only [List.append_nil] using (H.join gate).join tail,rfl,word.symm,rfl,rfl,
    by simp only [v,hz]⟩

/-- If the actual second GCD is one, emit the restored nonconstant
dividend directly and retain the other master for residual descent.
The occupied scalar head is parked; the returned blank divisor lane
authors tag two. There are no quotient calls or additional shape probes. -/
theorem serial_unit_second_layer_with_spare {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialNextLayer.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (before : List PackedCell) (O : Ports) (ws cs : List (ZMod p))
    (wpos : ws ≠ [])
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (unit : normalize (EuclideanDomain.gcd R G)=1) (hw : width p=rawWidth p+pad.toNat)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialNextLayer.tick live) s
      (.gcd wire flag d w z pad ⟨[],before⟩ (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩))
      out t) :
    ∃ (v : PublicSquarefreeLayerFrame.Result) (a : ZMod p),
      ChargedSegment (tick live) (.prior s) (.emit wire flag d w z pad (bank [a]) (.ready v)) out
        (t+(E.budget+1+PublicEuclidMonic.unitCost p+1)+1+
          PublicSquarefreeLayerTwoWire.positiveAppendBudget pad before (ws++[1])) ∧
      0<(ofDense (ws++[1])).natDegree ∧
      v.z=bank (ws++[1]) ∧ v.keep.y=bank ([1] : List (ZMod p)) ∧ v.keep.nextC=bank (cs++[1]) ∧
      v.keep.row.output=O.normalized ∧
      v.block=⟨[],before++factorFrame (ofDense (ws++[1]),2)⟩ ∧
      v.count=⟨[],[]⟩ ∧ v.tags=⟨(natFrame 2).reverse,[]⟩ ∧
      (∃ (l : ConductorLiveAccumulation.Layout) (i : ℕ), v.keep.row=bankRow (p := p) O l i) ∧
      PublicEuclidChain.UnitRetiredFits p span v.keep.spare v.keep.b := by
  obtain ⟨l,i,g,b,a,P,spare⟩ := PublicSquarefreeGcd.unit_return_bounded_with_spare O ws cs E unit
  let r : PublicSquarefreeGcd.Result := ⟨⟨bank (ws++[1]),bank (cs++[1])⟩,
    ⟨bankRow (p := p) O l i,g,bank [a],b,⟨bank ([1] : List (ZMod p)),⟨[],[]⟩,⟨[],[]⟩⟩⟩⟩
  let stop : PublicSerialNextLayer.State C k := .gcd wire flag d w z pad ⟨[],before⟩ (.ready r)
  let cap := E.budget+1+PublicEuclidMonic.unitCost p+1
  obtain ⟨j,hj,J⟩ := P
  have I : ChargedSegment (PublicSerialNextLayer.tick (C := C) live)
      (.gcd wire flag d w z pad ⟨[],before⟩ (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩))
      stop [] cap := ⟨j,hj,by rw [PublicSerialNextLayer.on_gcd,J]⟩
  obtain ⟨n,hn,N⟩ := H.join I
  obtain ⟨q,hq,Q⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (inlet s).isSome) (PublicSerialNextLayer.tick live) (tick live)
    State.prior (ready_prior live) (fun s hs => by cases D : inlet s with
      | none => simp [tick,D]
      | some v => simp [D] at hs) n s stop (out++[]) N
  have front : ChargedSegment (tick live) (.prior s) (.prior stop) out (t+cap) :=
    ⟨q,hq.trans hn,by simpa only [List.append_nil] using Q⟩
  have ne : paddedCoefficients [a] ≠ [] := by
    have L : (paddedCoefficients [a]).length=PublicEuclidMonic.mountedWidth p+1 := by
      rw [PublicRemainderFinite.paddedSpan]
      simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul]
      rfl
    intro N
    rw [N,List.length_nil] at L
    omega
  let h := unitPark r
  let A := PublicSquarefreeLayerTwoWire.tagLaunch h (bank (ws++[1])) ⟨[],[]⟩ ⟨[],before⟩ ⟨[],[]⟩
  have gate : ChargedSegment (tick (C := C) live) (.prior stop)
      (.emit wire flag d w z pad (bank [a]) A) [] 1 := by
    refine ⟨1,by decide,?_⟩
    simp [execute,tick,inlet,stop,r,A,h,PublicSquarefreeFirstQuotients.preflight,
      PublicSquarefreeGcd.virgin,bank,ne]
  have can := PublicHigherDerivativeTrim.canonical_kept ws (1 : ZMod p) one_ne_zero
  let v : PublicSquarefreeLayerFrame.Result := ⟨h,bank (ws++[1]),⟨(natFrame 2).reverse,[]⟩,
    ⟨[],before++factorFrame (ofDense (ws++[1]),2)⟩,⟨[],[]⟩⟩
  obtain ⟨m,hm,M⟩ := PublicSquarefreeLayerTwoWire.append_positive pad hw h before (ws++[1]) can
  have tail : ChargedSegment (tick (C := C) live) (.emit wire flag d w z pad (bank [a]) A)
      (.emit wire flag d w z pad (bank [a]) (.ready v)) []
      (PublicSquarefreeLayerTwoWire.positiveAppendBudget pad before (ws++[1])) :=
    ⟨m,hm,by rw [on_emit,M]⟩
  have deg : 0<(ofDense (ws++[1])).natDegree := by
    rw [ofDense_degree _ can]
    simpa [List.length_pos_iff] using wpos
  exact ⟨v,a,by simpa only [cap,List.append_nil] using (front.join gate).join tail,
    deg,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨l,i,rfl⟩,spare⟩

/-- The same execution, forgetting the retired-divisor extent. -/
theorem serial_unit_second_layer {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialNextLayer.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (before : List PackedCell) (O : Ports) (ws cs : List (ZMod p))
    (wpos : ws ≠ [])
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (unit : normalize (EuclideanDomain.gcd R G)=1) (hw : width p=rawWidth p+pad.toNat)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialNextLayer.tick live) s
      (.gcd wire flag d w z pad ⟨[],before⟩ (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩))
      out t) :
    ∃ (v : PublicSquarefreeLayerFrame.Result) (a : ZMod p),
      ChargedSegment (tick live) (.prior s) (.emit wire flag d w z pad (bank [a]) (.ready v)) out
        (t+(E.budget+1+PublicEuclidMonic.unitCost p+1)+1+
          PublicSquarefreeLayerTwoWire.positiveAppendBudget pad before (ws++[1])) ∧
      0<(ofDense (ws++[1])).natDegree ∧
      v.z=bank (ws++[1]) ∧ v.keep.y=bank ([1] : List (ZMod p)) ∧ v.keep.nextC=bank (cs++[1]) ∧
      v.keep.row.output=O.normalized ∧
      v.block=⟨[],before++factorFrame (ofDense (ws++[1]),2)⟩ ∧
      v.count=⟨[],[]⟩ ∧ v.tags=⟨(natFrame 2).reverse,[]⟩ ∧
      ∃ (l : ConductorLiveAccumulation.Layout) (i : ℕ), v.keep.row=bankRow (p := p) O l i := by
  obtain ⟨v,a,T,deg,Z,Y,Cword,row,block,count,tag,layout,_⟩ :=
    serial_unit_second_layer_with_spare live s wire flag d w z pad before O ws cs wpos E unit hw out t H
  exact ⟨v,a,T,deg,Z,Y,Cword,row,block,count,tag,layout⟩

/-- Complete the nonunit second-GCD arm on the original parked output.
Both quotient divisions are charged once; a unit quotient emits no block. -/
theorem serial_nonunit_second_layer {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialNextLayer.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (before : List PackedCell) (O : Ports) (ws cs : List (ZMod p))
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (auth : PublicEuclidMonic.Spent p O.fixed)
    (same : normalize (EuclideanDomain.gcd R G) =
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (nonunit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) ≠ 1)
    (hw : width p=rawWidth p+pad.toNat) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialNextLayer.tick live) s
      (.gcd wire flag d w z pad ⟨[],before⟩ (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩))
      out t) :
    let W := ofDense (ws++[1])
    let C₀ := ofDense (cs++[1])
    let Y := normalize (EuclideanDomain.gcd W C₀)
    ∃ (r : PublicSquarefreeFirstQuotients.Result) (v : PublicSquarefreeLayerFrame.Result)
      (ys zs : List (ZMod p)) (retired : List PackedCell) (e inv ev : List Bool),
      ChargedSegment (tick live) (.prior s) (.emit wire flag d w z pad r.out.work.target (.ready v)) (out++ev)
        (t+(E.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1)+1+
          ownedCost p ws.length cs.length (paddedCoefficients ys).length retired.length inv.length+
          1+PublicSquarefreeLayerTwoWire.appendBudget pad before zs) ∧
      Outcome O Y W C₀ r ∧ v.keep=PublicSquarefreeLayerFrame.parked r ∧ v.z=r.z ∧
      v.tags.rest=[] ∧ v.count=⟨[],[]⟩ ∧ r.out.work=PublicRemainderSecond.blank ∧ ys≠[] ∧ ofDense (ys++[1])=Y ∧
      (∃ last : Terminal p, r.out=PublicQuotientComplete.saved O ys last) ∧
      v.block=⟨[],before++(PublicSquarefreeLayerTwoWire.optionalBlock (W /ₘ Y)).flatMap factorFrame⟩ := by
  dsimp only
  obtain ⟨r,ys,retired,e,inv,ev,Q,Hr,clean,monic,hy,Yeq,last⟩ :=
    serial_second_quotients live s wire flag d w z pad ⟨[],before⟩ O ws cs E auth same nonunit out t H
  obtain ⟨v,zs,T,K,V,tag,count,B⟩ :=
    append_second_quotient live s wire flag d w z pad before O _ _ _ r Hr clean monic hw _ _ Q
  exact ⟨r,v,ys,zs,retired,e,inv,ev,T,Hr,K,V,tag,count,clean,hy,Yeq,last,B⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialSecondLayer
