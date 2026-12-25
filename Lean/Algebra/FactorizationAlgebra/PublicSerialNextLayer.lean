import FactorizationAlgebra.PublicSerialIngress
import FactorizationAlgebra.PublicSquarefreeLayerTwo

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialNextLayer

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicSerialIngress (FramedState serialFramedTick)
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicQuotientComplete (Ports Terminal bank bankRow saved oneWord)
open ConductorLiveAccumulation (Layout)
open PublicRemainderSettle (Wipe wipeCost)
open PublicSquarefreeGcd (virgin InnerAdmission)
open PublicSquarefreeLayerTwo (Hold hold)
set_option autoImplicit false
variable {C k : ℕ}

inductive State (C k : ℕ) where
  | prior (s : FramedState C k) (reserved : PackedHead)
  | prep (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
      (s : PublicSquarefreeLayerTwo.State) (reserved : PackedHead)
  | gcd (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
      (earlier : PackedHead) (s : PublicSquarefreeGcd.State)

private def inlet (extra : PackedHead) : FramedState C k → Option (State C k)
  | .frame wire flag d w z false keepPad (.ready v) =>
    if virgin extra && PublicSquarefreeLayerTwo.preflight v then
      some (.prep wire flag d w z keepPad (.read .low v) extra)
    else none
  | _ => none

/-- Only head roles change. The two erased packed heads and the
separately reserved head are distinct from the original pair and block. -/
def startGcd (x : Wipe PackedCell) (h : Hold) (q extra : PackedHead) : PublicSquarefreeGcd.State :=
  .copyW (PublicSquarefreeGcd.copy h.keep.y q)
    ⟨h.keep.row,h.keep.b,⟨⟨x.past,x.rest⟩,h.keep.spare,h.count⟩⟩ h.keep.nextC extra

def tick (live : Lanes) : State C k → State C k × List Bool
  | .prior s extra =>
    match inlet extra s with
    | some v => (v,[])
    | none => let v := serialFramedTick live s; (.prior v.1 extra,v.2)
  | .prep wire flag d w z keepPad (.wipeOld ⟨.done,ps,rs⟩ h q) extra =>
    (.gcd wire flag d w z keepPad h.earlier (startGcd ⟨.done,ps,rs⟩ h q extra),[])
  | .prep wire flag d w z keepPad s extra =>
    let v := PublicSquarefreeLayerTwo.tick s; (.prep wire flag d w z keepPad v.1 extra,v.2)
  | .gcd wire flag d w z keepPad earlier s =>
    let v := PublicSquarefreeGcd.tick s; (.gcd wire flag d w z keepPad earlier v.1,v.2)

private theorem ready_prior (live : Lanes) (extra : PackedHead) (s : FramedState C k)
    (H : (inlet extra s).isSome = true) : serialFramedTick live s = (s,[]) := by
  cases s with
  | prior _ => simp [inlet] at H
  | unitWipe _ _ _ _ _ _ _ => simp [inlet] at H
  | frame wire flag d w z fromUnit keepPad f =>
    cases fromUnit <;> cases f <;> first | rfl | simp [inlet] at H

private theorem next_tag (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
    (v : PublicSquarefreeLayerFrame.Result) (extra : PackedHead) (T : v.tags.rest=natFrame 2) :
    execute (tick (C := C) live) 4 (.prep wire flag d w z keepPad (.read .low v) extra)=
      (.prep wire flag d w z keepPad
        (.wipeTag ⟨.erase,.sep::.data true::.data false::v.tags.past,[]⟩ (hold v) v.z) extra,[]) := by
  rw [PublicSquarefreeLayerTwo.tag_two_cells] at T
  simp [execute,tick,PublicSquarefreeLayerTwo.tick,PublicSquarefreeLayerTwo.moveTag,T,hold]

private theorem clear_tag (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
    (h : Hold) (x : PackedHead) (extra : PackedHead) (ps : List PackedCell) :
    execute (tick (C := C) live) (ps.length+2)
      (.prep wire flag d w z keepPad (.wipeTag ⟨.erase,ps,[]⟩ h x) extra)=
      (.prep wire flag d w z keepPad (.wipeOld ⟨.begin,x.past,x.rest⟩ h ⟨[],[]⟩) extra,[]) := by
  induction ps with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons,show as.length+1+2=as.length+2+1 by omega,execute.eq_2]
    simpa [tick,PublicSquarefreeLayerTwo.tick,PublicRemainderSettle.wipeTick] using ih

private def wiped (s : Wipe PackedCell) : Bool :=
  match s.mode with | .done => true | _ => false

private theorem enter_gcd (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
    (h : Hold) (xs : List PackedCell) (extra : PackedHead) :
    ChargedSegment (tick (C := C) live)
      (.prep wire flag d w z keepPad (.wipeOld ⟨.begin,[],xs⟩ h ⟨[],[]⟩) extra)
      (.gcd wire flag d w z keepPad h.earlier (startGcd ⟨.done,[],[]⟩ h ⟨[],[]⟩ extra))
      [] (wipeCost xs.length+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick wiped
    (fun s => State.prep (C := C) wire flag d w z keepPad (.wipeOld s h ⟨[],[]⟩) extra)
    (fun s => .gcd wire flag d w z keepPad h.earlier (startGcd s h ⟨[],[]⟩ extra))
    ?_ ?_ ?_ _ _ ⟨.done,[],[]⟩ [] (PublicRemainderSettle.wipe_exact xs) rfl
  all_goals
    rintro ⟨m,ps,rs⟩ H
    cases m <;> first | rfl | cases H

theorem on_gcd (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
    (earlier : PackedHead) (s : PublicSquarefreeGcd.State) (t : ℕ) :
    execute (tick (C := C) live) t (.gcd wire flag d w z keepPad earlier s)=
      let q := execute PublicSquarefreeGcd.tick t s
      (.gcd wire flag d w z keepPad earlier q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

/-- Enter the next Euclid chain after the tag head is already at its
right boundary. Both released heads are erased on the real board. -/
theorem from_wipe_tag {p : ℕ} [Fact p.Prime] (live : Lanes)
    (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
    (v : PublicSquarefreeLayerFrame.Result) (O : Ports) (l : Layout) (i : ℕ)
    (ys cs : List (ZMod p)) (yp : ys ≠ []) (cp : cs ≠ [])
    (row : v.keep.row=bankRow (p := p) O l i) (one : v.keep.b=oneWord p)
    (Y : v.keep.y=bank (ys++[1])) (Cs : v.keep.nextC=bank (cs++[1]))
    (pre : PublicSquarefreeLayerTwo.preflight v=true) (ps : List PackedCell)
    (auth : PublicEuclidMonic.Spent p O.fixed) :
    let inletState := startGcd ⟨.done,[],[]⟩ (hold v) ⟨[],[]⟩ ⟨[],[]⟩
    ∃ a : InnerAdmission p inletState (ofDense (ys++[1])) (ofDense (cs++[1])),
      a.ports=O ∧ a.ws=ys ∧ a.cs=cs ∧
      ChargedSegment (tick (C := C) live)
        (.prep wire flag d w z keepPad (.wipeTag ⟨.erase,ps,[]⟩ (hold v) v.z) ⟨[],[]⟩)
        (.gcd wire flag d w z keepPad v.block (.run (.prior a.chain) ⟨bank (ys++[1]),bank (cs++[1])⟩))
        a.events (ps.length+2+(wipeCost v.z.rest.length+1)+a.cost) ∧
      a.cost=PublicSquarefreeGcd.mountedAdmissionCost p v.keep.y.rest.length v.keep.nextC.rest.length := by
  dsimp only
  have Q : v.z.past=[] ∧ v.keep.spare=⟨[],[]⟩ ∧ v.count=⟨[],[]⟩ := by
    have H := pre
    simp only [PublicSquarefreeLayerTwo.preflight,virgin,Bool.and_eq_true,List.isEmpty_iff] at H
    refine ⟨H.1.1.1.2,?_,?_⟩
    · cases K : v.keep.spare
      simp only [K] at H
      rcases H.1.1.1.1.1.1 with ⟨rfl,rfl⟩
      rfl
    · cases K : v.count
      simp only [K] at H
      have P := H.1.1.1.1.1.2
      have R := H.1.1.1.1.2
      subst_vars
      rfl
  have B : ChargedSegment (tick (C := C) live)
      (.prep wire flag d w z keepPad (.wipeTag ⟨.erase,ps,[]⟩ (hold v) v.z) ⟨[],[]⟩)
      (.prep wire flag d w z keepPad (.wipeOld ⟨.begin,v.z.past,v.z.rest⟩ (hold v) ⟨[],[]⟩) ⟨[],[]⟩)
      [] (ps.length+2) :=
    ⟨_,Nat.le_refl _,clear_tag live wire flag d w z keepPad (hold v) v.z ⟨[],[]⟩ ps⟩
  have B' := B
  rw [Q.1] at B'
  have K := enter_gcd (C := C) live wire flag d w z keepPad (hold v) v.z.rest ⟨[],[]⟩
  let launch := startGcd ⟨.done,[],[]⟩ (hold v) ⟨[],[]⟩ ⟨[],[]⟩
  let old : Terminal p := ⟨l,i,[]⟩
  have L : launch=PublicSquarefreeGcd.start (saved O cs old) (bank (ys++[1])) ⟨[],[]⟩ := by
    simp only [launch,startGcd,hold,Y,Cs,row,one,Q.2.1,Q.2.2,
      PublicSquarefreeGcd.start,saved,old,PublicRemainderSecond.blank]
  have admit := PublicSquarefreeGcd.mounted_admission_exact O ys cs old yp cp auth
  rw [← L] at admit
  obtain ⟨a,aport,ay,ac,acost⟩ := admit
  obtain ⟨n,hn,N⟩ := a.launch
  have Wd : bank (ys++[1])=bank (a.ws++[1]) := by rw [ay]
  have Cd : bank (cs++[1])=bank (a.cs++[1]) := by rw [ac]
  have G : ChargedSegment (tick (C := C) live)
      (.gcd wire flag d w z keepPad v.block launch)
      (.gcd wire flag d w z keepPad v.block (.run (.prior a.chain) ⟨bank (ys++[1]),bank (cs++[1])⟩))
      a.events a.cost := by
    refine ⟨n,hn,?_⟩
    rw [on_gcd (C := C) live wire flag d w z keepPad v.block _ n,N,Wd,Cd]
  exact ⟨a,aport,ay,ac,by simpa only [List.nil_append] using (B'.join K).join G,
    by simpa only [Y,Cs,bank] using acost⟩

/-- Start the actual next GCD from the two retained heads and original
row. No divisibility shortcut, remount, or arithmetic replay is used. -/
theorem serial_next_gcd {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : FramedState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (keepPad : Bool)
    (v : PublicSquarefreeLayerFrame.Result) (O : Ports) (l : Layout) (i : ℕ)
    (ys cs : List (ZMod p)) (yp : ys ≠ []) (cp : cs ≠ [])
    (row : v.keep.row=bankRow (p := p) O l i) (one : v.keep.b=oneWord p)
    (Y : v.keep.y=bank (ys++[1])) (Cs : v.keep.nextC=bank (cs++[1]))
    (pre : PublicSquarefreeLayerTwo.preflight v=true) (T : v.tags.rest=natFrame 2)
    (auth : PublicEuclidMonic.Spent p O.fixed) (out : List Bool) (t : ℕ)
    (H : ChargedSegment (serialFramedTick live) s (.frame wire flag d w z false keepPad (.ready v)) out t) :
    let inletState := startGcd ⟨.done,[],[]⟩ (hold v) ⟨[],[]⟩ ⟨[],[]⟩
    ∃ a : InnerAdmission p inletState (ofDense (ys++[1])) (ofDense (cs++[1])),
      a.ports=O ∧ a.ws=ys ∧ a.cs=cs ∧
      ChargedSegment (tick live) (.prior s ⟨[],[]⟩)
        (.gcd wire flag d w z keepPad v.block (.run (.prior a.chain) ⟨bank (ys++[1]),bank (cs++[1])⟩))
        (out++a.events) (t+PublicSquarefreeLayerTwo.prepBudget v+a.cost) ∧
      a.cost=PublicSquarefreeGcd.mountedAdmissionCost p v.keep.y.rest.length v.keep.nextC.rest.length := by
  dsimp only
  let extra : PackedHead := ⟨[],[]⟩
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
      (.prep wire flag d w z keepPad (.read .low v) extra) [] 1 :=
    ⟨1,by decide,by simp [execute,tick,inlet,stop,extra,virgin,pre]⟩
  let ps := .sep::.data true::.data false::v.tags.past
  have A : ChargedSegment (tick (C := C) live) (.prep wire flag d w z keepPad (.read .low v) extra)
      (.prep wire flag d w z keepPad (.wipeTag ⟨.erase,ps,[]⟩ (hold v) v.z) extra) [] 4 :=
    ⟨4,by decide,next_tag live wire flag d w z keepPad v extra T⟩
  obtain ⟨a,ap,ay,ac,G,hcost⟩ :=
    from_wipe_tag live wire flag d w z keepPad v O l i ys cs yp cp row one Y Cs pre ps auth
  have cost : t+PublicSquarefreeLayerTwo.prepBudget v+a.cost =
      t+1+4+(ps.length+2+(wipeCost v.z.rest.length+1)+a.cost) := by
    simp only [PublicSquarefreeLayerTwo.prepBudget,hold,ps,List.length_cons]
    omega
  refine ⟨a,ap,ay,ac,?_,hcost⟩
  rw [cost]
  simpa only [extra,List.append_nil] using ((front.join gate).join A).join G

/-- For a nonunit inner gcd whose actual updated c is also nonunit,
carry its emitted block and continue on the authentic y,c′ lanes.
The retained sum of degrees pays the same exact next GCD span cap. -/
theorem serial_first_then_next {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialIngress.FirstBlockState C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (O : Ports)
    (ws cs : List (ZMod p)) (wpos : ws ≠ [])
    {chain : PublicEuclidChain.State} {span : ℕ} {R G : (ZMod p)[X]}
    (E : PublicEuclidChain.Receipt span chain O.word O.fixed O.original O.normalized R G)
    (auth : PublicEuclidMonic.Spent p O.fixed)
    (same : normalize (EuclideanDomain.gcd R G) =
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (nonunit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) ≠ 1)
    (more : ofDense (cs++[1]) /ₘ
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) ≠ 1)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialIngress.serialFirstBlockTick live) s
      (.inner wire flag d w z (.run (.prior chain) ⟨bank (ws++[1]),bank (cs++[1])⟩)) out t) :
    let W := ofDense (ws++[1])
    let C₀ := ofDense (cs++[1])
    let Y := normalize (EuclideanDomain.gcd W C₀)
    let Z := W /ₘ Y
    let C₁ := C₀ /ₘ Y
    ∃ (v : PublicSquarefreeLayerFrame.Result) (ys zs next : List (ZMod p))
      (retired : List PackedCell) (e inv ev : List Bool)
      (a : InnerAdmission p (startGcd ⟨.done,[],[]⟩ (hold v) ⟨[],[]⟩ ⟨[],[]⟩) (ofDense (ys++[1])) (ofDense (next++[1]))),
      ChargedSegment (tick live) (.prior (.prior s) ⟨[],[]⟩)
        (.gcd wire flag d w z (decide (p=2)) v.block
          (.run (.prior a.chain) ⟨bank (ys++[1]),bank (next++[1])⟩))
        ((out++ev)++a.events)
        (t+(E.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1)+1+
          (PublicSquarefreeFirstQuotients.ownedCost p ws.length cs.length
            (paddedCoefficients ys).length retired.length inv.length+1+
            PublicSquarefreeLayerFrame.budgetMode (decide (p=2)) p zs)+
          PublicSquarefreeLayerTwo.prepBudget v+a.cost) ∧
      v.block=⟨[],(PublicSquarefreeLayerFrame.semanticBlocks Z).flatMap factorFrame⟩ ∧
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
  obtain ⟨r,v,ys,zs,retired,e,inv,ev,S,run,Hyr,Hcr,_,block,_,last,row,one,Yv,Spare,Count,Zv,tags⟩ :=
    PublicSerialIngress.serial_nonunit_first_layer live s wire flag d w z O ws cs E auth same nonunit out t H
  have Yeq : ofDense (ys++[1])=Y := by
    obtain ⟨rs,can,B,V⟩ := run.y
    have read := readPadded_padded rs can
    change readPadded (bank rs).rest = _ at read
    rw [← B] at read
    have rY : r.out.g=bank (ys++[1]) := Hyr.symm.trans Yv
    rw [rY] at read
    have mon := PublicHigherDerivativeTrim.canonical_kept ys (1 : ZMod p) one_ne_zero
    have read' := readPadded_padded (ys++[1]) mon
    change readPadded (paddedCoefficients (ys++[1]))=some _ at read
    rw [read'] at read
    exact (congrArg Prod.snd (Option.some.inj read)).trans V
  have DW : W.natDegree=ws.length := by
    rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept ws (1 : ZMod p) one_ne_zero)]
    simp
  have W₁ : W≠1 := by intro h; rw [h,natDegree_one] at DW; exact wpos (List.length_eq_zero_iff.mp DW.symm)
  obtain ⟨hy,_,hc,_,prod,progress,_⟩ := squarefreeFiltrationStep W C₀
    (PublicSquarefreeDivision.monic_dense _) (PublicSquarefreeDivision.monic_dense _) W₁
  obtain ⟨rows,canonical,word,poly⟩ := run.nextC
  obtain ⟨next,hnext⟩ := PublicSquarefreeGcd.leading_one_words rows (poly.symm ▸ hc) (ofDense_degree rows canonical)
  have Nextv : v.keep.nextC=bank (next++[1]) := Hcr.trans (by rwa [hnext] at word)
  have Ceq : ofDense (next++[1])=C₁ := by rwa [hnext] at poly
  have monoOne : ofDense ([1] : List (ZMod p))=1 := by
    ext j
    cases j <;> simp [ofDense,coeff_one]
  have yp : ys≠[] := by
    rintro rfl
    exact nonunit (Yeq.symm.trans monoOne)
  have cp : next≠[] := by
    rintro rfl
    exact more (Ceq.symm.trans monoOne)
  have pre : PublicSquarefreeLayerTwo.preflight v=true := by
    simp [PublicSquarefreeLayerTwo.preflight,PublicSquarefreeGcd.virgin,
      Spare,Count,Zv,Yv,Nextv,one,bank,oneWord]
  obtain ⟨a,aO,aY,aC,A,_⟩ := serial_next_gcd live (.prior s) wire flag d w z (decide (p=2))
    v O last.layout last.pos ys next yp cp row one Yv Nextv pre tags auth (out++ev) _ S
  have sum : Y.natDegree+C₁.natDegree=C₀.natDegree := by
    rw [← natDegree_mul hy.ne_zero hc.ne_zero,prod]
  have DY : Y.natDegree=ys.length := by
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

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialNextLayer
