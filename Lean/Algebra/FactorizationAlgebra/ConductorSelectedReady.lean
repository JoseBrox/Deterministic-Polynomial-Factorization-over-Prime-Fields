
import FactorizationAlgebra.ConductorBetaFirst
import FactorizationAlgebra.ConductorComputedBetaListSymbol


namespace PrimeFieldFactorization.ConductorSelectedReady

open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (exponentFold)
open PrimeFieldSetupLedger.GateReply (Query Event GateState ReplyHead)
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open PrimeFieldSetupLedger.ScalarSymbolReply (Frozen readyAt)
open PrimeFieldSetupLedger.PreparedSymbolClock (Retained)
open PrimeFieldSetupLedger.ComputedBetaSymbol (ports)
open ConductorFlagTape (In)
open ConductorFixedScalarTape (Lane)
open ConductorScalarSymbolTape (Mount)
open ConductorReferenceClock (Input Ending callbacks)
open ConductorComputedBetaListSymbol (SignedPacket fixedList mounted_list)
open ConductorFixedAssembly (Fixed evalFixed)
open ConductorSplitSite (Site)
open ConductorPrincipalWords (wT wN)
open ConductorInputSite (rootFlag orientedSite)
open ConductorAdaptiveCalibration (CalState nextData)
open ConductorFinalSeparator (FinalHit HitSpec literalSymbol)
open SharedCMWitness (discriminantSize)
open ConductorBetaFirst (Result protectedData actualWords controller)

private theorem exp_append (xs ys : List Bool) (e : Nat) :
    exponentFold (xs++ys) e = exponentFold ys (exponentFold xs e) := by
  induction xs generalizing e with
  | nil => rfl
  | cons a xs ih => exact ih _

private theorem exp_reverse (xs : List Bool) (e : Nat) :
    exponentFold xs.reverse e = 2^xs.length*e+represented id xs := by
  induction xs generalizing e with
  | nil => simp [exponentFold,represented]
  | cons b bs ih =>
    simp only [List.reverse_cons,exp_append,ih,exponentFold,represented,id_eq,
      List.length_cons,Nat.pow_succ]
    rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm 2 (2^bs.length)]
    omega

/-- Literal absolute value of an already returned signed exponent, in
the order consumed by the existing binary-power machine. -/
def exponentBits (e : Int) : List Bool :=
  (canonicalBits (e.natAbs.log2+1) e.natAbs).reverse

theorem exponentBits_exact (e : Int) : exponentFold (exponentBits e) 0 = e.natAbs := by
  unfold exponentBits
  rw [exp_reverse,Nat.mul_zero,Nat.zero_add]
  simpa only [canonicalBits,represented_map,id_eq] using (encode_read (e.natAbs.log2+1)
    e.natAbs 0 0 Nat.lt_log2_self (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

structure Lanes where
  evalL : Lane
  evalR : Lane
  productL : Lane
  productR : Lane

def descriptor (x : QuadraticConductorBatch.IntPair × Int) (b : Lanes) : SignedPacket :=
  ⟨x.1,x.2,exponentBits x.2,exponentBits_exact x.2,b.evalL,b.evalR,b.productL,b.productR⟩

/-- Only the physical bank list is supplied independently. There is no
second source of words, signs, or exponent bits. -/
def descriptors (xs : Fixed) (banks : List Lanes) : List SignedPacket :=
  List.zipWith descriptor xs banks

theorem descriptors_exact (xs : Fixed) (banks : List Lanes) (H : xs.length = banks.length) :
    fixedList (descriptors xs banks) = xs := by
  induction xs generalizing banks with
  | nil => cases banks <;> simp [descriptors,fixedList] at *
  | cons a xs ih =>
    cases banks with
    | nil => simp at H
    | cons b bs =>
      have E : xs.length=bs.length := Nat.succ.inj H
      change a :: fixedList (descriptors xs bs) = a::xs
      rw [ih bs E]

structure Wiring where
  w : Nat
  (p raw : List In)
  external : ReplyHead
  trialTail : List Cell
  role : TapeRoles
  (pa py po pm seen bp ep : List Bool)

def selectedClock (W : Wiring) (d : ConductorScan.Data) (cal : CalState) (hit : FinalHit) : Input :=
  ⟨nextData d cal,hit.prime,W.w,W.p,W.raw,W.external,W.trialTail,W.role,
    W.pa,W.py,W.po,W.pm,W.seen,W.bp,W.ep⟩

theorem selectedClock_fields (W : Wiring) (d : ConductorScan.Data) (cal : CalState) (hit : FinalHit) :
    let x := selectedClock W d cal hit
    x.q=hit.prime ∧ x.d.r=d.r ∧ x.d.p=d.p ∧ x.d.avoid=cal.rows.map
      ConductorObservations.Selected.prime++d.avoid := by
  exact ⟨rfl,rfl,rfl,rfl⟩

structure Work where
  left : Mount
  right : Mount
  tail : List Cell
  (lp rp : List Bool)
  (past rest : List ConductorBetaListTape.Command)
  unused : List ConductorBetaListTape.Packet
  earlier : List ConductorBetaListTape.Receipt

def symbolStart {T N : Nat} (x : Input) [Fact x.q.Prime]
    (site : Site x.q T N) (ds : List SignedPacket) (work : Work)
    (g : GateState) (trial : Trial) (cycle : CycleFrame) (base exp : WordHead) :
    PrimeFieldSetupLedger.ComputedBetaListSymbol.State :=
  .entry ((Ending.split g trial true cycle base exp).controller x)
    (mounted_list ds x.q x.w site.left.val site.right.val work.lp work.rp work.past work.rest
      work.unused work.earlier)
    (ports work.left work.right x.w x.w x.q x.d.r work.tail)

/-- The first segment reaches the same clock state that the symbol
phase consumes. The symbol response is locally typed on that original
writer, already rewound; the outer flag parser is not part of this trace. -/
def ReadyTrace {T N : Nat} (x : Input) [Fact x.q.Prime]
    (site : Site x.q T N) (ds : List SignedPacket) (work : Work) : Prop :=
  ∃ (g : GateState) (trial : Trial) (cycle : CycleFrame) (base exp : WordHead)
    (recs : List ConductorBetaListTape.Receipt) (retained : Retained)
    (sa sb : ConductorScalarSymbolTape.Snap) (exponent : List Bool) (symbolCost : Nat),
    let f : Frozen := ⟨.done true cycle base exp,trial,⟨[(.prime,true)],[]⟩⟩
    recs.length=ds.length+work.earlier.length ∧ exponent.length=x.w ∧
    exponentFold exponent 0=(x.q-1)/x.d.r ∧
    ChargedSegment PrimeFieldSetupLedger.ConductorReferenceClock.tick x.mounted
      ((Ending.split g trial true cycle base exp).controller x)
      ((ConductorGateTape.answers x.specs).map .probe++callbacks (true,true,true)) x.budget ∧
    ChargedSegment PrimeFieldSetupLedger.ComputedBetaListSymbol.tick
      (symbolStart x site ds work g trial cycle base exp)
      (.continuing (.reply (.returned (readyAt g x.p x.raw x.external) f (.done true sa sb)
        ⟨[(.symbol,true)],[]⟩) retained)
        ⟨⟨.stop::(List.replicate ds.length .next++work.past),work.rest⟩,work.unused,recs⟩)
      [.raw (.reply .symbol) true] symbolCost

/-- The actual terminal snapshots retain both powered oriented coordinates. -/
def ReadyTraceValues {T N : Nat} (x : Input) [Fact x.q.Prime]
    (site : Site x.q T N) (ds : List SignedPacket) (work : Work) : Prop :=
  ∃ (g : GateState) (trial : Trial) (cycle : CycleFrame) (base exp : WordHead)
    (recs : List ConductorBetaListTape.Receipt) (retained : Retained)
    (sa sb : ConductorScalarSymbolTape.Snap) (exponent : List Bool) (symbolCost : Nat),
    let f : Frozen := ⟨.done true cycle base exp,trial,⟨[(.prime,true)],[]⟩⟩
    recs.length=ds.length+work.earlier.length ∧ exponent.length=x.w ∧
    exponentFold exponent 0=(x.q-1)/x.d.r ∧
    sa.word.rest = [] ∧ sb.word.rest = [] ∧
    sa.consumedValue x.w = (evalFixed x.q T site.left (fixedList ds)).val^((x.q-1)/x.d.r)%x.q ∧
    sb.consumedValue x.w = (evalFixed x.q T site.right (fixedList ds)).val^((x.q-1)/x.d.r)%x.q ∧
    ((sa.consumedValue x.w : ZMod x.q) / (sb.consumedValue x.w : ZMod x.q)) =
      (evalFixed x.q T site.left (fixedList ds) /
        evalFixed x.q T site.right (fixedList ds))^((x.q-1)/x.d.r) ∧
    ChargedSegment PrimeFieldSetupLedger.ConductorReferenceClock.tick x.mounted
      ((Ending.split g trial true cycle base exp).controller x)
      ((ConductorGateTape.answers x.specs).map .probe++callbacks (true,true,true)) x.budget ∧
    ChargedSegment PrimeFieldSetupLedger.ComputedBetaListSymbol.tick
      (symbolStart x site ds work g trial cycle base exp)
      (.continuing (.reply (.returned (readyAt g x.p x.raw x.external) f (.done true sa sb)
        ⟨[(.symbol,true)],[]⟩) retained)
        ⟨⟨.stop::(List.replicate ds.length .next++work.past),work.rest⟩,work.unused,recs⟩)
      [.raw (.reply .symbol) true] symbolCost

theorem ReadyTraceValues.toTrace {T N : Nat} {x : Input} [Fact x.q.Prime]
    {site : Site x.q T N} {ds : List SignedPacket} {work : Work}
    (h : ReadyTraceValues x site ds work) : ReadyTrace x site ds work := by
  obtain ⟨g,tr,c,b,e,r,ret,sa,sb,bs,k,L,Len,V,_,_,_,_,_,C,S⟩ := h
  exact ⟨g,tr,c,b,e,r,ret,sa,sb,bs,k,L,Len,V,C,S⟩

theorem hit_reaches_symbol_values {a : Nat}
    (d : ConductorScan.Data) (cal : CalState) (xs : Fixed) (bound : Nat) (hit : FinalHit)
    (hD : d.D=discriminantSize a) (hr : 2≤d.r) (H : HitSpec a d cal xs bound hit)
    (W : Wiring) (fit : (selectedClock W d cal hit).Fits)
    (banks : List Lanes) (hb : xs.length=banks.length) (work : Work) :
    let x := selectedClock W d cal hit
    let _ : Fact x.q.Prime := ⟨H.site.prime⟩
    let s : Site x.q (wT a) (wN a) := orientedSite H.site.root
    s.left=(hit.root : ZMod x.q) ∧ (hit.symbol : ZMod x.q)=literalSymbol s x.d.r xs ∧
      (x.d.r ∣ x.q-1 ∧ ¬ x.d.r*x.d.r ∣ x.q-1) ∧
      ReadyTraceValues x s (descriptors xs banks) work := by
  let x := selectedClock W d cal hit
  let _ : Fact x.q.Prime := ⟨H.site.prime⟩
  let s : Site x.q (wT a) (wN a) := orientedSite H.site.root
  let ds := descriptors xs banks
  have hg : ConductorScan.arithmeticGate x.d x.q := H.eligible.1
  have hp : x.q.Prime := H.site.prime
  have hTN : wT a^2+x.d.D=4*wN a := by
    change wT a^2+d.D=4*wN a
    rw [hD]
    exact ConductorCMOrder.parity_parameters a
  have hq := ConductorFixedScan.gate_odd x.d hr x.q hg
  have hs : ConductorFixedScan.splitFlag x.d.D x.q=true :=
    (ConductorFixedScan.splitFlag_iff_discriminant _ _ hq).mpr
      ((ConductorFixedScan.discriminant_iff_site _ _ _ _ hq hTN).mpr ⟨s⟩)
  have ht := (ConductorFinalSeparator.finalTest_iff a d cal xs hD hr hit.prime).mpr H.eligible
  have htest := (Bool.and_eq_true_iff.mp ht).2
  change ConductorFixedScan.test x.d (wT a) (wN a) xs x.q=true at htest
  have hflag : ConductorFixedScan.symbolFlag x.d.r (wT a) (wN a) xs x.q ((x.q-1)/x.d.r)=true := by
    simpa only [ConductorFixedScan.test,ConductorScan.test,hg,ite_true,
      ConductorFixedScan.primeFlag,hp,decide_true,hs] using htest
  have F : fixedList ds=xs := descriptors_exact xs banks hb
  have hx : x.bits=(true,true,true) := by simp [Input.bits,hg,ConductorFixedScan.primeFlag,hp,hs]
  obtain ⟨ending,he,trace⟩ := ConductorReferenceClock.reference_clock x fit
  rw [hx] at he trace
  refine ⟨rfl,H.value.2.1,H.valuationOne,?_⟩
  cases ending with
  | gateNo pending saved => simp [Ending.bits] at he
  | composite g trial => simp [Ending.bits] at he
  | split g trial ok cycle base exp =>
    have E : ok=true := by simpa [Ending.bits] using he
    subst ok
    obtain ⟨recs,retained,sa,sb,exponent,L,Len,V,ra,rb,va,vb,B⟩ :=
      ConductorComputedBetaListSymbol.list_reference_symbol_values x fit s ds work.left work.right work.tail
        hg g trial cycle base exp work.lp work.rp work.past work.rest work.unused work.earlier
    have ratio : ((sa.consumedValue x.w : ZMod x.q) / (sb.consumedValue x.w : ZMod x.q)) =
        (evalFixed x.q (wT a) s.left (fixedList ds) /
          evalFixed x.q (wT a) s.right (fixedList ds))^((x.q-1)/x.d.r) := by
      rw [va, vb, div_pow]
      simp [ZMod.natCast_mod, Nat.cast_pow]
    refine ⟨g,trial,cycle,base,exp,recs,retained,sa,sb,exponent,
      1+(ConductorComputedBetaListSymbol.listCost x.w ds+1)+(1+(
        ConductorQuotientExponentTape.prepareCost x.w x.w+ConductorScalarSymbolTape.cost x.w exponent+1)
        +3+(x.p.length+6)),L,Len,V,ra,rb,va,vb,ratio,trace,?_⟩
    simpa only [F,hflag,ite_true,symbolStart] using B

theorem hit_reaches_symbol {a : Nat}
    (d : ConductorScan.Data) (cal : CalState) (xs : Fixed) (bound : Nat) (hit : FinalHit)
    (hD : d.D=discriminantSize a) (hr : 2≤d.r) (H : HitSpec a d cal xs bound hit)
    (W : Wiring) (fit : (selectedClock W d cal hit).Fits)
    (banks : List Lanes) (hb : xs.length=banks.length) (work : Work) :
    let x := selectedClock W d cal hit
    let _ : Fact x.q.Prime := ⟨H.site.prime⟩
    let s : Site x.q (wT a) (wN a) := orientedSite H.site.root
    s.left=(hit.root : ZMod x.q) ∧ (hit.symbol : ZMod x.q)=literalSymbol s x.d.r xs ∧
      (x.d.r ∣ x.q-1 ∧ ¬ x.d.r*x.d.r ∣ x.q-1) ∧
      ReadyTrace x s (descriptors xs banks) work := by
  obtain ⟨hl, hv, ho, ht⟩ := hit_reaches_symbol_values d cal xs bound hit hD hr H W fit banks hb work
  let _ : Fact (selectedClock W d cal hit).q.Prime := ⟨H.site.prime⟩
  exact ⟨hl,hv,ho,ht.toTrace⟩

/-- Bind the returned controller data to the actually reached prepared
symbol request without a second list, root, site, sign, prime, or
acceptance-bit input. Only the reusable physical banks are supplied. -/
theorem controller_reaches_symbol_values {a : Nat} [Fact a.Prime] (ha : 3<a)
    (d : ConductorScan.Data) (u calBound finalBound : Nat) (hD : d.D=discriminantSize a)
    (hr : 2≤d.r) [Fact d.r.Prime] [Fact d.p.Prime] (hu : rootFlag a d.p u=true)
    (out : Result) (H : controller a d u calBound finalBound = some out)
    (W : Wiring) (banks : List Lanes) (hb : out.solution.fixed.length=banks.length) (work : Work)
    (fit : (selectedClock W (protectedData a calBound (actualWords out.beta out.basis) d)
      out.cal out.separator).Fits) :
    let dp := protectedData a calBound (actualWords out.beta out.basis) d
    let x := selectedClock W dp out.cal out.separator
    ∃ hs : HitSpec a dp out.cal out.solution.fixed finalBound out.separator,
      let _ : Fact x.q.Prime := ⟨hs.site.prime⟩
      let s : Site x.q (wT a) (wN a) := orientedSite hs.site.root
      x.q=out.separator.prime ∧ x.d.p=d.p ∧ x.d.r=d.r ∧
      s.left=(out.separator.root : ZMod x.q) ∧
      (out.separator.symbol : ZMod x.q)=literalSymbol s x.d.r out.solution.fixed ∧
      (x.d.r ∣ x.q-1 ∧ ¬ x.d.r*x.d.r ∣ x.q-1) ∧
      ReadyTraceValues x s (descriptors out.solution.fixed banks) work := by
  let dp := protectedData a calBound (actualWords out.beta out.basis) d
  have hs : HitSpec a dp out.cal out.solution.fixed finalBound out.separator :=
    (ConductorBetaFirst.controller_sound ha d u calBound finalBound hD hr hu out H).2.1
  exact ⟨hs,rfl,rfl,rfl,hit_reaches_symbol_values dp out.cal out.solution.fixed finalBound out.separator
    hD hr hs W fit banks hb work⟩

theorem controller_reaches_symbol {a : Nat} [Fact a.Prime] (ha : 3<a)
    (d : ConductorScan.Data) (u calBound finalBound : Nat) (hD : d.D=discriminantSize a)
    (hr : 2≤d.r) [Fact d.r.Prime] [Fact d.p.Prime] (hu : rootFlag a d.p u=true)
    (out : Result) (H : controller a d u calBound finalBound = some out)
    (W : Wiring) (banks : List Lanes) (hb : out.solution.fixed.length=banks.length) (work : Work)
    (fit : (selectedClock W (protectedData a calBound (actualWords out.beta out.basis) d)
      out.cal out.separator).Fits) :
    let dp := protectedData a calBound (actualWords out.beta out.basis) d
    let x := selectedClock W dp out.cal out.separator
    ∃ hs : HitSpec a dp out.cal out.solution.fixed finalBound out.separator,
      let _ : Fact x.q.Prime := ⟨hs.site.prime⟩
      let s : Site x.q (wT a) (wN a) := orientedSite hs.site.root
      x.q=out.separator.prime ∧ x.d.p=d.p ∧ x.d.r=d.r ∧
      s.left=(out.separator.root : ZMod x.q) ∧
      (out.separator.symbol : ZMod x.q)=literalSymbol s x.d.r out.solution.fixed ∧
      (x.d.r ∣ x.q-1 ∧ ¬ x.d.r*x.d.r ∣ x.q-1) ∧
      ReadyTrace x s (descriptors out.solution.fixed banks) work := by
  obtain ⟨hs,hq,hp,hr',hl,hv,ho,ht⟩ :=
    controller_reaches_symbol_values ha d u calBound finalBound hD hr hu out H W banks hb work fit
  let _ : Fact (selectedClock W (protectedData a calBound (actualWords out.beta out.basis) d)
    out.cal out.separator).q.Prime := ⟨hs.site.prime⟩
  exact ⟨hs,hq,hp,hr',hl,hv,ho,ht.toTrace⟩

end PrimeFieldFactorization.ConductorSelectedReady
