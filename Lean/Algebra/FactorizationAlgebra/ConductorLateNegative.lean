import FactorizationAlgebra.ConductorSelectedPrefix

namespace PrimeFieldFactorization.ConductorLateNegative

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (exponentFold)
open PrimeFieldSetupLedger.GateReply (Event Query GateState ReplyHead writerAt)
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open PrimeFieldSetupLedger.ScalarSymbolReply (Frozen framedAt)
open PrimeFieldSetupLedger.PreparedSymbolClock (Retained)
open PrimeFieldSetupLedger.RawCandidateReturn (Writer)
open ConductorFlagTape (In)
open ConductorReferenceClock (Input Ending callbacks)
open ConductorSelectedReady (Wiring Work Lanes symbolStart descriptors descriptors_exact)
open ConductorSelectedPrefix (clockAt startAt Parked)
open ConductorFixedAssembly (Fixed evalFixed)
open ConductorSplitSite (Site)
open ConductorWitnessTransfer (OffSupports)
open ConductorPrincipalWords (wT wN)
open ConductorInputSite (chooseRoot orientedSite)
open ConductorSelectedParser (Old)

structure Released where
  frozen : Frozen
  left : ConductorScalarSymbolTape.Snap
  right : ConductorScalarSymbolTape.Snap
  localReply : ReplyHead
  arithmetic : Retained
  bank : ConductorBetaListTape.Retained

/-- Only the actual computed false symbol on the already parked writer
is a miss. The truth bit is not read from an external port again. The
released arithmetic archive has no second predicate-writer cursor. -/
def takeFalse (s : Old) (w : List Bool) : Option (Writer × Released) :=
  match s with
  | .continuing (.reply (.returned p f (.done false sa sb) h) r) b =>
    if p.mode=.framed ∧ p.writer.mode=.gate ∧ p.writer.unread=[] ∧ p.writer.right=[] ∧
        h.past=[(.symbol,false)] ∧ h.right=[] then
      some (⟨p,w⟩,⟨f,sa,sb,h,r,b⟩)
    else none
  | _ => none

inductive State where
  | driving (s : Old) (writePast : List Bool)
  | rejected (writer : Writer) (released : Released)
  | next (s : ConductorSelectedPrefix.Ref) (writePast : List Bool) (released : Released)

def tick (nextInput : Input) : State → State × List Event
  | .driving old w =>
    match takeFalse old w with
    | some (v,r) => (.rejected v r,[])
    | none =>
      let z := PrimeFieldSetupLedger.ComputedBetaListSymbol.tick old
      (.driving z.1 w,z.2)
  | .rejected v r => (.next (startAt nextInput v) v.outputPast r,[])
  | s@(.next _ _ _) => (s,[])

private theorem parked_idle {s : Old} {w : List Bool} {v : Writer} {r : Released}
    (H : takeFalse s w=some (v,r)) :
    PrimeFieldSetupLedger.ComputedBetaListSymbol.tick s=(s,[]) := by
  cases s with
  | continuing c bank =>
    cases c with
    | reply o ret =>
      cases o with
      | returned p f a h =>
        cases a with
        | done b sa sb =>
          cases b with
          | true => simp [takeFalse] at H
          | false =>
            unfold takeFalse at H
            split at H
            next h =>
              simp [PrimeFieldSetupLedger.ComputedBetaListSymbol.tick,
                PrimeFieldSetupLedger.PreparedSymbolClock.tick,
                PrimeFieldSetupLedger.ScalarSymbolReply.tick,
                PrimeFieldSetupLedger.GateReply.tick,h.1,h.2.1]
            next h => simp at H
        | _ => simp [takeFalse] at H
      | _ => simp [takeFalse] at H
    | _ => simp [takeFalse] at H
  | _ => simp [takeFalse] at H

private theorem quiet {s : Old} (H : PrimeFieldSetupLedger.ComputedBetaListSymbol.tick s=(s,[]))
    (n : Nat) : execute PrimeFieldSetupLedger.ComputedBetaListSymbol.tick n s=(s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,H,ih,List.nil_append]

theorem lift_false (nextInput : Input) (w : List Bool)
    {a z : Old} {out : List Event} {C : Nat} {v : Writer} {r : Released}
    (S : ChargedSegment PrimeFieldSetupLedger.ComputedBetaListSymbol.tick a z out C)
    (H : takeFalse z w=some (v,r)) :
    ChargedSegment (tick nextInput) (.driving a w) (.rejected v r) out (C+1) := by
  obtain ⟨n,hn,E⟩ := S
  suffices T : ∀ (k : Nat) (s : Old) (o : List Event),
      execute PrimeFieldSetupLedger.ComputedBetaListSymbol.tick k s=(z,o) →
      ∃ j ≤ k+1, execute (tick nextInput) j (.driving s w)=(.rejected v r,o) by
    obtain ⟨j,hj,L⟩ := T n a out E
    exact ⟨j,by omega,L⟩
  intro k
  induction k with
  | zero =>
    intro s o E
    change (s,([] : List Event))=(z,o) at E
    cases E
    exact ⟨1,by omega,by simp [execute,tick,H]⟩
  | succ n ih =>
    intro s o E
    cases J : takeFalse s w with
    | some pair =>
      obtain ⟨v',r'⟩ := pair
      rw [quiet (parked_idle J)] at E
      cases E
      exact ⟨1,by omega,by simp [execute,tick,H]⟩
    | none =>
      rw [execute.eq_2] at E
      let step := PrimeFieldSetupLedger.ComputedBetaListSymbol.tick s
      let tail := execute PrimeFieldSetupLedger.ComputedBetaListSymbol.tick n step.1
      have tf : tail.1=z := congrArg Prod.fst E
      have stepE : tail=(z,tail.2) := Prod.ext tf rfl
      have hOut : step.2++tail.2=o := congrArg Prod.snd E
      obtain ⟨k,hk,K⟩ := ih _ _ stepE
      refine ⟨k+1,by omega,?_⟩
      simp only [execute.eq_2,tick,J]
      change ((execute (tick nextInput) k (.driving step.1 w)).1,
        step.2++(execute (tick nextInput) k (.driving step.1 w)).2)=_
      simp only [K,hOut]

def missedAt (x : Input) (g : GateState) (w : List Bool) : Writer :=
  ⟨framedAt g x.p x.raw x.external false,w⟩

def endedFalse (x : Input) (g : GateState) (r : Released) : Old :=
  .continuing (.reply (.returned (framedAt g x.p x.raw x.external false)
    r.frozen (.done false r.left r.right) r.localReply) r.arithmetic) r.bank

theorem takeFalse_exact (x : Input) (g : GateState) (w : List Bool) (r : Released)
    (H : r.localReply=⟨[(.symbol,false)],[]⟩) :
    takeFalse (endedFalse x g r) w=some (missedAt x g w,r) := by
  cases r
  cases H
  rfl

theorem missedAt_writer (x : Input) (g : GateState) (w : List Bool) :
    let v := missedAt x g w
    v.old.writer=writerAt ([.bit false,.bit true,.bit true,.bit true]++x.p) ∧
    v.old.rawPast=[.bit false,.bit true,.bit true,.bit true]++x.raw ∧
    v.old.replies=x.external ∧ v.outputPast=w ∧ Parked v :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem same_writer_next (W : Wiring) (d : ConductorScan.Data) (q : Nat)
    (v : Writer) (H : Parked v) (r : Released) :
    execute (tick (clockAt W d q)) 1 (.rejected v r) =
      (.next ((clockAt (ConductorSelectedPrefix.carry W v) d q).mounted) v.outputPast r,[]) := by
  dsimp only [execute,tick]
  rw [ConductorSelectedPrefix.startAt_carry W d q v H]
  rfl

/-- Use the already calibrated controller packets and its exact
post-calibration support/exclusion data at a particular candidate.
No earlier rejection is inferred from the final first-hit receipt. -/
def candidateClock (W : Wiring) (v : Writer) (a calBound q : Nat)
    (d : ConductorScan.Data) (out : ConductorBetaFirst.Result) : Input :=
  clockAt (ConductorSelectedPrefix.carry W v)
    (ConductorAdaptiveCalibration.nextData (ConductorBetaFirst.protectedData a calBound
      (ConductorBetaFirst.actualWords out.beta out.basis) d) out.cal) q

theorem equal_supported_false {a q r : Nat} [Fact q.Prime] (s : Site q (wT a) (wN a))
    (xs : Fixed) (S : OffSupports (wT a) (wN a) xs q)
    (E : (evalFixed q (wT a) s.left xs)^((q-1)/r) =
         (evalFixed q (wT a) s.right xs)^((q-1)/r)) :
    (evalFixed q (wT a) s.left xs)^((q-1)/r) ≠ 0 ∧
    (evalFixed q (wT a) s.right xs)^((q-1)/r) ≠ 0 ∧
    ConductorFixedScan.symbolFlag r (wT a) (wN a) xs q ((q-1)/r)=false := by
  obtain ⟨h₁,h₂⟩ := ConductorFinalSeparator.supported_nonzero s xs S
  refine ⟨pow_ne_zero _ h₁,pow_ne_zero _ h₂,?_⟩
  by_contra hf
  have H := (ConductorFixedAssembly.probe_iff_fixed q r (wT a) (wN a) s xs).mp
    (Bool.eq_true_of_not_eq_false hf)
  exact H.2 E

def MissTrace {T N : Nat} (x : Input) [Fact x.q.Prime] (s : Site x.q T N)
    (ds : List ConductorComputedBetaListSymbol.SignedPacket) (work : Work) (w : List Bool)
    (W : Wiring) : Prop :=
  ∃ (g : GateState) (trial : Trial) (cycle : CycleFrame) (base exp : WordHead)
    (r : Released) (e : List Bool) (C : Nat),
    let v := missedAt x g w
    r.frozen=⟨.done true cycle base exp,trial,⟨[(.prime,true)],[]⟩⟩ ∧
    r.localReply=⟨[(.symbol,false)],[]⟩ ∧
    r.bank.receipts.length=ds.length+work.earlier.length ∧
    e.length=x.w ∧ exponentFold e 0=(x.q-1)/x.d.r ∧
    ChargedSegment PrimeFieldSetupLedger.ConductorReferenceClock.tick x.mounted
      ((Ending.split g trial true cycle base exp).controller x)
      ((ConductorGateTape.answers x.specs).map .probe++callbacks (true,true,true)) x.budget ∧
    ChargedSegment (tick (clockAt W x.d (x.q+1))) (.driving (symbolStart x s ds work g trial cycle base exp) w)
      (.next (clockAt (ConductorSelectedPrefix.carry W v) x.d (x.q+1)).mounted v.outputPast r)
      [.raw (.reply .symbol) false] (C+1+1)

/-- The false writer archive keeps the numerical words from the same powered run. -/
def MissTraceValues {T N : Nat} (x : Input) [Fact x.q.Prime] (s : Site x.q T N)
    (ds : List ConductorComputedBetaListSymbol.SignedPacket) (work : Work) (w : List Bool)
    (W : Wiring) : Prop :=
  ∃ (g : GateState) (trial : Trial) (cycle : CycleFrame) (base exp : WordHead)
    (r : Released) (e : List Bool) (C : Nat),
    let v := missedAt x g w
    r.frozen=⟨.done true cycle base exp,trial,⟨[(.prime,true)],[]⟩⟩ ∧
    r.localReply=⟨[(.symbol,false)],[]⟩ ∧
    r.bank.receipts.length=ds.length+work.earlier.length ∧
    e.length=x.w ∧ exponentFold e 0=(x.q-1)/x.d.r ∧
    r.left.word.rest = [] ∧ r.right.word.rest = [] ∧
    r.left.consumedValue x.w = (evalFixed x.q T s.left (ConductorComputedBetaListSymbol.fixedList ds)).val^((x.q-1)/x.d.r)%x.q ∧
    r.right.consumedValue x.w = (evalFixed x.q T s.right (ConductorComputedBetaListSymbol.fixedList ds)).val^((x.q-1)/x.d.r)%x.q ∧
    ChargedSegment PrimeFieldSetupLedger.ConductorReferenceClock.tick x.mounted
      ((Ending.split g trial true cycle base exp).controller x)
      ((ConductorGateTape.answers x.specs).map .probe++callbacks (true,true,true)) x.budget ∧
    ChargedSegment (tick (clockAt W x.d (x.q+1))) (.driving (symbolStart x s ds work g trial cycle base exp) w)
      (.next (clockAt (ConductorSelectedPrefix.carry W v) x.d (x.q+1)).mounted v.outputPast r)
      [.raw (.reply .symbol) false] (C+1+1)

theorem MissTraceValues.toTrace {T N : Nat} {x : Input} [Fact x.q.Prime]
    {s : Site x.q T N} {ds : List ConductorComputedBetaListSymbol.SignedPacket}
    {work : Work} {w : List Bool} {W : Wiring}
    (h : MissTraceValues x s ds work w W) : MissTrace x s ds work w W := by
  obtain ⟨g,tr,c,b,ex,r,e,C,hf,hr,hrec,hlen,he,_,_,_,_,hclock,hrun⟩ := h
  exact ⟨g,tr,c,b,ex,r,e,C,hf,hr,hrec,hlen,he,hclock,hrun⟩

/-- Real reference gate/prime/split, then the existing signed list
clock with the computed false symbol. The only following actions are
the actual miss cut and selection of the literal next candidate. -/
theorem late_negative_values {a : Nat} (x : Input) [Fact x.q.Prime] (fit : x.Fits)
    (hD : x.d.D=SharedCMWitness.discriminantSize a) (hg : ConductorScan.arithmeticGate x.d x.q)
    (u : Nat) (hroot : chooseRoot a x.q=some u)
    (xs : Fixed) (hs : OffSupports (wT a) (wN a) xs x.q)
    (banks : List Lanes) (hb : xs.length=banks.length) (work : Work) (w : List Bool) (W : Wiring)
    (E : let s : Site x.q (wT a) (wN a) := orientedSite
          ((ConductorInputSite.chooseRoot_first a x.q u).mp hroot).1
      (evalFixed x.q (wT a) s.left xs)^((x.q-1)/x.d.r) =
        (evalFixed x.q (wT a) s.right xs)^((x.q-1)/x.d.r)) :
    let s : Site x.q (wT a) (wN a) := orientedSite
      ((ConductorInputSite.chooseRoot_first a x.q u).mp hroot).1
    (evalFixed x.q (wT a) s.left xs)^((x.q-1)/x.d.r) ≠ 0 ∧
      (evalFixed x.q (wT a) s.right xs)^((x.q-1)/x.d.r) ≠ 0 ∧
      MissTraceValues x s (descriptors xs banks) work w W := by
  let s : Site x.q (wT a) (wN a) := orientedSite
    ((ConductorInputSite.chooseRoot_first a x.q u).mp hroot).1
  let ds := descriptors xs banks
  obtain ⟨hL,hR,flag⟩ := equal_supported_false s xs hs E
  have F : ConductorComputedBetaListSymbol.fixedList ds=xs := descriptors_exact xs banks hb
  have hp : x.q.Prime := Fact.out
  have hTN : wT a^2+x.d.D=4*wN a := hD.symm ▸ ConductorCMOrder.parity_parameters a
  have hq := ConductorFixedScan.gate_odd x.d fit.rBig x.q hg
  have split : ConductorFixedScan.splitFlag x.d.D x.q=true :=
    (ConductorFixedScan.splitFlag_iff_discriminant _ _ hq).mpr
      ((ConductorFixedScan.discriminant_iff_site _ _ _ _ hq hTN).mpr ⟨s⟩)
  have H : x.bits=(true,true,true) := by simp [Input.bits,hg,ConductorFixedScan.primeFlag,hp,split]
  obtain ⟨endpt,he,trace⟩ := ConductorReferenceClock.reference_clock x fit
  rw [H] at he trace
  refine ⟨hL,hR,?_⟩
  cases endpt with
  | gateNo todo saved => simp [Ending.bits] at he
  | composite g t => simp [Ending.bits] at he
  | split g t b cycle base exp =>
    have Y : b=true := by simpa [Ending.bits] using he
    subst b
    obtain ⟨recs,ret,sa,sb,e,L,Len,V,ea,eb,VA,VB,B⟩ :=
      ConductorComputedBetaListSymbol.list_reference_symbol_values x fit s ds work.left work.right work.tail
        hg g t cycle base exp work.lp work.rp work.past work.rest work.unused work.earlier
    let r : Released := ⟨⟨.done true cycle base exp,t,⟨[(.prime,true)],[]⟩⟩,sa,sb,⟨[(.symbol,false)],[]⟩,ret,
      ⟨⟨.stop::(List.replicate ds.length .next++work.past),work.rest⟩,work.unused,recs⟩⟩
    let C := 1+(ConductorComputedBetaListSymbol.listCost x.w ds+1)+(1+(
      ConductorQuotientExponentTape.prepareCost x.w x.w+ConductorScalarSymbolTape.cost x.w e+1)+3)
    have S : ChargedSegment PrimeFieldSetupLedger.ComputedBetaListSymbol.tick
        (symbolStart x s ds work g t cycle base exp) (endedFalse x g r) [.raw (.reply .symbol) false] C := by
      simpa only [F,flag,Bool.false_eq_true,ite_false,Nat.add_zero,endedFalse,symbolStart,r,C] using B
    have Cut := lift_false (clockAt W x.d (x.q+1)) w S (takeFalse_exact x g w r rfl)
    have P := (missedAt_writer x g w).2.2.2.2
    have J := same_writer_next W x.d (x.q+1) (missedAt x g w) P r
    refine ⟨g,t,cycle,base,exp,r,e,C,rfl,rfl,L,Len,V,ea,eb,VA,VB,trace,?_⟩
    simpa only [List.append_nil] using Cut.join ⟨1,le_rfl,J⟩

theorem late_negative {a : Nat} (x : Input) [Fact x.q.Prime] (fit : x.Fits)
    (hD : x.d.D=SharedCMWitness.discriminantSize a) (hg : ConductorScan.arithmeticGate x.d x.q)
    (u : Nat) (hroot : chooseRoot a x.q=some u)
    (xs : Fixed) (hs : OffSupports (wT a) (wN a) xs x.q)
    (banks : List Lanes) (hb : xs.length=banks.length) (work : Work) (w : List Bool) (W : Wiring)
    (E : let s : Site x.q (wT a) (wN a) := orientedSite
          ((ConductorInputSite.chooseRoot_first a x.q u).mp hroot).1
      (evalFixed x.q (wT a) s.left xs)^((x.q-1)/x.d.r) =
        (evalFixed x.q (wT a) s.right xs)^((x.q-1)/x.d.r)) :
    let s : Site x.q (wT a) (wN a) := orientedSite
      ((ConductorInputSite.chooseRoot_first a x.q u).mp hroot).1
    (evalFixed x.q (wT a) s.left xs)^((x.q-1)/x.d.r) ≠ 0 ∧
      (evalFixed x.q (wT a) s.right xs)^((x.q-1)/x.d.r) ≠ 0 ∧
      MissTrace x s (descriptors xs banks) work w W := by
  obtain ⟨L,R,H⟩ := late_negative_values x fit hD hg u hroot xs hs banks hb work w W E
  exact ⟨L,R,H.toTrace⟩

/-- Reuse the issued fixed words, actual support predicate and parked
candidate. The original chosen orientation is computed, not supplied;
the genuine failed final test forces equality of the two powered words.
The claim is about this supported split candidate, not a prefix scan. -/
theorem controller_supported_miss {a calBound q : Nat} [Fact q.Prime]
    (d : ConductorScan.Data) (out : ConductorBetaFirst.Result) (W : Wiring) (v : Writer)
    (hD : d.D=SharedCMWitness.discriminantSize a) (hr : 2≤d.r)
    (fit : (candidateClock W v a calBound q d out).Fits)
    (hg : ConductorScan.arithmeticGate (candidateClock W v a calBound q d out).d q)
    (hsp : ConductorFixedScan.splitFlag d.D q=true)
    (hS : ConductorFinalSeparator.wordSupportFlag a out.solution.fixed q=true)
    (hN : ConductorFinalSeparator.finalTest a
      (ConductorBetaFirst.protectedData a calBound
        (ConductorBetaFirst.actualWords out.beta out.basis) d)
      out.cal out.solution.fixed q=false)
    (banks : List Lanes) (hb : out.solution.fixed.length=banks.length) (work : Work) :
    let x := candidateClock W v a calBound q d out
    let _ : Fact x.q.Prime := inferInstanceAs (Fact q.Prime)
    ∃ (u : Nat) (hu : chooseRoot a q=some u),
      let s : Site q (wT a) (wN a) :=
        orientedSite ((ConductorInputSite.chooseRoot_first a q u).mp hu).1
      (evalFixed q (wT a) s.left out.solution.fixed)^((q-1)/d.r) =
        (evalFixed q (wT a) s.right out.solution.fixed)^((q-1)/d.r) ∧
      (evalFixed q (wT a) s.right out.solution.fixed)^((q-1)/d.r) ≠ 0 ∧
      MissTraceValues x s (descriptors out.solution.fixed banks) work v.outputPast W := by
  let x := candidateClock W v a calBound q d out
  let _ : Fact x.q.Prime := inferInstanceAs (Fact q.Prime)
  let dp := ConductorBetaFirst.protectedData a calBound
    (ConductorBetaFirst.actualWords out.beta out.basis) d
  have hd : x.d.D = SharedCMWitness.discriminantSize a := hD
  have hTN : wT a^2+d.D=4*wN a := hD.symm ▸ ConductorCMOrder.parity_parameters a
  have odd := ConductorFixedScan.gate_odd x.d hr q hg
  have existsSite := (ConductorFixedScan.discriminant_iff_site d.D q (wT a) (wN a) odd hTN).mp
    ((ConductorFixedScan.splitFlag_iff_discriminant d.D q odd).mp hsp)
  have hn := fun he => ((ConductorInputSite.chooseRoot_none_iff a q).mp he) existsSite
  have hex : ∃ u, chooseRoot a q = some u := by
    cases hu : chooseRoot a q with
    | none => exact (hn hu).elim
    | some u => exact ⟨u,rfl⟩
  obtain ⟨u,hu⟩ := hex
  let s : Site q (wT a) (wN a) :=
    orientedSite ((ConductorInputSite.chooseRoot_first a q u).mp hu).1
  have hs : OffSupports (wT a) (wN a) out.solution.fixed q :=
    (ConductorFinalSeparator.wordSupportFlag_iff _ _ _).mp hS
  have hR := pow_ne_zero ((q-1)/d.r) (ConductorFinalSeparator.supported_nonzero s _ hs).2
  have E : (evalFixed q (wT a) s.left out.solution.fixed)^((q-1)/d.r) =
      (evalFixed q (wT a) s.right out.solution.fixed)^((q-1)/d.r) := by
    by_contra hn'
    have hl : ConductorFinalSeparator.literalSymbol s d.r out.solution.fixed ≠ 1 := by
      rw [ConductorFinalSeparator.literalSymbol, div_pow, ne_eq, div_eq_one_iff_eq hR]
      exact hn'
    have he : ConductorFinalSeparator.Eligible a dp out.cal out.solution.fixed q :=
      ⟨hg,hs,Fact.out,s,hl⟩
    have hY := (ConductorFinalSeparator.finalTest_iff a dp out.cal out.solution.fixed hD hr q).mpr he
    simp [dp, hN] at hY
  obtain ⟨_,_,trace⟩ :=
    late_negative_values x fit hd hg u hu out.solution.fixed hs banks hb work v.outputPast W E
  exact ⟨u,hu,E,hR,trace⟩

/-- A first-hit receipt discharges only the failed final-test premise for
a prior supported split candidate. Its actual split/support and mounted
clock fit are still required and are not inferred from firstness. -/
theorem earlier_final_false {a calBound q bound : Nat}
    (d : ConductorScan.Data) (out : ConductorBetaFirst.Result)
    (hD : d.D=SharedCMWitness.discriminantSize a) (hr : 2≤d.r)
    (H : ConductorFinalSeparator.HitSpec a
      (ConductorBetaFirst.protectedData a calBound
        (ConductorBetaFirst.actualWords out.beta out.basis) d)
      out.cal out.solution.fixed bound out.separator)
    (hq : 2≤q) (hlt : q<out.separator.prime) :
    ConductorFinalSeparator.finalTest a
      (ConductorBetaFirst.protectedData a calBound
        (ConductorBetaFirst.actualWords out.beta out.basis) d)
      out.cal out.solution.fixed q=false := by
  let dp := ConductorBetaFirst.protectedData a calBound
    (ConductorBetaFirst.actualWords out.beta out.basis) d
  have hd : dp.D=SharedCMWitness.discriminantSize a := hD
  have hr' : 2≤dp.r := hr
  by_contra h
  exact (H.earlier q hq hlt)
    ((ConductorFinalSeparator.finalTest_iff a dp out.cal out.solution.fixed hd hr' q).mp
      (Bool.eq_true_of_not_eq_false h))


end PrimeFieldFactorization.ConductorLateNegative
