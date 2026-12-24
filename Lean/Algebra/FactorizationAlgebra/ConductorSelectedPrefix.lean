import FactorizationAlgebra.ConductorSelectedParser
import PrimeFieldFactorization.SetupRawCandidateReturn

namespace PrimeFieldFactorization.ConductorSelectedPrefix

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldSetupLedger.GateReply (Event ReplyHead writerAt)
open PrimeFieldSetupLedger.RawCandidateReturn (Writer rejectedWriter)
open ConductorFlagTape (In Record Heads)
open ConductorReferenceClock (Input Ending)
open ConductorSelectedReady (Wiring Work selectedClock ReadyTrace symbolStart)

abbrev Ref := PrimeFieldSetupLedger.ConductorReferenceClock.State

def clockAt (W : Wiring) (d : ConductorScan.Data) (q : Nat) : Input :=
  ⟨d,q,W.w,W.p,W.raw,W.external,W.trialTail,W.role,W.pa,W.py,W.po,W.pm,W.seen,W.bp,W.ep⟩

def carry (W : Wiring) (v : Writer) : Wiring :=
  {W with p := v.old.writer.past, raw := v.old.rawPast, external := v.old.replies}

def Parked (v : Writer) : Prop := v.old.writer=writerAt v.old.writer.past

def initial (W : Wiring) (w : List Bool) : Writer :=
  ⟨⟨.framed,.finished false [] [],writerAt [],W.external,[]⟩,w⟩

/-- Only the gate control and per-candidate prepared arithmetic mounts
change. The writer, raw history and external reply head literally
come from the previous live state. -/
def startAt (x : Input) (v : Writer) : Ref :=
  .gate {v.old with mode := .computing, gate := ConductorGateTape.start x.w x.d x.q} x.trial x.ports

theorem startAt_carry (W : Wiring) (d : ConductorScan.Data) (q : Nat)
    (v : Writer) (h : Parked v) :
    startAt (clockAt W d q) v = (clockAt (carry W v) d q).mounted := by
  simp only [startAt,clockAt,carry,Input.mounted,PrimeFieldSetupLedger.GateReply.computeAt]
  rw [h]
  rfl

theorem selected_startAt (W : Wiring) (d : ConductorScan.Data)
    (cal : ConductorAdaptiveCalibration.CalState) (hit : ConductorFinalSeparator.FinalHit)
    (v : Writer) (h : Parked v) :
    startAt (selectedClock W d cal hit) v = (selectedClock (carry W v) d cal hit).mounted :=
  startAt_carry W (ConductorAdaptiveCalibration.nextData d cal) hit.prime v h

inductive State where
  | next (v : Writer) (pending : List Nat)
  | running (s : Ref) (outputPast : List Bool) (pending : List Nat)

/-- An early rejection is observed by the existing raw-return boundary
test. A split-success may not be treated as a rejected record. -/
def tick (W : Wiring) (d : ConductorScan.Data) : State → State × List Event
  | s@(.next _ []) => (s,[])
  | .next v (q::rest) => (.running (startAt (clockAt W d q) v) v.outputPast rest,[])
  | .running s w rest =>
    match rejectedWriter s w with
    | some v => (.next v rest,[])
    | none =>
      let z := PrimeFieldSetupLedger.ConductorReferenceClock.tick s
      (.running z.1 w rest,z.2)

private theorem next_idle {s : Ref} {w : List Bool} {v : Writer}
    (H : rejectedWriter s w=some v) : PrimeFieldSetupLedger.ConductorReferenceClock.tick s=(s,[]) := by
  have B (p : PrimeFieldSetupLedger.GateReply.State)
      (K : (if p.mode=.framed ∧ p.writer.mode=.gate ∧ p.writer.unread=[] ∧ p.writer.right=[]
        then some (⟨p,w⟩ : Writer) else none) = some v) :
      p.mode=.framed ∧ p.writer.mode=.gate := by
    split at K
    next h => exact ⟨h.1,h.2.1⟩
    next h => simp at K
  cases s with
  | gate p tr u =>
    obtain ⟨h,j⟩ := B p H
    simp [PrimeFieldSetupLedger.ConductorReferenceClock.tick,
      PrimeFieldSetupLedger.TrialPrimeReply.primeRequest,PrimeFieldSetupLedger.GateReply.tick,h,j]
  | prime o u =>
    cases o with
    | returned p t rp =>
      obtain ⟨h,_⟩ := B p H
      simp [PrimeFieldSetupLedger.ConductorReferenceClock.tick,PrimeFieldSetupLedger.TrialPrimeReply.tick,h]
    | _ => simp [rejectedWriter] at H
  | split o tr rp =>
    cases o with
    | after p e =>
      obtain ⟨h,j⟩ := B p H
      simp [PrimeFieldSetupLedger.ConductorReferenceClock.tick,
        PrimeFieldSetupLedger.ReuseResidue.tick,PrimeFieldSetupLedger.GateReply.tick,h,j]
    | _ => simp [rejectedWriter] at H

private theorem quietRef {s : Ref} (H : PrimeFieldSetupLedger.ConductorReferenceClock.tick s=(s,[]))
    (n : Nat) : execute PrimeFieldSetupLedger.ConductorReferenceClock.tick n s=(s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,H,ih,List.nil_append]

theorem lift_rejected (W : Wiring) (d : ConductorScan.Data) (w : List Bool)
    {s z : Ref} {out : List Event} {C : Nat} {v : Writer} (rest : List Nat)
    (S : ChargedSegment PrimeFieldSetupLedger.ConductorReferenceClock.tick s z out C)
    (B : rejectedWriter z w=some v) :
    ChargedSegment (tick W d) (.running s w rest) (.next v rest) out (C+1) := by
  obtain ⟨n,hn,E⟩ := S
  suffices T : ∀ (n : Nat) (s : Ref) (out : List Event),
      execute PrimeFieldSetupLedger.ConductorReferenceClock.tick n s=(z,out) →
      ∃ k ≤ n+1, execute (tick W d) k (.running s w rest)=(.next v rest,out) by
    obtain ⟨k,hk,L⟩ := T n s out E
    exact ⟨k,by omega,L⟩
  intro t
  induction t with
  | zero =>
    intro s out E
    change (s,([] : List Event))=(z,out) at E
    cases E
    exact ⟨1,by omega,by simp [execute,tick,B]⟩
  | succ n ih =>
    intro s out E
    cases J : rejectedWriter s w with
    | some v' =>
      rw [quietRef (next_idle J)] at E
      cases E
      exact ⟨1,by omega,by simp [execute,tick,B]⟩
    | none =>
      rw [execute.eq_2] at E
      let step := PrimeFieldSetupLedger.ConductorReferenceClock.tick s
      let tail := execute PrimeFieldSetupLedger.ConductorReferenceClock.tick n step.1
      have tf : tail.1=z := congrArg Prod.fst E
      have stepE : tail=(z,tail.2) := Prod.ext tf rfl
      have hOut : step.2++tail.2=out := congrArg Prod.snd E
      obtain ⟨k,hk,K⟩ := ih _ _ stepE
      refine ⟨k+1,by omega,?_⟩
      simp only [execute.eq_2,tick,J]
      change ((execute (tick W d) k (.running step.1 w rest)).1,
        step.2++(execute (tick W d) k (.running step.1 w rest)).2)=_
      simp only [K,hOut]

def recorded (x : Input) : Record :=
  ⟨x.bits.1,x.bits.2.1,x.bits.2.2,false⟩

def rawCells (r : Record) : List In :=
  if r.gate then [.bit true,.bit r.prime]++(if r.prime then [.bit r.split] else [])
  else [.bit false]

theorem rejected_record (x : Input) (w : List Bool) (e : Ending) (he : e.bits=x.bits)
    (early : x.bits.2.2=false) :
    ∃ v, rejectedWriter (e.controller x) w=some v ∧
      v.old.writer=writerAt ((recorded x).encode.reverse++x.p) ∧
      v.old.rawPast=(rawCells (recorded x)).reverse++x.raw ∧
      v.old.replies=x.external ∧ v.outputPast=w := by
  have H : recorded x=⟨e.bits.1,e.bits.2.1,e.bits.2.2,false⟩ := by simp [recorded,he]
  rw [← he] at early
  rw [H]
  cases e with
  | gateNo unrun saved =>
    exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  | composite g tr =>
    exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  | split g tr ans cy b ex =>
    cases ans
    · exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
    · simp [Ending.bits] at early

def prefixRecords (W : Wiring) (d : ConductorScan.Data) (qs : List Nat) : List Record :=
  qs.map (fun q => recorded (clockAt W d q))

def rawRecords (rs : List Record) : List In := rs.flatMap rawCells

def prefixBudget (W : Wiring) (d : ConductorScan.Data) (qs : List Nat) : Nat :=
  (qs.map (fun q => (clockAt W d q).budget+2)).sum

def Receipt (W : Wiring) (d : ConductorScan.Data) (qs : List Nat) (before after : Writer) : Prop :=
  let rs := prefixRecords W d qs
  after.old.writer=writerAt ((ConductorFlagTape.encode rs).reverse++before.old.writer.past) ∧
    after.old.rawPast=(rawRecords rs).reverse++before.old.rawPast ∧
    after.old.replies=before.old.replies ∧ after.outputPast=before.outputPast ∧
    ∃ out, ChargedSegment (tick W d) (.next before qs) (.next after []) out (prefixBudget W d qs)

theorem fits_carry (W : Wiring) (d : ConductorScan.Data) (q : Nat) (v : Writer)
    (H : (clockAt W d q).Fits) : (clockAt (carry W v) d q).Fits :=
  ⟨H.qFit,H.rFit,H.pFit,H.dFit,H.sqFit,H.avoidFit,H.rBig⟩

theorem run_prefix (W : Wiring) (d : ConductorScan.Data) (qs : List Nat)
    (fit : ∀ q ∈ qs, (clockAt W d q).Fits)
    (early : ∀ q ∈ qs, (clockAt W d q).bits.2.2=false)
    (v : Writer) (p : Parked v) :
    ∃ z, Receipt W d qs v z := by
  induction qs generalizing v with
  | nil =>
    exact ⟨v,p,rfl,rfl,rfl,[],0,Nat.zero_le _,rfl⟩
  | cons q qs ih =>
    let x := clockAt (carry W v) d q
    obtain ⟨endpt,he,trace⟩ := ConductorReferenceClock.reference_clock x (fits_carry W d q v (fit q List.mem_cons_self))
    obtain ⟨mid,B,mw,mraw,mext,mout⟩ :=
      rejected_record x v.outputPast endpt he (early q List.mem_cons_self)
    have S : ChargedSegment (tick W d) (.next v (q::qs))
        (.running x.mounted v.outputPast qs) []
        1 := ⟨1,le_rfl,by rw [← startAt_carry W d q v p]; rfl⟩
    have H := lift_rejected W d v.outputPast qs trace B
    have mp : Parked mid := by simp only [Parked,mw,writerAt]
    obtain ⟨z,zw,zraw,zext,zout,afterEvents,U⟩ := ih
      (fun r hr => fit r (List.mem_cons_of_mem _ hr))
      (fun r hr => early r (List.mem_cons_of_mem _ hr)) mid mp
    refine ⟨z,?_,?_,zext.trans mext,zout.trans mout,
      ((ConductorGateTape.answers x.specs).map .probe++ConductorReferenceClock.callbacks x.bits)++afterEvents,?_⟩
    · rw [zw,mw]
      simp only [prefixRecords,List.map_cons,ConductorFlagTape.encode,List.reverse_append,
        List.append_assoc,x,clockAt,carry,writerAt]
      rfl
    · rw [zraw,mraw]
      simp only [prefixRecords,List.map_cons,rawRecords,List.flatMap_cons,List.reverse_append,
        List.append_assoc,x,clockAt,carry]
      rfl
    · have C : 1+(x.budget+1)+prefixBudget W d qs = prefixBudget W d (q::qs) := by
        change 1+((clockAt W d q).budget+1)+_ = _
        simp [prefixBudget]
        omega
      simpa only [C,List.nil_append] using ((S.join H).join U)

theorem prefix_rejects (W : Wiring) (d : ConductorScan.Data) (qs : List Nat) :
    ∀ r ∈ prefixRecords W d qs, r.accepts=false := by
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  simp [recorded,Record.accepts]

/-- Supply the exact prefix hypothesis of the real selected parser
from the actual produced writer, not a separately provided false list. -/
theorem carried_prefix_of_receipt (W : Wiring) (d : ConductorScan.Data) (qs : List Nat) (w : List Bool)
    (z : Writer) (R : Receipt W d qs (initial W w) z) :
    (carry W z).p=(ConductorFlagTape.encode (prefixRecords W d qs)).reverse ∧
      (∀ r ∈ prefixRecords W d qs, r.accepts=false) ∧
      (carry W z).external=W.external ∧ z.outputPast=w ∧ Parked z := by
  obtain ⟨h,_,hs,ho,_⟩ := R
  refine ⟨?_,prefix_rejects W d qs,hs,ho,?_⟩
  · simp [carry,h,writerAt,initial]
  · simp [Parked,h,writerAt]

/-- The good prefix condition holds for every candidate below seven
at r=3, irrespective of how many norm-support exclusions were chosen.
Only 4 can pass congruence, and it is composite. -/
theorem early_at_three (W : Wiring) (d : ConductorScan.Data) (hr : d.r=3)
    {q : Nat} (lo : 2≤q) (hi : q<7) : (clockAt W d q).bits.2.2=false := by
  by_cases G : ConductorScan.arithmeticGate d q
  · have C := G.2.2.2.2.2.1
    rw [hr] at C
    have Q : q=4 := by omega
    subst q
    simp [Input.bits,clockAt,G,ConductorFixedScan.primeFlag,show ¬Nat.Prime 4 by decide]
  · simp [Input.bits,clockAt,G]

/-- The exact selected parser can commence from the actual writer of
the prefix. The reference clock and parser source name the same prepared
split state; the physically paid q and all archived words stay in a. -/
def SelectedParsed {T N : Nat} (x : Input) [Fact x.q.Prime]
    (site : ConductorSplitSite.Site x.q T N) (ds : List ConductorComputedBetaListSymbol.SignedPacket)
    (work : Work) (rs : List Record) (w : List Bool) : Prop :=
  ∃ (g : PrimeFieldSetupLedger.GateReply.GateState) (trial : PrimeFieldSetupLedger.TrialPrimeReply.Trial)
    (cycle : CycleFrame) (base exp : WordHead) (a : ConductorSelectedParser.Old)
    (z : ConductorFlagTape.Heads) (C : Nat),
    let obs := rs.map Record.accepts++[true]
    z.view=(.hit,[]) ∧ z.writePast=obs.reverse++w ∧
    z.readPast.reverse=ConductorFlagTape.encode (rs++[⟨true,true,true,true⟩]) ∧
    ChargedSegment PrimeFieldSetupLedger.ConductorReferenceClock.tick x.mounted
      ((Ending.split g trial true cycle base exp).controller x)
      ((ConductorGateTape.answers x.specs).map .probe++ConductorReferenceClock.callbacks (true,true,true)) x.budget ∧
    ChargedSegment ConductorSelectedParser.tick (.collect (symbolStart x site ds work g trial cycle base exp) w)
      (.parse a z) ([ConductorSelectedParser.Out.upstream (.raw (.reply .symbol) true)]++obs.map .flag)
      (C+1+(4*rs.length+4))

theorem parser_after_prefix {T N : Nat} (W : Wiring) (d : ConductorScan.Data)
    (cal : ConductorAdaptiveCalibration.CalState) (hit : ConductorFinalSeparator.FinalHit)
    (qs : List Nat) (w : List Bool) (v : Writer)
    (P : Receipt W (ConductorAdaptiveCalibration.nextData d cal) qs (initial W w) v)
    [Fact hit.prime.Prime] (site : ConductorSplitSite.Site hit.prime T N)
    (ds : List ConductorComputedBetaListSymbol.SignedPacket) (work : Work)
    (R : @ReadyTrace T N (selectedClock (carry W v) d cal hit) ‹Fact hit.prime.Prime› site ds work) :
    @SelectedParsed T N (selectedClock (carry W v) d cal hit) ‹Fact hit.prime.Prime› site ds work
      (prefixRecords W (ConductorAdaptiveCalibration.nextData d cal) qs) v.outputPast := by
  obtain ⟨pref,fail,_,_,_⟩ := carried_prefix_of_receipt W (ConductorAdaptiveCalibration.nextData d cal) qs w v P
  obtain ⟨g,tr,cy,b,e,sa,sb,r,recs,C,z,h₁,h₂,h₃,old,H⟩ :=
    @ConductorSelectedParser.ready_trace_first_hit T N (selectedClock (carry W v) d cal hit)
      ‹Fact hit.prime.Prime› site ds work _ pref fail v.outputPast R
  exact ⟨g,tr,cy,b,e,_,z,C,h₁,h₂,h₃,old,H⟩

open ConductorBetaFirst (Result protectedData actualWords controller)
open ConductorAdaptiveCalibration (nextData)
open ConductorFinalSeparator (HitSpec literalSymbol)
open ConductorInputSite (rootFlag orientedSite)
open ConductorPrincipalWords (wT wN)
open SharedCMWitness (discriminantSize)

/-- From an actual successful controller, certify the entire earlier
interval when all earlier candidates stop before the symbol phase.
The selected parser consumes that very writer's cells. Later rejected
split-symbol paths are deliberately not included. -/
theorem controller_prefix_parsed {a : Nat} [Fact a.Prime] (ha : 3<a)
    (d : ConductorScan.Data) (u calBound finalBound : Nat) (hD : d.D=discriminantSize a)
    (hr : 2≤d.r) [Fact d.r.Prime] [Fact d.p.Prime] (hu : rootFlag a d.p u=true)
    (out : Result) (H : controller a d u calBound finalBound=some out)
    (W : Wiring) (banks : List ConductorSelectedReady.Lanes)
    (hb : out.solution.fixed.length=banks.length) (work : Work) (w : List Bool)
    (fit : (selectedClock W (protectedData a calBound (actualWords out.beta out.basis) d)
      out.cal out.separator).Fits)
    (early : ∀ q, 2≤q → q<out.separator.prime →
      (clockAt W (nextData (protectedData a calBound (actualWords out.beta out.basis) d) out.cal) q).bits.2.2=false) :
    let dp := protectedData a calBound (actualWords out.beta out.basis) d
    let d' := nextData dp out.cal
    let qs := List.range' 2 (out.separator.prime-2)
    ∃ v, Receipt W d' qs (initial W w) v ∧
      ∃ hs : HitSpec a dp out.cal out.solution.fixed finalBound out.separator,
        let x := selectedClock (carry W v) dp out.cal out.separator
        let _ : Fact x.q.Prime := ⟨hs.site.prime⟩
        let site : ConductorSplitSite.Site x.q (wT a) (wN a) := orientedSite hs.site.root
        SelectedParsed x site (ConductorSelectedReady.descriptors out.solution.fixed banks) work
          (prefixRecords W d' qs) v.outputPast := by
  let dp := protectedData a calBound (actualWords out.beta out.basis) d
  let d' := nextData dp out.cal
  let qs := List.range' 2 (out.separator.prime-2)
  have bound (q : Nat) (hq : q ∈ qs) : 2≤q ∧ q<out.separator.prime := by
    have E := List.mem_range'_1.mp hq
    omega
  have fitEarlier (q : Nat) (hq : q < out.separator.prime) : (clockAt W d' q).Fits :=
    ⟨lt_trans hq fit.qFit, fit.rFit, fit.pFit, fit.dFit, fit.sqFit, fit.avoidFit, fit.rBig⟩
  obtain ⟨v,P⟩ := run_prefix W d' qs (fun q hq => fitEarlier q (bound q hq).2)
    (fun q hq => early q (bound q hq).1 (bound q hq).2) (initial W w) rfl
  have fit' : (selectedClock (carry W v) dp out.cal out.separator).Fits :=
    ⟨fit.qFit,fit.rFit,fit.pFit,fit.dFit,fit.sqFit,fit.avoidFit,fit.rBig⟩
  obtain ⟨hs,_,_,_,_,_,_,R⟩ :=
    ConductorSelectedReady.controller_reaches_symbol ha d u calBound finalBound hD hr hu out H
      (carry W v) banks hb work fit'
  let _ : Fact out.separator.prime.Prime := ⟨hs.site.prime⟩
  exact ⟨v,P,hs,parser_after_prefix W dp out.cal out.separator qs w v P _ _ work R⟩

end PrimeFieldFactorization.ConductorSelectedPrefix
