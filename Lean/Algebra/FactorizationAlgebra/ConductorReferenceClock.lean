import FactorizationAlgebra.ConductorTrialPrimeReply
import FactorizationAlgebra.ConductorReuseResidue
import PrimeFieldFactorization.SetupConductorReferenceClock

namespace PrimeFieldFactorization.ConductorReferenceClock
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldSetupLedger.ConductorReferenceClock
open PrimeFieldSetupLedger.LiveSplitReply (primeAt readySymbol nonsplitRecord compositeRecord)
open PrimeFieldSetupLedger.TrialPrimeReply (Trial finalAt)
open PrimeFieldSetupLedger.ReuseResidue (gateShell)
open PrimeFieldSetupLedger.GateReply (Query Event ReplyHead GateState)
open ConductorFlagTape (In)
open ConductorScan (Data arithmeticGate)
open ConductorFixedScan (primeFlag splitFlag)
open ConductorReuseResidue (splitBudget)

structure Input where
  d : Data
  (q w : Nat)
  (p raw : List In)
  external : ReplyHead
  trialTail : List Cell
  role : TapeRoles
  (pa py po pm seen bp ep : List Bool)

structure Input.Fits (x : Input) : Prop where
  qFit : x.q<2^x.w
  rFit : x.d.r<2^x.w
  pFit : x.d.p<2^x.w
  dFit : x.d.D<2^x.w
  sqFit : x.d.r*x.d.r<2^x.w
  avoidFit : ∀ a ∈ x.d.avoid, a<2^x.w
  rBig : 2≤x.d.r

def Input.ports (x : Input) : EulerInit.Ports :=
  EulerInit.ports x.role x.pa x.py x.po x.pm x.seen x.bp x.ep []

def Input.trial (x : Input) : Trial := ConductorTrialPrimeTape.mounted x.w x.q 2 x.trialTail

def Input.specs (x : Input) : List ConductorGateTape.Spec := ConductorGateTape.specs x.w x.d x.q

/-- Specification of the initially mounted tapes, not a startup
algorithm. Both q's authenticated primality input and the original gate
packets are supplied as raw integers' bits, never their callback bits. -/
def Input.mounted (x : Input) : State :=
  .gate (PrimeFieldSetupLedger.GateReply.computeAt (ConductorGateTape.start x.w x.d x.q)
    x.p x.external x.raw) x.trial x.ports

inductive Ending where
  | gateNo (unrun saved : List ConductorGateTape.Job)
  | composite (g : GateState) (work : Trial)
  | split (g : GateState) (work : Trial) (b : Bool) (cycle : CycleFrame) (base exponent : WordHead)

def Ending.bits : Ending → Bool × Bool × Bool
  | .gateNo _ _ => (false,false,false)
  | .composite _ _ => (true,false,false)
  | .split _ _ b _ _ _ => (true,true,b)

def Ending.controller (x : Input) : Ending → State
  | .gateNo pending saved => .gate (gateRejected (.finished false pending saved) x.p x.raw x.external) x.trial x.ports
  | .composite g w => .prime (.returned (compositeRecord g x.p x.raw x.external) w ⟨[(.prime,false)],[]⟩) x.ports
  | .split g w b r base exp =>
    let s := if b then readySymbol g x.p x.raw x.external else nonsplitRecord g x.p x.raw x.external
    .split (.after s (.done b r base exp)) w ⟨[(.prime,true)],[]⟩

def Input.bits (x : Input) : Bool × Bool × Bool :=
  if arithmeticGate x.d x.q then
    if primeFlag x.q then (true,true,splitFlag x.d.D x.q) else (true,false,false)
  else (false,false,false)

def callbacks : (Bool × Bool × Bool) → List Event
  | (false,_,_) => [.raw .gate false]
  | (true,false,_) => [.raw .gate true,.raw (.reply .prime) false]
  | (true,true,b) => [.raw .gate true,.raw (.reply .prime) true,.raw (.reply .split) b]

def Input.primeBudget (x : Input) := ConductorTrialPrimeTape.budget x.w x.q

def Input.budget (x : Input) : Nat :=
  ConductorGateTape.budget x.specs +
    if arithmeticGate x.d x.q then
      if primeFlag x.q then
        3+((x.primeBudget+1)+2)+1+(1+(splitBudget x.w x.q+1)+
          (if splitFlag x.d.D x.q then 1 else 2))
      else 3+((x.primeBudget+1)+4)
    else 5

/-- All short-circuit branches of one controller. The actual gate emits
the first predicate bit. On acceptance the reference arithmetic produces
the typed prime response, and on a prime the same saved discriminator is
borrowed and restored by Euler. A split reaches the still-unconsumed
symbol request; none of the three stages consults external replies.
This is explicitly a reference bound, not a fast primality tariff. -/
theorem reference_clock (x : Input) (fit : x.Fits) :
    ∃ ending : Ending, ending.bits=x.bits ∧
      ChargedSegment PrimeFieldSetupLedger.ConductorReferenceClock.tick x.mounted (ending.controller x)
        ((ConductorGateTape.answers x.specs).map .probe++callbacks x.bits) x.budget := by
  by_cases hg : arithmeticGate x.d x.q
  · let c := ConductorRemainderTape.classify (x.d.D%x.q)
    obtain ⟨rows,sq,co,av,direct,low,wl,mv,rv,G⟩ := ConductorGateTape.gate_run_saved x.w x.d x.q
      fit.qFit fit.rFit fit.pFit fit.dFit fit.sqFit (by have := fit.rBig; omega) fit.avoidFit hg
    let h := rows.map Cell.raw++[.stop]
    let g := gateShell sq co av direct low ⟨.done c,[],[.start],h⟩
    have GG : ChargedSegment ConductorGateTape.tick (ConductorGateTape.start x.w x.d x.q) g
        (ConductorGateTape.answers x.specs) (ConductorGateTape.budget x.specs) := G
    have P := pass_gate x.p x.raw x.external x.trial x.ports GG
    obtain ⟨qp,qr,tl,tr,T⟩ := ConductorTrialPrimeReply.conductor_reference_prime x.d x.q x.w g
      x.p x.raw x.external x.trialTail fit.qFit fit.rBig hg
    by_cases qprime : x.q.Prime
    · have hp : primeFlag x.q=true := by simp [primeFlag,qprime]
      rw [hp] at T
      let trial : Trial := .done true qp qr tl tr
      have TT := prime_phase x.ports T
      have U := to_split g x.p x.raw x.external trial x.ports
      have qbig := ConductorFixedScan.gate_odd x.d fit.rBig x.q hg
      have odd : x.q%2=1 := qprime.mod_two_eq_one_iff_ne_two.mpr (by omega)
      have hNZ : x.d.D%x.q ≠ 0 := hg.2.2.2.1
      have nz : c ≠ .zero := fun e => hNZ ((ConductorRemainderTape.classify_zero _).mp e)
      obtain ⟨r,out,S⟩ := EulerExponent.live_saved_residue x.role x.w x.q x.d.D rows []
        x.pa x.py x.po x.pm x.seen x.bp x.ep wl mv rv fit.qFit qbig odd hNZ
      let base : WordHead := ⟨x.bp,canonicalBits x.w (x.q-x.d.D%x.q)⟩
      let exp : WordHead := ⟨canonicalBits x.w (x.q/2)++x.ep,[]⟩
      let b := splitFlag x.d.D x.q
      have E : ChargedSegment EulerExponent.control
          (.old (.initialization (EulerInit.residueEntry ⟨.done c,[],[.start],h⟩ x.ports) x.ports.inactive))
          (.running (.done b r base exp) [.start] h) (out++[b]) (splitBudget x.w x.q) := by
        simpa only [Input.ports,h,b,base,exp,List.reverse_reverse,splitBudget,
          EulerInit.residueEntry,EulerInit.ports,EulerInit.start,
          ConductorEulerTape.splitFlag_eq x.d.D x.q qbig odd hNZ] using S
      have V := split_phase trial ⟨[(.prime,true)],[]⟩
        (PrimeFieldSetupLedger.ReuseResidue.borrow_at_split sq co av direct low c nz [] [.start] h
          x.p x.raw x.external x.ports r base exp out b (splitBudget x.w x.q) E)
      refine ⟨.split g trial b r base exp,by simp [Ending.bits,Input.bits,hg,hp,b],?_⟩
      simpa only [Ending.controller,Input.mounted,Input.bits,Input.budget,Input.primeBudget,hg,hp,↓reduceIte,
        callbacks,b,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,Nat.add_assoc] using
          ((P.join TT).join U).join V
    · have hp : primeFlag x.q=false := by simp [primeFlag,qprime]
      rw [hp] at T
      have TT := prime_phase x.ports T
      refine ⟨.composite g (.done false qp qr tl tr),by simp [Ending.bits,Input.bits,hg,hp],?_⟩
      simpa only [Ending.controller,Input.mounted,Input.bits,Input.budget,Input.primeBudget,hg,hp,
        ↓reduceIte,callbacks,finalAt,Bool.false_eq_true,List.append_assoc,List.singleton_append,
        Nat.add_assoc] using P.join TT
  · obtain ⟨saved,H⟩ := ConductorGateTape.gate_run x.w x.d x.q fit.qFit fit.rFit fit.pFit fit.dFit
      fit.sqFit (by have := fit.rBig; omega) fit.avoidFit
    rw [show decide (arithmeticGate x.d x.q)=false by simp [hg]] at H
    have P := reject_gate x.p x.raw x.external x.trial x.ports H
    refine ⟨.gateNo (ConductorGateTape.unrun x.specs) saved,by simp [Ending.bits,Input.bits,hg],?_⟩
    simpa only [Ending.controller,Input.mounted,Input.bits,Input.budget,Input.specs,hg,↓reduceIte,callbacks] using P

end PrimeFieldFactorization.ConductorReferenceClock
