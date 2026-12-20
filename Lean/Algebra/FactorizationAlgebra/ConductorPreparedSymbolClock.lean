import FactorizationAlgebra.ConductorQuotientExponentTape
import PrimeFieldFactorization.SetupPreparedSymbolClock

namespace PrimeFieldFactorization.ConductorPreparedSymbolClock
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (powerBudget roundBudget)
open PrimeFieldSetupLedger.PreparedSymbolClock
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open PrimeFieldSetupLedger.ScalarSymbolReply (framedAt readyAt)
open PrimeFieldSetupLedger.GateReply (Query Event GateState)
open PrimeFieldFactorization.ConductorReferenceClock (Input Ending callbacks reference_clock)
open ConductorFlagTape (In Record observe)
open ConductorScan (arithmeticGate)
open ConductorFixedScan (primeFlag splitFlag symbolFlag)
open ConductorSplitSite (Site)
open ConductorFixedAssembly (Fixed evalFixed)

structure Config where
  clock : Input
  (T N : Nat)
  xs : Fixed
  (x y : Nat)
  (u v : ConductorScalarSymbolTape.Mount)
  divisorTail : List Cell

/-- Only candidates that actually reach the symbol need scalar
coordinates. Those authenticated raw words and the split site remain
input contracts; their evaluation and mounting are not charged here. -/
def Config.Authenticated (a : Config) : Prop :=
  a.clock.bits=(true,true,true) →
    ∃ s : Site a.clock.q a.T a.N,
      a.x=(evalFixed a.clock.q a.T s.left a.xs).val ∧
      a.y=(evalFixed a.clock.q a.T s.right a.xs).val

def Config.arithmetic (a : Config) : Prepared :=
  let c := a.clock
  ConductorQuotientExponentTape.mounted a.u a.v c.w c.w c.q c.d.r a.x a.y a.divisorTail

def Config.mounted (a : Config) : State := .clock a.clock.mounted a.arithmetic

def Config.symbol (a : Config) : Bool :=
  let c := a.clock
  symbolFlag c.d.r a.T a.N a.xs c.q ((c.q-1)/c.d.r)

def Config.record (a : Config) : Record :=
  let bs := a.clock.bits
  ⟨bs.1,bs.2.1,bs.2.2,bs.2.2 && a.symbol⟩

theorem Config.record_exact (a : Config) :
    a.record=observe a.clock.d primeFlag (splitFlag a.clock.d.D)
      (symbolFlag a.clock.d.r a.T a.N a.xs) a.clock.q := by
  by_cases hg : arithmeticGate a.clock.d a.clock.q
  · cases h : primeFlag a.clock.q <;> cases s : splitFlag a.clock.d.D a.clock.q <;>
      simp [Config.record,Config.symbol,Input.bits,observe,hg,h,s]
  · simp [Config.record,Input.bits,observe,hg]

def Config.events (a : Config) : List Event :=
  (ConductorGateTape.answers a.clock.specs).map .probe ++ callbacks a.clock.bits ++
    if a.clock.bits.2.2 then [.raw (.reply .symbol) a.symbol] else []

private theorem power_width (w : Nat) (bs : List Bool) :
    powerBudget w bs ≤ bs.length*roundBudget w true+1 := by
  induction bs with
  | nil => simp [powerBudget]
  | cons b bs ih =>
    have H : roundBudget w b ≤ roundBudget w true := by cases b <;> simp [roundBudget]
    simpa only [powerBudget,List.length_cons,Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Nat.add_le_add H ih

def Config.scalarCap (a : Config) : Nat :=
  let w := a.clock.w
  2*(w*roundBudget w true+2)+(w+1)

def Config.suffixCap (a : Config) : Nat :=
  let w := a.clock.w
  1+(ConductorQuotientExponentTape.prepareCost w w+a.scalarCap+1)+3+(a.clock.p.length+6)

def Config.budget (a : Config) : Nat := a.clock.budget+a.suffixCap

inductive Finish where
  | early (old : Ending)
  | symbol (g : GateState) (trial : Trial) (cycle : CycleFrame) (base exp : WordHead)
      (r : Retained) (a b : Snap) (answer : Bool)

def Finish.flags : Finish → Record
  | .early old =>
    let bs := old.bits
    ⟨bs.1,bs.2.1,bs.2.2,false⟩
  | .symbol _ _ _ _ _ _ _ _ b => ⟨true,true,true,b⟩

def Finish.controller (a : Config) : Finish → State
  | .early old => .clock (old.controller a.clock) a.arithmetic
  | .symbol g w cycle base exp r x y b =>
    let c := a.clock
    let final := if b then readyAt g c.p c.raw c.external else framedAt g c.p c.raw c.external false
    .reply (.returned final ⟨.done true cycle base exp,w,⟨[(.prime,true)],[]⟩⟩
      (.done b x y) ⟨[(.symbol,b)],[]⟩) r

private theorem widen {S A : Type} {tick : S → S × List A} {a z : S} {out : List A} {m n : Nat}
    (H : ChargedSegment tick a z out m) (h : m≤n) : ChargedSegment tick a z out n := by
  obtain ⟨k,hk,E⟩ := H
  exact ⟨k,hk.trans h,E⟩

private theorem prior_boundary (a : Config) (ending : Ending) : previousBoundary (ending.controller a.clock) := by
  cases ending with
  | gateNo => simp [Ending.controller,PrimeFieldSetupLedger.ConductorReferenceClock.gateRejected,previousBoundary]
  | composite => simp [Ending.controller,PrimeFieldSetupLedger.LiveSplitReply.compositeRecord,previousBoundary]
  | split g w b r x y => cases b <;> simp [Ending.controller,PrimeFieldSetupLedger.LiveSplitReply.readySymbol,
      PrimeFieldSetupLedger.LiveSplitReply.nonsplitRecord,previousBoundary]

private theorem no_prior_symbol (a : Config) (b : Bool) :
    Event.raw (.reply .symbol) b ∉ (ConductorGateTape.answers a.clock.specs).map .probe ++ callbacks a.clock.bits := by
  obtain ⟨g,p,s⟩ := a.clock.bits
  cases g <;> cases p <;> cases s <;> simp [callbacks]

private theorem arithmetic_cap (a : Config) (out : List Bool) (L : out.length=a.clock.w) :
    ConductorScalarSymbolTape.cost a.clock.w out ≤ a.scalarCap := by
  have P := power_width a.clock.w out
  rw [L] at P
  simp only [ConductorScalarSymbolTape.cost,Config.scalarCap]
  omega

private theorem early_finish (a : Config) (old : Ending)
    (H : old.bits=a.clock.bits) (falseSplit : a.clock.bits.2.2=false)
    (P : ChargedSegment PrimeFieldSetupLedger.PreparedSymbolClock.tick a.mounted (.clock (old.controller a.clock) a.arithmetic)
      ((ConductorGateTape.answers a.clock.specs).map .probe++callbacks a.clock.bits) a.clock.budget) :
    ∃ finish : Finish, finish.flags=a.record ∧
      ChargedSegment PrimeFieldSetupLedger.PreparedSymbolClock.tick a.mounted (finish.controller a) a.events a.budget := by
  refine ⟨.early old,by simp [Finish.flags,Config.record,H,falseSplit],?_⟩
  simpa only [Finish.controller,Config.budget,Config.events,falseSplit,Bool.false_eq_true,↓reduceIte,List.append_nil] using
    widen P (Nat.le_add_right a.clock.budget a.suffixCap)

/-- One actual finite controller from the mounted gate packets to the
completed conductor record. The reference primality machine and the
Euler run are unchanged; its live symbol request starts the real
quotient and scalar powers, then the actual typed reply and original
writer. Early rejections never start this arithmetic. A successful
record has been physically rewound for the next predicate parser.
The explicit cap is reference-only (in particular primality is slow). -/
theorem prepared_reference_clock (a : Config) (fit : a.clock.Fits) (auth : a.Authenticated) :
    ∃ finish : Finish, finish.flags=a.record ∧
      ChargedSegment PrimeFieldSetupLedger.PreparedSymbolClock.tick a.mounted (finish.controller a) a.events a.budget := by
  obtain ⟨old,B,H⟩ := reference_clock a.clock fit
  have P := reference_prefix a.arithmetic H (prior_boundary a old) (no_prior_symbol a)
  cases old with
  | gateNo unrun saved =>
    exact early_finish a (.gateNo unrun saved) B (by rw [← B]; rfl) P
  | composite g work =>
    exact early_finish a (.composite g work) B (by rw [← B]; rfl) P
  | split g trial ans cycle base exp =>
    cases ans with
    | false =>
      exact early_finish a (.split g trial false cycle base exp) B (by rw [← B]; rfl) P
    | true =>
      let c := a.clock
      have W : c.bits=(true,true,true) := B.symm
      have W₀ : a.clock.bits=(true,true,true) := W
      have hg : arithmeticGate c.d c.q := by
        by_contra ng
        simp [Input.bits,ng] at W
      have hp : c.q.Prime := by
        by_contra np
        simp [Input.bits,hg,primeFlag,np] at W
      let _ : Fact c.q.Prime := ⟨hp⟩
      obtain ⟨s,hx,hy⟩ := auth W
      obtain ⟨out,rows,x,y,L,_,Q⟩ := ConductorQuotientExponentTape.mounted_fixed_symbol c fit s a.xs hg
        a.u a.v a.divisorTail
      let b := a.symbol
      let r : Retained := ⟨⟨.done .one,[],[.start],rows.map .raw++ .stop::a.divisorTail⟩,
        ⟨[],(canonicalBits c.w c.q).reverse⟩⟩
      have M : ChargedSegment ReducedAddTape.ConductorQuotientExponentTape.tick a.arithmetic
          (.running r.divider r.q (.done b x y)) out
          (ReducedAddTape.ConductorQuotientExponentTape.prepareCost c.w c.w+ConductorScalarSymbolTape.cost c.w out) := by
        change ChargedSegment ReducedAddTape.ConductorQuotientExponentTape.tick
          (ReducedAddTape.ConductorQuotientExponentTape.mounted a.u a.v c.w c.w c.q c.d.r a.x a.y a.divisorTail)
          _ _ _
        rw [hx,hy]
        exact Q
      have N := prepared_to_reply b g c.p c.raw c.external cycle base exp trial ⟨[(.prime,true)],[]⟩ r x y M
      have upper := arithmetic_cap a out L
      have cost : 1+(ReducedAddTape.ConductorQuotientExponentTape.prepareCost c.w c.w+
          ConductorScalarSymbolTape.cost c.w out+1)+3+(if b then c.p.length+6 else 0) ≤ a.suffixCap := by
        change 1+(ReducedAddTape.ConductorQuotientExponentTape.prepareCost a.clock.w a.clock.w+
          ConductorScalarSymbolTape.cost a.clock.w out+1)+3+(if b then a.clock.p.length+6 else 0) ≤ _
        simp only [Config.suffixCap]
        cases b <;> simp_all
        omega
      refine ⟨.symbol g trial cycle base exp r x y b,by simp [Finish.flags,Config.record,W₀,b],?_⟩
      have R := P.join N
      have R' := widen R (Nat.add_le_add_left cost c.budget)
      simpa only [Finish.controller,Config.mounted,Config.budget,Config.events,W₀,↓reduceIte,List.append_assoc] using R'

end PrimeFieldFactorization.ConductorPreparedSymbolClock
