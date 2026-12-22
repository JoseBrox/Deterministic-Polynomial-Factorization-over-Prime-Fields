import FactorizationAlgebra.ConductorLateNegative
import ConductorSelectedPrefixFixture

namespace PrimeFieldFactorization.ConductorLateNegativeFixture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (exponentFold)
open PrimeFieldSetupLedger.GateReply (Event Query GateState)
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open ConductorSelectedReady (descriptors symbolStart)
open ConductorSelectedReadyFixture (fixtureData laneGroup work)
open ConductorSelectedPrefix (clockAt startAt initial prefixBudget)
open ConductorSelectedPrefixFixture (wires)
open ConductorLateNegative
open ConductorBetaFirst (controller)
open ConductorInputSite (chooseRoot rootFlag orientedSite)
open ConductorPrincipalWords (wT wN)
open ConductorFixedAssembly (Fixed evalFixed)
open ConductorWitnessTransfer (OffSupports)
open ConductorFlagTape (In)

def literal : Fixed := [((-2,1),1),((-3,-1),1)]

set_option maxRecDepth 10000 in
local instance prime193 : Fact (Nat.Prime 193) := ⟨by decide⟩

theorem actual_root193 : chooseRoot 59 193 = some 42 := by decide +kernel

theorem literal_support193 : OffSupports (wT 59) (wN 59) literal 193 := by
  intro x hx
  simp only [literal,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl <;> decide

theorem literal_powers193 :
    let s : ConductorSplitSite.Site 193 (wT 59) (wN 59) :=
      orientedSite ((ConductorInputSite.chooseRoot_first 59 193 42).mp actual_root193).1
    s.left.val=42 ∧ s.right.val=152 ∧
      (evalFixed 193 (wT 59) s.left literal)^64=(108 : ZMod 193) ∧
      (evalFixed 193 (wT 59) s.right literal)^64=(108 : ZMod 193) ∧
      (108 : ZMod 193) ≠ 0 := by
  decide +kernel

private def reachSplit : Nat → ConductorSelectedPrefix.Ref →
    Option (GateState × Trial × CycleFrame × WordHead × WordHead)
  | 0, _ => none
  | n+1, s =>
    match s with
    | .split (.after q (.done true cycle base exp)) trial h =>
      if PrimeFieldSetupLedger.ScalarSymbolReply.symbolRequest q ∧ h.past=[(.prime,true)] then
        some (q.gate,trial,cycle,base,exp)
      else reachSplit n (PrimeFieldSetupLedger.ConductorReferenceClock.tick s).1
    | _ => reachSplit n (PrimeFieldSetupLedger.ConductorReferenceClock.tick s).1

private def seekFalse (next : ConductorReferenceClock.Input) :
    Nat → ConductorLateNegative.State → List Event → Option (ConductorLateNegative.State × List Event)
  | 0, _, _ => none
  | n+1, s, past =>
    match s with
    | .driving old w =>
      if (takeFalse old w).isSome then some (s,past.reverse)
      else let z := ConductorLateNegative.tick next s; seekFalse next n z.1 (z.2.reverse++past)
    | _ => none

/-- Standalone q193 window after one actually written gate-reject
record. The actual solver supplies the calibrated words; this is not
an execution of all candidates q2 through q193. -/
def fixture : IO Unit := do
  let some out := controller 59 fixtureData 2 139 7 | throw (IO.userError "affine controller missed")
  unless out.cal.rows.map ConductorObservations.Selected.prime == [139] &&
      out.solution.fixed == literal && out.separator.prime == 7 do
    throw (IO.userError s!"actual calibration or fixed words differ: {repr (out.cal.rows.map ConductorObservations.Selected.prime,out.solution.fixed,out.separator)}")
  let seed := initial wires [false]
  let d := (candidateClock wires seed 59 139 193 fixtureData out).d
  let init := execute (ConductorSelectedPrefix.tick wires d) (prefixBudget wires d [2]) (.next seed [2])
  let .next v [] := init.1 | throw (IO.userError "original q2 writer did not reach rejection")
  let x := candidateClock wires v 59 139 193 fixtureData out
  let dp := ConductorBetaFirst.protectedData 59 139
    (ConductorBetaFirst.actualWords out.beta out.basis) fixtureData
  unless !(ConductorFinalSeparator.finalTest 59 dp out.cal out.solution.fixed x.q) do
    throw (IO.userError "the actual protected final test did not reject q193")
  let next := clockAt wires x.d (x.q+1)
  unless x.bits == (true,true,true) && x.d.r == 3 && x.d.p == 17 &&
      ConductorFinalSeparator.wordSupportFlag 59 out.solution.fixed x.q do
    throw (IO.userError "q193 does not pass all earlier tested guards")
  let some u := chooseRoot 59 x.q | throw (IO.userError "no actual split root")
  if hp : x.q.Prime then do
    letI : Fact x.q.Prime := ⟨hp⟩
    if hs : rootFlag 59 x.q u=true then do
      let s : ConductorSplitSite.Site x.q (wT 59) (wN 59) := orientedSite hs
      let ds := descriptors out.solution.fixed (List.replicate out.solution.fixed.length laneGroup)
      let some (g,trial,cycle,base,exp) := reachSplit (x.budget+1) (startAt (clockAt wires x.d x.q) v)
        | throw (IO.userError "actual q193 reference split did not reach symbol")
      let some (bound,events) := seekFalse next 200000
        (.driving (symbolStart x s ds work g trial cycle base exp) v.outputPast) []
        | throw (IO.userError "false symbol did not return")
      unless decide (events=[.raw (.reply .symbol) false]) do
        throw (IO.userError "symbol false did not originate from the actual scalar controller")
      let (.rejected w r,cut) := ConductorLateNegative.tick next bound
        | throw (IO.userError "no actual retained miss")
      let (.next (.gate entered (.division tr) _) o kept,issued) :=
          ConductorLateNegative.tick next (.rejected w r)
        | throw (IO.userError "q194 not actually requested")
      let l := r.left.consumedValue x.w
      let rr := r.right.consumedValue x.w
      unless cut.isEmpty && issued.isEmpty && u == 42 && s.right.val == 152 &&
          exponentFold r.left.exponent.past.reverse 0 == 64 &&
          exponentFold r.right.exponent.past.reverse 0 == 64 && l == 108 && rr == 108 &&
          r.left.word.rest.isEmpty && r.right.word.rest.isEmpty &&
          decide (w.old.writer.past=[.bit false,.bit true,.bit true,.bit true]++v.old.writer.past) &&
          decide (w.old.rawPast=[.bit false,.bit true,.bit true,.bit true]++v.old.rawPast) &&
          w.old.writer.right.isEmpty && decide (entered.writer=w.old.writer) &&
          decide (entered.rawPast=w.old.rawPast) && decide (entered.replies=v.old.replies) &&
          decide (o=v.outputPast) && decide (r.localReply.past=[(.symbol,false)]) &&
          decide (kept.localReply=r.localReply) &&
          decide (r.arithmetic.q.rest=(canonicalBits x.w 193).reverse) &&
          decide (kept.arithmetic.q.rest=r.arithmetic.q.rest) && kept.bank.receipts.length == ds.length &&
          exponentFold tr.rem.input 0 == 194 do
        throw (IO.userError "wrong retained writer, original q head/powers, or successor request")
      IO.println (x.q,u,s.right.val,l,rr,w.old.writer.past.length,2,exponentFold tr.rem.input 0)
    else throw (IO.userError "split root failed check")
  else throw (IO.userError "candidate not prime")

set_option maxHeartbeats 0 in
#eval fixture

end PrimeFieldFactorization.ConductorLateNegativeFixture
