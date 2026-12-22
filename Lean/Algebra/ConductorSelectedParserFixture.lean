import FactorizationAlgebra.ConductorSelectedParser
import ConductorSelectedReadyFixture

namespace PrimeFieldFactorization.ConductorSelectedParserFixture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (exponentFold)
open PrimeFieldSetupLedger.GateReply (Event Query GateState)
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open ConductorFlagTape (In Record)
open ConductorSelectedReady (selectedClock descriptors symbolStart)
open ConductorSelectedReadyFixture (fixtureData wired laneGroup work writerPrefix)
open ConductorSelectedParser
open ConductorBetaFirst (controller protectedData actualWords)
open ConductorInputSite (rootFlag orientedSite)

def earlier : List Record := [⟨false,true,false,true⟩]

theorem fixture_prefix_exact : wired.p=(ConductorFlagTape.encode earlier).reverse := rfl

theorem fixture_prefix_rejects : ∀ r ∈ earlier, r.accepts=false := by
  intro r hr
  have E := List.mem_singleton.mp hr
  subst r
  rfl

private def reachSplit : Nat → PrimeFieldSetupLedger.ConductorReferenceClock.State →
    Option (GateState × Trial × CycleFrame × WordHead × WordHead)
  | 0, _ => none
  | n+1, s =>
    match s with
    | .split (.after q (.done true cycle base exp)) trial h =>
      if PrimeFieldSetupLedger.ScalarSymbolReply.symbolRequest q ∧ h.past=[(.prime,true)] then
        some (q.gate,trial,cycle,base,exp)
      else reachSplit n (PrimeFieldSetupLedger.ConductorReferenceClock.tick s).1
    | _ => reachSplit n (PrimeFieldSetupLedger.ConductorReferenceClock.tick s).1

private def untilLend : Nat → State → List Out → Option (State × List Out)
  | 0, _, _ => none
  | n+1, s, past =>
    match s with
    | .collect old w =>
      if (lend old w).isSome then some (s,past.reverse)
      else let z := tick s; untilLend n z.1 (z.2.reverse++past)
    | .parse _ _ => none

/-- Bounded reference execution from actual selected output. The single
rejected record is literal fixture prefix, not scan history. -/
def fixture : IO Unit := do
  let some out := controller 59 fixtureData 2 139 7 | throw (IO.userError "reference controller missed")
  let hit := out.separator
  unless (hit.prime,hit.root,hit.symbol) == (7,3,4) do
    throw (IO.userError "wrong actual separator")
  let x := selectedClock wired (protectedData 59 139 (actualWords out.beta out.basis) fixtureData) out.cal hit
  if hp : x.q.Prime then do
    letI : Fact x.q.Prime := ⟨hp⟩
    if hs : rootFlag 59 x.q hit.root = true then do
      let site : ConductorSplitSite.Site x.q (ConductorPrincipalWords.wT 59)
        (ConductorPrincipalWords.wN 59) := orientedSite hs
      let ds := descriptors out.solution.fixed (List.replicate out.solution.fixed.length laneGroup)
      let some (g,trial,cycle,base,exp) := reachSplit (x.budget+1) x.mounted
        | throw (IO.userError "missing actual reached split")
      let some (boundary,earlierEvents) := untilLend 100000
        (.collect (symbolStart x site ds work g trial cycle base exp) [true]) []
        | throw (IO.userError "missing paid ready boundary")
      unless decide (earlierEvents=[.upstream (.raw (.reply .symbol) true)]) do
        throw (IO.userError "duplicate or missing local reply")
      let opened := ConductorSelectedParser.tick boundary
      let .parse _ reader := opened.1 | throw (IO.userError "original writer did not lend")
      unless opened.2.isEmpty && decide (reader.readRest=writerPrefix++List.replicate 4 (.bit true)) do
        throw (IO.userError "writer prefix or selected record replaced")
      let done := execute ConductorSelectedParser.tick 9 boundary
      let .parse a z := done.1 | throw (IO.userError "nine transfer/read ticks did not hit")
      let .continuing (.reply (.returned old _ (.done true sa sb) localReply) retained) bank := a
        | throw (IO.userError "wrong returned archive")
      let l := represented id (sa.word.past.take x.w).reverse
      let r := represented id (sb.word.past.take x.w).reverse
      unless decide (done.2=[.flag false,.flag true]) && decide (z.view=(.hit,[])) &&
          decide (z.writePast=[true,false,true]) && decide (z.readPast.reverse=reader.readRest) &&
          old.writer.right.isEmpty && decide (old.replies=wired.external) &&
          decide (localReply.past=[(.symbol,true)]) && localReply.right.isEmpty &&
          decide (retained.q.rest=(canonicalBits x.w 7).reverse) && bank.receipts.length == ds.length &&
          l == 1 && r == 2 && (((l : ZMod x.q)/(r : ZMod x.q)).val == hit.symbol) do
        throw (IO.userError "wrong reader/writer, q head, original local reply, or actual power bank")
      IO.println (hit.prime,hit.root,hit.symbol,z.readPast.length,9,old.writer.right.length,bank.receipts.length)
    else throw (IO.userError "selected root not authenticated")
  else throw (IO.userError "selected prime not authenticated")

set_option maxHeartbeats 0 in
#eval fixture

end PrimeFieldFactorization.ConductorSelectedParserFixture
