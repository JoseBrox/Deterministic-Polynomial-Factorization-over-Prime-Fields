import FactorizationAlgebra.ConductorSelectedPrefix
import ConductorSelectedParserFixture

namespace PrimeFieldFactorization.ConductorSelectedPrefixFixture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldSetupLedger.GateReply (Event Query GateState Origin)
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open ConductorFlagTape (In Record)
open ConductorSelectedReady (selectedClock descriptors symbolStart)
open ConductorSelectedReadyFixture (fixtureData wired laneGroup work)
open ConductorSelectedPrefix
open ConductorBetaFirst (controller protectedData actualWords)
open ConductorInputSite (rootFlag orientedSite)
open ConductorAdaptiveCalibration (nextData)

def wires : ConductorSelectedReady.Wiring := {wired with p := [], raw := []}

theorem early_interval_three (d : ConductorScan.Data) (hr : d.r=3) :
    ∀ q ∈ List.range' 2 5, (clockAt wires d q).bits.2.2=false := by
  intro q hq
  have E := List.mem_range'_1.mp hq
  exact early_at_three wires d hr (by omega) (by omega)

private def reachSplit : Nat → Ref → Option (GateState × Trial × CycleFrame × WordHead × WordHead)
  | 0, _ => none
  | n+1, s =>
    match s with
    | .split (.after q (.done true cycle base exp)) trial h =>
      if PrimeFieldSetupLedger.ScalarSymbolReply.symbolRequest q ∧ h.past=[(.prime,true)] then
        some (q.gate,trial,cycle,base,exp)
      else reachSplit n (PrimeFieldSetupLedger.ConductorReferenceClock.tick s).1
    | _ => reachSplit n (PrimeFieldSetupLedger.ConductorReferenceClock.tick s).1

private def reachLend : Nat → ConductorSelectedParser.State → List ConductorSelectedParser.Out →
    Option (ConductorSelectedParser.State × List ConductorSelectedParser.Out)
  | 0, _, _ => none
  | n+1, s, past =>
    match s with
    | .collect old w =>
      if (ConductorSelectedParser.lend old w).isSome then some (s,past.reverse)
      else let z := ConductorSelectedParser.tick s; reachLend n z.1 (z.2.reverse++past)
    | .parse _ _ => none

def expected : List Record :=
  [⟨false,false,false,false⟩,⟨false,false,false,false⟩,⟨true,false,false,false⟩,
    ⟨false,false,false,false⟩,⟨false,false,false,false⟩]

private def rawReplies (es : List Event) : List (Origin × Bool) :=
  es.filterMap (fun e => match e with | .raw k b => some (k,b) | _ => none)

theorem expected_twenty : (ConductorFlagTape.encode expected).length=20 := rfl

/-- All five earlier records were physically written by actual finite
reference transitions with the same post-calibration data as q7.
This fixture starts with an empty writer, not a pre-made prefix. -/
def fixture : IO Unit := do
  let some out := controller 59 fixtureData 2 139 7 | throw (IO.userError "reference controller missed")
  let hit := out.separator
  unless out.cal.rows.map ConductorObservations.Selected.prime == [139] &&
      (hit.prime,hit.root,hit.symbol) == (7,3,4) do
    throw (IO.userError "wrong actual calibration or separator")
  let dp := protectedData 59 139 (actualWords out.beta out.basis) fixtureData
  let d := nextData dp out.cal
  let qs := List.range' 2 (hit.prime-2)
  unless qs == [2,3,4,5,6] do throw (IO.userError "wrong derived original interval")
  let result := execute (ConductorSelectedPrefix.tick wires d) (prefixBudget wires d qs)
    (.next (initial wires [true]) qs)
  let .next v [] := result.1 | throw (IO.userError "the real early prefix did not finish")
  let expectedRaw : List (Origin × Bool) :=
    [(.gate,false),(.gate,false),(.gate,true),(.reply .prime,false),(.gate,false),(.gate,false)]
  unless decide (rawReplies result.2=expectedRaw) &&
      decide (v.old.writer.past=(ConductorFlagTape.encode expected).reverse) &&
      decide (v.old.rawPast=(expectedRaw.map (fun p => In.bit p.2)).reverse) &&
      decide (v.old.replies=wires.external) && decide (v.outputPast=[true]) do
    throw (IO.userError "wrong physically authored prefix or old heads")
  let x := selectedClock (carry wires v) dp out.cal hit
  if hp : x.q.Prime then do
    letI : Fact x.q.Prime := ⟨hp⟩
    if hs : rootFlag 59 x.q hit.root = true then do
      let site : ConductorSplitSite.Site x.q (ConductorPrincipalWords.wT 59)
        (ConductorPrincipalWords.wN 59) := orientedSite hs
      let ds := descriptors out.solution.fixed (List.replicate out.solution.fixed.length laneGroup)
      let some (g,trial,cycle,base,exp) := reachSplit (x.budget+1)
        (startAt (selectedClock wires dp out.cal hit) v)
        | throw (IO.userError "carried q7 writer did not reach actual split")
      let some (boundary,earlierEvents) := reachLend 100000
        (.collect (symbolStart x site ds work g trial cycle base exp) v.outputPast) []
        | throw (IO.userError "selected writer did not reach ready")
      unless decide (earlierEvents=[.upstream (.raw (.reply .symbol) true)]) do
        throw (IO.userError "duplicate or missing selected symbol")
      let opened := ConductorSelectedParser.tick boundary
      let .parse _ reader := opened.1 | throw (IO.userError "failed original cursor loan")
      let expectedCells := ConductorFlagTape.encode (expected++[⟨true,true,true,true⟩])
      unless decide (reader.readRest=expectedCells) && opened.2.isEmpty do
        throw (IO.userError "wrong original record cells")
      let done := execute ConductorSelectedParser.tick 25 boundary
      let .parse a z := done.1 | throw (IO.userError "25 transitions did not finish")
      let .continuing (.reply (.returned old _ (.done true sa sb) localReply) retained) bank := a
        | throw (IO.userError "wrong retained original archive")
      let l := represented id (sa.word.past.take x.w).reverse
      let r := represented id (sb.word.past.take x.w).reverse
      let flags := List.replicate 5 false++[true]
      unless decide (done.2=flags.map ConductorSelectedParser.Out.flag) &&
          decide (z.view=(.hit,[])) && decide (z.writePast=flags.reverse++[true]) &&
          decide (z.readPast.reverse=expectedCells) && z.readPast.length == 24 &&
          old.writer.right.isEmpty && decide (old.replies=wires.external) &&
          decide (localReply.past=[(.symbol,true)]) && localReply.right.isEmpty &&
          decide (retained.q.rest=(canonicalBits x.w 7).reverse) && bank.receipts.length == ds.length &&
          l == 1 && r == 2 && (((l : ZMod x.q)/(r : ZMod x.q)).val == hit.symbol) do
        throw (IO.userError "wrong exact paid parser endpoint or retained heads")
      IO.println (qs,hit.prime,hit.root,hit.symbol,z.readPast.length,25,flags)
    else throw (IO.userError "selected root not authenticated")
  else throw (IO.userError "selected prime not authenticated")

set_option maxHeartbeats 0 in
#eval fixture

end PrimeFieldFactorization.ConductorSelectedPrefixFixture
