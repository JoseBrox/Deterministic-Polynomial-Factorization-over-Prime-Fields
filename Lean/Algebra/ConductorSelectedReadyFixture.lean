import FactorizationAlgebra.ConductorSelectedReady

namespace PrimeFieldFactorization.ConductorSelectedReadyFixture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (exponentFold)
open PrimeFieldSetupLedger.GateReply (Event Query GateState)
open PrimeFieldSetupLedger.TrialPrimeReply (Trial)
open ConductorFlagTape (In)
open ConductorScalarSymbolTape (Mount)
open ConductorFixedScalarTape (Lane)
open ConductorSelectedReady
open ConductorBetaFirst (controller protectedData actualWords)
open ConductorComputedBetaListSymbol (fixedList)
open ConductorInputSite (rootFlag orientedSite)
open ConductorReferenceClock (Input)
open ConductorFixedAssembly (evalFixed)
open ConductorPrincipalWords (wT)

def fixtureData : ConductorScan.Data := ⟨3,17,59,[79]⟩
def writerPrefix : List In := [.bit false,.bit true,.bit false,.bit true]
def wired : Wiring := ⟨8,writerPrefix.reverse,[.bit false],⟨[],[]⟩,[],.abc,[],[],[],[],[],[],[]⟩
def mount : Mount := ⟨.cab,[],[],[],[],[],[],[]⟩
def lane : Lane := ⟨.bca,[],[],[],[],[],mount⟩
def laneGroup : Lanes := ⟨lane,lane,lane,lane⟩
def work : Work := ⟨mount,mount,[],[],[],[],[],[],[]⟩

private def seek {S A : Type} (tick : S → S × List Event) (done : S → Option A) :
    Nat → S → List Event → Option (A × List Event)
  | 0, s, past => (done s).map (fun a => (a,past.reverse))
  | n+1, s, past =>
    match done s with
    | some a => some (a,past.reverse)
    | none => let (z,out) := tick s; seek tick done n z (out.reverse++past)

private def splitPoint : PrimeFieldSetupLedger.ConductorReferenceClock.State →
    Option (GateState × Trial × CycleFrame × WordHead × WordHead)
  | .split (.after s (.done true cycle base exp)) trial h =>
    if PrimeFieldSetupLedger.ScalarSymbolReply.symbolRequest s ∧ h.past=[(.prime,true)] then
      some (s.gate,trial,cycle,base,exp)
    else none
  | _ => none

private def writerPoint : PrimeFieldSetupLedger.ComputedBetaListSymbol.State →
    Option (PrimeFieldSetupLedger.LiveSplitReply.ReplyState ×
      PrimeFieldSetupLedger.PreparedSymbolClock.Retained × ConductorBetaListTape.Retained ×
      ConductorScalarSymbolTape.Snap × ConductorScalarSymbolTape.Snap)
  | .continuing (.reply (.returned s _ (.done true sa sb) h) old) fold =>
    if s.writer.mode=.ready ∧ h.past=[(.symbol,true)] ∧ h.right=[] then some (s,old,fold,sa,sb)
    else none
  | _ => none

theorem literal_signed_examples :
    exponentFold (exponentBits (-5)) 0=5 ∧ exponentFold (exponentBits 0) 0=0 ∧
      (descriptor ((2,-1),-5) laneGroup).word=(2,-1) ∧
      (descriptor ((2,-1),-5) laneGroup).exponent = -5 := by
  exact ⟨exponentBits_exact (-5),exponentBits_exact 0,rfl,rfl⟩

/-- Runs the existing finite reference machines at the actual returned
fresh site. Supplies only literal reusable scratch lanes; no prior
whole-scan tape is simulated by the fixture's test writerPrefix. -/
def fixture : IO Unit := do
  let some out := controller 59 fixtureData 2 139 7 | throw (IO.userError "controller did not return")
  let hit := out.separator
  unless out.cal.rows.map ConductorObservations.Selected.prime == [139] &&
      (hit.prime,hit.root,hit.symbol) == (7,3,4) do
    throw (IO.userError s!"unexpected actual selection: {repr hit}")
  let dp := protectedData 59 139 (actualWords out.beta out.basis) fixtureData
  let x := selectedClock wired dp out.cal hit
  unless x.q == 7 && x.d.r == 3 && x.d.p == 17 do
    throw (IO.userError "selected clock substituted a number")
  if hp : x.q.Prime then do
    letI : Fact x.q.Prime := ⟨hp⟩
    if hs : rootFlag 59 x.q hit.root = true then do
      let s : ConductorSplitSite.Site x.q (ConductorPrincipalWords.wT 59) (ConductorPrincipalWords.wN 59) := orientedSite hs
      let ds := descriptors out.solution.fixed (List.replicate out.solution.fixed.length laneGroup)
      unless fixedList ds == out.solution.fixed && ds.all (fun d => exponentFold d.bits 0 == d.exponent.natAbs) do
        throw (IO.userError "mounted signed descriptors differ")
      let some ((g,trial,cycle,base,exp),up) := seek PrimeFieldSetupLedger.ConductorReferenceClock.tick
        splitPoint x.budget x.mounted [] | throw (IO.userError "the selected reference clock did not reach split")
      unless decide (up = (ConductorGateTape.answers x.specs).map Event.probe++
          ConductorReferenceClock.callbacks (true,true,true)) do
        throw (IO.userError "unexpected selected gate/prime/split trace")
      let some ((writer,retained,fold,sa,sb),events) := seek PrimeFieldSetupLedger.ComputedBetaListSymbol.tick
        writerPoint 100000 (symbolStart x s ds work g trial cycle base exp) []
        | throw (IO.userError "the actual selected symbol clock did not return ready")
      let l := represented id (sa.word.past.take x.w).reverse
      let r := represented id (sb.word.past.take x.w).reverse
      let e := (x.q-1)/x.d.r
      let L := evalFixed x.q (wT 59) s.left out.solution.fixed
      let R := evalFixed x.q (wT 59) s.right out.solution.fixed
      unless decide (events=[.raw (.reply .symbol) true]) &&
          decide (writer.writer.right=writerPrefix++List.replicate 4 (.bit true)) &&
          decide (writer.writer.past=[]) && decide (writer.replies=wired.external) &&
          decide (retained.q.rest=(canonicalBits x.w x.q).reverse) && fold.receipts.length == ds.length &&
          s.left.val == 3 && s.right.val == 5 && e == 2 &&
          exponentFold sa.exponent.past.reverse 0 == e && exponentFold sb.exponent.past.reverse 0 == e &&
          sa.word.rest.isEmpty && sb.word.rest.isEmpty && l == (L^e).val && r == (R^e).val &&
          (l,r) == (1,2) &&
          (((l : ZMod x.q)/(r : ZMod x.q)).val == hit.symbol) &&
          (((r : ZMod x.q)/(l : ZMod x.q)).val == 2) do
        throw (IO.userError s!"selected symbol writer or represented powers mismatch {(l,r,e,s.left.val,s.right.val)}")
      IO.println (hit.prime,hit.root,hit.symbol,ds.length,l,r,e,writer.writer.right.length)
    else throw (IO.userError "the returned root is not authentic")
  else throw (IO.userError "the returned prime is not authentic")

set_option maxHeartbeats 0 in
#eval fixture

end PrimeFieldFactorization.ConductorSelectedReadyFixture
