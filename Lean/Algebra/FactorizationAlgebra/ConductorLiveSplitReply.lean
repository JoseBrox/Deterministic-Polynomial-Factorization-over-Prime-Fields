import FactorizationAlgebra.ConductorLiveEulerTape
import PrimeFieldFactorization.SetupLiveSplitReply

namespace PrimeFieldFactorization.ConductorLiveSplitReply
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (powerBudget)
open PrimeFieldSetupLedger.LiveSplitReply
open PrimeFieldSetupLedger.GateReply (Query GateState)
open ConductorFlagTape (In)
open ConductorScan (Data arithmeticGate)
open ConductorFixedScan (primeFlag splitFlag)

def splitBank (role : TapeRoles) (n w q D : Nat) (sourceTail : List Cell)
    (pa py po pm seen bp ep : List Bool) : SplitState :=
  .old (.reduction (ConductorRemainderTape.start n w D q sourceTail)
    (EulerInit.ports role pa py po pm seen bp ep []))

def splitBudget (n w q : Nat) : Nat :=
  let e := (canonicalBits n (q/2)).reverse
  ((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
    (1+(EulerExponent.cost n+1))+(powerBudget n e+(n+2))

/-- The typed positive primality reply launches the actual split
callback. The next externally mounted response is untouched; the
split bit comes only from the Euler arithmetic bank. -/
theorem live_split_after_prime (g : GateState) (p raw : List In) (past tail : List (Query × Bool))
    (role : TapeRoles) (n w q D : Nat) (sourceTail : List Cell)
    (pa py po pm seen bp ep : List Bool)
    (hq : q < 2^n) (qbig : 2<q) (odd : q%2=1) (hD : D < 2^w) (hNZ : D%q ≠ 0) :
    let b := splitFlag D q
    let reply : PrimeFieldSetupLedger.GateReply.ReplyHead := ⟨(.prime,true)::past,tail⟩
    let final := if b then readySymbol g p raw reply else nonsplitRecord g p raw reply
    let e := (canonicalBits n (q/2)).reverse
    let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
    ∃ (rows : List Digit) (r : CycleFrame), ChargedSegment PrimeFieldSetupLedger.LiveSplitReply.tick
      (.reply (primeAt g p raw ⟨past,(.prime,true)::tail⟩)
        (splitBank role n w q D sourceTail pa py po pm seen bp ep))
      (.after final (.running (.done b r base ⟨e.reverse++ep,[]⟩) [.start] (rows.map .raw++ .stop::sourceTail)))
      [.raw (.reply .prime) true,.raw (.reply .split) b]
      (3+(splitBudget n w q+1)+(if b then 1 else 2)) := by
  obtain ⟨rows,r,out,E⟩ := ConductorEulerTape.liveConductorEulerSplit role n w q D sourceTail
    pa py po pm seen bp ep hq qbig odd hD hNZ
  exact ⟨rows,r,true_prime_to_split g p raw past tail _ r _ _ _ _ out _ _ E⟩

/-- One observed run from the real arithmetic gate through its raw
reply, the actual typed primality reply, and the same-clock physical
split callback. The primeFlag cell is an authenticated supplied input;
it is not recomputed. The split bank has independent original mounted
D/q inputs and pays its actual residue computation. -/
theorem gate_then_live_split (d : Data) (q gw n w : Nat)
    (p raw : List In) (past tail : List (Query × Bool))
    (role : TapeRoles) (sourceTail : List Cell) (pa py po pm seen bp ep : List Bool)
    (gwQ : q<2^gw) (gwR : d.r<2^gw) (gwP : d.p<2^gw) (gwD : d.D<2^gw)
    (gwSq : d.r*d.r<2^gw) (gwA : ∀ a ∈ d.avoid, a<2^gw)
    (hr : 2≤d.r) (hg : arithmeticGate d q) (prime : q.Prime)
    (hq : q<2^n) (hD : d.D<2^w) :
    let b := splitFlag d.D q
    let specs := ConductorGateTape.specs gw d q
    let reply : PrimeFieldSetupLedger.GateReply.ReplyHead := ⟨(.prime,true)::past,tail⟩
    let e := (canonicalBits n (q/2)).reverse
    let base : WordHead := ⟨bp,canonicalBits n (q-d.D%q)⟩
    ∃ (saved : List ConductorGateTape.Job) (rows : List Digit) (r : CycleFrame),
      let g := ConductorGateTape.State.finished true (ConductorGateTape.unrun specs) saved
      let final := if b then readySymbol g p raw reply else nonsplitRecord g p raw reply
      ChargedSegment PrimeFieldSetupLedger.LiveSplitReply.tick
        (.reply (PrimeFieldSetupLedger.GateReply.computeAt (ConductorGateTape.start gw d q) p
          ⟨past,(.prime,primeFlag q)::tail⟩ raw)
          (splitBank role n w q d.D sourceTail pa py po pm seen bp ep))
        (.after final (.running (.done b r base ⟨e.reverse++ep,[]⟩) [.start] (rows.map .raw++ .stop::sourceTail)))
        ((ConductorGateTape.answers specs).map .probe++
          [.raw .gate true,.raw (.reply .prime) true,.raw (.reply .split) b])
        ((ConductorGateTape.budget specs+2)+(3+(splitBudget n w q+1)+(if b then 1 else 2))) := by
  have qbig := ConductorFixedScan.gate_odd d hr q hg
  have odd : q%2=1 := prime.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hNZ : d.D%q ≠ 0 := hg.2.2.2.1
  have F : primeFlag q = true := by simp [primeFlag,prime]
  obtain ⟨saved,H⟩ := ConductorGateTape.gate_run gw d q gwQ gwR gwP gwD gwSq (by omega) gwA
  have hGate : decide (arithmeticGate d q) = true := decide_eq_true hg
  rw [hGate] at H
  let g : GateState := .finished true (ConductorGateTape.unrun (ConductorGateTape.specs gw d q)) saved
  let bank := splitBank role n w q d.D sourceTail pa py po pm seen bp ep
  have P := gate_to_live_prime p raw ⟨past,(.prime,true)::tail⟩ bank H
  obtain ⟨rows,r,L⟩ := live_split_after_prime g p raw past tail role n w q d.D sourceTail
    pa py po pm seen bp ep hq qbig odd hD hNZ
  refine ⟨saved,rows,r,?_⟩
  simpa only [F,List.append_assoc,List.singleton_append] using P.join L

end PrimeFieldFactorization.ConductorLiveSplitReply
