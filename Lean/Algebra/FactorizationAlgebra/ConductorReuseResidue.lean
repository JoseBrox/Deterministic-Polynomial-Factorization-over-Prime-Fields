import FactorizationAlgebra.ConductorEulerTape
import PrimeFieldFactorization.SetupReuseResidue

namespace PrimeFieldFactorization.ConductorReuseResidue
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (powerBudget)
open PrimeFieldSetupLedger.ReuseResidue
open PrimeFieldSetupLedger.LiveSplitReply (readySymbol nonsplitRecord)
open PrimeFieldSetupLedger.GateReply (Query)
open ConductorFlagTape (In)
open ConductorScan (Data arithmeticGate)
open ConductorFixedScan (primeFlag splitFlag)

def splitBudget (w q : Nat) : Nat :=
  let e := (canonicalBits w (q/2)).reverse
  (EulerInit.remountCost w+1)+(1+(EulerExponent.cost w+1))+(powerBudget w e+(w+2))

/-- The arithmetic gate and Euler share exactly one discriminant packet:
after the authentic positive typed prime reply, the actual saved source
is borrowed and then returned before the raw split bit is consumed.
There is no second mounting or run of D mod q. The serial primality
oracle, mounting of the gate inputs, and symbol callback are separate. -/
theorem gate_then_reuse_split (d : Data) (q w : Nat)
    (p raw : List In) (past tail : List (Query × Bool))
    (role : TapeRoles) (pa py po pm seen bp ep : List Bool)
    (wQ : q<2^w) (wR : d.r<2^w) (wP : d.p<2^w) (wD : d.D<2^w)
    (wSq : d.r*d.r<2^w) (wA : ∀ a ∈ d.avoid, a<2^w)
    (hr : 2≤d.r) (hg : arithmeticGate d q) (prime : q.Prime) :
    let b := splitFlag d.D q
    let specs := ConductorGateTape.specs w d q
    let u := EulerInit.ports role pa py po pm seen bp ep []
    let reply : PrimeFieldSetupLedger.GateReply.ReplyHead := ⟨(.prime,true)::past,tail⟩
    let e := (canonicalBits w (q/2)).reverse
    let base : WordHead := ⟨bp,canonicalBits w (q-d.D%q)⟩
    ∃ (rows : List Digit) (sq co av direct low : ConductorGateTape.Job) (r : CycleFrame),
      let c := ConductorRemainderTape.classify (d.D%q)
      let g := gateShell sq co av direct low ⟨.done c,[],[.start],rows.map .raw++[.stop]⟩
      let final := if b then readySymbol g p raw reply else nonsplitRecord g p raw reply
      ChargedSegment PrimeFieldSetupLedger.ReuseResidue.tick
        (.waiting (PrimeFieldSetupLedger.GateReply.computeAt (ConductorGateTape.start w d q) p
          ⟨past,(.prime,primeFlag q)::tail⟩ raw) u)
        (.after final (.done b r base ⟨e.reverse++ep,[]⟩))
        ((ConductorGateTape.answers specs).map .probe++
          [.raw .gate true,.raw (.reply .prime) true,.raw (.reply .split) b])
        ((ConductorGateTape.budget specs+2)+(3+(splitBudget w q+1)+(if b then 1 else 2))) := by
  let c := ConductorRemainderTape.classify (d.D%q)
  let u := EulerInit.ports role pa py po pm seen bp ep []
  have qbig := ConductorFixedScan.gate_odd d hr q hg
  have odd : q%2=1 := prime.mod_two_eq_one_iff_ne_two.mpr (by omega)
  have hNZ : d.D%q ≠ 0 := hg.2.2.2.1
  have nz : c ≠ .zero := fun e => hNZ ((ConductorRemainderTape.classify_zero _).mp e)
  have F : primeFlag q = true := by simp [primeFlag,prime]
  obtain ⟨rows,sq,co,av,direct,low,wl,mv,rv,G⟩ :=
    ConductorGateTape.gate_run_saved w d q wQ wR wP wD wSq (by omega) wA hg
  obtain ⟨r,out,S⟩ := EulerExponent.live_saved_residue role w q d.D rows [] pa py po pm seen bp ep
    wl mv rv wQ qbig odd hNZ
  let h := rows.map Cell.raw++[.stop]
  let g := gateShell sq co av direct low ⟨.done c,[],[.start],h⟩
  let base : WordHead := ⟨bp,canonicalBits w (q-d.D%q)⟩
  let exp : WordHead := ⟨canonicalBits w (q/2)++ep,[]⟩
  let b := splitFlag d.D q
  have E : ChargedSegment EulerExponent.control
      (.old (.initialization (EulerInit.residueEntry ⟨.done c,[],[.start],h⟩ u) u.inactive))
      (.running (.done b r base exp) [.start] h) (out++[b]) (splitBudget w q) := by
    simpa only [u,h,b,base,exp,List.reverse_reverse,splitBudget,EulerInit.residueEntry,EulerInit.ports,EulerInit.start,
      ConductorEulerTape.splitFlag_eq d.D q qbig odd hNZ] using S
  have G' : ChargedSegment ConductorGateTape.tick (ConductorGateTape.start w d q) g
      (ConductorGateTape.answers (ConductorGateTape.specs w d q))
      (ConductorGateTape.budget (ConductorGateTape.specs w d q)) := G
  have P := gate_to_prime p raw ⟨past,(.prime,true)::tail⟩ u G'
  have T := true_prime_borrow sq co av direct low c nz [] [.start] h p raw past tail u
    r base exp out b (splitBudget w q) E
  refine ⟨rows,sq,co,av,direct,low,r,?_⟩
  simpa only [F,List.append_assoc,List.singleton_append,List.reverse_reverse] using P.join T

/-- At the same arithmetic word width the bound loses exactly the
earlier second remainder pass and its reduction-to-initializer tick. -/
theorem omit_duplicate_reduction (w q : Nat) :
    (((ConductorRemainderTape.cost w w+1)+(EulerInit.remountCost w+1))+
      (1+(EulerExponent.cost w+1))+(powerBudget w (canonicalBits w (q/2)).reverse+(w+2)))
      = (ConductorRemainderTape.cost w w+1) + splitBudget w q := by
  simp only [splitBudget,Nat.add_assoc]

end PrimeFieldFactorization.ConductorReuseResidue
