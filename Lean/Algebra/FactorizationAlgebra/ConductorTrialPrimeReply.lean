import FactorizationAlgebra.ConductorFixedScan
import PrimeFieldFactorization.SetupTrialPrimeReply

namespace PrimeFieldFactorization.ConductorTrialPrimeReply
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape (Cell)
open PrimeFieldSetupLedger.TrialPrimeReply
open PrimeFieldSetupLedger.LiveSplitReply (primeAt)
open PrimeFieldSetupLedger.GateReply (Query Event ReplyHead GateState)
open ConductorFlagTape (In)
open ConductorScan (Data arithmeticGate)
open ConductorFixedScan (primeFlag)

/-- The reference decision is extensionally the exact established
conductor primality callback; no host test supplies the response bit. -/
theorem reference_primeFlag (q : Nat) (qbig : 2<q) :
    primeFlag q=true ↔ ConductorTrialPrimeTape.nondivisors q 2 := by
  rw [primeFlag,decide_eq_true_eq,Nat.prime_def_lt']
  simp [ConductorTrialPrimeTape.nondivisors,Nat.dvd_iff_mod_eq_zero,show 2≤q by omega]

/-- At the live accepted-gate primality request, a reference-only exact
typed answer is physically produced and consumed. q must be mounted
on its authenticated w-bit tape; the arithmetic gate implies q>2.
For prime q this leaves the same split request that the residue-reuse
controller accepts; for composite q no downstream query is issued. -/
theorem conductor_reference_prime (d : Data) (q w : Nat)
    (g : GateState) (p raw : List In) (external : ReplyHead) (tail : List Cell)
    (wQ : q<2^w) (hr : 2≤d.r) (hg : arithmeticGate d q) :
    let b := primeFlag q
    ∃ (qp qr : List Bool) (l r : List Cell),
      ChargedSegment PrimeFieldSetupLedger.TrialPrimeReply.tick
        (.checking (primeAt g p raw external) (ConductorTrialPrimeTape.mounted w q 2 tail))
        (.returned (finalAt g p raw external b) (.done b qp qr l r) ⟨[(.prime,b)],[]⟩)
        [.raw (.reply .prime) b] ((ConductorTrialPrimeTape.budget w q+1)+(if b then 2 else 4)) := by
  have qbig := ConductorFixedScan.gate_odd d hr q hg
  obtain ⟨b,qp,qr,l,r,B,H⟩ := reference_reply g p raw external w q tail wQ qbig
  have E : b=primeFlag q := Bool.eq_iff_iff.mpr (B.trans (reference_primeFlag q qbig).symm)
  exact ⟨qp,qr,l,r,E ▸ H⟩

/-- Explicit width-only ceiling. This is a deliberately slow reference
path: the number of rounds is bounded by 2^w-2, not by a polynomial in w. -/
theorem width_ceiling (w q : Nat) (fit : q<2^w) :
    ConductorTrialPrimeTape.budget w q+5 ≤ (2^w-2)*ConductorTrialPrimeTape.roundBudget w+5 := by
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 5

end PrimeFieldFactorization.ConductorTrialPrimeReply
