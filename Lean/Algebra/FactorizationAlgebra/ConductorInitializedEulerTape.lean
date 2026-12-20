import FactorizationAlgebra.ConductorEulerTape
import PrimeFieldFactorization.ConductorEulerInit

namespace PrimeFieldFactorization.ConductorEulerTape
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (powerBudget)
open PrimeFieldTapeLedger.ReducedAddTape.EulerInit (control ports remountCost)

/-- The actual public split callback bit. The same transition system
computes D mod q, physically writes the negated base and multiplier
registers, then powers and checks one. The shifted exponent and the
original binary D/q operands must already be mounted. -/
theorem initializedConductorEulerSplit (role : TapeRoles) (n w q D : Nat)
    (tail : List Cell) (pa py po pm seen bp ep : List Bool)
    (hq : q < 2^n) (qbig : 2<q) (odd : q%2=1) (hD : D < 2^w) (hNZ : D%q ≠ 0) :
    let e := (canonicalBits n (q/2)).reverse
    let u := ports role pa py po pm seen bp ep e
    let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
    let ok := ConductorFixedScan.splitFlag D q
    ∃ (rows : List Digit) (r : CycleFrame) (out : List Bool),
      ChargedSegment control (.reduction (ConductorRemainderTape.start n w D q tail) u)
        (.evaluation (.done ok r base ⟨e.reverse++ep,[]⟩) [.start] (rows.map .raw++ .stop::tail))
        (out++[ok]) (((ConductorRemainderTape.cost n w+1)+(remountCost n+1))+
          (powerBudget n e+(n+2))) := by
  simpa only [splitFlag_eq D q qbig odd hNZ] using
    PrimeFieldTapeLedger.ReducedAddTape.EulerInit.initialized_euler role n w q D tail
      pa py po pm seen bp ep hq qbig odd hD hNZ

end PrimeFieldFactorization.ConductorEulerTape
