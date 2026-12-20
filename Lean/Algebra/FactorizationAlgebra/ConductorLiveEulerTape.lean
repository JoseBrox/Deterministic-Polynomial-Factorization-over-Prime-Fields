import FactorizationAlgebra.ConductorEulerTape
import PrimeFieldFactorization.ConductorEulerExponent

namespace PrimeFieldFactorization.ConductorEulerTape
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ResultReissue (powerBudget)
open PrimeFieldTapeLedger.ReducedAddTape.EulerExponent (control cost)

/-- Continuous implementation of the actual split callback from the
original mounted D and q words. Neither the negative residue nor the
MSB exponent is an initial tape. This theorem leaves caller mounting
and the earlier primality certification outside its scope. -/
theorem liveConductorEulerSplit (role : TapeRoles) (n w q D : Nat) (tail : List Cell)
    (pa py po pm seen bp ep : List Bool)
    (hq : q < 2^n) (qbig : 2<q) (odd : q%2=1) (hD : D < 2^w) (hNZ : D%q ≠ 0) :
    let e := (canonicalBits n (q/2)).reverse
    let u := EulerInit.ports role pa py po pm seen bp ep []
    let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
    let ok := ConductorFixedScan.splitFlag D q
    ∃ (rows : List Digit) (r : CycleFrame) (out : List Bool),
      ChargedSegment control (.old (.reduction (ConductorRemainderTape.start n w D q tail) u))
        (.running (.done ok r base ⟨e.reverse++ep,[]⟩) [.start] (rows.map .raw++ .stop::tail))
        (out++[ok]) (((ConductorRemainderTape.cost n w+1)+(EulerInit.remountCost n+1))+
          (1+(cost n+1))+(powerBudget n e+(n+2))) := by
  simpa only [splitFlag_eq D q qbig odd hNZ] using
    PrimeFieldTapeLedger.ReducedAddTape.EulerExponent.live_euler role n w q D tail
      pa py po pm seen bp ep hq qbig odd hD hNZ

end PrimeFieldFactorization.ConductorEulerTape
