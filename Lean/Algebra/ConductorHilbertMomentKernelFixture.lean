import FactorizationAlgebra.ConductorHilbertMoment

namespace HilbertMomentKernelFixture
open PrimeFieldFactorization
open PrimeFieldFactorization.CyclotomicReferenceInput
open PrimeFieldFactorization.ConductorPrimaryFinish
open PrimeFieldFactorization.ConductorPrimaryProduct
open PrimeFieldFactorization.ConductorHilbertMoment

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Arithmetic fixture (not a higher-valuation route): in F4 the
original mark X satisfies X²+X+1=0. -/
def packet : Packet 2 := ⟨2,#v[1,1],#v[0,1],1,1,.valuationOne⟩

/-- A literal cubic from F2 for the represented Hilbert arithmetic. -/
def tail : Fin 3 → ZMod 2 := ![1,1,0]

theorem literal_eigenword :
    (toHilbertRows packet (moment packet tail 3 false 1)).toList.map
      (fun row => row.toList.map ZMod.val) = [[0,0],[1,1],[1,0]] := by
  decide +kernel

theorem computed_anchor :
    (attempt packet tail 3 false 1).map (fun row => row.toList.map ZMod.val) =
      some [0,1] := by
  decide +kernel

theorem zero_moment_rejected : (attempt packet tail 3 false 0).isNone = true := by
  decide +kernel

#check literal_eigenword
#check computed_anchor
#check zero_moment_rejected

end HilbertMomentKernelFixture
