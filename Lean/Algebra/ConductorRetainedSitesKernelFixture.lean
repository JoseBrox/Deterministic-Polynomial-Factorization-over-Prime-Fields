import FactorizationAlgebra.ConductorRetainedSites

open PrimeFieldFactorization ConductorRetainedSites ConductorFixedAssembly
  ConductorHilbertCaller ConductorFinalSeparator ConductorInputSite

namespace ConductorRetainedSitesKernelFixture

set_option maxHeartbeats 0

/-- Only this example is the actual first shared rational hit. -/
theorem first_shared :
    sharedSite 17 59 = some ⟨13,2⟩ ∧ pair 13 17 2 = ⟨17,2,15⟩ := by
  decide +kernel

/-- A distinct eligible candidate, not the output of the shared first-hit scan. -/
theorem eligible_candidate :
    (SharedCMWitness.probe ConductorFixedScan.primeFlag 17 (SharedCMWitness.target 17) 59).1 =
      true ∧ chooseRoot 59 17 = some 2 ∧ pair 59 17 2 = ⟨17,2,16⟩ := by
  decide +kernel

def fixed : Fixed := [((-2,1),1),((3,1),1)]

theorem old_pair :
    checkedReduction 59 139 46 fixed = some ⟨⟨139,46,94⟩,(71,28),(77,65)⟩ := by
  decide +kernel

theorem new_pair :
    checkedReduction 59 7 3 fixed = some ⟨⟨7,3,5⟩,(6,3),(2,4)⟩ := by
  decide +kernel

theorem reversed_pair :
    checkedReduction 59 7 5 fixed = some ⟨⟨7,5,3⟩,(3,6),(4,2)⟩ := by
  decide +kernel

theorem reject_input_support :
    checkedReduction 59 17 2 fixed = none := by
  decide +kernel

theorem reject_wrong_root :
    checkedReduction 59 7 2 fixed = none := by
  decide +kernel

#check first_shared
#check eligible_candidate
#check old_pair
#check new_pair
#check reversed_pair
#check reject_input_support
#check reject_wrong_root

end ConductorRetainedSitesKernelFixture
