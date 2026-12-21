import FactorizationAlgebra.ConductorCyclotomicNonpower

open PrimeFieldFactorization
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations ConductorFinalSeparator
  ConductorAffineOffsets QuadraticConductorBatch

namespace ConductorCyclotomicNonpowerReplay

local instance : Fact (Nat.Prime 59) := ⟨by decide⟩

-- Kernel checks of the actual base and larger cyclotomic fields.
example (ζ : RawCM 59) : ¬ IsPrimitiveRoot ζ 3 :=
  ConductorCyclotomicNonpower.rawCM_no_primitive (by decide) (by decide) (by decide) ζ

example :
    ∃ τ : CyclotomicField 9 (RawCM 59), IsPrimitiveRoot τ 9 ∧ IsPrimitiveRoot (τ ^ 3) 3 ∧
      IntermediateField.adjoin (RawCM 59) {τ} = ⊤ :=
  ConductorCyclotomicNonpower.primitive_cyclotomic_line (a := 59) 3 (by decide)

-- Concrete executable selection of the exact two packets of the audited endpoints.
-- No computation of an algebraic root, or assertion of a general witness prime.
set_option maxHeartbeats 0 in
#eval show IO Unit from do
  let some 2 := chooseRoot 59 17 | throw (IO.userError "inaccurate input root")
  let some (f,[(w,1)]) := admissibleBeta 59 17 2 3
    | throw (IO.userError "missing actual affine base")
  let some (st,es) := basisPackets 59 3 | throw (IO.userError "missing actual class basis")
  unless st.basis.length == 1 && es.map Entry.generator == [(-3,-1)] && w == (-2,1) do
    throw (IO.userError "wrong authenticated rows")
  let d : ConductorScan.Data := ⟨3,17,59,[79]⟩
  let dp := protectedData 59 139 (actualWords w es) d
  let some v := nextVector es.length (initial 3 es.length)
    | throw (IO.userError "missing reached homogeneous direction")
  let homogeneous := packet es v
  let some s := calibrate 59 dp es 139 | throw (IO.userError "protected calibration failed")
  let some sol := solvePrepared 59 3 es s f w | throw (IO.userError "protected solve failed")
  let seen := s.rows.map Selected.prime
  unless v == [1] && homogeneous == [((-3,-1),1)] &&
      seen == [139] && sol.coordinates == [1] && sol.fixed == [((-2,1),1),((-3,-1),1)] do
    throw (IO.userError "wrong actual selected packets")
  IO.println (homogeneous,seen,sol.fixed)

end ConductorCyclotomicNonpowerReplay
