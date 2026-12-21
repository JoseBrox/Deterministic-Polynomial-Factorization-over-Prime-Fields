import FactorizationAlgebra.ConductorHomogeneousNonpower

open PrimeFieldFactorization
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations ConductorFinalSeparator
  ConductorAffineOffsets QuadraticConductorBatch

set_option maxHeartbeats 0 in
#eval show IO Unit from do
  let some 2 := chooseRoot 59 17 | throw (IO.userError "wrong authenticated input root")
  let some (_,[(w,1)]) := admissibleBeta 59 17 2 3
    | throw (IO.userError "missing literal affine base packet")
  let some (st,es) := basisPackets 59 3 | throw (IO.userError "missing actual basis packet")
  unless st.basis.length == 1 && st.table.length == 3 && es.map Entry.generator == [(-3,-1)] do
    throw (IO.userError "wrong certified basis or its complete class table")
  let d : ConductorScan.Data := ⟨3,17,59,[79]⟩
  let dp := protectedData 59 139 (actualWords w es) d
  let s := initial 3 es.length
  let some v := nextVector es.length s | throw (IO.userError "missing actual selected direction")
  let xs := packet es v
  unless v == [1] && xs == [((-3,-1),1)] do
    throw (IO.userError "wrong returned nonzero coordinate or its literal packet")
  let some after := advance 59 dp es 139 s | throw (IO.userError "actual calibration did not advance")
  let observed := after.rows.map Selected.prime
  let some hit := finalAt 59 3 139 xs | throw (IO.userError "missing actual oriented selected prime")
  unless observed == [139] && hit.root == 46 && hit.symbol == 42 &&
      (nextVector es.length after).isNone do
    throw (IO.userError "wrong observed nontrivial symbol or terminal state")
  IO.println (st.basis.length,st.table.length,v,xs,observed,hit.root,hit.symbol)
