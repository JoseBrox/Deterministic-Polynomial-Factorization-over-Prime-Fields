import FactorizationAlgebra.ConductorAffineRadicand

open PrimeFieldFactorization
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations ConductorFinalSeparator
  ConductorAffineOffsets QuadraticConductorBatch

-- These are the hard-index arithmetic equalities, not a dispatch or cost claim.
example : 17 % 3 = 2 ∧ 9 ∣ 17^2 - 1 ∧ ¬ 27 ∣ 17^2 - 1 := by decide

set_option maxHeartbeats 0 in
#eval show IO Unit from do
  let some 2 := chooseRoot 59 17 | throw (IO.userError "wrong authenticated input root")
  let some (f,[(w,1)]) := admissibleBeta 59 17 2 3
    | throw (IO.userError "missing literal affine base packet")
  let some (_,es) := basisPackets 59 3 | throw (IO.userError "missing actual basis packet")
  let raw := actualWords w es
  unless f.A == 1 && (es.map fun e => e.form.A) == [3] &&
      (raw.map (normZ (wT 59) (wN 59))) == [17,27] do
    throw (IO.userError "wrong affine base or independent basis norms")
  let d : ConductorScan.Data := ⟨3,17,59,[79]⟩
  let dp := protectedData 59 139 raw d
  let some s := calibrate 59 dp es 139 | throw (IO.userError "calibration did not complete")
  let seen := s.rows.map Selected.prime
  unless seen == [139] do throw (IO.userError "wrong actual recorded conductors")
  let some sol := solvePrepared 59 3 es s f w | throw (IO.userError "affine solve failed")
  unless (sol.coordinates == [1] || sol.coordinates == [2]) &&
      sol.fixed == (w,1)::packet es sol.coordinates do
    throw (IO.userError "missing nonzero correction on the same literal fixed packet")
  let some old := finalAt 59 3 139 sol.fixed | throw (IO.userError "old site missing")
  let some fresh := finalSeparator 59 dp s sol.fixed 7 | throw (IO.userError "no new separator")
  unless old.symbol == 1 && fresh.prime == 7 && fresh.root == 3 && fresh.symbol == 4 do
    throw (IO.userError "wrong old vanishing or new nontrivial symbol")
  IO.println (w,es.map Entry.generator,seen,sol.coordinates,old.symbol,fresh.prime,fresh.root,fresh.symbol)
