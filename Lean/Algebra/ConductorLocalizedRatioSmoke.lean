import FactorizationAlgebra.ConductorLocalizedRatio

open PrimeFieldFactorization
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations ConductorFinalSeparator
  ConductorAffineOffsets ConductorFixedAssembly QuadraticConductorBatch

local instance : Fact (Nat.Prime 139) := ⟨by decide⟩
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

set_option maxHeartbeats 0 in
#eval show IO Unit from do
  let some 2 := chooseRoot 59 17 | throw (IO.userError "wrong authenticated input root")
  let some (f,[(w,1)]) := admissibleBeta 59 17 2 3
    | throw (IO.userError "missing literal affine base")
  let some (_,es) := basisPackets 59 3 | throw (IO.userError "missing actual basis packet")
  let d : ConductorScan.Data := ⟨3,17,59,[79]⟩
  let dp := protectedData 59 139 (actualWords w es) d
  let init := initial 3 es.length
  let some [1] := nextVector es.length init | throw (IO.userError "missing nonzero direction")
  let xs := packet es [1]
  let some s := calibrate 59 dp es 139 | throw (IO.userError "actual calibration failed")
  unless s.rows.map Selected.prime == [139] do throw (IO.userError "wrong selected conductor")
  let oldLeft := evalFixed 139 (wT 59) 46 xs
  let oldRight := evalFixed 139 (wT 59) 94 xs
  unless rootFlag 59 139 46 && rootFlag 59 139 94 && wordSupportFlag 59 xs 139 &&
      (oldLeft / oldRight).val == 22 && (oldRight / oldLeft).val == 19 &&
      ((oldLeft / oldRight)^46).val == 42 do
    throw (IO.userError "nontrivial ratio or opposite orientation mismatch")
  let some sol := solvePrepared 59 3 es s f w | throw (IO.userError "missing actual affine solution")
  let some fresh := finalSeparator 59 dp s sol.fixed 7 | throw (IO.userError "missing fresh separator")
  let finalLeft := evalFixed 7 (wT 59) 3 sol.fixed
  let finalRight := evalFixed 7 (wT 59) 5 sol.fixed
  unless fresh.prime == 7 && fresh.root == 3 && wordSupportFlag 59 sol.fixed 7 &&
      (finalLeft/finalRight).val == 2 && fresh.symbol == 4 do
    throw (IO.userError "wrong same-site affine ratio")
  let isSupported := wordSupportFlag 59 sol.fixed 17
  let inputLeft := evalFixed 17 (wT 59) 2 sol.fixed
  let inputRight := evalFixed 17 (wT 59) 16 sol.fixed
  unless !isSupported && inputLeft.val == 0 && inputRight.val != 0 do
    throw (IO.userError "unsupported input prime was not rejected by the literal guard")
  IO.println ((oldLeft / oldRight).val,(oldRight / oldLeft).val,
    ((oldLeft / oldRight)^46).val,fresh.prime,(finalLeft/finalRight).val,fresh.symbol,
    isSupported,inputLeft.val,inputRight.val)
