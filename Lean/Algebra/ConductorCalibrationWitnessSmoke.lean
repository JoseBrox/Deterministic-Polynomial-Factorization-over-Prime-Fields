import FactorizationAlgebra.ConductorCalibrationWitness

open PrimeFieldFactorization
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorObservations ConductorCompactSupport
  ConductorCalibrationWitness QuadraticConductorBatch

set_option maxHeartbeats 0 in
#eval show IO Unit from do
  let some 27 := chooseRoot 23 59 | throw (IO.userError "wrong authenticated input root")
  let some (f,[(w,1)]) := admissibleBeta 23 59 27 3
    | throw (IO.userError "missing literal affine packet")
  let some (_,es) := basisPackets 23 3 | throw (IO.userError "missing independent basis packet")
  let ws := actualWords w es
  let B := 31
  let d : ConductorScan.Data := ⟨3,59,23,[13]⟩
  let d0 : ConductorScan.Data := ⟨3,59,23,[]⟩
  let dp := protectedData 23 B ws d
  let dp0 := protectedData 23 B ws d0
  let start := initial d.r es.length
  let some [1] := nextVector es.length start | throw (IO.userError "wrong actual next vector")
  let lit := packet es [1]
  unless lit.map Prod.snd == [1] && lit.map (normZ (wT 23) (wN 23) ∘ Prod.fst) == [8] do
    throw (IO.userError "wrong literal candidate packet")
  let (q0,steps0) := ConductorFixedScan.search (nextData dp0 start) (wT 23) (wN 23) lit B
  let (q,steps) := ConductorFixedScan.search (nextData dp start) (wT 23) (wN 23) lit B
  unless (q0,steps0) == (some 13,12) && (q,steps) == (some 31,30) do
    throw (IO.userError "wrong first eligible primes with and without caller avoidance")
  let some next := advance 23 dp es B start | throw (IO.userError "missing actual advance")
  let seen := next.rows.map Selected.prime
  let M := mixedProduct f es next
  unless seen == [31] && (nextVector es.length next).isNone &&
      mixedProduct f es start == 2 && M == 62 && (nextData dp next).avoid == [31,2,4,8,13] do
    throw (IO.userError "wrong actual past leaves, mixed support, or terminal state")
  unless M % 2 == 0 && M % 31 == 0 && !(M % 13 == 0) && !(M % 59 == 0) do
    throw (IO.userError "wrong owned vs separate prime exclusions")
  IO.println (q0,steps0,q,steps,seen,M,(nextData dp next).avoid)
