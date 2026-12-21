import FactorizationAlgebra.ConductorCompactSupport

open PrimeFieldFactorization
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorSplitSite ConductorTorsionBasis ConductorTorsionPackets
  ConductorBetaFirst ConductorCompactSupport ConductorWitnessTransfer QuadraticConductorBatch

private def site₂ : Site 2 (wT 23) (wN 23) :=
  orientedSite (by decide : rootFlag 23 2 0 = true)
private def site₃ : Site 3 (wT 23) (wN 23) :=
  orientedSite (by decide : rootFlag 23 3 0 = true)
private def site₅₉ : Site 59 (wT 23) (wN 23) :=
  orientedSite (by decide : rootFlag 23 59 27 = true)

set_option maxHeartbeats 0 in
#eval show IO Unit from do
  let some 27 := chooseRoot 23 59 | throw (IO.userError "wrong authenticated input root")
  let some (f,[(w,1)]) := admissibleBeta 23 59 27 3
    | throw (IO.userError "missing literal affine packet")
  let some (st,es) := basisPackets 23 3 | throw (IO.userError "missing independent basis packet")
  let ws := actualWords w es
  let norms := ws.map (normZ (wT 23) (wN 23))
  let excluded := normExclusions 23 59 ws
  let M := compactProduct f es
  unless st.basis.length == 1 && es.length == 1 && M == 2 && f.A == 1 do
    throw (IO.userError "wrong nontrivial independent basis or compact product")
  unless excluded.contains 2 && excluded.contains 59 && !excluded.contains 3 do
    throw (IO.userError "wrong compact-prime, input-prime, or off-support fixture")
  IO.println (f.A, es.map (fun e => e.form.A), norms, excluded, M)

-- The three fixture candidate sites are validated by the original simple-root
-- checker; one is supported by M, one by p, and one is off both supports.
example : site₂.left = 0 ∧ site₃.left = 0 ∧ site₅₉.left = 27 := by decide
