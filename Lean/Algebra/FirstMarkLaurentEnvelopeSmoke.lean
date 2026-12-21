module

import FactorizationAlgebra.RetainedFirstMarkLaurentEnvelope
public meta import FactorizationAlgebra.RetainedFirstMarkLaurentEnvelope
public meta import Mathlib.Algebra.Field.ZMod
public meta import Mathlib.Data.ZMod.Defs

open PrimeFieldFactorization.RiemannRoch

namespace RetainedFirstMarkLaurentEnvelopeRuntime

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private abbrev K := ZMod 7

private def actual (zeta : K) : Bool :=
  let slots := (List.finRange 3).map fun b =>
    (List.finRange 3).map (firstMarkLaurentSlots 1 b)
  let N := retainedDenseDegree (fun i : Fin 4 => if i.val = 0 then (-1 : K) else
    if i.val = 3 then 1 else 0)
  let tSlots := (slots.map List.sum).sum
  let ySlots := ((List.finRange 3).map (fun i => 3-i.val)).sum*N
  let matrixSide := tSlots+ySlots+1+3*3*N+2*3+1
  slots == [[3,2,1],[2,2,2],[2,2,2]] && tSlots == 18 && matrixSide == 71 &&
    firstMarkPhaseCoeff (n := 2) zeta 1 1 2 == -1 &&
    firstMarkPhaseCoeff (n := 2) zeta 1 2 2 == 1

def exercise (zeta : K) : IO Unit := do
  unless actual zeta do throw (IO.userError "wrong native F7 first-edge widths or index cardinalities")
  IO.println "NATIVE-LAURENT-ENVELOPE-RUNTIME-COMPLETE"

end RetainedFirstMarkLaurentEnvelopeRuntime

public def main (args : List String) : IO Unit :=
  RetainedFirstMarkLaurentEnvelopeRuntime.exercise (if args.isEmpty then 2 else 4)
