import FactorizationAlgebra.PublicPowerWrittenResume
import FactorizationAlgebra.PublicHigherNormalizeRows

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicPowerRawReturn

open PrimeFieldFactorization
open PublicNonmonicLinearOutput (parked restore)

inductive State where
  | overwrite (fixed : PublicNonmonicPowerIngress.Preserved)
      (issued : CycleFrame) (spent base exponent : WordHead) (doBase : Bool)
      (window : RadixWindow)
  | publicPower (publicState : PublicNonmonicPowerIngress.State)

/-- Re-enter the actual public controller only after the raw writeback
has rewound and the same issued right reader has no occupied cells
left. This entry does not compute or authenticate the supplied residue. -/
def tick : State → State × List Bool
  | q@(.overwrite fixed issued spent base exponent doBase window) =>
    match window.phase with
    | .ready =>
      match spent.rest with
      | [] =>
        let ret := restore {parked issued with multiplier := spent} window.chunk issued.left
        (.publicPower (.powering fixed (.multiply (.boundary ret) doBase base exponent)),[])
      | _::_ => (q,[])
    | _ =>
      let z := PublicHigherNormalizeRows.rawOverwriteTick window
      (.overwrite fixed issued spent base exponent doBase z.1,z.2)
  | .publicPower s =>
    let z := PublicNonmonicPowerIngress.tick s
    (.publicPower z.1,z.2)

end PrimeFieldTapeLedger.ReducedAddTape.PublicPowerRawReturn
