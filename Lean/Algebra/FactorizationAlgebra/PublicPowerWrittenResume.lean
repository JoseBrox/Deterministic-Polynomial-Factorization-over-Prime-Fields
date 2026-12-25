import FactorizationAlgebra.PublicNonmonicLinearOutput

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicPowerWrittenResume

open PrimeFieldFactorization
open PublicNonmonicLinearOutput (parked restore)
open PublicNonmonicPowerIngress (Preserved)
open ResultReissue (PowerState)

/-- Keep the occupied written destination, but return the actual consumed
right reader. The controller's blank check concerns only that reader. -/
theorem resume_written_power (r : CycleFrame) (acc spent base e : WordHead)
    (doBase : Bool) (hspent : spent.rest = []) :
    let ret := restore {parked r with multiplier := spent} acc r.left
    execute ResultReissue.powerTick 2
        (.multiply (.boundary ret) doBase base e) =
      ((if doBase then .prepare (ResultReissue.begin .fixed ret base) false e
        else .scan ret base e), []) := by
  dsimp only
  have hempty :
      (restore {parked r with multiplier := spent} acc r.left).multiplier.rest = [] :=
    hspent
  cases doBase <;>
    simp [execute, ResultReissue.powerTick, multiplierTick, hempty]

/-- The public controller's two continuation rows preserve its parked
state. The loan, reduction, and writeback precede these two rows. -/
theorem resume_written_public (fixed : Preserved) (r : CycleFrame)
    (acc spent base e : WordHead) (doBase : Bool) (hspent : spent.rest = []) :
    let ret := restore {parked r with multiplier := spent} acc r.left
    execute PublicNonmonicPowerIngress.tick 2
        (.powering fixed (.multiply (.boundary ret) doBase base e)) =
      (.powering fixed
        (if doBase then .prepare (ResultReissue.begin .fixed ret base) false e
          else .scan ret base e), []) := by
  dsimp only
  rw [PublicNonmonicPowerIngress.powerLift, resume_written_power r acc spent base e doBase hspent]

end PrimeFieldTapeLedger.ReducedAddTape.PublicPowerWrittenResume
