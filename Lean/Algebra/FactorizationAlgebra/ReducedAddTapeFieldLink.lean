import PrimeFieldFactorization.ReducedAddTape
import FactorizationAlgebra.ArrayFaddeevCost

namespace PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization.ArrayLeverrier

/-- Exact value projection of the native scalar addition actually issued
by ArrayLeverrier.sumExec / denseMul. This joins semantics, not two package
builds or all consecutive calls of that higher-level loop. -/
theorem paid_sAdd {p : Nat} [Fact p.Prime] (x y : Rated (ZMod p)) (out : List Bool) :
    let n := modulusWidth p
    ∃ (z : Mounted) (bits : List Bool),
      execute mountedTick (5*n+5) (mountedInitial n x.value.val y.value.val p out) = (z,bits) ∧
      ChargedSegment mountedTick (mountedInitial n x.value.val y.value.val p out) z bits (5*n+5) ∧
      z.work.mode = .halt ∧ z.work.outPast = bits.reverse ++ out ∧
      bits.length = n ∧ represented id bits = (sAdd x y).value.val := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let n := modulusWidth p
  obtain ⟨z,bits,E,C,H,W,_,_,_,L,V⟩ :=
    paid_mounted_add n x.value.val y.value.val p (modulusWidth_fits p)
      (ZMod.val_lt x.value) (ZMod.val_lt y.value) out
  exact ⟨z,bits,E,C,H,W,L,by rw [V,sAdd,ZMod.val_add]⟩

end PrimeFieldTapeLedger.ReducedAddTape
