import PrimeFieldFactorization.ClocklessAddChain
import PrimeFieldFactorization.ClosedAddChain
import PrimeFieldFactorization.ReducedAddRemount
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

/-- The arithmetic values of two local scheduled runs;
this does not charge a compiled controller's role switch or setup. -/
theorem two_sAdd {p : Nat} [Fact p.Prime] (x y z : Rated (ZMod p))
    (pad : Bool) (pref finalOut : List Bool) :
    let n := modulusWidth p
    let r := twoMounted n x.value.val y.value.val z.value.val p pad pref finalOut
    represented id r.2.2.2.1 = (sAdd x y).value.val ∧
    represented id r.2.2.2.2 = (sAdd (sAdd x y) z).value.val := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have E := twoMounted_exact (modulusWidth p) x.value.val y.value.val z.value.val p
    (modulusWidth_fits p) (ZMod.val_lt x.value) (ZMod.val_lt y.value) (ZMod.val_lt z.value)
    pad pref finalOut
  exact ⟨E.2.2.2.2.2.2.2.1.trans (by rw [sAdd,ZMod.val_add]),
    E.2.2.2.2.2.2.2.2.trans (by simp only [sAdd,ZMod.val_add])⟩

/-- The arithmetic values for the single controller with fixed mounted layout.
The initial word, marker, and schedule assembly are not part of this trace. -/
theorem closed_sAdd {p : Nat} [Fact p.Prime] (x y z : Rated (ZMod p))
    (pad : Bool) (pre post : List Bool) :
    let n := modulusWidth p
    let out := execute chainTick (11*n+15)
      (machineInput n x.value.val y.value.val z.value.val p pad pre post)
    represented id (out.2.take n) = (sAdd x y).value.val ∧
    represented id (out.2.drop n) = (sAdd (sAdd x y) z).value.val := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have E := machine_out (modulusWidth p) x.value.val y.value.val z.value.val p pad pre post
    (modulusWidth_fits p) (ZMod.val_lt x.value) (ZMod.val_lt y.value) (ZMod.val_lt z.value)
  exact ⟨E.2.2.2.1.trans (by rw [sAdd,ZMod.val_add]),
    E.2.2.2.2.1.trans (by simp only [sAdd,ZMod.val_add])⟩

/-- Two consecutive native scalar sums, with the direct remount and all
three role changes charged by the delimiter-driven fixed-head trace.
Initial input, guard and work delimiters still require the mounted layout. -/
theorem local_sAdd {p : Nat} [Fact p.Prime] (x y z : Rated (ZMod p))
    (pad : Bool) (pre post : List Bool) :
    let n := modulusWidth p
    let out := execute localTick (11*n+15)
      (localInput n x.value.val y.value.val z.value.val p pad pre post)
    represented id (out.2.take n) = (sAdd x y).value.val ∧
    represented id (out.2.drop n) = (sAdd (sAdd x y) z).value.val := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have E := localMachine_exact (modulusWidth p) x.value.val y.value.val z.value.val p pad pre post
    (modulusWidth_fits p) (ZMod.val_lt x.value) (ZMod.val_lt y.value) (ZMod.val_lt z.value)
  exact ⟨E.2.2.2.1.trans (by rw [sAdd,ZMod.val_add]),
    E.2.2.2.2.1.trans (by simp only [sAdd,ZMod.val_add])⟩

end PrimeFieldTapeLedger.ReducedAddTape
