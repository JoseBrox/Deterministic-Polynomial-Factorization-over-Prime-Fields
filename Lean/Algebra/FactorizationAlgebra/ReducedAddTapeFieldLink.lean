import PrimeFieldFactorization.ClosedScalarIO
import PrimeFieldFactorization.ClosedMultiplierLoop
import PrimeFieldFactorization.MountedMultiplierBit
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

/-- Arithmetic state update implemented by one mounted block; the next power
is a separate modular doubling, not performed by this block. -/
theorem mountedMultiplierStep {p : Nat} [Fact p.Prime] (a pow : ZMod p)
    (b : Bool) (pre seen tail : List Bool) :
    let n := modulusWidth p
    let r := execute bitTick (5*n+6) (bitInput n a.val pow.val p pre seen (b::tail))
    ((represented id r.2 : Nat) : ZMod p) = a + (bitN b : ZMod p)*pow ∧
      r.1.reader.past = b::seen ∧ r.1.reader.rest = tail := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have B := paid_multiplierBit (modulusWidth p) a.val pow.val p pre seen b tail
    (modulusWidth_fits p) (ZMod.val_lt a) (ZMod.val_lt pow)
  refine ⟨?_, B.2.2.1, B.2.2.2.1⟩
  rw [B.2.2.2.2.2.2.2.2.2.2]
  simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]

/-- Pure loop relation for the mounted incidence plus external doubled
power/layout. Does not compile successive operand packets onto the tapes. -/
def multiplierFold {R : Type} [Ring R] : List Bool → R → R → R
  | [], acc, _ => acc
  | b::tail, acc, power =>
      multiplierFold tail (acc + (bitN b : R)*power) (power+power)

theorem multiplierFold_exact {R : Type} [CommRing R] (bits : List Bool) (a x : R) :
    multiplierFold bits a x = a + (represented id bits : R)*x := by
  induction bits generalizing a x with
  | nil => simp [multiplierFold,represented]
  | cons b tail ih =>
    rw [multiplierFold,ih]
    simp only [represented,id_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    ring

theorem multiplierFold_sMul {p : Nat} [Fact p.Prime] (bits : List Bool) (x : ZMod p) :
    multiplierFold bits 0 x = (sMul x (represented id bits : ZMod p)).value := by
  rw [multiplierFold_exact,sMul]
  simp [mul_comm]

theorem residueFold_cast (p : Nat) (bits : List Bool) (a x : Nat) :
    (residueFold p bits a x : ZMod p) = multiplierFold bits (a : ZMod p) (x : ZMod p) := by
  induction bits generalizing a x with
  | nil => rfl
  | cons b tail ih =>
    rw [residueFold,multiplierFold,ih]
    simp only [ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul]

/-- Native scalar multiplication with initial words mounted and output
left at the final selected accumulator head. No host start/end I/O charged. -/
theorem closed_sMul {p : Nat} [Fact p.Prime] (x y : ZMod p) (q : TapeRoles)
    (pa py po pm seen : List Bool) :
    let n := modulusWidth p
    let bits := canonicalBits n y.val
    let s := cycleFrameAt q n 0 x.val p pa py po pm seen bits
    ∃ (k : Nat) (r : CycleFrame) (out : List Bool),
      k ≤ (12*n+20)*n+1 ∧ execute multiplierTick k (.boundary s) = (.halted r,out) ∧
        ((represented id (selectRoles r.roles r.tapes).t0.rest : Nat) : ZMod p) = (sMul x y).value ∧
        r.multiplier.rest = [] ∧ prefixFootprint r = pa.length+py.length+po.length+2*n*n := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let n := modulusWidth p
  let bits := canonicalBits n y.val
  have hp : p < 2^n := modulusWidth_fits p
  have ha : 0 < p := (Fact.out : p.Prime).pos
  have hx : x.val < p := ZMod.val_lt x
  have bl : bits.length = n := (List.length_map _).trans (encode_length _ _ _ _)
  have byv : represented id bits = y.val := by
    change represented id ((encode n y.val 0 0).map Digit.x) = _
    rw [represented_map]
    exact (encode_read n y.val 0 0 (Nat.lt_trans (ZMod.val_lt y) hp)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  obtain ⟨k,r,out,hk,E,V,T,_,F⟩ := closedMultiplierValue q n 0 x.val p pa py po pm seen bits hp ha hx
  have M : ((represented id (selectRoles r.roles r.tapes).t0.rest : Nat) : ZMod p) = (sMul x y).value := by
    rw [V,residueFold_cast,Nat.cast_zero,ZMod.natCast_zmod_val,multiplierFold_sMul,byv,ZMod.natCast_zmod_val]
  rw [bl] at hk F
  exact ⟨k,r,out,hk,E,M,T,F⟩

/-- Canonical x,y,p words already physically mounted; the actual IO trace
builds the zero accumulator and leaves the native result at the fixed return
append head, with an old prefix preserved. -/
theorem scalarIOSMul {p : Nat} [Fact p.Prime] (x y : ZMod p)
    (pa py po pm seen out : List Bool) :
    let n := modulusWidth p
    ∃ (k : Nat) (r : CycleFrame) (bits written : List Bool),
      k ≤ (12*n+20)*n+3*n+9 ∧
      execute scalarIOTick k (scalarIOInput n x.val y.val p pa py po pm seen out) =
        (.finished r (bits.reverse++out),written) ∧ bits.length = n ∧
        ((represented id bits : Nat) : ZMod p) = (sMul x y).value := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let n := modulusWidth p
  let yb := canonicalBits n y.val
  have hp : p < 2^n := modulusWidth_fits p
  have hx : x.val < p := ZMod.val_lt x
  have hy : y.val < p := ZMod.val_lt y
  have vy : represented id yb = y.val := by
    change represented id ((encode n y.val 0 0).map Digit.x) = _
    rw [represented_map]
    exact (encode_read n y.val 0 0 (Nat.lt_trans hy hp)
      (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  obtain ⟨k,hk,w,E,L,V⟩ := scalarIORun n x.val y.val p pa py po pm seen out hp hx hy
  refine ⟨k,_,_,w,hk,E,L,?_⟩
  rw [V,residueFold_cast,Nat.cast_zero,ZMod.natCast_zmod_val,multiplierFold_sMul,vy,ZMod.natCast_zmod_val]

end PrimeFieldTapeLedger.ReducedAddTape
