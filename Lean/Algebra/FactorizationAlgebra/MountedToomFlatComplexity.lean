import FactorizationAlgebra.MountedToomFlatRecursion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Rounding and the fixed evaluation slack consume only the
cutoff offset; the *excess* actually contracts by the full arity. -/
theorem toomFlatExcessContracts {k N w : Nat} (hk : 2 ≤ k)
    (wide : toomRecursiveCutoff k < N) (minimal : k*w < N+k) :
    k*(toomPointWidth w k-toomRecursiveCutoff k) ≤ N-toomRecursiveCutoff k := by
  let s := toomSlack k
  let T := toomRecursiveCutoff k
  let q := toomPointWidth w k
  have E : k*T+1 ≥ T+k+k*s := by
    change k*(2*s+1)+1 ≥ (2*s+1)+k+k*s
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm k 2 s]
    have K := Nat.mul_le_mul_right s hk
    omega
  have V : k*q < N+k+k*s := by
    change k*(w+s) < N+k+k*s
    rw [Nat.mul_add]
    omega
  change k*(q-T) ≤ N-T
  change T < N at wide
  rw [Nat.mul_sub_left_distrib]
  omega

def toomFlatBranch (k : Nat) : Nat := 2*toomPointCount k

/-- The nonrecursive part of the actual flat charged recurrence,
retaining raw setup, all local arithmetic, role movement, readback,
reclaim, and the paid cutoff scan. -/
def toomFlatLocalCost (k w N : Nat) : Nat :=
  2*(mountedToomGlobalNonleafBudget k N w 0+2*toomRecursiveCutoff k+3)

def toomFlatBaseCap (k : Nat) : Nat :=
  let T := toomRecursiveCutoff k
  2*(schoolbookBaseBudget T T+2*T+3)

private theorem flatBranch_ge {k : Nat} (hk : 2 ≤ k) : 2*k ≤ toomFlatBranch k := by
  unfold toomFlatBranch toomPointCount
  omega

theorem toomFlatBudget_nonleaf {k N : Nat} (hk : 2 ≤ k) (wide : toomRecursiveCutoff k < N) :
    let w := toomRecursiveLimbWidth k N
    toomFlatGlobalBudget k N =
      toomFlatBranch k*toomFlatGlobalBudget k (toomPointWidth w k)+toomFlatLocalCost k w N := by
  dsimp only
  rw [toomFlatGlobalBudget]
  rw [dite_eq_left (And.intro hk wide),min_eq_right wide.le]
  simp only [toomFlatBranch,toomFlatLocalCost,mountedToomGlobalNonleafBudget,
    mountedToomGlobalLayerBudget,toomRoleArithmeticSiteBudget]
  ring

private theorem toomFlatBudget_base {k N : Nat} (H : N ≤ toomRecursiveCutoff k) :
    toomFlatGlobalBudget k N ≤ toomFlatBaseCap k := by
  let T := toomRecursiveCutoff k
  rw [toomFlatGlobalBudget]
  have F : ¬ (2 ≤ k ∧ T < N) := fun h => Nat.not_lt_of_ge H h.2
  rw [dite_eq_right F,min_eq_left H]
  have M : (2*(N+N)+2*N+10) ≤ (2*(T+T)+2*T+10) := by omega
  change N ≤ T at H
  have H' : N*(2*(N+N)+2*N+10) ≤ T*(2*(T+T)+2*T+10) := Nat.mul_le_mul H M
  unfold toomFlatBaseCap schoolbookBaseBudget
  change 2*(N*(2*(N+N)+2*N+10)+6*(N+N)+14+2*N+3) ≤
    2*(T*(2*(T+T)+2*T+10)+6*(T+T)+14+2*T+3)
  omega

def toomFlatLinear (k : Nat) : Nat :=
  toomFlatLocalCost k 1 0+toomFlatLocalCost k 0 1+toomFlatLocalCost k 0 0

def toomFlatLevelCharge (k : Nat) : Nat := toomFlatLinear k*(toomRecursiveCutoff k+1)

private theorem toomFlatLocal_affine (k w N : Nat) :
    toomFlatLocalCost k w N+toomFlatLocalCost k 0 0*(w+N) =
      toomFlatLocalCost k 1 0*w+toomFlatLocalCost k 0 1*N+toomFlatLocalCost k 0 0 := by
  simp only [toomFlatLocalCost,mountedToomGlobalNonleafBudget,mountedToomRawBudget,
    mountedToomGlobalLayerBudget,toomRoleArithmeticSiteBudget,toomRolePushBudget,toomRolePopBudget,
    toomGlobalPreparedCap,toomAccumulatorWidth,toomOperandLimbBudget,toomPointWidth]
  ring

private theorem toomFlatLimb_le {k : Nat} (hk : 0 < k) (N : Nat) :
    toomRecursiveLimbWidth k N ≤ N := by
  have H := Nat.mul_le_mul_right N (show 1 ≤ k by omega)
  simp only [Nat.one_mul] at H
  apply Nat.le_of_lt_succ
  unfold toomRecursiveLimbWidth
  apply (Nat.div_lt_iff_lt_mul hk).2
  rw [Nat.succ_mul,Nat.mul_comm N k]
  omega

theorem toomFlatLocal_le (k w N : Nat) (hw : w ≤ N) :
    toomFlatLocalCost k w N ≤ toomFlatLinear k*(N+1) := by
  have E := toomFlatLocal_affine k w N
  have H := Nat.mul_le_mul_left (toomFlatLocalCost k 1 0) hw
  unfold toomFlatLinear
  rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul]
  omega

/-- Exact geometric majorant, proved from the paid flat budget
itself. The extra summand carries the accumulated linear layer
cost, so the estimate does not introduce a logarithmic loss. -/
theorem toomFlatBudget_bucket {k : Nat} (hk : 2 ≤ k) (h N : Nat)
    (fits : N-toomRecursiveCutoff k < k^h) :
    toomFlatGlobalBudget k N+toomFlatLevelCharge k*k^h ≤
      (toomFlatBaseCap k+toomFlatLevelCharge k)*(toomFlatBranch k)^h := by
  let T := toomRecursiveCutoff k
  let b := toomFlatBranch k
  let C := toomFlatBaseCap k
  let L := toomFlatLevelCharge k
  have bk : 2*k ≤ b := flatBranch_ge hk
  have le : k ≤ b := by omega
  change toomFlatGlobalBudget k N+L*k^h ≤ (C+L)*b^h
  change N-T < k^h at fits
  have Base (h N : Nat) (H : N ≤ T) :
      toomFlatGlobalBudget k N+L*k^h ≤ (C+L)*b^h := by
    have BA : toomFlatGlobalBudget k N ≤ C := toomFlatBudget_base H
    have W : 1 ≤ b^h := Nat.one_le_pow _ _ (by omega)
    have X : k^h ≤ b^h := Nat.pow_le_pow_left le _
    rw [Nat.add_mul]
    exact Nat.add_le_add (BA.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left C W))
      (Nat.mul_le_mul_left L X)
  induction h generalizing N with
  | zero =>
    rw [pow_zero] at fits
    exact Base 0 N (by omega)
  | succ h ih =>
    by_cases H : N ≤ T
    · exact Base (h+1) N H
    have ht : T < N := Nat.lt_of_not_ge H
    let w := toomRecursiveLimbWidth k N
    let q := toomPointWidth w k
    have W := toomRecursiveLimbWidth_spec (show 0 < k by omega) N
    have D : k*(q-T) ≤ N-T := toomFlatExcessContracts hk ht W.2
    have D' : q-T < k^h := by
      by_contra! R
      have F := (Nat.mul_le_mul_left k R).trans D
      rw [← pow_succ'] at F
      omega
    have R := ih q D'
    have P : 1 ≤ k^(h+1) := Nat.one_le_pow _ _ (by omega)
    have NP : N+1 ≤ (T+1)*k^(h+1) := by
      have U := Nat.mul_le_mul_left T P
      rw [Nat.mul_one] at U
      rw [Nat.add_mul,Nat.one_mul]
      omega
    have LC : toomFlatLocalCost k w N ≤ L*k^(h+1) := by
      have A := toomFlatLocal_le k w N (toomFlatLimb_le (by omega) N)
      exact A.trans (by dsimp only [L,toomFlatLevelCharge,T]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ NP)
    have Two : 2*(L*k^(h+1)) ≤ b*(L*k^h) := by
      rw [pow_succ]
      calc
        2*(L*(k^h*k)) = (2*k)*(L*k^h) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ bk
    have E : toomFlatGlobalBudget k N =
        b*toomFlatGlobalBudget k q+toomFlatLocalCost k w N := toomFlatBudget_nonleaf hk ht
    calc
      toomFlatGlobalBudget k N+L*k^(h+1) =
          b*toomFlatGlobalBudget k q+toomFlatLocalCost k w N+L*k^(h+1) := by rw [E]
      _ ≤ b*toomFlatGlobalBudget k q+2*(L*k^(h+1)) := by omega
      _ ≤ b*toomFlatGlobalBudget k q+b*(L*k^h) := Nat.add_le_add_left Two _
      _ = b*(toomFlatGlobalBudget k q+L*k^h) := by ring
      _ ≤ b*((C+L)*b^h) := Nat.mul_le_mul_left _ R
      _ = (C+L)*b^(h+1) := by rw [pow_succ]; ring

/-- The actual raw excess chooses the smallest strict power bucket
(with height zero at and below the cutoff). This logarithm is part
of the proof and is not computed by the multiplication machine. -/
def toomFlatBucketHeight (k N : Nat) : Nat :=
  if N ≤ toomRecursiveCutoff k then 0 else Nat.log k (N-toomRecursiveCutoff k)+1

theorem toomFlatBucketHeight_spec {k : Nat} (hk : 2 ≤ k) (N : Nat) :
    N-toomRecursiveCutoff k < k^(toomFlatBucketHeight k N) ∧
    k^(toomFlatBucketHeight k N) ≤ k*max 1 (N-toomRecursiveCutoff k) := by
  by_cases H : N ≤ toomRecursiveCutoff k
  · have F : N-toomRecursiveCutoff k = 0 := Nat.sub_eq_zero_of_le H
    simp only [toomFlatBucketHeight,ite_eq_left H,F,pow_zero,max_eq_left (Nat.zero_le 1),Nat.mul_one]
    omega
  · rw [toomFlatBucketHeight,ite_eq_right H]
    have Z : N-toomRecursiveCutoff k ≠ 0 := by omega
    refine ⟨Nat.lt_pow_succ_log_self (by omega) _,?_⟩
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ ((Nat.pow_log_le_self k Z).trans (le_max_right _ _))

theorem toomFlatBudget_geometric {k : Nat} (hk : 2 ≤ k) (N : Nat) :
    toomFlatGlobalBudget k N ≤
      (toomFlatBaseCap k+toomFlatLevelCharge k)*(toomFlatBranch k)^(toomFlatBucketHeight k N) :=
  (Nat.le_add_right ..).trans (toomFlatBudget_bucket hk _ N (toomFlatBucketHeight_spec hk N).1)

noncomputable def toomFlatExponent (k : Nat) : ℝ :=
  Real.log (toomFlatBranch k : ℝ) / Real.log (k : ℝ)

private theorem flatBranch_pos {k : Nat} (hk : 2 ≤ k) : 1 < toomFlatBranch k := by
  have := flatBranch_ge hk
  omega

theorem toomFlatExponent_pos {k : Nat} (hk : 2 ≤ k) : 0 < toomFlatExponent k := by
  exact div_pos (Real.log_pos (by exact_mod_cast flatBranch_pos hk)) (Real.log_pos (by exact_mod_cast hk))

private theorem toomFlatArity_rpow {k : Nat} (hk : 2 ≤ k) :
    (k : ℝ)^(toomFlatExponent k) = (toomFlatBranch k : ℝ) := by
  have A : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have BP : 0 < (toomFlatBranch k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (flatBranch_pos hk))
  rw [Real.rpow_def_of_pos (by linarith),toomFlatExponent]
  have E : Real.log (k : ℝ)*(Real.log (toomFlatBranch k : ℝ)/Real.log (k : ℝ)) =
      Real.log (toomFlatBranch k : ℝ) := by field_simp [(Real.log_pos A).ne']
  rw [E,Real.exp_log BP]

/-- At fixed arity, the real exponent is the exact logarithm of
this proved recurrence's branching multiplier (including the
simulation's factor two), with no unproved bit-simulation factor. -/
theorem toomFlatBudget_rpow {k : Nat} (hk : 2 ≤ k) (N : Nat) :
    (toomFlatGlobalBudget k N : ℝ) ≤
      ((toomFlatBaseCap k+toomFlatLevelCharge k : ℕ) : ℝ)*(toomFlatBranch k : ℝ)*
        (max 1 (N-toomRecursiveCutoff k) : ℕ)^(toomFlatExponent k) := by
  let h := toomFlatBucketHeight k N
  let e := toomFlatExponent k
  let D := max 1 (N-toomRecursiveCutoff k)
  let C := toomFlatBaseCap k+toomFlatLevelCharge k
  let b := toomFlatBranch k
  have F : (toomFlatGlobalBudget k N : ℝ) ≤ (C : ℝ)*(b : ℝ)^h := by
    exact_mod_cast toomFlatBudget_geometric hk N
  have U : (k : ℝ)^h ≤ (k : ℝ)*(D : ℝ) := by
    exact_mod_cast (toomFlatBucketHeight_spec hk N).2
  have K : 0 ≤ (k : ℝ) := by positivity
  have E : ((k : ℝ)^h)^e = (b : ℝ)^h := by
    rw [← Real.rpow_natCast (k : ℝ) h, ← Real.rpow_mul K, mul_comm (h : ℝ),
      Real.rpow_mul K,toomFlatArity_rpow hk,Real.rpow_natCast]
  have V := Real.rpow_le_rpow (by positivity : 0 ≤ (k : ℝ)^h) U (toomFlatExponent_pos hk).le
  rw [E,Real.mul_rpow K (by positivity),toomFlatArity_rpow hk] at V
  change _ ≤ (C : ℝ)*(b : ℝ)*(D : ℝ)^e
  calc
    (toomFlatGlobalBudget k N : ℝ) ≤ (C : ℝ)*(b : ℝ)^h := F
    _ ≤ (C : ℝ)*((b : ℝ)*(D : ℝ)^e) := mul_le_mul_of_nonneg_left V (by positivity)
    _ = _ := by ring

/-- Choosing dyadic arity makes the conservative factor-two
simulation harmless: its exponent is strictly below `1 + 2/r`. -/
theorem toomFlatDyadicExponent_lt {r : Nat} (hr : 0 < r) :
    toomFlatExponent (2^r) < 1+2/(r : ℝ) := by
  let k := 2^r
  have K : 2 ≤ k := one_lt_pow (by decide : 1 < (2:Nat)) (Nat.ne_of_gt hr)
  have A : 1 < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have RP : 0 < (r : ℝ) := by exact_mod_cast hr
  have BL : toomFlatBranch k < 4*k := by unfold toomFlatBranch toomPointCount; omega
  have BP : 0 < (toomFlatBranch k : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (flatBranch_pos K))
  have LK : Real.log (k : ℝ) = (r : ℝ)*Real.log 2 := by
    dsimp only [k]
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  unfold toomFlatExponent
  change Real.log (toomFlatBranch k : ℝ)/Real.log (k : ℝ) < _
  apply (div_lt_iff₀ (Real.log_pos A)).2
  calc
    Real.log (toomFlatBranch k : ℝ) < Real.log ((4:ℝ)*(k : ℝ)) := Real.log_lt_log BP (by exact_mod_cast BL)
    _ = 2*Real.log 2+Real.log (k : ℝ) := by
      rw [Real.log_mul (by norm_num) (by linarith : (k : ℝ) ≠ 0),
        show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
      norm_num
    _ = (1+2/(r : ℝ))*Real.log (k : ℝ) := by
      rw [LK]
      field_simp [RP.ne']
      ring

/-- The solved near-linear transition bound is on the real uniform
controller, not on a supplied all-input multiplier. The fixed arity
and constant may depend on epsilon. The estimate is for mounted
ticks and assumes no conversion to a sequential bit model. -/
theorem mountedToomFlatNearLinear (B : Type) (bank : B) {ε : ℝ} (he : 0 < ε) :
    ∃ (k : Nat) (hk : 0 < k) (C : ℝ), 2 ≤ k ∧ 0 < C ∧ ∀ N,
      ToomGlobalChildBound (mountedToomFlatGlobal B k hk) bank N (toomFlatGlobalBudget k N) ∧
      (toomFlatGlobalBudget k N : ℝ) ≤ C*((N : ℝ)+1)^(1+ε) := by
  obtain ⟨r,R⟩ := exists_nat_gt (2/ε)
  have RP : 0 < (r : ℝ) := (div_pos (by norm_num) he).trans R
  have rn : 0 < r := by exact_mod_cast RP
  let k := 2^r
  have hk : 2 ≤ k := one_lt_pow (by decide : 1 < (2:Nat)) (Nat.ne_of_gt rn)
  have J : 2/(r : ℝ) < ε := by
    apply (div_lt_iff₀ RP).2
    have U := (div_lt_iff₀ he).1 R
    nlinarith
  have E : toomFlatExponent k ≤ 1+ε := (toomFlatDyadicExponent_lt rn).le.trans (by linarith)
  let A := toomFlatBaseCap k+toomFlatLevelCharge k
  let C : ℝ := (A : ℝ)*(toomFlatBranch k : ℝ)
  have AP : 0 < A := by dsimp [A,toomFlatBaseCap,schoolbookBaseBudget]; omega
  have CP : 0 < C := mul_pos (by exact_mod_cast AP) (by exact_mod_cast (Nat.zero_lt_of_lt (flatBranch_pos hk)))
  refine ⟨k,by omega,C,hk,CP,fun N => ⟨mountedToomFlatGlobalBound B k hk bank N,?_⟩⟩
  let D := max 1 (N-toomRecursiveCutoff k)
  have HD : D ≤ N+1 := max_le (by omega) (by omega)
  have H : (D : ℝ) ≤ (N : ℝ)+1 := by exact_mod_cast HD
  have V : 1 ≤ (N : ℝ)+1 := by
    have Hn : 0 ≤ (N : ℝ) := by positivity
    linarith
  have M : (D : ℝ)^(toomFlatExponent k) ≤ ((N : ℝ)+1)^(1+ε) :=
    (Real.rpow_le_rpow (by positivity) H (toomFlatExponent_pos hk).le).trans
      (Real.rpow_le_rpow_of_exponent_le V E)
  exact (toomFlatBudget_rpow hk N).trans (mul_le_mul_of_nonneg_left M CP.le)

/-- A later lowering may charge an additional logarithm of the
actual tick count. This solves that *inflated ledger*, without
asserting that any particular machine lowering has been compiled. -/
theorem mountedToomFlatNearLinear_log (B : Type) (bank : B) {ε : ℝ} (he : 0 < ε) :
    ∃ (k : Nat) (hk : 0 < k) (C : ℝ), 2 ≤ k ∧ 0 < C ∧ ∀ N,
      ToomGlobalChildBound (mountedToomFlatGlobal B k hk) bank N (toomFlatGlobalBudget k N) ∧
      (toomFlatGlobalBudget k N : ℝ)*(1+Real.log ((toomFlatGlobalBudget k N : ℝ)+1)) ≤
        C*((N : ℝ)+1)^(1+ε) := by
  let δ := ε/2
  have hd : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨k,hk,C,K,CP,U⟩ := mountedToomFlatNearLinear B bank hd
  let D := 1+Real.log (C+1)
  let S := (1+δ)/δ
  have Dpos : 0 < D := by
    have H := Real.log_nonneg (show 1 ≤ C+1 by linarith)
    dsimp only [D]
    linarith
  have SP : 0 < S := by dsimp only [S]; positivity
  refine ⟨k,hk,C*(D+S),K,by positivity,fun N => ⟨(U N).1,?_⟩⟩
  let x : ℝ := (N : ℝ)+1
  let t : ℝ := toomFlatGlobalBudget k N
  have hx : 1 ≤ x := by
    have hn : 0 ≤ (N : ℝ) := by positivity
    dsimp only [x]
    linarith
  have xp : 0 < x := by linarith
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have HB : t ≤ C*x^(1+δ) := (U N).2
  have XY : 1 ≤ x^(1+δ) := Real.one_le_rpow hx (by positivity)
  have V : t+1 ≤ (C+1)*x^(1+δ) := by rw [add_mul,one_mul]; linarith
  have Y : 1 ≤ x^δ := Real.one_le_rpow hx hd.le
  have L := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos xp δ)
  rw [Real.log_rpow xp] at L
  have L' : Real.log x ≤ x^δ/δ := (le_div_iff₀ hd).2 (by linarith)
  have O : 1+Real.log (t+1) ≤ (D+S)*x^δ := calc
    1+Real.log (t+1) ≤ 1+Real.log ((C+1)*x^(1+δ)) :=
      add_le_add (le_refl _) (Real.log_le_log (by linarith) V)
    _ = D+(1+δ)*Real.log x := by
      rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos xp _).ne',Real.log_rpow xp]
      dsimp only [D]
      ring
    _ ≤ D+(1+δ)*(x^δ/δ) :=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left L' (show 0 ≤ 1+δ by positivity))
    _ ≤ (D+S)*x^δ := by
      rw [show (1+δ)*(x^δ/δ)=S*x^δ by unfold S; ring,add_mul]
      have W := mul_le_mul_of_nonneg_left Y Dpos.le
      linarith
  change t*(1+Real.log (t+1)) ≤ C*(D+S)*x^(1+ε)
  have LP : 0 ≤ 1+Real.log (t+1) := by
    have A := Real.log_nonneg (show 1 ≤ t+1 by linarith)
    linarith
  calc
    t*(1+Real.log (t+1)) ≤ (C*x^(1+δ))*((D+S)*x^δ) := mul_le_mul HB O LP (by positivity)
    _ = C*(D+S)*(x^(1+δ)*x^δ) := by ring
    _ = C*(D+S)*x^(1+ε) := by
      rw [← Real.rpow_add xp,show 1+δ+δ = 1+ε by dsimp only [δ]; ring]

end PrimeFieldTapeLedger.ReducedAddTape
