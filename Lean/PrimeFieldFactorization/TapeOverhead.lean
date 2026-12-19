import Lean

/-! This is an arithmetic consequence of the bound in CSLib Frontier's
`hennieStearns_spec` (5a7f9ebb, HennieStearns/Correct.lean, lines 256–278).
The machine simulation is a supplied inequality, not a local import or a
verified compiler from the paper's arithmetic to a tape program. -/

namespace PrimeFieldTapeLedger

def HSEnvelope (k t : Nat) : Nat :=
  (80 * k + 2) * (t + 1) * ((t + 1).log2 + 1)

private theorem succ_le_two_pow (z : Nat) : z + 1 ≤ 2 ^ z := by
  induction z with
  | zero => decide
  | succ z ih =>
    rw [Nat.pow_succ]
    omega

/-- Exact integer form of logarithmic absorption, with explicit loss constant. -/
theorem log2_succ_pow_le (B r : Nat) (hB : B ≠ 0) (hr : 0 < r) :
    (B.log2 + 1) ^ r ≤ r ^ r * B := by
  let j := B.log2
  change (j + 1) ^ r ≤ r ^ r * B
  have hm := Nat.mod_lt j hr
  have he := Nat.div_add_mod' j r
  have hdiv : (j / r) * r ≤ j := by omega
  have hc : j + 1 ≤ r * (j / r + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm r (j / r)]
    omega
  have hc' := Nat.le_trans hc (Nat.mul_le_mul_left r (succ_le_two_pow (j / r)))
  calc
    (j + 1) ^ r ≤ (r * 2 ^ (j / r)) ^ r := Nat.pow_le_pow_left hc' r
    _ = r ^ r * 2 ^ ((j / r) * r) := by rw [Nat.mul_pow, Nat.pow_mul]
    _ ≤ r ^ r * 2 ^ j :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hdiv)
    _ ≤ r ^ r * B := Nat.mul_le_mul_left _ (Nat.log2_self_le hB)

private theorem log2_of_polynomial_cap (B t a d : Nat)
    (htime : t + 1 ≤ 2 ^ a * B ^ d) :
    (t + 1).log2 + 1 ≤ (a + d + 1) * (B.log2 + 1) := by
  let j := B.log2 + 1
  have hj : 1 ≤ j := by dsimp [j]; omega
  have hb : B ≤ 2 ^ j := Nat.le_of_lt Nat.lt_log2_self
  have hp : t + 1 ≤ 2 ^ (a + j * d) := by
    rw [Nat.pow_add, Nat.pow_mul]
    exact Nat.le_trans htime (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb d))
  have hs : 2 ^ (a + j * d) < 2 ^ (a + j * d + 1) := by
    have pos : 0 < 2 ^ (a + j * d) := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega
  have hlog := (Nat.log2_lt (by omega : t + 1 ≠ 0)).2 (Nat.lt_of_le_of_lt hp hs)
  have ha : a ≤ a * j := by
    simpa using Nat.mul_le_mul_left a hj
  change (t + 1).log2 + 1 ≤ (a + d + 1) * j
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm d j]
  omega

/-- Arithmetic postcomposition of a charged fixed-tape run.  No machine
simulation theorem and no RAM-to-tape conversion are postulated here. -/
theorem polynomialInputComposition (k t T B a d r : Nat) (hB : B ≠ 0)
    (hr : 0 < r) (sourcePolynomialCap : t + 1 ≤ 2 ^ a * B ^ d)
    (chargedSimulation : T ≤ HSEnvelope k t) :
    T ^ r ≤ ((80 * k + 2) * (a + d + 1) * r) ^ r * (t + 1) ^ r * B := by
  let C := (80 * k + 2) * (a + d + 1)
  have ht : T ≤ C * (t + 1) * (B.log2 + 1) := by
    calc
      T ≤ HSEnvelope k t := chargedSimulation
      _ ≤ ((80 * k + 2) * (t + 1)) * ((a + d + 1) * (B.log2 + 1)) :=
        Nat.mul_le_mul_left _ (log2_of_polynomial_cap B t a d sourcePolynomialCap)
      _ = C * (t + 1) * (B.log2 + 1) := by dsimp [C]; ac_rfl
  change T ^ r ≤ (C * r) ^ r * (t + 1) ^ r * B
  calc
    T ^ r ≤ (C * (t + 1) * (B.log2 + 1)) ^ r := Nat.pow_le_pow_left ht r
    _ = (C ^ r * (t + 1) ^ r) * (B.log2 + 1) ^ r := by simp only [Nat.mul_pow]
    _ ≤ (C ^ r * (t + 1) ^ r) * (r ^ r * B) :=
      Nat.mul_le_mul_left _ (log2_succ_pow_le B r hB hr)
    _ = (C * r) ^ r * (t + 1) ^ r * B := by simp only [Nat.mul_pow]; ac_rfl

example : HSEnvelope 1 0 = 82 := by decide
example : HSEnvelope 4 7 = 10304 := by decide

end PrimeFieldTapeLedger

