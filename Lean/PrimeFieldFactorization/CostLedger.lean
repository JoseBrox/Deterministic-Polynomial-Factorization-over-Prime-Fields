import Lean

namespace PrimeFieldLedger

private theorem natPowRight (x a b : Nat) (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b := by
  have hp : ∀ j : Nat, 1 ≤ x ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Nat.pow_succ]
        simpa using Nat.mul_le_mul ih hx
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.pow_add]
  simpa using Nat.mul_le_mul_left (x ^ a) (hp j)

theorem integerScaledMonomial (n L a b k : Nat) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (ha : a ≤ k) (hb : b ≤ k) :
    n ^ a * L ^ b ≤ (n * L) ^ k := by
  rw [Nat.mul_pow]
  exact Nat.mul_le_mul (natPowRight n a k hn ha) (natPowRight L b k hL hb)

-- Scale 92: 27/4=621/92; 519/92 unchanged.
theorem integerScaledRows (n L : Nat) (hn : 1 ≤ n) (hL : 1 ≤ L) :
    n ^ 621 * L ^ 92 + n ^ 519 * L ^ 184 + n ^ 276 * L ^ 368
      ≤ 3 * (n * L) ^ 621 := by
  have a := integerScaledMonomial n L 621 92 621 hn hL (by decide) (by decide)
  have b := integerScaledMonomial n L 519 184 621 hn hL (by decide) (by decide)
  have c := integerScaledMonomial n L 276 368 621 hn hL (by decide) (by decide)
  omega

theorem strictBelowSevenNumerator (e d : Nat) (h : 4 * e < d) :
    621 * d + 92 * e < 644 * d := by omega

theorem sumCubes_le_cubeSum (xs : List Nat) :
    (xs.map (fun x => x ^ 3)).sum ≤ xs.sum ^ 3 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hp : (x + xs.sum) ^ 3 = x ^ 3 + xs.sum ^ 3
          + (3 * x ^ 2 * xs.sum + 3 * x * xs.sum ^ 2) := by grind
      omega

def Halving : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: xs => 2 * b ≤ a ∧ Halving (b :: xs)

theorem cubicChainCharge (a : Nat) (xs : List Nat) (h : Halving (a :: xs)) :
    7 * ((a :: xs).map (fun x => x ^ 3)).sum ≤ 8 * a ^ 3 := by
  induction xs generalizing a with
  | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  | cons b ys ih =>
      have h' : 2 * b ≤ a ∧ Halving (b :: ys) := h
      have sub := ih b h'.2
      have raw := Nat.mul_le_mul (Nat.mul_le_mul h'.1 h'.1) h'.1
      have norm : (2 * b * (2 * b) * (2 * b)) = 8 * b ^ 3 := by grind
      have norm' : (a * a * a) = a ^ 3 := by grind
      rw [norm, norm'] at raw
      simp only [List.map_cons, List.sum_cons] at sub ⊢
      omega

end PrimeFieldLedger
