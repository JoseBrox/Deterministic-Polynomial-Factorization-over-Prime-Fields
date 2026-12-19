import Std

/-! A deterministic scan for a bounded auxiliary-prime search. The test
encodes primality, the required predicate, and all exclusions. Its correctness
and individual bit cost are separate from the number of calls counted here. -/

namespace PrimeFieldFactorization.WitnessScan

/-- Return the first accepted entry, together with the number of tests used. -/
def scan (test : Nat → Bool) : List Nat → Option Nat × Nat
  | [] => (none, 0)
  | x :: xs =>
    if test x then (some x, 1)
    else let rest := scan test xs; (rest.1, rest.2 + 1)

theorem scan_first (test : Nat → Bool) (xs : List Nat) :
    (scan test xs).1 = xs.find? test := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    cases ht : test y <;> simp [scan, List.find?, ht, ih]

theorem scan_sound (test : Nat → Bool) (xs : List Nat) (x : Nat)
    (h : (scan test xs).1 = some x) : x ∈ xs ∧ test x = true := by
  induction xs with
  | nil => simp [scan] at h
  | cons y ys ih =>
    cases ht : test y with
    | false =>
      have hr := ih (by simpa [scan, ht] using h)
      exact ⟨List.mem_cons_of_mem _ hr.1, hr.2⟩
    | true =>
      simp [scan, ht] at h
      subst x
      exact ⟨by simp, ht⟩

theorem scan_none (test : Nat → Bool) (xs : List Nat)
    (h : (scan test xs).1 = none) (x : Nat) (hx : x ∈ xs) :
    test x = false := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    cases ht : test y with
    | true => simp [scan, ht] at h
    | false =>
      rcases List.mem_cons.mp hx with he | hm
      · simpa [he] using ht
      · exact ih (by simpa [scan, ht] using h) hm

theorem scan_cost (test : Nat → Bool) (xs : List Nat) :
    (scan test xs).2 ≤ xs.length := by
  induction xs with
  | nil => simp [scan]
  | cons y ys ih =>
    cases ht : test y <;> simp [scan, ht] <;> omega

/-- The scan uses a supplied existence bound, not a supplied witness.
The cost bound counts calls to the test, not bit operations. -/
theorem bounded_scan (test : Nat → Bool) (P : Nat → Prop)
    (correct : ∀ n, test n = true ↔ P n) (B : Nat)
    (existsWitness : ∃ n, n ≤ B ∧ P n) :
    (∃ n, (scan test (List.range (B + 1))).1 = some n ∧ n ≤ B ∧ P n) ∧
    (scan test (List.range (B + 1))).2 ≤ B + 1 := by
  refine ⟨?_, by simpa using scan_cost test (List.range (B + 1))⟩
  generalize he : (scan test (List.range (B + 1))).1 = res
  cases res with
  | none =>
    obtain ⟨n, hn, hP⟩ := existsWitness
    have hm : n ∈ List.range (B + 1) := List.mem_range.mpr (by omega)
    have ht := (correct n).mpr hP
    simp [scan_none test _ he n hm] at ht
  | some n =>
    have h := scan_sound test _ n he
    have hn := List.mem_range.mp h.1
    exact ⟨n, rfl, by omega, (correct n).mp h.2⟩

end PrimeFieldFactorization.WitnessScan
