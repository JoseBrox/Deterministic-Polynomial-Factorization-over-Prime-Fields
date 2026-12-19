import PrimeFieldFactorization.WitnessScan

namespace PrimeFieldFactorization.ConductorScan
open WitnessScan

structure Data where
  r : Nat
  p : Nat
  D : Nat
  avoid : List Nat

def arithmeticGate (d : Data) (ell : Nat) : Prop :=
  2 ≤ ell ∧ ell ≠ d.r ∧ ell ≠ d.p ∧ d.D % ell ≠ 0 ∧
  ell ∉ d.avoid ∧ ell % d.r = 1 ∧ ell % (d.r * d.r) ≠ 1

instance (d : Data) (ell : Nat) : Decidable (arithmeticGate d ell) := by
  unfold arithmeticGate
  infer_instance

def test (d : Data) (prime split : Nat → Bool)
    (symbol : Nat → Nat → Bool) (ell : Nat) : Bool :=
  if arithmeticGate d ell then
    if prime ell then
      if split ell then symbol ell ((ell - 1) / d.r) else false
    else false
  else false

def eligible (d : Data) (prime split : Nat → Prop)
    (sym : Nat → Nat → Prop) (ell : Nat) : Prop :=
  arithmeticGate d ell ∧ prime ell ∧ split ell ∧ sym ell ((ell - 1) / d.r)

theorem test_correct (d : Data) (pb sb : Nat → Bool)
    (ob : Nat → Nat → Bool) (prime split : Nat → Prop)
    (sym : Nat → Nat → Prop)
    (hp : ∀ ell, arithmeticGate d ell → (pb ell = true ↔ prime ell))
    (hs : ∀ ell, arithmeticGate d ell → prime ell → (sb ell = true ↔ split ell))
    (ho : ∀ ell, arithmeticGate d ell → prime ell → split ell →
      (ob ell ((ell - 1) / d.r) = true ↔ sym ell ((ell - 1) / d.r)))
    (ell : Nat) : test d pb sb ob ell = true ↔ eligible d prime split sym ell := by
  by_cases hg : arithmeticGate d ell
  · by_cases hP : prime ell
    · have hpb := (hp ell hg).2 hP
      by_cases hS : split ell
      · have hsb := (hs ell hg hP).2 hS
        simpa [test, eligible, hg, hP, hS, hpb, hsb] using ho ell hg hP hS
      · cases hb : sb ell with
        | false => simp [test, eligible, hg, hpb, hb, hS]
        | true => exact (hS ((hs ell hg hP).mp hb)).elim
    · cases hb : pb ell with
      | false => simp [test, eligible, hg, hb, hP]
      | true => exact (hP ((hp ell hg).mp hb)).elim
  · simp [test, eligible, hg]

def candidates (bound : Nat) : List Nat := List.range' 2 (bound - 1)

theorem mem_candidates (bound ell : Nat) :
    ell ∈ candidates bound ↔ 2 ≤ ell ∧ ell ≤ bound := by
  simp only [candidates, List.mem_range'_1]
  omega

theorem call_bound (f : Nat → Bool) (bound : Nat) :
    (scan f (candidates bound)).2 ≤ bound - 1 := by
  simpa [candidates] using scan_cost f (candidates bound)

theorem one_pass (d : Data) (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (prime split : Nat → Prop) (sym : Nat → Nat → Prop)
    (hp : ∀ ell, arithmeticGate d ell → (pb ell = true ↔ prime ell))
    (hs : ∀ ell, arithmeticGate d ell → prime ell → (sb ell = true ↔ split ell))
    (ho : ∀ ell, arithmeticGate d ell → prime ell → split ell →
      (ob ell ((ell - 1) / d.r) = true ↔ sym ell ((ell - 1) / d.r)))
    (bound : Nat)
    (A1 : ∃ ell, 2 ≤ ell ∧ ell ≤ bound ∧ eligible d prime split sym ell) :
    (∃ ell, (scan (test d pb sb ob) (candidates bound)).1 = some ell ∧
      2 ≤ ell ∧ ell ≤ bound ∧ eligible d prime split sym ell) ∧
    (scan (test d pb sb ob) (candidates bound)).2 ≤ bound - 1 := by
  refine ⟨?_, call_bound _ _⟩
  generalize he : (scan (test d pb sb ob) (candidates bound)).1 = res
  cases res with
  | none =>
    obtain ⟨ell, hlow, hhigh, hh⟩ := A1
    have hm := (mem_candidates bound ell).2 ⟨hlow, hhigh⟩
    have hfalse := scan_none _ _ he ell hm
    have htrue := (test_correct d pb sb ob prime split sym hp hs ho ell).2 hh
    simp [hfalse] at htrue
  | some ell =>
    obtain ⟨hm, ht⟩ := scan_sound _ _ ell he
    obtain ⟨hlow, hhigh⟩ := (mem_candidates bound ell).1 hm
    exact ⟨ell, rfl, hlow, hhigh, (test_correct d pb sb ob prime split sym hp hs ho ell).1 ht⟩


theorem arithmeticGate_valuationOne (d : Data) (ell : Nat)
    (hr : 2 ≤ d.r) (h : arithmeticGate d ell) :
    d.r ∣ ell - 1 ∧ ¬ d.r * d.r ∣ ell - 1 := by
  obtain ⟨hlo, _, _, _, _, hm, hnot⟩ := h
  have he := Nat.div_add_mod ell d.r
  have hq : ell - 1 = d.r * (ell / d.r) := by omega
  refine ⟨⟨ell / d.r, hq⟩, ?_⟩
  intro hd
  have hz := Nat.mod_eq_zero_of_dvd hd
  have htwo : 4 ≤ d.r * d.r := by
    exact Nat.mul_le_mul hr hr
  have hone : 1 % (d.r*d.r) = 1 := Nat.mod_eq_of_lt (by omega)
  apply hnot
  calc
    ell % (d.r * d.r) = ((ell - 1) + 1) % (d.r * d.r) := by
      congr 1 <;> omega
    _ = 1 := by rw [Nat.add_mod, hz, hone]; simp [hone]

theorem range_hit_count (f : Nat → Bool) (len start ell : Nat)
    (h : (scan f (List.range' start len)).1 = some ell) :
    (scan f (List.range' start len)).2 + start = ell + 1 := by
  induction len generalizing start with
  | zero => simp [scan] at h
  | succ len ih =>
    rw [List.range'_succ] at h ⊢
    cases ht : f start with
    | false =>
      have he : (scan f (List.range' (start + 1) len)).1 = some ell := by
        simpa [scan, ht] using h
      have hh := ih (start + 1) he
      simp only [scan, ht, Bool.false_eq_true, ite_false]
      omega
    | true =>
      simp [scan, ht] at h
      subst ell
      simp [scan, ht, Nat.add_comm]

theorem hit_count (f : Nat → Bool) (bound ell : Nat)
    (h : (scan f (candidates bound)).1 = some ell) :
    (scan f (candidates bound)).2 = ell - 1 := by
  have hh := range_hit_count f (bound - 1) 2 ell h
  change (scan f (candidates bound)).2 + 2 = ell + 1 at hh
  omega

def toy : Data := ⟨3, 101, 4, [13]⟩
def toyTest := test toy (fun n => decide (n = 7 ∨ n = 13 ∨ n = 19))
  (fun _ => true) (fun _ e => decide (e = 2))
example : scan toyTest (candidates 7) = (some 7, 6) := by decide
example : scan toyTest (candidates 6) = (none, 5) := by decide
example : scan toyTest (candidates 0) = (none, 0) := by decide
example : ¬ arithmeticGate toy 19 := by decide
example : ¬ arithmeticGate toy 13 := by decide

end PrimeFieldFactorization.ConductorScan
