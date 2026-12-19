module

public import FactorizationAlgebra.RationalNonsquare

@[expose] public section

namespace PrimeFieldFactorization.SharedCMWitness

open RationalNonsquare (modPowCount modPowCount_correct modPowCount_lt modPowCount_cost)
def target (p : Nat) : Nat := (modPowCount p (p-1) (p/2)).1

def gate (p a : Nat) : Prop := 2 < p ∧ 3 < a ∧ a % p ≠ 0

instance (p a : Nat) : Decidable (gate p a) := by unfold gate; infer_instance

def probe (prime : Nat → Bool) (p tau a : Nat) : Bool × Nat :=
  if gate p a then
    if prime a then
      let out := modPowCount p a (p/2)
      (decide (out.1 = tau), out.2)
    else (false,0)
  else (false,0)

def eligible (p a : Nat) : Prop :=
  2 < p ∧ 3 < a ∧ Nat.Prime a ∧ (a : ZMod p) ≠ 0 ∧
  (a : ZMod p) ^ (p/2) = (-1 : ZMod p) ^ (p/2)

theorem target_correct (p : Nat) [Fact p.Prime] :
    (target p : ZMod p) = (-1 : ZMod p) ^ (p/2) := by
  have hp := (Fact.out : Nat.Prime p).two_le
  have h : ((p-1 : Nat) : ZMod p) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hh : (((p - 1) + 1 : Nat) : ZMod p) = 0 := by
      rw [show (p - 1) + 1 = p by omega, ZMod.natCast_self]
    simpa only [Nat.cast_add, Nat.cast_one] using hh
  rw [target, modPowCount_correct, h]
  
theorem probe_correct (prime : Nat → Bool) (p a : Nat) [Fact p.Prime]
    (hp : gate p a → (prime a = true ↔ Nat.Prime a)) :
    (probe prime p (target p) a).1 = true ↔ eligible p a := by
  have hp' := (Fact.out : Nat.Prime p).two_le
  have hzero : a % p = 0 ↔ (a : ZMod p) = 0 := by
    simpa using (ZMod.natCast_eq_natCast_iff' a 0 p).symm
  have hgate : gate p a ↔ 2 < p ∧ 3 < a ∧ (a : ZMod p) ≠ 0 := by
    simp [gate, hzero]
  have hpow : (modPowCount p a (p/2)).1 = target p ↔
      (a : ZMod p) ^ (p/2) = (-1 : ZMod p) ^ (p/2) := by
    rw [← target_correct p, ← modPowCount_correct p a (p/2)]
    simpa only [Nat.mod_eq_of_lt (modPowCount_lt (by omega : 0 < p) a (p/2)),
      target, Nat.mod_eq_of_lt (modPowCount_lt (by omega : 0 < p) (p-1) (p/2))] using
      (ZMod.natCast_eq_natCast_iff' (modPowCount p a (p/2)).1 (target p) p).symm
  by_cases hg : gate p a
  · have hh := hp hg
    obtain ⟨hl, ha, hz⟩ := hgate.mp hg
    cases hb : prime a with
    | true =>
      simp [probe, eligible, hg, hb, hl, ha, hz, hh.mp hb, hpow]
    | false =>
      have hn : ¬ Nat.Prime a := fun h => by have ht := hh.mpr h; simp [hb] at ht
      simp [probe, eligible, hg, hb, hn]
  · constructor
    · simp [probe, hg]
    · rintro ⟨hl, ha, _, hz, _⟩
      exact (hg (hgate.mpr ⟨hl, ha, hz⟩)).elim

/-- Character matching is precisely nonzero squareness of the negative radicand. -/
theorem character_iff_square (p : Nat) [Fact p.Prime] (hp : 2 < p)
    {a : ZMod p} (ha : a ≠ 0) :
    a ^ (p/2) = (-1 : ZMod p) ^ (p/2) ↔ IsSquare (-a) := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  rw [FiniteField.isSquare_iff hchar (neg_ne_zero.mpr ha), ZMod.card]
  have hmul : (-a) ^ (p/2) = (-1 : ZMod p) ^ (p/2) * a ^ (p/2) := by
    rw [← mul_pow, neg_one_mul]
  have hs : (-1 : ZMod p) ^ (p/2) * (-1 : ZMod p) ^ (p/2) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [hmul]
  constructor
  · intro h
    rw [h, hs]
  · intro h
    calc
      a ^ (p/2) = (-1 : ZMod p) ^ (p/2) *
          ((-1 : ZMod p) ^ (p/2) * a ^ (p/2)) := by rw [← mul_assoc, hs, one_mul]
      _ = (-1 : ZMod p) ^ (p/2) := by rw [h, mul_one]

/-- Whichever of the two integer discriminant sizes the caller certifies, the
same accepted prime provides nonzero square data at the same p. -/
theorem simultaneous_square (p a D : Nat) [Fact p.Prime] (h : eligible p a)
    (hD : D = a ∨ D = 4*a) :
    (-(D : ZMod p)) ≠ 0 ∧ IsSquare (-(D : ZMod p)) := by
  obtain ⟨hp, _, _, ha, hc⟩ := h
  have hs := (character_iff_square p hp ha).mp hc
  rcases hD with rfl | rfl
  · exact ⟨neg_ne_zero.mpr ha, hs⟩
  · have hp4 : (4 : ZMod p) ≠ 0 := by
      have h2 : (2 : ZMod p) ≠ 0 := by
        intro hz
        have hcast : ((2 : Nat) : ZMod p) = 0 := by exact_mod_cast hz
        have hd := (ZMod.natCast_eq_natCast_iff' 2 0 p).mp (by simpa using hcast)
        simp [Nat.mod_eq_of_lt hp] at hd
      rw [show (4 : ZMod p) = 2*2 by norm_num]
      exact mul_ne_zero h2 h2
    have hh : -(↑(4*a) : ZMod p) = (4 : ZMod p) * -(a : ZMod p) := by
      push_cast
      ring
    rw [hh]
    exact ⟨mul_ne_zero hp4 (neg_ne_zero.mpr ha),
      (show IsSquare (4 : ZMod p) from ⟨2, by norm_num⟩).mul hs⟩

def candidates (b : Nat) : List Nat := List.range' 4 (b-3)

theorem mem_candidates (b a : Nat) : a ∈ candidates b ↔ 4 ≤ a ∧ a ≤ b := by
  simp only [candidates, List.mem_range'_1]
  omega

def search (prime : Nat → Bool) (p b : Nat) : Option Nat :=
  let tau := target p
  (candidates b).find? fun a => (probe prime p tau a).1

theorem search_exists (prime : Nat → Bool) (p b : Nat) [Fact p.Prime]
    (hp : ∀ a ∈ candidates b, gate p a → (prime a = true ↔ Nat.Prime a))
    (hw : ∃ a, 4 ≤ a ∧ a ≤ b ∧ eligible p a) :
    ∃ a, search prime p b = some a ∧ 4 ≤ a ∧ a ≤ b ∧ eligible p a ∧
      ∀ D, D = a ∨ D = 4*a → 4 < D ∧ (-(D : ZMod p)) ≠ 0 ∧ IsSquare (-(D : ZMod p)) := by
  generalize he : search prime p b = out
  cases out with
  | none =>
    rcases hw with ⟨a, hl, hu, ha⟩
    have hm := (mem_candidates b a).mpr ⟨hl,hu⟩
    have hh := List.find?_eq_none.mp he a hm
    have ht := (probe_correct prime p a (hp a hm)).mpr ha
    simp [ht] at hh
  | some a =>
    have hm := List.mem_of_find?_eq_some he
    have ht := List.find?_some he
    obtain ⟨hl, hu⟩ := (mem_candidates b a).mp hm
    have ha := (probe_correct prime p a (hp a hm)).mp ht
    refine ⟨a, rfl, hl, hu, ha, ?_⟩
    intro D hD
    refine ⟨?_, simultaneous_square p a D ha hD⟩
    rcases hD with hD | hD
    · rw [hD]
      have hnot : ¬ Nat.Prime 4 := by decide
      have hprime := ha.2.2.1
      by_contra! hh
      have he : a = 4 := by omega
      exact hnot (he ▸ hprime)
    · rw [hD]
      omega

theorem probe_cost (prime : Nat → Bool) (p tau a : Nat) :
    (probe prime p tau a).2 ≤ 2*(p/2).log2 := by
  unfold probe
  split
  · split
    · exact modPowCount_cost p a _
    · omega
  · omega

/-- Conservative ledger: one shared target, all candidates even on early
success, then caller finishing work. Head includes the represented gate,
prime call, comparison, and scan control; Mul includes reduction. -/
theorem full_interval_tariff (prime : Nat → Bool) (p b setup head mul finish : Nat) :
    setup + (modPowCount p (p-1) (p/2)).2 * mul +
      ((candidates b).map (fun a => head + (probe prime p (target p) a).2 * mul)).sum
      + finish ≤
    setup + (2*(p/2).log2)*mul + (b-3)*(head+(2*(p/2).log2)*mul) + finish := by
  let c := head + (2*(p/2).log2)*mul
  have aux (xs : List Nat) :
      (xs.map (fun a => head + (probe prime p (target p) a).2 * mul)).sum ≤ xs.length * c := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have hh := Nat.mul_le_mul_right mul (probe_cost prime p (target p) a)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      dsimp [c] at ih ⊢
      omega
  have h := aux (candidates b)
  simp only [candidates, List.length_range'] at h
  have ht := Nat.mul_le_mul_right mul (modPowCount_cost p (p-1) (p/2))
  dsimp [c] at h
  unfold candidates
  omega

private def smallPrime (a : Nat) : Bool := decide (a = 5 ∨ a = 7)
example : search smallPrime 7 4 = none := by decide
example : search smallPrime 7 5 = some 5 := by decide
example : probe smallPrime 7 (target 7) 7 = (false,0) := by decide
example : search smallPrime 2 7 = none := by decide

/-- The arithmetic choice of size for the discriminant of Q(sqrt(-a)).
The theorem below does not reconstruct the quadratic integer ring. -/
def discriminantSize (a : Nat) : Nat := if a % 4 = 3 then a else 4*a

theorem discriminantSize_choice (a : Nat) :
    discriminantSize a = a ∨ discriminantSize a = 4*a := by
  unfold discriminantSize
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem two_square_roots (p : Nat) [Fact p.Prime] (hp : 2 < p)
    {z : ZMod p} (hz : z ≠ 0) (hs : IsSquare z) :
    ∃ x y : ZMod p, x ≠ y ∧ x^2 = z ∧ y^2 = z := by
  rcases hs with ⟨x, hx⟩
  have hn : x ≠ 0 := by
    intro he
    apply hz
    simp [hx, he]
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro he
    have hh := (ZMod.natCast_eq_natCast_iff' 2 0 p).mp (by simpa using he)
    simp [Nat.mod_eq_of_lt hp] at hh
  refine ⟨x, -x, ?_, ?_, ?_⟩
  · intro he
    apply hn
    have hz' : (2 : ZMod p) * x = 0 := by
      rw [two_mul]
      calc
        x+x = x+(-x) := congrArg (fun y => x+y) he
        _ = 0 := add_neg_cancel x
    exact (mul_eq_zero.mp hz').resolve_left h2
  · simpa only [pow_two] using hx.symm
  · simpa only [pow_two, neg_mul_neg] using hx.symm

theorem selected_two_roots (prime : Nat → Bool) (p b : Nat) [Fact p.Prime]
    (hp : ∀ a ∈ candidates b, gate p a → (prime a = true ↔ Nat.Prime a))
    (hw : ∃ a, 4 ≤ a ∧ a ≤ b ∧ eligible p a) :
    ∃ a, search prime p b = some a ∧ 4 ≤ a ∧ a ≤ b ∧ eligible p a ∧
      4 < discriminantSize a ∧
      ∃ x y : ZMod p, x ≠ y ∧ x^2 = -(discriminantSize a : ZMod p) ∧
        y^2 = -(discriminantSize a : ZMod p) := by
  obtain ⟨a, h, ha, hab, he, hd⟩ := search_exists prime p b hp hw
  obtain ⟨hD, hz, hs⟩ := hd _ (discriminantSize_choice a)
  exact ⟨a, h, ha, hab, he, hD, two_square_roots p he.1 hz hs⟩

end PrimeFieldFactorization.SharedCMWitness
