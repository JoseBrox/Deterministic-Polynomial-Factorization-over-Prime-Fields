module

public import FactorizationAlgebra.RationalNonsquare

@[expose] public section

namespace PrimeFieldFactorization.RationalPowerNonresidue

open RationalNonsquare (modPowCount modPowCount_correct modPowCount_lt modPowCount_cost)

theorem unit_power_iff (p r : Nat) [Fact p.Prime]
    (hd : r ∣ p - 1) (a : (ZMod p)ˣ) :
    (∃ x : (ZMod p)ˣ, x ^ r = a) ↔ a ^ ((p - 1) / r) = 1 := by
  have hp : p.Prime := Fact.out
  have hm : r * ((p-1)/r) = p-1 := Nat.mul_div_cancel' hd
  have hpos : 0 < (p-1)/r := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at hm
    have := hp.two_le
    omega
  constructor
  · rintro ⟨x, rfl⟩
    rw [← pow_mul, hm, ← ZMod.card_units p]
    exact pow_card_eq_one
  · intro h
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    obtain ⟨n, hn⟩ : a ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers]
      exact hg a
    subst a
    rw [← pow_mul] at h
    have hk := orderOf_dvd_of_pow_eq_one h
    have horder : orderOf g = r * ((p-1)/r) := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        ZMod.card_units p, hm]
    rw [horder] at hk
    obtain ⟨j, hj⟩ := Nat.dvd_of_mul_dvd_mul_right hpos hk
    refine ⟨g ^ j, ?_⟩
    rw [← pow_mul, hj, Nat.mul_comm j r]

theorem power_iff (p r : Nat) [Fact p.Prime] (hr : 0 < r)
    (hd : r ∣ p - 1) {a : ZMod p} (ha : a ≠ 0) :
    (∃ x : ZMod p, x ^ r = a) ↔ a ^ ((p - 1) / r) = 1 := by
  rw [← show ((Units.mk0 a ha : (ZMod p)ˣ) ^ ((p-1)/r) = 1) ↔
      a ^ ((p-1)/r) = 1 by rw [Units.ext_iff]; simp, ← unit_power_iff p r hd]
  constructor
  · rintro ⟨x, hx⟩
    have hn : x ≠ 0 := by
      intro he
      apply ha
      rw [← hx, he, zero_pow (Nat.ne_of_gt hr)]
    exact ⟨Units.mk0 x hn, Units.ext (by simpa using hx)⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hx⟩

/-- Scalar e=1 stage. Primality of p is a caller invariant; the producer
rejects an invalid r divisor or zero residue before modular powering. -/
def probe (p r a : Nat) : Bool × Nat :=
  if 1 < r ∧ (p-1) % r = 0 ∧ a % p ≠ 0 then
    let out := modPowCount p a ((p-1)/r)
    (decide (out.1 ≠ 1), out.2)
  else (false, 0)

def eligible (p r a : Nat) : Prop :=
  1 < r ∧ r ∣ p-1 ∧ (a : ZMod p) ≠ 0 ∧ ¬ ∃ x : ZMod p, x ^ r = a

theorem probe_correct (p r : Nat) [Fact p.Prime] (a : Nat) :
    (probe p r a).1 = true ↔ eligible p r a := by
  have hp : p.Prime := Fact.out
  have hp' := hp.two_le
  have hh : a % p = 0 ↔ (a : ZMod p) = 0 := by
    simpa using (ZMod.natCast_eq_natCast_iff' a 0 p).symm
  have he : (modPowCount p a ((p-1)/r)).1 = 1 ↔ (a : ZMod p) ^ ((p-1)/r) = 1 := by
    rw [← modPowCount_correct p a ((p-1)/r)]
    simpa [Nat.mod_eq_of_lt (by omega : 1 < p),
      Nat.mod_eq_of_lt (modPowCount_lt (by omega : 0 < p) a ((p-1)/r))] using
       (ZMod.natCast_eq_natCast_iff' (modPowCount p a ((p-1)/r)).1 1 p).symm
  by_cases hg : 1 < r ∧ (p-1) % r = 0 ∧ a % p ≠ 0
  · obtain ⟨hr, hd, hn⟩ := hg
    have hk : r ∣ p-1 := Nat.dvd_of_mod_eq_zero hd
    have hz : (a : ZMod p) ≠ 0 := fun h => hn (hh.mpr h)
    simp [probe, eligible, hr, hd, hn, hk, hz, he, power_iff p r (by omega) hk hz]
  · have hn : ¬ (1 < r ∧ r ∣ p-1 ∧ (a : ZMod p) ≠ 0) := by
      rintro ⟨hr, hd, hz⟩
      exact hg ⟨hr, Nat.mod_eq_zero_of_dvd hd, fun h => hz (hh.mp h)⟩
    constructor
    · simp [probe, hg]
    · rintro ⟨hr, hd, hz, _⟩
      exact (hn ⟨hr, hd, hz⟩).elim

theorem probe_cost (p r a : Nat) :
    (probe p r a).2 ≤ 2 * ((p-1)/r).log2 := by
  unfold probe
  split
  · exact modPowCount_cost p a _
  · omega

example : probe 7 3 2 = (true,1) := by decide
example : probe 7 3 6 = (false,1) := by decide
example : probe 7 3 7 = (false,0) := by decide
example : probe 7 4 2 = (false,0) := by decide

def candidates (bound : Nat) : List Nat := List.range' 2 (bound-1)

theorem mem_candidates (b a : Nat) : a ∈ candidates b ↔ 2 ≤ a ∧ a ≤ b := by
  simp only [candidates, List.mem_range'_1]
  omega

def search (p r b : Nat) : Option Nat := (candidates b).find? fun a => (probe p r a).1

theorem search_exists (p r b : Nat) [Fact p.Prime]
    (hw : ∃ a, 2 ≤ a ∧ a ≤ b ∧ eligible p r a) :
    ∃ a, search p r b = some a ∧ 2 ≤ a ∧ a ≤ b ∧ eligible p r a := by
  generalize he : search p r b = out
  cases out with
  | none =>
    rcases hw with ⟨a, hl, hu, ha⟩
    have hh := List.find?_eq_none.mp he a ((mem_candidates b a).mpr ⟨hl,hu⟩)
    have ht := (probe_correct p r a).mpr ha
    simp [ht] at hh
  | some a =>
    have hh := List.mem_of_find?_eq_some he
    have ha := List.find?_some he
    exact ⟨a, rfl, (mem_candidates b a).mp hh |>.1,
      (mem_candidates b a).mp hh |>.2, (probe_correct p r a).mp ha⟩

/-- Conservative charge for the entire candidate interval, even if the
search stops sooner. Per-candidate head accounts for guard/prime-read,
enumeration, and control; mul accounts for one reduced multiplication.
The returned inequality is the arithmetic ledger, not machine refinement. -/
theorem full_interval_tariff (p r b head mul : Nat) :
    ((candidates b).map (fun a => head + (probe p r a).2 * mul)).sum
      ≤ (b-1) * (head + (2 * ((p-1)/r).log2) * mul) := by
  let c := head + (2 * ((p-1)/r).log2) * mul
  have aux (xs : List Nat) : (xs.map (fun a => head + (probe p r a).2 * mul)).sum
      ≤ xs.length * c := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have hh := Nat.mul_le_mul_right mul (probe_cost p r a)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      dsimp [c] at ih ⊢
      omega
  simpa [candidates, c] using aux (candidates b)

example : search 7 3 1 = none := by decide
example : search 7 3 2 = some 2 := by decide
example : search 2 3 8 = none := by decide

/-- The selected scalar gives the full primary part when the caller provides
the exact valuation factorization. This proves order, not an integer
factorization algorithm or the cost of the final powering. -/
theorem primary_order (p r t m : Nat) [Fact p.Prime] (hr : r.Prime)
    (hf : p-1 = r^(t+1)*m) (a : (ZMod p)ˣ)
    (ha : a ^ ((p-1)/r) ≠ 1) :
    orderOf (a ^ m) = r^(t+1) := by
  have he : (p-1)/r = r^t*m := by
    have hh : p-1 = (r^t*m)*r := by rw [hf, pow_succ]; ac_rfl
    rw [hh, Nat.mul_div_cancel _ hr.pos]
  have htop : (a ^ m) ^ (r^(t+1)) = 1 := by
    rw [← pow_mul, Nat.mul_comm m, ← hf, ← ZMod.card_units p]
    exact pow_card_eq_one
  have hlow : (a ^ m) ^ (r^t) ≠ 1 := by
    rw [← pow_mul, Nat.mul_comm m, ← he]
    exact ha
  obtain ⟨k, hk, ho⟩ := (Nat.dvd_prime_pow hr).mp (orderOf_dvd_of_pow_eq_one htop)
  have heq : k = t+1 := by
    by_contra hn
    have hd : orderOf (a ^ m) ∣ r^t := by
      rw [ho]
      exact pow_dvd_pow r (by omega)
    exact hlow (orderOf_dvd_iff_pow_eq_one.mp hd)
  rw [ho, heq]

theorem emitted_primary_order (p r t m a : Nat) [Fact p.Prime] (hr : r.Prime)
    (hf : p-1 = r^(t+1)*m) (ha : eligible p r a) :
    orderOf (Units.mk0 (a : ZMod p) ha.2.2.1 ^ m) = r^(t+1) := by
  apply primary_order p r t m hr hf
  intro he
  apply ha.2.2.2
  apply (power_iff p r hr.pos ha.2.1 ha.2.2.1).mpr
  simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) he

end PrimeFieldFactorization.RationalPowerNonresidue
