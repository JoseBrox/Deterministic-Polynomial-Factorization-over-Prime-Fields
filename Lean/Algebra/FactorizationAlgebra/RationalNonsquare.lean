module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.BinaryRec

@[expose] public section

namespace PrimeFieldFactorization.RationalNonsquare

/-- Count reduced multiplications in the same binary traversal as the value. -/
def modPowCount (p a : Nat) : Nat → Nat × Nat :=
  let base := a % p
  Nat.binaryRecFromOne (1 % p, 0) (base, 0)
    (fun bit _ _ y =>
      let z := (y.1 * y.1) % p
      if bit then ((z * base) % p, y.2 + 2) else (z, y.2 + 1))

theorem modPowCount_correct (p a e : Nat) :
    ((modPowCount p a e).1 : ZMod p) = (a : ZMod p) ^ e := by
  induction e using Nat.binaryRecFromOne with
  | zero => simp [modPowCount, ZMod.natCast_mod]
  | one => simp [modPowCount, ZMod.natCast_mod]
  | bit bit n hn ih =>
      simp only [modPowCount, Nat.binaryRecFromOne_eq _ _ hn]
      cases bit with
      | false =>
        change (((((modPowCount p a n).1 * (modPowCount p a n).1) % p) : Nat) : ZMod p)
          = (a : ZMod p) ^ Nat.bit false n
        simp [ZMod.natCast_mod, ih, Nat.bit_false_apply, two_mul, pow_add]
      | true =>
        change ((((((modPowCount p a n).1 * (modPowCount p a n).1) % p) * (a % p) % p) : Nat) : ZMod p)
          = (a : ZMod p) ^ Nat.bit true n
        simp [ZMod.natCast_mod, ih, Nat.bit_true_apply, two_mul, pow_add]

theorem modPowCount_lt {p : Nat} (hp : 0 < p) (a e : Nat) :
    (modPowCount p a e).1 < p := by
  induction e using Nat.binaryRecFromOne with
  | zero => exact Nat.mod_lt _ hp
  | one => exact Nat.mod_lt _ hp
  | bit bit n hn ih =>
      simp only [modPowCount, Nat.binaryRecFromOne_eq _ _ hn]
      cases bit <;> exact Nat.mod_lt _ hp

theorem modPowCount_cost (p a e : Nat) :
    (modPowCount p a e).2 ≤ 2 * e.log2 := by
  induction e using Nat.binaryRecFromOne with
  | zero => simp [modPowCount]
  | one => simp [modPowCount]
  | bit bit n hn ih =>
      simp only [modPowCount, Nat.binaryRecFromOne_eq _ _ hn]
      have hlog : (Nat.bit bit n).log2 = n.log2.succ := by
        have h : Nat.bit bit n >>> 1 ≠ 0 := by simpa only [Nat.bit_shiftRight_one] using hn
        rw [Nat.log2_eq_succ_log2_shiftRight h, Nat.bit_shiftRight_one]
      rw [hlog]
      cases bit
      · change (modPowCount p a n).2 + 1 ≤ 2 * n.log2.succ
        omega
      · change (modPowCount p a n).2 + 2 ≤ 2 * n.log2.succ
        omega

/-- Ordinary rational quadratic nonresidue; the reduced zero residue is not a witness. -/
def eligible (p a : Nat) : Prop := 2 < p ∧ (a : ZMod p) ≠ 0 ∧ ¬ IsSquare (a : ZMod p)

def test (p a : Nat) : Bool :=
  if 2 < p ∧ a % p ≠ 0 then decide ((modPowCount p a (p / 2)).1 ≠ 1) else false

theorem test_correct (p : Nat) [Fact p.Prime] (a : Nat) :
    test p a = true ↔ eligible p a := by
  have hp : p.Prime := Fact.out
  by_cases h : 2 < p
  · have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
    have hr : a % p = 0 ↔ (a : ZMod p) = 0 := by
      simpa using (ZMod.natCast_eq_natCast_iff' a 0 p).symm
    by_cases hz : a % p = 0
    · simp [test, eligible, hz, hr.mp hz]
    have hn : (a : ZMod p) ≠ 0 := fun ha => hz (hr.mpr ha)
    have hsq := FiniteField.isSquare_iff hc hn
    rw [ZMod.card] at hsq
    have heq : (modPowCount p a (p/2)).1 = 1 ↔ (a : ZMod p) ^ (p/2) = 1 := by
      rw [← modPowCount_correct p a (p/2)]
      simpa [Nat.mod_eq_of_lt (by omega : 1 < p),
        Nat.mod_eq_of_lt (modPowCount_lt (by omega : 0 < p) a (p/2))] using
        (ZMod.natCast_eq_natCast_iff' (modPowCount p a (p/2)).1 1 p).symm
    simp [test, eligible, h, hz, hn, hsq, heq]
  · simp [test, eligible, h]

theorem test_two (a : Nat) : test 2 a = false := by simp [test]

theorem square_two (x : ZMod 2) : IsSquare x := by
  refine ⟨x, ?_⟩
  have hh : x ^ 2 = x := by
    simpa only [ZMod.card] using FiniteField.pow_card x
  simpa [pow_two] using hh.symm


/-- Numeric interval loop, independent of the Std-only package's list scan.
Each visited candidate is tested once; result includes probe and reduced-mul counts. -/
def probe (p a : Nat) : Bool × Nat :=
  if 2 < p ∧ a % p ≠ 0 then
    let r := modPowCount p a (p / 2)
    (decide (r.1 ≠ 1), r.2)
  else (false, 0)

structure Result where
  hit : Option Nat
  probes : Nat
  muls : Nat
  deriving DecidableEq

def run (p start : Nat) : Nat → Result
  | 0 => ⟨none, 0, 0⟩
  | fuel + 1 =>
    let q := probe p start
    if q.1 then ⟨some start, 1, q.2⟩ else
      let r := run p (start+1) fuel
      ⟨r.hit, r.probes+1, q.2+r.muls⟩

def scan (p bound : Nat) : Result := run p 2 (bound-1)

theorem probe_value (p a : Nat) : (probe p a).1 = test p a := by
  simp only [probe, test]
  split <;> rfl

theorem probe_cost (p a : Nat) : (probe p a).2 ≤ 2 * (p / 2).log2 := by
  unfold probe
  split
  · exact modPowCount_cost p a _
  · omega

/-- Exact first hit, absence, and count contracts on the original half-open interval. -/
theorem run_spec (p start fuel : Nat) :
    (match (run p start fuel).hit with
      | none => (∀ a, start ≤ a → a < start+fuel → test p a = false) ∧
          (run p start fuel).probes = fuel
      | some a => start ≤ a ∧ a < start+fuel ∧ test p a = true ∧
          (∀ x, start ≤ x → x < a → test p x = false) ∧
          (run p start fuel).probes + start = a+1) ∧
    (run p start fuel).probes ≤ fuel ∧
    (run p start fuel).muls ≤ (run p start fuel).probes * (2*(p/2).log2) := by
  induction fuel generalizing start with
  | zero =>
    simp [run]
    intro a hl hu
    omega
  | succ fuel ih =>
    have hh := probe_cost p start
    have h := ih (start+1)
    cases e : probe p start with
    | mk v w =>
      have wg : w ≤ 2 * (p/2).log2 := by simpa [e] using hh
      cases v with
      | true =>
        have ht : test p start = true := by simpa [e] using (probe_value p start).symm
        simp only [run, e, ite_true, Bool.true_eq, ht, true_and, Nat.one_mul]
        exact ⟨⟨by omega, by omega, (fun x hx hl => by omega), by omega⟩, by omega, wg⟩
      | false =>
        have hf : test p start = false := by simpa [e] using (probe_value p start).symm
        generalize er : run p (start+1) fuel = r at h ⊢
        obtain ⟨j, cnt, mc⟩ := h
        cases em : r.hit with
        | none =>
          simp only [em] at j
          simp only [run, e, Bool.false_eq_true, ite_false, er, em, Nat.add_mul]
          refine ⟨⟨?_, by omega⟩, by omega, by omega⟩
          intro a hl hu
          by_cases ha : a = start
          · simpa [ha] using hf
          · exact j.1 a (by omega) (by omega)
        | some a =>
          simp only [em] at j
          simp only [run, e, Bool.false_eq_true, ite_false, er, em, Nat.add_mul]
          refine ⟨⟨by omega, by omega, j.2.2.1, ?_, by omega⟩, by omega, by omega⟩
          intro x hl hu
          by_cases hx : x = start
          · simpa [hx] using hf
          · exact j.2.2.2.1 x (by omega) hu

theorem scan_empty (p bound : Nat) (h : bound ≤ 1) : scan p bound = ⟨none,0,0⟩ := by
  have hb : bound - 1 = 0 := by omega
  simp [scan, hb, run]

theorem scan_two (bound : Nat) : scan 2 bound = ⟨none,bound-1,0⟩ := by
  have h (s n : Nat) : run 2 s n = ⟨none,n,0⟩ := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => simp [run, probe, ih]
  exact h 2 _

/-- GRH bounds, if used, enter solely through the existence hypothesis.
The bill is conditional on represented operation tariffs, not a tape theorem. -/
theorem witness_tariff (p : Nat) [Fact p.Prime] (b setup head mul ctrl finish : Nat)
    (hex : ∃ a, 2 ≤ a ∧ a ≤ b ∧ eligible p a) :
    ∃ a, (scan p b).hit = some a ∧
      2 ≤ a ∧ a ≤ b ∧ eligible p a ∧
      (∀ x, 2 ≤ x → x < a → ¬ eligible p x) ∧ (scan p b).probes = a - 1 ∧
      setup + (scan p b).probes * (ctrl+head) + (scan p b).muls * mul + finish ≤
        setup + (a - 1) * (ctrl + head + (2 * (p / 2).log2) * mul) + finish := by
  have h := run_spec p 2 (b-1)
  change _ ∧ (scan p b).probes ≤ b-1 ∧
    (scan p b).muls ≤ (scan p b).probes * (2*(p/2).log2) at h
  obtain ⟨j, _, hc⟩ := h
  change (match (scan p b).hit with
    | none => (∀ a, 2 ≤ a → a < 2+(b-1) → test p a = false) ∧ (scan p b).probes = b-1
    | some a => 2 ≤ a ∧ a < 2+(b-1) ∧ test p a = true ∧
      (∀ x, 2 ≤ x → x < a → test p x = false) ∧ (scan p b).probes+2 = a+1) at j
  cases eo : (scan p b).hit with
  | none =>
    rw [eo] at j
    obtain ⟨a, ha, hab, hs⟩ := hex
    have hf := j.1 a ha (by omega)
    have ht := (test_correct p a).mpr hs
    simp [hf] at ht
  | some a =>
    rw [eo] at j
    obtain ⟨ha, hb, ht, hm, hn⟩ := j
    have hp : (scan p b).probes = a-1 := by omega
    refine ⟨a, rfl, ha, by omega, (test_correct p a).mp ht, ?_, hp, ?_⟩
    · intro x hx hxa he
      have hh := (test_correct p x).mpr he
      simp [hm x hx hxa] at hh
    · rw [hp] at hc ⊢
      have hd := Nat.mul_le_mul_right mul hc
      rw [Nat.mul_add (a-1) (ctrl+head), ← Nat.mul_assoc]
      omega

example : scan 7 2 = ⟨none, 1, 2⟩ := by decide
example : scan 7 3 = ⟨some 3, 2, 4⟩ := by decide
example : scan 2 8 = ⟨none, 7, 0⟩ := by decide
example : test 7 7 = false := by decide
example : test 7 10 = true := by decide

end PrimeFieldFactorization.RationalNonsquare
