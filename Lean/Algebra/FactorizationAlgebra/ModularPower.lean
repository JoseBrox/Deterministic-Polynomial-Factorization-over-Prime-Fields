module

public import FactorizationAlgebra.DistinctDegree
public import Mathlib.Data.Nat.BinaryRec

@[expose] public section

open Polynomial

namespace PrimeFieldFactorization

/-- Left-to-right square-and-multiply. The supplied operation can reduce
its result; no algebraic structure on the representation is required. -/
def binaryPowerWith {A : Type u} (one base : A) (mul : A → A → A) : ℕ → A :=
  Nat.binaryRecFromOne one base
    (fun bit _ _ y => let z := mul y y; if bit then mul z base else z)

theorem binaryPowerWith_image {A : Type u} {M : Type v} [Monoid M]
    (one base : A) (mul : A → A → A) (φ : A → M)
    (h1 : φ one = 1) (hmul : ∀ a b, φ (mul a b) = φ a * φ b) (e : ℕ) :
    φ (binaryPowerWith one base mul e) = φ base ^ e := by
  induction e using Nat.binaryRecFromOne with
  | zero => simpa [binaryPowerWith] using h1
  | one => simp [binaryPowerWith]
  | bit bit n hn ih =>
    rw [binaryPowerWith, Nat.binaryRecFromOne_eq _ _ hn]
    change φ (if bit then mul
      (mul (binaryPowerWith one base mul n) (binaryPowerWith one base mul n)) base
      else mul (binaryPowerWith one base mul n) (binaryPowerWith one base mul n)) =
      φ base ^ Nat.bit bit n
    cases bit <;>
      simp [hmul, ih, Nat.bit_false_apply, Nat.bit_true_apply, two_mul, pow_add]

theorem binaryPowerWith_closed {A : Type u} (P : A → Prop)
    (one base : A) (mul : A → A → A)
    (h1 : P one) (hb : P base) (hmul : ∀ a b, P a → P b → P (mul a b)) (e : ℕ) :
    P (binaryPowerWith one base mul e) := by
  induction e using Nat.binaryRecFromOne with
  | zero => simpa [binaryPowerWith] using h1
  | one => simpa [binaryPowerWith] using hb
  | bit bit n hn ih =>
    rw [binaryPowerWith, Nat.binaryRecFromOne_eq _ _ hn]
    change P (if bit then mul
      (mul (binaryPowerWith one base mul n) (binaryPowerWith one base mul n)) base
      else mul (binaryPowerWith one base mul n) (binaryPowerWith one base mul n))
    cases bit
    · exact hmul _ _ ih ih
    · exact hmul _ _ (hmul _ _ ih ih) hb

/-- Exact count of calls to the supplied multiplication. The shared square
is computed once. Reductions, representations, and bit work are not counted. -/
def binaryPowerWithCount {A : Type u} (one base : A) (mul : A → A → A) :
    ℕ → A × ℕ :=
  Nat.binaryRecFromOne (one, 0) (base, 0)
    (fun bit _ _ y =>
      let z := mul y.1 y.1
      if bit then (mul z base, y.2 + 2) else (z, y.2 + 1))

theorem binaryPowerWithCount_value {A : Type u} (one base : A) (mul : A → A → A)
    (e : ℕ) : (binaryPowerWithCount one base mul e).1 = binaryPowerWith one base mul e := by
  induction e using Nat.binaryRecFromOne with
  | zero => simp [binaryPowerWithCount, binaryPowerWith]
  | one => simp [binaryPowerWithCount, binaryPowerWith]
  | bit bit n hn ih =>
    rw [binaryPowerWithCount, binaryPowerWith,
      Nat.binaryRecFromOne_eq _ _ hn, Nat.binaryRecFromOne_eq _ _ hn]
    cases bit
    · exact congrArg (fun z => mul z z) ih
    · exact congrArg (fun z => mul (mul z z) base) ih

theorem binaryPowerWithCount_le_log {A : Type u} (one base : A) (mul : A → A → A)
    (e : ℕ) : (binaryPowerWithCount one base mul e).2 ≤ 2 * e.log2 := by
  induction e using Nat.binaryRecFromOne with
  | zero => simp [binaryPowerWithCount]
  | one => simp [binaryPowerWithCount]
  | bit bit n hn ih =>
    rw [binaryPowerWithCount, Nat.binaryRecFromOne_eq _ _ hn]
    have hlog : (Nat.bit bit n).log2 = n.log2.succ := by
      have hh : Nat.bit bit n >>> 1 ≠ 0 := by simpa only [Nat.bit_shiftRight_one] using hn
      rw [Nat.log2_eq_succ_log2_shiftRight hh, Nat.bit_shiftRight_one]
    rw [hlog]
    cases bit
    · change (binaryPowerWithCount one base mul n).2 + 1 ≤ 2 * n.log2.succ
      omega
    · change (binaryPowerWithCount one base mul n).2 + 2 ≤ 2 * n.log2.succ
      omega

/-- Polynomial-level powering with explicitly reduced base, identity, and
output of every multiplication. In Mathlib this carrier is noncomputable. -/
noncomputable def polyModPow {K : Type*} [CommRing K] (r a : K[X]) (e : ℕ) : K[X] :=
  binaryPowerWith (1 %ₘ r) (a %ₘ r) (fun x y => (x*y) %ₘ r) e

/-- The divisibility contract consumed by P06; this proof does not evaluate a^e. -/
theorem polyModPow_correct {K : Type*} [CommRing K] (r a : K[X]) (e : ℕ) :
    r ∣ polyModPow r a e - a ^ e := by
  apply AdjoinRoot.mk_eq_mk.mp
  unfold polyModPow
  have hred (x : K[X]) : AdjoinRoot.mk r (x %ₘ r) = AdjoinRoot.mk r x :=
    AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub x r)
  calc
    _ = AdjoinRoot.mk r (a %ₘ r) ^ e :=
      binaryPowerWith_image _ _ _ (AdjoinRoot.mk r)
        ((hred 1).trans (map_one _)) (fun x y => (hred (x*y)).trans (map_mul _ _ _)) e
    _ = _ := by rw [hred, map_pow]

/-- Every stored state meets this bound: both bases and every multiplication
output satisfy it. The strict degree formulation includes modulus 1. -/
theorem polyModPow_degree_lt {K : Type*} [CommRing K] [Nontrivial K]
    (r a : K[X]) (e : ℕ) (hm : r.Monic) :
    (polyModPow r a e).degree < r.degree :=
  binaryPowerWith_closed (fun z : K[X] => z.degree < r.degree) _ _ _
    (degree_modByMonic_lt _ hm) (degree_modByMonic_lt _ hm)
    (fun _ _ _ _ => degree_modByMonic_lt _ hm) e

/-- Instantiation of the full distinct-degree theorem with polynomial-level
modular powering. This supplies the hpow argument, not a dense machine. -/
theorem ddf_polyModPow_correct {p : ℕ} [Fact p.Prime] (r : (ZMod p)[X])
    (hm : r.Monic) (hs : r.Separable) :
    DDFSpec r 1 (ddfLoop polyModPow r.natDegree 1 r (polyModPow r (X %ₘ r) p)) :=
  ddf_start_correct polyModPow (fun r a e _ => polyModPow_correct r a e) r hm hs

/-- Use one unary p-th power on the original modulus for the whole block.
Only the gcd input and quotient shrink. In particular, the recursion never
passes its shrinking polynomial to the power implementation. -/
noncomputable def ddfFixed {p : ℕ} [Fact p.Prime] (F : (ZMod p)[X])
    (powerF : (ZMod p)[X] → (ZMod p)[X]) : List (DDFBlock p) :=
  ddfLoop (fun _ x _ => powerF x) F.natDegree 1 F (powerF (X %ₘ F))

private theorem ddfFixed_loop_eq_polyModPow {p : ℕ} [Fact p.Prime]
    (F : (ZMod p)[X]) (powerF : (ZMod p)[X] → (ZMod p)[X])
    (hpow : ∀ x : (ZMod p)[X], x.degree < F.degree →
      (powerF x).degree < F.degree ∧ F ∣ powerF x - x^p)
    (fuel d : ℕ) (r u v : (ZMod p)[X]) (hrF : r ∣ F)
    (hpos : 0 < d) (hm : r.Monic) (hs : r.Separable)
    (hmin : ∀ g : (ZMod p)[X], Irreducible g → g ∣ r → d ≤ g.natDegree)
    (du : u.degree < F.degree)
    (hu : frobeniusResidueInvariant d F u) (hv : frobeniusResidueInvariant d r v) :
    ddfLoop (fun _ x _ => powerF x) fuel d r u = ddfLoop polyModPow fuel d r v := by
  induction fuel generalizing d r u v with
  | zero => rfl
  | succ fuel ih =>
    by_cases hstop : 2*d > r.natDegree
    · simp only [ddfLoop, ite_eq_left hstop]
    let a := normalize (EuclideanDomain.gcd r (v - X))
    let b := r /ₘ a
    have Hfixed := degree_selection_gcd_of_congruent r (u - X) hm
      (frobenius_residue_test_congruence (frobenius_residue_shrink hrF hu))
    have Hold := degree_selection_gcd_of_congruent r (v - X) hm
      (frobenius_residue_test_congruence hv)
    have G : normalize (EuclideanDomain.gcd r (u - X)) =
        normalize (EuclideanDomain.gcd r (v - X)) := Hfixed.trans Hold.symm
    obtain ⟨_, hb, hab, _, hbs, _, hnext⟩ :=
      degree_selection_computed_step r v hpos hm hs hmin hv
    change b.Monic at hb
    change a*b = r at hab
    change b.Separable at hbs
    change (∀ g : (ZMod p)[X], Irreducible g → g ∣ b → d+1 ≤ g.natDegree) at hnext
    have hbd : b ∣ r := ⟨a, by simpa only [mul_comm] using hab.symm⟩
    obtain ⟨du', huPow⟩ := hpow u du
    have hu' : frobeniusResidueInvariant (d+1) F (powerF u) :=
      frobenius_residue_step dvd_rfl hu huPow
    have hv' : frobeniusResidueInvariant (d+1) b (polyModPow b v p) :=
      frobenius_residue_step hbd hv (polyModPow_correct b v p)
    have Tail := ih (d+1) b (powerF u) (polyModPow b v p) (hbd.trans hrF)
      (Nat.succ_pos d) hb hbs hnext du' hu' hv'
    simp only [ddfLoop, ite_eq_right hstop, G]
    change (if a = 1 then ddfLoop (fun _ x _ => powerF x) fuel (d+1) b (powerF u)
      else (d,a) :: ddfLoop (fun _ x _ => powerF x) fuel (d+1) b (powerF u)) =
      (if a = 1 then ddfLoop polyModPow fuel (d+1) b (polyModPow b v p)
      else (d,a) :: ddfLoop polyModPow fuel (d+1) b (polyModPow b v p))
    rw [Tail]

/-- The fixed-modulus caller returns the same ordered blocks as the existing
shrinking-modulus caller. Its power port needs correctness only at exponent
p and only on reduced inputs modulo the original F. -/
theorem ddf_fixed_eq_polyModPow {p : ℕ} [Fact p.Prime] (F : (ZMod p)[X])
    (powerF : (ZMod p)[X] → (ZMod p)[X]) (hpow : ∀ x : (ZMod p)[X], x.degree < F.degree →
      (powerF x).degree < F.degree ∧ F ∣ powerF x - x^p)
    (hm : F.Monic) (hs : F.Separable) :
    ddfFixed F powerF = ddfLoop polyModPow F.natDegree 1 F (polyModPow F (X %ₘ F) p) := by
  obtain ⟨D, Pow⟩ := hpow (X %ₘ F) (degree_modByMonic_lt _ hm)
  have U : frobeniusResidueInvariant 1 F (powerF (X %ₘ F)) :=
    frobenius_residue_step dvd_rfl (frobenius_residue_base F) Pow
  have V : frobeniusResidueInvariant 1 F (polyModPow F (X %ₘ F) p) :=
    frobenius_residue_step dvd_rfl (frobenius_residue_base F) (polyModPow_correct F (X %ₘ F) p)
  unfold ddfFixed
  exact ddfFixed_loop_eq_polyModPow F powerF hpow F.natDegree 1 F _ _
    dvd_rfl (by decide) hm hs (fun g hg _ => hg.natDegree_pos) D U V

theorem ddf_fixed_correct {p : ℕ} [Fact p.Prime] (F : (ZMod p)[X])
    (powerF : (ZMod p)[X] → (ZMod p)[X]) (hpow : ∀ x : (ZMod p)[X], x.degree < F.degree →
      (powerF x).degree < F.degree ∧ F ∣ powerF x - x^p)
    (hm : F.Monic) (hs : F.Separable) :
    DDFSpec F 1 (ddfFixed F powerF) := by
  rw [ddf_fixed_eq_polyModPow F powerF hpow hm hs]
  exact ddf_polyModPow_correct F hm hs

-- Tiny kernel-evaluated checks of value, zero exponent, and operation count.
example : binaryPowerWithCount (1 : ℕ) 2 (· * ·) 13 = (8192, 5) := by decide
example : binaryPowerWithCount (1 : ℕ) 7 (· * ·) 0 = (1, 0) := by decide
example : binaryPowerWithCount (1 : ℕ) 7 (· * ·) 1 = (7, 0) := by decide

end PrimeFieldFactorization
