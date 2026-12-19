module

public import FactorizationAlgebra.ModularPower
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace PrimeFieldFactorization.QuadraticConductorSymbol
open Polynomial

abbrev Pair := Nat × Nat

/-- For the integral basis, omega obeys omega² − T omega + N = 0. -/
noncomputable def poly (q T N : Nat) : (ZMod q)[X] :=
  X^2 + (C (-(T : ZMod q)) * X + C (N : ZMod q))

abbrev A (q T N : Nat) := AdjoinRoot (poly q T N)

noncomputable def linear (q : Nat) (x : Pair) : (ZMod q)[X] :=
  C (x.1 : ZMod q) + C (x.2 : ZMod q) * X

noncomputable def image (q T N : Nat) (x : Pair) : A q T N :=
  AdjoinRoot.mk (poly q T N) (linear q x)

def reduced (q : Nat) (x : Pair) : Prop := x.1 < q ∧ x.2 < q

/-- The caller can compute negN once. Six syntactic natural multiplications
and two remainders per call; no quotient inversion. -/
def mulPacked (q T negN : Nat) (x y : Pair) : Pair :=
  let v := x.2*y.2
  ((x.1*y.1+negN*v)%q, (x.1*y.2+x.2*y.1+T*v)%q)

def negN (q N : Nat) : Nat := (q-N%q)%q

theorem negN_cast (q N : Nat) (hq : 0 < q) :
    (negN q N : ZMod q) = -(N : ZMod q) := by
  rw [negN, ZMod.natCast_mod]
  apply eq_neg_of_add_eq_zero_left
  rw [← ZMod.natCast_mod N q, ← Nat.cast_add]
  rw [Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ hq)), ZMod.natCast_self]

theorem image_eq (q T N : Nat) (x : Pair) :
    image q T N x = (x.1 : A q T N) + (x.2 : A q T N) * AdjoinRoot.root (poly q T N) := by
  simp [image, linear, AdjoinRoot.mk_X]

theorem root_relation (q T N : Nat) :
    AdjoinRoot.root (poly q T N)^2 =
      (T : A q T N) * AdjoinRoot.root (poly q T N) - (N : A q T N) := by
  have h : AdjoinRoot.mk (poly q T N) (poly q T N) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr (dvd_refl _)
  change AdjoinRoot.mk (poly q T N)
    (X^2 + (C (-(T : ZMod q)) * X + C (N : ZMod q))) = 0 at h
  simp only [map_add, map_pow, map_mul, map_neg, AdjoinRoot.mk_X,
    map_natCast] at h
  linear_combination h

theorem packed_correct (q T N : Nat) (hq : 0 < q) (x y : Pair) :
    image q T N (mulPacked q T (negN q N) x y) = image q T N x * image q T N y := by
  let z := AdjoinRoot.root (poly q T N)
  have hn : (negN q N : A q T N) = -(N : A q T N) := by
    have hh := congrArg (algebraMap (ZMod q) (A q T N)) (negN_cast q N hq)
    simpa only [map_natCast, map_neg] using hh
  have hm (n : Nat) : ((n%q : Nat) : A q T N) = n := by
    have hh := congrArg (algebraMap (ZMod q) (A q T N)) (ZMod.natCast_mod n q)
    simpa only [map_natCast] using hh
  rw [image_eq, image_eq, image_eq]
  simp only [mulPacked, hm, Nat.cast_add, Nat.cast_mul, hn]
  change _ = (↑x.1 + ↑x.2*z)*(↑y.1+↑y.2*z)
  have h := root_relation q T N
  change z^2 = (T : A q T N)*z-(N : A q T N) at h
  linear_combination -(x.2 : A q T N)*(y.2 : A q T N)*h

theorem packed_reduced {q : Nat} (hq : 0 < q) (T c : Nat) (x y : Pair) :
    reduced q (mulPacked q T c x y) := ⟨Nat.mod_lt _ hq, Nat.mod_lt _ hq⟩

private theorem lin_degree (q : Nat) (x : Pair) : (linear q x).degree ≤ 1 :=
  degree_add_le_of_degree_le (degree_C_le.trans (by simp)) (degree_C_mul_X_le _)

private theorem poly_degree (q T N : Nat) [Fact q.Prime] : (poly q T N).degree = 2 := by
  have hh : (C (-(T : ZMod q)) * X + C (N : ZMod q)).degree ≤ 1 :=
    degree_add_le_of_degree_le (degree_C_mul_X_le _) (degree_C_le.trans (by simp))
  unfold poly
  rw [degree_add_eq_left_of_degree_lt]
  · simp
  · exact hh.trans_lt (by simp)

private theorem poly_monic (q T N : Nat) [Fact q.Prime] : (poly q T N).Monic := by
  apply monic_X_pow_add
  exact (degree_add_le_of_degree_le (degree_C_mul_X_le _)
    (degree_C_le.trans (by exact_mod_cast Nat.zero_le 1))).trans_lt (by exact_mod_cast Nat.one_lt_succ_succ 0)

theorem image_injective_reduced (q T N : Nat) [Fact q.Prime] (x y : Pair)
    (hx : reduced q x) (hy : reduced q y) (h : image q T N x = image q T N y) : x = y := by
  have hm := poly_monic q T N
  have hx' := (modByMonic_eq_self_iff hm).mpr
    ((lin_degree q x).trans_lt (by rw [poly_degree]; decide))
  have hy' := (modByMonic_eq_self_iff hm).mpr
    ((lin_degree q y).trans_lt (by rw [poly_degree]; decide))
  have hh := modByMonic_eq_of_dvd_sub hm (AdjoinRoot.mk_eq_mk.mp h)
  rw [hx', hy'] at hh
  apply Prod.ext
  · have h0 := congrArg (fun f : (ZMod q)[X] => f.coeff 0) hh
    have h1 : (x.1 : ZMod q) = (y.1 : ZMod q) := by simpa [linear, coeff_mul_X] using h0
    simpa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] using
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
  · have h0 := congrArg (fun f : (ZMod q)[X] => f.coeff 1) hh
    have h1 : (x.2 : ZMod q) = (y.2 : ZMod q) := by simpa [linear, coeff_mul_X] using h0
    simpa [Nat.mod_eq_of_lt hx.2, Nat.mod_eq_of_lt hy.2] using
      (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1

def powPair (q T c : Nat) (x : Pair) (e : Nat) : Pair × Nat :=
  binaryPowerWithCount (1,0) x (mulPacked q T c) e

theorem powPair_correct (q T N : Nat) (hq : 0 < q) (x : Pair) (e : Nat) :
    image q T N (powPair q T (negN q N) x e).1 = (image q T N x)^e := by
  unfold powPair
  rw [binaryPowerWithCount_value]
  exact binaryPowerWith_image _ _ _ (image q T N) (by simp [image_eq])
    (packed_correct q T N hq) e

theorem powPair_reduced {q : Nat} (hq : 1 < q) (T c : Nat)
    (x : Pair) (hx : reduced q x) (e : Nat) :
    reduced q (powPair q T c x e).1 := by
  unfold powPair
  rw [binaryPowerWithCount_value]
  exact binaryPowerWith_closed (reduced q) _ _ _ ⟨hq, by omega⟩ hx
    (fun a b _ _ => packed_reduced (by omega) T c a b) e

theorem powPair_cost (q T c : Nat) (x : Pair) (e : Nat) :
    (powPair q T c x e).2 ≤ 2*e.log2 :=
  binaryPowerWithCount_le_log _ _ _ _

def gate (q r : Nat) (denUnit : Bool) : Prop :=
  1 < q ∧ 1 < r ∧ (q-1)%r = 0 ∧ denUnit = true

instance (q r : Nat) (denUnit : Bool) : Decidable (gate q r denUnit) := by
  unfold gate; infer_instance

/-- Site-independent symbol at an already prepared candidate. Unit evidence
and prior prime/split/exclusion rows come from the caller. -/
def probe (q r T N : Nat) (denUnit : Bool) (a b : Pair) : Bool × Nat :=
  if gate q r denUnit then
    let c := negN q N
    let e := (q-1)/r
    let x := powPair q T c a e
    let y := powPair q T c b e
    (decide (x.1 ≠ y.1), x.2+y.2)
  else (false,0)

theorem probe_correct (q r T N : Nat) [Fact q.Prime] (denUnit : Bool) (a b : Pair)
    (ha : reduced q a) (hb : reduced q b) (β : A q T N)
    (hβ : image q T N a = β * image q T N b)
    (hu : denUnit = true → IsUnit (image q T N b)) :
    (probe q r T N denUnit a b).1 = true ↔
      gate q r denUnit ∧ β^((q-1)/r) ≠ 1 := by
  by_cases hg : gate q r denUnit
  · have hq := hg.1
    have hu' := (hu hg.2.2.2).pow ((q-1)/r)
    have he : (powPair q T (negN q N) a ((q-1)/r)).1 =
        (powPair q T (negN q N) b ((q-1)/r)).1 ↔ β^((q-1)/r) = 1 := by
      have hh : (powPair q T (negN q N) a ((q-1)/r)).1 =
          (powPair q T (negN q N) b ((q-1)/r)).1 ↔
          (image q T N a)^((q-1)/r) = (image q T N b)^((q-1)/r) := by
        rw [← powPair_correct q T N (by omega) a, ← powPair_correct q T N (by omega) b]
        exact ⟨congrArg (image q T N), image_injective_reduced q T N _ _
          (powPair_reduced hq T _ a ha _) (powPair_reduced hq T _ b hb _)⟩
      rw [hh, hβ, mul_pow]
      constructor
      · intro h
        apply hu'.mul_right_cancel
        simpa only [one_mul] using h
      · intro h
        rw [h, one_mul]
    simp [probe, hg, he]
  · simp [probe, hg]

theorem probe_cost (q r T N : Nat) (denUnit : Bool) (a b : Pair) :
    (probe q r T N denUnit a b).2 ≤ 4*((q-1)/r).log2 := by
  unfold probe
  split
  · change (powPair q T (negN q N) a ((q-1)/r)).2 +
        (powPair q T (negN q N) b ((q-1)/r)).2 ≤ _
    have ha := powPair_cost q T (negN q N) a ((q-1)/r)
    have hb := powPair_cost q T (negN q N) b ((q-1)/r)
    omega
  · simp

theorem probe_guard_failure (q r T N : Nat) (denUnit : Bool) (a b : Pair)
    (h : ¬ gate q r denUnit) : probe q r T N denUnit a b = (false,0) := by
  simp [probe,h]

/-- A per-candidate upper bound under paid primitive tariffs. Header pays for
guards (including the authenticated unit flag), reductions/read and comparison,
and binary control. Packed multiplications are the counted calls, not tape steps. -/
theorem conditional_tariff (q r T N : Nat) (denUnit : Bool) (a b : Pair)
    (head pack : Nat) :
    head + (probe q r T N denUnit a b).2 * pack ≤
      head + (4*((q-1)/r).log2)*pack :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (probe_cost q r T N denUnit a b)) _

example : probe 7 3 1 1 true (0,1) (1,0) = (true,2) := by decide
example : probe 7 3 1 1 true (1,0) (1,0) = (false,2) := by decide
example : probe 7 3 1 1 false (0,1) (4,1) = (false,0) := by decide
example : probe 13 3 0 1 true (1,1) (1,0) = (true,4) := by decide
example : probe 7 5 1 1 true (0,1) (1,0) = (false,0) := by decide


end PrimeFieldFactorization.QuadraticConductorSymbol
