module

public import FactorizationAlgebra.RetainedLevelPairWindow
public import Mathlib.FieldTheory.Finite.GaloisField

/-! The proof-side coefficient fields of the prescribed window
schedule. The embedding transports the old primitive root itself;
this module does not construct an executable field representation. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.ScheduledField

open LevelPairWindow (depth depth_le_iff windowDegree)

/-- The ceiling index is monotone, including the initial plateau. -/
theorem depth_mono {e n : ℕ} (hn : 0 < n) : Monotone (fun i => depth i e n) := by
  intro i j hij
  exact (depth_le_iff hn).2 (hij.trans ((depth_le_iff hn).1 le_rfl))

/-- One step cannot jump over a window. -/
theorem depth_adjacent {e n : ℕ} (hn : 0 < n) (i : ℕ) :
    depth (i+1) e n = depth i e n ∨ depth (i+1) e n = depth i e n + 1 := by
  have hlo : depth i e n ≤ depth (i+1) e n := depth_mono (e := e) hn (Nat.le_succ i)
  have hhi : depth (i+1) e n ≤ depth i e n + 1 := by
    apply (depth_le_iff hn).2
    have hb := (depth_le_iff hn (ell := i) (e := e) (v := depth i e n)).1 le_rfl
    rw [Nat.mul_succ]
    omega
  omega

/-- Exact factor of a later window, not merely a bound on its size. -/
theorem degree_factor {p q i j : ℕ} (hq : 1 < q) (hij : i ≤ j) :
    windowDegree p q j = windowDegree p q i *
      q^(depth j (orderOf (p : ZMod q)) (q-1) - depth i (orderOf (p : ZMod q)) (q-1)) := by
  let e := orderOf (p : ZMod q)
  have h := depth_mono (e := e) (n := q-1) (by omega) hij
  change e*q^depth j e (q-1) = e*q^depth i e (q-1) * (q^(depth j e (q-1) - depth i e (q-1)))
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le h]

theorem degree_dvd {p q i j : ℕ} (hq : 1 < q) (hij : i ≤ j) :
    windowDegree p q i ∣ windowDegree p q j :=
  ⟨_, degree_factor hq hij⟩

theorem degree_pos {p q ell : ℕ} (hq : 1 < q) (hp : IsUnit (p : ZMod q)) :
    0 < windowDegree p q ell := by
  obtain ⟨u,hu⟩ := hp
  have he : 0 < orderOf (p : ZMod q) := by
    rw [← hu,orderOf_units]
    exact orderOf_pos u
  exact Nat.mul_pos he (pow_pos (by omega) _)

section Fields

variable {p q i j : ℕ} [Fact p.Prime]

/-- A concrete mathematical choice for the scheduled field. -/
abbrev At (p q ell : ℕ) [Fact p.Prime] := GaloisField p (windowDegree p q ell)

theorem finrank_at (hq : 1 < q) (hp : IsUnit (p : ZMod q)) :
    Module.finrank (ZMod p) (At p q j) = windowDegree p q j :=
  GaloisField.finrank p (n := windowDegree p q j) (degree_pos hq hp).ne'

variable {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- A supplied old field embeds if its actual degree divides the
prescribed degree. This does not assume the degree only from the
order of one root of unity. -/
noncomputable def embed (hq : 1 < q) (hp : IsUnit (p : ZMod q))
    (hdiv : Module.finrank (ZMod p) K ∣ windowDegree p q j) :
    K →ₐ[ZMod p] At p q j :=
  (FiniteField.nonempty_algHom_of_finrank_dvd ((finrank_at (j := j) hq hp).symm ▸ hdiv)).some

/-- Transport the exact same old field into any later window. -/
noncomputable def advance (hq : 1 < q) (hp : IsUnit (p : ZMod q)) (hij : i ≤ j)
    (hold : Module.finrank (ZMod p) K = windowDegree p q i) : K →ₐ[ZMod p] At p q j :=
  embed hq hp (hold.symm ▸ degree_dvd hq hij)

theorem advance_primitive (hq : 1 < q) (hp : IsUnit (p : ZMod q)) (hij : i ≤ j)
    (hold : Module.finrank (ZMod p) K = windowDegree p q i)
    (ζ : K) (hζ : IsPrimitiveRoot ζ q) :
    IsPrimitiveRoot (advance hq hp hij hold ζ) q :=
  hζ.map_of_injective (advance hq hp hij hold).injective

/-- The `K`-algebra structure is the actual selected embedding. -/
noncomputable abbrev advanceAlgebra (hq : 1 < q) (hp : IsUnit (p : ZMod q)) (hij : i ≤ j)
    (hold : Module.finrank (ZMod p) K = windowDegree p q i) : Algebra K (At p q j) :=
  (advance hq hp hij hold).toAlgebra

theorem advance_map (hq : 1 < q) (hp : IsUnit (p : ZMod q)) (hij : i ≤ j)
    (hold : Module.finrank (ZMod p) K = windowDegree p q i) (x : K) :
    let _ := advanceAlgebra hq hp hij hold
    algebraMap K (At p q j) x = advance hq hp hij hold x := rfl

theorem advance_tower (hq : 1 < q) (hp : IsUnit (p : ZMod q)) (hij : i ≤ j)
    (hold : Module.finrank (ZMod p) K = windowDegree p q i) :
    let _ := advanceAlgebra hq hp hij hold
    IsScalarTower (ZMod p) K (At p q j) := by
  let _ := advanceAlgebra hq hp hij hold
  exact IsScalarTower.of_algebraMap_eq' (RingHom.ext_zmod _ _)

/-- The exact relative field degree in this tower. In particular an
adjacent step has relative degree one or q, by `depth_adjacent`. -/
theorem advance_finrank (hq : 1 < q) (hp : IsUnit (p : ZMod q)) (hij : i ≤ j)
    (hold : Module.finrank (ZMod p) K = windowDegree p q i) :
    let _ := advanceAlgebra hq hp hij hold
    Module.finrank K (At p q j) =
      q^(depth j (orderOf (p : ZMod q)) (q-1) - depth i (orderOf (p : ZMod q)) (q-1)) := by
  let _ := advanceAlgebra hq hp hij hold
  let _ := advance_tower hq hp hij hold
  have h := Module.finrank_mul_finrank (ZMod p) K (At p q j)
  rw [hold,finrank_at hq hp] at h
  exact Nat.eq_of_mul_eq_mul_left (degree_pos (ell := i) hq hp) (h.trans (degree_factor hq hij))

end Fields
end PrimeFieldFactorization.RiemannRoch.ScheduledField
