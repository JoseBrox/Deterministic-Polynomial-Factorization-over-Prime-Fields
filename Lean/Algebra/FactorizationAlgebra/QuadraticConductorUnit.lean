module

public import FactorizationAlgebra.QuadraticConductorSymbol

@[expose] public section

namespace PrimeFieldFactorization.QuadraticConductorUnit
open Polynomial QuadraticConductorSymbol

/-- Site-independent norm for the basis w² − T w + N = 0. -/
def normWord (q T N : Nat) (x : Pair) : Nat :=
  (x.1*x.1 + (T%q)*(x.1*x.2) + (N%q)*(x.2*x.2)) % q

def denUnit (q T N : Nat) (x : Pair) : Bool := decide (normWord q T N x ≠ 0)

noncomputable def conj (q T N : Nat) : A q T N →+* A q T N :=
  AdjoinRoot.lift (algebraMap (ZMod q) (A q T N))
    ((T : A q T N) - AdjoinRoot.root (poly q T N)) (by
      let z := AdjoinRoot.root (poly q T N)
      change (X^2 + (C (-(T : ZMod q)) * X + C (N : ZMod q))).eval₂
        (algebraMap (ZMod q) (A q T N)) ((T : A q T N)-z) = 0
      rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C]
      simp only [map_neg, map_natCast]
      have h := root_relation q T N
      change z^2 = (T : A q T N)*z-(N : A q T N) at h
      linear_combination h)

theorem conj_root (q T N : Nat) :
    conj q T N (AdjoinRoot.root (poly q T N)) =
      (T : A q T N)-AdjoinRoot.root (poly q T N) :=
  AdjoinRoot.lift_root _

theorem conj_natCast (q T N u : Nat) :
    conj q T N (u : A q T N) = u := map_natCast _ _

theorem conjugate_product (q T N : Nat) (x : Pair) :
    image q T N x * conj q T N (image q T N x) =
      algebraMap (ZMod q) (A q T N) (normWord q T N x : ZMod q) := by
  let z := AdjoinRoot.root (poly q T N)
  have h := root_relation q T N
  change z^2 = (T : A q T N)*z-(N : A q T N) at h
  simp only [image_eq, map_add, map_mul, conj_root, normWord,
    ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, map_natCast]
  change (↑x.1 + ↑x.2*z)*(↑x.1 + ↑x.2*(↑T-z)) = _
  linear_combination -(x.2 : A q T N)^2*h

private theorem quotient_nontrivial (q T N : Nat) [Fact q.Prime] :
    Nontrivial (A q T N) := by
  have hp := (Fact.out : Nat.Prime q).two_le
  have he : (0 : A q T N) ≠ 1 := by
    intro h
    have hh : image q T N (0,0) = image q T N (1,0) := by simpa [image_eq] using h
    have hc := image_injective_reduced q T N _ _ ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ hh
    exact (by decide : (0 : Nat) ≠ 1) (congrArg Prod.fst hc)
  exact ⟨⟨0,1,he⟩⟩

theorem unit_iff_norm_nonzero (q T N : Nat) [Fact q.Prime] (x : Pair) :
    IsUnit (image q T N x) ↔ normWord q T N x ≠ 0 := by
  have _ : Nontrivial (A q T N) := quotient_nontrivial q T N
  have hp := (Fact.out : Nat.Prime q).pos
  constructor
  · intro hu hz
    have hn := hu.mul (hu.map (conj q T N))
    rw [conjugate_product, hz, Nat.cast_zero, map_zero] at hn
    exact not_isUnit_zero hn
  · intro hn
    have hz : (normWord q T N x : ZMod q) ≠ 0 := by
      intro he
      have hh := (ZMod.natCast_eq_natCast_iff' (normWord q T N x) 0 q).mp (by simpa using he)
      have hl : normWord q T N x < q := Nat.mod_lt _ hp
      exact hn (by simpa only [Nat.mod_eq_of_lt hl, Nat.zero_mod] using hh)
    have hu := (isUnit_iff_ne_zero.mpr hz).map (algebraMap (ZMod q) (A q T N))
    rw [← conjugate_product] at hu
    exact isUnit_of_mul_isUnit_left hu

theorem denUnit_correct (q T N : Nat) [Fact q.Prime] (x : Pair) :
    denUnit q T N x = true ↔ IsUnit (image q T N x) := by
  rw [unit_iff_norm_nonzero]
  simp [denUnit]

/-- Same symbol test with its previously external unit assertion discharged. -/
def guardedProbe (q r T N : Nat) (a b : Pair) : Bool × Nat :=
  probe q r T N (denUnit q T N b) a b

theorem guardedProbe_correct (q r T N : Nat) [Fact q.Prime] (a b : Pair)
    (ha : reduced q a) (hb : reduced q b) (β : A q T N)
    (hβ : image q T N a = β * image q T N b) :
    (guardedProbe q r T N a b).1 = true ↔
      (1 < q ∧ 1 < r ∧ (q-1)%r = 0 ∧ IsUnit (image q T N b)) ∧
        β^((q-1)/r) ≠ 1 := by
  rw [guardedProbe, probe_correct q r T N _ a b ha hb β hβ (denUnit_correct q T N b).mp]
  simp only [gate, denUnit_correct]

theorem guardedProbe_cost (q r T N : Nat) (a b : Pair) :
    (guardedProbe q r T N a b).2 ≤ 4*((q-1)/r).log2 :=
  probe_cost q r T N _ a b

example : denUnit 5 1 0 (0,1) = false := by decide
example : denUnit 5 1 0 (1,1) = true := by decide
example : denUnit 2 0 1 (1,1) = false := by decide
example : denUnit 2 0 1 (0,1) = true := by decide
example : guardedProbe 7 3 1 1 (0,1) (4,1) = (false,0) := by decide

end PrimeFieldFactorization.QuadraticConductorUnit
