module

public import FactorizationAlgebra.SquarefreeResidual
public import FactorizationAlgebra.PoolingNewton

@[expose] public section

namespace PrimeFieldFactorization

open Polynomial
open scoped BigOperators

/-- Monic gcd / exact monic quotient. No root enumeration in this operation. -/
noncomputable def poolingRadical {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) :
    (ZMod p)[X] :=
  f /ₘ normalize (EuclideanDomain.gcd f f.derivative)

private theorem pooling_multiplicity_le_degree {K : Type*} [Field K]
    {f q : K[X]} (hf : f ≠ 0) (hq : Irreducible q) :
    multiplicity q f ≤ f.natDegree := by
  have hd := (FiniteMultiplicity.of_prime_left hq.prime hf).pow_dvd_iff_le_multiplicity.mpr
    (le_refl (multiplicity q f))
  have hdeg := Polynomial.natDegree_le_of_dvd hd hf
  rw [Polynomial.natDegree_pow] at hdeg
  exact (Nat.le_mul_of_pos_left _ (Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hq))).trans (by simpa only [Nat.mul_comm] using hdeg)

/-- Below characteristic every positive irreducible multiplicity survives the gcd quotient. -/
theorem pooling_radical_spec {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
    (hf : f.Monic) (hdeg : f.natDegree < p) :
    let w := poolingRadical f
    w.Monic ∧ Squarefree w ∧ w ∣ f ∧ (∀ x, w.IsRoot x ↔ f.IsRoot x) := by
  dsimp only
  let s := squarefreeInitialize p f hf
  change s.w.Monic ∧ Squarefree s.w ∧ s.w ∣ f ∧ (∀ x, s.w.IsRoot x ↔ f.IsRoot x)
  refine ⟨s.w_monic, s.w_squarefree, ⟨s.c, s.reconstruct.symm⟩, ?_⟩
  intro x
  rw [← Polynomial.dvd_iff_isRoot, ← Polynomial.dvd_iff_isRoot]
  let q : (ZMod p)[X] := X - C x
  change q ∣ s.w ↔ q ∣ f
  have hq : Irreducible q := Polynomial.irreducible_X_sub_C x
  have htt (g : (ZMod p)[X]) (hg : g ≠ 0) :
      q ∣ g ↔ 1 ≤ multiplicity q g := by
    simpa only [pow_one] using
      ((FiniteMultiplicity.of_prime_left hq.prime hg).pow_dvd_iff_le_multiplicity
        (k := 1))
  rw [htt s.w s.w_monic.ne_zero, htt f hf.ne_zero, s.w_multiplicity q hq]
  have hlt : multiplicity q f < p := (pooling_multiplicity_le_degree hf.ne_zero hq).trans_lt hdeg
  constructor
  · intro hn
    by_contra! hz
    have hm : multiplicity q f = 0 := by omega
    rw [hm, ite_eq_left (dvd_zero _)] at hn
    omega
  · intro hp
    rw [ite_eq_right (fun hd => (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) hd))]

/-- A squarefree nonzero polynomial has no repeats in its multiset of base-field roots. -/
private theorem pooling_nodup_of_squarefree {K : Type*} [Field K]
    {f : K[X]} (hf : f ≠ 0) (hs : Squarefree f) : f.roots.Nodup := by
  classical
  apply Multiset.nodup_iff_count_le_one.mpr
  intro a
  rw [count_roots]
  by_contra! ha
  have hd := (Polynomial.le_rootMultiplicity_iff hf).mp (show 2 ≤ rootMultiplicity a f by omega)
  exact (Polynomial.irreducible_X_sub_C a).not_isUnit (hs _ (by simpa only [pow_two] using hd))

/-- The guarded Newton polynomial, after its exact monic gcd quotient, is the product
over the actual distinct scalar labels. The image is used only in this specification. -/
theorem pooling_radical_indexed_product {p : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ]
    (a : σ → ZMod p) (hcard : Fintype.card σ < p) :
    poolingRadical (∏ i : σ, (X - C (a i))) =
      ∏ x ∈ Finset.univ.image a, (X - C x) := by
  classical
  let f : (ZMod p)[X] := ∏ i : σ, (X - C (a i))
  let w := poolingRadical f
  have hf : f.Monic := monic_prod_X_sub_C a Finset.univ
  have hdeg : f.natDegree < p := by
    simpa only [f, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ] using hcard
  obtain ⟨hwm, hws, hwd, hwroot⟩ := pooling_radical_spec hf hdeg
  change w.Monic at hwm
  change Squarefree w at hws
  change w ∣ f at hwd
  change ∀ x, w.IsRoot x ↔ f.IsRoot x at hwroot
  have hfs : f.Splits := Splits.prod (fun i _ => Splits.X_sub_C (a i))
  have hwr : w.roots = (Finset.univ.image a).val := by
    apply (Multiset.Nodup.ext (pooling_nodup_of_squarefree hwm.ne_zero hws)
      (Finset.univ.image a).nodup).mpr
    intro x
    rw [Polynomial.mem_roots hwm.ne_zero, hwroot]
    change f.eval x = 0 ↔ x ∈ Finset.univ.image a
    simp only [f, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Finset.prod_eq_zero_iff, sub_eq_zero, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact exists_congr (fun _ => eq_comm)
  change w = _
  rw [(hfs.of_dvd hf.ne_zero hwd).eq_prod_roots_of_monic hwm, hwr]
  exact (Finset.prod_map_val _ _).symm

/-- End-to-end semantic Newton then gcd seam; this is not native execution or bit cost. -/
theorem pooling_newton_radical_exact {p b : ℕ} [Fact p.Prime] {σ : Type*} [Fintype σ]
    (a : σ → ZMod p) (S : ℕ → ZMod p) (hcard : Fintype.card σ = b) (hb : b < p)
    (hS : ∀ k, 0 < k → k ≤ b → S k = poolingPowerSum a k) :
    poolingRadical (poolingNewtonProduct S b) =
      ∏ x ∈ Finset.univ.image a, (X - C x) := by
  rw [pooling_newton_recovers_product a S hcard hb hS]
  exact pooling_radical_indexed_product a (hcard ▸ hb)

/-- The uniform degree guard cannot be extended to degree p: X^p loses its root. -/
theorem pooling_radical_at_characteristic (p : ℕ) [Fact p.Prime] :
    poolingRadical ((X : (ZMod p)[X]) ^ p) = 1 ∧
      ((X : (ZMod p)[X]) ^ p).IsRoot 0 ∧
      ¬ (poolingRadical ((X : (ZMod p)[X]) ^ p)).IsRoot 0 := by
  let f : (ZMod p)[X] := X ^ p
  have hf : f.Monic := monic_X.pow p
  have hder : f.derivative = 0 := by
    change derivative ((X : (ZMod p)[X]) ^ p) = 0
    simp [derivative_X_pow]
  have hquot : poolingRadical f = 1 := by
    rw [poolingRadical, hder, EuclideanDomain.gcd_zero_right, hf.normalize_eq_self]
    have h := modByMonic_add_div f f
    rw [modByMonic_self hf, zero_add] at h
    -- Cancel the original monic nonzero factor; avoid rewriting the divisor.
    exact mul_left_cancel₀ hf.ne_zero (h.trans (mul_one f).symm)
  change poolingRadical f = 1 ∧ f.IsRoot 0 ∧ ¬ (poolingRadical f).IsRoot 0
  rw [hquot]
  have hp : p.Prime := Fact.out
  simp [f, Polynomial.IsRoot, hp.ne_zero]

end PrimeFieldFactorization
