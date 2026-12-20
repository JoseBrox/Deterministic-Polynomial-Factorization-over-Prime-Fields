module

public import FactorizationAlgebra.CyclicCoverMarks
public import Mathlib.Algebra.Polynomial.BigOperators

/-! Exact finite Hermite columns for a graph subscheme of the actual Kummer
chart. The graph over K[X]/(h) may be thick; no split or squarefree
assumption on h is needed. A general finite ideal need not be a graph. -/
@[expose] public section

open scoped Polynomial BigOperators
open Polynomial
namespace FactorizationAlgebra.CyclicCoverMarks.GraphHermite
noncomputable section

variable {K : Type*} [Field K] {m : ℕ}

abbrev Rows (K : Type*) [Field K] (m : ℕ) := K[X] × (Fin m → K[X])

/-- The normalized coefficient tuple for the rank-(m+1) affine chart. -/
def chartValue (F : K[X]) (v : Rows K m) : Chart F (m+1) :=
  AdjoinRoot.of _ v.1 + ∑ j : Fin m,
    AdjoinRoot.of _ (v.2 j) * yCoord F (m+1) ^ (j.val+1)

/-- The actual monic cover equation supplies all normalized rows: they are
a coordinate system on the full affine chart, not only a selected subspace. -/
def chartCoordinateEquiv (F : K[X]) : Rows K m ≃ Chart F (m+1) :=
  let hm : (equation F (m+1)).Monic := monic_X_pow_sub_C _ (Nat.succ_ne_zero _)
  let e := finCongr (show (equation F (m+1)).natDegree = m+1 from natDegree_X_pow_sub_C F)
  (Fin.consEquiv (fun _ : Fin (m+1) => K[X])).trans
    (((AdjoinRoot.powerBasis' hm).basis.reindex e).equivFun.symm.toEquiv)

theorem chartCoordinateEquiv_apply (F : K[X]) (v : Rows K m) :
    chartCoordinateEquiv F v = chartValue F v := by
  let hm : (equation F (m+1)).Monic := monic_X_pow_sub_C _ (Nat.succ_ne_zero _)
  let e := finCongr (show (equation F (m+1)).natDegree = m+1 from natDegree_X_pow_sub_C F)
  change (((AdjoinRoot.powerBasis' hm).basis.reindex e).equivFun.symm
    (Fin.cons v.1 v.2)) = _
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_succ]
  have hb (j : Fin (m+1)) : ((AdjoinRoot.powerBasis' hm).basis.reindex e) j =
      yCoord F (m+1) ^ j.val := by
    calc
      _ = (AdjoinRoot.powerBasis' hm).basis (e.symm j) :=
        Module.Basis.reindex_apply _ _ _
      _ = (AdjoinRoot.powerBasis' hm).gen ^ ((e.symm j).val) :=
        (AdjoinRoot.powerBasis' hm).basis_eq_pow _
      _ = _ := rfl
  simp only [hb, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero,
    Algebra.smul_def, AdjoinRoot.algebraMap_eq, mul_one, Fin.val_succ, chartValue]

/-- Real quotient of the affine chart at the graph, not an evaluation oracle. -/
def graphQuotient (F h s : K[X]) (hs : h ∣ s^(m+1) - F) :
    Chart F (m+1) →+* AdjoinRoot h :=
  AdjoinRoot.lift (AdjoinRoot.mk h) (AdjoinRoot.mk h s) (by
    simp only [equation, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    rw [← map_pow, ← map_sub]
    exact AdjoinRoot.mk_eq_zero.mpr hs)

/-- Monic-reduced powers form the nondiagonal entries of the Hermite matrix. -/
def residues (h s : K[X]) (j : Fin m) : K[X] := s^(j.val+1) %ₘ h

def correction (h s : K[X]) (n : Fin m → K[X]) : K[X] :=
  ∑ j, n j * residues h s j

/-- Column zero is h. Column j+1 is Y^(j+1) - (s^(j+1) mod h). -/
def columns (h s : K[X]) (u : Rows K m) : Rows K m :=
  (h * u.1 - correction h s u.2, u.2)

/-- The only division in the multiplier decoder. -/
def decode (h s : K[X]) (v : Rows K m) : Rows K m :=
  ((v.1 + correction h s v.2) /ₘ h, v.2)

private theorem quotient_residue (h s : K[X]) (j : Fin m) :
    AdjoinRoot.mk h (residues h s j) = AdjoinRoot.mk h s ^ (j.val+1) := by
  have H := congrArg (AdjoinRoot.mk h) (modByMonic_add_div (s^(j.val+1)) h)
  simpa only [residues, map_add, map_mul, AdjoinRoot.mk_self, zero_mul,
    add_zero, map_pow] using H

private theorem quotient_chart (F h s : K[X]) (hs : h ∣ s^(m+1) - F)
    (v : Rows K m) :
    graphQuotient F h s hs (chartValue F v) =
      AdjoinRoot.mk h (v.1 + correction h s v.2) := by
  simp only [chartValue, graphQuotient, yCoord, correction, map_add, map_sum,
    map_mul, map_pow, AdjoinRoot.lift_of, AdjoinRoot.lift_root, quotient_residue]

private theorem decode_degree (h s : K[X]) (hm : h.Monic) (v : Rows K m)
    (L : ℕ) (h0 : v.1.natDegree ≤ L) (hn : ∀ j, (v.2 j).natDegree ≤ L) :
    (decode h s v).1.natDegree ≤ L := by
  unfold decode
  dsimp only
  rw [natDegree_divByMonic _ hm]
  apply Nat.sub_le_of_le_add
  apply natDegree_add_le_of_degree_le (h0.trans (Nat.le_add_right L _))
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact natDegree_mul_le_of_le (hn j) (natDegree_modByMonic_le _ hm)

/-- On an actual graph stratum, finite-ideal membership is equivalent to
an exact expansion, unique even among unbounded coordinates. Every decoded
multiplier has X-degree at most the largest original numerator-row degree.
The forward implication computes the displayed decoder, not a basis oracle. -/
theorem graph_columns_exact_bounded
    (F h s : K[X]) (hm : h.Monic) (hs : h ∣ s^(m+1) - F)
    (v : Rows K m) (L : ℕ) (h0 : v.1.natDegree ≤ L)
    (hn : ∀ j, (v.2 j).natDegree ≤ L) :
    graphQuotient F h s hs (chartValue F v) = 0 ↔
      columns h s (decode h s v) = v ∧
      (∀ u, columns h s u = v → u = decode h s v) ∧
      (decode h s v).1.natDegree ≤ L ∧ ∀ j, ((decode h s v).2 j).natDegree ≤ L := by
  rw [quotient_chart, AdjoinRoot.mk_eq_zero]
  let T := v.1 + correction h s v.2
  constructor
  · intro hd
    have H := modByMonic_add_div T h
    rw [(modByMonic_eq_zero_iff_dvd hm).mpr hd, zero_add] at H
    have he : columns h s (decode h s v) = v := by
      refine Prod.ext ?_ ?_
      swap
      · rfl
      change h * (T /ₘ h) - correction h s v.2 = v.1
      rw [H]
      exact add_sub_cancel_right _ _
    refine ⟨he, ?_, decode_degree h s hm v L h0 hn, hn⟩
    intro u hu
    have hu₂ := congrArg Prod.snd hu
    change u.2 = v.2 at hu₂
    have hu₁ := congrArg Prod.fst hu
    change h * u.1 - correction h s u.2 = v.1 at hu₁
    rw [hu₂] at hu₁
    refine Prod.ext ?_ ?_
    swap
    · exact hu₂
    exact mul_left_cancel₀ hm.ne_zero ((sub_eq_iff_eq_add.mp hu₁).trans H.symm)
  · rintro ⟨he, _⟩
    have he₁ := congrArg Prod.fst he
    change h * (T /ₘ h) - correction h s v.2 = v.1 at he₁
    exact ⟨T /ₘ h, (sub_eq_iff_eq_add.mp he₁).symm⟩

/-- Intrinsic version for any affine chart element. Finite membership gives
unique bounded coordinates in the actual chart, not only a relation between
tuples. -/
theorem graph_ideal_unique_bounded
    (F h s : K[X]) (hm : h.Monic) (hs : h ∣ s^(m+1) - F)
    (g : Chart F (m+1)) (L : ℕ)
    (h0 : ((chartCoordinateEquiv F).symm g).1.natDegree ≤ L)
    (hn : ∀ j, (((chartCoordinateEquiv F).symm g).2 j).natDegree ≤ L) :
    graphQuotient F h s hs g = 0 ↔
      ∃ u : Rows K m, chartValue F (columns h s u) = g ∧
        (∀ w, chartValue F (columns h s w) = g → w = u) ∧
        u.1.natDegree ≤ L ∧ ∀ j, (u.2 j).natDegree ≤ L := by
  let v : Rows K m := (chartCoordinateEquiv F).symm g
  have E : chartValue F v = g := by
    rw [← chartCoordinateEquiv_apply, Equiv.apply_symm_apply]
  have C (w : Rows K m) : chartValue F (columns h s w) = g ↔ columns h s w = v := by
    rw [← E, ← chartCoordinateEquiv_apply, ← chartCoordinateEquiv_apply, Equiv.apply_eq_iff_eq]
  have H := graph_columns_exact_bounded F h s hm hs v L h0 hn
  rw [E] at H
  constructor
  · intro hg
    obtain ⟨he, hu, hd, hn'⟩ := H.mp hg
    exact ⟨decode h s v, (C _).mpr he, fun w hw => hu w ((C _).mp hw), hd, hn'⟩
  · rintro ⟨u, hU, _⟩
    rw [← hU, quotient_chart, AdjoinRoot.mk_eq_zero]
    change h ∣ h * u.1 - correction h s u.2 + correction h s u.2
    rw [sub_add_cancel]
    exact dvd_mul_right _ _


end
end FactorizationAlgebra.CyclicCoverMarks.GraphHermite
