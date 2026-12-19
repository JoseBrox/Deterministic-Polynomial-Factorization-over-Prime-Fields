module

public import FactorizationAlgebra.PoolingOrbit
public import Mathlib.FieldTheory.SplittingField.Construction

@[expose] public section

open scoped BigOperators
open Polynomial UniqueFactorizationMonoid

namespace PrimeFieldFactorization

/-- In the splitting field of a positive-degree monic squarefree block, the
normalized irreducible factors and their distinct finite root sets provide
the proof-only certificate used by the pooling block endpoint. -/
theorem pooling_block_split_certificate {p d : ℕ} [Fact p.Prime]
    (h : (ZMod p)[X]) (hm : h.Monic) (hsq : Squarefree h) (hpos : 0 < h.natDegree)
    (hdegree : ∀ f : (ZMod p)[X], f.Monic → Irreducible f → f ∣ h → f.natDegree = d) :
    ∃ (s : Finset (ZMod p)[X]) (nodes : s → Finset h.SplittingField),
      s.Nonempty ∧
      (h.natDegree = Fintype.card s * d) ∧
      (h = ∏ i : s, (i : (ZMod p)[X])) ∧
      (∀ i : s, (i : (ZMod p)[X]).Monic ∧ Irreducible (i : (ZMod p)[X]) ∧
        (i : (ZMod p)[X]).natDegree = d) ∧
      (∀ i : s, (nodes i).Nonempty) ∧
      (↑(Finset.univ : Finset s) : Set s).PairwiseDisjoint nodes ∧
      (∀ i : s, (i : (ZMod p)[X]).map (algebraMap (ZMod p) h.SplittingField) =
        poolingNodal (nodes i)) := by
  classical
  let s := (normalizedFactors h).toFinset
  let L := h.SplittingField
  let φ : ZMod p →+* L := algebraMap _ _
  let f (i : s) : (ZMod p)[X] := i.val
  let nodes (i : s) := ((f i).map φ).roots.toFinset
  have hn : (normalizedFactors h).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hsq
  have hval : s.val = normalizedFactors h :=
    (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr hn)
  have hfac' : h = s.prod id := by
    rw [← Finset.prod_val, hval]
    simpa [hm.leadingCoeff] using (leadingCoeff_mul_prod_normalizedFactors h).symm
  have hfac : h = ∏ i : s, f i :=
    hfac'.trans (Finset.prod_attach s id).symm
  have hnonempty : s.Nonempty := by
    by_contra hn'
    have hz : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn'
    have he : h = 1 := by
      rwa [hz, Finset.prod_empty] at hfac'
    simp [he] at hpos
  have hfactor (i : s) : Irreducible (f i) ∧ (f i).Monic ∧ f i ∣ h :=
    (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp i.property)
  have hsplit (i : s) : ((f i).map φ).Splits :=
    (SplittingField.splits h).of_dvd (hm.map φ).ne_zero (map_dvd (Polynomial.mapRingHom φ) (hfactor i).2.2)
  have hsep' (i : s) : ((f i).map φ).Separable :=
    (PerfectField.separable_of_irreducible (hfactor i).1).map
  have hcard : h.natDegree = Fintype.card s * d := by
    calc
      _ = (∏ i : s, f i).natDegree := congrArg natDegree hfac
      _ = ∑ i : s, (f i).natDegree :=
        natDegree_prod_of_monic _ _ (fun i _ => (hfactor i).2.1)
      _ = ∑ _ : s, d := Finset.sum_congr rfl fun i _ =>
        hdegree _ (hfactor i).2.1 (hfactor i).1 (hfactor i).2.2
      _ = _ := by simp
  refine ⟨s, nodes, hnonempty, hcard, hfac, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨(hfactor i).2.1, (hfactor i).1, hdegree _ (hfactor i).2.1 (hfactor i).1 (hfactor i).2.2⟩
  · intro i
    have hc : (nodes i).card = (f i).natDegree := by
      change ((f i).map φ).roots.toFinset.card = _
      rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsep' i)),
        ← (hsplit i).natDegree_eq_card_roots, (hfactor i).2.1.natDegree_map]
    exact Finset.card_pos.mp (hc.symm ▸ (hfactor i).1.natDegree_pos)
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    have hcop : IsCoprime (f i) (f j) := by
      rcases (hfactor i).1.isCoprime_or_dvd (f j) with hc | hdiv
      · exact hc
      · exfalso
        apply hij
        apply Subtype.ext
        exact eq_of_monic_of_associated (hfactor i).2.1 (hfactor j).2.1
          ((hfactor i).1.associated_of_dvd (hfactor j).1 hdiv)
    have hroot (r : s) (hr : x ∈ nodes r) : ((f r).map φ).eval x = 0 :=
      (mem_roots ((hfactor r).2.1.map φ).ne_zero).mp (Multiset.mem_toFinset.mp hr)
    have hc := (hcop.map (Polynomial.mapRingHom φ)).map (Polynomial.evalRingHom x)
    change IsCoprime (((f i).map φ).eval x) (((f j).map φ).eval x) at hc
    rw [hroot i hxi, hroot j hxj] at hc
    exact not_isUnit_zero (hc.isUnit_of_dvd dvd_rfl)
  · intro i
    have hv : (nodes i).val = ((f i).map φ).roots :=
      (Multiset.toFinset_val _).trans (Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots (hsep' i)))
    change (f i).map φ = poolingNodal (nodes i)
    unfold poolingNodal
    rw [← Finset.prod_map_val, hv]
    exact (hsplit i).eq_prod_roots_of_monic ((hfactor i).2.1.map φ)

end PrimeFieldFactorization
