module

public import FactorizationAlgebra.RetainedNewtonCellNativeCount

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.ExactMonic PrimeFieldFactorization.ExactMonic.VaryingCell

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonCellBinaryPass

open AcquiredNeighbors NewtonCellProjection NewtonCellCount NewtonCellUniform NewtonCellNativeCount

variable {p : ℕ} [Fact p.Prime]

/-- Same DDᵀ tensor in the parent chart. Unlike the selected-cell mask,
this mask is not restricted to the outgoing neighbours until multiplied
by the original edge. -/
noncomputable def parentMask (D : Bi p) (g : (F p)[X]) : Bi p :=
  1-(tensor D g)^(p-1)

noncomputable def keepIndicator (D : Bi p) (g : (F p)[X]) : Bi p :=
  reduceTensor g (edgeTensor D * parentMask D g)

noncomputable def dropIndicator (D : Bi p) (g : (F p)[X]) : Bi p :=
  reduceTensor g (edgeTensor D-edgeTensor D * parentMask D g)

theorem parent_mask_projects {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g) :
    childMap (parent g) (selectedCell D g G.monic hp) (selectedCell_dvd_parent HA G hg hp hgp hc)
      (tensorMap g (parentMask D g)) = (selectedModel D g G.monic hp hm).read (mask D g) := by
  let f : AdjoinRoot (g.map (AdjoinRoot.of g)) →+* AdjoinRoot (selectedCell D g G.monic hp) :=
    childMap (parent g) (selectedCell D g G.monic hp) (selectedCell_dvd_parent HA G hg hp hgp hc)
  change f (tensorMap g (parentMask D g)) = _
  rw [parentMask,map_sub,map_one,map_pow,map_sub,map_one,map_pow,mask_read HA G hg hp hgp hc hm]
  have E : f (tensorMap g (tensor D g)) = AdjoinRoot.mk (selectedCell D g G.monic hp)
      ((tensor D g).map (AdjoinRoot.mk g)) :=
    childMap_mk (parent g) (selectedCell D g G.monic hp) _ _
  rw [E]

theorem indicator_sum (D : Bi p) {g : (F p)[X]} (hm : g.Monic) :
    tensorMap g (keepIndicator D g) + tensorMap g (dropIndicator D g) =
      tensorMap g (edgeTensor D) := by
  rw [keepIndicator,dropIndicator,tensorMap_reduceTensor hm,tensorMap_reduceTensor hm,map_sub]
  abel

theorem parent_mask_at {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p) (t u : F p)
    (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (parentMask D g) t u =
      if (neighbors D g t ∩ neighbors D g u).card=0 then 1 else 0 := by
  change pairHom t u (1-(tensor D g)^(p-1)) = _
  rw [map_sub,map_one,map_pow,show pairHom t u (tensor D g) = _ from tensor_eval HA G hg hp t u ht hu]
  let d := (neighbors D g t ∩ neighbors D g u).card
  change 1-(d:F p)^(p-1) = if d=0 then 1 else 0
  by_cases hd : d=0
  · rw [hd,Nat.cast_zero,zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt),sub_zero,ite_eq_left rfl]
  · have hb : (neighbors D g t ∩ neighbors D g u) ⊆ g.roots.toFinset :=
      fun x hx => (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
    have hs : d < p := (Finset.card_le_card hb).trans_lt (by rwa [G.root_card])
    have hn : (d:F p) ≠ 0 := fun hz =>
      hd (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff d p).mp hz) hs)
    rw [ZMod.pow_card_sub_one_eq_one hn,sub_self,ite_eq_right hd]

theorem indicator_values {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p) (t u : F p)
    (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (keepIndicator D g) t u = (if u ∈ kept true D g t then 1 else 0) ∧
    atPair (dropIndicator D g) t u = (if u ∈ kept false D g t then 1 else 0) := by
  rw [keepIndicator,dropIndicator,reduceTensor_preserves_pair _ ht hu,reduceTensor_preserves_pair _ ht hu]
  change pairHom t u (_ * _) = _ ∧ pairHom t u (_-_ * _) = _
  rw [map_mul,map_sub,map_mul,show pairHom t u (parentMask D g) = _ from parent_mask_at HA G hg hp hgp t u ht hu]
  have hr : u ∈ g.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots G.monic.ne_zero).mpr hu)
  have he : atPair (edgeTensor D) t u = 0 ∨ atPair (edgeTensor D) t u = 1 := by
    by_cases htu : t=u
    · subst u
      exact Or.inl (primary_edge_diagonal HA (root_of_divisor hg ht))
    · exact (primary_edge_opposite HA (root_of_divisor hg ht) (root_of_divisor hg hu) htu).1
  change atPair (edgeTensor D) t u * _ = _ ∧ atPair (edgeTensor D) t u - atPair (edgeTensor D) t u * _ = _
  rcases he with hz | ho
  · have H : u ∉ neighbors D g t := by simp [neighbors,hz]
    simp [hz,kept,NewtonCellSingleton.zeroMarks,H]
  · have H : u ∈ neighbors D g t := Finset.mem_filter.mpr ⟨hr,ho⟩
    rw [ho,one_mul]
    simp only [kept,ite_true,Bool.false_eq_true,ite_false,NewtonCellSingleton.zeroMarks,
      Finset.mem_filter,H,true_and]
    by_cases hd : (neighbors D g t ∩ neighbors D g u).card=0
    · rw [ite_eq_left hd,ite_eq_right (not_not_intro hd),sub_self]
    · rw [ite_eq_right hd,ite_eq_left hd,sub_zero]

theorem kept_add_dropped (D : Bi p) (g : (F p)[X]) (t : F p) :
    (kept true D g t).card + (kept false D g t).card = (neighbors D g t).card :=
  Finset.card_filter_add_card_filter_not (s := neighbors D g t) (fun u => (neighbors D g t ∩ neighbors D g u).card=0)

/-- If the native scan missed, the once-read native count polynomial is
constant, not merely pointwise equal modulo the characteristic. The
semantic witness root used here is not an algorithm input. -/
theorem skipped_count {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (hn : split true D g = none) :
    let k := ((countPoly true D g).coeff 0).val
    k ≤ valency g ∧ (∀ t, g.IsRoot t →
      (kept true D g t).card = k ∧ (kept false D g t).card = valency g-k) := by
  have hcard : 0 < g.roots.toFinset.card := by rwa [G.root_card]
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hcard
  have hrt := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp ht)
  let c := (kept true D g t).card
  have wall (u : F p) (hu : g.IsRoot u) : (kept true D g u).card = c := by
    by_contra he
    obtain ⟨x,hx⟩ := split_complete HA G hg hp hgp hc hm true ⟨u,t,hu,hrt,he⟩
    rw [hn] at hx
    cases hx
  have hcp : c < p := kept_card_lt G hgp true D t
  have hcv : c ≤ valency g :=
    (Finset.card_le_card (kept_subset true D g t)).trans_eq (NewtonNeighbors.regular_valency HA G hg hp hgp hc t hrt)
  have he : countPoly true D g = C (c : F p) := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ g.roots.toFinset
    · intro u hu
      have hru := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hu)
      rw [count_eval HA G hg hp hgp hc hm true u hru,wall u hru,eval_C]
    · rw [G.root_card,natDegree_C,Nat.max_zero]
      by_cases hz : countPoly true D g = 0
      · simpa [hz] using hp
      · apply (natDegree_lt_iff_degree_lt hz).mpr
        exact poly_degree_lt _ _
  dsimp only
  rw [he,coeff_C_zero,ZMod.val_natCast,Nat.mod_eq_of_lt hcp]
  refine ⟨hcv,?_⟩
  intro u hu
  refine ⟨wall u hu,?_⟩
  have hsum := kept_add_dropped D g u
  rw [wall u hu,NewtonNeighbors.regular_valency HA G hg hp hgp hc u hu] at hsum
  change c + (kept false D g u).card = valency g at hsum
  omega

theorem uniform_no_native {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (k : ℕ) (H : ∀ t, g.IsRoot t → (kept true D g t).card = k) :
    split true D g = none := by
  apply (scanLevels_none g (countPoly true D g) _).mpr
  intro j _hj he
  let d := levelFactor g (countPoly true D g) j
  let q := g /ₘ d
  let a := countPoly true D g-C (j : F p)
  have B := split_test_monic_gcd g a G.monic G.separable
  have P : ProperSplit g d q := properSplit_of_degree_test G.monic B.1 B.2.2.1 he.1 he.2
  have h' : (d ≠ 1 ∧ q ≠ 1) ↔
      (∃ t, g.IsRoot t ∧ a.IsRoot t) ∧ (∃ t, g.IsRoot t ∧ ¬a.IsRoot t) :=
    (split_test_endpoints g a G.monic G.splits G.separable).2.2
  obtain ⟨⟨t,ht,hzero⟩,⟨u,hu,hnzero⟩⟩ := h'.mp
    ⟨fun e => by have HH := P.leftPositive; change 0 < d.natDegree at HH; rw [e,natDegree_one] at HH; omega,
     fun e => by have HH := P.rightPositive; change 0 < q.natDegree at HH; rw [e,natDegree_one] at HH; omega⟩
  change ¬a.IsRoot u at hnzero
  apply hnzero
  change (countPoly true D g-C (j : F p)).IsRoot u
  have hEq : a.eval t = a.eval u := by
    rw [show a = countPoly true D g-C (j : F p) from rfl,eval_sub,eval_sub,eval_C,eval_C,
      count_eval HA G hg hp hgp hc hm true t ht,count_eval HA G hg hp hgp hc hm true u hu,H t ht,H u hu]
  exact hEq.symm.trans hzero

inductive Outcome (p : ℕ) where
  | native (hit : Hit p)
  | outer (keptDegree : ℕ) (on off : Bi p)
  | unchanged (keptDegree : ℕ)

/-- One binary refinement only: zero versus nonzero DDᵀ on the
original outgoing relation. No assertion about its separate nonzero
levels or about closure stability is made. -/
noncomputable def run (D : Bi p) (g : (F p)[X]) : Outcome p :=
  let a := countPoly true D g
  match scanLevels g a (List.range (valency g+1)) with
  | some r => .native r
  | none =>
    let k := (a.coeff 0).val
    if 0 < k ∧ k < valency g then .outer k (keepIndicator D g) (dropIndicator D g)
    else .unchanged k

theorem run_native (D : Bi p) (g : (F p)[X]) {r : Hit p} (h : split true D g = some r) :
    run D g = .native r := by
  unfold run
  dsimp only
  rw [show scanLevels g (countPoly true D g) (List.range (valency g+1)) = some r from h]

theorem run_on_miss (D : Bi p) (g : (F p)[X]) (h : split true D g = none) :
    run D g = if 0 < ((countPoly true D g).coeff 0).val ∧ ((countPoly true D g).coeff 0).val < valency g
      then .outer ((countPoly true D g).coeff 0).val (keepIndicator D g) (dropIndicator D g)
      else .unchanged ((countPoly true D g).coeff 0).val := by
  unfold run
  dsimp only
  rw [show scanLevels g (countPoly true D g) (List.range (valency g+1)) = none from h]

theorem outer_child_partition {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (hn : split true D g = none) :
    let k := ((countPoly true D g).coeff 0).val
    0 < k → k < valency g →
      UniformCut (selectedCell D g G.monic hp) (child true D g G.monic hp k)
        (child false D g G.monic hp (valency g-k)) := by
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [degree_eq_natDegree G.monic.ne_zero]
    exact_mod_cast hp.ne')
  dsimp only
  intro hk hkm
  let k := ((countPoly true D g).coeff 0).val
  have U := (skipped_count HA G hg hp hgp hc hm hn).2
  have hL : uniformFlag true D g k = true := (uniformFlag_iff HA G hg hp hgp hc true k).mpr
    ⟨hk,hkm,fun t ht => (U t ht).1⟩
  have hR : uniformFlag false D g (valency g-k) = true :=
    (uniformFlag_iff HA G hg hp hgp hc false _).mpr ⟨by omega,by omega,fun t ht => (U t ht).2⟩
  refine ⟨modulus_monic _ _,modulus_monic _ _,?_,?_,?_⟩
  · rw [show (child true D g G.monic hp k).natDegree=k from modulus_natDegree _ _]
    exact hk
  · rw [show (child false D g G.monic hp (valency g-k)).natDegree=valency g-k from modulus_natDegree _ _]
    omega
  · ext i
    apply base_eval_injective G hp
    intro t ht
    rw [← coeff_map,← coeff_map,Polynomial.map_mul,
      child_specializes HA G hg hp hgp hc true k hL t ht,
      child_specializes HA G hg hp hgp hc false (valency g-k) hR t ht,
      show (selectedCell D g G.monic hp).map (markSpecialization g t ht) =
        ∏ u ∈ neighbors D g t, (X-C u) from NewtonNeighbors.regular_cell_specializes HA G hg hp hgp hc t ht]
    exact congrArg (fun a : (F p)[X] => a.coeff i)
      (Finset.prod_filter_mul_prod_filter_not _ (fun u => (neighbors D g t ∩ neighbors D g u).card=0) _)

theorem unchanged_binary {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    {k : ℕ} (h : run D g = .unchanged k) :
    (k=0 ∨ k=valency g) ∧ ∀ t, g.IsRoot t →
      (kept true D g t).card=k ∧ (kept false D g t).card=valency g-k := by
  cases E : split true D g with
  | some r => rw [run_native D g E] at h; cases h
  | none =>
    rw [run_on_miss D g E] at h
    split at h
    · cases h
    · rename_i hn
      cases h
      have U := skipped_count HA G hg hp hgp hc hm E
      exact ⟨by have H := U.1; omega,U.2⟩

end PrimeFieldFactorization.NativePrimaryTournament.NewtonCellBinaryPass
