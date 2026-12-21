module

public import FactorizationAlgebra.RetainedNewtonCellProjection
public import FactorizationAlgebra.ModularPower

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.ExactMonic
open PrimeFieldFactorization.ExactMonic.VaryingCell
open PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonCellCount

open AcquiredNeighbors NewtonCellProjection

variable {p : ℕ} [Fact p.Prime]

/-- Row contraction with the same reduced oriented edge. The slot indexed
by j is the coefficient of the outer power in that edge, reused at the
second mark. The trace supplies the first-mark moment for that same j. -/
noncomputable def tensor (D : Bi p) (g : (F p)[X]) : Bi p :=
  ∑ j ∈ Finset.range g.natDegree,
    C (degreeRep g (moment D g j)) * liftU ((reduceTensor g (edgeTensor D)).coeff j)

theorem tensor_coeff (D : Bi p) (g : (F p)[X]) (b i : ℕ) :
    ((tensor D g).coeff b).coeff i =
      ∑ j ∈ Finset.range g.natDegree,
        ((degreeRep g (moment D g j)).coeff i) * (((reduceTensor g (edgeTensor D)).coeff j).coeff b) := by
  simp only [tensor,finsetSum_coeff,coeff_C_mul,liftU,coeff_map,coeff_mul_C]

theorem tensor_bound (D : Bi p) {g : (F p)[X]} (hm : g.Monic) :
    TensorBound g (tensor D g) := by
  have B := reduceTensor_bound hm (edgeTensor D)
  refine ⟨?_,?_⟩
  · intro b hb
    ext i
    rw [tensor_coeff]
    rw [coeff_zero]
    apply Finset.sum_eq_zero
    intro j hj
    have H := B.2 j
    rw [coeff_eq_zero_of_degree_lt (H.trans_le (by exact_mod_cast hb)),mul_zero]
  · intro b
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro i hi
    rw [tensor_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    have H := degree_modByMonic_lt (moment D g j) hm
    rw [degree_eq_natDegree hm.ne_zero] at H
    exact mul_eq_zero_of_left (coeff_eq_zero_of_degree_lt (H.trans_le (by exact_mod_cast hi))) _

/-- The actual bounded coefficient slots of the contraction, without
enumerating marked points or constructing any intersection set. -/
noncomputable def words (D : Bi p) (g : (F p)[X]) : Fin g.natDegree → Fin g.natDegree → F p :=
  fun b i => (tensor D g).coeff b |>.coeff i

theorem words_read (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree) :
    readVector (acquiredBase g hm hp) (words D g) = (tensor D g).map (AdjoinRoot.mk g) := by
  have H := tensor_bound D hm
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [coeff_readVector,coeff_map]
  by_cases hi : i < g.natDegree
  · rw [dite_eq_left hi]
    apply acquiredBase_read
    rw [degree_eq_natDegree hm.ne_zero]
    exact H.2 i
  · rw [dite_eq_right hi,H.1 i (Nat.le_of_not_gt hi),map_zero]

theorem tensor_eval {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (tensor D g) t u = ((neighbors D g t ∩ neighbors D g u).card : F p) := by
  have expand (v : F p) (hv : g.IsRoot v) :
      (∑ j ∈ Finset.range g.natDegree, ((reduceTensor g (edgeTensor D)).coeff j).eval u * v^j) =
        atPair (edgeTensor D) u v := by
    rw [← reduceTensor_preserves_pair _ hu hv]
    change _ = (atT (reduceTensor g (edgeTensor D)) u).eval v
    rw [eval_eq_sum_range' (atT_natDegree_lt (reduceTensor_bound G.monic _) hp u)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [atT,coeff_map]
    rfl
  change pairHom t u (tensor D g) = _
  rw [tensor,map_sum]
  have term (j : ℕ) :
      pairHom t u (C (degreeRep g (moment D g j)) * liftU ((reduceTensor g (edgeTensor D)).coeff j)) =
        ∑ v ∈ neighbors D g t, ((reduceTensor g (edgeTensor D)).coeff j).eval u * v^j := by
    rw [map_mul,pairHom_liftU,show pairHom t u (C (degreeRep g (moment D g j))) =
      (degreeRep g (moment D g j)).eval t by simp [pairHom]]
    rw [degreeRep,eval_remainder_at_root _ ht,moment_eval HA G hg hp t ht,Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => mul_comm _ _
  simp only [term]
  rw [Finset.sum_comm]
  trans ∑ v ∈ neighbors D g t, (if v ∈ neighbors D g u then (1 : F p) else 0)
  · apply Finset.sum_congr rfl
    intro v hv
    have hvr := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hv).1)
    rw [expand v hvr]
    have binary : atPair (edgeTensor D) u v = 0 ∨ atPair (edgeTensor D) u v = 1 := by
      by_cases he : u = v
      · subst v
        exact Or.inl (primary_edge_diagonal HA (root_of_divisor hg hu))
      · exact (primary_edge_opposite HA (root_of_divisor hg hu) (root_of_divisor hg hvr) he).1
    have hvroot : v ∈ g.roots.toFinset := (Finset.mem_filter.mp hv).1
    rcases binary with hzero | hone
    · have hnot : v ∉ neighbors D g u := by simp [neighbors,hzero]
      rw [hzero,ite_eq_right hnot]
    · have hyes : v ∈ neighbors D g u := Finset.mem_filter.mpr ⟨hvroot,hone⟩
      rw [hone,ite_eq_left hyes]
  · rw [← Finset.sum_filter]
    rw [show (neighbors D g t).filter (· ∈ neighbors D g u) = neighbors D g t ∩ neighbors D g u by
      ext; simp]
    simp

/-- Move the same closure tensor to the acquired cell and then use the
bounded quotient's own binary multiplication and subtraction. -/
noncomputable def mask (D : Bi p) (g : (F p)[X]) : Fin (valency g) → Fin g.natDegree → F p :=
  let o := ops (quotientOps (baseOps (F p)) g.natDegree g.coeff) (selectedRows D g)
  o.sub o.one (binaryPowerWith o.one (project D g (words D g)) o.mul (p-1))

theorem project_read {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g) :
    (selectedModel D g G.monic hp hm).read (project D g (words D g)) =
      AdjoinRoot.mk (selectedCell D g G.monic hp) ((tensor D g).map (AdjoinRoot.mk g)) := by
  rw [project_exact HA G hg hp hgp hc hm,childMap_mk,words_read]

theorem mask_read {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g) :
    (selectedModel D g G.monic hp hm).read (mask D g) =
      1-(AdjoinRoot.mk (selectedCell D g G.monic hp) ((tensor D g).map (AdjoinRoot.mk g)))^(p-1) := by
  let M := selectedModel D g G.monic hp hm
  rw [mask,M.sub_spec,binaryPowerWith_image _ _ _ M.read M.one_spec M.mul_spec _,M.one_spec]
  rw [show M = selectedModel D g G.monic hp hm from rfl,project_read HA G hg hp hgp hc hm]

/-- Proof-only evaluation on a genuine outgoing mark of the acquired
cell. Neither this scalar pair nor its proof is supplied to the mask. -/
noncomputable def point {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (t u : F p) (ht : g.IsRoot t) (hu : u ∈ neighbors D g t) :
    AdjoinRoot (selectedCell D g G.monic hp) →+* F p :=
  AdjoinRoot.lift (markSpecialization g t ht) u (by
    rw [← eval_map,show (selectedCell D g G.monic hp).map (markSpecialization g t ht) =
      ∏ v ∈ neighbors D g t, (X-C v) from NewtonNeighbors.regular_cell_specializes HA G hg hp hgp hc t ht,
      eval_prod]
    exact Finset.prod_eq_zero hu (by simp))

theorem point_count {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (t u : F p) (ht : g.IsRoot t) (hu : u ∈ neighbors D g t) :
    point HA G hg hp hgp hc t u ht hu ((selectedModel D g G.monic hp hm).read (project D g (words D g))) =
      ((neighbors D g t ∩ neighbors D g u).card : F p) := by
  rw [project_read HA G hg hp hgp hc hm,point,AdjoinRoot.lift_mk,← eval_map,Polynomial.map_map]
  have H : (markSpecialization g t ht).comp (AdjoinRoot.mk g) = evalRingHom t :=
    RingHom.ext fun r => mark_specialization_mk g r t ht
  rw [H]
  exact tensor_eval HA G hg hp t u ht
    ((mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hu).1))

theorem point_mask {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (t u : F p) (ht : g.IsRoot t) (hu : u ∈ neighbors D g t) :
    point HA G hg hp hgp hc t u ht hu ((selectedModel D g G.monic hp hm).read (mask D g)) =
      if (neighbors D g t ∩ neighbors D g u).card=0 then 1 else 0 := by
  rw [mask_read HA G hg hp hgp hc hm,map_sub,map_one,map_pow,← project_read HA G hg hp hgp hc hm,
    point_count HA G hg hp hgp hc hm]
  let d := (neighbors D g t ∩ neighbors D g u).card
  change 1-(d:F p)^(p-1) = if d=0 then 1 else 0
  by_cases hd : d=0
  · rw [hd,Nat.cast_zero,zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt),sub_zero,ite_eq_left rfl]
  · have hsmall : d < p := by
      have hh : (neighbors D g t ∩ neighbors D g u) ⊆ g.roots.toFinset := by
        intro v hv
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).1
      exact (Finset.card_le_card hh).trans_lt (by rwa [G.root_card])
    have hn : (d:F p) ≠ 0 := by
      intro hz
      exact hd ((ZMod.natCast_eq_zero_iff d p).mp hz |> fun H => Nat.eq_zero_of_dvd_of_lt H hsmall)
    rw [ZMod.pow_card_sub_one_eq_one hn,sub_self,ite_eq_right hd]

end PrimeFieldFactorization.NativePrimaryTournament.NewtonCellCount
