module

public import FactorizationAlgebra.RetainedNewtonNeighbors

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.ExactMonic
open PrimeFieldFactorization.ExactMonic.VaryingCell
open PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonCellProjection

open AcquiredNeighbors NewtonNeighbors

variable {p : ℕ} [Fact p.Prime]

def valency (g : (F p)[X]) : ℕ := (g.natDegree-1)/2

noncomputable def selectedRows (D : Bi p) (g : (F p)[X]) :=
  rows D g (valency g)

noncomputable def selectedCell (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree) :
    (AdjoinRoot g)[X] :=
  cell D g hm hp (valency g)

noncomputable def parent (g : (F p)[X]) : (AdjoinRoot g)[X] :=
  g.map (AdjoinRoot.of g)

/-- The nontriviality witness is used only in the proof decoder. -/
noncomputable def selectedModel (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree)
    (hv : 0 < valency g) :
    CoeffModel (R := AdjoinRoot (selectedCell D g hm hp))
      (ops (quotientOps (baseOps (F p)) g.natDegree g.coeff) (selectedRows D g)) :=
  haveI : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [degree_eq_natDegree hm.ne_zero]
    exact_mod_cast hp.ne')
  model (acquiredBase g hm hp) hv (selectedRows D g)

theorem selectedModel_read (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree)
    (hv : 0 < valency g) (w : Fin (valency g) → Fin g.natDegree → F p) :
    (selectedModel D g hm hp hv).read w =
      AdjoinRoot.mk (selectedCell D g hm hp) (readVector (acquiredBase g hm hp) w) := by
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [degree_eq_natDegree hm.ne_zero]
    exact_mod_cast hp.ne')
  exact model_read (acquiredBase g hm hp) hv _ w

/-- Roots of the original split square-free chart separate its reduced
coefficients. Used only in proof; no mark is selected by the projection. -/
theorem base_eval_injective {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    (a b : AdjoinRoot g)
    (he : ∀ t (ht : g.IsRoot t), markSpecialization g t ht a = markSpecialization g t ht b) : a = b := by
  let r := AdjoinRoot.modByMonicHom G.monic a
  let s := AdjoinRoot.modByMonicHom G.monic b
  have ha : AdjoinRoot.mk g r = a := AdjoinRoot.mk_leftInverse _ _
  have hb : AdjoinRoot.mk g s = b := AdjoinRoot.mk_leftInverse _ _
  have gn : g ≠ 1 := fun e => by rw [e,natDegree_one] at hp; omega
  have hdeg (x : AdjoinRoot g) : (AdjoinRoot.modByMonicHom G.monic x).natDegree < g.natDegree := by
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective x
    rw [AdjoinRoot.modByMonicHom_mk]
    exact natDegree_modByMonic_lt _ G.monic gn
  have hr : r = s := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ g.roots.toFinset
    · intro t hmem
      have ht := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hmem)
      have H := he t ht
      rwa [← ha,← hb,mark_specialization_mk,mark_specialization_mk] at H
    · rw [G.root_card,max_lt_iff]
      exact ⟨hdeg a,hdeg b⟩
  rw [← ha,← hb,hr]

/-- A single divisibility bridge: test the claimed polynomial at the
actual outgoing roots in each fibre, commute monic remainder with
coefficient specialization, and use injective base evaluation. -/
theorem cell_dvd_of_vanishes {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (Q : (AdjoinRoot g)[X])
    (hvan : ∀ t (ht : g.IsRoot t) u, u ∈ neighbors D g t →
      (Q.map (markSpecialization g t ht)).IsRoot u) :
    selectedCell D g G.monic hp ∣ Q := by
  let B := selectedCell D g G.monic hp
  have hb : B.Monic := (cell_monic_degree D g G.monic hp (valency g)).1
  apply (modByMonic_eq_zero_iff_dvd hb).mp
  ext i
  apply base_eval_injective G hp
  intro t ht
  let φ := markSpecialization g t ht
  have hprod : B.map φ = ∏ u ∈ neighbors D g t, (X-C u) :=
    regular_cell_specializes HA G hg hp hgp hc t ht
  have hdiv : B.map φ ∣ Q.map φ := by
    rw [hprod]
    apply Finset.prod_dvd_of_coprime
    · intro a _ b _ hab
      exact pairwise_coprime_X_sub_C (Function.injective_id : Function.Injective (id : F p → F p)) hab
    · intro u hu
      exact dvd_iff_isRoot.mpr (hvan t ht u hu)
  have he : (Q %ₘ B).map φ = 0 := by
    rw [map_modByMonic φ hb]
    exact (modByMonic_eq_zero_iff_dvd (hb.map φ)).mpr hdiv
  change φ ((Q %ₘ B).coeff i) = φ ((0 : (AdjoinRoot g)[X]).coeff i)
  rw [← coeff_map,he]
  simp

theorem parent_specializes (g : (F p)[X]) (t : F p) (ht : g.IsRoot t) :
    (parent g).map (markSpecialization g t ht) = g := by
  rw [parent,Polynomial.map_map]
  have H : (markSpecialization g t ht).comp (AdjoinRoot.of g) = RingHom.id (F p) := by
    ext x
    simp [markSpecialization]
  rw [H,Polynomial.map_id]

theorem selectedCell_dvd_parent {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) :
    selectedCell D g G.monic hp ∣ parent g := by
  apply cell_dvd_of_vanishes HA G hg hp hgp hc
  intro t ht u hu
  rw [parent_specializes]
  exact (mem_roots G.monic.ne_zero).mp
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hu).1)

/-- Restrict the same parent word using the acquired coefficient rows.
No lookup or selection of a scalar mark occurs on this path. -/
noncomputable def project (D : Bi p) (g : (F p)[X])
    (w : Fin g.natDegree → Fin g.natDegree → F p) :
    Fin (valency g) → Fin g.natDegree → F p :=
  projectWords (quotientOps (baseOps (F p)) g.natDegree g.coeff) (selectedRows D g) w

theorem project_exact {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (hm : 0 < valency g) (w : Fin g.natDegree → Fin g.natDegree → F p) :
    (selectedModel D g G.monic hp hm).read (project D g w) =
      childMap (parent g) (selectedCell D g G.monic hp) (selectedCell_dvd_parent HA G hg hp hgp hc)
        (AdjoinRoot.mk (parent g) (readVector (acquiredBase g G.monic hp) w)) := by
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [degree_eq_natDegree G.monic.ne_zero]
    exact_mod_cast hp.ne')
  rw [selectedModel_read,childMap_mk]
  exact projectWords_image _ (by unfold valency; omega) _ _

/-- Literal retained edge tensor, normalized by the established two
monic reductions. These are its exact bounded coefficient slots. -/
noncomputable def edgeWords (D : Bi p) (g : (F p)[X]) :
    Fin g.natDegree → Fin g.natDegree → F p :=
  fun i j => ((reduceTensor g (edgeTensor D)).coeff i).coeff j

theorem edgeWords_read (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree) :
    readVector (acquiredBase g hm hp) (edgeWords D g) =
      (reduceTensor g (edgeTensor D)).map (AdjoinRoot.mk g) := by
  have H := reduceTensor_bound hm (edgeTensor D)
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

/-- The bounded edge word is the original tensor's quotient element
before moving to the acquired child. No substitution by a proposed edge
predicate occurs in this handoff. -/
theorem project_original_edge {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (hm : 0 < valency g) :
    (selectedModel D g G.monic hp hm).read (project D g (edgeWords D g)) =
      childMap (parent g) (selectedCell D g G.monic hp) (selectedCell_dvd_parent HA G hg hp hgp hc)
        (tensorMap g (edgeTensor D)) := by
  rw [project_exact HA G hg hp hgp hc hm,edgeWords_read]
  exact congrArg (childMap (parent g) (selectedCell D g G.monic hp)
    (selectedCell_dvd_parent HA G hg hp hgp hc)) (tensorMap_reduceTensor G.monic _)

theorem mapped_edge_eval (D : Bi p) (g : (F p)[X]) (t u : F p) (ht : g.IsRoot t) :
    (((reduceTensor g (edgeTensor D)).map (AdjoinRoot.mk g)).map (markSpecialization g t ht)).eval u =
      atPair (reduceTensor g (edgeTensor D)) t u := by
  rw [Polynomial.map_map]
  have H : (markSpecialization g t ht).comp (AdjoinRoot.mk g) = evalRingHom t :=
    RingHom.ext fun r => mark_specialization_mk g r t ht
  rw [H]
  rfl

theorem cell_dvd_edge_sub_one {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) :
    selectedCell D g G.monic hp ∣ (reduceTensor g (edgeTensor D)).map (AdjoinRoot.mk g) - 1 := by
  apply cell_dvd_of_vanishes HA G hg hp hgp hc
  intro t ht u hu
  obtain ⟨hroot,hone⟩ := Finset.mem_filter.mp hu
  have hru := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hroot)
  change (((reduceTensor g (edgeTensor D)).map (AdjoinRoot.mk g) - 1).map
    (markSpecialization g t ht)).eval u = 0
  rw [Polynomial.map_sub,Polynomial.map_one,eval_sub,eval_one,mapped_edge_eval D g t u ht,
    reduceTensor_preserves_pair _ ht hru,hone,sub_self]

/-- First literal relative guard: the actual retained tensor, restricted
to its own acquired neighbor cell, compares equal to the canonical row
word for one. The Boolean test requires no selected native root. -/
noncomputable def edgeFlag (D : Bi p) (g : (F p)[X]) : Bool :=
  let a := quotientOps (baseOps (F p)) g.natDegree g.coeff
  let o := ops a (selectedRows D g)
  o.eq (project D g (edgeWords D g)) o.one

theorem edgeFlag_true {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (hm : 0 < valency g) : edgeFlag D g = true := by
  let M := selectedModel D g G.monic hp hm
  apply (M.eq_spec _ _).mpr
  rw [M.one_spec]
  rw [show M = selectedModel D g G.monic hp hm from rfl, project_exact HA G hg hp hgp hc hm,
    childMap_mk,edgeWords_read,← map_one (AdjoinRoot.mk _)]
  exact AdjoinRoot.mk_eq_mk.mpr (cell_dvd_edge_sub_one HA G hg hp hgp hc)

end PrimeFieldFactorization.NativePrimaryTournament.NewtonCellProjection
