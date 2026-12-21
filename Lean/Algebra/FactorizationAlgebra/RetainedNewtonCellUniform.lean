module

public import FactorizationAlgebra.RetainedNewtonCellSingleton

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.ExactMonic
open PrimeFieldFactorization.ExactMonic.VaryingCell
open PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonCellUniform

open AcquiredNeighbors NewtonCellProjection NewtonCellCount
open NewtonCellSingleton (base momentWord contract contract_eval momentWord_eval zeroMarks)

variable {p : ℕ} [Fact p.Prime]

/-- Evaluation-side support only. False uses the complement of the same
zero-count mask; it does not recompute or replace the edge. -/
noncomputable def kept (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) (t : F p) :
    Finset (F p) :=
  if zeroSide then zeroMarks D g t
  else (neighbors D g t).filter fun u => (neighbors D g t ∩ neighbors D g u).card ≠ 0

theorem kept_subset (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) (t : F p) :
    kept zeroSide D g t ⊆ neighbors D g t := by
  cases zeroSide <;> simp [kept,zeroMarks,Finset.filter_subset]

/-- Literal coefficient word on the acquired relative chart. -/
noncomputable def selectedMask (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) :
    Fin (valency g) → Fin g.natDegree → F p :=
  let o := ops (base g) (selectedRows D g)
  if zeroSide then mask D g else o.sub o.one (mask D g)

theorem point_selectedMask {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (zeroSide : Bool) (t u : F p) (ht : g.IsRoot t) (hu : u ∈ neighbors D g t) :
    point HA G hg hp hgp hc t u ht hu ((selectedModel D g G.monic hp hm).read (selectedMask zeroSide D g)) =
      if u ∈ kept zeroSide D g t then 1 else 0 := by
  have E := point_mask HA G hg hp hgp hc hm t u ht hu
  let m : CoeffModel (R := AdjoinRoot (selectedCell D g G.monic hp)) (ops (base g) (selectedRows D g)) :=
    selectedModel D g G.monic hp hm
  let φ := point HA G hg hp hgp hc t u ht hu
  cases zeroSide
  · change φ (m.read ((ops (base g) (selectedRows D g)).sub (ops (base g) (selectedRows D g)).one (mask D g))) = _
    rw [m.sub_spec,m.one_spec,map_sub,map_one,show m = selectedModel D g G.monic hp hm from rfl,
      show φ = point HA G hg hp hgp hc t u ht hu from rfl,E]
    simp only [kept,Bool.false_eq_true,ite_false,Finset.mem_filter,hu,true_and]
    by_cases hz : (neighbors D g t ∩ neighbors D g u).card=0
    · rw [ite_eq_left hz,ite_eq_right (not_not_intro hz),sub_self]
    · rw [ite_eq_right hz,ite_eq_left hz,sub_zero]
  · change φ (m.read (mask D g)) = _
    rw [show m = selectedModel D g G.monic hp hm from rfl,
      show φ = point HA G hg hp hgp hc t u ht hu from rfl,E]
    simp [kept,zeroMarks,hu]

/-- Trace of U^j times the selected mask, by linearity. On the
complement side it is the existing full-row moment minus the trace
of the literal zero-count mask. -/
noncomputable def traceWord (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) (j : ℕ) :
    Fin g.natDegree → F p :=
  if zeroSide then contract D g j else (base g).sub (momentWord D g j) (contract D g j)

theorem traceWord_eval {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (zeroSide : Bool) (t : F p) (ht : g.IsRoot t) (j : ℕ) :
    markSpecialization g t ht ((acquiredBase g G.monic hp).read (traceWord zeroSide D g j)) =
      ∑ u ∈ kept zeroSide D g t, u^j := by
  cases zeroSide
  · let m : CoeffModel (R := AdjoinRoot g) (base g) := acquiredBase g G.monic hp
    change markSpecialization g t ht (m.read ((base g).sub (momentWord D g j) (contract D g j))) = _
    rw [m.sub_spec,map_sub,show m = acquiredBase g G.monic hp from rfl,
      momentWord_eval HA G hg hp t ht,contract_eval HA G hg hp hgp hc hm t ht,zeroMarks,kept]
    simp only [Bool.false_eq_true,ite_false]
    rw [← Finset.sum_filter_add_sum_filter_not (neighbors D g t)
      (fun u => (neighbors D g t ∩ neighbors D g u).card = 0) (fun u => u^j)]
    abel
  · exact contract_eval HA G hg hp hgp hc hm t ht j

theorem kept_card_lt {g : (F p)[X]} (G : SplitDomain g) (hgp : g.natDegree < p)
    (zeroSide : Bool) (D : Bi p) (t : F p) : (kept zeroSide D g t).card < p := by
  have H : kept zeroSide D g t ⊆ g.roots.toFinset := by
    intro u hu
    exact (Finset.mem_filter.mp (kept_subset zeroSide D g t hu)).1
  exact (Finset.card_le_card H).trans_lt (by rwa [G.root_card])

/-- Guard an actual degree-k proper subcell: it must be smaller and
nonempty, and the same count word must be the constant k. -/
noncomputable def uniformFlag (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) (k : ℕ) : Bool :=
  if 0 < k ∧ k < valency g then
    (base g).eq (traceWord zeroSide D g 0) (constantVec (baseOps (F p)) g.natDegree (k : F p))
  else false

theorem uniformFlag_iff {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (zeroSide : Bool) (k : ℕ) :
    uniformFlag zeroSide D g k = true ↔
      0 < k ∧ k < valency g ∧ ∀ t, g.IsRoot t → (kept zeroSide D g t).card = k := by
  by_cases hk : 0 < k ∧ k < valency g
  · have hm : 0 < valency g := by omega
    have hkp : k < p := by unfold valency at hk; omega
    let m : CoeffModel (R := AdjoinRoot g) (base g) := acquiredBase g G.monic hp
    rw [uniformFlag,ite_eq_left hk,m.eq_spec]
    have H (t : F p) (ht : g.IsRoot t) :
        markSpecialization g t ht (m.read (traceWord zeroSide D g 0)) = ((kept zeroSide D g t).card : F p) := by
      simpa only [pow_zero,Finset.sum_const,nsmul_eq_mul,mul_one] using traceWord_eval HA G hg hp hgp hc hm zeroSide t ht 0
    have C (t : F p) (ht : g.IsRoot t) :
        markSpecialization g t ht (m.read (constantVec (baseOps (F p)) g.natDegree (k : F p))) = (k : F p) := by
      change markSpecialization g t ht
        (AdjoinRoot.mk g (readVector (baseModel (F p)) (constantVec _ _ _))) = _
      rw [readVector_constant _ _ hp,mark_specialization_mk,eval_C]
      rfl
    constructor
    · intro he
      refine ⟨hk.1,hk.2,?_⟩
      intro t ht
      have E := H t ht
      rw [he,C t ht] at E
      have e := (ZMod.natCast_eq_natCast_iff' (kept zeroSide D g t).card k p).mp E.symm
      simpa only [Nat.mod_eq_of_lt (kept_card_lt G hgp zeroSide D t),Nat.mod_eq_of_lt hkp] using e
    · intro hc'
      apply base_eval_injective G hp
      intro t ht
      rw [H t ht,C t ht,hc'.2.2 t ht]
  · rw [uniformFlag,ite_eq_right hk]
    constructor
    · intro he
      cases he
    · intro he
      exact False.elim (hk ⟨he.1,he.2.1⟩)

/-- Exact ordinary coefficient representatives of the bounded trace words. -/
noncomputable def tracePoly (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) (j : ℕ) : (F p)[X] :=
  readVector (baseModel (F p)) (traceWord zeroSide D g j)

noncomputable def lower (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) (j : ℕ) : (F p)[X] :=
  ((-1)^j * NewtonNeighbors.reducedNewton g (tracePoly zeroSide D g) j) %ₘ g

noncomputable def rows (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) (k : ℕ) :
    Fin k → Fin g.natDegree → F p :=
  fun i j => (lower zeroSide D g (k-i.val)).coeff j

noncomputable def child (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree)
    (k : ℕ) : (AdjoinRoot g)[X] :=
  modulus (acquiredBase g hm hp) (rows zeroSide D g k)

theorem child_coeff_below (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) (hm : g.Monic)
    (hp : 0 < g.natDegree) {k i : ℕ} (hi : i < k) :
    (child zeroSide D g hm hp k).coeff i = AdjoinRoot.mk g (lower zeroSide D g (k-i)) := by
  rw [child,modulus_coeff,monicWords,ite_eq_right (Nat.ne_of_lt hi),ExactMonic.cut,dite_eq_left hi]
  exact acquiredBase_read _ _ _ _ (degree_modByMonic_lt _ hm)

private theorem checked_coeff (s : ℕ → F p) (k i : ℕ) (hi : i < k) :
    (poolingNewtonProduct s k).coeff i = (-1)^(k-i) * newtonElementary s (k-i) := by
  have hk : k-i ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
  have hC : (-1 : (F p)[X]) = C (-1 : F p) := by rw [map_neg,map_one]
  rw [poolingNewtonProduct,finsetSum_coeff,Finset.sum_eq_single_of_mem (k-i) hk]
  · have he : k - (k-i)=i := by omega
    rw [hC,← map_pow,← mul_assoc,← map_mul,C_mul_X_pow_eq_monomial,coeff_monomial,he]
    simp
  · intro j hj hne
    have hjm : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne' : i ≠ k-j := by omega
    rw [hC,← map_pow,← mul_assoc,← map_mul,C_mul_X_pow_eq_monomial,coeff_monomial]
    simp [hne']

theorem child_specializes {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (zeroSide : Bool) (k : ℕ) (hflag : uniformFlag zeroSide D g k = true)
    (t : F p) (ht : g.IsRoot t) :
    (child zeroSide D g G.monic hp k).map (markSpecialization g t ht) =
      ∏ u ∈ kept zeroSide D g t, (X-C u) := by
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [degree_eq_natDegree G.monic.ne_zero]
    exact_mod_cast hp.ne')
  obtain ⟨hk, hkm, hcount⟩ := (uniformFlag_iff HA G hg hp hgp hc zeroSide k).mp hflag
  have hkp : k < p := by unfold valency at hkm; omega
  let s := fun j => (tracePoly zeroSide D g j).eval t
  let N := kept zeroSide D g t
  have hN : Fintype.card ↥N = k := (Fintype.card_coe N).trans (hcount t ht)
  have hMom (j : ℕ) (_hj : 0 < j) (_hjk : j ≤ k) :
      s j = poolingPowerSum (fun u : ↥N => (u:F p)) j := by
    change (tracePoly zeroSide D g j).eval t = _
    rw [← mark_specialization_mk g _ t ht,show AdjoinRoot.mk g (tracePoly zeroSide D g j) =
      (acquiredBase g G.monic hp).read (traceWord zeroSide D g j) by rfl,
      traceWord_eval HA G hg hp hgp hc (by omega) zeroSide t ht]
    exact (Finset.sum_attach N (fun u => u^j)).symm
  have P : poolingNewtonProduct s k = ∏ u ∈ N, (X-C u) :=
    (pooling_newton_recovers_product (fun u : ↥N => (u:F p)) s hN hkp hMom).trans
      (Finset.prod_attach N (fun (u:F p) => X-C u))
  rw [← P]
  have hm : (child zeroSide D g G.monic hp k).Monic := modulus_monic _ _
  have hdeg : (child zeroSide D g G.monic hp k).natDegree = k := modulus_natDegree _ _
  have hmono : (poolingNewtonProduct s k).Monic := by rw [P]; exact monic_prod_X_sub_C id N
  have deg : (poolingNewtonProduct s k).natDegree = k := by
    rw [P,natDegree_prod]
    · simp [N,hcount t ht]
    · intro u _
      exact (monic_X_sub_C _).ne_zero
  have hgMON := hm.map (markSpecialization g t ht)
  have hgDEG := (hm.natDegree_map (markSpecialization g t ht)).trans hdeg
  ext i
  by_cases hi : i < k
  · rw [coeff_map,child_coeff_below _ _ _ _ _ hi,mark_specialization_mk,
      lower,eval_remainder_at_root _ ht,eval_mul,eval_pow,eval_neg,eval_one,
      NewtonNeighbors.reducedNewton_eval _ _ _ ht,checked_coeff s k i hi]
  · by_cases he : i=k
    · subst i
      exact (hgDEG ▸ hgMON.coeff_natDegree).trans (deg ▸ hmono.coeff_natDegree).symm
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hgDEG]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [deg]; omega)]

theorem child_dvd {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (zeroSide : Bool) (k : ℕ) (hflag : uniformFlag zeroSide D g k = true) :
    child zeroSide D g G.monic hp k ∣ selectedCell D g G.monic hp := by
  let B := child zeroSide D g G.monic hp k
  let P := selectedCell D g G.monic hp
  have hb : B.Monic := modulus_monic _ _
  apply (modByMonic_eq_zero_iff_dvd hb).mp
  ext i
  apply base_eval_injective G hp
  intro t ht
  let φ := markSpecialization g t ht
  have hdiv : B.map φ ∣ P.map φ := by
    rw [show B.map φ = ∏ u ∈ kept zeroSide D g t, (X-C u) from
      child_specializes HA G hg hp hgp hc zeroSide k hflag t ht,
      show P.map φ = ∏ u ∈ neighbors D g t, (X-C u) from
        NewtonNeighbors.regular_cell_specializes HA G hg hp hgp hc t ht]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (kept_subset zeroSide D g t)
  have he : (P %ₘ B).map φ = 0 := by
    rw [map_modByMonic φ hb]
    exact (modByMonic_eq_zero_iff_dvd (hb.map φ)).mpr hdiv
  change φ ((P %ₘ B).coeff i) = φ ((0 : (AdjoinRoot g)[X]).coeff i)
  rw [← coeff_map,he]
  simp

/-- Only the accepted, reconstructed lower rows enter the unchanged
relative word projection; false uniformity emits no output. -/
noncomputable def restrictWord (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) (k : ℕ)
    (w : Fin (valency g) → Fin g.natDegree → F p) : Option (Fin k → Fin g.natDegree → F p) :=
  if uniformFlag zeroSide D g k then some (projectWords (base g) (rows zeroSide D g k) w) else none

theorem restrictWord_exact {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (zeroSide : Bool) (k : ℕ) (hflag : uniformFlag zeroSide D g k = true)
    (w : Fin (valency g) → Fin g.natDegree → F p) :
    ∃ r, restrictWord zeroSide D g k w = some r ∧
      AdjoinRoot.mk (child zeroSide D g G.monic hp k) (readVector (acquiredBase g G.monic hp) r) =
        childMap (selectedCell D g G.monic hp) (child zeroSide D g G.monic hp k)
          (child_dvd HA G hg hp hgp hc zeroSide k hflag)
          ((selectedModel D g G.monic hp (by
            have := ((uniformFlag_iff HA G hg hp hgp hc zeroSide k).mp hflag).2.1
            omega)).read w) := by
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [degree_eq_natDegree G.monic.ne_zero]
    exact_mod_cast hp.ne')
  have hk := ((uniformFlag_iff HA G hg hp hgp hc zeroSide k).mp hflag).2.1
  refine ⟨projectWords (base g) (rows zeroSide D g k) w,by simp [restrictWord,hflag],?_⟩
  rw [selectedModel_read,childMap_mk]
  exact projectWords_image (acquiredBase g G.monic hp) hk.le (rows zeroSide D g k) w

theorem restrictWord_none (zeroSide : Bool) (D : Bi p) (g : (F p)[X]) (k : ℕ)
    (w : Fin (valency g) → Fin g.natDegree → F p) (hf : uniformFlag zeroSide D g k = false) :
    restrictWord zeroSide D g k w = none := by simp [restrictWord,hf]

end PrimeFieldFactorization.NativePrimaryTournament.NewtonCellUniform
