module

public import FactorizationAlgebra.RetainedAcquiredNeighbors
public import FactorizationAlgebra.PoolingNewton

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.ExactMonic
open PrimeFieldFactorization.ExactMonic.VaryingCell
open PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonNeighbors

open AcquiredNeighbors

variable {p : ℕ} [Fact p.Prime]

/-- Exactly the checked Newton recurrence, lifted to reduced polynomial
words. Each division is multiplication by a scalar inverse in Fp;
no inverse or field instance in the mark quotient is used. -/
noncomputable def reducedNewton (g : (F p)[X]) (s : ℕ → (F p)[X]) (k : ℕ) : (F p)[X] :=
  (if k = 0 then 1
   else C ((k : F p)⁻¹) * ((-1)^(k+1) * ∑ a ∈ (newtonLower k).attach,
     (-1)^a.val.1 * reducedNewton g s a.val.1 * s a.val.2)) %ₘ g
termination_by k
decreasing_by
  exact (Finset.mem_filter.mp (show a.val ∈ (Finset.antidiagonal k).filter (fun x => x.1 < k)
    from a.property)).2

theorem reducedNewton_eval (g : (F p)[X]) (s : ℕ → (F p)[X])
    (t : F p) (ht : g.IsRoot t) (k : ℕ) :
    (reducedNewton g s k).eval t = newtonElementary (fun j => (s j).eval t) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [reducedNewton,eval_remainder_at_root _ ht,newtonElementary]
    by_cases h0 : k=0
    · simp [h0]
    · simp only [ite_eq_right h0,eval_mul,eval_C,eval_pow,eval_neg,eval_one,eval_finsetSum]
      apply congrArg (fun z => (k : F p)⁻¹ * ((-1)^(k+1) * z))
      apply Finset.sum_congr rfl
      intro a _
      have ha := (Finset.mem_filter.mp (show a.val ∈ (Finset.antidiagonal k).filter
        (fun x => x.1 < k) from a.property)).2
      rw [ih a.val.1 ha]

noncomputable def lower (D : Bi p) (g : (F p)[X]) (j : ℕ) : (F p)[X] :=
  ((-1)^j * reducedNewton g (moment D g) j) %ₘ g

theorem lower_eval (D : Bi p) (g : (F p)[X]) (t : F p) (ht : g.IsRoot t) (j : ℕ) :
    (lower D g j).eval t =
      (-1)^j * newtonElementary (fun b => (moment D g b).eval t) j := by
  rw [lower,eval_remainder_at_root _ ht,eval_mul,eval_pow,eval_neg,eval_one,
    reducedNewton_eval _ _ _ ht]

/-- Generate the lower words in increasing U index. The U^m slot is
provided by the existing varying monic constructor, not by a degree test. -/
noncomputable def rows (D : Bi p) (g : (F p)[X]) (m : ℕ) :
    Fin m → Fin g.natDegree → F p :=
  fun i j => (lower D g (m-i.val)).coeff j

noncomputable def cell (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree)
    (m : ℕ) : (AdjoinRoot g)[X] :=
  modulus (acquiredBase g hm hp) (rows D g m)

theorem cell_monic_degree (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree)
    (m : ℕ) : (cell D g hm hp m).Monic ∧ (cell D g hm hp m).natDegree = m := by
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [degree_eq_natDegree hm.ne_zero]
    exact_mod_cast hp.ne')
  exact ⟨modulus_monic _ _,modulus_natDegree _ _⟩

theorem cell_coeff_below (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree)
    (m i : ℕ) (hi : i < m) :
    (cell D g hm hp m).coeff i = AdjoinRoot.mk g (lower D g (m-i)) := by
  rw [cell,modulus_coeff,monicWords,ite_eq_right (Nat.ne_of_lt hi),ExactMonic.cut,dite_eq_left hi]
  exact acquiredBase_read _ _ _ _ (degree_modByMonic_lt _ hm)

private theorem checkedNewton_coeff (S : ℕ → F p) (m i : ℕ) (hi : i < m) :
    (poolingNewtonProduct S m).coeff i = (-1)^(m-i) * newtonElementary S (m-i) := by
  have hm : m-i ∈ Finset.range (m+1) := Finset.mem_range.mpr (by omega)
  have hC : (-1 : (F p)[X]) = C (-1 : F p) := by rw [map_neg,map_one]
  unfold poolingNewtonProduct
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem (m-i) hm]
  · have he : m - (m-i)=i := by omega
    rw [hC,← map_pow,← mul_assoc,← map_mul,C_mul_X_pow_eq_monomial,coeff_monomial,he]
    simp
  · intro j hj hne
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne' : i ≠ m-j := by omega
    rw [hC,← map_pow,← mul_assoc,← map_mul,C_mul_X_pow_eq_monomial,coeff_monomial]
    simp [hne']

theorem regular_valency {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hh : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (t : F p) (ht : g.IsRoot t) :
    (neighbors D g t).card = (g.natDegree-1)/2 := by
  have hw := (tournament_regular g _ _ G (nativeTournament_of_digit HA G hg hp)
    hh hp hc t ht).2.2
  have he : neighbors D g t = g.roots.toFinset.filter (fun u => (rowPolynomial D g t).eval u = 1) := by
    apply Finset.filter_congr
    intro u hu
    rw [row_eval D t u ((mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hu))]
  exact he.symm ▸ hw

/-- The guarded Newton producer on the same retained tensor returns
the actual outgoing product in every certified fibre. All root sets in
this statement belong to the proof, not to the arithmetic producer. -/
theorem cell_specializes {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h) (hp : 0 < g.natDegree)
    (m : ℕ) (hmp : m < p) (t : F p) (ht : g.IsRoot t)
    (hsize : (neighbors D g t).card = m) :
    (cell D g G.monic hp m).map (markSpecialization g t ht) =
      ∏ u ∈ neighbors D g t, (X-C u) := by
  let s := fun j => (moment D g j).eval t
  let N := neighbors D g t
  have hN : Fintype.card ↥N = m := (Fintype.card_coe N).trans hsize
  have hMom (j : ℕ) (_hj : 0 < j) (_hjm : j ≤ m) : s j = poolingPowerSum (fun u : ↥N => (u:F p)) j := by
    exact (moment_eval HA G hg hp t ht j).trans (Finset.sum_attach N (fun u => u^j)).symm
  have P : poolingNewtonProduct s m = ∏ u ∈ N, (X-C u) :=
    (pooling_newton_recovers_product (fun u : ↥N => (u:F p)) s hN hmp hMom).trans
      (Finset.prod_attach N (fun (u:F p) => X-C u))
  rw [← P]
  obtain ⟨hm,hDeg⟩ := cell_monic_degree D g G.monic hp m
  have hmono : (poolingNewtonProduct s m).Monic := by
    rw [P]
    exact monic_prod_X_sub_C id N
  have deg : (poolingNewtonProduct s m).natDegree = m := by
    rw [P,natDegree_prod]
    · simp [N,hsize]
    · intro u _
      exact (monic_X_sub_C _).ne_zero
  have hgMON := hm.map (markSpecialization g t ht)
  have hgDEG := (hm.natDegree_map (markSpecialization g t ht)).trans hDeg
  ext i
  by_cases hi : i < m
  · rw [coeff_map,cell_coeff_below _ _ _ _ _ _ hi,mark_specialization_mk,
      lower_eval _ _ _ ht,checkedNewton_coeff s m i hi]
  · by_cases he : i=m
    · subst i
      exact (hgDEG ▸ hgMON.coeff_natDegree).trans (deg ▸ hmono.coeff_natDegree).symm
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hgDEG]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [deg]; omega)]

theorem regular_cell_specializes {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h) (hp : 0 < g.natDegree)
    (hgp : g.natDegree < p) (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (t : F p) (ht : g.IsRoot t) :
    (cell D g G.monic hp ((g.natDegree-1)/2)).map (markSpecialization g t ht) =
      ∏ u ∈ neighbors D g t, (X-C u) :=
  cell_specializes HA G hg hp _ (by omega) t ht (regular_valency HA G hg hp hgp hc t ht)

end PrimeFieldFactorization.NativePrimaryTournament.NewtonNeighbors
