module

public import FactorizationAlgebra.RetainedVaryingCell
public import FactorizationAlgebra.Binary109TensorDigit

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.ExactMonic
open PrimeFieldFactorization.ExactMonic.VaryingCell
open PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors

variable {p : ℕ} [Fact p.Prime]

/-- Weighted moments of the literal retained tensor, using the existing
coefficient/derivative trace, not an enumerated list of marked roots. -/
noncomputable def moment (D : Bi p) (g : (F p)[X]) (j : ℕ) : (F p)[X] :=
  traceDegree (edgeTensor D * X^j) g

/-- This finset is only used to state and prove the meaning of the
coefficient procedure. It is not constructed by that procedure. -/
noncomputable def neighbors (D : Bi p) (g : (F p)[X]) (t : F p) : Finset (F p) :=
  g.roots.toFinset.filter (fun u => atPair (edgeTensor D) t u = 1)

theorem moment_eval {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (t : F p) (ht : g.IsRoot t) (j : ℕ) :
    (moment D g j).eval t = ∑ u ∈ neighbors D g t, u^j := by
  rw [moment,traceDegree_eval G hp,neighbors,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  have he : atPair (edgeTensor D * X^j) t u = atPair (edgeTensor D) t u * u^j := by
    change pairHom t u _ = pairHom t u _ * u^j
    rw [map_mul,map_pow]
    simp [pairHom]
  rw [he]
  have hu' := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hu)
  by_cases htu : t = u
  · subst u
    rw [primary_edge_diagonal HA (root_of_divisor hg ht)]
    simp
  · rcases (primary_edge_opposite HA (root_of_divisor hg ht) (root_of_divisor hg hu') htu).1
      with hz | ho
    · simp [hz]
    · simp [ho]

theorem valency_two_of_scalar_degree {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hdeg : g.natDegree = 5) (hh : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (t : F p) (ht : g.IsRoot t) :
    (neighbors D g t).card = 2 := by
  have hp : 0 < g.natDegree := by omega
  have hw := (tournament_regular g _ _ G (nativeTournament_of_digit HA G hg hp)
    hh hp hc t ht).2.2
  have he : neighbors D g t = g.roots.toFinset.filter (fun u => (rowPolynomial D g t).eval u = 1) := by
    apply Finset.filter_congr
    intro u hu
    rw [row_eval D t u ((mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hu))]
  rw [he]
  simpa only [hdeg] using hw

/-- Neither inverse is taken in the first-mark algebra: the only inverse
is the native scalar 1/2. Keep the two reduced coefficient representatives. -/
noncomputable def lower0 (D : Bi p) (g : (F p)[X]) : (F p)[X] :=
  (C ((2 : F p)⁻¹) * (moment D g 1 ^ 2 - moment D g 2)) %ₘ g

noncomputable def lower1 (D : Bi p) (g : (F p)[X]) : (F p)[X] :=
  (-moment D g 1) %ₘ g

noncomputable def acquiredRows (D : Bi p) (g : (F p)[X]) : Fin 2 → Fin g.natDegree → F p :=
  fun i j => if i.val = 0 then (lower0 D g).coeff j else (lower1 D g).coeff j

noncomputable def acquiredBase (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree) :
    CoeffModel (R := AdjoinRoot g) (quotientOps (baseOps (F p)) g.natDegree g.coeff) :=
  quotientModel (baseModel (F p)) g hm hp g.coeff (fun _ => rfl)

theorem acquiredBase_read (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree)
    (r : (F p)[X]) (hr : r.degree < g.degree) :
    (acquiredBase g hm hp).read (fun i => r.coeff i) = AdjoinRoot.mk g r := by
  change AdjoinRoot.mk g (readVector (baseModel (F p)) (fun (i : Fin g.natDegree) => r.coeff i)) = _
  congr 1
  ext i
  rw [coeff_readVector]
  by_cases hi : i < g.natDegree
  · simp [hi,baseModel]
  · have hD : r.degree < (i : WithBot ℕ) := by
      rw [degree_eq_natDegree hm.ne_zero] at hr
      exact hr.trans_le (by exact_mod_cast Nat.le_of_not_gt hi)
    simp [hi,coeff_eq_zero_of_degree_lt hD]

/-- The actual two words instantiate the same varying quotient model.
All following fibre computation uses this one modulus. -/
noncomputable def acquiredCell (D : Bi p) (g : (F p)[X]) (hm : g.Monic)
    (hp : 0 < g.natDegree) : (AdjoinRoot g)[X] :=
  modulus (acquiredBase g hm hp) (acquiredRows D g)

theorem acquiredCell_eq (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree) :
    acquiredCell D g hm hp =
      X^2 + C (AdjoinRoot.mk g (lower1 D g)) * X + C (AdjoinRoot.mk g (lower0 D g)) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [acquiredCell,modulus,coeff_add,coeff_X_pow,coeff_readVector,coeff_add,coeff_add,
    coeff_X_pow,C_mul_X_eq_monomial,coeff_monomial,coeff_C]
  by_cases hi : i<2
  · interval_cases i
    · have h := acquiredBase_read g hm hp (lower0 D g) (degree_modByMonic_lt _ hm)
      simp
      exact h
    · have h := acquiredBase_read g hm hp (lower1 D g) (degree_modByMonic_lt _ hm)
      simp
      exact h
  · have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [hi,h0,h1]

theorem lower_eval {g : (F p)[X]} (D : Bi p) (t : F p) (ht : g.IsRoot t) :
    (lower0 D g).eval t = (2 : F p)⁻¹ * ((moment D g 1).eval t ^ 2 - (moment D g 2).eval t) ∧
    (lower1 D g).eval t = -(moment D g 1).eval t := by
  rw [lower0,lower1,eval_remainder_at_root _ ht,eval_remainder_at_root _ ht]
  simp

/-- Fibre theorem for the ACTUAL acquired valency-two cell. The
cardinality comes from the regularity receipt; none of its roots
are supplied to the coefficient producer. -/
theorem acquiredCell_specializes {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h) (hp : 0 < g.natDegree)
    (htwo : (2 : F p) ≠ 0) (t : F p) (ht : g.IsRoot t) (hsize : (neighbors D g t).card = 2) :
    (acquiredCell D g G.monic hp).map (markSpecialization g t ht) =
      ∏ u ∈ neighbors D g t, (X-C u) := by
  obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hsize
  have s1 := moment_eval HA G hg hp t ht 1
  have s2 := moment_eval HA G hg hp t ht 2
  rw [he,Finset.sum_pair hab,pow_one,pow_one] at s1
  rw [he,Finset.sum_pair hab] at s2
  obtain ⟨h0,h1⟩ := lower_eval D t ht
  rw [s1,s2] at h0
  rw [s1] at h1
  have hz : (2 : F p)⁻¹ * ((a+b)^2 - (a^2+b^2)) = a*b := by
    rw [show (a+b)^2-(a^2+b^2)=2*(a*b) by ring,← mul_assoc,inv_mul_cancel₀ htwo,one_mul]
  rw [hz] at h0
  rw [acquiredCell_eq,he,Finset.prod_pair hab]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,
    mark_specialization_mk,h0,h1,map_mul,map_add,map_neg]
  ring

end PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
