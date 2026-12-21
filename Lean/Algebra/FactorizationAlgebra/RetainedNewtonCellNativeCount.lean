module

public import FactorizationAlgebra.RetainedNewtonCellUniform
public import FactorizationAlgebra.ProperSplit

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonCellNativeCount

open AcquiredNeighbors NewtonCellProjection NewtonCellUniform

variable {p : ℕ} [Fact p.Prime]

/-- The actual native label: the ordinary polynomial represented by the
zeroth masked trace word. No native mark is an argument to this producer. -/
noncomputable def countPoly (side : Bool) (D : Bi p) (g : (F p)[X]) : (F p)[X] :=
  tracePoly side D g 0

theorem count_eval {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (side : Bool) (t : F p) (ht : g.IsRoot t) :
    (countPoly side D g).eval t = ((kept side D g t).card : F p) := by
  rw [← mark_specialization_mk g _ t ht,show AdjoinRoot.mk g (countPoly side D g) =
    (acquiredBase g G.monic hp).read (traceWord side D g 0) by rfl]
  simpa only [pow_zero,Finset.sum_const,nsmul_eq_mul,mul_one] using
    traceWord_eval HA G hg hp hgp hc hm side t ht 0

noncomputable def levelFactor (g a : (F p)[X]) (j : ℕ) : (F p)[X] :=
  normalize (EuclideanDomain.gcd g (a-C (j : F p)))

structure Hit (p : ℕ) where
  level : ℕ
  left : (F p)[X]
  right : (F p)[X]

/-- Scan fixed integer levels, computing one normalized gcd for every
attempted level and reusing the accepted gcd for its quotient. -/
noncomputable def scanLevels (g a : (F p)[X]) : List ℕ → Option (Hit p)
  | [] => none
  | j :: js =>
    let d := levelFactor g a j
    if 0 < d.natDegree ∧ d.natDegree < g.natDegree
    then some ⟨j,d,g /ₘ d⟩
    else scanLevels g a js

theorem scanLevels_sound (g a : (F p)[X]) (js : List ℕ) {r : Hit p}
    (hr : scanLevels g a js = some r) :
    r.level ∈ js ∧ r.left = levelFactor g a r.level ∧ r.right = g /ₘ r.left ∧
      0 < r.left.natDegree ∧ r.left.natDegree < g.natDegree := by
  induction js with
  | nil => simp [scanLevels] at hr
  | cons j js ih =>
    by_cases hj : 0 < (levelFactor g a j).natDegree ∧ (levelFactor g a j).natDegree < g.natDegree
    · have he : (⟨j,levelFactor g a j,g /ₘ levelFactor g a j⟩ : Hit p) = r := by
        simpa [scanLevels,hj] using hr
      subst r
      exact ⟨List.mem_cons_self,rfl,rfl,hj⟩
    · obtain ⟨hj',h1,h2,h3⟩ := ih (by simpa [scanLevels,hj] using hr)
      exact ⟨List.mem_cons_of_mem _ hj',h1,h2,h3⟩

theorem scanLevels_none (g a : (F p)[X]) (js : List ℕ) :
    scanLevels g a js = none ↔
      ∀ j ∈ js, ¬ (0 < (levelFactor g a j).natDegree ∧ (levelFactor g a j).natDegree < g.natDegree) := by
  induction js with
  | nil => simp [scanLevels]
  | cons j js ih =>
    by_cases hj : 0 < (levelFactor g a j).natDegree ∧ (levelFactor g a j).natDegree < g.natDegree
    · simp [scanLevels,hj]
    · rw [scanLevels,ite_eq_right hj,ih]
      constructor
      · intro H r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hj
        · exact H _ hr
      · exact fun H r hr => H _ (List.mem_cons_of_mem _ hr)

/-- The only candidate list is 0 through the current valency, inclusive. -/
noncomputable def split (side : Bool) (D : Bi p) (g : (F p)[X]) : Option (Hit p) :=
  scanLevels g (countPoly side D g) (List.range (valency g+1))

theorem native_level_labels {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (side : Bool) (j : ℕ) (hj : j ≤ valency g)
    (t : F p) (ht : g.IsRoot t) :
    ((levelFactor g (countPoly side D g) j).IsRoot t ↔ (kept side D g t).card = j) ∧
    ((g /ₘ levelFactor g (countPoly side D g) j).IsRoot t ↔ (kept side D g t).card ≠ j) := by
  have B := split_test_monic_gcd g (countPoly side D g-C (j : F p)) G.monic G.separable
  have hjp : j < p := by unfold valency at hj; omega
  have eq : (countPoly side D g-C (j : F p)).IsRoot t ↔ (kept side D g t).card = j := by
    rw [IsRoot.def,eval_sub,eval_C,count_eval HA G hg hp hgp hc hm side t ht,sub_eq_zero,
      ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (kept_card_lt G hgp side D t),Nat.mod_eq_of_lt hjp]
  exact ⟨(B.2.2.2.2.1 t ht).trans eq,(B.2.2.2.2.2 t ht).trans eq.not⟩

theorem split_sound {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (side : Bool) {r : Hit p} (hr : split side D g = some r) :
    r.level ≤ valency g ∧ r.left = levelFactor g (countPoly side D g) r.level ∧
      r.right = g /ₘ r.left ∧ ProperSplit g r.left r.right ∧
      ∀ t, g.IsRoot t →
        (r.left.IsRoot t ↔ (kept side D g t).card = r.level) ∧
        (r.right.IsRoot t ↔ (kept side D g t).card ≠ r.level) := by
  obtain ⟨hj,hL,hR,hd₁,hd₂⟩ := scanLevels_sound g (countPoly side D g) _ hr
  have hlevel := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  refine ⟨hlevel,hL,hR,?_,?_⟩
  · have B := split_test_monic_gcd g (countPoly side D g-C (r.level : F p)) G.monic G.separable
    exact properSplit_of_degree_test G.monic (hL.symm ▸ B.1)
      (by rw [hR,hL]; exact B.2.2.1) hd₁ hd₂
  · intro t ht
    rw [hR,hL]
    exact native_level_labels HA G hg hp hgp hc hm side r.level hlevel t ht

/-- A nonconstant cardinality on the original marks forces a successful
scan. Witness marks are used only in proof; none is a runtime input. -/
theorem split_complete {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (side : Bool) (hne : ∃ t u, g.IsRoot t ∧ g.IsRoot u ∧ (kept side D g t).card ≠ (kept side D g u).card) :
    ∃ r, split side D g = some r := by
  obtain ⟨t,u,ht,hu,htu⟩ := hne
  let j := (kept side D g t).card
  have hj : j ≤ valency g :=
    (Finset.card_le_card (kept_subset side D g t)).trans_eq (NewtonNeighbors.regular_valency HA G hg hp hgp hc t ht)
  let d := levelFactor g (countPoly side D g) j
  have hd0 : d.IsRoot t := (native_level_labels HA G hg hp hgp hc hm side j hj t ht).1.mpr rfl
  have hdn : ¬d.IsRoot u := fun h' => htu ((native_level_labels HA G hg hp hgp hc hm side j hj u hu).1.mp h').symm
  have B := split_test_monic_gcd g (countPoly side D g-C (j : F p)) G.monic G.separable
  have H := properSplit_of_hit_miss G.monic B.1 B.2.2.1 hd0 hdn hu
  cases E : split side D g with
  | some r => exact ⟨r,rfl⟩
  | none =>
    have J := (scanLevels_none g (countPoly side D g) _).mp E j (List.mem_range.mpr (by omega))
    exact False.elim (J ⟨H.leftPositive,H.leftStrict⟩)

end PrimeFieldFactorization.NativePrimaryTournament.NewtonCellNativeCount
