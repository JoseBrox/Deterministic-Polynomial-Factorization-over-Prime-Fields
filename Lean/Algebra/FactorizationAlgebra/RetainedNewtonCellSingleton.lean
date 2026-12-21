module

public import FactorizationAlgebra.RetainedNewtonCellCount

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.ExactMonic
open PrimeFieldFactorization.ExactMonic.VaryingCell
open PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonCellSingleton

open AcquiredNeighbors NewtonCellProjection NewtonCellCount

variable {p : ℕ} [Fact p.Prime]

def base (g : (F p)[X]) : CoeffOps (Fin g.natDegree → F p) :=
  quotientOps (baseOps (F p)) g.natDegree g.coeff

/-- Bounded dot product; only the declared slots are visited. -/
def dot {A : Type*} (o : CoeffOps A) (a b : ℕ → A) : ℕ → A
  | 0 => o.zero
  | n+1 => o.add (dot o a b n) (o.mul (a n) (b n))

theorem dot_read {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (a b : ℕ → A) (n : ℕ) :
    m.read (dot o a b n) = ∑ j ∈ Finset.range n, m.read (a j) * m.read (b j) := by
  induction n with
  | zero => simp [dot,m.zero_spec]
  | succ n ih => rw [dot,m.add_spec,m.mul_spec,ih,Finset.sum_range_succ]

noncomputable def momentWord (D : Bi p) (g : (F p)[X]) (j : ℕ) : Fin g.natDegree → F p :=
  fun i => (degreeRep g (moment D g j)).coeff i

/-- The mask's jth coefficient pairs with moment j+k on the *same*
acquired cell. k=0 measures the count, k=1 measures the sum of marks. -/
noncomputable def contract (D : Bi p) (g : (F p)[X]) (k : ℕ) : Fin g.natDegree → F p :=
  dot (base g) (cut (base g) (mask D g)) (fun j => momentWord D g (j+k)) (valency g)

theorem momentWord_eval {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (t : F p) (ht : g.IsRoot t) (j : ℕ) :
    markSpecialization g t ht ((acquiredBase g G.monic hp).read (momentWord D g j)) =
      ∑ u ∈ neighbors D g t, u^j := by
  change markSpecialization g t ht ((acquiredBase g G.monic hp).read
    (fun i => (degreeRep g (moment D g j)).coeff i)) = _
  have hb : (degreeRep g (moment D g j)).degree < g.degree :=
    degree_modByMonic_lt _ G.monic
  rw [acquiredBase_read _ _ _ (degreeRep g (moment D g j)) hb,
    mark_specialization_mk,degreeRep,eval_remainder_at_root _ ht,moment_eval HA G hg hp t ht]

/-- Proof-only set denoting which outgoing marks the literal count mask keeps. -/
noncomputable def zeroMarks (D : Bi p) (g : (F p)[X]) (t : F p) : Finset (F p) :=
  (neighbors D g t).filter fun u => (neighbors D g t ∩ neighbors D g u).card = 0

theorem point_word {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (t u : F p) (ht : g.IsRoot t) (hu : u ∈ neighbors D g t)
    (w : Fin (valency g) → Fin g.natDegree → F p) :
    point HA G hg hp hgp hc t u ht hu ((selectedModel D g G.monic hp hm).read w) =
      ∑ j ∈ Finset.range (valency g),
        markSpecialization g t ht ((acquiredBase g G.monic hp).read (cut (base g) w j)) * u^j := by
  rw [selectedModel_read,point,AdjoinRoot.lift_mk,readVector,poly,eval₂_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [eval₂_monomial]
  rfl

theorem contract_eval {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (t : F p) (ht : g.IsRoot t) (k : ℕ) :
    markSpecialization g t ht ((acquiredBase g G.monic hp).read (contract D g k)) =
      ∑ u ∈ zeroMarks D g t, u^k := by
  let m : CoeffModel (R := AdjoinRoot g) (base g) := acquiredBase g G.monic hp
  let φ := markSpecialization g t ht
  change φ (m.read (contract D g k)) = _
  rw [contract,dot_read m,map_sum]
  have term (j : ℕ) :
      φ (m.read (cut (base g) (mask D g) j) * m.read (momentWord D g (j+k))) =
        ∑ u ∈ neighbors D g t, (φ (m.read (cut (base g) (mask D g) j)) * u^j) * u^k := by
    rw [map_mul,momentWord_eval HA G hg hp t ht,Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [pow_add,mul_assoc]
  simp only [term]
  rw [Finset.sum_comm,zeroMarks,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.sum_mul,← point_word HA G hg hp hgp hc hm t u ht hu,
    point_mask HA G hg hp hgp hc hm t u ht hu]
  split <;> simp_all

theorem zeroMarks_card_lt {g : (F p)[X]} (G : SplitDomain g) (hgp : g.natDegree < p)
    (D : Bi p) (t : F p) : (zeroMarks D g t).card < p := by
  have H : zeroMarks D g t ⊆ g.roots.toFinset := by
    intro u hu
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
  exact (Finset.card_le_card H).trans_lt (by rwa [G.root_card])

/-- Compare the bounded count word with one in the original base
quotient. The actual decision compares words, not fibre lists. -/
noncomputable def singletonFlag (D : Bi p) (g : (F p)[X]) : Bool :=
  (base g).eq (contract D g 0) (base g).one

theorem singletonFlag_iff {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g) :
    singletonFlag D g = true ↔ ∀ t, g.IsRoot t → (zeroMarks D g t).card = 1 := by
  let m : CoeffModel (R := AdjoinRoot g) (base g) := acquiredBase g G.monic hp
  change (base g).eq (contract D g 0) (base g).one = true ↔ _
  rw [m.eq_spec,m.one_spec]
  have H (t : F p) (ht : g.IsRoot t) :
      markSpecialization g t ht (m.read (contract D g 0)) = ((zeroMarks D g t).card : F p) := by
    simpa only [pow_zero,Finset.sum_const,nsmul_eq_mul,Nat.cast_ofNat,mul_one] using
      contract_eval HA G hg hp hgp hc hm t ht 0
  constructor
  · intro he t ht
    have H' := H t ht
    rw [he,map_one] at H'
    have e := (ZMod.natCast_eq_natCast_iff' (zeroMarks D g t).card 1 p).mp
      (by simpa only [Nat.cast_one] using H'.symm)
    simpa only [Nat.mod_eq_of_lt (zeroMarks_card_lt G hgp D t),
      Nat.mod_eq_of_lt (Fact.out : p.Prime).one_lt] using e
  · intro hcount
    apply base_eval_injective G hp
    intro t ht
    rw [H t ht,hcount t ht,Nat.cast_one,map_one]

noncomputable def candidate (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree) :
    AdjoinRoot g := (acquiredBase g hm hp).read (contract D g 1)

theorem candidate_eval {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (t u : F p) (ht : g.IsRoot t) (hu : zeroMarks D g t = {u}) :
    markSpecialization g t ht (candidate D g G.monic hp) = u := by
  rw [candidate,contract_eval HA G hg hp hgp hc hm t ht 1,hu,Finset.sum_singleton,pow_one]

/-- The actual one lower coefficient for the constructed linear child. -/
noncomputable def childRows (D : Bi p) (g : (F p)[X]) : Fin 1 → Fin g.natDegree → F p :=
  fun _ => (base g).sub (base g).zero (contract D g 1)

noncomputable def child (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree) :
    (AdjoinRoot g)[X] := modulus (acquiredBase g hm hp) (childRows D g)

theorem child_eq (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree) :
    child D g hm hp = X-C (candidate D g hm hp) := by
  let m : CoeffModel (R := AdjoinRoot g) (base g) := acquiredBase g hm hp
  unfold child modulus
  rw [pow_one]
  have hr : readVector m (childRows D g) = - C (candidate D g hm hp) := by
    ext i
    rw [coeff_readVector,coeff_neg,coeff_C]
    by_cases hi : i < 1
    · have h : i=0 := by omega
      subst i
      simp only [Nat.zero_lt_one,dite_true,childRows,ite_true]
      rw [m.sub_spec,m.zero_spec,zero_sub]
      rfl
    · have hn : i≠0 := by omega
      simp [hi,hn]
  change X + readVector m (childRows D g) = _
  rw [hr,sub_eq_add_neg]

theorem candidate_isRoot {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (hflag : singletonFlag D g = true) :
    (selectedCell D g G.monic hp).IsRoot (candidate D g G.monic hp) := by
  apply base_eval_injective G hp
  intro t ht
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp ((singletonFlag_iff HA G hg hp hgp hc hm).mp hflag t ht)
  have he := candidate_eval HA G hg hp hgp hc hm t u ht hu
  have hmem : u ∈ neighbors D g t := by
    have h' : u ∈ zeroMarks D g t := by rw [hu]; simp
    exact (Finset.mem_filter.mp h').1
  rw [← eval_map_apply,he,map_zero,show (selectedCell D g G.monic hp).map (markSpecialization g t ht) =
    ∏ v ∈ neighbors D g t, (X-C v) from NewtonNeighbors.regular_cell_specializes HA G hg hp hgp hc t ht,
    eval_prod]
  exact Finset.prod_eq_zero hmem (by simp)

theorem child_dvd {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (hflag : singletonFlag D g = true) :
    child D g G.monic hp ∣ selectedCell D g G.monic hp := by
  rw [child_eq]
  exact dvd_iff_isRoot.mpr (candidate_isRoot HA G hg hp hgp hc hm hflag)

noncomputable def complement (D : Bi p) (g : (F p)[X]) (hm : g.Monic) (hp : 0 < g.natDegree) :
    (AdjoinRoot g)[X] := selectedCell D g hm hp /ₘ child D g hm hp

theorem relative_cut {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 1 < valency g)
    (hflag : singletonFlag D g = true) :
    UniformCut (selectedCell D g G.monic hp) (child D g G.monic hp) (complement D g G.monic hp) := by
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [degree_eq_natDegree G.monic.ne_zero]
    exact_mod_cast hp.ne')
  have hmono : (child D g G.monic hp).Monic := modulus_monic _ _
  have hnd : (child D g G.monic hp).natDegree = 1 := modulus_natDegree _ _
  have hB := NewtonNeighbors.cell_monic_degree D g G.monic hp (valency g)
  have hprod : child D g G.monic hp * complement D g G.monic hp = selectedCell D g G.monic hp := by
    rw [child_eq,complement,child_eq,mul_divByMonic_eq_iff_isRoot]
    exact candidate_isRoot HA G hg hp hgp hc (by omega) hflag
  refine ⟨hmono,hmono.of_mul_monic_left (hprod.symm ▸ hB.1),by omega,?_,hprod⟩
  rw [complement,natDegree_divByMonic _ hmono,hnd,
    show (selectedCell D g G.monic hp).natDegree = valency g from hB.2]
  omega

/-- The same row goes directly into the relative projection. A failed
singleton test emits no projected word. -/
noncomputable def restrictWord (D : Bi p) (g : (F p)[X])
    (w : Fin (valency g) → Fin g.natDegree → F p) : Option (Fin 1 → Fin g.natDegree → F p) :=
  if singletonFlag D g then some (projectWords (base g) (childRows D g) w) else none

theorem restrictWord_exact {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (hflag : singletonFlag D g = true)
    (w : Fin (valency g) → Fin g.natDegree → F p) :
    ∃ r, restrictWord D g w = some r ∧
      AdjoinRoot.mk (child D g G.monic hp) (readVector (acquiredBase g G.monic hp) r) =
        childMap (selectedCell D g G.monic hp) (child D g G.monic hp)
          (child_dvd HA G hg hp hgp hc hm hflag) ((selectedModel D g G.monic hp hm).read w) := by
  have : Nontrivial (AdjoinRoot g) := AdjoinRoot.nontrivial g (by
    rw [degree_eq_natDegree G.monic.ne_zero]
    exact_mod_cast hp.ne')
  refine ⟨projectWords (base g) (childRows D g) w,by simp [restrictWord,hflag],?_⟩
  rw [selectedModel_read,childMap_mk]
  exact projectWords_image (acquiredBase g G.monic hp) (by omega) (childRows D g) w

theorem restrictWord_none (D : Bi p) (g : (F p)[X])
    (w : Fin (valency g) → Fin g.natDegree → F p) (hf : singletonFlag D g = false) :
    restrictWord D g w = none := by simp [restrictWord,hf]

end PrimeFieldFactorization.NativePrimaryTournament.NewtonCellSingleton
