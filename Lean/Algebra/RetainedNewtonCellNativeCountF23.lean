module

public import FactorizationAlgebra.RetainedNewtonCellNativeCount

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellProjection
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellUniform
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellNativeCount

namespace PrimeFieldFactorization.NewtonCellNativeCountF23

local instance nativeCountPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩
abbrev k := ZMod 23

def marks : List k := [0,1,2,5,9,11,15]
def zeroLevel : List k := [0,5,9,11]
def oneLevel : List k := [1,2,15]

noncomputable def g : k[X] := rootProduct marks

private theorem product_domain (s : List k) (hs : s.Nodup) : SplitDomain (rootProduct s) := by
  have H (s : List k) : (rootProduct s).Monic ∧ (rootProduct s).Splits := by
    induction s with
    | nil => exact ⟨monic_one,Splits.one⟩
    | cons a t ih => exact ⟨(monic_X_sub_C a).mul ih.1,(Splits.X_sub_C a).mul ih.2⟩
  refine ⟨(H s).1,(H s).2,(nodup_roots_iff_of_splits (H s).1.ne_zero (H s).2).mp ?_⟩
  rw [rootProduct_roots]
  exact Multiset.coe_nodup.mpr hs

theorem domain : SplitDomain g := product_domain marks (by decide)
theorem degree : g.natDegree = 7 := by
  rw [domain.splits.natDegree_eq_card_roots,g,rootProduct_roots]
  decide

theorem root_iff (t : k) : g.IsRoot t ↔ t ∈ marks := by
  rw [← mem_roots domain.monic.ne_zero,g,rootProduct_roots]
  rfl

def primary : PrimaryData 23 where
  u := -1
  k := 0
  t := 11
  odd_t := ⟨5,rfl⟩
  order_u := orderOf_eq_prime (p := 2) (by decide) (by decide)
  ambient := by decide

noncomputable def digit : Bi 23 := binaryPrimaryDigit primary g

theorem authentic : AuthenticDigit primary g digit :=
  binaryPrimaryDigit_authentic primary g (by decide)

theorem actual_edge (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (edgeTensor digit) t u = 1 ↔ (t-u)^11 = 1 := by
  by_cases E : t = u
  · subst u
    rw [primary_edge_diagonal authentic ht,sub_self,zero_pow (by decide : (11:ℕ)≠0)]
  · obtain ⟨i,hi,hu',hbit⟩ := authentic.offDiagonal t ht u hu E
    have hi' : i<2 := hi
    have A : i=0 ∨ i=1 := by omega
    rw [atPair_edge,atPair_mask,ite_eq_right E,hbit]
    rcases A with rfl | rfl
    · have h11 : (t-u)^11 = 1 := by simpa [primary] using hu'.symm
      simp [PrimaryData.half,primary,h11]
    · have h11 : (t-u)^11 = -1 := by simpa [primary] using hu'.symm
      have O : (-1:k) ≠ 1 := by decide
      simp [PrimaryData.half,primary,h11,O]

/-- Finite reference used only in the kernel fixture to verify the
actual binary primary tensor. The producer uses no such root set. -/
def refNeighbors (t : k) : Finset k :=
  (marks : Multiset k).toFinset.filter fun u => (t-u)^11 = 1

theorem neighbors_eq (t : k) (ht : g.IsRoot t) : neighbors digit g t = refNeighbors t := by
  ext u
  rw [neighbors,refNeighbors,Finset.mem_filter,Finset.mem_filter,g,rootProduct_roots]
  constructor
  · rintro ⟨hm,he⟩
    exact ⟨hm,(actual_edge t u ht ((root_iff u).mpr (Multiset.mem_toFinset.mp hm))).mp he⟩
  · rintro ⟨hm,he⟩
    exact ⟨hm,(actual_edge t u ht ((root_iff u).mpr (Multiset.mem_toFinset.mp hm))).mpr he⟩

private theorem checked_tables (t : k) (ht : t ∈ marks) :
    (refNeighbors t).card = 3 ∧
    ((refNeighbors t).filter fun u => (refNeighbors t ∩ refNeighbors u).card = 0).card =
      if t ∈ oneLevel then 1 else 0 :=
  (by decide +kernel : ∀ t:k, t ∈ marks →
    (refNeighbors t).card = 3 ∧
    ((refNeighbors t).filter fun u => (refNeighbors t ∩ refNeighbors u).card=0).card =
      if t ∈ oneLevel then 1 else 0) t ht

theorem actual_regular :
    degreeRep g (degreePolynomial digit g) = C 3 := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ g.roots.toFinset
  · intro t hmem
    have ht := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hmem)
    have H := moment_eval authentic domain dvd_rfl (by rw [degree]; decide) t ht 0
    rw [neighbors_eq t ht] at H
    simpa only [moment,pow_zero,mul_one,degreePolynomial,Finset.sum_const,nsmul_eq_mul,mul_one,
      (checked_tables t ((root_iff t).mp ht)).1,Nat.cast_ofNat,degreeRep,eval_remainder_at_root _ ht,eval_C] using H
  · rw [domain.root_card,natDegree_C,Nat.max_zero]
    apply natDegree_modByMonic_lt _ domain.monic
    intro he
    have H := congrArg natDegree he
    rw [degree,natDegree_one] at H
    omega

theorem actual_zero_counts (t : k) (ht : g.IsRoot t) :
    (kept true digit g t).card = if t ∈ oneLevel then 1 else 0 := by
  change ((neighbors digit g t).filter (fun u => (neighbors digit g t ∩ neighbors digit g u).card=0)).card = _
  have E : (neighbors digit g t).filter (fun u => (neighbors digit g t ∩ neighbors digit g u).card=0) =
      (refNeighbors t).filter (fun u => (refNeighbors t ∩ refNeighbors u).card=0) := by
    rw [← neighbors_eq t ht]
    apply Finset.filter_congr
    intro u hu
    have hru := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hu).1)
    rw [neighbors_eq u hru]
  rw [E]
  exact (checked_tables t ((root_iff t).mp ht)).2

theorem actual_scope :
    0 < g.natDegree ∧ g.natDegree < 23 ∧
    (degreeRep g (degreePolynomial digit g)).natDegree = 0 ∧ 0 < valency g := by
  rw [valency,actual_regular,natDegree_C,degree]
  decide

theorem native_count_values (t : k) (ht : g.IsRoot t) :
    (countPoly true digit g).eval t = if t ∈ oneLevel then 1 else 0 := by
  rw [count_eval authentic domain dvd_rfl actual_scope.1 actual_scope.2.1
    actual_scope.2.2.1 actual_scope.2.2.2 true t ht,actual_zero_counts t ht]
  split <;> simp

private theorem root_zeros (t : k) (ht : g.IsRoot t) : t ∈ zeroLevel ↔ t ∉ oneLevel :=
  (by decide +kernel : ∀ t:k, t ∈ marks → (t ∈ zeroLevel ↔ t ∉ oneLevel)) t ((root_iff t).mp ht)

private theorem list_product_piece (f : k[X]) (hf : f.Monic) (hd : f ∣ g) (s : List k) (hs : s.Nodup)
    (H : ∀ t, g.IsRoot t → (f.IsRoot t ↔ t ∈ s))
    (hsg : ∀ t ∈ s, g.IsRoot t) : f = rootProduct s := by
  have G := domain.of_dvd hf hd
  have Hr : f.roots.toFinset = (s : Multiset k).toFinset := by
    ext t
    rw [Multiset.mem_toFinset,mem_roots hf.ne_zero,Multiset.mem_toFinset]
    change f.IsRoot t ↔ t ∈ s
    exact ⟨fun h => (H t (root_of_divisor hd h)).mp h,fun h => (H t (hsg t h)).mpr h⟩
  have hr := Multiset.Nodup.toFinset_inj (Polynomial.nodup_roots G.separable) (Multiset.coe_nodup.mpr hs) Hr
  have hr' : f.roots = (rootProduct s).roots := hr.trans (rootProduct_roots s).symm
  rw [G.splits.eq_prod_roots_of_monic hf,hr']
  exact ((product_domain s hs).splits.eq_prod_roots_of_monic (product_domain s hs).monic).symm

/-- The scan really stops at level zero. Its returned factors are the
original marked products, including the complementary level-one fibre. -/
theorem actual_first_split :
    split true digit g = some ⟨0,rootProduct zeroLevel,rootProduct oneLevel⟩ := by
  let d := levelFactor g (countPoly true digit g) 0
  let q := g /ₘ d
  have B := split_test_monic_gcd g (countPoly true digit g-C (0:k)) domain.monic domain.separable
  have L (t : k) (ht : g.IsRoot t) := native_level_labels authentic domain dvd_rfl actual_scope.1
    actual_scope.2.1 actual_scope.2.2.1 actual_scope.2.2.2 true 0 (Nat.zero_le _) t ht
  have L0 (t : k) (ht : g.IsRoot t) : d.IsRoot t ↔ t ∈ zeroLevel := by
    rw [(L t ht).1,actual_zero_counts t ht,root_zeros t ht]
    by_cases he : t ∈ oneLevel <;> simp [he]
  have L1 (t : k) (ht : g.IsRoot t) : q.IsRoot t ↔ t ∈ oneLevel := by
    rw [(L t ht).2,actual_zero_counts t ht]
    by_cases he : t ∈ oneLevel <;> simp [he]
  have h0 : g.IsRoot (0:k) := (root_iff _).mpr (by decide)
  have h1 : g.IsRoot (1:k) := (root_iff _).mpr (by decide)
  have hgood := properSplit_of_hit_miss domain.monic B.1 B.2.2.1
    ((L0 0 h0).mpr (by decide)) (fun he => (by decide : (1:k) ∉ zeroLevel) ((L0 1 h1).mp he)) h1
  have hd : d = rootProduct zeroLevel := list_product_piece d B.1 ⟨q,B.2.2.1.symm⟩ zeroLevel
    (by decide) L0 (fun t ht => (root_iff t).mpr ((by decide : ∀ v:k, v ∈ zeroLevel → v ∈ marks) t ht))
  have hq : q = rootProduct oneLevel := list_product_piece q B.2.1
    ⟨d,(mul_comm d q ▸ B.2.2.1).symm⟩ oneLevel
    (by decide) L1 (fun t ht => (root_iff t).mpr ((by decide : ∀ v:k, v ∈ oneLevel → v ∈ marks) t ht))
  have H : List.range (valency g+1) = [0,1,2,3] := by rw [valency,degree]; rfl
  rw [split,H,scanLevels]
  change (if 0 < d.natDegree ∧ d.natDegree < g.natDegree then some ⟨0,d,q⟩
    else scanLevels g (countPoly true digit g) [1,2,3]) = _
  rw [ite_eq_left ⟨hgood.leftPositive,hgood.leftStrict⟩,hd,hq]

#check actual_zero_counts
#check native_count_values
#check actual_first_split

end PrimeFieldFactorization.NewtonCellNativeCountF23
