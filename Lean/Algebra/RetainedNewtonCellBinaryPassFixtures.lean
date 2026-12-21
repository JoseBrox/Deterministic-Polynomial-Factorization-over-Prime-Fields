module

public import FactorizationAlgebra.RetainedNewtonCellBinaryPass
public import RetainedNewtonCellNativeCountF23
public import RetainedNewtonCellUniformF43

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.ExactMonic.VaryingCell
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.NewtonCellProjection
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellNativeCount
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellBinaryPass

namespace PrimeFieldFactorization.NewtonCellBinaryPassF23

open NewtonCellNativeCountF23
local instance binaryPassPrime23 : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem actual_native : run digit g = .native ⟨0,rootProduct zeroLevel,rootProduct oneLevel⟩ :=
  run_native digit g actual_first_split

end PrimeFieldFactorization.NewtonCellBinaryPassF23

namespace PrimeFieldFactorization.NewtonCellBinaryPassF43

open NewtonNeighborsF43 NewtonCellProjectionF43 NewtonCellCountF43 NewtonCellSingletonF43 NewtonCellUniformF43
open NewtonCellUniform (kept child)
local instance binaryPassPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

theorem actual_no_native : split true digit g = none := by
  apply uniform_no_native authentic domain dvd_rfl degree_pos count_chart_small count_chart_constant valency_pos 1
  intro t ht
  change (AcquiredNeighbors.neighbors digit g t |>.filter
    (fun u => (AcquiredNeighbors.neighbors digit g t ∩ AcquiredNeighbors.neighbors digit g u).card=0)).card = 1
  change (NewtonCellSingleton.zeroMarks digit g t).card = 1
  rw [actual_zeroMarks t ht,Finset.card_singleton]

theorem actual_degree_one_readback : ((countPoly true digit g).coeff 0).val = 1 := by
  have ht : g.IsRoot (1 : k) := by simp [g,IsRoot.def]
  have H := (skipped_count authentic domain dvd_rfl degree_pos count_chart_small
    count_chart_constant valency_pos actual_no_native).2 1 ht |>.1
  change (NewtonCellSingleton.zeroMarks digit g 1).card = _ at H
  rwa [actual_zeroMarks 1 ht,Finset.card_singleton,eq_comm] at H

theorem actual_outer :
    run digit g = .outer 1 (keepIndicator digit g) (dropIndicator digit g) := by
  rw [run_on_miss digit g actual_no_native,actual_degree_one_readback,valency,degree]
  rw [ite_eq_left (by decide : 0 < 1 ∧ 1 < (7-1)/2)]

theorem actual_relative_children :
    UniformCut (selectedCell digit g domain.monic degree_pos)
      (child true digit g domain.monic degree_pos 1)
      ((X-C (21*AdjoinRoot.root g))*(X-C (35*AdjoinRoot.root g))) := by
  rw [← actual_quadratic]
  have H := outer_child_partition authentic domain dvd_rfl degree_pos count_chart_small
    count_chart_constant valency_pos actual_no_native
  dsimp only at H
  rw [actual_degree_one_readback, valency, degree] at H
  exact H (by decide) (by decide)

#check NewtonCellBinaryPassF23.actual_native
#check actual_outer
#check actual_relative_children

end PrimeFieldFactorization.NewtonCellBinaryPassF43


namespace PrimeFieldFactorization.NewtonCellBinaryPassF7

open AcquiredNeighbors NewtonCellUniform
local instance binaryPassPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
abbrev k := ZMod 7
def marks : List k := [1,2,4]
noncomputable def g : k[X] := rootProduct marks

theorem domain : SplitDomain g := by
  have H (s : List k) : (rootProduct s).Monic ∧ (rootProduct s).Splits := by
    induction s with
    | nil => exact ⟨monic_one,Splits.one⟩
    | cons a t ih => exact ⟨(monic_X_sub_C a).mul ih.1,(Splits.X_sub_C a).mul ih.2⟩
  refine ⟨(H marks).1,(H marks).2,(nodup_roots_iff_of_splits (H marks).1.ne_zero (H marks).2).mp ?_⟩
  rw [rootProduct_roots]
  decide

theorem degree : g.natDegree = 3 := by
  rw [domain.splits.natDegree_eq_card_roots,g,rootProduct_roots]
  decide

theorem root_iff (t : k) : g.IsRoot t ↔ t ∈ marks := by
  rw [← mem_roots domain.monic.ne_zero,g,rootProduct_roots]
  rfl

def primary : PrimaryData 7 where
  u := -1
  k := 0
  t := 3
  odd_t := ⟨1,rfl⟩
  order_u := orderOf_eq_prime (p := 2) (by decide) (by decide)
  ambient := by decide

noncomputable def digit : Bi 7 := binaryPrimaryDigit primary g

theorem authentic : AuthenticDigit primary g digit :=
  binaryPrimaryDigit_authentic primary g (by decide)

def refNeighbors (t : k) : Finset k :=
  (marks : Multiset k).toFinset.filter fun u => (t-u)^3 = 1

theorem neighbors_eq (t : k) (ht : g.IsRoot t) : neighbors digit g t = refNeighbors t := by
  have edge (u : k) (hu : g.IsRoot u) : atPair (edgeTensor digit) t u = 1 ↔ (t-u)^3 = 1 := by
    by_cases E : t = u
    · subst u
      rw [primary_edge_diagonal authentic ht,sub_self,zero_pow (by decide : (3:ℕ)≠0)]
    · obtain ⟨i,hi,hu',hbit⟩ := authentic.offDiagonal t ht u hu E
      have hi' : i<2 := hi
      have A : i=0 ∨ i=1 := by omega
      rw [atPair_edge,atPair_mask,ite_eq_right E,hbit]
      rcases A with rfl | rfl
      · have h3 : (t-u)^3 = 1 := by simpa [primary] using hu'.symm
        simp [PrimaryData.half,primary,h3]
      · have h3 : (t-u)^3 = -1 := by simpa [primary] using hu'.symm
        have O : (-1:k) ≠ 1 := by decide
        simp [PrimaryData.half,primary,h3,O]
  ext u
  rw [neighbors,refNeighbors,Finset.mem_filter,Finset.mem_filter,g,rootProduct_roots]
  constructor
  · rintro ⟨hm,he⟩
    exact ⟨hm,(edge u ((root_iff u).mpr (Multiset.mem_toFinset.mp hm))).mp he⟩
  · rintro ⟨hm,he⟩
    exact ⟨hm,(edge u ((root_iff u).mpr (Multiset.mem_toFinset.mp hm))).mpr he⟩

private theorem tables (t : k) (ht : t ∈ marks) :
    (refNeighbors t).card = 1 ∧ ((refNeighbors t).filter fun u => (refNeighbors t ∩ refNeighbors u).card=0).card=1 :=
  (by decide +kernel : ∀ t:k, t ∈ marks → (refNeighbors t).card=1 ∧
    ((refNeighbors t).filter fun u => (refNeighbors t ∩ refNeighbors u).card=0).card=1) t ht

theorem actual_scope :
    0 < g.natDegree ∧ g.natDegree < 7 ∧
      (degreeRep g (degreePolynomial digit g)).natDegree = 0 ∧ 0 < valency g := by
  have H : degreeRep g (degreePolynomial digit g) = C 1 := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ g.roots.toFinset
    · intro t hmem
      have ht := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hmem)
      have H := moment_eval authentic domain dvd_rfl (by rw [degree]; decide) t ht 0
      rw [neighbors_eq t ht] at H
      simpa only [moment,pow_zero,mul_one,degreePolynomial,Finset.sum_const,nsmul_eq_mul,mul_one,
        (tables t ((root_iff t).mp ht)).1,Nat.cast_one,degreeRep,eval_remainder_at_root _ ht,eval_C] using H
    · rw [domain.root_card,natDegree_C,Nat.max_zero]
      apply natDegree_modByMonic_lt _ domain.monic
      intro he
      have H := congrArg natDegree he
      rw [degree,natDegree_one] at H
      omega
  rw [valency,H,natDegree_C,degree]
  decide

theorem actual_counts (t : k) (ht : g.IsRoot t) : (kept true digit g t).card = 1 := by
  change ((neighbors digit g t).filter (fun u => (neighbors digit g t ∩ neighbors digit g u).card=0)).card = _
  have E : (neighbors digit g t).filter (fun u => (neighbors digit g t ∩ neighbors digit g u).card=0) =
      (refNeighbors t).filter (fun u => (refNeighbors t ∩ refNeighbors u).card=0) := by
    rw [← neighbors_eq t ht]
    apply Finset.filter_congr
    intro u hu
    have hru := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hu).1)
    rw [neighbors_eq u hru]
  rw [E]
  exact (tables t ((root_iff t).mp ht)).2

/-- All outgoing points are kept in the genuine F7 3-cycle. This
is the binary pass's unchanged tag, not a closure-stability claim. -/
theorem actual_unchanged : run digit g = .unchanged 1 := by
  have E := uniform_no_native authentic domain dvd_rfl actual_scope.1 actual_scope.2.1
    actual_scope.2.2.1 actual_scope.2.2.2 1 actual_counts
  have h1 : g.IsRoot (1 : k) := (root_iff 1).mpr (by decide)
  have H := ((skipped_count authentic domain dvd_rfl actual_scope.1 actual_scope.2.1
    actual_scope.2.2.1 actual_scope.2.2.2 E).2 1 h1).1
  rw [actual_counts 1 h1] at H
  rw [run_on_miss digit g E,← H,valency,degree,ite_eq_right (by decide : ¬ (0 < 1 ∧ 1 < (3-1)/2))]

#check actual_unchanged

end PrimeFieldFactorization.NewtonCellBinaryPassF7
