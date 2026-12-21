module

public import FactorizationAlgebra.RetainedNewtonNeighbors

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonNeighbors

namespace PrimeFieldFactorization.NewtonNeighborsF43

local instance newtonNeighborPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩
abbrev k := ZMod 43
noncomputable def g : k[X] := X^7-1

theorem degree : g.natDegree = 7 := by
  unfold g
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]

private theorem root_iff (t : k) : g.IsRoot t ↔ t^7=1 := by
  unfold g
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]

theorem domain : SplitDomain g := by
  have hm : g.Monic := (monic_X_pow 7).sub_of_left (by simp)
  have H : ((X:k[X])^43-X).Splits := Polynomial.splits_X_pow_char_sub_X k 43
  have hn : (X^43-X:k[X]) ≠ 0 :=
    ((monic_X_pow 43).sub_of_left (by simp : (X:k[X]).degree < (X^43:k[X]).degree)).ne_zero
  have hs : g.Splits := H.of_dvd hn ⟨X*(X^35+X^28+X^21+X^14+X^7+1),by unfold g; ring⟩
  have hsep : g.Separable := by
    simpa only [g,C_1] using separable_X_pow_sub_C (n := 7) (1:k) (by decide) one_ne_zero
  exact ⟨hm,hs,hsep⟩

def primary : PrimaryData 43 where
  u := -1
  k := 0
  t := 21
  odd_t := ⟨10,rfl⟩
  order_u := orderOf_eq_prime (p := 2) (by decide) (by decide)
  ambient := by decide

noncomputable def digit : Bi 43 := binaryPrimaryDigit primary g

theorem authentic : AuthenticDigit primary g digit :=
  binaryPrimaryDigit_authentic primary g (by decide)

private theorem edge_iff_nonsquare (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (edgeTensor digit) t u = 1 ↔ (u-t)^21 = -1 := by
  by_cases he : t=u
  · subst u
    rw [primary_edge_diagonal authentic ht,sub_self,zero_pow (by decide : (21:ℕ)≠0)]
    simp
  · obtain ⟨i,hi,huD,hD⟩ := authentic.offDiagonal t ht u hu he
    change i < 2 at hi
    rw [atPair_edge,atPair_mask,ite_eq_right he,hD]
    change (1-(if i<1 then 0 else 1):k)=1 ↔ _
    change (-1:k)^i = (t-u)^21 at huD
    have huNeg : (u-t)^21 = -((t-u)^21) := by
      rw [show u-t=-(t-u) by ring, (show Odd (21:ℕ) from ⟨10,rfl⟩).neg_pow]
    rw [huNeg,← huD]
    have horient : ∀ i:Fin 2, ((1-(if i.val<1 then 0 else 1):k)=1 ↔ -((-1:k)^i.val)=-1) := by decide
    exact horient ⟨i,hi⟩

private theorem scaled_neighbors (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    (u-t)^21 = -1 ↔ u=4*t ∨ u=21*t ∨ u=35*t := by
  have ht7 := (root_iff t).mp ht
  have hu7 := (root_iff u).mp hu
  have ht0 : t≠0 := by
    intro he
    simp [he] at ht7
  have q7 : (u/t)^7=1 := by rw [div_pow,hu7,ht7,div_one]
  have t21 : t^21=1 := by rw [show (21:ℕ)=7*3 by decide,pow_mul,ht7,one_pow]
  rw [show u-t=(u/t-1)*t by rw [sub_mul,one_mul,div_mul_cancel₀ _ ht0],mul_pow,t21,mul_one]
  have H : ∀ v:k, v^7=1 → ((v-1)^21=-1 ↔ v=4 ∨ v=21 ∨ v=35) := by decide
  rw [H _ q7,div_eq_iff ht0,div_eq_iff ht0,div_eq_iff ht0]

/-- Independently larger fixture: the actual aligned seventh-root
tournament has three neighbors per fibre, not the previous two. -/
theorem actual_neighbors (t : k) (ht : g.IsRoot t) :
    neighbors digit g t = {4*t,21*t,35*t} := by
  have H : ∀ t:k, t^7=1 → (4*t)^7=1 ∧ (21*t)^7=1 ∧ (35*t)^7=1 := by decide
  have ht7 := H t ((root_iff t).mp ht)
  ext u
  rw [neighbors,Finset.mem_filter,Multiset.mem_toFinset,mem_roots domain.monic.ne_zero,
    Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨hu,he⟩
    exact (scaled_neighbors t u ht hu).mp ((edge_iff_nonsquare t u ht hu).mp he)
  · intro hu
    have hu' : g.IsRoot u := by
      rcases hu with he | he | he
      · rw [he]; exact (root_iff _).mpr ht7.1
      · rw [he]; exact (root_iff _).mpr ht7.2.1
      · rw [he]; exact (root_iff _).mpr ht7.2.2
    exact ⟨hu',(edge_iff_nonsquare t u ht hu').mpr ((scaled_neighbors t u ht hu').mpr hu)⟩

private theorem distinct (t : k) (ht : g.IsRoot t) :
    4*t≠21*t ∧ 4*t≠35*t ∧ 21*t≠35*t :=
  (by decide : ∀ t:k, t^7=1 → 4*t≠21*t ∧ 4*t≠35*t ∧ 21*t≠35*t) t ((root_iff t).mp ht)

theorem degree_pos : 0 < g.natDegree := by rw [degree]; decide

private theorem degreePoly_eval (t : k) (ht : g.IsRoot t) :
    (degreePolynomial digit g).eval t = 3 := by
  have h := moment_eval authentic domain dvd_rfl degree_pos t ht 0
  obtain ⟨h12,h13,h23⟩ := distinct t ht
  rw [actual_neighbors t ht,Finset.sum_insert (by simpa using And.intro h12 h13),
    Finset.sum_pair h23, pow_zero,pow_zero,pow_zero] at h
  have hc : (1+1+1:k)=3 := by decide
  simpa only [moment,pow_zero,mul_one,degreePolynomial,← add_assoc,hc] using h

/-- The literal native row-degree remainder is constant; the general
regularity theorem thus returns valency three on this very chart. -/
theorem actual_regular :
    degreeRep g (degreePolynomial digit g) = 3 := by
  have hne : g≠1 := by
    intro h
    have hn := degree
    rw [h,natDegree_one] at hn
    omega
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ g.roots.toFinset
  · intro t ht
    have hrt := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp ht)
    rw [degreeRep,eval_remainder_at_root _ hrt,degreePoly_eval t hrt]
    simp
  · rw [domain.root_card,max_lt_iff]
    refine ⟨natDegree_modByMonic_lt _ domain.monic hne,?_⟩
    rw [degree]
    simp

/-- A genuinely new wider output: at every first root, the polynomial
returned by the guarded Newton acquisition is the three actual factors. -/
theorem actual_cubic_fibre (t : k) (ht : g.IsRoot t) :
    (cell digit g domain.monic degree_pos 3).map (markSpecialization g t ht) =
      (X-C (4*t))*(X-C (21*t))*(X-C (35*t)) := by
  have hc : (degreeRep g (degreePolynomial digit g)).natDegree = 0 := by rw [actual_regular]; simp
  have h := regular_cell_specializes authentic domain dvd_rfl degree_pos (by rw [degree]; decide) hc t ht
  obtain ⟨h12,h13,h23⟩ := distinct t ht
  rw [degree,actual_neighbors t ht,Finset.prod_insert (by simpa using And.intro h12 h13),
    Finset.prod_pair h23] at h
  simpa only [mul_assoc] using h

#check actual_neighbors
#check actual_regular
#check actual_cubic_fibre

end PrimeFieldFactorization.NewtonNeighborsF43
