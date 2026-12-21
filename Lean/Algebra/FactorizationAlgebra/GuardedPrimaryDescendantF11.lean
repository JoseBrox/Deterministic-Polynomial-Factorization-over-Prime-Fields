module
public import FactorizationAlgebra.GuardedPrimaryDescendant
public import FactorizationAlgebra.Binary109TensorDigit

@[expose] public section

namespace PrimeFieldFactorization.NativePrimaryTournament.GuardedF11

open Polynomial BalancedRootRecursion
open scoped BigOperators

instance factPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
abbrev K := F 11
def S : PrimaryData 11 where
  u := -1
  k := 0
  t := 5
  odd_t := ⟨2,rfl⟩
  order_u := orderOf_eq_prime (p := 2) (by decide) (by decide)
  ambient := by decide

def all : List K := [1,3,4,5,9]
def low : List K := [3,9]
noncomputable def h : K[X] := rootProduct all
noncomputable def g : K[X] := rootProduct low
noncomputable def D : Bi 11 := binaryPrimaryDigit S h
noncomputable def T : RetainedThresholdPort 11 := referenceThresholdPort 11
private theorem A : AuthenticDigit S h D := binaryPrimaryDigit_authentic S h (by decide)

private theorem dom (s : List K) (N : s.Nodup) : SplitDomain (rootProduct s) := by
  have H (s : List K) : (rootProduct s).Monic ∧ (rootProduct s).Splits := by
    induction s with
    | nil => exact ⟨monic_one, Splits.one⟩
    | cons a t ih => exact ⟨(monic_X_sub_C a).mul ih.1, (Splits.X_sub_C a).mul ih.2⟩
  refine ⟨(H s).1,(H s).2,(nodup_roots_iff_of_splits (H s).1.ne_zero (H s).2).mp ?_⟩
  rw [rootProduct_roots]
  exact Multiset.coe_nodup.mpr N
private theorem H : SplitDomain h := dom all (by decide)
private theorem G : SplitDomain g := dom low (by decide)
private theorem hd : h.natDegree = 5 := by
  rw [H.splits.natDegree_eq_card_roots,h,rootProduct_roots]
  decide
private theorem gd : g.natDegree = 2 := by
  rw [G.splits.natDegree_eq_card_roots,g,rootProduct_roots]
  decide
private theorem g_dvd : g ∣ h := by
  refine ⟨rootProduct ([1,4,5] : List K), ?_⟩
  simp only [g,h,all,low,rootProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
  ring

private theorem root_iff (s : List K) (N : s.Nodup) (a : K) :
    (rootProduct s).IsRoot a ↔ a ∈ s := by
  rw [← mem_roots (dom s N).monic.ne_zero,rootProduct_roots]
  rfl

private def e (x y : K) : K := if x = y then 0 else if (x-y)^5 = 1 then 1 else 0
private theorem edge (x y : K) (hx : h.IsRoot x) (hy : h.IsRoot y) :
    atPair (edgeTensor D) x y = e x y := by
  by_cases E : x = y
  · subst y
    rw [atPair_edge,atPair_mask,A.diagonal x hx]
    simp [e]
  · obtain ⟨i,hi,hu,hbit⟩ := A.offDiagonal x hx y hy E
    have hi' : i < 2 := hi
    have cases : i = 0 ∨ i = 1 := by omega
    rw [atPair_edge,atPair_mask,ite_eq_right E,hbit]
    rcases cases with rfl | rfl
    · have h5 : (x-y)^5 = 1 := by simpa [S] using hu.symm
      simp [PrimaryData.half,S,e,E,h5]
    · have h5 : (x-y)^5 = -1 := by simpa [S] using hu.symm
      have O : (-1:K) ≠ 1 := by decide
      simp [PrimaryData.half,S,e,E,h5,O]

private theorem degreeEval {f : K[X]} (O : SplitDomain f) (J : f ∣ h)
    (pos : 0 < f.natDegree) {x : K} (hx : f.IsRoot x) :
    (degreeRep f (degreePolynomial D f)).eval x =
      ∑ y ∈ f.roots.toFinset, e x y := by
  rw [degreeRep,eval_remainder_at_root _ hx,degreePolynomial, traceDegree_eval O pos]
  apply Finset.sum_congr rfl
  intro y hy
  exact edge _ _ (root_of_divisor J hx)
    (root_of_divisor J ((mem_roots O.monic.ne_zero).mp (Multiset.mem_toFinset.mp hy)))

private theorem parent_degreeRep : degreeRep h (degreePolynomial D h) = C 2 := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ h.roots.toFinset
  · intro x hx'
    have hx := (mem_roots H.monic.ne_zero).mp (Multiset.mem_toFinset.mp hx')
    rw [degreeEval H dvd_rfl (by rw [hd]; decide : 0 < h.natDegree) hx, eval_C,h,rootProduct_roots]
    have Ksum : ∀ a : K, a ∈ all → (∑ y ∈ (all : Multiset K).toFinset, e a y) = 2 := by
      decide +kernel
    exact Ksum x ((root_iff all (by decide) x).mp hx)
  · rw [natDegree_C,Nat.max_zero,H.root_card]
    apply natDegree_modByMonic_lt _ H.monic
    intro he
    have de := congrArg natDegree he
    rw [hd,natDegree_one] at de
    omega

noncomputable def geom (f : K[X]) : K[X] := if f = h then g else 1
noncomputable def pick : K[X] → K[X] := guardedDescendant T D geom

theorem actual_parent_selects_child :
    pick h = g ∧ smallerFactor h (pick h) = g := by
  have E : pick h = g := by
    simp [pick,guardedDescendant,parent_degreeRep,geom]
  refine ⟨E,?_⟩
  rw [E]
  have P := splitFromProperDivisor H G.monic g_dvd (by rw [gd]; decide : 0 < g.natDegree)
    (by rw [gd, hd]; decide : g.natDegree < h.natDegree)
  have dn := P.leftMonic.natDegree_mul P.rightMonic
  rw [P.factorization, hd, gd] at dn
  have ds : g.natDegree ≤ (h /ₘ g).natDegree := by rw [gd]; omega
  simp [smallerFactor,ds]

theorem actual_child_uses_native_cut :
    pick g = cut g (thresholdPolynomial g (degreePolynomial D g)) ∧
    ProperSplit g (pick g) (g /ₘ pick g) ∧ geom g = 1 := by
  have fne : g ≠ h := by intro e; have w := congrArg natDegree e; rw [gd,hd] at w; omega
  have E := guardedDescendant_even T A G g_dvd (by rw [gd]; decide : g.natDegree < 11)
    (by rw [gd]; decide : 0 < g.natDegree) (by rw [gd]; decide) geom
  exact ⟨E.1,E.2,by simp [geom,fne]⟩

theorem actual_oneRoot_enters_native_child :
    oneRoot pick 5 h = oneRoot pick 3 (smallerFactor g (pick g)) := by
  conv_lhs => rw [oneRoot]
  simp only [show ¬h.natDegree ≤ 1 by rw [hd]; decide, ite_false, actual_parent_selects_child.2]
  conv_lhs => rw [oneRoot]
  simp only [show ¬g.natDegree ≤ 1 by rw [gd]; decide, ite_false]

theorem actual_native_factor : pick g = X - C (9 : K) := by
  obtain ⟨E, P, _⟩ := actual_child_uses_native_cut
  have r9 : g.IsRoot (9 : K) := (root_iff low (by decide) _).mpr (by decide)
  have v9 : (degreeRep g (degreePolynomial D g)).eval 9 = 0 := by
    rw [degreeEval G g_dvd (by rw [gd]; decide) r9, g, rootProduct_roots]
    decide +kernel
  have t9 : (thresholdPolynomial g (degreePolynomial D g)).IsRoot (9 : K) := by
    simp [thresholdPolynomial, gd, IsRoot.def, eval_remainder_at_root _ r9, v9]
  have k9 : (pick g).IsRoot (9 : K) := by rw [E]; exact cut_root.mpr ⟨r9,t9⟩
  have d1 : (pick g).natDegree = 1 := by
    have H₁ := P.leftPositive
    have H₂ := P.leftStrict
    rw [gd] at H₂
    omega
  rw [P.leftMonic.eq_X_add_C d1] at k9 ⊢
  have e9 : (9 : K) + (pick g).coeff 0 = 0 := by simpa [IsRoot.def] using k9
  rw [eq_neg_of_add_eq_zero_right e9, map_neg, sub_eq_add_neg]

end PrimeFieldFactorization.NativePrimaryTournament.GuardedF11
