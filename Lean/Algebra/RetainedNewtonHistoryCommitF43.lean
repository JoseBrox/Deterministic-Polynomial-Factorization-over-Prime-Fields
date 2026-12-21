module

public import FactorizationAlgebra.RetainedNewtonHistoryCommit
public import RetainedNewtonHistoryStepF43

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.BalancedRootRecursion
open PrimeFieldFactorization.NativePrimaryTournament PrimeFieldFactorization.NativePrimaryTournament.AcquiredNeighbors
open PrimeFieldFactorization.NativePrimaryTournament.NewtonCellHistory
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryEval
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryStep
open PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryCommit

namespace PrimeFieldFactorization.NewtonHistoryCommitF43

open NewtonNeighborsF43 NewtonCellCountF43 NewtonCellHistoryF43 NewtonHistoryAtomF43
open NewtonCellAllLevels (indicator active)
open NewtonHistoryAtom (BitOn taskCap points packet packets native native_none uniform_miss const_count single_active_iff_constant refine_on_miss)

local instance commitPrime43 : Fact (Nat.Prime 43) := ⟨by decide⟩

noncomputable def diagonal : Bi 43 := reduceTensor g (1-unitMask 43)
noncomputable def converse : Bi 43 := transpose g edge
noncomputable def seed : State 43 := ⟨[diagonal,edge,converse],[edge,diagonal,converse],extra 0 3⟩
noncomputable def splitSeed : State 43 := appendChildren seed [diagonal] [converse] expectedParts
noncomputable def tail : List Task := Task.product 0 0 :: (wave 1 ++ wave 2 ++ wave 3 ++ wave 4)
noncomputable def post : State 43 := { splitSeed with pending := tail }

theorem actual_seed_split : insert digit g seed [diagonal] [converse] = some splitSeed :=
  insert_eq digit g seed [diagonal] [converse] expectedParts rfl NewtonCellAllLevelsF43.actual_relative

private theorem root_iff (t : k) : g.IsRoot t ↔ t^7=1 := by
  unfold g
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]

def roots43 : Finset k := {1,4,11,16,21,35,41}

theorem roots_exact : g.roots.toFinset=roots43 := by
  ext t
  rw [Multiset.mem_toFinset,mem_roots domain.monic.ne_zero,root_iff]
  exact (by decide : ∀ t:k, t^7=1 ↔ t ∈ roots43) t

def row (t u : k) : k := if u=4*t ∨ u=21*t ∨ u=35*t then 1 else 0

theorem edge_values (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) : atPair edge t u = row t u := by
  rw [edge,reduceTensor_preserves_pair _ ht hu]
  have hr : u ∈ g.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots domain.monic.ne_zero).mpr hu)
  have he : atPair (edgeTensor digit) t u = 0 ∨ atPair (edgeTensor digit) t u = 1 := by
    by_cases H : t=u
    · subst u; exact Or.inl (primary_edge_diagonal authentic ht)
    · exact (primary_edge_opposite authentic ht hu H).1
  have H : atPair (edgeTensor digit) t u = 1 ↔ u=4*t ∨ u=21*t ∨ u=35*t := by
    have hu' : u ∈ neighbors digit g t ↔ u=4*t ∨ u=21*t ∨ u=35*t := by rw [actual_neighbors t ht]; simp
    simp only [neighbors,Finset.mem_filter,hr,true_and] at hu'
    exact hu'
  rcases he with hz | ho
  · rw [hz,row,ite_eq_right (fun hc => zero_ne_one (hz.symm.trans (H.mpr hc)))]
  · rw [ho,row,ite_eq_left (H.mp ho)]

theorem diagonal_values (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair diagonal t u = if u=t then 1 else 0 := by
  rw [diagonal,reduceTensor_preserves_pair _ ht hu]
  change pairHom t u _ = _
  rw [map_sub,map_one,show pairHom t u (unitMask 43) = (if t=u then 0 else 1) from atPair_mask t u]
  by_cases H : u=t
  · subst u; simp
  · simp [H,Ne.symm H]

theorem converse_values (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair converse t u = if u=16*t ∨ u=41*t ∨ u=11*t then 1 else 0 := by
  have equiv (a b : k) (E : a*b=1) : t=a*u ↔ u=b*t := by
    have E' : b*a=1 := (mul_comm b a).trans E
    constructor
    · intro h
      rw [h,← mul_assoc,E',one_mul]
    · intro h
      rw [h,← mul_assoc,E,one_mul]
  rw [converse,transpose_eval domain degree_pos _ t u ht hu,edge_values u t hu ht,row]
  simp only [equiv 4 11 (by decide),equiv 21 41 (by decide),equiv 35 16 (by decide),
    or_comm,or_left_comm]

noncomputable def square : Bi 43 := ordered g edge edge

def squareValues (t u : k) : k := ∑ z ∈ roots43, row t z * row z u

theorem square_values (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) : atPair square t u = squareValues t u := by
  rw [square,ordered_eval domain degree_pos _ _ t u ht hu,squareValues]
  refine Finset.sum_congr roots_exact fun z hz => ?_
  have hz₀ : z ∈ g.roots.toFinset := by rwa [roots_exact]
  have hz' := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz₀)
  rw [edge_values t z ht hz',edge_values z u hz' hu]

/-- These are exact path counts for the one genuine ordered product. -/
theorem square_table (t : k) (ht : g.IsRoot t) :
    squareValues t t = 0 ∧ squareValues t (4*t)=2 ∧ squareValues t (21*t)=1 ∧
    squareValues t (35*t)=0 ∧ squareValues t (16*t)=1 ∧ squareValues t (41*t)=2 ∧ squareValues t (11*t)=3 :=
  (by decide +kernel : ∀ t:k, t^7=1 → squareValues t t=0 ∧ squareValues t (4*t)=2 ∧
    squareValues t (21*t)=1 ∧ squareValues t (35*t)=0 ∧ squareValues t (16*t)=1 ∧
    squareValues t (41*t)=2 ∧ squareValues t (11*t)=3) t ((root_iff t).mp ht)

theorem split_atoms : splitSeed.atoms =
    [diagonal,indicator digit g 0,indicator digit g 1,indicator digit g 2,converse] := rfl
theorem split_history : splitSeed.history =
    [edge,diagonal,converse,indicator digit g 0,indicator digit g 1] := rfl
theorem seeded_head : splitSeed.pending = .transpose 0 :: tail := by
  change extra 0 3 ++ extra 3 2 = _
  simp [extra,wave,tail,List.append_assoc]

private theorem root_scale (r : k) (hr : r^7=1) (t : k) (ht : g.IsRoot t) : g.IsRoot (r*t) := by
  apply (root_iff _).mpr
  rw [mul_pow,hr,(root_iff t).mp ht,one_mul]

private theorem converse_distinct (t : k) (ht : g.IsRoot t) :
    16*t≠41*t ∧ 16*t≠11*t ∧ 41*t≠11*t :=
  (by decide +kernel : ∀ t:k, t^7=1 → 16*t≠41*t ∧ 16*t≠11*t ∧ 41*t≠11*t) t ((root_iff t).mp ht)

private theorem constant_unchanged (A P : Bi 43) (cap j n : ℕ) (hcp : cap<43) (hj : j≤cap) (hn : 0<n)
    (HA : BitOn g A) (H : ∀ t, g.IsRoot t → ∀ l, (points g A P l t).card = if l=j then n else 0)
    (Hval : ∀ t u, g.IsRoot t → g.IsRoot u → atPair A t u=1 → (atPair P t u).val=j) :
    NewtonHistoryAtom.refine g A P cap = .unchanged (some (packet g A P j)) := by
  have hnativ : native g (packets g A P cap) = none := by
    apply (native_none g _).mpr
    intro B hB
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hB
    exact uniform_miss domain degree_pos HA l (if l=j then n else 0)
      ((Nat.lt_succ_iff.mp (List.mem_range.mp hl)).trans_lt hcp) (fun t ht => H t ht l)
  have ht : g.IsRoot (1 : k) := (root_iff _).mpr (by decide)
  have hcard : 0 < (points g A P j 1).card := by simpa [H 1 ht j] using hn
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hcard
  obtain ⟨hr,ha,_⟩ := Finset.mem_filter.mp hu
  have hS : active (packets g A P cap) = [packet g A P j] :=
    (single_active_iff_constant domain degree_pos count_chart_small HA cap hcp hnativ
      ⟨1,u,ht,(mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hr),ha⟩
      (fun t u ht hu ha => (Hval t u ht hu ha).trans_le hj) j hj).mpr Hval
  rw [refine_on_miss g A P cap hnativ,hS]

private theorem singleton_unchanged (A P : Bi 43) (cap j : ℕ) (hcp : cap<43) (hj : j≤cap)
    (f : k → k) (Hf : ∀ t, g.IsRoot t → g.IsRoot (f t))
    (HA : ∀ t u, g.IsRoot t → g.IsRoot u → atPair A t u = if u=f t then 1 else 0)
    (Hval : ∀ t, g.IsRoot t → (atPair P t (f t)).val=j) :
    NewtonHistoryAtom.refine g A P cap = .unchanged (some (packet g A P j)) := by
  have atom : BitOn g A := fun t u ht hu => by rw [HA t u ht hu]; split <;> simp
  have Hval' (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) (ha : atPair A t u=1) :
      (atPair P t u).val=j := by
    rw [HA t u ht hu] at ha
    have he : u=f t := by by_contra hn; simp [hn] at ha
    rw [he,Hval t ht]
  apply constant_unchanged A P cap j 1 hcp hj (by decide) atom _ Hval'
  intro t ht l
  have E : points g A P l t = if l=j then {f t} else ∅ := by
    ext u
    rw [points,Finset.mem_filter]
    constructor
    · rintro ⟨hr,ha,hv⟩
      have hu := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hr)
      rw [Hval' t u ht hu ha] at hv
      have e : u=f t := by
        rw [HA t u ht hu] at ha
        by_contra h
        simp [h] at ha
      simp [← hv,e]
    · by_cases hl : l=j
      · subst l
        simp only [ite_true,Finset.mem_singleton]
        rintro rfl
        exact ⟨Multiset.mem_toFinset.mpr ((mem_roots domain.monic.ne_zero).mpr (Hf t ht)),
          by rw [HA t _ ht (Hf t ht),ite_eq_left rfl],Hval t ht⟩
      · simp [hl]
  rw [E]
  split <;> simp

private theorem transpose_singletons :
    (∃ o, NewtonHistoryAtom.refine g diagonal converse 1 = .unchanged o) ∧
    ∀ i<3, ∃ o, NewtonHistoryAtom.refine g (indicator digit g i) converse 1 = .unchanged o := by
  constructor
  · refine ⟨_,singleton_unchanged diagonal converse 1 0 (by decide) (by decide) id (fun _ h => h)
      diagonal_values ?_⟩
    intro t ht
    have H (r : k) (hr : r≠1) : t ≠ r*t := by
      intro he
      have hnt : t≠0 := by intro e; simp [e,g,IsRoot.def] at ht
      exact hr (mul_right_cancel₀ hnt (he.symm.trans (one_mul t).symm))
    change (atPair converse t t).val=0
    rw [converse_values t t ht ht,ite_eq_right (by
      push Not
      exact ⟨H 16 (by decide),H 41 (by decide),H 11 (by decide)⟩),ZMod.val_zero]
  · intro i hi
    refine ⟨_,singleton_unchanged (indicator digit g i) converse 1 0 (by decide) (by decide)
      (fun t => scale i*t) (scale_isRoot i hi) (atoms_truth i hi) ?_⟩
    intro t ht
    have hnt : t≠0 := by intro e; simp [e,g,IsRoot.def] at ht
    have H : ¬(scale i*t=16*t ∨ scale i*t=41*t ∨ scale i*t=11*t) := by
      intro h
      have E : ¬(scale i=16 ∨ scale i=41 ∨ scale i=11) :=
        (by decide : ∀ v : Fin 3, ¬(scale v.val=16 ∨ scale v.val=41 ∨ scale v.val=11)) ⟨i,hi⟩
      rcases h with h | h | h
      exacts [E (Or.inl (mul_right_cancel₀ hnt h)),E (Or.inr (Or.inl (mul_right_cancel₀ hnt h))),
        E (Or.inr (Or.inr (mul_right_cancel₀ hnt h)))]
    rw [converse_values t _ ht (scale_isRoot i hi t ht),ite_eq_right H,ZMod.val_zero]

private theorem transpose_converse_unchanged :
    ∃ o, NewtonHistoryAtom.refine g converse converse 1 = .unchanged o := by
  have B : BitOn g converse := fun t u ht hu => by rw [converse_values t u ht hu]; split <;> simp
  have C (t u : k) (ht : g.IsRoot t) (hu : g.IsRoot u) (h : atPair converse t u=1) :
      (atPair converse t u).val=1 := by rw [h]; decide
  refine ⟨_,constant_unchanged converse converse 1 1 3 (by decide) (by decide) (by decide) B ?_ C⟩
  intro t ht j
  have E : points g converse converse j t = if j=1 then {16*t,41*t,11*t} else ∅ := by
    ext u
    rw [points,Finset.mem_filter]
    constructor
    · rintro ⟨hr,he,hj⟩
      have hu := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hr)
      have hr' : u=16*t ∨ u=41*t ∨ u=11*t := by
        rw [converse_values t u ht hu] at he
        by_contra h; simp [h] at he
      rw [← hj,C t u ht hu he]
      simpa using hr'
    · by_cases H : j=1
      · subst j
        simp only [ite_true,Finset.mem_insert,Finset.mem_singleton]
        intro h
        have hu : g.IsRoot u := by rcases h with rfl | rfl | rfl <;> exact root_scale _ (by decide) t ht
        have hv : atPair converse t u=1 := by rw [converse_values t u ht hu,ite_eq_left h]
        exact ⟨Multiset.mem_toFinset.mpr ((mem_roots domain.monic.ne_zero).mpr hu),hv,C t u ht hu hv⟩
      · simp [H]
  rw [E]
  obtain ⟨h1,h2,h3⟩ := converse_distinct t ht
  by_cases H : j=1
  · rw [ite_eq_left H,ite_eq_left H,Finset.card_insert_of_notMem (by simpa using And.intro h1 h2),
      Finset.card_pair h3]
  · rw [ite_eq_right H,ite_eq_right H,Finset.card_empty]

theorem actual_first_pop : take g splitSeed = .advanced (.transpose 0) post := by
  have H : evaluate g splitSeed (.transpose 0)=some converse := by
    apply eval_transpose
    rw [split_history]; rfl
  change take g splitSeed = .advanced (.transpose 0) {splitSeed with pending := tail}
  apply take_on_all_unchanged g splitSeed (.transpose 0) tail converse seeded_head H
  intro A hA
  rw [split_atoms] at hA
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl
  · exact transpose_singletons.1
  · exact transpose_singletons.2 0 (by decide)
  · exact transpose_singletons.2 1 (by decide)
  · exact transpose_singletons.2 2 (by decide)
  · exact transpose_converse_unchanged

private theorem square_singletons :
    (∃ o, NewtonHistoryAtom.refine g diagonal square 7 = .unchanged o) ∧
    ∀ i<3, ∃ o, NewtonHistoryAtom.refine g (indicator digit g i) square 7 = .unchanged o := by
  constructor
  · refine ⟨_,singleton_unchanged diagonal square 7 0 (by decide) (by decide) id (fun _ h => h) diagonal_values ?_⟩
    intro t ht
    change (atPair square t t).val=0
    rw [square_values t t ht ht,(square_table t ht).1,ZMod.val_zero]
  · intro i hi
    refine ⟨_,singleton_unchanged (indicator digit g i) square 7 (if i=0 then 2 else if i=1 then 1 else 0)
      (by decide) (by interval_cases i <;> decide) (fun t => scale i*t) (scale_isRoot i hi) (atoms_truth i hi) ?_⟩
    intro t ht
    rw [square_values t _ ht (scale_isRoot i hi t ht)]
    have H := (square_table t ht).2
    interval_cases i
    · change (squareValues t (4*t)).val=2
      rw [H.1]; decide
    · change (squareValues t (21*t)).val=1
      rw [H.2.1]; decide
    · change (squareValues t (35*t)).val=0
      rw [H.2.2.1]; decide

theorem converse_product_fiber (j : ℕ) (t : k) (ht : g.IsRoot t) :
    points g converse square j t = if j=1 then {16*t} else if j=2 then {41*t} else if j=3 then {11*t} else ∅ := by
  have h16 := root_scale 16 (by decide) t ht
  have h41 := root_scale 41 (by decide) t ht
  have h11 := root_scale 11 (by decide) t ht
  have T := (square_table t ht).2.2.2
  have hV16 : (atPair square t (16*t)).val=1 := by rw [square_values t _ ht h16,T.2.1]; decide
  have hV41 : (atPair square t (41*t)).val=2 := by rw [square_values t _ ht h41,T.2.2.1]; decide
  have hV11 : (atPair square t (11*t)).val=3 := by rw [square_values t _ ht h11,T.2.2.2]; decide
  have hr (u : k) (hu : g.IsRoot u) : u ∈ g.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots domain.monic.ne_zero).mpr hu)
  ext u
  rw [points,Finset.mem_filter]
  constructor
  · rintro ⟨hr',ha,hj⟩
    have hu := (mem_roots domain.monic.ne_zero).mp (Multiset.mem_toFinset.mp hr')
    have h : u=16*t ∨ u=41*t ∨ u=11*t := by
      rw [converse_values t u ht hu] at ha
      by_contra he; simp [he] at ha
    rcases h with rfl | rfl | rfl
    · rw [hV16] at hj; simp [← hj]
    · rw [hV41] at hj; simp [← hj]
    · rw [hV11] at hj; simp [← hj]
  · by_cases h1 : j=1
    · subst j
      simp only [ite_true,Finset.mem_singleton]
      rintro rfl
      exact ⟨hr _ h16,by simp [converse_values _ _ ht h16],hV16⟩
    · rw [ite_eq_right h1]
      by_cases h2 : j=2
      · subst j
        simp only [ite_true,Finset.mem_singleton]
        rintro rfl
        exact ⟨hr _ h41,by simp [converse_values _ _ ht h41],hV41⟩
      · rw [ite_eq_right h2]
        by_cases h3 : j=3
        · subst j
          simp only [ite_true,Finset.mem_singleton]
          rintro rfl
          exact ⟨hr _ h11,by simp [converse_values _ _ ht h11],hV11⟩
        · simp [h3]

noncomputable def parts : List (NewtonCellAllLevels.Packet 43) :=
  [packet g converse square 1,packet g converse square 2,packet g converse square 3]

theorem actual_converse_split : NewtonHistoryAtom.refine g converse square 7 = .relative parts := by
  have H (j : ℕ) (t : k) (ht : g.IsRoot t) :
      (points g converse square j t).card = if 1≤j ∧ j≤3 then 1 else 0 := by
    rw [converse_product_fiber j t ht]
    by_cases hj : 1≤j ∧ j≤3
    · obtain ⟨hl,hu⟩ := hj
      interval_cases j <;> simp
    · rw [ite_eq_right (by omega : j≠1),ite_eq_right (by omega : j≠2),ite_eq_right (by omega : j≠3),ite_eq_right hj,
        Finset.card_empty]
  have B : BitOn g converse := fun t u ht hu => by rw [converse_values t u ht hu]; split <;> simp
  have hn : native g (packets g converse square 7) = none := by
    apply (native_none g _).mpr
    intro C hC
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hC
    have hjp : j<43 := by have J := List.mem_range.mp hj; omega
    exact uniform_miss domain degree_pos B j (if 1≤j ∧ j≤3 then 1 else 0) hjp (fun t ht => H j t ht)
  have h1 : g.IsRoot (1:k) := (root_iff _).mpr (by decide)
  have counts (j : ℕ) (hj : j≤7) :
      ((packet g converse square j).count.coeff 0).val = if 1≤j ∧ j≤3 then 1 else 0 := by
    have E := const_count domain degree_pos B j _ (by omega : j<43) (fun t ht => H j t ht)
    rw [E,coeff_C_zero]
    split <;> decide
  have hr : List.range (7+1) = [0,1,2,3,4,5,6,7] := rfl
  rw [refine_on_miss g _ _ _ hn]
  simp only [active,packets,hr,List.map_cons,List.map_nil,List.filter_cons,List.filter_nil,
    counts 0 (by decide),counts 1 (by decide),counts 2 (by decide),counts 3 (by decide),
    counts 4 (by decide),counts 5 (by decide),counts 6 (by decide),counts 7 (by decide)]
  rfl

theorem actual_relative : take g post = .relative (.product 0 0) 4 parts := by
  have E : evaluate g post (.product 0 0)=some square := by
    apply eval_product
    · change splitSeed.history[0]? = _
      rw [split_history]; rfl
    · change splitSeed.history[0]? = _
      rw [split_history]; rfl
  obtain ⟨oD,hD⟩ := square_singletons.1
  obtain ⟨o0,h0⟩ := square_singletons.2 0 (by decide)
  obtain ⟨o1,h1⟩ := square_singletons.2 1 (by decide)
  obtain ⟨o2,h2⟩ := square_singletons.2 2 (by decide)
  have L : checks g post (.product 0 0) square =
      [.unchanged oD,.unchanged o0,.unchanged o1,.unchanged o2,.relative parts] := by
    rw [checks,show post.atoms=splitSeed.atoms from rfl,split_atoms,taskCap,degree]
    simp only [List.map_cons,List.map_nil,hD,h0,h1,h2,actual_converse_split]
  rw [take,show post.pending = .product 0 0 :: (wave 1 ++ wave 2 ++ wave 3 ++ wave 4) from rfl]
  dsimp only
  rw [E]
  unfold finish
  dsimp only
  rw [L]
  rfl

theorem actual_commit : commitRelative g post = some (splice post 4 parts) :=
  commit_on_relative g post actual_relative

theorem actual_sizes :
    post.atoms.length=5 ∧ post.history.length=5 ∧ post.pending.length=29 ∧
    (splice post 4 parts).atoms.length=7 ∧ (splice post 4 parts).history.length=7 ∧
    (splice post 4 parts).pending.length=55 := by
  refine ⟨rfl,rfl,?_,rfl,rfl,?_⟩
  · change tail.length=29
    simp [tail,wave_length]
  · rw [splice,exact_extra_count]
    change tail.length + (3-1)*(2*5+(3-1)+1) = 55
    simp [tail,wave_length]

#check actual_first_pop
#check actual_relative
#check actual_commit
#check actual_sizes

end PrimeFieldFactorization.NewtonHistoryCommitF43
