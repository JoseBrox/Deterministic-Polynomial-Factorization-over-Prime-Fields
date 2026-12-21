module

public import FactorizationAlgebra.RetainedNewtonCellBinaryPass

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonCellAllLevels

open AcquiredNeighbors NewtonCellProjection NewtonCellCount NewtonCellNativeCount

variable {p : ℕ} [Fact p.Prime]

noncomputable def paths (D : Bi p) (g : (F p)[X]) (t u : F p) : ℕ :=
  (neighbors D g t ∩ neighbors D g u).card

/-- All Boolean tests share the same ordinary DDᵀ tensor; no new
candidate edge, coordinate or original mark is supplied. -/
noncomputable def levelMask (D : Bi p) (g : (F p)[X]) (j : ℕ) : Bi p :=
  1-(tensor D g-scalarLift (j : F p))^(p-1)

noncomputable def indicator (D : Bi p) (g : (F p)[X]) (j : ℕ) : Bi p :=
  reduceTensor g (edgeTensor D * levelMask D g j)

noncomputable def fiber (D : Bi p) (g : (F p)[X]) (j : ℕ) (t : F p) : Finset (F p) :=
  (neighbors D g t).filter fun u => paths D g t u=j

structure Packet (p : ℕ) where
  level : ℕ
  chart : Bi p
  count : (F p)[X]

/-- Retain the actual rectangular indicator and its one native trace.
Later phases consult this packet, not a second trace or a root list. -/
noncomputable def packet (D : Bi p) (g : (F p)[X]) (j : ℕ) : Packet p :=
  let B := indicator D g j
  ⟨j,B,degreeRep g (traceDegree B g)⟩

noncomputable def packets (D : Bi p) (g : (F p)[X]) : List (Packet p) :=
  (List.range (valency g+1)).map (packet D g)

theorem paths_le {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (t u : F p) (ht : g.IsRoot t) : paths D g t u ≤ valency g :=
  (Finset.card_le_card Finset.inter_subset_left).trans_eq (NewtonNeighbors.regular_valency HA G hg hp hgp hc t ht)

theorem paths_lt {g : (F p)[X]} (G : SplitDomain g) (hgp : g.natDegree < p)
    (D : Bi p) (t u : F p) : paths D g t u < p := by
  have H : neighbors D g t ∩ neighbors D g u ⊆ g.roots.toFinset :=
    fun x hx => (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
  exact (Finset.card_le_card H).trans_lt (by rwa [G.root_card])

theorem levelMask_eval {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p) (j : ℕ) (hj : j ≤ valency g)
    (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (levelMask D g j) t u = if paths D g t u=j then 1 else 0 := by
  change pairHom t u _ = _
  rw [levelMask,map_sub,map_one,map_pow,map_sub,pairHom_scalar,
    show pairHom t u (tensor D g) = (paths D g t u : F p) from tensor_eval HA G hg hp t u ht hu]
  have hjp : j < p := by unfold valency at hj; omega
  by_cases hd : paths D g t u=j
  · rw [hd,sub_self,zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt),sub_zero,ite_eq_left rfl]
  · have H : (paths D g t u : F p) - (j : F p) ≠ 0 := by
      intro he
      apply hd
      have E := (ZMod.natCast_eq_natCast_iff' (paths D g t u) j p).mp (sub_eq_zero.mp he)
      rwa [Nat.mod_eq_of_lt (paths_lt G hgp D t u),Nat.mod_eq_of_lt hjp] at E
    rw [ZMod.pow_card_sub_one_eq_one H,sub_self,ite_eq_right hd]

theorem indicator_eval {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p) (j : ℕ) (hj : j ≤ valency g)
    (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (indicator D g j) t u = if u ∈ fiber D g j t then 1 else 0 := by
  rw [indicator,reduceTensor_preserves_pair _ ht hu]
  change pairHom t u (_ * _) = _
  rw [map_mul,show pairHom t u (levelMask D g j) = _ from levelMask_eval HA G hg hp hgp j hj t u ht hu]
  have hr : u ∈ g.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots G.monic.ne_zero).mpr hu)
  have he : atPair (edgeTensor D) t u = 0 ∨ atPair (edgeTensor D) t u = 1 := by
    by_cases htu : t=u
    · subst u
      exact Or.inl (primary_edge_diagonal HA (root_of_divisor hg ht))
    · exact (primary_edge_opposite HA (root_of_divisor hg ht) (root_of_divisor hg hu) htu).1
  change atPair (edgeTensor D) t u * _ = _
  rcases he with hz | ho
  · have H : u ∉ neighbors D g t := by simp [neighbors,hz]
    simp [hz,fiber,H]
  · have H : u ∈ neighbors D g t := Finset.mem_filter.mpr ⟨hr,ho⟩
    simp [ho,fiber,H]

theorem packet_count_eval {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p) (j : ℕ) (hj : j ≤ valency g)
    (t : F p) (ht : g.IsRoot t) :
    (packet D g j).count.eval t = ((fiber D g j t).card : F p) := by
  change (degreeRep g (traceDegree (indicator D g j) g)).eval t = _
  rw [degreeRep,eval_remainder_at_root _ ht,traceDegree_eval G hp]
  calc
    _ = ∑ u ∈ g.roots.toFinset, (if u ∈ fiber D g j t then (1:F p) else 0) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      exact indicator_eval HA G hg hp hgp j hj t u ht ((mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hu))
    _ = _ := by
      have E : g.roots.toFinset.filter (· ∈ fiber D g j t) = fiber D g j t := by
        ext u
        exact ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1,h⟩⟩
      rw [← Finset.sum_filter,E]
      simp

theorem partitions_pair {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    ∑ j ∈ Finset.range (valency g+1), atPair (indicator D g j) t u = atPair (edgeTensor D) t u := by
  have hr : u ∈ g.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots G.monic.ne_zero).mpr hu)
  have he : atPair (edgeTensor D) t u = 0 ∨ atPair (edgeTensor D) t u = 1 := by
    by_cases htu : t=u
    · subst u
      exact Or.inl (primary_edge_diagonal HA (root_of_divisor hg ht))
    · exact (primary_edge_opposite HA (root_of_divisor hg ht) (root_of_divisor hg hu) htu).1
  rcases he with hz | ho
  · have H : u ∉ neighbors D g t := by simp [neighbors,hz]
    rw [hz]
    apply Finset.sum_eq_zero
    intro j hj
    rw [indicator_eval HA G hg hp hgp j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) t u ht hu]
    simp [fiber,H]
  · have H : u ∈ neighbors D g t := Finset.mem_filter.mpr ⟨hr,ho⟩
    have hc' := paths_le HA G hg hp hgp hc t u ht
    have hmem : paths D g t u ∈ Finset.range (valency g+1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem (paths D g t u) hmem,ho,
      indicator_eval HA G hg hp hgp _ hc' t u ht hu]
    · simp [fiber,H]
    · intro j hj hne
      rw [indicator_eval HA G hg hp hgp j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) t u ht hu]
      simp [fiber,H,Ne.symm hne]

theorem fiber_card_le {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (j : ℕ) (t : F p) (ht : g.IsRoot t) : (fiber D g j t).card ≤ valency g :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (NewtonNeighbors.regular_valency HA G hg hp hgp hc t ht)

theorem packet_count_labels {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (j n : ℕ) (hj : j ≤ valency g) (hn : n ≤ valency g) (t : F p) (ht : g.IsRoot t) :
    ((levelFactor g (packet D g j).count n).IsRoot t ↔ (fiber D g j t).card = n) ∧
    ((g /ₘ levelFactor g (packet D g j).count n).IsRoot t ↔ (fiber D g j t).card ≠ n) := by
  have B := split_test_monic_gcd g ((packet D g j).count-C (n : F p)) G.monic G.separable
  have vn : valency g < p := by unfold valency; omega
  have eq : ((packet D g j).count-C (n : F p)).IsRoot t ↔ (fiber D g j t).card = n := by
    rw [IsRoot.def,eval_sub,eval_C,packet_count_eval HA G hg hp hgp j hj t ht,sub_eq_zero,
      ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt ((fiber_card_le HA G hg hp hgp hc j t ht).trans_lt vn),
      Nat.mod_eq_of_lt (hn.trans_lt vn)]
  exact ⟨(B.2.2.2.2.1 t ht).trans eq,(B.2.2.2.2.2 t ht).trans eq.not⟩

noncomputable def nativePhase (g : (F p)[X]) : List (Packet p) → Option (ℕ × Hit p)
  | [] => none
  | B :: more =>
    match scanLevels g B.count (List.range (valency g+1)) with
    | some h => some (B.level,h)
    | none => nativePhase g more

theorem nativePhase_none (g : (F p)[X]) (L : List (Packet p)) :
    nativePhase g L = none ↔ ∀ B ∈ L, scanLevels g B.count (List.range (valency g+1)) = none := by
  induction L with
  | nil => simp [nativePhase]
  | cons a L ih =>
    cases E : scanLevels g a.count (List.range (valency g+1)) <;> simp [nativePhase,E,ih]

theorem nativePhase_sound (g : (F p)[X]) (L : List (Packet p)) (j : ℕ) (r : Hit p)
    (H : nativePhase g L = some (j,r)) :
    ∃ B ∈ L, B.level=j ∧ scanLevels g B.count (List.range (valency g+1)) = some r := by
  induction L with
  | nil => simp [nativePhase] at H
  | cons B L ih =>
    cases E : scanLevels g B.count (List.range (valency g+1)) with
    | none =>
      obtain ⟨B,hB,he,hr⟩ := ih (by simpa [nativePhase,E] using H)
      exact ⟨B,List.mem_cons_of_mem _ hB,he,hr⟩
    | some a =>
      have he : B.level = j ∧ a=r := by simpa [nativePhase,E] using H
      exact ⟨B,List.mem_cons_self,he.1,E.trans (congrArg some he.2)⟩

theorem native_first_sound {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    {j : ℕ} {r : Hit p} (H : nativePhase g (packets D g) = some (j,r)) :
    j ≤ valency g ∧ r.level ≤ valency g ∧ ProperSplit g r.left r.right ∧
    ∀ t, g.IsRoot t →
      (r.left.IsRoot t ↔ (fiber D g j t).card = r.level) ∧
      (r.right.IsRoot t ↔ (fiber D g j t).card ≠ r.level) := by
  obtain ⟨B,hB,hj,hR⟩ := nativePhase_sound g _ _ _ H
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hB
  change l=j at hj
  subst l
  have hjv := Nat.lt_succ_iff.mp (List.mem_range.mp hl)
  obtain ⟨hlev,hL,hQ,hpos,hlt⟩ := scanLevels_sound g (packet D g j).count _ hR
  have hnv := Nat.lt_succ_iff.mp (List.mem_range.mp hlev)
  have E := split_test_monic_gcd g ((packet D g j).count-C (r.level : F p)) G.monic G.separable
  refine ⟨hjv,hnv,properSplit_of_degree_test G.monic (hL.symm ▸ E.1)
    (by rw [hQ,hL]; exact E.2.2.1) hpos hlt,?_⟩
  intro t ht
  rw [hQ,hL]
  exact packet_count_labels HA G hg hp hgp hc j r.level hjv hnv t ht

theorem packet_uniform {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (j : ℕ) (hj : j ≤ valency g)
    (H : scanLevels g (packet D g j).count (List.range (valency g+1)) = none) :
    ∀ t u, g.IsRoot t → g.IsRoot u → (fiber D g j t).card = (fiber D g j u).card := by
  intro t u ht hu
  by_contra he
  let n := (fiber D g j t).card
  have hn := fiber_card_le HA G hg hp hgp hc j t ht
  let d := levelFactor g (packet D g j).count n
  have hd0 : d.IsRoot t := (packet_count_labels HA G hg hp hgp hc j n hj hn t ht).1.mpr rfl
  have hdn : ¬d.IsRoot u := fun h' => he ((packet_count_labels HA G hg hp hgp hc j n hj hn u hu).1.mp h').symm
  have B := split_test_monic_gcd g ((packet D g j).count-C (n : F p)) G.monic G.separable
  have P := properSplit_of_hit_miss G.monic B.1 B.2.2.1 hd0 hdn hu
  have H' := (scanLevels_none g (packet D g j).count _).mp H n (List.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact H' ⟨P.leftPositive,P.leftStrict⟩

theorem packet_const_of_uniform {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (j n : ℕ) (hj : j ≤ valency g)
    (H : ∀ t, g.IsRoot t → (fiber D g j t).card = n) :
    (packet D g j).count = C (n : F p) := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ g.roots.toFinset
  · intro t hmem
    have ht := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hmem)
    rw [packet_count_eval HA G hg hp hgp j hj t ht,H t ht,eval_C]
  · rw [G.root_card,natDegree_C,Nat.max_zero]
    apply natDegree_modByMonic_lt _ G.monic
    intro he
    have hh := congrArg natDegree he
    rw [natDegree_one] at hh
    omega

theorem actual_degrees_of_no_native {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (H : nativePhase g (packets D g) = none) (j : ℕ) (hj : j ≤ valency g)
    (t : F p) (ht : g.IsRoot t) :
    ((packet D g j).count.coeff 0).val = (fiber D g j t).card := by
  have hB : packet D g j ∈ packets D g := List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
  have hm := (nativePhase_none g _).mp H _ hB
  have E := packet_const_of_uniform HA G hg hp hgp j (fiber D g j t).card hj
    (fun u hu => packet_uniform HA G hg hp hgp hc j hj hm u t hu ht)
  have vd : valency g < p := by unfold valency; omega
  rw [E,coeff_C_zero,ZMod.val_natCast,Nat.mod_eq_of_lt ((fiber_card_le HA G hg hp hgp hc j t ht).trans_lt vd)]

noncomputable def active (A : List (Packet p)) : List (Packet p) :=
  A.filter fun B => 0 < (B.count.coeff 0).val

inductive Outcome (p : ℕ) where
  | native (pathLevel : ℕ) (hit : Hit p)
  | relative (parts : List (Packet p))
  | unchanged (part : Option (Packet p))

/-- If no native factor exists at any level, return the whole nonempty
level partition, or the sole active level if it has no proper cut.
The empty fallback does not claim that the original relation is empty. -/
noncomputable def run (D : Bi p) (g : (F p)[X]) : Outcome p :=
  let L := packets D g
  match nativePhase g L with
  | some (j,h) => .native j h
  | none => match active L with
    | [] => .unchanged none
    | [a] => .unchanged (some a)
    | a :: b :: more => .relative (a :: b :: more)

theorem active_iff {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (H : nativePhase g (packets D g) = none) (j : ℕ) (hj : j ≤ valency g)
    (t : F p) (ht : g.IsRoot t) :
    packet D g j ∈ active (packets D g) ↔ (fiber D g j t).Nonempty := by
  have hB : packet D g j ∈ packets D g := List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
  simp only [active,List.mem_filter,decide_eq_true_eq,actual_degrees_of_no_native HA G hg hp hgp hc H j hj t ht,
    hB,true_and,Finset.card_pos]

theorem uniform_packet_miss {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p) (j n : ℕ) (hj : j ≤ valency g)
    (H : ∀ t, g.IsRoot t → (fiber D g j t).card = n) :
    scanLevels g (packet D g j).count (List.range (valency g+1)) = none := by
  apply (scanLevels_none g (packet D g j).count _).mpr
  intro l _ hl
  have E := packet_const_of_uniform HA G hg hp hgp j n hj H
  let a := (packet D g j).count-C (l : F p)
  have hend := split_test_endpoints g a G.monic G.splits G.separable
  by_cases he : (n : F p) = (l : F p)
  · have eq : levelFactor g (packet D g j).count l = g := hend.1.mpr fun t _ => by
      rw [show a = (packet D g j).count-C (l : F p) from rfl,E,he,sub_self,eval_zero]
    rw [eq] at hl
    exact (Nat.lt_irrefl _) hl.2
  · have eq : levelFactor g (packet D g j).count l = 1 := hend.2.1.mpr fun t _ => by
      rw [show a = (packet D g j).count-C (l : F p) from rfl,E,eval_sub,eval_C,eval_C]
      exact sub_ne_zero.mpr he
    rw [eq,natDegree_one] at hl
    omega

theorem active_edges_iff {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (H : nativePhase g (packets D g) = none) (j : ℕ) (hj : j ≤ valency g) :
    packet D g j ∈ active (packets D g) ↔
      ∃ t, g.IsRoot t ∧ ∃ u ∈ neighbors D g t, paths D g t u=j := by
  constructor
  · intro hm
    have hr : 0 < g.roots.toFinset.card := by rwa [G.root_card]
    obtain ⟨t,ht⟩ := Finset.card_pos.mp hr
    have ht' := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp ht)
    obtain ⟨u,hu⟩ := (active_iff HA G hg hp hgp hc H j hj t ht').mp hm
    exact ⟨t,ht',u,(Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩
  · rintro ⟨t,ht,u,hu,he⟩
    exact (active_iff HA G hg hp hgp hc H j hj t ht).mpr ⟨u,Finset.mem_filter.mpr ⟨hu,he⟩⟩

/-- All active bits have exactly one distinct owner for every original
outgoing pair. In particular removing empty packets preserves the exact
partition, not just its cardinality. -/
theorem active_partition {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0)
    (H : nativePhase g (packets D g) = none) (t u : F p) (ht : g.IsRoot t)
    (hu : u ∈ neighbors D g t) :
    ∃! B : Packet p, B ∈ active (packets D g) ∧ atPair B.chart t u = 1 := by
  have hru := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hu).1)
  have hpath := paths_le HA G hg hp hgp hc t u ht
  refine ⟨packet D g (paths D g t u),⟨(active_edges_iff HA G hg hp hgp hc H _ hpath).mpr
    ⟨t,ht,u,hu,rfl⟩,?_⟩,?_⟩
  · change atPair (indicator D g (paths D g t u)) t u = 1
    rw [indicator_eval HA G hg hp hgp _ hpath t u ht hru]
    simp [fiber,hu]
  · intro B hB
    have hb' : B ∈ packets D g := (List.mem_filter.mp hB.1).1
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb'
    have hbound := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
    have h1 := hB.2
    change atPair (indicator D g j) t u = 1 at h1
    rw [indicator_eval HA G hg hp hgp j hbound t u ht hru] at h1
    by_cases he : paths D g t u=j
    · rw [he]
    · simp [fiber,hu,he] at h1

theorem run_on_native (D : Bi p) (g : (F p)[X]) {j : ℕ} {r : Hit p}
    (H : nativePhase g (packets D g) = some (j,r)) : run D g = .native j r := by
  unfold run
  dsimp only
  rw [H]

theorem run_on_miss (D : Bi p) (g : (F p)[X])
    (H : nativePhase g (packets D g) = none) :
    run D g = match active (packets D g) with
      | [] => .unchanged none
      | [a] => .unchanged (some a)
      | a :: b :: more => .relative (a :: b :: more) := by
  unfold run
  dsimp only
  rw [H]

/-- Terminal single-level classification is about this product on the
current outgoing relation only, not about closure of other products. -/
theorem single_active_iff_constant {S : PrimaryData p} {h g : (F p)[X]} {D : Bi p}
    (HA : AuthenticDigit S h D) (G : SplitDomain g) (hg : g ∣ h)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    (hc : (degreeRep g (degreePolynomial D g)).natDegree = 0) (hm : 0 < valency g)
    (H : nativePhase g (packets D g) = none) (j : ℕ) (hj : j ≤ valency g) :
    active (packets D g) = [packet D g j] ↔
      ∀ t u, g.IsRoot t → u ∈ neighbors D g t → paths D g t u=j := by
  constructor
  · intro HE t u ht hu
    have h := (active_edges_iff HA G hg hp hgp hc H _ (paths_le HA G hg hp hgp hc t u ht)).mpr
      ⟨t,ht,u,hu,rfl⟩
    rw [HE,List.mem_singleton] at h
    exact congrArg Packet.level h
  · intro he
    let P := packet D g j
    have hex : P ∈ active (packets D g) := by
      obtain ⟨t,ht⟩ := Finset.card_pos.mp (by rwa [G.root_card] : 0 < g.roots.toFinset.card)
      have ht' := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp ht)
      obtain ⟨u,hu⟩ := Finset.card_pos.mp (by
        rw [NewtonNeighbors.regular_valency HA G hg hp hgp hc t ht']; exact hm : 0 < (neighbors D g t).card)
      exact (active_edges_iff HA G hg hp hgp hc H j hj).mpr ⟨t,ht',u,hu,he t u ht' hu⟩
    have only (B : Packet p) (hB : B ∈ active (packets D g)) : B=P := by
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (show B ∈ packets D g from (List.mem_filter.mp hB).1)
      obtain ⟨t,ht,u,hu,he'⟩ := (active_edges_iff HA G hg hp hgp hc H l
        (Nat.lt_succ_iff.mp (List.mem_range.mp hl))).mp hB
      rw [← he',he t u ht hu]
    have nodup : (active (packets D g)).Nodup := by
      apply List.Nodup.filter
      apply List.Nodup.map
      · intro a b E
        exact congrArg Packet.level E
      · exact List.nodup_range
    change active (packets D g) = [P]
    cases E : active (packets D g) with
    | nil => simp [E] at hex
    | cons a rest =>
      have ea := only a (E ▸ List.mem_cons_self)
      have hn : a ∉ rest := (List.nodup_cons.mp (E ▸ nodup)).1
      cases rest with
      | nil => exact congrArg (fun x => [x]) ea
      | cons b tail =>
        have eb := only b (E ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact False.elim (hn (by rw [ea,← eb]; exact List.mem_cons_self))

end PrimeFieldFactorization.NativePrimaryTournament.NewtonCellAllLevels
