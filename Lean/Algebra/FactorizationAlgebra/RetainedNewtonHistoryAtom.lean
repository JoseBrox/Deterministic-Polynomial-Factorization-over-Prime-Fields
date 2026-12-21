module

public import FactorizationAlgebra.RetainedNewtonHistoryEval

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryAtom

open NewtonCellHistory NewtonHistoryEval
open NewtonCellAllLevels (Packet Outcome active)
open NewtonCellNativeCount (Hit levelFactor scanLevels scanLevels_sound scanLevels_none)

variable {p : ℕ} [Fact p.Prime]

def BitOn (g : (F p)[X]) (A : Bi p) : Prop :=
  ∀ t u, g.IsRoot t → g.IsRoot u → atPair A t u = 0 ∨ atPair A t u = 1

def taskCap (g : (F p)[X]) : Task → ℕ
  | .transpose _ => 1
  | .product _ _ => g.natDegree

/-- An evaluated historical product is an honest bounded integer
path count when its stored operands are indicators. A transpose simply
swaps the two marked inputs. -/
theorem evaluation_cap {g : (F p)[X]} (G : SplitDomain g)
    (hp : 0 < g.natDegree) (hgp : g.natDegree < p) (W : State p)
    (H : ∀ A ∈ W.history, BitOn g A) (q : Task) {P : Bi p} (hP : evaluate g W q = some P)
    (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    (atPair P t u).val ≤ taskCap g q := by
  cases q with
  | transpose i =>
    cases E : W.history[i]? with
    | none => simp [evaluate,E] at hP
    | some A =>
      rw [eval_transpose g W i E,Option.some.injEq] at hP
      rw [← hP,transpose_eval G hp A t u ht hu,taskCap]
      rcases H A (List.mem_of_getElem? E) u t hu ht with h | h <;>
        simp [h,ZMod.val_one'' (Fact.out : p.Prime).ne_one]
  | product i j =>
    cases E : W.history[i]? with
    | none => simp [evaluate,E] at hP
    | some A =>
      cases EB : W.history[j]? with
      | none => simp [evaluate,E,EB] at hP
      | some B =>
        rw [eval_product g W i j E EB,Option.some.injEq] at hP
        rw [← hP,ordered_eval G hp A B t u ht hu,taskCap]
        let Q := g.roots.toFinset.filter fun z => atPair A t z = 1 ∧ atPair B z u = 1
        have E' : (∑ z ∈ g.roots.toFinset, atPair A t z * atPair B z u) = (Q.card : F p) := by
          have O (z : F p) (hz : z ∈ g.roots.toFinset) :
              atPair A t z * atPair B z u = if atPair A t z = 1 ∧ atPair B z u = 1 then 1 else 0 := by
            have hz' := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hz)
            rcases H A (List.mem_of_getElem? E) t z ht hz' with ha | ha <;>
              rcases H B (List.mem_of_getElem? EB) z u hz' hu with hb | hb <;> simp [ha,hb]
          rw [show (Q.card : F p) = ∑ z ∈ Q, (1:F p) by simp]
          dsimp only [Q]
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl O
        have hQ : Q.card ≤ g.natDegree := (Finset.card_filter_le _ _).trans_eq G.root_card
        rwa [E',ZMod.val_natCast,Nat.mod_eq_of_lt (hQ.trans_lt hgp)]

noncomputable def piece (g : (F p)[X]) (A P : Bi p) (j : ℕ) : Bi p :=
  reduceTensor g (A * (1-(P-scalarLift (j : F p))^(p-1)))

noncomputable def points (g : (F p)[X]) (A P : Bi p) (j : ℕ) (t : F p) : Finset (F p) :=
  g.roots.toFinset.filter fun u => atPair A t u=1 ∧ (atPair P t u).val=j

noncomputable def packet (g : (F p)[X]) (A P : Bi p) (j : ℕ) : Packet p :=
  let B := piece g A P j
  ⟨j,B,degreeRep g (traceDegree B g)⟩

noncomputable def packets (g : (F p)[X]) (A P : Bi p) (cap : ℕ) : List (Packet p) :=
  (List.range (cap+1)).map (packet g A P)

theorem piece_eval {g : (F p)[X]} (_G : SplitDomain g) {A P : Bi p} (HA : BitOn g A)
    (j : ℕ) (hj : j < p) (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) :
    atPair (piece g A P j) t u =
      if atPair A t u=1 ∧ (atPair P t u).val=j then 1 else 0 := by
  rw [piece,reduceTensor_preserves_pair _ ht hu]
  change pairHom t u _ = _
  rw [map_mul,map_sub,map_one,map_pow,map_sub,pairHom_scalar]
  change atPair A t u * (1-(atPair P t u-(j:F p))^(p-1)) = _
  rcases HA t u ht hu with hz | ho
  · simp [hz]
  · simp only [ho,one_mul,true_and]
    have hc : atPair P t u = (j:F p) ↔ (atPair P t u).val=j := by
      constructor
      · intro h
        rw [h,ZMod.val_natCast,Nat.mod_eq_of_lt hj]
      · intro h
        rw [← h]
        exact (ZMod.natCast_zmod_val _).symm
    by_cases h : atPair P t u=(j:F p)
    · rw [ite_eq_left (hc.mp h),h,sub_self,
        zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt),sub_zero]
    · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h),sub_self,ite_eq_right (hc.not.mp h)]

theorem count_eval {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    {A P : Bi p} (HA : BitOn g A) (j : ℕ) (hj : j < p) (t : F p) (ht : g.IsRoot t) :
    (packet g A P j).count.eval t = ((points g A P j t).card : F p) := by
  change (degreeRep g (traceDegree (piece g A P j) g)).eval t = _
  rw [degreeRep,eval_remainder_at_root _ ht,traceDegree_eval G hp]
  calc
    _ = ∑ u ∈ g.roots.toFinset, (if atPair A t u=1 ∧ (atPair P t u).val=j then (1:F p) else 0) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      exact piece_eval G HA j hj t u ht ((mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hu))
    _ = _ := by rw [← Finset.sum_filter]; simp [points]

theorem points_le {g : (F p)[X]} (G : SplitDomain g) (A P : Bi p) (j : ℕ) (t : F p) :
    (points g A P j t).card ≤ g.natDegree :=
  (Finset.card_filter_le _ _).trans_eq G.root_card

noncomputable def native (g : (F p)[X]) (parts : List (Packet p)) : Option (ℕ × Hit p) :=
  parts.findSome? fun B => (scanLevels g B.count (List.range (g.natDegree+1))).map fun H => (B.level,H)

theorem native_none (g : (F p)[X]) (parts : List (Packet p)) :
    native g parts = none ↔ ∀ B ∈ parts, scanLevels g B.count (List.range (g.natDegree+1)) = none := by
  simp [native,List.findSome?_eq_none_iff]

theorem level_labels {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    {A P : Bi p} (HA : BitOn g A) (j n : ℕ) (hj : j < p) (hn : n ≤ g.natDegree)
    (t : F p) (ht : g.IsRoot t) :
    ((levelFactor g (packet g A P j).count n).IsRoot t ↔ (points g A P j t).card=n) ∧
    ((g /ₘ levelFactor g (packet g A P j).count n).IsRoot t ↔ (points g A P j t).card≠n) := by
  have B := split_test_monic_gcd g ((packet g A P j).count-C (n : F p)) G.monic G.separable
  have eq : ((packet g A P j).count-C (n : F p)).IsRoot t ↔ (points g A P j t).card = n := by
    rw [IsRoot.def,eval_sub,eval_C,count_eval G hp HA j hj t ht,sub_eq_zero,ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt ((points_le G A P j t).trans_lt hgp),Nat.mod_eq_of_lt (hn.trans_lt hgp)]
  exact ⟨(B.2.2.2.2.1 t ht).trans eq,(B.2.2.2.2.2 t ht).trans eq.not⟩

theorem native_sound {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    {A P : Bi p} (HA : BitOn g A) (cap : ℕ) (hcp : cap < p)
    {j : ℕ} {r : Hit p} (H : native g (packets g A P cap) = some (j,r)) :
    j ≤ cap ∧ r.level ≤ g.natDegree ∧ ProperSplit g r.left r.right ∧
      ∀ t, g.IsRoot t →
        (r.left.IsRoot t ↔ (points g A P j t).card = r.level) ∧
        (r.right.IsRoot t ↔ (points g A P j t).card ≠ r.level) := by
  obtain ⟨B,hB,hR⟩ := List.exists_of_findSome?_eq_some H
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hB
  obtain ⟨w,hw,he⟩ := Option.map_eq_some_iff.mp hR
  obtain ⟨hl',hw'⟩ := Prod.mk.inj he
  subst w
  change l=j at hl'
  subst l
  have hjv := Nat.lt_succ_iff.mp (List.mem_range.mp hl)
  obtain ⟨hlev,hL,hQ,hpos,hlt⟩ := scanLevels_sound g (packet g A P j).count _ hw
  have hnv := Nat.lt_succ_iff.mp (List.mem_range.mp hlev)
  have E := split_test_monic_gcd g ((packet g A P j).count-C (r.level : F p)) G.monic G.separable
  refine ⟨hjv,hnv,properSplit_of_degree_test G.monic (hL.symm ▸ E.1)
    (by rw [hQ,hL]; exact E.2.2.1) hpos hlt,?_⟩
  intro t ht
  rw [hQ,hL]
  exact level_labels G hp hgp HA j r.level (hjv.trans_lt hcp) hnv t ht

theorem packet_uniform {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    {A P : Bi p} (HA : BitOn g A) (j : ℕ) (hj : j < p)
    (H : scanLevels g (packet g A P j).count (List.range (g.natDegree+1)) = none) :
    ∀ t u, g.IsRoot t → g.IsRoot u → (points g A P j t).card = (points g A P j u).card := by
  intro t u ht hu
  by_contra he
  let n := (points g A P j t).card
  have hn := points_le G A P j t
  let d := levelFactor g (packet g A P j).count n
  have hd0 : d.IsRoot t := (level_labels G hp hgp HA j n hj hn t ht).1.mpr rfl
  have hdn : ¬d.IsRoot u := fun h' => he ((level_labels G hp hgp HA j n hj hn u hu).1.mp h').symm
  have B := split_test_monic_gcd g ((packet g A P j).count-C (n : F p)) G.monic G.separable
  have D := properSplit_of_hit_miss G.monic B.1 B.2.2.1 hd0 hdn hu
  exact ((scanLevels_none g (packet g A P j).count _).mp H n
    (List.mem_range.mpr (Nat.lt_succ_of_le hn))) ⟨D.leftPositive,D.leftStrict⟩

theorem const_count {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    {A P : Bi p} (HA : BitOn g A) (j n : ℕ) (hj : j < p)
    (H : ∀ t, g.IsRoot t → (points g A P j t).card = n) :
    (packet g A P j).count = C (n : F p) := by
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ g.roots.toFinset
  · intro t hmem
    have ht := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hmem)
    rw [count_eval G hp HA j hj t ht,H t ht,eval_C]
  · rw [G.root_card,natDegree_C,Nat.max_zero]
    apply natDegree_modByMonic_lt _ G.monic
    intro he
    have hh := congrArg natDegree he
    rw [natDegree_one] at hh
    omega

theorem uniform_miss {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree)
    {A P : Bi p} (HA : BitOn g A) (j n : ℕ) (hj : j < p)
    (H : ∀ t, g.IsRoot t → (points g A P j t).card = n) :
    scanLevels g (packet g A P j).count (List.range (g.natDegree+1)) = none := by
  apply (scanLevels_none g (packet g A P j).count _).mpr
  intro l _ hl
  have E := const_count G hp HA j n hj H
  let a := (packet g A P j).count-C (l : F p)
  have hend := split_test_endpoints g a G.monic G.splits G.separable
  by_cases he : (n : F p) = (l : F p)
  · have eq : levelFactor g (packet g A P j).count l = g := hend.1.mpr fun t _ => by
      rw [show a = (packet g A P j).count-C (l : F p) from rfl,E,he,sub_self,eval_zero]
    rw [eq] at hl
    exact (Nat.lt_irrefl _) hl.2
  · have eq : levelFactor g (packet g A P j).count l = 1 := hend.2.1.mpr fun t _ => by
      rw [show a = (packet g A P j).count-C (l : F p) from rfl,E,eval_sub,eval_C,eval_C]
      exact sub_ne_zero.mpr he
    rw [eq,natDegree_one] at hl
    omega

theorem active_points {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    {A P : Bi p} (HA : BitOn g A) (cap : ℕ) (hcp : cap < p)
    (H : native g (packets g A P cap) = none) (j : ℕ) (hj : j ≤ cap)
    (t : F p) (ht : g.IsRoot t) :
    packet g A P j ∈ active (packets g A P cap) ↔ (points g A P j t).Nonempty := by
  have hB : packet g A P j ∈ packets g A P cap := List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩
  have hm := (native_none g _).mp H _ hB
  have E := const_count G hp HA j (points g A P j t).card (hj.trans_lt hcp)
    (fun u hu => packet_uniform G hp hgp HA j (hj.trans_lt hcp) hm u t hu ht)
  have hval : ((packet g A P j).count.coeff 0).val = (points g A P j t).card := by
    rw [E,coeff_C_zero,ZMod.val_natCast,Nat.mod_eq_of_lt ((points_le G A P j t).trans_lt hgp)]
  simp only [active,List.mem_filter,decide_eq_true_eq,hB,true_and,hval,Finset.card_pos]

noncomputable def refine (g : (F p)[X]) (A P : Bi p) (cap : ℕ) : Outcome p :=
  let L := packets g A P cap
  match native g L with
  | some (j,r) => .native j r
  | none => match active L with
    | [] => .unchanged none
    | [a] => .unchanged (some a)
    | a :: b :: more => .relative (a :: b :: more)

/-- Real live-index ingress. The unchanged historical evaluator supplies
the polynomial; the target is read from the live atom bank, never
replaced by the original tournament edge. This does not pop the task. -/
noncomputable def refineTask (g : (F p)[X]) (W : State p) (q : Task) (atom : ℕ) : Option (Outcome p) := do
  let A ← W.atoms[atom]?
  let P ← evaluate g W q
  return refine g A P (taskCap g q)

theorem refine_task_exact (g : (F p)[X]) (W : State p) (q : Task) (atom : ℕ)
    {A P : Bi p} (hA : W.atoms[atom]? = some A) (hP : evaluate g W q = some P) :
    refineTask g W q atom = some (refine g A P (taskCap g q)) := by simp [refineTask,hA,hP]

theorem refine_on_miss (g : (F p)[X]) (A P : Bi p) (cap : ℕ)
    (H : native g (packets g A P cap) = none) :
    refine g A P cap = match active (packets g A P cap) with
      | [] => .unchanged none
      | [a] => .unchanged (some a)
      | a :: b :: more => .relative (a :: b :: more) := by
  unfold refine
  dsimp only
  rw [H]

theorem active_edges {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    {A P : Bi p} (HA : BitOn g A) (cap : ℕ) (hcp : cap < p)
    (H : native g (packets g A P cap) = none) (j : ℕ) (hj : j ≤ cap) :
    packet g A P j ∈ active (packets g A P cap) ↔
      ∃ t u, g.IsRoot t ∧ g.IsRoot u ∧ atPair A t u = 1 ∧ (atPair P t u).val=j := by
  constructor
  · intro hm
    obtain ⟨t,ht⟩ := Finset.card_pos.mp (by rwa [G.root_card] : 0 < g.roots.toFinset.card)
    have ht' := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp ht)
    obtain ⟨u,hu⟩ := (active_points G hp hgp HA cap hcp H j hj t ht').mp hm
    obtain ⟨hr,ha,hv⟩ := Finset.mem_filter.mp hu
    exact ⟨t,u,ht',(mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hr),ha,hv⟩
  · rintro ⟨t,u,ht,hu,ha,hv⟩
    exact (active_points G hp hgp HA cap hcp H j hj t ht).mpr ⟨u,Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots G.monic.ne_zero).mpr hu),ha,hv⟩⟩

/-- On the marked chart an inside point has exactly one owner; an
outside point has none. The retained object is the computed bounded
level indicator, not a separately supplied geometric child. -/
theorem active_owners {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    {A P : Bi p} (HA : BitOn g A) (cap : ℕ) (hcp : cap < p)
    (H : native g (packets g A P cap) = none)
    (t u : F p) (ht : g.IsRoot t) (hu : g.IsRoot u) (hv : (atPair P t u).val ≤ cap) :
    (atPair A t u = 1 ↔ ∃! B : Packet p, B ∈ active (packets g A P cap) ∧ atPair B.chart t u = 1) ∧
    (atPair A t u ≠ 1 → ∀ B ∈ active (packets g A P cap), atPair B.chart t u = 0) := by
  have semantics (B : Packet p) (hB : B ∈ active (packets g A P cap)) :
      atPair B.chart t u = if atPair A t u=1 ∧ (atPair P t u).val=B.level then 1 else 0 := by
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (show B ∈ packets g A P cap from (List.mem_filter.mp hB).1)
    exact piece_eval G HA j ((Nat.lt_succ_iff.mp (List.mem_range.mp hj)).trans_lt hcp) t u ht hu
  refine ⟨?_,?_⟩
  · constructor
    · intro ha
      let j := (atPair P t u).val
      have hb := (active_edges G hp hgp HA cap hcp H j hv).mpr ⟨t,u,ht,hu,ha,rfl⟩
      refine ⟨packet g A P j,⟨hb,?_⟩,?_⟩
      · rw [semantics _ hb]; simp [ha,packet,j]
      · intro B hB
        have E := hB.2
        rw [semantics _ hB.1] at E
        have hb' : (atPair P t u).val=B.level := by
          by_contra he
          simp [he] at E
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp
          (show B ∈ packets g A P cap from (List.mem_filter.mp hB.1).1)
        change j=i at hb'
        rw [hb']
    · rintro ⟨B,hB,_⟩
      have E := hB.2
      rw [semantics _ hB.1] at E
      by_contra hn
      simp [hn] at E
  · intro hn B hB
    rw [semantics _ hB]
    simp [hn]

theorem single_active_iff_constant {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    {A P : Bi p} (HA : BitOn g A) (cap : ℕ) (hcp : cap < p)
    (H : native g (packets g A P cap) = none)
    (hn : ∃ t u, g.IsRoot t ∧ g.IsRoot u ∧ atPair A t u=1)
    (hcap : ∀ t u, g.IsRoot t → g.IsRoot u → atPair A t u=1 → (atPair P t u).val≤cap)
    (j : ℕ) (hj : j ≤ cap) :
    active (packets g A P cap) = [packet g A P j] ↔
      ∀ t u, g.IsRoot t → g.IsRoot u → atPair A t u=1 → (atPair P t u).val=j := by
  constructor
  · intro HE t u ht hu ha
    have h := (active_edges G hp hgp HA cap hcp H _ (hcap t u ht hu ha)).mpr
      ⟨t,u,ht,hu,ha,rfl⟩
    rw [HE,List.mem_singleton] at h
    exact congrArg Packet.level h
  · intro he
    let B := packet g A P j
    obtain ⟨t,u,ht,hu,ha⟩ := hn
    have hex : B ∈ active (packets g A P cap) :=
      (active_edges G hp hgp HA cap hcp H j hj).mpr ⟨t,u,ht,hu,ha,he t u ht hu ha⟩
    have only (C : Packet p) (hC : C ∈ active (packets g A P cap)) : C=B := by
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (show C ∈ packets g A P cap from (List.mem_filter.mp hC).1)
      obtain ⟨t,u,ht,hu,ha,he'⟩ := (active_edges G hp hgp HA cap hcp H l
        (Nat.lt_succ_iff.mp (List.mem_range.mp hl))).mp hC
      rw [← he',he t u ht hu ha]
    have nd : (active (packets g A P cap)).Nodup := by
      apply List.Nodup.filter
      apply List.Nodup.map
      · intro a b E
        exact congrArg Packet.level E
      · exact List.nodup_range
    change active (packets g A P cap) = [B]
    cases E : active (packets g A P cap) with
    | nil => simp [E] at hex
    | cons a rest =>
      have ea := only a (E ▸ List.mem_cons_self)
      have hna := (List.nodup_cons.mp (E ▸ nd)).1
      cases rest with
      | nil => exact congrArg (fun x => [x]) ea
      | cons b tail =>
        have eb := only b (E ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        exact False.elim (hna (by rw [ea,← eb]; exact List.mem_cons_self))

theorem relative_payload (g : (F p)[X]) (A P : Bi p) (cap : ℕ) {parts : List (Packet p)}
    (hr : refine g A P cap = .relative parts) :
    native g (packets g A P cap) = none ∧ parts = active (packets g A P cap) ∧ 1 < parts.length := by
  cases E : native g (packets g A P cap) with
  | none =>
    rw [refine_on_miss g A P cap E] at hr
    cases L : active (packets g A P cap) with
    | nil => simp [L] at hr
    | cons a rest =>
      cases rest with
      | nil => simp [L] at hr
      | cons b tail =>
        simp only [L,Outcome.relative.injEq] at hr
        subst parts
        exact ⟨rfl,rfl,by simp⟩
  | some B =>
    obtain ⟨j,r⟩ := B
    simp [refine,E] at hr

theorem relative_uniform_proper {g : (F p)[X]} (G : SplitDomain g) (hp : 0 < g.natDegree) (hgp : g.natDegree < p)
    {A P : Bi p} (HA : BitOn g A) (cap : ℕ) (hcp : cap < p)
    {parts : List (Packet p)} (hr : refine g A P cap = .relative parts)
    (B : Packet p) (hB : B ∈ parts) :
    (∀ t u, g.IsRoot t → g.IsRoot u →
      (points g A P B.level t).card = (points g A P B.level u).card) ∧
    ∀ t, g.IsRoot t → (points g A P B.level t).Nonempty ∧
      ∃ u, g.IsRoot u ∧ atPair A t u=1 ∧ u ∉ points g A P B.level t := by
  obtain ⟨hn,hs,hlen⟩ := relative_payload g A P cap hr
  have act (C : Packet p) (hC : C ∈ parts) : C ∈ active (packets g A P cap) := hs ▸ hC
  have mem (C : Packet p) (hC : C ∈ parts) : C ∈ packets g A P cap := (List.mem_filter.mp (act C hC)).1
  have nd : parts.Nodup := by
    rw [hs]
    apply List.Nodup.filter
    apply List.Nodup.map
    · intro a b E
      exact congrArg Packet.level E
    · exact List.nodup_range
  have ex : ∃ C ∈ parts, C≠B := by
    cases L : parts with
    | nil => simp [L] at hB
    | cons a rest =>
      cases rest with
      | nil => simp [L] at hlen
      | cons b tail =>
        by_cases e : a=B
        · have hab : a≠b := fun z => (List.nodup_cons.mp (L ▸ nd)).1 (z ▸ List.mem_cons_self)
          exact ⟨b,List.mem_cons_of_mem _ List.mem_cons_self,fun hb => hab (e.trans hb.symm)⟩
        · exact ⟨a,List.mem_cons_self,e⟩
  obtain ⟨C,hC,hCB⟩ := ex
  have hactB := act B hB
  have hactC := act C hC
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (mem B hB)
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (mem C hC)
  have hjv := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
  have hlv := Nat.lt_succ_iff.mp (List.mem_range.mp hl)
  have hlne : l≠j := fun e => hCB (congrArg (packet g A P) e)
  refine ⟨packet_uniform G hp hgp HA j (hjv.trans_lt hcp) ((native_none g _).mp hn _ (List.mem_map.mpr ⟨j,hj,rfl⟩)),?_⟩
  intro t ht
  obtain ⟨u,hu⟩ := (active_points G hp hgp HA cap hcp hn l hlv t ht).mp hactC
  obtain ⟨hr,ha,hl'⟩ := Finset.mem_filter.mp hu
  exact ⟨(active_points G hp hgp HA cap hcp hn j hjv t ht).mp hactB,
    u,(mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hr),ha,
      fun h => hlne (hl'.symm.trans (Finset.mem_filter.mp h).2.2)⟩

end PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryAtom
