import FactorizationAlgebra.ConductorTorsionPackets
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

namespace PrimeFieldFactorization.ConductorTorsionBasis
open ConductorCMOrder ConductorClassEquiv ConductorClassMultiply
  ConductorAdmissibleClass ConductorTorsionPackets
open SharedCMWitness (discriminantSize)
open scoped NumberField

abbrev Index (a : Nat) := Fin (ConductorReducedEnum.enumerate (discriminantSize a)).length

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

/-- The fallback is unreachable on a canonical input by the checked
class multiplication theorem. Retain the checked index type throughout. -/
def mulAt (a : Nat) (i j : Index a) : Index a :=
  match multiplyIndex a i.val j.val with
  | none => i
  | some k => if h : k < (ConductorReducedEnum.enumerate (discriminantSize a)).length then ⟨k,h⟩ else i

theorem mulAt_class (i j : Index a) :
    classAt ha (mulAt a i j) = classAt ha i * classAt ha j := by
  obtain ⟨k,hk,hc⟩ := multiplyIndex_sound ha i j
  have he : mulAt a i j = k := by
    simp [mulAt,hk,k.isLt]
  rw [he,hc]

def powAt (a : Nat) (i : Index a) (n : Nat) : Index a :=
  match powerIndex a i.val n with
  | none => i
  | some k => if h : k < (ConductorReducedEnum.enumerate (discriminantSize a)).length then ⟨k,h⟩ else i

theorem powAt_class (i : Index a) (n : Nat) :
    classAt ha (powAt a i n) = classAt ha i ^ n := by
  obtain ⟨k,hk,hc⟩ := powerIndex_sound ha i n
  have he : powAt a i n = k := by
    simp [powAt,hk,k.isLt]
  rw [he,hc]

def unitAt (a : Nat) : Option (Index a) := do
  let k ← unitIndex a
  if h : k < (ConductorReducedEnum.enumerate (discriminantSize a)).length then some ⟨k,h⟩ else none

theorem unitAt_total : ∃ (u : Index a), unitAt a = some u ∧ classAt ha u = 1 := by
  obtain ⟨k,hk,hc⟩ := unitIndex_sound ha
  exact ⟨k,by simp [unitAt,hk,k.isLt],hc⟩

/-- The order on the product table records independent exponents:
for each power 0,...,r−1 of the newly appended generator, use every
old exponent tuple once. -/
def expand (a r : Nat) (g : Index a) (old : List (Index a)) : List (Index a) :=
  (List.finRange r).flatMap fun n => old.map fun x => mulAt a x (powAt a g n.val)

def products (a r : Nat) (u : Index a) (bs : List (Index a)) : List (Index a) :=
  bs.foldl (fun old g => expand a r g old) [u]

noncomputable def generated (bs : List (Index a)) : Subgroup (ClassGroup (𝓞 (RawCM a))) :=
  Subgroup.closure {c | ∃ i ∈ bs, classAt ha i = c}

theorem mem_generated (bs : List (Index a)) (i : Index a) (hi : i ∈ bs) :
    classAt ha i ∈ generated ha bs := Subgroup.subset_closure ⟨i,hi,rfl⟩

theorem generated_append (bs : List (Index a)) (g : Index a) :
    generated ha (bs++[g]) = generated ha bs ⊔ Subgroup.zpowers (classAt ha g) := by
  have hS : {c | ∃ i ∈ bs++[g], classAt ha i = c} =
      {c | ∃ i ∈ bs, classAt ha i = c} ∪ {classAt ha g} := by
    ext c
    simp only [Set.mem_ofPred_eq,Set.mem_union,Set.mem_singleton_iff,List.mem_append,List.mem_singleton]
    constructor
    · rintro ⟨i,hi,he⟩
      rcases hi with hi | rfl
      · exact Or.inl ⟨i,hi,he⟩
      · exact Or.inr he.symm
    · rintro (⟨i,hi,he⟩|rfl)
      · exact ⟨i,Or.inl hi,he⟩
      · exact ⟨g,Or.inr rfl,rfl⟩
  rw [generated,hS,Subgroup.closure_union,← Subgroup.zpowers_eq_closure,generated]

private theorem bounded_powers {G : Type*} [Group G] {c x : G} {r : Nat}
    (hr : 0 < r) (hc : c^r = 1) :
    x ∈ Subgroup.zpowers c ↔ ∃ n : Fin r, c^n.val = x := by
  have hf : IsOfFinOrder c := isOfFinOrder_iff_pow_eq_one.mpr ⟨r,hr,hc⟩
  rw [← hf.mem_powers_iff_mem_zpowers]
  constructor
  · rintro ⟨n,hn⟩
    change c^n = x at hn
    have hh : c^(n%r) * (c^r)^(n/r) = c^n := by
      rw [← pow_mul,← pow_add,Nat.mod_add_div]
    exact ⟨⟨n%r,Nat.mod_lt _ hr⟩,(by simpa [hc] using hh : c^(n%r)=c^n).trans hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨n.val,hn⟩

theorem expand_membership (r : Nat) (hr : 0 < r) (g : Index a)
    (hg : classAt ha g^r = 1) (old : List (Index a))
    (H : Subgroup (ClassGroup (𝓞 (RawCM a))))
    (hOld : ∀ i : Index a, i ∈ old ↔ classAt ha i ∈ H) (i : Index a) :
    i ∈ expand a r g old ↔ classAt ha i ∈ H ⊔ Subgroup.zpowers (classAt ha g) := by
  rw [expand,List.mem_flatMap,Subgroup.mem_sup]
  constructor
  · rintro ⟨n,_,hn⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    exact ⟨classAt ha x,(hOld x).mp hx, classAt ha g^n.val,
      (bounded_powers hr hg).mpr ⟨n,rfl⟩,
      by rw [mulAt_class ha,powAt_class ha]⟩
  · rintro ⟨x,hx,y,hy,he⟩
    obtain ⟨j,rfl⟩ := (classAt_bijective ha).2 x
    obtain ⟨n,hn⟩ := (bounded_powers hr hg).mp hy
    refine ⟨n,by simp, List.mem_map.mpr ⟨j,(hOld j).mpr hx,?_⟩⟩
    apply (classAt_bijective ha).1
    rwa [mulAt_class ha,powAt_class ha,hn]

/-- At a prime index, appending an element outside the old subgroup
creates exactly r disjoint cosets. This is independence, not merely
success of a finite membership test. -/
theorem expand_nodup (r : Nat) [Fact r.Prime] (g : Index a)
    (hg : classAt ha g^r = 1) (old : List (Index a)) (hN : old.Nodup)
    (H : Subgroup (ClassGroup (𝓞 (RawCM a))))
    (hOld : ∀ i : Index a, i ∈ old ↔ classAt ha i ∈ H)
    (hnew : classAt ha g ∉ H) : (expand a r g old).Nodup := by
  let q := QuotientGroup.mk' H
  have hq : (q (classAt ha g))^r = 1 := by rw [← map_pow,hg,map_one]
  have hne : q (classAt ha g) ≠ 1 := fun h => hnew ((QuotientGroup.eq_one_iff _).mp h)
  have ho : orderOf (q (classAt ha g)) = r := orderOf_eq_prime hq hne
  apply List.nodup_flatMap.mpr
  refine ⟨?_,?_⟩
  · intro n _
    apply hN.map
    intro x y he
    apply (classAt_bijective ha).1
    have ee := congrArg (classAt ha) he
    rw [mulAt_class ha,mulAt_class ha] at ee
    exact mul_right_cancel ee
  · apply (List.nodup_finRange r).imp
    intro m n hmn
    apply List.disjoint_left.mpr
    intro i hi hj
    obtain ⟨x,hx,hxi⟩ := List.mem_map.mp hi
    obtain ⟨y,hy,hyj⟩ := List.mem_map.mp hj
    have hxy := congrArg (fun z => q (classAt ha z)) (hxi.trans hyj.symm)
    have hX : q (classAt ha x) = 1 := (QuotientGroup.eq_one_iff _).mpr ((hOld x).mp hx)
    have hY : q (classAt ha y) = 1 := (QuotientGroup.eq_one_iff _).mpr ((hOld y).mp hy)
    simp only [mulAt_class ha,powAt_class ha,map_mul,map_pow,hX,hY,one_mul] at hxy
    have hmi : m.val < orderOf (q (classAt ha g)) := ho.symm ▸ m.isLt
    have hni : n.val < orderOf (q (classAt ha g)) := ho.symm ▸ n.isLt
    exact hmn (Fin.ext (pow_injOn_Iio_orderOf hmi hni hxy))

structure State (a : Nat) where
  basis : List (Index a)
  table : List (Index a)

private structure Invariant (r : Nat) (u : Index a) (s : State a) : Prop where
  correct : ∀ i : Index a, i ∈ s.table ↔ classAt ha i ∈ generated ha s.basis
  exactProducts : s.table = products a r u s.basis
  independent : s.table.Nodup
  torsion : ∀ i ∈ s.basis, classAt ha i^r = 1

/-- Skip exactly those candidates already in the current span. -/
def step (a r : Nat) (s : State a) (g : Index a) : State a :=
  if g ∈ s.table then s else ⟨s.basis++[g],expand a r g s.table⟩

private theorem step_invariant (r : Nat) [Fact r.Prime] (u : Index a)
    (s : State a) (g : Index a) (hg : classAt ha g^r = 1)
    (h : Invariant ha r u s) : Invariant ha r u (step a r s g) := by
  by_cases hm : g ∈ s.table
  · simpa [step,hm] using h
  · unfold step
    rw [ite_eq_right hm]
    refine ⟨?_,?_,?_,?_⟩
    · intro i
      rw [generated_append ha]
      exact expand_membership ha r (Fact.out : Nat.Prime r).pos g hg s.table _ h.correct i
    · change expand a r g s.table = products a r u (s.basis++[g])
      rw [products,List.foldl_append,List.foldl_cons,List.foldl_nil,← products,h.exactProducts]
    · exact expand_nodup ha r g hg s.table h.independent _ h.correct (fun hi => hm ((h.correct g).mpr hi))
    · intro i hi
      rcases List.mem_append.mp hi with hi | hi
      · exact h.torsion i hi
      · exact (List.mem_singleton.mp hi).symm ▸ hg

private theorem step_growth (r : Nat) (s : State a) (g : Index a) :
    generated ha s.basis ≤ generated ha (step a r s g).basis := by
  by_cases hm : g ∈ s.table
  · simp [step,hm]
  · rw [step,ite_eq_right hm]
    change generated ha s.basis ≤ generated ha (s.basis++[g])
    rw [generated_append ha]
    exact le_sup_left

private theorem step_in_span (r : Nat) (u : Index a) (s : State a)
    (g : Index a) (h : Invariant ha r u s) : classAt ha g ∈ generated ha (step a r s g).basis := by
  by_cases hm : g ∈ s.table
  · simpa [step,hm] using (h.correct g).mp hm
  · rw [step,ite_eq_right hm]
    exact mem_generated ha _ g (List.mem_append.mpr (Or.inr (by simp)))

private theorem run_invariant (r : Nat) [Fact r.Prime] (u : Index a) (gs : List (Index a))
    (hg : ∀ g ∈ gs, classAt ha g^r = 1) (s : State a) (h : Invariant ha r u s) :
    let out := gs.foldl (step a r) s
    Invariant ha r u out ∧ generated ha s.basis ≤ generated ha out.basis ∧
      ∀ g ∈ gs, classAt ha g ∈ generated ha out.basis := by
  induction gs generalizing s with
  | nil => exact ⟨h,le_rfl,by simp⟩
  | cons g gs ih =>
    let t := step a r s g
    have ht := step_invariant ha r u s g (hg g (by simp)) h
    obtain ⟨hO,hS,hG⟩ := ih (fun i hi => hg i (List.mem_cons_of_mem _ hi)) t ht
    refine ⟨hO,(step_growth ha r s g).trans hS,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact hS (step_in_span ha r u s i h)
    · exact hG i hi

def candidates (a r : Nat) : List (Index a) :=
  (List.finRange _).filter (fun i => (torsionIndices a r).contains i.val)

theorem mem_candidates (r : Nat) (i : Index a) :
    i ∈ candidates a r ↔ classAt ha i^r = 1 := by
  simp only [candidates,List.mem_filter,List.mem_finRange,true_and,List.contains_iff_mem]
  constructor
  · intro hi
    obtain ⟨_,h⟩ := (mem_torsionIndices ha r i.val).mp hi
    exact h
  · intro h
    exact (mem_torsionIndices ha r i.val).mpr ⟨i.isLt,h⟩

/-- Greedy reference basis of the actual r-torsion. -/
def chooseBasis (a r : Nat) : Option (State a) := do
  let u ← unitAt a
  return (candidates a r).foldl (step a r) ⟨[],[u]⟩

theorem chooseBasis_spec (r : Nat) [Fact r.Prime] :
    ∃ (s : State a) (u : Index a), chooseBasis a r = some s ∧ classAt ha u = 1 ∧
      generated ha s.basis = torsionGroup a r ∧
      s.table = products a r u s.basis ∧ s.table.Nodup ∧
      ∀ i ∈ s.basis, classAt ha i^r = 1 := by
  obtain ⟨u,hu,hunit⟩ := unitAt_total ha
  let initial : State a := ⟨[],[u]⟩
  let s := (candidates a r).foldl (step a r) initial
  have hInit : Invariant ha r u initial := by
    refine ⟨?_,rfl,by simp [initial],by simp [initial]⟩
    intro i
    have hc : generated ha [] = ⊥ := by simp [generated]
    change i ∈ [u] ↔ classAt ha i ∈ generated ha []
    rw [hc,List.mem_singleton,Subgroup.mem_bot]
    exact ⟨fun h => h.symm ▸ hunit,
      fun h => (classAt_bijective ha).1 (h.trans hunit.symm)⟩
  obtain ⟨hS,_,hG⟩ := run_invariant ha r u (candidates a r)
    (fun i hi => (mem_candidates ha r i).mp hi) initial hInit
  have hgen : generated ha s.basis = torsionGroup a r := by
    apply le_antisymm
    · apply (Subgroup.closure_le (torsionGroup a r)).mpr
      rintro _ ⟨i,hi,rfl⟩
      exact hS.torsion i hi
    · intro c hc
      obtain ⟨i,rfl⟩ := (classAt_bijective ha).2 c
      exact hG i ((mem_candidates ha r i).mpr hc)
  exact ⟨s,u,by simp [chooseBasis,hu,s,initial],hunit,hgen,hS.exactProducts,hS.independent,hS.torsion⟩


theorem expand_length (a r : Nat) (g : Index a) (old : List (Index a)) :
    (expand a r g old).length = r*old.length := by
  simp [expand,List.length_flatMap,List.map_const']

theorem products_length (a r : Nat) (u : Index a) (bs : List (Index a)) :
    (products a r u bs).length = r^bs.length := by
  have hm (old : List (Index a)) :
      (bs.foldl (fun old g => expand a r g old) old).length = r^bs.length * old.length := by
    induction bs generalizing old with
    | nil => simp
    | cons g bs ih =>
      rw [List.foldl_cons,ih,expand_length,List.length_cons,pow_succ,Nat.mul_assoc]
  simpa [products] using hm [u]

/-- Restrict the already verified integral-word producer to the selected
independent indices. Redundant torsion classes are not prepared here. -/
def basisPackets (a r : Nat) : Option (State a × List Entry) := do
  let s ← chooseBasis a r
  let es ← s.basis.mapM (fun i => torsionEntry a r i.val)
  return (s,es)

private theorem basisPackets_aux (r : Nat) (bs : List (Index a))
    (h : ∀ i ∈ bs, classAt ha i^r = 1) :
    ∃ es, bs.mapM (fun i => torsionEntry a r i.val) = some es ∧
      es.map Entry.index = bs.map Fin.val ∧ ∀ e ∈ es, Certified ha r e := by
  induction bs with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons i bs ih =>
    have hi := (mem_torsionIndices ha r i.val).mpr ⟨i.isLt,h i (by simp)⟩
    obtain ⟨e,he,hI,hC⟩ := torsionEntry_total ha r i.val hi
    obtain ⟨es,hes,hb,hCs⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨e::es,by simp [List.mapM_cons,he,hes],by simp [hI,hb],?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hC
    · exact hCs w hw

theorem basisPackets_spec (r : Nat) [Fact r.Prime] :
    ∃ (s : State a) (u : Index a) (es : List Entry),
      basisPackets a r = some (s,es) ∧ classAt ha u = 1 ∧
      generated ha s.basis = torsionGroup a r ∧
      s.table = products a r u s.basis ∧ s.table.Nodup ∧ s.table.length = r^s.basis.length ∧
      es.map Entry.index = s.basis.map Fin.val ∧ ∀ e ∈ es, Certified ha r e := by
  obtain ⟨s,u,hc,hu,hgen,hprod,hnd,ht⟩ := chooseBasis_spec ha r
  obtain ⟨es,he,hi,hC⟩ := basisPackets_aux ha r s.basis ht
  exact ⟨s,u,es,by simp [basisPackets,hc,he],hu,hgen,hprod,hnd,
    (congrArg List.length hprod).trans (products_length a r u s.basis),hi,hC⟩

end PrimeFieldFactorization.ConductorTorsionBasis
