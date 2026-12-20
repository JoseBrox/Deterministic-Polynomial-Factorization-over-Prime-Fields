import PrimeFieldFactorization.CostLedger

namespace PrimeFieldSetupLedger

/-- At the representation boundary, the tariff of a key comparison and
the tariff of returning a value may differ by key and record. Neither
lookup nor readback is treated as free on a cache hit. -/
def lookup (compare : Nat → Nat → Nat) (k : Nat) :
    List (Nat × V) → Option V × Nat
  | [] => (none,1)
  | (j,v)::xs =>
    if k = j then (some v,compare k j)
    else let t := lookup compare k xs; (t.1, compare k j + t.2)

theorem lookup_none_iff (compare : Nat → Nat → Nat) (k : Nat)
    (s : List (Nat × V)) :
    (lookup compare k s).1 = none ↔ k ∉ s.map Prod.fst := by
  induction s with
  | nil => simp [lookup]
  | cons a xs ih =>
    rcases a with ⟨j,v⟩
    by_cases h : k = j
    · simp [lookup,h]
    · simp [lookup,h,ih]

theorem lookup_hit_mem (compare : Nat → Nat → Nat) (k : Nat)
    (s : List (Nat × V)) (v : V) (h : (lookup compare k s).1 = some v) :
    (k,v) ∈ s := by
  induction s with
  | nil => simp [lookup] at h
  | cons a xs ih =>
    rcases a with ⟨j,u⟩
    by_cases e : k = j
    · subst j
      simp only [lookup,ite_true,Option.some.injEq] at h
      simp [h]
    · have h' : (lookup compare k xs).1 = some v := by
        simpa [lookup,e] using h
      exact List.mem_cons_of_mem _ (ih h')

structure Bill where
  accesses : Nat
  construction : Nat
  deriving DecidableEq

def Bill.total (b : Bill) := b.accesses + b.construction

structure Receipt (V : Type) where
  value : V
  cache : List (Nat × V)
  installed : List Nat
  cost : Bill

/-- build computes the verified record and returns its construction charge.
store and read are separate tariffs, not charges silently absorbed on hits. -/
def request (compare : Nat → Nat → Nat) (read store : Nat → V → Nat)
    (build : Nat → V × Nat) (k : Nat) (s : List (Nat × V)) : Receipt V :=
  let t := lookup compare k s
  match t.1 with
  | some v => ⟨v,s,[],⟨t.2 + read k v,0⟩⟩
  | none =>
    let b := build k
    ⟨b.1,(k,b.1)::s,[k],⟨t.2 + store k b.1 + read k b.1,b.2⟩⟩

theorem request_hit (cmp : Nat → Nat → Nat) (read store : Nat → V → Nat)
    (build : Nat → V × Nat) (k : Nat) (s : List (Nat × V))
    {v : V} (h : (lookup cmp k s).1 = some v) :
    request cmp read store build k s = ⟨v,s,[],⟨(lookup cmp k s).2+read k v,0⟩⟩ := by
  simp [request,h]

theorem request_miss (cmp : Nat → Nat → Nat) (read store : Nat → V → Nat)
    (build : Nat → V × Nat) (k : Nat) (s : List (Nat × V))
    (h : k ∉ s.map Prod.fst) :
    request cmp read store build k s =
      ⟨(build k).1,(k,(build k).1)::s,[k],
        ⟨(lookup cmp k s).2+store k (build k).1+read k (build k).1,(build k).2⟩⟩ := by
  simp [request,(lookup_none_iff cmp k s).mpr h]

structure Run (V : Type) where
  values : List V
  cache : List (Nat × V)
  installed : List Nat
  cost : Bill

def run (cmp : Nat → Nat → Nat) (read store : Nat → V → Nat) (build : Nat → V × Nat) :
    List Nat → List (Nat × V) → Run V
  | [], s => ⟨[],s,[],⟨0,0⟩⟩
  | k::ks, s =>
    let h := request cmp read store build k s
    let t := run cmp read store build ks h.cache
    ⟨h.value::t.values,t.cache,h.installed++t.installed,
      ⟨h.cost.accesses+t.cost.accesses,h.cost.construction+t.cost.construction⟩⟩

theorem run_charges_once (cmp : Nat → Nat → Nat) (read store : Nat → V → Nat)
    (build : Nat → V × Nat) (ks : List Nat) (s : List (Nat × V))
    (hu : (s.map Prod.fst).Nodup)
    (ha : ∀ a ∈ s, a.2 = (build a.1).1) :
    let r := run cmp read store build ks s
    r.values = ks.map (fun k => (build k).1) ∧
    r.cache.map Prod.fst = r.installed.reverse ++ s.map Prod.fst ∧
    r.installed.Nodup ∧ (r.cache.map Prod.fst).Nodup ∧
    (∀ a ∈ r.cache, a.2 = (build a.1).1) ∧
    r.cost.construction = (r.installed.map (fun k => (build k).2)).sum := by
  induction ks generalizing s with
  | nil => simpa [run,hu] using ha
  | cons k ks ih =>
    cases h : (lookup cmp k s).1 with
    | some v =>
      have hv := ha (k,v) (lookup_hit_mem cmp k s v h)
      obtain ⟨hvals,hkeys,hnod,hcache,hbuild,hcost⟩ := ih s hu ha
      simp only [run,request_hit cmp read store build k s h,List.map_cons,List.cons.injEq,
        List.nil_append,Nat.zero_add]
      exact ⟨⟨hv,hvals⟩,hkeys,hnod,hcache,hbuild,hcost⟩
    | none =>
      have hn := (lookup_none_iff cmp k s).mp h
      let S := (k,(build k).1)::s
      have hh : (S.map Prod.fst).Nodup := by simp [S,hn,hu]
      have hA : ∀ a ∈ S, a.2 = (build a.1).1 := by
        intro a he
        simp only [S,List.mem_cons] at he
        rcases he with rfl | he
        · rfl
        · exact ha _ he
      obtain ⟨hvals,hkeys,hnod,hcache,hbuild,hcost⟩ := ih S hh hA
      have hFresh : k ∉ (run cmp read store build ks S).installed := by
        intro hmem
        have hbad : k ∈ (run cmp read store build ks S).installed.reverse := by simpa using hmem
        have hD := List.nodup_append.mp (hkeys ▸ hcache)
        exact (hD.2.2 k hbad k (by simp [S])) rfl
      simp only [run,request_miss cmp read store build k s hn,List.singleton_append,List.map_cons,
        List.cons.injEq,true_and,List.reverse_cons,List.append_assoc,List.sum_cons]
      change _ ∧ _ ∧ (k :: (run cmp read store build ks S).installed).Nodup ∧ _ ∧ _ ∧ _
      refine ⟨hvals,?_,List.nodup_cons.mpr ⟨hFresh,hnod⟩,hcache,hbuild,?_⟩
      · simpa [S] using hkeys
      · rw [hcost]

/-- A repeated request returns the authentic same value; only the first
request may pay construction. All accesses are still in the access row. -/
theorem repeated_request (cmp : Nat → Nat → Nat) (read store : Nat → V → Nat)
    (build : Nat → V × Nat) (k : Nat) :
    let r := run cmp read store build [k,k] []
    r.values = [(build k).1,(build k).1] ∧ r.installed = [k] ∧
    r.cost.construction = (build k).2 ∧
    r.cost.accesses = 1+store k (build k).1+read k (build k).1+
      (cmp k k+read k (build k).1) := by
  simp [run,request,lookup]

end PrimeFieldSetupLedger
