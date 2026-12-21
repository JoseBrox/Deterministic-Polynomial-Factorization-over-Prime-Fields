module

public import FactorizationAlgebra.RetainedNewtonHistoryAtom

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization.BalancedRootRecursion

namespace PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryStep

open NewtonCellHistory NewtonHistoryEval NewtonHistoryAtom
open NewtonCellAllLevels (Packet Outcome)
open NewtonCellNativeCount (Hit)

variable {p : ℕ} [Fact p.Prime]

def firstNative (L : List (Outcome p)) : Option (ℕ × Hit p) :=
  L.findSome? fun v => match v with
    | .native j r => some (j,r)
    | _ => none

def firstRelative (L : List (Outcome p)) : Option (ℕ × List (Packet p)) :=
  L.zipIdx.findSome? fun (v,i) => match v with
    | .relative parts => some (i,parts)
    | _ => none

omit [Fact p.Prime] in
theorem firstNative_sound {L : List (Outcome p)} {j : ℕ} {r : Hit p}
    (h : firstNative L = some (j,r)) : Outcome.native j r ∈ L := by
  obtain ⟨v,hv,he⟩ := List.exists_of_findSome?_eq_some h
  cases v with
  | native j' r' =>
    have E : (j',r')=(j,r) := Option.some.inj he
    cases E
    exact hv
  | relative parts => cases he
  | unchanged part => cases he

omit [Fact p.Prime] in
theorem firstNative_none (L : List (Outcome p)) :
    firstNative L = none ↔ ∀ (j : ℕ) (r : Hit p), Outcome.native j r ∉ L := by
  rw [firstNative,List.findSome?_eq_none_iff]
  constructor
  · intro H j r h
    have E := H _ h
    change some (j,r) = none at E
    cases E
  · intro H v hv
    cases v with
    | native j r => exact False.elim (H j r hv)
    | relative parts => rfl
    | unchanged part => rfl

omit [Fact p.Prime] in
theorem firstRelative_sound {L : List (Outcome p)} {i : ℕ} {parts : List (Packet p)}
    (h : firstRelative L = some (i,parts)) : L[i]? = some (.relative parts) := by
  obtain ⟨⟨v,k⟩,hv,he⟩ := List.exists_of_findSome?_eq_some h
  cases v with
  | native j r => cases he
  | unchanged part => cases he
  | relative sub =>
    have E : (k,sub)=(i,parts) := Option.some.inj he
    cases E
    exact List.mk_mem_zipIdx_iff_getElem?.mp hv

omit [Fact p.Prime] in
theorem firstRelative_none (L : List (Outcome p)) :
    firstRelative L = none ↔ ∀ parts : List (Packet p), Outcome.relative parts ∉ L := by
  rw [firstRelative,List.findSome?_eq_none_iff]
  constructor
  · intro H parts hm
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hm
    have E := H _ (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
    change some (i,parts) = none at E
    cases E
  · intro H x hx
    obtain ⟨v,i⟩ := x
    cases v with
    | native j r => rfl
    | unchanged part => rfl
    | relative parts => exact False.elim (H parts (List.fst_mem_of_mem_zipIdx hx))

omit [Fact p.Prime] in
theorem all_unchanged {L : List (Outcome p)} (hn : firstNative L = none) (hr : firstRelative L = none) :
    ∀ v ∈ L, ∃ part, v = Outcome.unchanged part := by
  intro v hv
  cases v with
  | native j r => exact False.elim ((firstNative_none L).mp hn j r hv)
  | relative parts => exact False.elim ((firstRelative_none L).mp hr parts hv)
  | unchanged part => exact ⟨part,rfl⟩

noncomputable def checks (g : (F p)[X]) (W : State p) (q : Task) (P : Bi p) : List (Outcome p) :=
  W.atoms.map (fun A => refine g A P (taskCap g q))

inductive Step (p : ℕ) where
  | exhausted
  | invalid (task : Task)
  | native (task : Task) (level : ℕ) (hit : Hit p)
  | relative (task : Task) (atom : ℕ) (parts : List (Packet p))
  | advanced (task : Task) (next : State p)

/-- A different outcome than advanced contains no updated state.
In particular an unevaluated, bad or split-producing head is not
reported as processed and cannot drop any old queue work here. -/
noncomputable def finish (g : (F p)[X]) (W : State p) (q : Task) (P : Bi p) (rest : List Task) : Step p :=
  let L := checks g W q P
  match firstNative L with
  | some (j,r) => .native q j r
  | none => match firstRelative L with
    | some (i,parts) => .relative q i parts
    | none => .advanced q { W with pending := rest }

/-- The actual pending head and only that head is read. Its task is
evaluated once against the unchanged history before checking each of the
unchanged live-atom indices. -/
noncomputable def take (g : (F p)[X]) (W : State p) : Step p :=
  match W.pending with
  | [] => .exhausted
  | q :: rest =>
    match evaluate g W q with
    | none => .invalid q
    | some P => finish g W q P rest

theorem take_invalid (g : (F p)[X]) (W : State p) (q : Task) (rest : List Task)
    (hq : W.pending = q::rest) (he : evaluate g W q = none) :
    take g W = .invalid q := by simp [take,hq,he]

theorem take_native_priority (g : (F p)[X]) (W : State p) (q : Task) (rest : List Task)
    (P : Bi p) (hq : W.pending = q::rest) (he : evaluate g W q = some P)
    (hn : ∃ A ∈ W.atoms, ∃ j r, refine g A P (taskCap g q) = .native j r) :
    ∃ j r, take g W = .native q j r := by
  obtain ⟨A,hA,j,r,h⟩ := hn
  have hm : Outcome.native j r ∈ checks g W q P := List.mem_map.mpr ⟨A,hA,h⟩
  cases E : firstNative (checks g W q P) with
  | none => exact False.elim ((firstNative_none _).mp E j r hm)
  | some answer =>
    obtain ⟨j',r'⟩ := answer
    exact ⟨j',r',by simp [take,hq,he,finish,E]⟩

theorem relative_candidate_receipt {g : (F p)[X]} {W : State p} {q : Task} {P : Bi p}
    {i : ℕ} {parts : List (Packet p)}
    (H : firstRelative (checks g W q P) = some (i,parts)) :
    ∃ A, W.atoms[i]? = some A ∧ refine g A P (taskCap g q) = .relative parts := by
  have E := firstRelative_sound H
  rw [checks,List.getElem?_map] at E
  obtain ⟨A,hA,hr⟩ := Option.map_eq_some_iff.mp E
  exact ⟨A,hA,hr⟩

theorem take_on_all_unchanged (g : (F p)[X]) (W : State p) (q : Task) (rest : List Task)
    (P : Bi p) (hq : W.pending = q::rest) (he : evaluate g W q = some P)
    (H : ∀ A ∈ W.atoms, ∃ part, refine g A P (taskCap g q) = .unchanged part) :
    take g W = .advanced q { W with pending := rest } := by
  have excl (v : Outcome p) (hv : v ∈ checks g W q P) : ∃ part, v = .unchanged part := by
    obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hv
    exact H A hA
  have E : firstNative (checks g W q P) = none := (firstNative_none _).mpr fun j r h => by
    obtain ⟨part,h⟩ := excl _ h
    cases h
  have F : firstRelative (checks g W q P) = none := (firstRelative_none _).mpr fun parts h => by
    obtain ⟨part,h⟩ := excl _ h
    cases h
  simp [take,hq,he,finish,E,F]

/-- Receipt for the only state-changing outcome. The head was genuine,
successfully evaluated, checked unchanged on every existing atom, and
removed once. All other state fields and the remainder are literal. -/
theorem take_pop_exact {g : (F p)[X]} {W V : State p} {q : Task}
    (H : take g W = .advanced q V) :
    ∃ rest P, W.pending = q::rest ∧ evaluate g W q = some P ∧
      (∀ A ∈ W.atoms, ∃ part, refine g A P (taskCap g q) = .unchanged part) ∧
      V.atoms = W.atoms ∧ V.history = W.history ∧ V.pending = rest := by
  cases E : W.pending with
  | nil => simp [take,E] at H
  | cons a rest =>
    cases V' : evaluate g W a with
    | none => simp [take,E,V'] at H
    | some P =>
      cases N : firstNative (checks g W a P) with
      | some x =>
        obtain ⟨j,r⟩ := x
        simp [take,E,V',finish,N] at H
      | none =>
        cases R : firstRelative (checks g W a P) with
        | some x =>
          obtain ⟨i,parts⟩ := x
          simp [take,E,V',finish,N,R] at H
        | none =>
          have HE : a=q ∧ { W with pending := rest }=V := by
            simpa [take,E,V',finish,N,R] using H
          obtain ⟨rfl,rfl⟩ := HE
          refine ⟨rest,P,rfl,V',?_,rfl,rfl,rfl⟩
          intro A hA
          exact all_unchanged N R _ (List.mem_map.mpr ⟨A,hA,rfl⟩)

theorem take_relative_receipt {g : (F p)[X]} {W : State p} {q : Task} {i : ℕ}
    {parts : List (Packet p)} (H : take g W = .relative q i parts) :
    ∃ rest P A, W.pending = q::rest ∧ evaluate g W q = some P ∧
      firstNative (checks g W q P) = none ∧ W.atoms[i]? = some A ∧
      refine g A P (taskCap g q) = .relative parts := by
  cases E : W.pending with
  | nil => simp [take,E] at H
  | cons a rest =>
    cases V' : evaluate g W a with
    | none => simp [take,E,V'] at H
    | some P =>
      cases N : firstNative (checks g W a P) with
      | some x =>
        obtain ⟨j,r⟩ := x
        simp [take,E,V',finish,N] at H
      | none =>
        cases R : firstRelative (checks g W a P) with
        | none => simp [take,E,V',finish,N,R] at H
        | some x =>
          obtain ⟨i',parts'⟩ := x
          have HE : a=q ∧ i'=i ∧ parts'=parts := by simpa [take,E,V',finish,N,R] using H
          obtain ⟨rfl,rfl,rfl⟩ := HE
          obtain ⟨A,hA,hP⟩ := relative_candidate_receipt R
          exact ⟨rest,P,A,rfl,V',N,hA,hP⟩

end PrimeFieldFactorization.NativePrimaryTournament.NewtonHistoryStep
