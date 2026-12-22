module

public import FactorizationAlgebra.RetainedMountedFirstShared
public import FactorizationAlgebra.RetainedMountedOwnerSeal
public import FactorizationAlgebra.RetainedMountedReachedFrame

/-! A fixed-current-field all-owner controller. The first mount and
later mounts receive the same ordered chart, while only a running
later round can request the next grades, target and roots. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerLoop

open FinishedFieldHandoff (Finished)
open MountedOwnerTraverse (Captured traverse traverse_exact)
open MountedOwnerSeal (shift)

variable {K : Type} [Field K] [DecidableEq K] {n s a : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => (J × J)

structure Chart (K : Type) [Field K] (n s a : ℕ) where
  F : K[X]
  cover : DenseMaskRow K s
  zeta : K
  d : ℕ
  alpha : Fin (n+1) → K
  owner : Fin a → K
  start : Fin a
  port : RetainedScalarRootPort K (n+1)
  order : 1 < n+1

abbrev Banks (K : Type) (n s a : ℕ) :=
  Fin a → Σ w, Finished K (n+1) w s

inductive Stop (K : Type) [Field K]
  | width (word left right : K[X])
  | rank (row col : ℕ) (word left right : K[X]) (checks : ℕ)
  | homogenizer (free : ℕ) (word left right : K[X]) (checks : ℕ)
  | empty (checks : ℕ)

abbrev Reply (K : Type) [Field K] (n s a : ℕ) :=
  Stop K ⊕ Banks K n s a

def prepareFirst (c : Chart K n s a) :=
  traverse fun i => MountedFirstFrame.runMountedFirstFrame c.port c.order c.cover c.zeta
    c.d c.alpha (c.owner i) c.owner

def sealBatch (c : Chart K n s a) (l : Fin a → ℕ) (w : Ix → ℕ)
    (received : ∀ i, MountedOwnerWrap.Received K n s (l i) c.F w (shift n c.d)) :
    Option (Banks K n s a) :=
  traverse fun i =>
    (MountedOwnerSeal.sealOwner c.F c.cover c.zeta c.d (c.owner i) w (received i)).map
      (fun p => ⟨_,p.2⟩)

def sealFirst (c : Chart K n s a) :
    MountedFirstShared.Reply K n s a c.F (shift n c.d) → Option (Reply K n s a)
  | .widthSplit p g h => some (.inl (.width p g h))
  | .rank r j p g h checks => some (.inl (.rank r j p g h checks))
  | .homogenizer j p g h checks => some (.inl (.homogenizer j p g h checks))
  | .empty checks => some (.inl (.empty checks))
  | .continued w _ _ data => (sealBatch c (fun _ => 2) w data).map Sum.inr

noncomputable def first (c : Chart K n s a) : Option (Reply K n s a) := do
  let inputs ← prepareFirst c
  let r ← MountedFirstShared.run c.F c.order c.cover c.zeta c.owner inputs c.start (shift n c.d)
  sealFirst c r

/-- Only an ordinary successor calls advance. The pre-bank is
not an argument, so the owner cannot be resealed here. -/
def prepareReached (c : Chart K n s a) (b : Banks K n s a) :=
  traverse fun i => do
    let ⟨u,p⟩ := b i
    let (out,r,target) ← FinishedFieldHandoff.advance (RingHom.id K) c.order p
    let input ← MountedReachedFrame.mountReached c.port c.cover c.zeta c.d c.alpha c.owner
      out r target
    pure (input, (⟨u,_,out,target⟩ : Captured K Q))

def sealReached (c : Chart K n s a) (source : Fin a → Captured K Q) :
    MountedOwnerTraverse.Reply K n s a c.F source (shift n c.d) → Option (Reply K n s a)
  | .widthSplit p g h => some (.inl (.width p g h))
  | .rank r j p g h checks => some (.inl (.rank r j p g h checks))
  | .homogenizer j p g h checks => some (.inl (.homogenizer j p g h checks))
  | .empty checks => some (.inl (.empty checks))
  | .continued w _ _ data => (sealBatch c (fun i => (source i).v) w data).map Sum.inr

noncomputable def reached (c : Chart K n s a) (b : Banks K n s a) : Option (Reply K n s a) := do
  let p ← prepareReached c b
  let source := fun i => (p i).2
  let r ← MountedOwnerTraverse.run c.F c.order c.cover c.zeta c.owner (fun i => (p i).1)
    c.start source (shift n c.d)
  sealReached c source r

/-- Fuel counts rounds strictly after the supplied sealed banks.
In particular the zero-fuel case does not prepare a frame. -/
noncomputable def resume (c : Chart K n s a) : ℕ → Banks K n s a → Option (Reply K n s a)
  | 0, b => some (.inr b)
  | k+1, b => (reached c b).bind fun
    | .inl stop => some (.inl stop)
    | .inr next => resume c k next

/-- Later is the number of rounds after the first ramified round,
namely cap - 2 on the cap-at-least-two manuscript branch.
Absence never masquerades as an early proper split. -/
noncomputable def run (c : Chart K n s a) (later : ℕ) : Option (Reply K n s a) :=
  (first c).bind fun
    | .inl stop => some (.inl stop)
    | .inr b => resume c later b

theorem at_cap (c : Chart K n s a) (b : Banks K n s a) :
    resume c 0 b = some (.inr b) := rfl

theorem first_stop (c : Chart K n s a) (stop : Stop K) (later : ℕ)
    (h : first c = some (.inl stop)) : run c later = some (.inl stop) := by
  rw [run,h]
  rfl

theorem reached_stop (c : Chart K n s a) (b : Banks K n s a) (stop : Stop K) (later : ℕ)
    (h : reached c b = some (.inl stop)) : resume c (later+1) b = some (.inl stop) := by
  rw [resume,h]
  rfl

theorem refuses_first (c : Chart K n s a) (i : Fin a)
    (h : MountedFirstFrame.runMountedFirstFrame c.port c.order c.cover c.zeta c.d c.alpha
      (c.owner i) c.owner = none) (later : ℕ) : run c later = none := by
  have H : prepareFirst c = none := by
    cases hp : prepareFirst c with
    | none => rfl
    | some p =>
      have hi := (traverse_exact _ p).mp hp i
      rw [h] at hi
      cases hi
  simp [run,first,H]

theorem sealBatch_owner (c : Chart K n s a) (l : Fin a → ℕ) (w : Ix → ℕ)
    (data : ∀ i, MountedOwnerWrap.Received K n s (l i) c.F w (shift n c.d))
    (b : Banks K n s a) (h : sealBatch c l w data = some b) :
    ∀ i, (b i).2.selected = c.owner i := by
  intro i
  have H := (traverse_exact _ b).mp h i
  obtain ⟨cell,hCell,hb⟩ := Option.map_eq_some_iff.mp H
  rw [← hb]
  unfold MountedOwnerSeal.sealOwner at hCell
  obtain ⟨p,hp,hpc⟩ := Option.map_eq_some_iff.mp hCell
  rw [← hpc]
  unfold FinishedFieldHandoff.finish at hp
  obtain ⟨⟨seed,spare,inf⟩,_,he⟩ := Option.map_eq_some_iff.mp hp
  rw [← he]

theorem sealFirst_owner (c : Chart K n s a) (r : MountedFirstShared.Reply K n s a c.F (shift n c.d))
    (b : Banks K n s a) (h : sealFirst c r = some (.inr b)) :
    ∀ i, (b i).2.selected = c.owner i := by
  cases r with
  | continued w j checks data =>
    obtain ⟨p,hp,he⟩ := Option.map_eq_some_iff.mp h
    cases Sum.inr.inj he
    exact sealBatch_owner c _ _ _ _ hp
  | widthSplit | rank | homogenizer | empty => cases h

theorem sealReached_owner (c : Chart K n s a) (source : Fin a → Captured K Q)
    (r : MountedOwnerTraverse.Reply K n s a c.F source (shift n c.d))
    (b : Banks K n s a) (h : sealReached c source r = some (.inr b)) :
    ∀ i, (b i).2.selected = c.owner i := by
  cases r with
  | continued w j checks data =>
    obtain ⟨p,hp,he⟩ := Option.map_eq_some_iff.mp h
    cases Sum.inr.inj he
    exact sealBatch_owner c _ _ _ _ hp
  | widthSplit | rank | homogenizer | empty => cases h

theorem reached_owner (c : Chart K n s a) (b out : Banks K n s a)
    (h : reached c b = some (.inr out)) : ∀ i, (out i).2.selected = c.owner i := by
  unfold reached at h
  obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,_,h⟩ := Option.bind_eq_some_iff.mp h
  exact sealReached_owner c _ r out h

theorem resume_owner (c : Chart K n s a) (k : ℕ) (b out : Banks K n s a)
    (hb : ∀ i, (b i).2.selected = c.owner i) (h : resume c k b = some (.inr out)) :
    ∀ i, (out i).2.selected = c.owner i := by
  induction k generalizing b with
  | zero =>
    have H := Sum.inr.inj (Option.some.inj h)
    subst out
    exact hb
  | succ k ih =>
    rw [resume] at h
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases r with
    | inl stop => cases h
    | inr b' => exact ih b' (reached_owner c b b' hr) h

/-- Every slot of a returned terminal vector keeps its original
mark, including after any number of actual successor rounds. -/
theorem run_owner (c : Chart K n s a) (later : ℕ) (out : Banks K n s a)
    (h : run c later = some (.inr out)) : ∀ i, (out i).2.selected = c.owner i := by
  unfold run at h
  obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
  cases r with
  | inl stop => cases h
  | inr b =>
    unfold first at hr
    obtain ⟨p,_,hr⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨r,_,hr⟩ := Option.bind_eq_some_iff.mp hr
    exact resume_owner c later b out (sealFirst_owner c r b hr) h

end PrimeFieldFactorization.RiemannRoch.MountedOwnerLoop
