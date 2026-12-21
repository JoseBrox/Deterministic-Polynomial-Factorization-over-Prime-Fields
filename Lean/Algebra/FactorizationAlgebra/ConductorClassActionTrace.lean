import FactorizationAlgebra.ConductorAnchoredProjector

namespace PrimeFieldFactorization.ConductorClassActionTrace

open Polynomial ExactMonic ConductorClassProjector
open scoped NumberField

abbrev ProductTable (n : Nat) := Fin n → Fin n → Option (Fin n)
abbrev Bank (n : Nat) (k : Type*) (h : Nat) := Fin n → Option (Word k h)

structure Generator (n : Nat) (k : Type*) (h : Nat) where
  index : Fin n
  word : Word k h

structure Step (n m : Nat) where
  parent : Fin n
  generator : Fin m
  target : Fin n

section Runtime
variable {k L : Type*} [Field k] [DecidableEq k] [Field L] [DecidableEq L]
variable {n m h : Nat}

def literalJ : Word k h := fun j => if j.val=1 then 1 else 0

def initial (id : Fin n) : Bank n k h :=
  fun j => if j=id then some literalJ else none

def write (B : Bank n k h) (j : Fin n) (w : Word k h) : Bank n k h :=
  fun i => if i=j then some w else B i

/-- Only generating words are checked against the actual row of the
class multiplication table. Failed products are never accepted. -/
def generatorFlag (i : k →+* L) (mul : ProductTable n) (roots : Fin n → L)
    (gens : Fin m → Generator n k h) : Bool :=
  (List.finRange m).all fun s => (List.finRange n).all fun j =>
    match mul j (gens s).index with
    | none => false
    | some b => decide (evalWord i (gens s).word (roots j) = roots b)

theorem generatorFlag_exact (i : k →+* L) (mul : ProductTable n) (roots : Fin n → L)
    (gens : Fin m → Generator n k h) :
    generatorFlag i mul roots gens = true ↔
      ∀ s j, ∃ b, mul j (gens s).index = some b ∧
        evalWord i (gens s).word (roots j) = roots b := by
  simp only [generatorFlag,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro h s j
    specialize h s j
    cases hb : mul j (gens s).index with
    | none => simp [hb] at h
    | some b => exact ⟨b,rfl,by simpa [hb] using h⟩
  · intro h s j
    obtain ⟨b,hb,he⟩ := h s j
    simp [hb,he]

/-- A fresh-parent instruction assembles the actual monic substitution
word. It cannot consume an unpaid parent, overwrite a paid row, or
assert a target different from the literal product. -/
def step (f : Word k h) (mul : ProductTable n) (gens : Fin m → Generator n k h)
    (s : Step n m) (B : Bank n k h) : Option (Bank n k h) :=
  if (B s.target).isNone ∧ mul s.parent (gens s.generator).index = some s.target then
    (B s.parent).map fun w => write B s.target (substitute f w (gens s.generator).word)
  else none

theorem step_exact (f : Word k h) (mul : ProductTable n) (gens : Fin m → Generator n k h)
    (s : Step n m) (B C : Bank n k h) :
    step f mul gens s B = some C ↔ (B s.target).isNone = true ∧
      mul s.parent (gens s.generator).index = some s.target ∧
      ∃ w, B s.parent = some w ∧ write B s.target (substitute f w (gens s.generator).word) = C := by
  unfold step
  split
  · rename_i h
    simpa only [h.1,h.2,true_and] using
      (Option.map_eq_some_iff :
        Option.map (fun w => write B s.target (substitute f w (gens s.generator).word)) (B s.parent) =
          some C ↔ _)
  · simp_all

def replay (f : Word k h) (mul : ProductTable n) (gens : Fin m → Generator n k h) :
    List (Step n m) → Bank n k h → Option (Bank n k h)
  | [], B => some B
  | s::ss, B => (step f mul gens s B).bind (replay f mul gens ss)

/-- All slots must actually have been written. No hidden default row. -/
def extract (B : Bank n k h) : Option (Fin n → Word k h) :=
  if h : (List.finRange n).all (fun i => (B i).isSome) = true then
    some (fun i => (B i).get ((List.all_eq_true.mp h) i (List.mem_finRange _)))
  else none

omit [Field k] [DecidableEq k] in
theorem extract_exact (B : Bank n k h) (A : Fin n → Word k h) :
    extract B = some A ↔ ∀ i, B i = some (A i) := by
  unfold extract
  split
  · rename_i hz
    constructor
    · intro he i
      rw [← Option.some.inj he,Option.some_get]
    · intro he
      congr 1
      funext i
      exact Option.get_of_eq_some _ (he i)
  · rename_i hz
    constructor
    · intro h; cases h
    · intro he
      apply (hz _).elim
      apply List.all_eq_true.mpr
      intro i _
      simp [he]

/-- Bound the trace by the actual number of classes: one pre-existing
identity row plus exactly n−1 fresh deposits. The supplied generator
array is not the answer table. -/
def build (i : k →+* L) (f : Word k h) (mul : ProductTable n) (id : Fin n)
    (roots : Fin n → L) (gens : Fin m → Generator n k h) (ss : List (Step n m)) :
    Option (Fin n → Word k h) :=
  if 0 < h ∧ ss.length+1=n ∧
      rootFlag i f (List.finRange n) roots = true ∧ generatorFlag i mul roots gens = true then
    (replay f mul gens ss (initial id)).bind extract
  else none

theorem build_exact (i : k →+* L) (f : Word k h) (mul : ProductTable n) (id : Fin n)
    (roots : Fin n → L) (gens : Fin m → Generator n k h) (ss : List (Step n m))
    (A : Fin n → Word k h) :
    build i f mul id roots gens ss = some A ↔
      0<h ∧ ss.length+1=n ∧ rootFlag i f (List.finRange n) roots = true ∧
      generatorFlag i mul roots gens = true ∧
      ∃ B, replay f mul gens ss (initial id)=some B ∧ ∀ j, B j = some (A j) := by
  unfold build
  split
  · rename_i hh
    simp only [hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,true_and,Option.bind_eq_some_iff,extract_exact]
  · simp_all

end Runtime

section Correctness
variable {k L G : Type*} [Field k] [DecidableEq k] [Field L] [DecidableEq L] [Group G]
variable {n m h : Nat} {mul : ProductTable n} {id : Fin n}

/-- The index equivalence is proof-only. The checked runtime table is
the actual index operation, not a second choice of abstract classes. -/
structure TableModel (mul : ProductTable n) (id : Fin n) (G : Type*) [Group G] where
  index : Fin n ≃ G
  unit : index id = 1
  product : ∀ a b, mul a b = some (index.symm (index a*index b))

def Represents (M : TableModel mul id G) (i : k →+* L) (roots : Fin n → L)
    (a : Fin n) (w : Word k h) : Prop :=
  ∀ j, evalWord i w (roots j) = roots (M.index.symm (M.index j*M.index a))

private theorem j_read (f : Word k h) (hh : 0 < h) :
    read f literalJ = AdjoinRoot.root (modulus f) := by
  rw [read_poly,← AdjoinRoot.mk_X]
  congr 1
  ext j
  rw [coeff_readVector,coeff_X]
  by_cases hj : j < h+1
  · simp [hj,baseModel,literalJ]
  · have hJ : j≠1 := by omega
    simp [hj,hJ]

variable (M : TableModel mul id G) (i : k →+* L) (f : Word k h) (roots : Fin n → L)

theorem original_represents (hh : 0<h) (hr : rootFlag i f (List.finRange n) roots=true) :
    Represents M i roots id (literalJ : Word k h) := by
  intro j
  have hz := (rootFlag_iff i f _ roots).mp hr j (List.mem_finRange _)
  rw [← point_read i f _ _ hz,j_read f hh,point,AdjoinRoot.lift_root,M.unit,mul_one,
    M.index.symm_apply_apply]

theorem generator_represents (gens : Fin m → Generator n k h)
    (hg : generatorFlag i mul roots gens=true) (s : Fin m) :
    Represents M i roots (gens s).index (gens s).word := by
  intro j
  obtain ⟨b,hb,hE⟩ := (generatorFlag_exact i mul roots gens).mp hg s j
  have ht := Option.some.inj (hb.symm.trans (M.product j (gens s).index))
  exact ht ▸ hE

/-- The order of substitution is important: first evaluate S_a,
then evaluate S_b at that translated label. -/
theorem composed_represents
    (hr : rootFlag i f (List.finRange n) roots=true)
    (a b c : Fin n) (hprod : mul a b=some c) (u v : Word k h)
    (hu : Represents M i roots a u) (hv : Represents M i roots b v) :
    Represents M i roots c (substitute f u v) := by
  intro j
  have hz := (rootFlag_iff i f _ roots).mp hr j (List.mem_finRange _)
  have hc : M.index c=M.index a*M.index b := by
    have H := Option.some.inj (hprod.symm.trans (M.product a b))
    exact (congrArg M.index H).trans (M.index.apply_symm_apply _)
  rw [← point_read i f _ _ hz,substitute_point i f u v _ hz,hu j,hv,
    M.index.apply_symm_apply,hc,mul_assoc]

def Good (B : Bank n k h) : Prop :=
  ∀ j w, B j=some w → Represents M i roots j w

theorem replay_good (gens : Fin m → Generator n k h) (ss : List (Step n m))
    (hr : rootFlag i f (List.finRange n) roots=true) (hg : generatorFlag i mul roots gens=true)
    (B C : Bank n k h) (hB : Good M i roots B)
    (hs : replay f mul gens ss B = some C) : Good M i roots C := by
  induction ss generalizing B C with
  | nil =>
    have he : B=C := Option.some.inj hs
    exact he ▸ hB
  | cons s ss ih =>
    obtain ⟨B',h1,h2⟩ := Option.bind_eq_some_iff.mp hs
    apply ih B' C _ h2
    obtain ⟨_,hp,w,hw,hC⟩ := (step_exact f mul gens s B B').mp h1
    subst B'
    intro j z hz
    by_cases hj : j=s.target
    · subst j
      have hEq : substitute f w (gens s.generator).word = z := by
        simpa [write] using hz
      rw [← hEq]
      exact composed_represents M i f roots hr _ _ _ hp _ _ (hB _ _ hw)
        (generator_represents M i roots gens hg s.generator)
    · apply hB j z
      simpa [write,hj] using hz

theorem build_sound (gens : Fin m → Generator n k h) (ss : List (Step n m))
    (A : Fin n → Word k h) (ha : build i f mul id roots gens ss = some A) :
    ∀ a, Represents M i roots a (A a) := by
  obtain ⟨hh,_,hr,hg,B,hB,hA⟩ := (build_exact i f mul id roots gens ss A).mp ha
  have hI : Good M i roots (initial id : Bank n k h) := by
    intro j w hw
    by_cases hj : j=id
    · subst j
      have he : (literalJ : Word k h) = w := by simpa [initial] using hw
      rw [← he]
      exact original_represents M i f roots hh hr
    · simp [initial,hj] at hw
  exact fun a => replay_good M i f roots gens ss hr hg _ _ hI hB a (A a) (hA a)

theorem table_unique (H : Labels i f (List.finRange n) roots)
    (A B : Fin n → Word k h) (hA : ∀ a, Represents M i roots a (A a))
    (hB : ∀ a, Represents M i roots a (B a)) : A=B := by
  funext a
  apply label_words_ext i f (List.finRange n) roots H
  intro j
  change point i f (roots j) _ (read f (A a)) = point i f (roots j) _ (read f (B a))
  rw [point_read,point_read,hA a j,hB a j]

end Correctness

end PrimeFieldFactorization.ConductorClassActionTrace

namespace PrimeFieldFactorization.ConductorClassActionTrace

open Polynomial ExactMonic ConductorClassProjector
open ConductorCMOrder ConductorClassEquiv ConductorAdmissibleClass
open CyclotomicReferenceInput
open scoped NumberField

section Actual
variable {p r m : Nat} [Fact p.Prime] {P : Packet p} (H : Authentic r P)

/-- No full action or answer callback is included in this header. -/
structure Header (p : Nat) where
  a : Nat
  u : Nat
  h : Nat
  tail : Fin (h+1) → ZMod p

variable (S : Header p)

abbrev Native := ConductorAnchoredProjector.K P H
abbrev Actions := ConductorClassCharacter.Ix S.a → Word (Native H) S.h

def nativeTail : Word (Native H) S.h :=
  fun i => RiemannRoch.ExecutableWorking.const (S.tail i)

def payload (A : Actions H S) : ConductorAnchoredProjector.Input P :=
  ⟨S.a,S.u,S.h,S.tail,fun b j => (A b j).word⟩

def actualProduct (a : Nat) : ProductTable (ConductorClassCharacter.count a) :=
  let T := ConductorClassCharacter.table a
  fun b c => (T.get b).get c

variable {L : Type*} [Field L] [DecidableEq L]
variable (i : Native H →+* L) (roots : ConductorClassCharacter.Ix S.a → L)

def buildActions (gens : Fin m → Generator (ConductorClassCharacter.count S.a) (Native H) S.h)
    (ss : List (Step (ConductorClassCharacter.count S.a) m)) : Option (Actions H S) := do
  let j ← unitIndex S.a
  if hj : j < ConductorClassCharacter.count S.a then
    build i (nativeTail H S) (actualProduct S.a) ⟨j,hj⟩ roots gens ss
  else none

theorem buildActions_exact (gens : Fin m → Generator (ConductorClassCharacter.count S.a) (Native H) S.h)
    (ss : List (Step (ConductorClassCharacter.count S.a) m)) (A : Actions H S) :
    buildActions H S i roots gens ss = some A ↔
      ∃ (j : ConductorClassCharacter.Ix S.a), unitIndex S.a = some j.val ∧
        build i (nativeTail H S) (actualProduct S.a) j roots gens ss = some A := by
  unfold buildActions
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · exact ⟨⟨j,by assumption⟩,hj,h⟩
    · cases h
  · rintro ⟨j,hj,h⟩
    have hj' := j.isLt
    simp [hj,hj',h]

noncomputable def actualTableModel [Fact S.a.Prime] (ha : 3<S.a)
    (id : ConductorClassCharacter.Ix S.a) (h : unitIndex S.a = some id.val) :
    TableModel (actualProduct S.a) id (ClassGroup (𝓞 (RawCM S.a))) where
  index := Equiv.ofBijective (classAt ha) (classAt_bijective ha)
  unit := by
    obtain ⟨e,he,hE⟩ := unitIndex_sound ha
    have hId : e=id := Fin.ext (Option.some.inj (he.symm.trans h))
    exact hId ▸ hE
  product := by
    intro b c
    let eq := Equiv.ofBijective (classAt ha) (classAt_bijective ha)
    obtain ⟨j,hj,hJ⟩ := ConductorClassCharacter.table_sound ha b c
    change ((ConductorClassCharacter.table S.a).get b).get c = some (eq.symm (eq b * eq c))
    rw [hj]
    congr 1
    apply eq.injective
    rw [eq.apply_symm_apply]
    exact hJ

/-- All-class checked action for the existing caller, produced from
generator images alone in the same fixed cyclotomic/Hilbert model. -/
theorem buildActions_actionFlag [Fact S.a.Prime] (ha : 3<S.a)
    (gens : Fin m → Generator (ConductorClassCharacter.count S.a) (Native H) S.h)
    (ss : List (Step (ConductorClassCharacter.count S.a) m)) (A : Actions H S)
    (hb : buildActions H S i roots gens ss = some A) :
    ConductorAnchoredProjector.actionFlag H (payload H S A) i roots = true := by
  obtain ⟨j,hj,hs⟩ := (buildActions_exact H S i roots gens ss A).mp hb
  let M := actualTableModel S ha j hj
  have hw := build_sound M i (nativeTail H S) roots gens ss A hs
  apply (ConductorAnchoredProjector.actionFlag_exact H (payload H S A) i roots).mpr
  intro b g
  let t := M.index.symm (M.index g*M.index b)
  refine ⟨t,M.product g b,?_⟩
  have he : ConductorAnchoredProjector.actionWords H (payload H S A) b = A b := by
    funext l
    change (⟨(A b l).word⟩ : Native H) = A b l
    rfl
  change evalWord i (ConductorAnchoredProjector.actionWords H (payload H S A) b) (roots g) = roots t
  rw [he]
  exact hw b g

theorem buildActions_supplied [Fact S.a.Prime] (ha : 3<S.a)
    (gens : Fin m → Generator (ConductorClassCharacter.count S.a) (Native H) S.h)
    (ss : List (Step (ConductorClassCharacter.count S.a) m)) (A : Actions H S)
    (hb : buildActions H S i roots gens ss = some A)
    (hn : ConductorClassCharacter.count S.a=S.h+1) (hi : Function.Injective roots) :
    ConductorAnchoredProjector.Supplied H (payload H S A) i roots := by
  obtain ⟨j,_,hs⟩ := (buildActions_exact H S i roots gens ss A).mp hb
  obtain ⟨_,_,hroot,_,_⟩ := (build_exact i (nativeTail H S) (actualProduct S.a) j roots gens ss A).mp hs
  exact ⟨hn,hi,hroot,buildActions_actionFlag H S i roots ha gens ss A hb⟩

/-- Apply the exact existing bounded anchored controller to the
computed completed table. Its relative Frobenius gate and scalar
finish are unchanged. -/
def run (bound : Nat)
    (gens : Fin m → Generator (ConductorClassCharacter.count S.a) (Native H) S.h)
    (ss : List (Step (ConductorClassCharacter.count S.a) m)) :
    Option ((A : Actions H S) × ConductorAnchoredProjector.Output P H (payload H S A)) :=
  (buildActions H S i roots gens ss).bind fun A =>
    (ConductorAnchoredProjector.run H bound (payload H S A)).map (fun R => ⟨A,R⟩)

theorem run_exact (bound : Nat)
    (gens : Fin m → Generator (ConductorClassCharacter.count S.a) (Native H) S.h)
    (ss : List (Step (ConductorClassCharacter.count S.a) m))
    (A : Actions H S) (R : ConductorAnchoredProjector.Output P H (payload H S A)) :
    run H S i roots bound gens ss = some ⟨A,R⟩ ↔
      buildActions H S i roots gens ss = some A ∧
      ConductorAnchoredProjector.run H bound (payload H S A) = some R := by
  constructor
  · intro h
    obtain ⟨A',hA,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨R',hR,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    exact ⟨hA,hR⟩
  · rintro ⟨hA,hR⟩
    simp [run,hA,hR]

end Actual
end PrimeFieldFactorization.ConductorClassActionTrace
