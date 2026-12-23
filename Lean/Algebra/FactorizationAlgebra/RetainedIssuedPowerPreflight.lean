module

public import FactorizationAlgebra.RetainedIssuedPowerSplit
public import FactorizationAlgebra.RetainedPrimaryAnchoredDrive

/-! Inspect the actual reached owner words before mounting a norm
frame. A proper factor stops the traversal; otherwise the same
captured words feed the old mount and unchanged solver. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedPowerPreflight

/-- Distinguish an absent issue, the first power split, and a complete
vector of exactly the captured words. -/
inductive Survey (C S : Type) (a : ℕ) where
  | refused (i : Fin a)
  | split (i : Fin a) (captured : C) (factors : S)
  | ready (captured : Fin a → C)

/-- Left-to-right preflight. Neither refusal nor a proper factor
evaluates the suffix. This phase has no root port. -/
def survey {C S : Type} : {a : ℕ} →
    (Fin a → Option (C × Option S)) → Survey C S a
  | 0, _ => .ready (fun i => Fin.elim0 i)
  | _+1, f =>
    match f 0 with
    | none => .refused 0
    | some (c,some r) => .split 0 c r
    | some (c,none) =>
      match survey (fun i => f i.succ) with
      | .refused i => .refused i.succ
      | .split i x r => .split i.succ x r
      | .ready cs => .ready (Fin.cases c cs)

/-- Trace refers to the same slot functions and the first stopping
index; all earlier slots returned their captures without a split. -/
def Trace {C S : Type} {a : ℕ} (f : Fin a → Option (C × Option S)) : Survey C S a → Prop
  | .refused i => f i = none ∧ ∀ j, j < i → ∃ c, f j = some (c,none)
  | .split i c r => f i = some (c,some r) ∧ ∀ j, j < i → ∃ v, f j = some (v,none)
  | .ready cs => ∀ i, f i = some (cs i,none)

theorem survey_trace {C S : Type} {a : ℕ} (f : Fin a → Option (C × Option S)) :
    Trace f (survey f) := by
  induction a with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ a ih =>
    cases h : f 0 with
    | none =>
      rw [survey,h]
      exact ⟨h,fun j hj => False.elim (Nat.not_lt_zero j.val hj)⟩
    | some r =>
      obtain ⟨c,r⟩ := r
      cases r with
      | some r =>
        rw [survey,h]
        exact ⟨h,fun j hj => False.elim (Nat.not_lt_zero j.val hj)⟩
      | none =>
        have H := ih (fun i => f i.succ)
        cases hr : survey (fun i => f i.succ) with
        | refused i =>
          rw [hr] at H
          rw [survey,h,hr]
          refine ⟨H.1,fun j => Fin.cases (fun _ => ⟨c,h⟩) (fun k hk => ?_) j⟩
          exact H.2 k (Nat.lt_of_succ_lt_succ hk)
        | split i u r =>
          rw [hr] at H
          rw [survey,h,hr]
          refine ⟨H.1,fun j => Fin.cases (fun _ => ⟨c,h⟩) (fun k hk => ?_) j⟩
          exact H.2 k (Nat.lt_of_succ_lt_succ hk)
        | ready cs =>
          rw [hr] at H
          rw [survey,h,hr]
          intro j
          refine Fin.cases ?_ (fun k => ?_) j
          · simpa only [Fin.cases_zero] using h
          · simpa only [Fin.cases_succ] using H k

theorem survey_ready_iff {C S : Type} {a : ℕ} (f : Fin a → Option (C × Option S))
    (cs : Fin a → C) : survey f = .ready cs ↔ ∀ i, f i = some (cs i,none) := by
  have H := survey_trace f
  constructor
  · intro h
    rw [h] at H
    exact H
  · intro hp
    cases h : survey f with
    | refused i =>
      rw [h] at H
      have hh := H.1.symm.trans (hp i)
      cases hh
    | split i c r =>
      rw [h] at H
      have hh := (Prod.mk.inj (Option.some.inj (H.1.symm.trans (hp i)))).2
      cases hh
    | ready ws =>
      rw [h] at H
      congr
      funext i
      exact (Prod.mk.inj (Option.some.inj ((H i).symm.trans (hp i)))).1

open MountedOwnerTraverse (Captured traverse traverse_exact)
open PrimaryReachedOwner (Tower Old Next scalar)
open FinishedFieldHandoff (Finished mapWord)
open MountedOwnerLoop (Banks Chart)

abbrev Fresh (K : Type) (q : ℕ) := Captured K q × ℕ
abbrev NativePair (p w : ℕ) := DenseMaskRow (ZMod p) w × DenseMaskRow (ZMod p) w

section Inspect

variable {K : Type} [Field K] [DecidableEq K] {p q u v w : ℕ}
variable [Fact (Nat.Prime p)] [Algebra (ZMod p) K]

/-- Package the exact returned degree/r/target without another
handoff. -/
def capture (issued : Option (DenseOrbitAllGrades.Output K q u v × ℕ × DenseMaskRow K v)) :
    Option (Fresh K q) :=
  issued.map (fun x => (⟨u,v,x.1,x.2.2⟩,x.2.1))

/-- The selected mark and the norm are not inputs to this consumer.
The retained capture is the same one later passed to the mount. -/
def inspect (reader : PrimeFieldScalarReader (K := K) p) (f : DenseMaskRow K w) (cardK : ℕ)
    (issued : Option (DenseOrbitAllGrades.Output K q u v × ℕ × DenseMaskRow K v)) :
    Option (Fresh K q × Option (NativePair p w)) :=
  (capture issued).map (fun c => (c,IssuedPowerSplit.native reader f cardK q c.1.target))

@[simp] theorem inspect_some (reader : PrimeFieldScalarReader (K := K) p)
    (f : DenseMaskRow K w) (cardK : ℕ) (out : DenseOrbitAllGrades.Output K q u v)
    (r : ℕ) (target : DenseMaskRow K v) :
    inspect reader f cardK (some (out,r,target)) =
      some ((⟨u,v,out,target⟩,r),IssuedPowerSplit.native reader f cardK q target) := rfl

end Inspect

section Driver

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell s m : ℕ}
variable (T : Tower K₀ p n ell)
local notation "KK" => Next T
local notation "Q" => (n+1)
variable [DecidableEq (Next T)] [Fact (Nat.Prime p)] [Algebra (ZMod p) (Next T)]

/-- Original cover and authentic previously sealed bank, with one
unchanged reached issue. No mount, norm, or root port is called here. -/
noncomputable def slot (reader : PrimeFieldScalarReader (K := Next T) p)
    (f : DenseMaskRow KK s) (cardK : ℕ) (b : Σ u, Finished (Old T) Q u s) :
    Option (Fresh KK Q × Option (NativePair p s)) :=
  inspect reader f cardK (PrimaryReachedOwner.run T b.2)

noncomputable def guard (reader : PrimeFieldScalarReader (K := Next T) p)
    (f : DenseMaskRow KK s) (cardK : ℕ) (old : Banks (Old T) n s m) :
    Survey (Fresh KK Q) (NativePair p s) m :=
  survey (fun i => slot T reader f cardK (old i))

/-- Mount the exact retained tuple. Only its literal original branch
root port is used, just as in the old prepare-slot call. -/
noncomputable def mountSlot (c : Chart KK n s m) (b : Σ u, Finished (Old T) Q u s)
    (x : Fresh KK Q) : Option (PrimaryReachedDrive.Slot KK n s m) :=
  let _ : DecidableEq KK := Classical.decEq _
  (MountedReachedFrame.mountReached c.port (mapWord (scalar T) b.2.cover)
    (scalar T b.2.zeta) b.2.d c.alpha c.owner x.1.out x.2 x.1.target).map
      (fun input => (input,x.1))

omit [DecidableEq KK] [Fact (Nat.Prime p)] [Algebra (ZMod p) KK] in
theorem mountSlot_exact (c : Chart KK n s m) (b : Σ u, Finished (Old T) Q u s)
    (x : Fresh KK Q) (h : capture (PrimaryReachedOwner.run T b.2) = some x) :
    mountSlot T c b x = PrimaryReachedDrive.prepareSlot T c b := by
  cases hR : PrimaryReachedOwner.run T b.2 with
  | none => simp [hR,capture] at h
  | some r =>
    obtain ⟨out,r,target⟩ := r
    rw [hR,capture,Option.map_some] at h
    cases Option.some.inj h
    rw [PrimaryReachedDrive.prepareSlot,hR,Option.bind_some]
    rfl

abbrev SolverReply (c : Chart KK n s m) :=
  let _ : DecidableEq KK := Classical.decEq _
  Σ pre : Fin m → PrimaryReachedDrive.Slot KK n s m,
    MountedOwnerSeal.Reply KK n s m c.d c.F (fun i => (pre i).2)

/-- After the all-pass trace the existing solver is invoked at most
once. Its early, empty, continuation and terminal tags are untouched. -/
noncomputable def resume (c : Chart KK n s m) (old : Banks (Old T) n s m)
    (cs : Fin m → Fresh KK Q) (level cap : ℕ) : Option (SolverReply T c) :=
  let _ : DecidableEq KK := Classical.decEq _
  (traverse (fun i => mountSlot T c (old i) (cs i))).bind fun pre =>
    (MountedOwnerSeal.run c.F c.order c.cover c.zeta c.d level cap c.owner
      (fun i => (pre i).1) c.start (fun i => (pre i).2)).map (Sigma.mk pre)

theorem resume_eq_driveAt (reader : PrimeFieldScalarReader (K := Next T) p)
    (c : Chart KK n s m) (cardK : ℕ) (old : Banks (Old T) n s m)
    (cs : Fin m → Fresh KK Q) (h : guard T reader c.cover cardK old = .ready cs) (level cap : ℕ) :
    resume T c old cs level cap = PrimaryReachedDrive.driveAt T c old level cap := by
  have hSlot := (survey_ready_iff (fun i => slot T reader c.cover cardK (old i)) cs).mp h
  have hExact (i : Fin m) : mountSlot T c (old i) (cs i) = PrimaryReachedDrive.prepareSlot T c (old i) := by
    apply mountSlot_exact
    have H := congrArg (Option.map Prod.fst) (hSlot i)
    unfold slot inspect at H
    rw [Option.map_map,Option.map_some] at H
    change (capture (PrimaryReachedOwner.run T (old i).2)).map id = some (cs i) at H
    cases hh : capture (PrimaryReachedOwner.run T (old i).2) <;> simp [hh] at H ⊢
    exact H
  unfold resume PrimaryReachedDrive.driveAt PrimaryReachedDrive.prepare
  rw [funext hExact]

/-- Keep the new stop distinct from an old refusal or solver reply. -/
abbrev Driven (c : Chart KK n s m) :=
  (Fin m ⊕ (Fin m × Fresh KK Q × NativePair p s)) ⊕
    ((Fin m → Fresh KK Q) × Option (SolverReply T c))

noncomputable def drive (reader : PrimeFieldScalarReader (K := Next T) p)
    (c : Chart KK n s m) (cardK : ℕ) (old : Banks (Old T) n s m) (level cap : ℕ) : Driven T (p := p) c :=
  match guard T reader c.cover cardK old with
  | .refused i => .inl (.inl i)
  | .split i x r => .inl (.inr (i,x,r))
  | .ready cs => .inr (cs,resume T c old cs level cap)

theorem drive_ready (reader : PrimeFieldScalarReader (K := Next T) p)
    (c : Chart KK n s m) (cardK : ℕ) (old : Banks (Old T) n s m) (level cap : ℕ)
    (cs : Fin m → Fresh KK Q) (h : guard T reader c.cover cardK old = .ready cs) :
    drive T reader c cardK old level cap =
      .inr (cs,PrimaryReachedDrive.driveAt T c old level cap) := by
  rw [drive,h]
  change Sum.inr (cs,resume T c old cs level cap) = _
  rw [resume_eq_driveAt T reader c cardK old cs h]

end Driver

section Anchored

open PrimaryAnchoredDrive (Anchored)
open PrimaryReachedDrive (Issued)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell d s m : ℕ} [Fact (Nat.Prime p)]
variable (T : Tower K₀ p n ell)
local notation "KK" => Next T
local notation "KO" => Old T
local notation "Q" => (n+1)
local notation "φ" => denseCertificatePolynomial
variable [DecidableEq (Next T)] [Fintype (Next T)] [CharP (Next T) p] [Algebra (ZMod p) (Next T)]
variable {F : (Next T)[X]}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)

set_option maxHeartbeats 650000 in
/-- The sealed-bank anchor identifies the actual cover and owner.
The observed issuance is the same one passed to the preflight,
with neither a new mark read nor any supplied norm. -/
theorem anchored_slot_issued (reader : PrimeFieldScalarReader (K := Next T) p)
    (f : DenseMaskRow (Old T) s) (hf : φ (mapWord (scalar T) f) = F)
    (h : (ZMod p)[X]) (hF : F = h.map (algebraMap (ZMod p) KK))
    (hm : h.Monic) (hsp : h.Splits) (hsep : h.Separable) (hd : 1 < h.natDegree)
    (ζ : KO) (tp : Fin m → KO) (hprod : F = ∏ j, (X-C (scalar T (tp j))))
    (old : Banks KO n s m) (hOld : Anchored f ζ d tp old)
    (i : Fin m) (W : SplitCoverDivisor F Q)
    (I : Issued T D hs hq (old i).2 W (fun j => scalar T (tp j))) :
    let x := ((⟨(old i).1,_,I.out,I.target⟩ : Captured KK Q),(old i).2.r)
    let r := IssuedPowerSplit.native reader (mapWord (scalar T) f) (Fintype.card KK) Q I.target
    slot T reader (mapWord (scalar T) f) (Fintype.card KK) (old i) = some (x,r) ∧
      (r = none ↔ ∀ j, scalar T (tp j) ≠ scalar T (tp i) →
        ∃ z : KK, z^Q = (φ I.target).eval (scalar T (tp j))) ∧
      ∀ g c, r = some (g,c) → ProperSplit h (φ g) (φ c) := by
  have hc : mapWord (scalar T) (old i).2.cover = mapWord (scalar T) f := by rw [(hOld i).1]
  have hf' : φ (mapWord (scalar T) (old i).2.cover) = F := hc ▸ hf
  have ht : scalar T (old i).2.selected = scalar T (tp i) :=
    congrArg (scalar T) (hOld i).2.2.2
  have hRoot : F.IsRoot (scalar T (old i).2.selected) :=
    ht.symm ▸ cubicBranch_originalRoot _ hprod i
  have H := IssuedPowerSplit.issued_native_exact T D hs hq reader (old i).2 hf'
    h hF hm hsp hsep hd W (fun j => scalar T (tp j)) hprod hRoot I
  dsimp only at H ⊢
  rw [hc,ht] at H
  refine ⟨?_,H.1,fun g c hgc => (H.2 g c hgc).1⟩
  rw [slot,I.issued,inspect_some]

/-- On an authentically issued local-power stop, no norm return is
needed. The old solver and the remaining owners are not entered. -/
theorem anchored_power_stop (reader : PrimeFieldScalarReader (K := Next T) p)
    (f : DenseMaskRow (Old T) s) (hf : φ (mapWord (scalar T) f) = F)
    (h : (ZMod p)[X]) (hF : F = h.map (algebraMap (ZMod p) KK))
    (hm : h.Monic) (hsp : h.Splits) (hsep : h.Separable) (hd : 1 < h.natDegree)
    (ζ : KO) (tp : Fin m → KO) (hprod : F = ∏ j, (X-C (scalar T (tp j))))
    (old : Banks KO n s m) (hOld : Anchored f ζ d tp old)
    (start : Fin m) (port : RetainedScalarRootPort KK Q) (level cap : ℕ)
    (i : Fin m) (cs : Fresh KK Q) (g c : DenseMaskRow (ZMod p) s)
    (hStop : guard T reader (mapWord (scalar T) f) (Fintype.card KK) old = .split i cs (g,c))
    (W : SplitCoverDivisor F Q)
    (I : Issued T D hs hq (old i).2 W (fun j => scalar T (tp j))) :
    drive T reader (PrimaryReachedDrive.ctx T D (mapWord (scalar T) f)
        (fun j => scalar T (tp j)) start port) (Fintype.card KK) old level cap =
      .inl (.inr (i,cs,g,c)) ∧ ProperSplit h (φ g) (φ c) := by
  have H := survey_trace (fun j => slot T reader (mapWord (scalar T) f) (Fintype.card KK) (old j))
  change Trace _ (guard T reader (mapWord (scalar T) f) (Fintype.card KK) old) at H
  rw [hStop] at H
  have hh := anchored_slot_issued T D hs hq reader f hf h hF hm hsp hsep hd ζ tp hprod old hOld i W I
  have hPair := Prod.mk.inj (Option.some.inj (hh.1.symm.trans H.1))
  refine ⟨?_,hh.2.2 g c hPair.2⟩
  have hc : (PrimaryReachedDrive.ctx T D (mapWord (scalar T) f)
      (fun j => scalar T (tp j)) start port).cover = mapWord (scalar T) f := rfl
  rw [drive,hc,hStop]

end Anchored
end PrimeFieldFactorization.RiemannRoch.IssuedPowerPreflight
