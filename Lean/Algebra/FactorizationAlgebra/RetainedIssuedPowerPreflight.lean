module

public import FactorizationAlgebra.RetainedIssuedPowerSplit
public import FactorizationAlgebra.RetainedPrimaryAnchoredDrive
public import FactorizationAlgebra.RetainedElementaryNormDescent
public import FactorizationAlgebra.RetainedSealedOrbitRead
public import FactorizationAlgebra.RetainedGrowthGeometry
public import FactorizationAlgebra.RetainedPrimaryFirstOwners
public import FactorizationAlgebra.RetainedPrimaryReachedNative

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

private theorem drive_of_guard_split (reader : PrimeFieldScalarReader (K := Next T) p)
    (c : Chart KK n s m) (cardK : ℕ) (old : Banks (Old T) n s m) (level cap : ℕ)
    (i : Fin m) (cs : Fresh KK Q) (pair : NativePair p s)
    (h : guard T reader c.cover cardK old = .split i cs pair) :
    drive T reader c cardK old level cap = .inl (.inr (i,cs,pair)) := by
  rw [drive,h]

end Driver

section Anchored

noncomputable section

set_option maxHeartbeats 1600000

open PrimaryAnchoredDrive (Anchored owners)
open PrimaryReachedDrive (Issued)
open PrimaryWindowChart (Coeff chart source tower nativeWord nativeWord_exact nativeWord_step)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell d s m : ℕ}
variable [Fact (Nat.Prime p)] [Fact (Nat.Prime (n+1))] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
local notation "T" => tower A ell
local notation "KK" => Next T
local notation "KO" => Old T
local notation "Q" => (n+1)
local notation "φ" => denseCertificatePolynomial
local notation "F" => source A (ell+1)
local notation "D" => chart A (ell+1)
local notation "hs" => PrimaryWindowChart.separable A (ell+1)
local notation "hq" => PrimaryWindowChart.tame A (ell+1)

variable [Fintype (Next (tower A ell))] [CharP (Next (tower A ell)) p]
local instance nativePreflightDecEq : DecidableEq KK := Classical.decEq _
local notation "cI" => PrimaryWindowChart.coverFact A (ell+1)
local notation "cD" => PrimaryWindowChart.coverFiniteDim A (ell+1)
local notation "cG" => PrimaryWindowChart.coverGalois A (ell+1)

variable (f : DenseMaskRow (ZMod p) s) (hf : φ f = A.original.source)
variable (tp : Fin m → K₀)
variable (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
local notation "word" => nativeWord A (ell+1) f
local notation "labels" => owners A (ell+1) tp
local notation "poly" => A.original.source
local notation "incl" => algebraMap (ZMod p) KK

variable (old : Banks (Coeff A ell) n s m)
variable (hOld : Anchored (K := Coeff A ell) (nativeWord A ell f) (chart A ell).zeta d
  (owners A ell tp) old)
variable (i : Fin m) (W : SplitCoverDivisor (source A (ell+1)) (n+1))
variable (I : @Issued K₀ _ _ p n ell (tower A ell) s m (source A (ell+1)) d
  (PrimaryWindowChart.coverFact A (ell+1)) (PrimaryWindowChart.coverFiniteDim A (ell+1))
  (PrimaryWindowChart.coverGalois A (ell+1)) (chart A (ell+1))
  (PrimaryWindowChart.separable A (ell+1)) (PrimaryWindowChart.tame A (ell+1))
  (old i).1 (old i).2 W (owners A (ell+1) tp))

local notation "literalTarget" =>
  @Issued.target K₀ _ _ p n ell T s m F d cI cD cG D hs hq
    (Sigma.fst (old i)) (Sigma.snd (old i)) W labels I
local notation "literalOut" =>
  @Issued.out K₀ _ _ p n ell T s m F d cI cD cG D hs hq
    (Sigma.fst (old i)) (Sigma.snd (old i)) W labels I

include hf hprod hOld in
/-- The sealed-bank anchor and the native input give the one original
cover and owner on both sides of the actual scheduled map. No separately
lifted cover, mapped polynomial, or normalized target is needed. -/
theorem anchored_slot_issued (reader : PrimeFieldScalarReader (K := KK) p) :
    let x := ((⟨(old i).1,_,literalOut,literalTarget⟩ : Captured KK Q),(old i).2.r)
    let r := IssuedPowerSplit.native reader word (Fintype.card KK) Q literalTarget
    slot T reader word (Fintype.card KK) (old i) = some (x,r) ∧
      (r = none ↔ ∀ j, labels j ≠ labels i → ∃ z : KK, z^Q = (φ literalTarget).eval (labels j)) ∧
      ∀ g c, r = some (g,c) → ProperSplit poly (φ g) (φ c) ∧
        ∀ x : ZMod p, (poly).IsRoot x →
          ((φ g).IsRoot x ↔ incl x = labels i ∨ ∃ z : KK, z^Q = (φ literalTarget).eval (incl x)) ∧
          ((φ c).IsRoot x ↔ incl x ≠ labels i ∧ ¬ ∃ z : KK, z^Q = (φ literalTarget).eval (incl x)) := by
  have hc : mapWord (scalar T) (old i).2.cover = word :=
    (congrArg (mapWord (scalar T)) (hOld i).1).trans (nativeWord_step A ell f)
  have hf' : φ (mapWord (scalar T) (old i).2.cover) = F := hc ▸ nativeWord_exact A (ell+1) f hf
  have hLabels : F = ∏ j, (X-C (labels j)) := PrimaryWindowChart.labels A (ell+1) tp hprod
  have ht : scalar T (old i).2.selected = labels i :=
    (congrArg (scalar T) (hOld i).2.2.2).trans (PrimaryReachedOwner.scalar_base T (tp i))
  have hRoot : (F).IsRoot (scalar T (old i).2.selected) :=
    ht.symm ▸ cubicBranch_originalRoot _ hLabels i
  have hd : 1 < (poly).natDegree := by
    rw [A.original.degree]
    exact lt_of_lt_of_le (Fact.out : Nat.Prime Q).one_lt
      (Nat.le_mul_of_pos_right _ A.original.degree_pos)
  have H := @IssuedPowerSplit.issued_native_exact K₀ _ _ p n ell _ T _ _ _ _ F d (old i).1 s m
    cI cD cG D hs hq reader (old i).2 hf'
    poly rfl A.original.monic A.original.splits A.original.separable hd W labels hLabels hRoot I
  dsimp only at H ⊢
  rw [hc,ht] at H
  refine ⟨?_,H.1,H.2⟩
  have hIssue := @Issued.issued K₀ _ _ p n ell T s m F d cI cD cG D hs hq
    (old i).1 (old i).2 W labels I
  change inspect reader word (Fintype.card KK) (PrimaryReachedOwner.run T (old i).2) = _
  rw [hIssue]
  rfl

include hf hprod hOld in
/-- The real early stop keeps the original unpadded chart used by
the prepared driver. Its factors and their root labels are those of
the same physical target; the old solver and remaining owners are not
entered. No norm or different captured tuple is supplied. -/
theorem anchored_power_stop (reader : PrimeFieldScalarReader (K := KK) p)
    (start : Fin m) (port : RetainedScalarRootPort KK Q) (level cap : ℕ)
    (cs : Fresh KK Q) (g c : DenseMaskRow (ZMod p) s)
    (hStop : guard T reader word (Fintype.card KK) old = .split i cs (g,c)) :
    drive T reader (PrimaryAnchoredDrive.ctx A ell f tp start port) (Fintype.card KK) old level cap =
      .inl (.inr (i,cs,g,c)) ∧ ProperSplit poly (φ g) (φ c) ∧
      ∀ x : ZMod p, (poly).IsRoot x →
        ((φ g).IsRoot x ↔ incl x = labels i ∨ ∃ z : KK, z^Q = (φ literalTarget).eval (incl x)) ∧
        ((φ c).IsRoot x ↔ incl x ≠ labels i ∧ ¬ ∃ z : KK, z^Q = (φ literalTarget).eval (incl x)) := by
  have H := survey_trace (fun j => slot T reader word (Fintype.card KK) (old j))
  change Trace _ (guard T reader word (Fintype.card KK) old) at H
  rw [hStop] at H
  have hh := anchored_slot_issued A f hf tp hprod old hOld i W I reader
  have hPair := Prod.mk.inj (Option.some.inj (hh.1.symm.trans H.1))
  refine ⟨?_,hh.2.2 g c hPair.2⟩
  exact drive_of_guard_split T reader (PrimaryAnchoredDrive.ctx A ell f tp start port)
    (Fintype.card KK) old level cap i cs (g,c) hStop

/-- The completed native continuation retains the observation of
its actual mounted inputs and reply, in the original root order. -/
def AnchoredObservedOn (start : Fin m) (port : RetainedScalarRootPort KK Q)
    (level cap : ℕ) (Wi : Fin m → SplitCoverDivisor F Q) (r : SolverReply T (PrimaryAnchoredDrive.ctx A ell f tp start port)) : Prop :=
  let e := MountedFirstIssued.rootEquiv (D).monic hs labels (PrimaryWindowChart.labels A (ell+1) tp hprod)
  ∃ (rows : ∀ t : ↥(F).roots.toFinset, @PostFirstNormRows KK _ F n d cI cD cG D hs (Fin m) labels (Wi (e t))),
    @MountedOwnerSeal.Observed KK _ _ F n s m m d cI cD cG D hs hq
      labels (Fact.out : Nat.Prime Q) _ rows (Fact.out : Nat.Prime Q).one_lt word labels start
      (fun j => (r.1 j).1) e (fun j => (r.1 j).2) level cap r.2

/-- Compatibility projection when the caller does not need the
dividend vector separately. -/
def AnchoredObserved (start : Fin m) (port : RetainedScalarRootPort KK Q)
    (level cap : ℕ) (r : SolverReply T (PrimaryAnchoredDrive.ctx A ell f tp start port)) : Prop :=
  ∃ Wi, AnchoredObservedOn A f tp hprod start port level cap Wi r

omit [Fintype KK] [CharP KK p] in
/-- The actual ready observation cannot report an empty solver. One
original root, the initial owner's label, already has a bounded selected
row from the N0 promise in that exact mounted observation. -/
theorem anchored_observed_not_empty (start : Fin m) (port : RetainedScalarRootPort KK Q)
    (level cap : ℕ) (Wi : Fin m → SplitCoverDivisor F Q)
    (r : SolverReply T (PrimaryAnchoredDrive.ctx A ell f tp start port))
    (obs : AnchoredObservedOn A f tp hprod start port level cap Wi r)
    (checks : ℕ) : r.2 ≠ .empty checks := by
  let _ := cI
  let _ := cD
  let _ := cG
  intro hEmpty
  obtain ⟨rows,old,_,H⟩ := obs
  cases old with
  | widthSplit | rank | homogenizer => cases H.1.symm.trans hEmpty
  | continued _ _ _ _ =>
    obtain ⟨_,hr,_⟩ := H
    split at hr <;> cases hr.symm.trans hEmpty
  | empty _ =>
    have hLabels := PrimaryWindowChart.labels A (ell+1) tp hprod
    have hi : Function.Injective labels := Polynomial.separable_prod_X_sub_C_iff.mp (hLabels ▸ hs)
    let e := MountedFirstIssued.rootEquiv (D).monic hs labels hLabels
    let j := e.symm start
    obtain ⟨_,_,_,_,hSelect,_⟩ := runPostFirstNormStep_exact D hs hq labels
      (Fact.out : Nat.Prime Q) (T).odd (PrimaryWindowChart.splits A (ell+1)) hLabels hi j (rows j)
    obtain ⟨u,y,hRun,_⟩ := hSelect
    change postFirstBoundedSelected D hs labels (Fact.out : Nat.Prime Q) (rows j) = some (u,y) at hRun
    cases hRun.symm.trans (H.2 j)

omit [Fintype KK] in
/-- The actual observed early width/rank/homogenizer payload gives
native factors and their exact original root predicates. No second solve
or separately supplied split certificate is used. -/
theorem anchored_observed_early (start : Fin m) (port : RetainedScalarRootPort KK Q)
    (level cap : ℕ) (Wi : Fin m → SplitCoverDivisor F Q)
    (r : SolverReply T (PrimaryAnchoredDrive.ctx A ell f tp start port))
    (obs : AnchoredObservedOn A f tp hprod start port level cap Wi r)
    (reader : PrimeFieldScalarReader (K := KK) p) {w g b : KK[X]}
    (he : PrimaryReachedNative.earlyWords r.2 = some (w,g,b)) :
    ∃ c : (ZMod p)[X], PrimaryReachedNative.readEarly p reader r.2 = some (c,poly /ₘ c) ∧
      ProperSplit poly c (poly /ₘ c) ∧
      ∀ x : ZMod p, (poly).eval x = 0 →
        (c.eval x = 0 ↔ w.eval (incl x) = 0) ∧
        ((poly /ₘ c).eval x = 0 ↔ w.eval (incl x) ≠ 0) := by
  let _ := cI
  let _ := cD
  let _ := cG
  obtain ⟨rows,H⟩ := obs
  have H' := PrimaryReachedNative.observed_words D hs hq labels (Fact.out : Nat.Prime Q) rows
    (Fact.out : Nat.Prime Q).one_lt word labels start (fun j => (r.1 j).1) _
    (fun j => (r.1 j).2) level cap r.2 H he
  exact PrimaryReachedNative.readEarly_of_words p reader poly A.original.monic A.original.splits
    rfl r.2 he H'

include hf hprod hOld in
/-- The actual ready branch reuses exactly its captured words. If their
issued geometry is available, the no-split tests provide the norms
required by the existing mount and solver. No new solve is performed. -/
theorem anchored_power_ready (reader : PrimeFieldScalarReader (K := KK) p)
    (start : Fin m) (port : RetainedScalarRootPort KK Q) (level cap : ℕ)
    (cs : Fin m → Fresh KK Q)
    (hReady : guard T reader word (Fintype.card KK) old = .ready cs)
    (Wi : Fin m → SplitCoverDivisor F Q)
    (Is : ∀ j, @Issued K₀ _ _ p n ell T s m F d cI cD cG D hs hq
      (old j).1 (old j).2 (Wi j) labels) :
    let c := PrimaryAnchoredDrive.ctx A ell f tp start port
    ∃ r : SolverReply T c,
      drive T reader c (Fintype.card KK) old level cap = .inr (cs,some r) ∧
      (∀ j, (r.1 j).2 = (cs j).1) ∧ AnchoredObservedOn A f tp hprod start port level cap Wi r := by
  let c := PrimaryAnchoredDrive.ctx A ell f tp start port
  have hSlot := (survey_ready_iff (fun j => slot T reader word (Fintype.card KK) (old j)) cs).mp hReady
  have hLabels := PrimaryWindowChart.labels A (ell+1) tp hprod
  have hCover (j) : φ (mapWord (scalar T) (old j).2.cover) = F :=
    ((congrArg (mapWord (scalar T)) (hOld j).1).trans (nativeWord_step A ell f)) ▸
      nativeWord_exact A (ell+1) f hf
  have hMark (j) : scalar T (old j).2.selected = labels j :=
    (congrArg (scalar T) (hOld j).2.2.2).trans (PrimaryReachedOwner.scalar_base T (tp j))
  have hIssued (j) := anchored_slot_issued A f hf tp hprod old hOld j (Wi j) (Is j) reader
  have hPair (j) := Prod.mk.inj (Option.some.inj ((hIssued j).1.symm.trans (hSlot j)))
  have hReturned (j) := @ElementaryNormDescent.returned_of_all_pass n K₀ _ _ p ell T _
    F d (old j).1 s m cI cD cG D hs hq
    (old j).2 (hCover j) ((hMark j).symm ▸ cubicBranch_originalRoot _ hLabels j)
    (Wi j) labels hLabels (Is j) (by
      rw [hMark j]
      exact (hIssued j).2.1.mp (hPair j).2)
  choose R hSame using hReturned
  obtain ⟨pre,rows,reply,_,hCapt,_,hDrive,hObs⟩ :=
    PrimaryAnchoredDrive.drive_of_anchored A ell f tp start port hf hprod old hOld level cap Wi R
  change ∃ r : SolverReply T c,
    drive T reader c (Fintype.card KK) old level cap = .inr (cs,some r) ∧
    (∀ j, (r.1 j).2 = (cs j).1) ∧ AnchoredObservedOn A f tp hprod start port level cap Wi r
  refine ⟨⟨pre,reply⟩,?_,?_,rows,hObs⟩
  · rw [drive_ready T reader c (Fintype.card KK) old level cap cs hReady, hDrive]
  · intro j
    rw [hCapt j, hSame j]
    exact congrArg Prod.fst (hPair j).1

end
end Anchored
section ScheduledPlateau

noncomputable section

open PrimaryAnchoredDrive (owners Anchored)
open PrimaryWindowChart (Coeff chart source tower nativeWord)
open PrimaryReachedOwner (Next scalar scalar_base)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n d s m ell : ℕ}
variable [Fact (Nat.Prime p)] [Fact (Nat.Prime (n+1))] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
local notation "T" => tower A ell
local notation "Q" => (n+1)
local notation "KO" => Old T
local notation "J" => Next T
local notation "F" => source A (ell+1)
local notation "G" => source A ell
local notation "D" => chart A (ell+1)
local notation "φ" => denseCertificatePolynomial

variable [Fintype (Next (tower A ell))] [CharP (Next (tower A ell)) p]
local instance scheduledPlateauDecEq : DecidableEq J := Classical.decEq _

local instance scheduledPlateauOldEq : DecidableEq KO := Classical.decEq _

/-- The existing sealed dividend vector, with only the literal
equal-depth dependent cast. -/
def plateauVector
    (he : PrimaryCoefficientHandoff.depth p Q (ell+1) = PrimaryCoefficientHandoff.depth p Q ell)
    (W : Fin m → SplitCoverDivisor G Q) (j : Fin m) : SplitCoverDivisor F Q :=
  @PrimaryPlateauHistory.retainedDividend K₀ _ _ p n ell T G F
    (PrimaryWindowChart.coverFact A (ell+1)) (PrimaryWindowChart.coverFiniteDim A (ell+1))
    (PrimaryWindowChart.coverGalois A (ell+1)) he (PrimaryWindowChart.source_step A ell) (W j)

/-- Joined continuation of the actual guard, independently of how the
next chart supplies the literal issued banks. -/
private theorem anchored_after_issued
    (f : DenseMaskRow (ZMod p) s) (hf : φ f = A.original.source)
    (tp : Fin m → K₀)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (start : Fin m) (nextPort : RetainedScalarRootPort J Q) (old : Banks KO n s m)
    (hA : Anchored (nativeWord A ell f) (chart A ell).zeta d (owners A ell tp) old)
    (V : Fin m → SplitCoverDivisor F Q)
    (Is : ∀ j, @PrimaryReachedDrive.Issued K₀ _ _ p n ell T s m F d
      (PrimaryWindowChart.coverFact A (ell+1)) (PrimaryWindowChart.coverFiniteDim A (ell+1))
      (PrimaryWindowChart.coverGalois A (ell+1)) D (PrimaryWindowChart.separable A (ell+1))
      (PrimaryWindowChart.tame A (ell+1)) (old j).1 (old j).2 (V j) (owners A (ell+1) tp))
    (reader : PrimeFieldScalarReader (K := J) p) (level cap : ℕ) :
    let c := PrimaryAnchoredDrive.ctx A ell f tp start nextPort
    let a := drive T reader c (Fintype.card J) old level cap
    (∃ (i : Fin m) (x : Fresh J Q) (g h : DenseMaskRow (ZMod p) s), a = .inl (.inr (i,x,g,h)) ∧
      ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh J Q) (r : SolverReply T c),
      a = .inr (cs,some r) ∧ PrimaryReachedDrive.driveAt T c old level cap = some r ∧
      (∀ j, (r.1 j).2 = (cs j).1) ∧ AnchoredObservedOn A f tp hprod start nextPort level cap V r) := by
  let c := PrimaryAnchoredDrive.ctx A ell f tp start nextPort
  dsimp only
  cases hg : guard T reader (nativeWord A (ell+1) f) (Fintype.card J) old with
  | refused j =>
    have H := survey_trace (fun i => slot T reader (nativeWord A (ell+1) f) (Fintype.card J) (old i))
    change Trace _ (guard T reader (nativeWord A (ell+1) f) (Fintype.card J) old) at H
    rw [hg] at H
    have impossible := H.1.symm.trans
      (anchored_slot_issued A f hf tp hprod old hA j (V j) (Is j) reader).1
    cases impossible
  | split j x pair =>
    obtain ⟨g,h⟩ := pair
    have H := anchored_power_stop A f hf tp hprod old hA j (V j) (Is j) reader
      start nextPort level cap x g h hg
    exact .inl ⟨j,x,g,h,H.1,H.2.1⟩
  | ready cs =>
    obtain ⟨r,hr,hc,hObs⟩ := anchored_power_ready A f hf tp hprod old hA reader
      start nextPort level cap cs hg V Is
    have H := drive_ready T reader c (Fintype.card J) old level cap cs hg
    exact .inr ⟨cs,r,hr,(Prod.mk.inj (Sum.inr.inj (H.symm.trans hr))).2,hc,hObs⟩

set_option maxHeartbeats 2600000 in
/-- At any scheduled equal-depth transition the exact retained seals
supply all issued geometry. The native guard either finds an original
proper split or sends its same captures to the existing solver. -/
theorem anchored_plateau_after_seal
    (he : PrimaryCoefficientHandoff.depth p Q (ell+1) = PrimaryCoefficientHandoff.depth p Q ell)
    (f : DenseMaskRow (ZMod p) s) (hf : φ f = A.original.source)
    (tp : Fin m → K₀)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (start : Fin m) (nextPort : RetainedScalarRootPort J Q) (old : Banks KO n s m)
    (hA : Anchored (nativeWord A ell f) (chart A ell).zeta d (owners A ell tp) old)
    (W : Fin m → SplitCoverDivisor G Q)
    (hBanks : let _ := PrimaryWindowChart.coverFact A ell
      let _ := PrimaryWindowChart.coverFiniteDim A ell
      let _ := PrimaryWindowChart.coverGalois A ell
      ∀ j, MountedOwnerSeal.RoundedBank (chart A ell) (PrimaryWindowChart.separable A ell)
        (PrimaryWindowChart.tame A ell) (MountedOwnerSeal.aggregatePacket (old j).2) (W j) ∧
        MountedFirstIssued.Readback (chart A ell) (PrimaryWindowChart.separable A ell) (old j).2 (W j))
    (reader : PrimeFieldScalarReader (K := J) p) (level cap : ℕ) :
    let c := PrimaryAnchoredDrive.ctx A ell f tp start nextPort
    let a := drive T reader c (Fintype.card J) old level cap
    (∃ (i : Fin m) (x : Fresh J Q) (g h : DenseMaskRow (ZMod p) s), a = .inl (.inr (i,x,g,h)) ∧
      ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh J Q) (r : SolverReply T c),
      a = .inr (cs,some r) ∧ PrimaryReachedDrive.driveAt T c old level cap = some r ∧
      (∀ j, (r.1 j).2 = (cs j).1) ∧ AnchoredObservedOn A f tp hprod start nextPort level cap (plateauVector A he W) r) := by
  let c := PrimaryAnchoredDrive.ctx A ell f tp start nextPort
  let hMap := PrimaryWindowChart.source_step A ell
  let own := owners A (ell+1) tp
  let iI := PrimaryWindowChart.coverFact A ell
  let _ := PrimaryWindowChart.coverFiniteDim A ell
  let iG := PrimaryWindowChart.coverGalois A ell
  let cI := PrimaryWindowChart.coverFact A (ell+1)
  let cD := PrimaryWindowChart.coverFiniteDim A (ell+1)
  let cG := PrimaryWindowChart.coverGalois A (ell+1)
  let ds := PrimaryWindowChart.separable A (ell+1)
  let dq := PrimaryWindowChart.tame A (ell+1)
  let V := plateauVector A he W
  have each (j : Fin m) : Nonempty (@PrimaryReachedDrive.Issued K₀ _ _ p n ell T s m F d
      cI cD cG D ds dq (old j).1 (old j).2 (V j) own) := by
    obtain ⟨hBank,hRead⟩ := hBanks j
    have hSel := (hA j).2.2.2
    have ht : (F).IsRoot (scalar T (old j).2.selected) := by
      change (old j).2.selected = algebraMap K₀ (Old T) (tp j) at hSel
      have h := (congrArg (scalar T) hSel).trans (scalar_base T (tp j))
      exact h.symm ▸ cubicBranch_originalRoot _ (PrimaryWindowChart.labels A (ell+1) tp hprod) j
    obtain ⟨I,_,_,_⟩ := @SealedOrbitRead.issue_from_built K₀ _ _ p n ell T G F d (old j).1 s m
      iI iG cI cD cG (chart A ell) D (PrimaryWindowChart.separable A ell) ds
      (PrimaryWindowChart.tame A ell) dq he hMap (PrimaryWindowChart.deck_step A ell)
      (old j).2 (W j) hBank hRead.orders hRead.cover hRead.deck hRead.degree hRead.pivot
      (PrimaryWindowChart.splits A (ell+1)) ht own
    exact ⟨I⟩
  exact anchored_after_issued A f hf tp hprod start nextPort old hA V
    (fun j => Classical.choice (each j)) reader level cap

set_option maxHeartbeats 2600000 in
/-- Keep the same issued vector on readiness together with its indexed
aggregate history transport. The proof does not run the guard again. -/
theorem anchored_after_uniform_seal_with_live
    (f : DenseMaskRow (ZMod p) s) (hf : φ f = A.original.source)
    (tp : Fin m → K₀)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (start : Fin m) (nextPort : RetainedScalarRootPort J Q) (old : Banks KO n s m)
    (hA : Anchored (nativeWord A ell f) (chart A ell).zeta d (owners A ell tp) old)
    (W : Fin m → SplitCoverDivisor G Q)
    (hBanks : let _ := PrimaryWindowChart.coverFact A ell
      let _ := PrimaryWindowChart.coverFiniteDim A ell
      let _ := PrimaryWindowChart.coverGalois A ell
      ∀ j, MountedOwnerSeal.RoundedBank (chart A ell) (PrimaryWindowChart.separable A ell)
        (PrimaryWindowChart.tame A ell) (MountedOwnerSeal.aggregatePacket (old j).2) (W j) ∧
        MountedFirstIssued.Readback (chart A ell) (PrimaryWindowChart.separable A ell) (old j).2 (W j))
    (reader : PrimeFieldScalarReader (K := J) p) (level cap k : ℕ) :
    ∃ V : Fin m → SplitCoverDivisor F Q,
    let c := PrimaryAnchoredDrive.ctx A ell f tp start nextPort
    let a := drive T reader c (Fintype.card J) old level cap
    (∃ (i : Fin m) (x : Fresh J Q) (g h : DenseMaskRow (ZMod p) s), a = .inl (.inr (i,x,g,h)) ∧
      ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh J Q) (r : SolverReply T c),
      a = .inr (cs,some r) ∧ PrimaryReachedDrive.driveAt T c old level cap = some r ∧
      (∀ j, (r.1 j).2 = (cs j).1) ∧ AnchoredObservedOn A f tp hprod start nextPort level cap V r ∧
       (let _ := PrimaryWindowChart.coverFact A ell
        let _ := PrimaryWindowChart.coverFiniteDim A ell
        let _ := PrimaryWindowChart.coverGalois A ell
        let _ := PrimaryWindowChart.coverFact A (ell+1)
        let _ := PrimaryWindowChart.coverFiniteDim A (ell+1)
        let _ := PrimaryWindowChart.coverGalois A (ell+1)
        MountedOwnerLive.Live (chart A ell) k (∑ j, W j) →
          MountedOwnerLive.Live D k (∑ j, V j))) := by
  let iI := PrimaryWindowChart.coverFact A ell
  let iD := PrimaryWindowChart.coverFiniteDim A ell
  let iG := PrimaryWindowChart.coverGalois A ell
  let cI := PrimaryWindowChart.coverFact A (ell+1)
  let cD := PrimaryWindowChart.coverFiniteDim A (ell+1)
  let cG := PrimaryWindowChart.coverGalois A (ell+1)
  let ds := PrimaryWindowChart.separable A (ell+1)
  let dq := PrimaryWindowChart.tame A (ell+1)
  let own := owners A (ell+1) tp
  have each (j : Fin m) : ∃ U, Nonempty (@PrimaryReachedDrive.Issued K₀ _ _ p n ell T s m F d
      cI cD cG D ds dq (old j).1 (old j).2 U own) := by
    obtain ⟨hBank,hRead⟩ := hBanks j
    have hSel := (hA j).2.2.2
    have ht : (G).IsRoot (old j).2.selected := by
      change (old j).2.selected = algebraMap K₀ (Old T) (tp j) at hSel
      exact hSel.symm ▸ cubicBranch_originalRoot _ (PrimaryWindowChart.labels A ell tp hprod) j
    have H := @GrowthGeometry.issue_from_uniform_seal K₀ _ _ p n ell d (old j).1 s m T G F
      iI iG iD cI cD cG (chart A ell) D (PrimaryWindowChart.separable A ell) ds
      (PrimaryWindowChart.tame A ell) dq (PrimaryWindowChart.source_step A ell)
      (PrimaryWindowChart.deck_step A ell) (old j).2 (W j) hBank hRead
      (PrimaryWindowChart.splits A ell) ht (owners A ell tp)
    have hOwners : (fun i => scalar T (owners A ell tp i)) = own :=
      funext fun i => scalar_base T (tp i)
    rw [hOwners] at H
    exact H
  choose V h using each
  let I := fun j => Classical.choice (h j)
  refine ⟨V,?_⟩
  rcases anchored_after_issued A f hf tp hprod start nextPort old hA V I reader level cap with
    found | ⟨cs,r,hr,hd,he,obs⟩
  · exact .inl found
  · refine .inr ⟨cs,r,hr,hd,he,obs,?_⟩
    exact @GrowthGeometry.live_from_uniform_issues K₀ _ _ p n ell d s m T G F
      iI iG iD cI cD cG (chart A ell) D (PrimaryWindowChart.separable A ell) ds
      (PrimaryWindowChart.tame A ell) dq (fun j => (old j).1)
      (PrimaryWindowChart.source_step A ell) (PrimaryWindowChart.deck_step A ell)
      (fun j => (old j).2) W V (fun j => (hBanks j).1)
      (fun j => @PrimaryReachedDrive.Issued.geom K₀ _ _ p n ell T s m F d
        cI cD cG D ds dq (old j).1 (old j).2 (V j) own (I j))
      (fun j => @PrimaryReachedDrive.Issued.geometry K₀ _ _ p n ell T s m F d
        cI cD cG D ds dq (old j).1 (old j).2 (V j) own (I j)) k

set_option maxHeartbeats 2600000 in
/-- Keep the same issued vector on readiness together with its first
aggregate history transport. The proof does not run the guard again. -/
theorem anchored_after_uniform_seal_with_firstLive
    (f : DenseMaskRow (ZMod p) s) (hf : φ f = A.original.source)
    (tp : Fin m → K₀)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (start : Fin m) (nextPort : RetainedScalarRootPort J Q) (old : Banks KO n s m)
    (hA : Anchored (nativeWord A ell f) (chart A ell).zeta d (owners A ell tp) old)
    (W : Fin m → SplitCoverDivisor G Q)
    (hBanks : let _ := PrimaryWindowChart.coverFact A ell
      let _ := PrimaryWindowChart.coverFiniteDim A ell
      let _ := PrimaryWindowChart.coverGalois A ell
      ∀ j, MountedOwnerSeal.RoundedBank (chart A ell) (PrimaryWindowChart.separable A ell)
        (PrimaryWindowChart.tame A ell) (MountedOwnerSeal.aggregatePacket (old j).2) (W j) ∧
        MountedFirstIssued.Readback (chart A ell) (PrimaryWindowChart.separable A ell) (old j).2 (W j))
    (reader : PrimeFieldScalarReader (K := J) p) (level cap : ℕ) :
    ∃ V : Fin m → SplitCoverDivisor F Q,
    let c := PrimaryAnchoredDrive.ctx A ell f tp start nextPort
    let a := drive T reader c (Fintype.card J) old level cap
    (∃ (i : Fin m) (x : Fresh J Q) (g h : DenseMaskRow (ZMod p) s), a = .inl (.inr (i,x,g,h)) ∧
      ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh J Q) (r : SolverReply T c),
      a = .inr (cs,some r) ∧ PrimaryReachedDrive.driveAt T c old level cap = some r ∧
      (∀ j, (r.1 j).2 = (cs j).1) ∧ AnchoredObservedOn A f tp hprod start nextPort level cap V r ∧
       (let _ := PrimaryWindowChart.coverFact A ell
        let _ := PrimaryWindowChart.coverFiniteDim A ell
        let _ := PrimaryWindowChart.coverGalois A ell
        let _ := PrimaryWindowChart.coverFact A (ell+1)
        let _ := PrimaryWindowChart.coverFiniteDim A (ell+1)
        let _ := PrimaryWindowChart.coverGalois A (ell+1)
        MountedOwnerLive.Live (chart A ell) 1 (∑ j, W j) →
          MountedOwnerLive.Live D 1 (∑ j, V j))) :=
  anchored_after_uniform_seal_with_live A f hf tp hprod start nextPort old hA W hBanks reader level cap 1

set_option maxHeartbeats 2600000 in
/-- Uniform seals supply the next actual issued banks without an
equal-depth assumption. Both routes use the same guard and solver. -/
theorem anchored_after_uniform_seal
    (f : DenseMaskRow (ZMod p) s) (hf : φ f = A.original.source)
    (tp : Fin m → K₀)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (start : Fin m) (nextPort : RetainedScalarRootPort J Q) (old : Banks KO n s m)
    (hA : Anchored (nativeWord A ell f) (chart A ell).zeta d (owners A ell tp) old)
    (W : Fin m → SplitCoverDivisor G Q)
    (hBanks : let _ := PrimaryWindowChart.coverFact A ell
      let _ := PrimaryWindowChart.coverFiniteDim A ell
      let _ := PrimaryWindowChart.coverGalois A ell
      ∀ j, MountedOwnerSeal.RoundedBank (chart A ell) (PrimaryWindowChart.separable A ell)
        (PrimaryWindowChart.tame A ell) (MountedOwnerSeal.aggregatePacket (old j).2) (W j) ∧
        MountedFirstIssued.Readback (chart A ell) (PrimaryWindowChart.separable A ell) (old j).2 (W j))
    (reader : PrimeFieldScalarReader (K := J) p) (level cap : ℕ) :
    ∃ V : Fin m → SplitCoverDivisor F Q,
    let c := PrimaryAnchoredDrive.ctx A ell f tp start nextPort
    let a := drive T reader c (Fintype.card J) old level cap
    (∃ (i : Fin m) (x : Fresh J Q) (g h : DenseMaskRow (ZMod p) s), a = .inl (.inr (i,x,g,h)) ∧
      ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh J Q) (r : SolverReply T c),
      a = .inr (cs,some r) ∧ PrimaryReachedDrive.driveAt T c old level cap = some r ∧
      (∀ j, (r.1 j).2 = (cs j).1) ∧ AnchoredObservedOn A f tp hprod start nextPort level cap V r) := by
  obtain ⟨V,H⟩ := anchored_after_uniform_seal_with_firstLive A f hf tp hprod start
    nextPort old hA W hBanks reader level cap
  refine ⟨V,?_⟩
  rcases H with found | ⟨cs,r,hr,hd,he,obs,_⟩
  · exact .inl found
  · exact .inr ⟨cs,r,hr,hd,he,obs⟩


end
end ScheduledPlateau

section FirstPlateau

noncomputable section

open PrimaryAnchoredDrive (first_anchored)
open PrimaryWindowChart (tower chart source nativeWord nativeWord_exact)
open PrimaryReachedOwner (Next)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n d s m : ℕ}
variable [Fact (Nat.Prime p)] [Fact (Nat.Prime (n+1))] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
local notation "T" => tower A 2
local notation "Q" => (n+1)
local notation "K₂" => PrimaryFirstWindow.Coefficient A
local notation "J" => Next T
local notation "φ" => denseCertificatePolynomial

variable [Fintype (Next (tower A 2))] [CharP (Next (tower A 2)) p]
local instance firstPlateauDecEq : DecidableEq J := Classical.decEq _

set_option maxHeartbeats 2600000 in
/-- On the first equal-depth transition any actual first seal supplies
the geometry for every reached owner. The next guard either reports a
proper native split or passes its very same captures to a solver reply.
The original first signed edges also give both initial histories on
the actual retained vector, not another family of dividends. -/
theorem first_plateau_after_seal
    (he : PrimaryCoefficientHandoff.depth p Q 3 = PrimaryCoefficientHandoff.depth p Q 2)
    (f : DenseMaskRow (ZMod p) s) (hf : φ f = A.original.source) (hv : 1 < s)
    (tp : Fin m → K₀)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (start : Fin m) (firstPort : RetainedScalarRootPort K₂ Q)
    (nextPort : RetainedScalarRootPort J Q) (old : Banks K₂ n s m)
    (hFirst : MountedOwnerLoop.first
      (PrimaryFirstOwners.callback A tp firstPort (nativeWord A 2 f) start) = some (.inr old))
    (reader : PrimeFieldScalarReader (K := J) p) (level cap : ℕ) :
    let c := PrimaryAnchoredDrive.ctx A 2 f tp start nextPort
    let a := drive T reader c (Fintype.card J) old level cap
    (∃ (i : Fin m) (x : Fresh J Q) (g h : DenseMaskRow (ZMod p) s), a = .inl (.inr (i,x,g,h)) ∧
      ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh J Q) (r : SolverReply T c) (V : Fin m → SplitCoverDivisor (source A 3) Q),
      a = .inr (cs,some r) ∧ PrimaryReachedDrive.driveAt T c old level cap = some r ∧
      (∀ j, (r.1 j).2 = (cs j).1) ∧ AnchoredObservedOn A f tp hprod start nextPort level cap V r ∧
      (let _ := PrimaryWindowChart.coverFact A 3
       let _ := PrimaryWindowChart.coverFiniteDim A 3
       let _ := PrimaryWindowChart.coverGalois A 3
       MountedOwnerLive.Live (chart A 3) 1 (∑ j, V j) ∧
         ∀ j, MountedOwnerLive.LiveAt (chart A 3) (terminalInfinitySeed (chart A 3)) 1 (V j))) := by
  let hA := first_anchored (PrimaryFirstOwners.callback A tp firstPort (nativeWord A 2 f) start) old hFirst
  obtain ⟨r,hRun,hExact⟩ := PrimaryFirstOwners.first_issued A tp firstPort (nativeWord A 2 f)
    (nativeWord_exact A 2 f hf) hv hprod start
  have hr : r = .inr old := Option.some.inj (hRun.symm.trans hFirst)
  subst r
  obtain ⟨W,u,hBanks,hSum⟩ := hExact
  rcases anchored_plateau_after_seal A he f hf tp hprod start nextPort old hA W
    (fun j => ⟨(hBanks j).2.1,(hBanks j).2.2.2.2⟩) reader level cap with h | ⟨cs,r,hr,hOld,hcs,hObs⟩
  · exact .inl h
  · refine .inr ⟨cs,r,plateauVector A he W,hr,hOld,hcs,hObs,?_⟩
    let iI := PrimaryWindowChart.coverFact A 2
    let iD := PrimaryWindowChart.coverFiniteDim A 2
    let iG := PrimaryWindowChart.coverGalois A 2
    let _ : Fact (Irreducible (coverKummerPolynomial (PrimaryFirstWindow.polynomial A) Q)) :=
      ⟨PrimaryFirstWindow.cover_irreducible A⟩
    let e := PrimaryFirstOwners.ownerEquiv A tp hprod
    have H (j) := @MountedIndividualLive.first_edge K₂ _ _ (source A 2) n d iI iD iG
      (PrimaryFirstWindow.chart A) (PrimaryFirstWindow.separable A) (e.symm j)
      (W j) (u j).unit (hBanks j).2.2.2.1
    have C := @PrimaryPlateauHistory.retained_history K₀ _ _ p n 2 T (source A 2) (source A 3) d m
      iI iD iG (PrimaryWindowChart.coverFact A 3) (PrimaryWindowChart.coverFiniteDim A 3)
      (PrimaryWindowChart.coverGalois A 3) (chart A 2) (chart A 3) (PrimaryWindowChart.tame A 2)
      he (PrimaryWindowChart.source_step A 2) (PrimaryWindowChart.deck_step A 2) W 1
    exact ⟨C.1.mp hSum,fun j => (C.2 j).mp (H j)⟩

end
end FirstPlateau

section ObservedPlateau

noncomputable section

open PrimaryAnchoredDrive (owners Anchored)
open PrimaryWindowChart (Coeff chart source tower nativeWord nativeWord_exact)
open PrimaryReachedOwner (Next)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n d s m ell : ℕ}
variable [Fact (Nat.Prime p)] [Fact (Nat.Prime (n+1))] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
local notation "T₀" => tower A ell
local notation "T₁" => tower A (ell+1)
local notation "Q" => (n+1)
local notation "K₁" => Coeff A (ell+1)
local notation "K₂" => Next T₁
local notation "G" => source A (ell+1)
local notation "D₁" => chart A (ell+1)
local notation "D₂" => chart A (ell+2)
local notation "s₁" => PrimaryWindowChart.separable A (ell+1)
local notation "q₁" => PrimaryWindowChart.tame A (ell+1)
local notation "φ" => denseCertificatePolynomial
local instance observedOldEq : DecidableEq K₁ := Classical.decEq _
local instance observedNewEq : DecidableEq K₂ := Classical.decEq _

local instance observedCoverFact : Fact (Irreducible (coverKummerPolynomial G Q)) :=
  PrimaryWindowChart.coverFact A (ell+1)
local instance observedCoverDim : FiniteDimensional (RatFunc K₁) (CoverFunctionField G Q) :=
  PrimaryWindowChart.coverFiniteDim A (ell+1)
local instance observedCoverGal : IsGalois (RatFunc K₁) (CoverFunctionField G Q) :=
  PrimaryWindowChart.coverGalois A (ell+1)

variable [Fintype (Next (tower A (ell+1)))] [CharP (Next (tower A (ell+1))) p]
variable (f : DenseMaskRow (ZMod p) s) (tp : Fin m → K₀)
variable (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
local notation "labels" => owners A (ell+1) tp
local notation "hLabels" => PrimaryWindowChart.labels A (ell+1) tp hprod
local notation "e" => MountedFirstIssued.rootEquiv (SplitKummerInfinityData.monic D₁) s₁ labels hLabels
local notation "word" => nativeWord A (ell+1) f

set_option maxHeartbeats 1500000 in
omit [Fintype K₂] [CharP K₂ p] in
/-- Read the literal next tag and the actual sealed rows once, for
either depth branch. -/
private theorem next_seal_receipts
    (hf : φ f = A.original.source)
    (start : Fin m)
    (W : Fin m → SplitCoverDivisor G Q)
    (rows : ∀ t : ↥(G).roots.toFinset, PostFirstNormRows D₁ s₁ labels (W (e t)))
    (pre : Fin m → PrimaryReachedDrive.Slot K₁ n s m)
    (w : Fin Q × Fin Q → ℕ) (free checks cap : ℕ)
    (cells : ∀ j, MountedOwnerSeal.Sealed K₁ n s (pre j).2.v d G w)
    (obs : MountedOwnerSeal.Observed D₁ s₁ q₁ labels (Fact.out : Nat.Prime Q) rows
      (Fact.out : Nat.Prime Q).one_lt word labels start (fun j => (pre j).1) e
      (fun j => (pre j).2) (ell+1) cap (.next (ell+1) w free checks cells)):
    let old : Banks K₁ n s m := fun j => ⟨_,(cells j).2⟩
    ell+2 ≤ cap ∧ Anchored word (D₁).zeta d labels old ∧
    ∃ (V : Fin m → SplitCoverDivisor G Q) (u : Fin m → (CoverFunctionField G Q)ˣ),
      ∀ j, W j = principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D₁))
          (V j) + coverPrincipalFinsupp D₁ (u j) ∧
        MountedOwnerSeal.RoundedBank D₁ s₁ q₁ (MountedOwnerSeal.aggregatePacket (old j).2) (V j) ∧
        MountedFirstIssued.Readback D₁ s₁ (old j).2 (V j) := by
  let old : Banks K₁ n s m := fun j => ⟨_,(cells j).2⟩
  have hlt : ell+1 < cap := by
    by_contra hn
    obtain ⟨prior,_,H⟩ := obs
    cases prior with
    | widthSplit | rank | homogenizer | empty => cases H.1
    | continued _ _ _ _ =>
      obtain ⟨_,hTag,_⟩ := H
      rw [ite_eq_right hn] at hTag
      cases hTag
  have htrace : MountedOwnerSeal.Observed D₁ s₁ q₁ labels (Fact.out : Nat.Prime Q) rows
      (Fact.out : Nat.Prime Q).one_lt word labels start (fun j => (pre j).1) e
      (fun j => (pre j).2) (ell+1) cap
      (if ell+1 < cap then .next (ell+1) w free checks cells
       else .terminal (ell+1) w free checks cells) := by
    simpa only [ite_eq_left hlt] using obs
  obtain ⟨V,u,hEdge⟩ := @PrimaryReachedDrive.sealed_edges K₀ _ _ p n ell T₀ s m G d
    (PrimaryWindowChart.coverFact A (ell+1)) (PrimaryWindowChart.coverFiniteDim A (ell+1))
    (PrimaryWindowChart.coverGalois A (ell+1)) D₁ s₁ q₁ labels e W rows
    word start pre (ell+1) w free checks cells cap htrace
  have hf₁ := nativeWord_exact A (ell+1) f hf
  have hRead (j) := (hEdge j).2.2.2.2.2 hf₁
  have hA : Anchored word (D₁).zeta d labels old := by
    intro j
    obtain ⟨_,hDeck,hd,_,_⟩ := hRead j
    have he := MountedFirstIssued.rootEquiv_label (D₁).monic s₁ labels hLabels ((e).symm j)
    have hMark : (cells j).2.selected = labels j := by
      rw [Equiv.apply_symm_apply] at he
      exact (hEdge j).2.1.trans he.symm
    exact ⟨(hEdge j).2.2.2.2.1,hDeck,hd,hMark⟩
  exact ⟨by omega,hA,V,u,fun j => ⟨(hEdge j).1,(hEdge j).2.2.1,hRead j⟩⟩

set_option maxHeartbeats 2350000 in
/-- The selected next tag and its actual observed cells suffice for the
following same-depth window. Reuse the native cover, cap, original order,
and retained bank readback. On readiness the very same dividend vector
carries the incremented signed histories from the predecessor's
individual histories. The aggregate follows from them and is not a
separate obligation. No second solve at the completed level is needed. -/
theorem observed_next_plateau
    (he : PrimaryCoefficientHandoff.depth p Q (ell+2) =
      PrimaryCoefficientHandoff.depth p Q (ell+1))
    (hf : φ f = A.original.source)
    (start : Fin m) (nextPort : RetainedScalarRootPort K₂ Q)
    (W : Fin m → SplitCoverDivisor G Q)
    (rows : ∀ t : ↥(G).roots.toFinset, PostFirstNormRows D₁ s₁ labels (W (e t)))
    (pre : Fin m → PrimaryReachedDrive.Slot K₁ n s m)
    (w : Fin Q × Fin Q → ℕ) (free checks cap : ℕ)
    (cells : ∀ j, MountedOwnerSeal.Sealed K₁ n s (pre j).2.v d G w)
    (obs : MountedOwnerSeal.Observed D₁ s₁ q₁ labels (Fact.out : Nat.Prime Q) rows
      (Fact.out : Nat.Prime Q).one_lt word labels start (fun j => (pre j).1) e
      (fun j => (pre j).2) (ell+1) cap (.next (ell+1) w free checks cells))
    (reader : PrimeFieldScalarReader (K := K₂) p) :
    let old : Banks K₁ n s m := fun j => ⟨_,(cells j).2⟩
    let c := PrimaryAnchoredDrive.ctx A (ell+1) f tp start nextPort
    let a := drive T₁ reader c (Fintype.card K₂) old (ell+2) cap
    ell+2 ≤ cap ∧
    ((∃ (i : Fin m) (x : Fresh K₂ Q) (g h : DenseMaskRow (ZMod p) s),
      a = .inl (.inr (i,x,g,h)) ∧ ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh K₂ Q) (r : SolverReply T₁ c) (V : Fin m → SplitCoverDivisor G Q),
      a = .inr (cs,some r) ∧ PrimaryReachedDrive.driveAt T₁ c old (ell+2) cap = some r ∧
      (∀ j, (r.1 j).2 = (cs j).1) ∧
      AnchoredObservedOn A f tp hprod start nextPort (ell+2) cap (plateauVector A he V) r ∧
      (∀ k,
        (∀ j, MountedOwnerLive.LiveAt D₁ (terminalInfinitySeed D₁) k (W j)) →
        let _ := PrimaryWindowChart.coverFact A (ell+2)
        let _ := PrimaryWindowChart.coverFiniteDim A (ell+2)
        let _ := PrimaryWindowChart.coverGalois A (ell+2)
        let U := plateauVector A he V
        MountedOwnerLive.Live D₂ (k+1) (∑ j, U j) ∧
          ∀ j, MountedOwnerLive.LiveAt D₂ (terminalInfinitySeed D₂) (k+1) (U j)))) := by
  let old : Banks K₁ n s m := fun j => ⟨_,(cells j).2⟩
  obtain ⟨hCap,hA,V,u,hEdge⟩ := next_seal_receipts A f tp hprod hf start W rows pre w free checks cap cells obs
  refine ⟨hCap,?_⟩
  rcases anchored_plateau_after_seal A he f hf tp hprod start nextPort old hA V
    (fun j => ⟨(hEdge j).2.1,(hEdge j).2.2⟩) reader (ell+2) cap with h | ⟨cs,r,hr,hOld,hcs,hObs⟩
  · exact .inl h
  · refine .inr ⟨cs,r,V,hr,hOld,hcs,hObs,?_⟩
    intro k hEach
    have H (j) := (MountedOwnerLive.live_edge D₁ (terminalInfinitySeed D₁)
      (W j) (V j) k (u j) (hEdge j).1).mp (hEach j)
    have C := @PrimaryPlateauHistory.retained_history K₀ _ _ p n (ell+1) T₁ G (source A (ell+2)) d m
      (PrimaryWindowChart.coverFact A (ell+1)) (PrimaryWindowChart.coverFiniteDim A (ell+1))
      (PrimaryWindowChart.coverGalois A (ell+1)) (PrimaryWindowChart.coverFact A (ell+2))
      (PrimaryWindowChart.coverFiniteDim A (ell+2)) (PrimaryWindowChart.coverGalois A (ell+2))
      D₁ D₂ q₁ he (PrimaryWindowChart.source_step A (ell+1)) (PrimaryWindowChart.deck_step A (ell+1))
      V (k+1)
    have hEach' (j) := (C.2 j).mp (H j)
    have hDegree :
        m = (source A (ell+2)).natDegree := by
      rw [PrimaryWindowChart.labels A (ell+2) tp hprod]
      rw [Polynomial.natDegree_prod_of_monic (s := Finset.univ)
        (f := fun j => (X-Polynomial.C ((algebraMap K₀ (Coeff A (ell+2))) (tp j)))) (fun j _ => Polynomial.monic_X_sub_C _)]
      simp
    exact ⟨MountedOwnerLive.live_of_each D₂ hDegree (k+1) _ hEach',hEach'⟩


set_option maxHeartbeats 2100000 in
/-- The same observed next tag advances all original owners without a
plateau premise; on readiness carry the original aggregate history
through the same seal and issue that supplied the next solve. -/
theorem observed_next_uniform_with_live
    (hf : φ f = A.original.source)
    (start : Fin m) (nextPort : RetainedScalarRootPort K₂ Q)
    (W : Fin m → SplitCoverDivisor G Q)
    (rows : ∀ t : ↥(G).roots.toFinset, PostFirstNormRows D₁ s₁ labels (W (e t)))
    (pre : Fin m → PrimaryReachedDrive.Slot K₁ n s m)
    (w : Fin Q × Fin Q → ℕ) (free checks cap : ℕ)
    (cells : ∀ j, MountedOwnerSeal.Sealed K₁ n s (pre j).2.v d G w)
    (obs : MountedOwnerSeal.Observed D₁ s₁ q₁ labels (Fact.out : Nat.Prime Q) rows
      (Fact.out : Nat.Prime Q).one_lt word labels start (fun j => (pre j).1) e
      (fun j => (pre j).2) (ell+1) cap (.next (ell+1) w free checks cells))
    (reader : PrimeFieldScalarReader (K := K₂) p) (k : ℕ) :
    let old : Banks K₁ n s m := fun j => ⟨_,(cells j).2⟩
    let c := PrimaryAnchoredDrive.ctx A (ell+1) f tp start nextPort
    let a := drive T₁ reader c (Fintype.card K₂) old (ell+2) cap
    ell+2 ≤ cap ∧
    ((∃ (i : Fin m) (x : Fresh K₂ Q) (g h : DenseMaskRow (ZMod p) s),
      a = .inl (.inr (i,x,g,h)) ∧ ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh K₂ Q) (r : SolverReply T₁ c)
        (U : Fin m → SplitCoverDivisor (source A (ell+2)) Q),
      a = .inr (cs,some r) ∧ PrimaryReachedDrive.driveAt T₁ c old (ell+2) cap = some r ∧
      (∀ j, (r.1 j).2 = (cs j).1) ∧
      AnchoredObservedOn A f tp hprod start nextPort (ell+2) cap U r ∧
      (MountedOwnerLive.Live D₁ k (∑ j, W j) →
        let _ := PrimaryWindowChart.coverFact A (ell+2)
        let _ := PrimaryWindowChart.coverFiniteDim A (ell+2)
        let _ := PrimaryWindowChart.coverGalois A (ell+2)
        MountedOwnerLive.Live D₂ (k+1) (∑ j, U j)))) := by
  let old : Banks K₁ n s m := fun j => ⟨_,(cells j).2⟩
  obtain ⟨hCap,hA,V,u,hEdge⟩ := next_seal_receipts A f tp hprod hf start W rows pre w free checks cap cells obs
  obtain ⟨U,h⟩ := anchored_after_uniform_seal_with_live A f hf tp hprod start nextPort old hA V
    (fun j => (hEdge j).2) reader (ell+2) cap (k+1)
  refine ⟨hCap,?_⟩
  rcases h with h | ⟨cs,r,hr,hOld,hcs,hObs,transport⟩
  · exact .inl h
  · refine .inr ⟨cs,r,U,hr,hOld,hcs,hObs,?_⟩
    intro live
    exact transport ((MountedOwnerLive.live_sum_edge D₁ _ k W V u (fun j => (hEdge j).1)).mp live)

set_option maxHeartbeats 2100000 in
/-- The same observed next tag advances all original owners without a
plateau premise. On readiness the live captures feed the old solver;
no cross-growth history claim is made by this continuation. -/
theorem observed_next_uniform
    (hf : φ f = A.original.source)
    (start : Fin m) (nextPort : RetainedScalarRootPort K₂ Q)
    (W : Fin m → SplitCoverDivisor G Q)
    (rows : ∀ t : ↥(G).roots.toFinset, PostFirstNormRows D₁ s₁ labels (W (e t)))
    (pre : Fin m → PrimaryReachedDrive.Slot K₁ n s m)
    (w : Fin Q × Fin Q → ℕ) (free checks cap : ℕ)
    (cells : ∀ j, MountedOwnerSeal.Sealed K₁ n s (pre j).2.v d G w)
    (obs : MountedOwnerSeal.Observed D₁ s₁ q₁ labels (Fact.out : Nat.Prime Q) rows
      (Fact.out : Nat.Prime Q).one_lt word labels start (fun j => (pre j).1) e
      (fun j => (pre j).2) (ell+1) cap (.next (ell+1) w free checks cells))
    (reader : PrimeFieldScalarReader (K := K₂) p) :
    let old : Banks K₁ n s m := fun j => ⟨_,(cells j).2⟩
    let c := PrimaryAnchoredDrive.ctx A (ell+1) f tp start nextPort
    let a := drive T₁ reader c (Fintype.card K₂) old (ell+2) cap
    ell+2 ≤ cap ∧
    ((∃ (i : Fin m) (x : Fresh K₂ Q) (g h : DenseMaskRow (ZMod p) s),
      a = .inl (.inr (i,x,g,h)) ∧ ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh K₂ Q) (r : SolverReply T₁ c)
        (U : Fin m → SplitCoverDivisor (source A (ell+2)) Q),
      a = .inr (cs,some r) ∧ PrimaryReachedDrive.driveAt T₁ c old (ell+2) cap = some r ∧
      (∀ j, (r.1 j).2 = (cs j).1) ∧
      AnchoredObservedOn A f tp hprod start nextPort (ell+2) cap U r)) := by
  obtain ⟨hCap,H⟩ := observed_next_uniform_with_live A f tp hprod hf start nextPort W rows pre
    w free checks cap cells obs reader 1
  refine ⟨hCap,?_⟩
  rcases H with h | ⟨cs,r,U,hr,hOld,hcs,hObs,_⟩
  · exact .inl h
  · exact .inr ⟨cs,r,U,hr,hOld,hcs,hObs⟩

end
end ObservedPlateau

end PrimeFieldFactorization.RiemannRoch.IssuedPowerPreflight
