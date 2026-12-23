module

public import FactorizationAlgebra.RetainedPrimaryWindowChart
public import FactorizationAlgebra.RetainedPrimaryReachedDrive

/-! The seal keeps its literal four chart fields. One input word and the
original labels therefore determine the next driver's four former
compatibility inputs, without repeating a solve or claiming next norm
existence. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryAnchoredDrive
noncomputable section

open MountedOwnerLoop (Banks Chart)
open FinishedFieldHandoff (Finished mapWord)
open PrimaryReachedOwner (scalar scalar_base)
open PrimaryWindowChart (Coeff chart source tower nativeWord nativeWord_exact nativeWord_step)
local notation "φ" => denseCertificatePolynomial

section Seal

variable {K : Type} [Field K] [DecidableEq K] {n s m : ℕ}
local notation "Q" => (n+1)
local notation "IX" => Fin Q × Fin Q

/-- Only fields that the literal seal writes; no geometry or divisor is
stored in this observation invariant. -/
def Anchored (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (tp : Fin m → K)
    (b : Banks K n s m) : Prop :=
  ∀ i, (b i).2.cover = f ∧ (b i).2.zeta = ζ ∧ (b i).2.d = d ∧ (b i).2.selected = tp i

theorem finish_fields {u : ℕ} (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (t : K)
    (pre : DensePivotRun.State K Q u) (b : Finished K Q (FinishedFieldHandoff.finishWidth u s d n) s)
    (h : FinishedFieldHandoff.finish f ζ d t pre = some b) :
    b.cover = f ∧ b.zeta = ζ ∧ b.d = d ∧ b.selected = t := by
  obtain ⟨⟨seed,spare,inf⟩,_,hB⟩ := Option.map_eq_some_iff.mp h
  subst b
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem sealFields {l d : ℕ} {F : K[X]} (f : DenseMaskRow K s) (ζ t : K) (w : IX → ℕ)
    (data : MountedOwnerWrap.Received K n s l F w (MountedOwnerSeal.shift n d))
    (cell : MountedOwnerSeal.Sealed K n s l d F w)
    (h : MountedOwnerSeal.sealOwner F f ζ d t w data = some cell) :
    cell.2.cover = f ∧ cell.2.zeta = ζ ∧ cell.2.d = d ∧ cell.2.selected = t := by
  obtain ⟨p,hp,hpc⟩ := Option.map_eq_some_iff.mp h
  rw [← hpc]
  exact finish_fields f ζ d t _ p hp

theorem batch_anchored (c : Chart K n s m) (l : Fin m → ℕ) (w : IX → ℕ)
    (data : ∀ i, MountedOwnerWrap.Received K n s (l i) c.F w (MountedOwnerSeal.shift n c.d))
    (b : Banks K n s m) (h : MountedOwnerLoop.sealBatch c l w data = some b) :
    Anchored c.cover c.zeta c.d c.owner b := by
  intro i
  have H := (MountedOwnerTraverse.traverse_exact _ b).mp h i
  obtain ⟨cell,hCell,hb⟩ := Option.map_eq_some_iff.mp H
  rw [← hb]
  exact sealFields c.cover c.zeta (c.owner i) w (data i) cell hCell

/-- Read the first call's actual successful seal, without issuing another
first solve. No input claiming alignment of the returned banks is needed. -/
theorem first_anchored (c : Chart K n s m) (b : Banks K n s m)
    (h : MountedOwnerLoop.first c = some (.inr b)) :
    Anchored c.cover c.zeta c.d c.owner b := by
  obtain ⟨inputs,_,H⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨reply,_,hs⟩ := Option.bind_eq_some_iff.mp H
  cases reply with
  | widthSplit _ _ _ => cases hs
  | rank _ _ _ _ _ _ => cases hs
  | homogenizer _ _ _ _ _ => cases hs
  | empty _ => cases hs
  | continued w _ _ data =>
    obtain ⟨out,hout,he⟩ := Option.map_eq_some_iff.mp hs
    cases he
    exact batch_anchored c _ w data b hout

end Seal

section Driver

variable {p n d s m : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀) (ell : ℕ)
local notation "Q" => (n+1)
local notation "K" => Coeff A ell
local notation "K'" => Coeff A (ell+1)
local notation "T" => tower A ell
local notation "F" => source A (ell+1)
local notation "D" => chart A (ell+1)
local notation "hs" => PrimaryWindowChart.separable A (ell+1)
local notation "hq" => PrimaryWindowChart.tame A (ell+1)

local instance anchoredNextDecEq : DecidableEq (Coeff A (ell+1)) := Classical.decEq _

def owners (tp : Fin m → K₀) (j : Fin m) : K := algebraMap K₀ K (tp j)

variable (f : DenseMaskRow (ZMod p) s) (tp : Fin m → K₀)
variable (start : Fin m) (port : RetainedScalarRootPort (Coeff A (ell+1)) (n+1))

/-- The scheduled chart consumes the single native cover word and
the original list, with no supplied per-window lifted row. -/
def ctx : Chart K' n s m :=
  PrimaryReachedDrive.ctx T D (nativeWord A (ell+1) f) (owners A (ell+1) tp) start port

/-- Actual shared drive, with no second prepare or solve. Compatibility
of the next cover/deck/degree/mark is derived from one read of the old
sealed vector. The real next divisor/norm receipts remain explicit. -/
theorem drive_of_anchored (hf : φ f = A.original.source) (hw : 1 < s)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (old : Banks K n s m) (hOld : Anchored (nativeWord A ell f) (chart A ell).zeta d (owners A ell tp) old)
    (level cap : ℕ) :
    let iI := PrimaryWindowChart.coverFact A (ell+1)
    let iD := PrimaryWindowChart.coverFiniteDim A (ell+1)
    let iG := PrimaryWindowChart.coverGalois A (ell+1)
    ∀ (W : Fin m → SplitCoverDivisor F Q)
      (R : ∀ i, @PrimaryReachedDrive.Returned K₀ _ _ p n ell T s m F d
        (PrimaryWindowChart.coverFact A (ell+1)) (PrimaryWindowChart.coverFiniteDim A (ell+1))
        (PrimaryWindowChart.coverGalois A (ell+1)) D hs hq _ (old i).2 (W i) (owners A (ell+1) tp)),
    let hLabels := PrimaryWindowChart.labels A (ell+1) tp hprod
    let e := MountedFirstIssued.rootEquiv (D).monic hs (owners A (ell+1) tp) hLabels
    ∃ (pre : Fin m → PrimaryReachedDrive.Slot K' n s m)
      (rows : ∀ t : ↥(F).roots.toFinset, PostFirstNormRows D hs (owners A (ell+1) tp) (W (e t)))
      (r : MountedOwnerSeal.Reply K' n s m d F (fun i => (pre i).2)),
      PrimaryReachedDrive.prepare T (ctx A ell f tp start port) old = some pre ∧
      (∀ i,
        let I := @PrimaryReachedDrive.Returned.toIssued K₀ _ _ p n ell T s m F d iI iD iG D hs hq
          (old i).1 (old i).2 (W i) (owners A (ell+1) tp) (R i)
        (pre i).2 = ⟨(old i).1,_,
          @PrimaryReachedDrive.Issued.out K₀ _ _ p n ell T s m F d iI iD iG D hs hq _ _ _ _ I,
          @PrimaryReachedDrive.Issued.target K₀ _ _ p n ell T s m F d iI iD iG D hs hq _ _ _ _ I⟩) ∧
      (∀ i, (pre i).2.out.ready.selected = owners A (ell+1) tp i) ∧
      PrimaryReachedDrive.driveAt T (ctx A ell f tp start port) old level cap = some ⟨pre,r⟩ ∧
      @MountedOwnerSeal.Observed K' _ _ F n s m m d iI iD iG D hs hq (owners A (ell+1) tp) (Fact.out : Nat.Prime Q)
        _ rows (Fact.out : Nat.Prime Q).one_lt (nativeWord A (ell+1) f) (owners A (ell+1) tp) start
        (fun i => (pre i).1) e (fun i => (pre i).2) level cap r := by
  let _ := PrimaryWindowChart.coverFact A (ell+1)
  let _ := PrimaryWindowChart.coverFiniteDim A (ell+1)
  let _ := PrimaryWindowChart.coverGalois A (ell+1)
  dsimp only
  intro W R
  have hCover : φ (nativeWord A (ell+1) f) = F := nativeWord_exact A (ell+1) f hf
  have hF : F ≠ 1 := by
    intro he
    have H := PrimaryWindowChart.degree A (ell+1)
    rw [he,natDegree_one] at H
    exact (Nat.mul_pos (Nat.succ_pos n) A.original.degree_pos).ne' H.symm
  have hd (i : Fin m) := (hOld i).2.2.1
  have hSame (i : Fin m) : mapWord (scalar T) (old i).2.cover = nativeWord A (ell+1) f := by
    exact (congrArg (mapWord (scalar T)) (hOld i).1).trans (nativeWord_step A ell f)
  have hζ (i : Fin m) : scalar T (old i).2.zeta = (D).zeta := by
    rw [(hOld i).2.1,PrimaryWindowChart.deck_step]
  have hSel (i : Fin m) : (old i).2.selected = algebraMap K₀ K (tp i) := (hOld i).2.2.2
  exact @PrimaryReachedDrive.driveAt_exact K₀ _ _ p n ell T s m F d
    (PrimaryWindowChart.coverFact A (ell+1)) (PrimaryWindowChart.coverFiniteDim A (ell+1))
    (PrimaryWindowChart.coverGalois A (ell+1)) D hs hq (nativeWord A (ell+1) f) hCover hw hF
    (owners A (ell+1) tp) (PrimaryWindowChart.labels A (ell+1) tp hprod)
    start port old level cap W hd hSame hζ tp rfl hSel R

end Driver
end
end PrimeFieldFactorization.RiemannRoch.PrimaryAnchoredDrive
