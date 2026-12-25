import FactorizationAlgebra.RetainedAllSheetLeading
import FactorizationAlgebra.RetainedPrimaryPairWindow

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace MountedReachedFrame

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s u m v : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q

/-- Use the identical root and finite mount, then take the
all-sheet shortcut on its captured rows. -/
def mountReachedAllSheets (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K) (tp : Fin m → K)
    (out : DenseOrbitAllGrades.Output K Q u v) (r : ℕ) (target : DenseMaskRow K v) :
    Option (DenseReducedN4Leading.Input K Q m s) :=
  (DenseReducedN4Frame.fromPackets port f target out.ready.selected tp r ζ out.rows out.stages).bind
    (DenseReducedN4Leading.mountAllSheets f target d (-out.ready.inf) α)

theorem mountReachedAllSheets_eq (D : SplitKummerInfinityData F Q d)
    (hq : ((Q : ℕ) : K) ≠ 0) (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K s) (hf : denseCertificatePolynomial f = F) (ζ : K) (tp : Fin m → K)
    (out : DenseOrbitAllGrades.Output K Q u v) (r : ℕ) (target : DenseMaskRow K v) :
    mountReachedAllSheets port f ζ d D.alpha tp out r target =
      mountReached port f ζ d D.alpha tp out r target := by
  unfold mountReachedAllSheets mountReached
  simp only [DenseReducedN4Leading.mountAllSheets_eq D hq f hf]
  rfl

end MountedReachedFrame

namespace PrimaryReachedDrive

noncomputable section

open PrimaryReachedOwner (Tower Old Next scalar run)
open FinishedFieldHandoff (Finished mapWord)
open MountedOwnerLoop (Banks Chart)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell s m : ℕ}
variable (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "K" => Next T
local instance : DecidableEq K := Classical.decEq _

/-- Switch only the leading read inside the existing literal
handoff. Capturing the output does not replay the handoff. -/
def prepareSlotAllSheets (c : Chart K n s m) (b : Σ u, Finished (Old T) Q u s) :
    Option (Slot K n s m) :=
  (run T b.2).bind fun (out,r,target) =>
    (MountedReachedFrame.mountReachedAllSheets c.port (mapWord (scalar T) b.2.cover)
      (scalar T b.2.zeta) b.2.d c.alpha c.owner out r target).map
        (fun input => (input,⟨b.1,_,out,target⟩))

theorem prepareSlotAllSheets_eq (c : Chart K n s m) (b : Σ u, Finished (Old T) Q u s)
    {F : K[X]} {d : ℕ} (D : SplitKummerInfinityData F Q d)
    (hq : ((Q : ℕ) : K) ≠ 0)
    (hd : b.2.d = d) (hα : c.alpha = D.alpha)
    (hf : denseCertificatePolynomial (mapWord (scalar T) b.2.cover) = F) :
    prepareSlotAllSheets T c b = prepareSlot T c b := by
  subst d
  unfold prepareSlotAllSheets prepareSlot
  congr 1
  funext x
  rcases x with ⟨out,r,target⟩
  simp only [hα,MountedReachedFrame.mountReachedAllSheets_eq D hq c.port _ hf]

/-- Use the same reached solver and seal after preparing the
captured inputs with the certified all-sheet reader. -/
def driveAtAllSheets (c : Chart K n s m) (old : Banks (Old T) n s m) (level cap : ℕ) :
    Option (Σ pre : Fin m → Slot K n s m,
      MountedOwnerSeal.Reply K n s m c.d c.F (fun i => (pre i).2)) :=
  (MountedOwnerTraverse.traverse (fun i => prepareSlotAllSheets T c (old i))).bind fun pre =>
    (MountedOwnerSeal.run c.F c.order c.cover c.zeta c.d level cap c.owner
      (fun i => (pre i).1) c.start (fun i => (pre i).2)).map (Sigma.mk pre)

/-- The generic sibling keeps the same cap check. Only a separate
measured first-to-next entry can bypass it. -/
def driveWindowAtCapAllSheets (c : Chart K n s m) (old : Banks (Old T) n s m) (cap : ℕ) :
    Option (Σ pre : Fin m → Slot K n s m,
      MountedOwnerSeal.Reply K n s m c.d c.F (fun i => (pre i).2)) :=
  if 3 ≤ ell+1 ∧ ell+1 ≤ cap then driveAtAllSheets T c old (ell+1) cap else none

theorem driveWindowAtCapAllSheets_eq (c : Chart K n s m) (old : Banks (Old T) n s m) (cap : ℕ)
    {F : K[X]} {d : ℕ} (D : SplitKummerInfinityData F Q d)
    (hq : ((Q : ℕ) : K) ≠ 0) (hα : c.alpha = D.alpha)
    (hd : ∀ i, (old i).2.d = d)
    (hf : ∀ i, denseCertificatePolynomial (mapWord (scalar T) (old i).2.cover) = F) :
    driveWindowAtCapAllSheets T c old cap = driveWindowAtCap T c old cap := by
  have H := funext (fun i : Fin m => prepareSlotAllSheets_eq T c (old i) D hq (hd i) hα (hf i))
  simp only [driveWindowAtCapAllSheets,driveWindowAtCap,driveAtAllSheets,driveAt,prepare,H]

end
end PrimaryReachedDrive

namespace PrimaryPairWindow

noncomputable section

open PrimaryWindowChart (Coeff chart source tower nativeWord nativeWord_exact nativeWord_step)
open MountedOwnerLoop (Banks Chart)
variable {p n d s m : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
local notation "Q" => (n+1)
local notation "K₂" => PrimaryFirstWindow.Coefficient A
local notation "φ" => denseCertificatePolynomial
variable (f : DenseMaskRow (ZMod p) s) (tp : Fin m → K₀) (start : Fin m)
variable (nextPort : RetainedScalarRootPort (Coeff A 3) (n+1))

/-- Certified replacement for the actual scheduled callback.
It receives the existing first reply and measured degree, so neither
is recomputed. The first stopping branch is identical. -/
def afterAtDegreeAllSheets (ρ : ℕ) (r : MountedOwnerLoop.Reply K₂ n s m) :
    Result A f tp start nextPort :=
  match r with
  | .inl stop => .inl stop
  | .inr bank => .inr (bank,PrimaryReachedDrive.driveWindowAtCapAllSheets (tower A 2)
      (nextChart A f tp start nextPort) bank ((Q-1)*ρ.factorization Q+1))

set_option maxHeartbeats 1000000 in
/-- The current anchored first reply already supplies the physical
cover and degree alignment needed to use the exact shortcut. -/
theorem afterAtDegreeAllSheets_eq_of_continued (hf : φ f = A.original.source)
    (ρ : ℕ) (bank : Banks K₂ n s m)
    (hBank : PrimaryAnchoredDrive.Anchored (nativeWord A 2 f) (chart A 2).zeta d
      (PrimaryFirstOwners.owner A tp) bank) :
    afterAtDegreeAllSheets A f tp start nextPort ρ (.inr bank) =
      afterAtDegree A f tp start nextPort ρ (.inr bank) := by
  let c₁ := nextChart A f tp start nextPort
  have ha : c₁.alpha = (chart A 3).alpha := rfl
  have hd (i : Fin m) : (bank i).2.d = d := (hBank i).2.2.1
  have hCover (i : Fin m) :
      φ (FinishedFieldHandoff.mapWord (PrimaryReachedOwner.scalar (tower A 2)) (bank i).2.cover) =
        source A 3 := by
    have h₀ : (bank i).2.cover = nativeWord A 2 f := (hBank i).1
    rw [h₀,nativeWord_step]
    exact nativeWord_exact A 3 f hf
  have HM := PrimaryReachedDrive.driveWindowAtCapAllSheets_eq (tower A 2) c₁ bank
    ((Q-1)*ρ.factorization Q+1) (chart A 3) (PrimaryWindowChart.tame A 3) ha hd hCover
  change Sum.inr (bank,PrimaryReachedDrive.driveWindowAtCapAllSheets (tower A 2) c₁ bank
      ((Q-1)*ρ.factorization Q+1)) =
    Sum.inr (bank,PrimaryReachedDrive.driveWindowAtCap (tower A 2) c₁ bank
      ((Q-1)*ρ.factorization Q+1))
  exact congrArg (fun x => Sum.inr (bank,x)) HM

end
end PrimaryPairWindow
end PrimeFieldFactorization.RiemannRoch
