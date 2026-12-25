import FactorizationAlgebra.RetainedReachedAllSheetLeading

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace FirstPairReceive

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {n s m : ℕ}

omit [Fintype K] in
/-- The literal observed receiver already certifies its continued
banks via its same seal; no comparison against a second solve. -/
theorem runObserved_anchored (c : MountedOwnerLoop.Chart K n s m)
    (observed : Option (MountedOwnerNormalize.Reply K n c.F))
    (bank : MountedOwnerLoop.Banks K n s m)
    (h : runObserved c observed = some (.inr bank)) :
    PrimaryAnchoredDrive.Anchored c.cover c.zeta c.d c.owner bank := by
  obtain ⟨o,_,hO⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r,_,hR⟩ := Option.bind_eq_some_iff.mp hO
  cases r with
  | widthSplit _ _ _ => cases hR
  | rank _ _ _ _ _ _ => cases hR
  | homogenizer _ _ _ _ _ => cases hR
  | empty _ => cases hR
  | continued w _ _ data =>
    obtain ⟨b,hb,he⟩ := Option.map_eq_some_iff.mp hR
    cases he
    exact PrimaryAnchoredDrive.batch_anchored c _ w data bank hb

theorem runGradeZero_anchored (c : MountedOwnerLoop.Chart K n s m)
    (p cardK d₀ : ℕ) (I : GradeZeroIngress c cardK d₀)
    (bank : MountedOwnerLoop.Banks K n s m)
    (h : runGradeZeroAtDegree c p cardK d₀ I = some (.inr bank)) :
    PrimaryAnchoredDrive.Anchored c.cover c.zeta c.d c.owner bank :=
  runObserved_anchored c _ bank h

end FirstPairReceive

namespace PrimaryPairWindow

noncomputable section

open PrimaryWindowChart (Coeff chart nativeWord tower)
open MountedOwnerLoop (Banks Chart)
variable {p n d s m : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
local notation "Q" => (n+1)
local notation "φ" => denseCertificatePolynomial
attribute [local instance] primaryPairOldEq primaryPairOldFintype

variable (f : DenseMaskRow (ZMod p) s) (tp : Fin m → K₀) (start : Fin m)
variable (hE : 1 < orderOf (p : ZMod (n+1)))
variable (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) (n+1))
variable (nextPort : RetainedScalarRootPort (Coeff A 3) (n+1))

set_option maxHeartbeats 1000000 in
/-- Only the measured first-to-next caller bypasses the outer cap
guard. The actual solver still uses the cap and chooses next versus
terminal with the original strict comparison. -/
def afterAtMeasuredAllSheets (ρ : ℕ) (r : MountedOwnerLoop.Reply (PrimaryFirstWindow.Coefficient A) n s m) :
    Result A f tp start nextPort :=
  match r with
  | .inl stop => .inl stop
  | .inr bank => .inr (bank,PrimaryReachedDrive.driveAtAllSheets (tower A 2)
      (nextChart A f tp start nextPort) bank 3 ((Q-1)*ρ.factorization Q+1))

set_option maxHeartbeats 1600000 in
/-- The measured degree and certified first receive are unchanged.
Only on a continued reply does this sibling use the certified
all-sheet read on the scheduled next chart. -/
def runCertifiedAllSheets (hf : φ f = A.original.source) : Option (Result A f tp start nextPort) :=
  let c₀ : Chart (PrimaryFirstWindow.Coefficient A) n s m := firstChart A f tp start hE fallback
  let ρ := denseMaskDegree c₀.cover
  (FirstPairReceive.runGradeZeroAtDegree c₀ p (cardWord p n) ρ
    (firstIngress A f tp start hE fallback hf)).map (afterAtMeasuredAllSheets A f tp start nextPort ρ)

set_option maxHeartbeats 1800000 in
/-- The literal first seal supplies the alignment. No product
certificate for the label list or second first solve is required. -/
theorem runCertifiedAllSheets_eq (hf : φ f = A.original.source) :
    runCertifiedAllSheets A f tp start hE fallback nextPort hf =
      runCertified A f tp start hE fallback nextPort hf := by
  let c : Chart (PrimaryFirstWindow.Coefficient A) n s m := firstChart A f tp start hE fallback
  let ρ := denseMaskDegree c.cover
  let I : FirstPairReceive.GradeZeroIngress c (cardWord p n) ρ :=
    firstIngress A f tp start hE fallback hf
  let a := FirstPairReceive.runGradeZeroAtDegree c p (cardWord p n) ρ I
  change a.map (afterAtMeasuredAllSheets A f tp start nextPort ρ) =
    a.map (afterAtDegree A f tp start nextPort ρ)
  cases h : a with
  | none => rfl
  | some reply =>
    cases reply with
    | inl stop => rfl
    | inr bank =>
      have hA := FirstPairReceive.runGradeZero_anchored c p (cardWord p n) ρ I bank h
      have hBank : PrimaryAnchoredDrive.Anchored (nativeWord A 2 f) (chart A 2).zeta d
          (PrimaryFirstOwners.owner A tp) bank := hA
      have hρ : ρ = Q*d := I.width.trans (PrimaryWindowChart.degree A 2)
      have hCap : 3 ≤ (Q-1)*ρ.factorization Q+1 := by
        rw [hρ]
        change 3 ≤ n*(Q*d).factorization Q + 1
        have hq : Nat.Prime Q := Fact.out
        have hValue : 1 ≤ (Q*d).factorization Q :=
          (hq.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hq.ne_zero A.original.degree_pos.ne')).mp
            (by simpa only [pow_one] using dvd_mul_right Q d)
        have hSize : 2 ≤ n := by
          obtain ⟨k,hk⟩ := A.original.odd
          have := hq.one_lt
          omega
        have hMul := Nat.mul_le_mul_left n hValue
        rw [Nat.mul_one] at hMul
        omega
      have HE : afterAtMeasuredAllSheets A f tp start nextPort ρ (.inr bank) =
          afterAtDegreeAllSheets A f tp start nextPort ρ (.inr bank) := by
        let c₁ := nextChart A f tp start nextPort
        change Sum.inr (bank,PrimaryReachedDrive.driveAtAllSheets (tower A 2) c₁ bank 3
            ((Q-1)*ρ.factorization Q+1)) =
          Sum.inr (bank,PrimaryReachedDrive.driveWindowAtCapAllSheets (tower A 2) c₁ bank
            ((Q-1)*ρ.factorization Q+1))
        unfold PrimaryReachedDrive.driveWindowAtCapAllSheets
        rw [ite_eq_left (show 3 ≤ 2+1 ∧ 2+1 ≤
          (Q-1)*ρ.factorization Q+1 from ⟨by decide,hCap⟩)]
      exact congrArg some (HE.trans
        (afterAtDegreeAllSheets_eq_of_continued A f tp start nextPort hf ρ bank hBank))

end
end PrimaryPairWindow
end PrimeFieldFactorization.RiemannRoch
