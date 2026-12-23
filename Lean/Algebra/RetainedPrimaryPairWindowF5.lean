module

public import FactorizationAlgebra.RetainedPrimaryPairWindow
public import RetainedFirstPairReceiveF5

/-! X³−X on the literal primary chart for p=5 and q=3. The first
coefficient field has 25 elements; a selected bank enters a strict
next window, not a second first callback on those same labels. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryPairWindowF5
noncomputable section

open FirstNativePhaseF5 (k exact_order exact_window exact_card deck_exists)
open FirstPairAssemblyF5 (original base_product tp he)
open PrimaryPairWindow
open PrimaryWindowChart (Coeff chart source tower)
local instance primaryWindowFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance primaryWindowThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "B" => FirstNativePhaseF5.E
local notation "φ" => denseCertificatePolynomial

/-- In F25 the full 3-primary order is three. The two retained
carrier words coincide in this fixture, for this checked reason. -/
def input (ζ : B) (hζ : IsPrimitiveRoot ζ 3) : PrimaryFirstWindow.Input 5 2 1 B := by
  refine ⟨original ζ hζ,ζ,?_⟩
  let : Fintype B := Fintype.ofFinite B
  have hcard : Nat.card B = 25 := Nat.card_eq_fintype_card.trans exact_card
  change IsPrimitiveRoot ζ (3 ^ (Nat.card B - 1).factorization 3)
  rw [hcard]
  have heq : (3 : ℕ) ^ (25-1).factorization 3 = 3 := by decide +kernel
  exact heq.symm ▸ hζ

def row (A : PrimaryFirstWindow.Input 5 2 1 B) : DenseMaskRow (PrimaryFirstWindow.Coefficient A) 4 := ![0,-1,0,1]

theorem row_exact (ζ : B) (hζ : IsPrimitiveRoot ζ 3) : φ (row (input ζ hζ)) = source (input ζ hζ) 2 := by
  let A := input ζ hζ
  change φ (row A) = (X^3-X : k[X]).map (algebraMap k (PrimaryFirstWindow.Coefficient A))
  rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X]
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [row,← C_mul_X_pow_eq_monomial]
  ring

/-- Proof-only reference port for cases not computed by the first
native policy. The proof does not evaluate the next port. -/
def reference {K : Type} [Field K] : RetainedScalarRootPort K 3 := by
  classical
  refine ⟨fun c => if h : ∃ b : K, b^3 = c then some h.choose else none,?_,?_⟩
  · intro c b h
    split at h <;> rename_i hh
    · rw [← Option.some.inj h]
      exact hh.choose_spec
    · cases h
  · intro c _ h
    exact ⟨h.choose,dite_eq_left h⟩

theorem actual_depths (ζ : B) (hζ : IsPrimitiveRoot ζ 3) :
    let A := input ζ hζ
    cardWord 5 2 = 25 ∧
      PrimaryCoefficientHandoff.depth 5 3 2 = 0 ∧ PrimaryCoefficientHandoff.depth 5 3 3 = 1 ∧
      PrimaryReachedDrive.windowCap (tower A 2) (nextChart A (row A) tp 0 reference).cover = 3 := by
  let A := input ζ hζ
  have hCard : cardWord 5 2 = 25 := by rw [cardWord,exact_window]; decide
  have hCover : φ (nextChart A (row A) tp 0 reference).cover = source A 3 := by
    let S := PrimaryReachedOwner.scalar (tower A 2)
    let w : Fin 4 → PrimaryReachedOwner.Old (tower A 2) := row A
    exact (FinishedFieldHandoff.word_polynomial S w).trans
      ((congrArg (Polynomial.map S) (row_exact ζ hζ)).trans (PrimaryWindowChart.source_step A 2))
  refine ⟨hCard,?_,?_,?_⟩
  · change LevelPairWindow.depth 2 (orderOf (5 : ZMod 3)) 2 = 0
    rw [exact_order]; decide
  · change LevelPairWindow.depth 3 (orderOf (5 : ZMod 3)) 2 = 1
    rw [exact_order]; decide
  · change PrimaryReachedDrive.windowCap (tower A 2) (nextChart A (row A) tp 0 reference).cover = 3
    calc
      _ = (3-1)*(φ (nextChart A (row A) tp 0 reference).cover).natDegree.factorization 3+1 :=
        PrimaryReachedDrive.windowCap_exact (tower A 2) (nextChart A (row A) tp 0 reference).cover
      _ = 3 := by rw [hCover,PrimaryWindowChart.degree A 3]; decide +kernel

/-- Only the original rank/homogenizer split or an authentic first
seal is possible in the actual initialized fixture. -/
def Checked (A : PrimaryFirstWindow.Input 5 2 1 B) : MountedOwnerLoop.Reply (Coeff A 2) 2 4 3 → Prop
  | .inl (.rank _ _ a g c _) | .inl (.homogenizer _ a g c _) => MarkedOriginalSplit (source A 2) a g c
  | .inl _ => False
  | .inr bank =>
    PrimaryAnchoredDrive.Anchored (row A) (chart A 2).zeta 1 (PrimaryFirstOwners.owner A tp) bank

set_option maxHeartbeats 1300000 in
/-- Actual initialized first result and its exact downstream branch
on the strict prescribed next window. No selected tag or next
successful root/geometry is assumed or numerically claimed. -/
theorem actual_issued_route (ζ : B) (hζ : IsPrimitiveRoot ζ 3) :
    let A := input ζ hζ
    ∃ r, MountedOwnerLoop.first (firstChart A (row A) tp 0 he reference) = some r ∧
      Checked A r ∧
      run A (row A) tp 0 he reference reference = some (after A (row A) tp 0 reference r) := by
  let A := input ζ hζ
  let pol := FirstPairAssembly.compatiblePolicy (p := 5) (by decide : (2+1).Prime) he
    (reference (K := Coeff A 2))
  have hp : A.original.source.map (algebraMap k B) = ∏ j, (X-C (tp j)) := base_product
  have hrw := run_exact A (row A) tp 0 he reference reference (row_exact ζ hζ) (by decide) hp
  obtain ⟨r,hOld,hExact⟩ := PrimaryFirstOwners.first_issued A tp pol (row A) (row_exact ζ hζ) (by decide) hp 0
  change MountedOwnerLoop.first (firstChart A (row A) tp 0 he reference) = some r at hOld
  refine ⟨r,hOld,?_,by rw [hrw,hOld]; rfl⟩
  cases r with
  | inl stop => cases stop <;> exact hExact
  | inr b => exact PrimaryAnchoredDrive.first_anchored _ b hOld

theorem actual_deck_route :
    ∃ ζ : B, ∃ hζ : IsPrimitiveRoot ζ 3,
      let A := input ζ hζ
      ∃ r, MountedOwnerLoop.first (firstChart A (row A) tp 0 he reference) = some r ∧
        Checked A r ∧
        run A (row A) tp 0 he reference reference = some (after A (row A) tp 0 reference r) := by
  obtain ⟨ζ,hζ⟩ := deck_exists
  exact ⟨ζ,hζ,actual_issued_route ζ hζ⟩

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPairWindowF5
