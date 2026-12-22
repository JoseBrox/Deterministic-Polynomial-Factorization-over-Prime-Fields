module

public import FactorizationAlgebra.RetainedTerminalDenseAggregate
public import FactorizationAlgebra.RetainedTerminalRoundedDenominatorF7

/-! The genuine alternate first return contributes its original finite
bank and signed sheets. The repeated-component test is an exact
product control, not a second distinct mark or a full reached tower. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.TerminalDenseAggregateF7

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open TerminalDenseAggregate

local instance terminalDenseAggregateF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance terminalDenseAggregateF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance terminalDenseAggregateF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance terminalDenseAggregateF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "WA" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial

def firstPacket : Packet k (2+1) := ⟨7,left,fun _ => -1⟩

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

theorem firstPacket_auth : Authentic D hsep h3 firstPacket WA := by
  constructor
  · have H (i : J) : SignedOuterReturnBank.readColumn D hsep h3 (left i) =
        DensePivotIdealF7.original i := DenseOrbitStageF7.actual_left_value i
    change Submodule.span k[X] (Set.range fun i => SignedOuterReturnBank.readColumn D hsep h3 (left i)) = _
    rw [funext H]
    exact DensePivotIdealF7.original_span
  · exact fun j => (alternateRoundedSigned_infinity j).symm

private theorem first_affine (p : P) : 0 ≤ WA (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

set_option maxHeartbeats 2500000 in
/-- Single-component when the supplied family has length one; the
unchanged terminal consumer sees exactly its original bank and c. -/
theorem actual_first_component :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3) (out : TerminalCorrectedBank.Packet k (2+1) _ _),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      run fRows weights 0 (fun _ => firstPacket) = some firstPacket ∧
      TerminalCorrectedBank.prepare fRows ζ firstPacket.cols weights = some out ∧
      prepareReached fRows ζ weights 0 (fun _ => firstPacket) = some ⟨firstPacket,out⟩ ∧
      φ out.denominator = normalize alternateNextNormPolynomial ∧
      (∀ j : J, firstPacket.sheets j = WA (.inr j)) := by
  obtain ⟨first,_,_,hr,hroots,hNo,_,_,hDen,_,_,_⟩ :=
    TerminalRoundedDenominatorF7.actual_first_component
  obtain ⟨p,out,_,hp,_,hout,hreached,hden,_,_⟩ :=
    prepare_exact D hsep h3 FirstMarkPositiveF7.hp (by decide) hsplit fRows fRows_exact weights 0
      (fun _ => firstPacket) (fun _ => WA) (fun _ => firstPacket_auth)
      (fun _ => first_affine) (fun _ => hNo)
  have he : firstPacket = p := Option.some.inj hp
  subst p
  have hsum : (∑ _ : Fin (0+1), WA) = WA := Fin.sum_univ_one (fun _ => WA)
  rw [hsum] at hden
  exact ⟨first,out,hr,hroots,rfl,hout,hreached,hden.trans hDen,firstPacket_auth.sheets⟩

/-- Two copies of the genuine first component as a product regression.
This deliberately does not assert two different first-mark returns. -/
theorem real_component_square :
    ∃ p, run fRows weights 1 (fun _ => firstPacket) = some p ∧
      Authentic D hsep h3 p (WA+WA) ∧
      (∀ j : J, ShiftPivot weights (DensePivotCancel.reveal (p.cols j)) j) ∧
      ∀ j : J, p.sheets j = -2 := by
  obtain ⟨p,hp,ha,hord⟩ := run_exact D hsep h3 fRows fRows_exact weights 1
    (fun _ => firstPacket) (fun _ => WA) (fun _ => firstPacket_auth) (fun _ => first_affine)
  have hsum : (∑ _ : Fin (1+1), WA) = WA+WA := Fin.sum_univ_two (fun _ => WA)
  rw [hsum] at ha
  exact ⟨p,hp,ha,hord (by decide),fun j => by
    simp only [ha.sheets,add_apply,alternateRoundedSigned_infinity]; decide⟩

/-- A separate bounded numeric product: X·(X+1) in the two ordered
slots and two independent signed sheet sums. -/
def numericInput (side : Fin 2) : Packet k 2 :=
  ⟨2,fun j i k => if i = j then if k = 1 then 1 else if side = 0 then 0 else 1 else 0,
    if side = 0 then ![1,-2] else ![-3,4]⟩

def numericOutput : Option (ℕ × List (List (List k)) × List ℤ) :=
  (run (![0,1] : Fin 2 → k) (fun i : Fin 2 => i.val) 1 numericInput).map fun p =>
    (p.width,List.ofFn fun j : Fin 2 => List.ofFn fun i : Fin 2 =>
      List.ofFn fun n : Fin 4 => denseCertificateRead (p.cols j i) n.val,
      List.ofFn p.sheets)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 5000000 in
theorem numeric_product :
    numericOutput =
      some (7,[[[0,1,1,0],[0,0,0,0]],[[0,0,0,0],[0,1,1,0]]],[-2,2]) := by
  decide +kernel

end PrimeFieldFactorization.RiemannRoch.TerminalDenseAggregateF7
