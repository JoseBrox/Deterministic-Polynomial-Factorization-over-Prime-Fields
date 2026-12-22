module

public import FactorizationAlgebra.RetainedSignedOuterDenseHermite
public import FactorizationAlgebra.RetainedSignedOuterInfinityMergeF7

/-! The genuine alternate first F7 run, whose finite columns and
denominator also serve the controlled nonuniform signed W input.
A separate small dense identity-basis test makes the zero-row and
original-order multiplier behavior executable without a cover field. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterDenseHermiteF7

open FirstMarkPositiveF7 FirstAlternateF7
open SignedOuterDenseHermite
open StreamingPivotBankF7 (fRows left weights)
open SignedOuterInfinityMergeF7 (nonuniformControl)

local instance signedOuterDenseHermiteF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterDenseHermiteF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterDenseHermiteF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterDenseHermiteF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "WA" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial

/-- Bounded, separately specified control: the identity power
basis has two zero rows in its first column. Those rows must not
raise its pole height, even though their recorded weights are 1,2. -/
def identityRows (i j : J) (_ : Fin 1) : k := if i = j then 1 else 0

def smallTable : HermiteJetTables k 3 3 := tables fRows 1 (2 : k) identityRows

theorem zero_rows_ignored :
    smallTable.height 0 = 0 ∧ smallTable.weight 0 2 = 2 ∧
    smallTable.colRev 0 2 0 = 0 ∧
    smallTable.colRev 0 0 0 = 1 ∧ smallTable.colRev 0 0 1 = 0 ∧
    smallTable.radicand 2 = 6 ∧ smallTable.radicand 4 = 0 ∧
    smallTable.phase 2 = 2 := by decide +kernel

def smallRequirements : J → ℤ :=
  SignedOuterInfinityMerge.requirements (fun _ : Fin 1 => (1 : k)) ![(-1),0,-2]

def smallSelected : Option (Vector k 3) :=
  (selectRows fRows 1 (2 : k) identityRows 0 (fun _ => 1) smallRequirements).map
    (fun u => Vector.ofFn fun i => u ⟨i,0⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem small_selected :
    smallRequirements 0 = -3 ∧ smallRequirements 2 = 0 ∧
    smallSelected = some #v[1,0,0] := by decide +kernel

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 1400000 in
/-- Not an interpreter claim about the full prior finite cursor.
The actual alternate first returned run and its literal two finite
replies supply the exact coefficients. On the certified nonuniform
control, the dense selector returns the vector whose readback is the
same reached reference g, with no second solver and no independent
vector hypothesis. -/
theorem first_issued_finite_dense_selected :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      ∃ (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
        (den : SignedOuterDenominatorCursor.Packet k _ _)
        (b : PreparedMergeBasis (nonuniformControl-deckD nonuniformControl)) (R : V) (g : Lfˣ)
        (sel : CoeffIndex (SignedOuterInfinityMerge.width prep den.denominator
          (SignedOuterInfinityMerge.sheets nonuniformControl)) → k),
        SignedOuterReducedMerge.consume fRows ζ left weights
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some prep ∧
        SignedOuterDenominatorCursor.consume fRows ζ left
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some den ∧
        select fRows 1 ζ (SignedOuterInfinityMerge.sheets nonuniformControl)
          prep den.denominator = some sel ∧
        hermiteCommonSection (F := F) (SignedOuterHermite.columns prep) (φ den.denominator)
          (SignedOuterInfinityMerge.width prep den.denominator (SignedOuterInfinityMerge.sheets nonuniformControl))
          sel = (g : Lf) ∧
        runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree
          (nonuniformControl-deckD nonuniformControl) b = some (R,g) := by
  obtain ⟨first,hfirst,hroot,prep,den,b,R,g,hprep,hden,_,_,hg,hR,_⟩ :=
    SignedOuterInfinityMergeF7.first_issued_finite_nonuniform_control
  have E := (read_eq fRows fRows_exact 1 ζ nonuniformControl prep den.denominator).trans hg
  cases hs : select fRows 1 ζ (SignedOuterInfinityMerge.sheets nonuniformControl) prep den.denominator with
  | none => rw [hs] at E; contradiction
  | some sel =>
    rw [hs,Option.map_some] at E
    exact ⟨first,hfirst,hroot,prep,den,b,R,g,sel,hprep,hden,hs,Option.some.inj E,hR⟩

set_option maxHeartbeats 1400000 in
/-- The same dense selector also reaches the old merge's exact selected
section on the unmodified divisor of the actual alternate first run. -/
theorem first_issued_dense_selected :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      ∃ (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
        (den : SignedOuterDenominatorCursor.Packet k _ _)
        (b : PreparedMergeBasis (WA-deckD WA)) (R : V) (g : Lfˣ)
        (sel : CoeffIndex (SignedOuterInfinityMerge.width prep den.denominator
          (SignedOuterInfinityMerge.sheets WA)) → k),
        SignedOuterReducedMerge.consume fRows ζ left weights
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some prep ∧
        SignedOuterDenominatorCursor.consume fRows ζ left
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some den ∧
        select fRows 1 ζ (SignedOuterInfinityMerge.sheets WA) prep den.denominator = some sel ∧
        hermiteCommonSection (F := F) (SignedOuterHermite.columns prep) (φ den.denominator)
          (SignedOuterInfinityMerge.width prep den.denominator (SignedOuterInfinityMerge.sheets WA))
          sel = (g : Lf) ∧
        runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree
          (WA-deckD WA) b = some (R,g) := by
  obtain ⟨first,hfirst,hroot,prep,den,b,R,g,hprep,hden,_,hg,hR⟩ :=
    SignedOuterPivotBoxF7.first_issued_pivot_box
  have H := SignedOuterInfinityMerge.requirements_uniform den.denominator
    (SignedOuterInfinityMerge.sheets WA) (-1) alternateRoundedSigned_infinity
  have hr : SignedOuterInfinityMerge.run 1 ζ WA prep den.denominator =
      SignedOuterPivotBox.run (F := F) 1 ζ prep den.denominator := by
    unfold SignedOuterInfinityMerge.run SignedOuterPivotBox.run SignedOuterInfinityMerge.width SignedOuterPivotBox.width
    rw [H]
  have E := (read_eq fRows fRows_exact 1 ζ WA prep den.denominator).trans (hr.trans hg)
  cases hs : select fRows 1 ζ (SignedOuterInfinityMerge.sheets WA) prep den.denominator with
  | none => rw [hs] at E; contradiction
  | some sel =>
    rw [hs,Option.map_some] at E
    exact ⟨first,hfirst,hroot,prep,den,b,R,g,sel,hprep,hden,hs,Option.some.inj E,hR⟩

end PrimeFieldFactorization.RiemannRoch.SignedOuterDenseHermiteF7
