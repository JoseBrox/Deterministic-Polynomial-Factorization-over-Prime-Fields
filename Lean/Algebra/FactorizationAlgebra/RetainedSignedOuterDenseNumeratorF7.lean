module

public import FactorizationAlgebra.RetainedSignedOuterDenseNumerator
public import FactorizationAlgebra.RetainedSignedOuterDenseHermiteF7

/-! Replay the actual signed merge's selected coefficient packet on
the genuine alternate F7 divisor and on its separate named-sheet
control. Two small pure F7 kernel checks cover runtime emission. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterDenseNumeratorF7

open FirstMarkPositiveF7 FirstAlternateF7
open SignedOuterDenseNumerator
open StreamingPivotBankF7 (fRows left weights)
open SignedOuterInfinityMergeF7 (nonuniformControl)
open SignedOuterDenseHermiteF7 (identityRows smallRequirements)

local instance signedOuterDenseNumeratorF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterDenseNumeratorF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterDenseNumeratorF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterDenseNumeratorF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "ζ" => D.zeta
local notation "WA" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial

/-- Small actual bounded selector followed directly by its emitted
rows on the same numeric nonuniform requirements; no symbolic readback. -/
def selectedControl : Option (Vector (Vector k 2) 3 × Vector k 1) :=
  (SignedOuterDenseHermite.selectRows fRows 1 (2 : k) identityRows 0
    (fun _ => 1) smallRequirements).map fun sel =>
      let out := emit identityRows (fun _ => 1) sel (fun _ : Fin 1 => (1 : k))
      (Vector.ofFn (fun j => Vector.ofFn (out.rows j)),Vector.ofFn out.denominator)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem selected_control :
    selectedControl = some (#v[#v[1,0],#v[0,0],#v[0,0]],#v[1]) := by decide +kernel

/-- An independent mixed-width, nonconstant convolution: X² survives
and the two contributions at X cancel after the column summation. -/
def mixedRows : Fin 2 → Fin 2 → DenseMaskRow k 2 :=
  ![![![1,2],![0,0]],![![3,4],![5,0]]]

def mixedBox : Fin 2 → ℕ := ![2,1]

def mixedVector (a : CoeffIndex mixedBox) : k :=
  if a.1.val = 0 then if a.2.val = 0 then 6 else 1 else 2

def mixedDen : DenseMaskRow k 3 := ![3,0,1]

def mixedWords : Vector (Vector k 4) 2 × Vector k 3 :=
  let out := emit mixedRows mixedBox mixedVector mixedDen
  (Vector.ofFn (fun i => Vector.ofFn (out.rows i)),Vector.ofFn out.denominator)

theorem mixed_convolution :
    mixedWords = (#v[#v[5,0,2,0],#v[3,0,0,0]],#v[3,0,1]) := by decide +kernel

def replayed {u v w : ℕ} (W : V) (p : SignedOuterReducedMerge.Packet k (2+1) u v)
    (den : DenseMaskRow k w) (g : Lf) : Prop :=
  ∃ out, run fRows 1 ζ (SignedOuterInfinityMerge.sheets W) p den = some out ∧
    out.denominator = den ∧ value F out = g

private theorem replayed_selected {u v w : ℕ} (W : V) (p : SignedOuterReducedMerge.Packet k (2+1) u v)
    (den : DenseMaskRow k w) (g : Lf)
    (sel : CoeffIndex (SignedOuterInfinityMerge.width p den (SignedOuterInfinityMerge.sheets W)) → k)
    (hsel : SignedOuterDenseHermite.select fRows 1 ζ (SignedOuterInfinityMerge.sheets W) p den = some sel)
    (hg : hermiteCommonSection (F := F) (SignedOuterHermite.columns p) (φ den)
      (SignedOuterInfinityMerge.width p den (SignedOuterInfinityMerge.sheets W)) sel = g) :
    replayed W p den g :=
  ⟨_,run_of_selected fRows _ _ _ p den sel hsel,rfl,(emit_value F _ _ sel den).trans hg⟩

set_option maxHeartbeats 1400000 in
/-- The actual first alternate return supplies literal cursor replies
and the same selected vector. Decode its emitted packet to the actual g. -/
theorem first_issued_dense_numerator :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      ∃ (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
        (den : SignedOuterDenominatorCursor.Packet k _ _)
        (b : PreparedMergeBasis (WA-deckD WA)) (R : V) (g : Lfˣ),
        SignedOuterReducedMerge.consume fRows ζ left weights
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some prep ∧
        SignedOuterDenominatorCursor.consume fRows ζ left
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some den ∧
        replayed WA prep den.denominator (g : Lf) ∧
        runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree
          (WA-deckD WA) b = some (R,g) := by
  obtain ⟨first,hfirst,hroot,prep,den,b,R,g,sel,hprep,hden,hsel,hg,hR⟩ :=
    SignedOuterDenseHermiteF7.first_issued_dense_selected
  exact ⟨first,hfirst,hroot,prep,den,b,R,g,hprep,hden,
    replayed_selected WA prep den.denominator g sel hsel hg,hR⟩

set_option maxHeartbeats 1400000 in
/-- The actual finite input also works with the certified nonuniform
sheet perturbation. This is not a reached recurrent nonuniform W. -/
theorem first_issued_dense_numerator_nonuniform :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      ∃ (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
        (den : SignedOuterDenominatorCursor.Packet k _ _)
        (b : PreparedMergeBasis (nonuniformControl-deckD nonuniformControl)) (R : V) (g : Lfˣ),
        SignedOuterReducedMerge.consume fRows ζ left weights
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some prep ∧
        SignedOuterDenominatorCursor.consume fRows ζ left
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some den ∧
        replayed nonuniformControl prep den.denominator (g : Lf) ∧
        runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree
          (nonuniformControl-deckD nonuniformControl) b = some (R,g) := by
  obtain ⟨first,hfirst,hroot,prep,den,b,R,g,sel,hprep,hden,hsel,hg,hR⟩ :=
    SignedOuterDenseHermiteF7.first_issued_finite_dense_selected
  exact ⟨first,hfirst,hroot,prep,den,b,R,g,hprep,hden,
    replayed_selected nonuniformControl prep den.denominator g sel hsel hg,hR⟩

end PrimeFieldFactorization.RiemannRoch.SignedOuterDenseNumeratorF7
