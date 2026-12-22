module

public import FactorizationAlgebra.RetainedSignedOuterReturnPivot
public import FactorizationAlgebra.RetainedSignedOuterReturnBankF7

/-! The genuine alternate F7 returned quotient bank reaches the
ordered pivot basis. A separate bounded dense return-shaped input
exercises the reducer's collision branch numerically. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterReturnPivotF7
open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open SignedOuterReturnPivot

local instance signedOuterReturnPivotF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterReturnPivotF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterReturnPivotF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterReturnPivotF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "A" => k[X]
local notation "WA" => alternateRoundedSigned
local notation "ζ" => D.zeta
local notation "val" => SignedOuterReturnBank.readColumn D hsep h3

/-- Bounded arithmetic-only q² quotient-shaped input: 1+Y² and
Y² collide in the first two columns, while Y supplies the remaining
pivot. The six remaining columns are literally zero. -/
def collisionBank (ij : J × J) (row : J) (_ : Fin 1) : k :=
  if ij = (0,0) then
    if row = 0 ∨ row = 2 then 1 else 0
  else if ij = (0,1) then
    if row = 2 then 1 else 0
  else if ij = (0,2) then
    if row = 1 then 1 else 0
  else 0

def collisionShift : J → ℕ := ![0,1,2]

def collisionProbe : Option (ℕ × Vector Bool 3) :=
  match reduce collisionBank collisionShift with
  | .done out _ => some (out.loaded,Vector.ofFn fun i =>
      decide (denseCertificateRead (SignedOuterSeed.rows out i i) 0 ≠ 0))
  | .fuel _ | .guard _ _ => none

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem collision_probe : collisionProbe = some (9,#v[true,true,true]) := by decide +kernel

set_option maxHeartbeats 1800000 in
/-- The same actual previous return, selected dense numerator and
literal quotient cells feed the single ordered-basis run on F7. -/
theorem actual_first_return_pivot :
    ∃ (first : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (first,WA) ∧ first.roots = #v[1,6,1] ∧
      ∃ (cache : DensePivotRun.State k (2+1) _) (cr : Option ℕ)
        (prep : SignedOuterReducedMerge.Packet k (2+1) _ _)
        (den : SignedOuterDenominatorCursor.Packet k _ _)
        (bas : PreparedMergeBasis (WA-deckD WA)) (R : V) (g : Lfˣ)
        (pkt : SignedOuterDenseNumerator.Packet k (2+1) _ _)
        (bank : DensePivotRun.State k (2+1) _) (credit : ℕ),
        SignedOuterDenominatorCursor.cache fRows ζ left weights = .done cache cr ∧
        SignedOuterReducedMerge.consume fRows ζ left weights
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some prep ∧
        SignedOuterDenominatorCursor.consume fRows ζ left
          (SignedOuterDenominatorCursor.cache fRows ζ left weights)
          (SignedOuterCursor.run fRows ζ left weights) = some den ∧
        SignedOuterDenseNumerator.run fRows 1 ζ (SignedOuterInfinityMerge.sheets WA) prep den.denominator = some pkt ∧
        SignedOuterDenseNumerator.value F pkt = (g : Lf) ∧
        runPreparedMerge D (splitInfinity_primitive D) h3 hsep.squarefree (WA-deckD WA) bas = some (R,g) ∧
        consume fRows ζ pkt den.wordI left cache weights = .done bank credit ∧
        bank.loaded = 9 ∧ (∀ j, ShiftPivot weights (DensePivotIdeal.bankColumn bank j) j) ∧
        Submodule.span A (Set.range fun j => val (SignedOuterSeed.rows bank j)) =
          (effectiveAffineIdeal (roundedOrbitExponents R)).restrictScalars A := by
  obtain ⟨first,hfirst,hroot,cache,cr,prep,den,bas,R,g,pkt,hc,hp,hden,hpkt,hv,hR,_,_,hspan⟩ :=
    SignedOuterReturnBankF7.actual_first_return_bank
  obtain ⟨bank,credit,hbank,hl,_,hpiv,hspan',_⟩ :=
    reduce_exact D hsep h3 (fun i j => (SignedOuterReturnBank.consume fRows ζ pkt den.wordI left cache i j).1)
      weights (effectiveAffineIdeal (roundedOrbitExponents R)) (effectiveAffineIdeal_ne_bot _) hspan
  exact ⟨first,hfirst,hroot,cache,cr,prep,den,bas,R,g,pkt,bank,credit,hc,hp,hden,hpkt,hv,hR,hbank,hl,hpiv,hspan'⟩

end PrimeFieldFactorization.RiemannRoch.SignedOuterReturnPivotF7
