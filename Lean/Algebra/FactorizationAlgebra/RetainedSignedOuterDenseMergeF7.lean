module

public import FactorizationAlgebra.RetainedSignedOuterDenseMerge
public import FactorizationAlgebra.RetainedSignedOuterIdealF7
public import FactorizationAlgebra.RetainedDenseMarkPhase

/-! The 27 literal pair-product rows made from the same genuine
alternate F7 survivors. The monic orbit of the neighbour sum is
authenticated proof-side; it is not asserted to be computed here. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance signedOuterDenseMergeF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance signedOuterDenseMergeF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance signedOuterDenseMergeF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance signedOuterDenseMergeF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial
local notation "W" => alternateRoundedSigned
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
local notation "τ" => galRestrict k[X] Kb Lf B σ

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

private theorem cubicComplement (I : Ideal B) :
    retainedDeckIdeal D (carriedNormPrefixIdeal D I 2) =
      retainedDeckIdeal D I * retainedDeckIdeal D (retainedDeckIdeal D I) := by
  have E : retainedDeckIdeal D (⊤ : Ideal B) = ⊤ := by
    unfold retainedDeckIdeal
    exact Ideal.map_top _
  have H : carriedNormPrefixIdeal D I 2 = I * retainedDeckIdeal D I := by
    change I * retainedDeckIdeal D (I * retainedDeckIdeal D ⊤) = _
    rw [E,Ideal.mul_top]
  rw [H]
  simp only [retainedDeckIdeal,Ideal.map_mul]

private theorem common_width (NS : k[X]) (coords : (J × J × J) → J → k[X]) :
    ∃ w : ℕ, NS.natDegree+1 ≤ w ∧ ∀ ij j, (coords ij j).natDegree+1 ≤ w := by
  let m := Finset.univ.sup fun z : (J × J × J) × J => (coords z.1 z.2).natDegree+1
  refine ⟨max (NS.natDegree+1) m,le_max_left _ _,fun ij j => ?_⟩
  have H : (coords ij j).natDegree+1 ≤ m :=
    Finset.le_sup (f := fun z : (J × J × J) × J => (coords z.1 z.2).natDegree+1)
      (Finset.mem_univ (ij,j))
  exact H.trans (le_max_right _ _)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1600000 in
/-- The selected port's actual survivor basis supplies all original
affine rows. Deck and product use those same columns, and the dense
division has no nonzero remainder before it reaches the true
existing signed-merge input ideal. This does not claim the 27
quotients are independent or that the merge is called. -/
theorem alternateFirstIssued_signedOuterDenseProducts :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some out ∧
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (out,W) ∧
      out.roots = #v[1,6,1] ∧
      ∃ ker, runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some ker ∧
        let rows := firstRoundedShiftedRows D hsep h3 0 out.unit ker
        let S := {i // rows i ≠ 0}
        ∃ (e : J ≃ S) (b : PreparedMergeBasis (-W)),
          (∀ i : J, (b i).val = (β).equivFun.symm (rows (e i).val)) ∧
          let I := effectiveAffineIdeal (roundedOrbitExponents W)
          let a := fun i : J => τ (b i).val
          let c := fun jk : J × J => a jk.1 * τ (a jk.2)
          let coords := fun ij : J × J × J => (β).equivFun (a ij.1*c ij.2)
          ∃ (NS : k[X]), NS.Monic ∧
            carriedNormPrefixIdeal D (I ⊔ retainedDeckIdeal D I) 3 = Ideal.span {algebraMap k[X] B NS} ∧
            ∃ (w : ℕ) (ns : DenseMaskRow k w) (G : (J × J × J) → J → DenseMaskRow k w),
              φ ns = NS ∧ (∀ ij j, φ (G ij j) = coords ij j) ∧
              let Q := signedOuterDenseQuotients ns G
              (∀ ij j, (signedOuterDenseDivCells ns G ij j).2 = (fun _ => 0)) ∧
              (∀ ij, algebraMap k[X] B NS * signedOuterDenseColumn (β) Q ij = a ij.1*c ij.2) ∧
              Submodule.span k[X] (Set.range (signedOuterDenseColumn (β) Q)) =
                (correctedAffineIdeal (-preparedPrincipalFinite (W-deckD W))).restrictScalars k[X] := by
  obtain ⟨out,hcall,hrun,hrts,ker,hker,e,b,hb,_,_⟩ := alternateFirstIssued_orbitPrincipal
  refine ⟨out,hcall,hrun,hrts,ker,hker,e,b,hb,?_⟩
  let I := effectiveAffineIdeal (roundedOrbitExponents W)
  let Jd := retainedDeckIdeal D I
  let WI := W ⊓ deckD W
  let a := fun i : J => τ (b i).val
  let c := fun jk : J × J => a jk.1 * τ (a jk.2)
  let coords := fun ij : J × J × J => (β).equivFun (a ij.1*c ij.2)
  have HI := (cubicGradeTwo_integralBasis_span W b).trans
    (congrArg (fun H : Ideal B => H.restrictScalars k[X]) (roundedTraceInput_ideal W wAffine))
  have HJ : Submodule.span k[X] (Set.range a) = Jd.restrictScalars k[X] :=
    signedOuter_deckColumns_span D I _ HI
  have HK := signedOuter_deckColumns_span D Jd a HJ
  have HT : Submodule.span k[X] (Set.range c) =
      (retainedDeckIdeal D (carriedNormPrefixIdeal D I 2)).restrictScalars k[X] :=
    (signedOuter_productColumns_span _ _ a _ HJ HK).trans
      (congrArg (fun H : Ideal B => H.restrictScalars k[X]) (cubicComplement I).symm)
  have hWI (p : P) : 0 ≤ WI (.inl p) :=
    le_min (wAffine p) (carriedNormPrefixDeck_nonnegative D W wAffine 1 p)
  obtain ⟨NS,hmS,hS⟩ := signedOuter_carriedPrincipal D h3 hsplit hsep (I ⊔ Jd) WI
    (signedOuter_carriedSumIdeal D I W rfl) hWI
  obtain ⟨w,hwNS,hwG⟩ := common_width NS coords
  let ns := denseMarkResize (roundedHasseDense NS) w
  let G := fun ij (j : J) => denseMarkResize (roundedHasseDense (coords ij j)) w
  have hns : φ ns = NS :=
    (denseMarkResize_pad (roundedHasseDense NS) hwNS).trans (roundedHasseDense_exact NS)
  have hRows (ij : J × J × J) (j : J) : φ (G ij j) = coords ij j :=
    (denseMarkResize_pad (roundedHasseDense (coords ij j)) (hwG ij j)).trans (roundedHasseDense_exact _)
  have hG (ij : J × J × J) : signedOuterDenseColumn (β) G ij = a ij.1*c ij.2 := by
    unfold signedOuterDenseColumn
    rw [funext (hRows ij)]
    exact LinearEquiv.symm_apply_apply (β).equivFun (a ij.1*c ij.2)
  have hNS' : carriedNormPrefixIdeal D (I ⊔ Jd) 3 = Ideal.span {algebraMap k[X] B (φ ns)} :=
    hS.trans (congrArg (fun z : k[X] => Ideal.span {algebraMap k[X] B z}) hns.symm)
  have hm' : (φ ns).Monic := hns.symm ▸ hmS
  obtain ⟨hr,he,hspan⟩ := signedOuterDenseMergeProducts_exact (w := w)
    D hsep h3 hp hsplit I W rfl wAffine ns hm' hNS' a c HJ HT G hG
  refine ⟨NS,hmS,hS,w,ns,G,hns,hRows,hr,fun ij => ?_,hspan⟩
  exact (congrArg (fun z : k[X] => algebraMap k[X] B z *
    signedOuterDenseColumn (β) (signedOuterDenseQuotients ns G) ij) hns.symm).trans (he ij)


end

local instance signedOuterDenseControlPrime : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Independent literal dense-cell check: dividing the product of
X−2 and X+3 returns X+3 and zero remainder. Perturbing its constant
coefficient by one leaves remainder one. This is separate from
the proof-side choice of NS for the same-issued control above. -/
theorem signedOuterDenseF7_divCell :
    let ns : DenseMaskRow k 4 := ![5,1,0,0]
    let good := signedOuterDenseDivCells ns (fun (_ : Unit) (_ : Fin 3) => ![1,1,1,0]) () 0
    let bad := signedOuterDenseDivCells ns (fun (_ : Unit) (_ : Fin 3) => ![2,1,1,0]) () 0
    (∀ i : Fin 4, good.1 i = (![3,1,0,0] : DenseMaskRow k 4) i ∧ good.2 i = 0) ∧
      (∀ i : Fin 4, bad.2 i = (![1,0,0,0] : DenseMaskRow k 4) i) := by
  dsimp only
  constructor <;> intro i <;> fin_cases i <;> decide

end PrimeFieldFactorization.FirstAlternateF7
