module

public import FactorizationAlgebra.RetainedFirstRoundedCubicGeometry
public import FactorizationAlgebra.RetainedFirstRoundedCubicGradeTwoF7

/-! All nine cubic columns of the real first-issued F7 unit, its own
rounded elimination, and the unchanged W. The packet packs all three
width and leading families without running a subsequent norm solve. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.CubicGeometryF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance cubicGeometryF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance cubicGeometryF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance cubicGeometryF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance cubicGeometryF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem firstRoundedF7_actual_cubicAllGrades :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (_hroot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let c := firstRoundedReadDen (out.unit : Lf)
      let M := firstRoundedCommonModulus (q := (2+1)) c (0 : k)
      let W := postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht (firstRamificationLift hsep 0 ht) out.unit
      ∃ (eliminated : FirstPassKernel k (firstRoundedSize (2+1) M.natDegree)),
        runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some eliminated ∧
        runFirstMarkPostNorm D hsep h3 port tp F_prod hp
          NextNormTargetF7.targetFixtureMark = some (out,W) ∧
        let G := firstRoundedShiftedRows D hsep h3 0 out.unit eliminated
        let m := firstRoundedPivotPole (2+1) eliminated.pivots
        let S := {i // G i ≠ 0}
        ∃ (e : Fin (2+1) ≃ S) (b : PreparedMergeBasis (-W))
          (p : ∀ j : Fin (2+1), CubicNormGradeGeometry D hsep W j),
          let g := roundedCubicOrbitGcd D hsep h3 (fun i => (b i).val)
          let w₁ := fun i : Fin (2+1) => firstRoundedWidthFromPivot (d := 1) m (G (e i).val)
          let v := fun i j : Fin (2+1) => (infinityLeading 1 (G (e i).val)).eval (D.alpha j)
          (∀ i : Fin (2+1), (b i).val = (affineMonomialBasis D.zeta
              (splitInfinity_primitive D) h3 hsep.squarefree).equivFun.symm (G (e i).val)) ∧
            (∀ i : Fin (2+1),
              (p 0).column i = cubicGradeZeroColumn (F := F) i ∧
              (p 1).column i = issuedMergeTraceAdjColumn D h3 hsep.squarefree (-W) b i ∧
              (p 2).column i = cubicGradeTwoColumn D g (b i).val ∧
              (p 0).width i = i.val ∧ (p 1).width i = w₁ i ∧ (p 2).width i = 2-w₁ i) ∧
            (∀ i j : Fin (2+1),
              (p 0).leading i j = (D.alpha j^i.val)⁻¹ / ((2+1 : ℕ) : k) ∧
              (p 1).leading i j = cubicGradeOneLeading v i j ∧
              (p 2).leading i j = v i (j-2) / (((2+1 : ℕ) : k)*(D.alpha j)^2)) ∧
            ∀ j : Fin (2+1), ∃ basis : Module.Basis (Fin (2+1)) k[X]
              ↥(affineIdealModule (correctedAffineIdeal (normFiniteRequirement D W hsep j.val))),
              ∀ i, affineIdealFractionBasis basis
                (affineNegativeDenominator (normFiniteRequirement D W hsep j.val)) i = (p j).column i := by
  obtain ⟨out,hroot,A₀,hOut,hTable,hCRT,hUnit,hWrap,hG,hA,hpos,hdeg,hfin⟩ := composed_success
  obtain ⟨kernel,hkernel,_⟩ := runFirstRoundedIssuedKernel_exact D hsep h3 0 ht out.unit
  have H' : E-divD out.unit = A₀-deckD A₀ := by rw [hA]; abel
  have H : ∀ j : Fin (2+1), (E-divD out.unit) (.inr j) = 0 := by
    intro j
    rw [H',sub_apply,coverPrincipalFinsuppDeck_apply]
    change A₀ (.inr j) - A₀ (.inr ((finRotate (2+1)).symm j)) = 0
    rw [hfin,hfin,sub_self]
  obtain ⟨e,b,p,hb,hCol,hLead⟩ :=
    firstRoundedIssued_cubicAllGrades D hsep h3 0 ht out.unit kernel hkernel H hsplit A₀ H'
  refine ⟨out,hroot,hOut,kernel,hkernel,?_,e,b,p,hb,?_,hLead,?_⟩
  · unfold runFirstMarkPostNorm
    change (runFirstMarkRootedN4 D hsep 0 ht port tp F_prod hp).map _ = _
    rw [hOut]
    rfl
  · intro i
    simpa only [Nat.mul_one] using hCol i
  · intro j
    exact cubicNormGradeGeometry_canonical_values D hsep _ j (p j)

end
end PrimeFieldFactorization.CubicGeometryF7
