module

public import FactorizationAlgebra.RetainedFirstRoundedPivotProduct
public import FactorizationAlgebra.RetainedNextNormTargetFixture

/-! The genuine F7 first N4 return and its own checked elimination
recover the unchanged rounded divisor and its finite generator product.
No numerical pivot count or later successful solve is asserted. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.FirstRoundedPivotProductF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance firstRoundedPivotProductF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance firstRoundedPivotProductF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance firstRoundedPivotProductF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance firstRoundedPivotProductF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem firstRoundedF7_actual_pivotProduct :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (_hroot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let c := firstRoundedReadDen (out.unit : Lf)
      let M := firstRoundedCommonModulus (q := (2+1)) c (0 : k)
      let Z := postNormOrbitMaximum D (E-coverPrincipalFinsupp D out.unit)
      let W := postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht E out.unit
      ∃ (eliminated : FirstPassKernel k (firstRoundedSize (2+1) M.natDegree)),
        runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some eliminated ∧
        (eliminated.pivots : ℤ) = splitCoverDivisorDegree Z ∧
        (runFirstMarkPostNorm D hsep h3 port tp F_prod hp
          NextNormTargetF7.targetFixtureMark = some (out,W)) ∧
        let m := firstRoundedPivotPole (2+1) eliminated.pivots
        let r := firstRoundedPivotPadding (2+1) eliminated.pivots
        let iFin := effectiveAffineIdeal (roundedOrbitExponents (W +
          m • baseInfinityPullback D h3 (splitInfinity_primitive D)))
        0 ≤ m ∧ r < 3 ∧ (∀ j : Fin (2+1), W (.inr j) = -m) ∧
        iFin = effectiveAffineIdeal (roundedOrbitExponents Z) * (markedAffineCenter hsep 0 ht).asIdeal^r ∧
        Submodule.span k[X] (Set.range (firstRoundedIssuedProductGenerators D hsep h3 0 out.unit eliminated)) =
          iFin.restrictScalars k[X] := by
  obtain ⟨out,hroot,A₀,hOut,hTable,hCRT,hUnit,hWrap,hG,hA,hpos,hdeg,hfin⟩ := composed_success
  obtain ⟨kernel,hkernel,_⟩ := runFirstRoundedIssuedKernel_exact D hsep h3 0 ht out.unit
  have H : ∀ j : Fin (2+1), (E-divD out.unit) (.inr j) = 0 := by
    intro j
    rw [hA]
    have H' : E - (E - (A₀ - deckD A₀)) = A₀ - deckD A₀ := by abel
    rw [H',sub_apply,coverPrincipalFinsuppDeck_apply]
    change A₀ (.inr j) - A₀ (.inr ((finRotate (2+1)).symm j)) = 0
    rw [hfin,hfin,sub_self]
  have hcount := firstRoundedIssuedKernel_pivots_degree D hsep h3 0 ht out.unit kernel hkernel H
  obtain ⟨_,_,hm,hr,_,_,hinf⟩ :=
    firstRoundedIssuedKernel_pivotPacket D hsep h3 0 ht out.unit kernel hkernel H
  obtain ⟨hprod,hspan⟩ :=
    firstRoundedIssuedProductGenerators_span D hsep h3 0 ht out.unit kernel hkernel H
  refine ⟨out,hroot,hOut,kernel,hkernel,hcount,?_,hm,hr,hinf,hprod,hspan⟩
  unfold runFirstMarkPostNorm
  change (runFirstMarkRootedN4 D hsep 0 ht port tp F_prod hp).map _ = _
  rw [hOut]
  rfl

end
end PrimeFieldFactorization.FirstRoundedPivotProductF7
