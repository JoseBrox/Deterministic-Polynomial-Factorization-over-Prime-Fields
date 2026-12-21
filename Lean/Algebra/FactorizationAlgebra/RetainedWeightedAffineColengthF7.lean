module
public import FactorizationAlgebra.RetainedWeightedAffineColength
public import FactorizationAlgebra.RetainedFirstRoundedColengthF7

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.WeightedAffineColengthF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance weightedColengthF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance weightedColengthF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance weightedColengthF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance weightedColengthF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

/-- The issued first unit, its own finite adapted observation, and the same
elimination determine the weighted divisor degree on the genuine F7 chart. -/
theorem firstRoundedF7_actual_pivots_degree :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let c := firstRoundedReadDen (out.unit : Lf)
      let M := firstRoundedCommonModulus (q := (2+1)) c (0 : k)
      let Z := postNormOrbitMaximum D
        (firstRamificationLift hsep (0 : k) ht-coverPrincipalFinsupp D out.unit)
      ∃ (eliminated : FirstPassKernel k (firstRoundedSize (2+1) M.natDegree)),
        runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some eliminated ∧
        (eliminated.pivots : ℤ) = splitCoverDivisorDegree Z := by
  obtain ⟨out,hroot,A₀,hOut,hTable,hCRT,hUnit,hWrap,hG,hA,hpos,hdeg,hfin⟩ := composed_success
  obtain ⟨kernel,hkernel,_⟩ := runFirstRoundedIssuedKernel_exact D hsep h3 0 ht out.unit
  have H : ∀ j : Fin (2+1), (E-divD out.unit) (.inr j) = 0 := by
    intro j
    rw [hA]
    have H' : E - (E - (A₀ - deckD A₀)) = A₀ - deckD A₀ := by abel
    rw [H',sub_apply,coverPrincipalFinsuppDeck_apply]
    change A₀ (.inr j) - A₀ (.inr ((finRotate (2+1)).symm j)) = 0
    rw [hfin,hfin,sub_self]
  exact ⟨out,hOut,kernel,hkernel,
    firstRoundedIssuedKernel_pivots_degree D hsep h3 0 ht out.unit kernel hkernel H⟩

end
end PrimeFieldFactorization.WeightedAffineColengthF7
