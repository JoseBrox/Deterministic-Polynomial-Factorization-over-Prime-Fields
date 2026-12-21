module

public import FactorizationAlgebra.RetainedFirstRoundedColength
public import FactorizationAlgebra.RetainedFirstRoundedKernelF7

/-! The previously issued positive first F7 N4 unit and the actual
same checked elimination certify its colength. No numerical pivot
count, substitute witness, or subsequent solve is asserted. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.FirstRoundedColengthF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance firstRoundedColengthF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance firstRoundedColengthF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance firstRoundedColengthF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance firstRoundedColengthF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem firstRoundedF7_actual_pivots_colength :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (_hroot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let c := firstRoundedReadDen (out.unit : Lf)
      let M := firstRoundedCommonModulus (q := (2+1)) c (0 : k)
      let Z := postNormOrbitMaximum D
        (firstRamificationLift hsep (0 : k) ht-coverPrincipalFinsupp D out.unit)
      ∃ (eliminated : FirstPassKernel k (firstRoundedSize (2+1) M.natDegree)),
        runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some eliminated ∧
        eliminated.pivots = Module.finrank k (B ⧸ effectiveAffineIdeal
          (roundedOrbitExponents Z)) := by
  obtain ⟨out,hroot,hout,eliminated,he,_,_⟩ := FirstRoundedKernelF7.firstRoundedF7_actual_kernel_span
  exact ⟨out,hroot,hout,eliminated,he,
    firstRoundedIssuedKernel_pivots_colength D hsep h3 0 ht out.unit eliminated he⟩

end
end PrimeFieldFactorization.FirstRoundedColengthF7
