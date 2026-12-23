module

public import FactorizationAlgebra.RetainedMountedFirstIssued
public import FactorizationAlgebra.RetainedMountedIndividualLive

/-! The literal first-seal receipt already has the individual signed
edges. Recover the existing individual bank invariant from those very
edges, before either a plateau or a change of coefficient field. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstIssued
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)

/-- No independent bank, mark, or principal unit is chosen. Each
first reference dividend uses its original label and the original
infinity seed on the same chart. -/
theorem individual_of_sealed
    (port : RetainedScalarRootPort K (n+1)) (owner : Fin m → K)
    (hprod : F = ∏ j, (X-C (owner j))) (hp : (n+1).Prime)
    (e : ↥F.roots.toFinset ≃ Fin m) (out : MountedOwnerLoop.Banks K n s m)
    (hSeal : Sealed D hs hq port owner hprod hp e out) :
    MountedIndividualLive.IndividualBanks D hs hq out 1 := by
  obtain ⟨W,old,hBank,hSum⟩ := hSeal
  exact ⟨W,fun i => (hBank i).2.1,hSum,
    fun i => MountedIndividualLive.first_edge D hs (e.symm i) (W i)
      (old i).unit (hBank i).2.2.2.1⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedFirstIssued
