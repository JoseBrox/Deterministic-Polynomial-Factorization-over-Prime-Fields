module
public import FactorizationAlgebra.RetainedFirstNormPromise
public import FactorizationAlgebra.RetainedMarkedNativeTowerF7

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.RiemannRoch
namespace PrimeFieldFactorization.MarkedNativeTowerF7
open FirstMarkPositiveF7

local instance firstNormF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance firstNormF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance firstNormF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance firstNormF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

/-- Only the actual F7 norm equality is used to discharge the first
promise; the old hand-written adapted divisor is not a premise. -/
theorem firstNormF7_actual_without_adapted :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3) (W : V),
      runFirstMarkPostNorm D hsep h3 port tp F_prod hp fi₀ = some (out,W) ∧
      W = firstMarkReferenceRound D hsep h3 fi₀ out.unit ∧
      Algebra.norm Kb (out.unit : Lf) = firstMarkN4Target (F := F) (0 : k) := by
  have P : FirstMarkNormPromise D hsep fi₀ :=
    (firstMarkNormPromise_iff_norm D hsep fi₀).mpr ⟨a,a_norm⟩
  obtain ⟨out,W,_,hr,_,hW,hn,_,_,_,_⟩ :=
    runFirstMarkPostNorm_exact D hsep h3 port tp F_prod hp fi₀
      (by decide) (by decide) hsplit P
  exact ⟨out,W,hr,hW,hn⟩

end PrimeFieldFactorization.MarkedNativeTowerF7
