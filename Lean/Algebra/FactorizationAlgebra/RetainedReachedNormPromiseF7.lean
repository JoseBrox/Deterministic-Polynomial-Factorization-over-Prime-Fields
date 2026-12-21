module
public import FactorizationAlgebra.RetainedReachedNormPromise
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.RiemannRoch
namespace PrimeFieldFactorization.FirstMarkPositiveF7
local instance promiseF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance promiseF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance promiseF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance promiseF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

/-- Literal pullback of the original derivative-normalized marked norm. -/
noncomputable def normPromiseF7Base : (CoverFunctionField F (2+1))ˣ :=
  Units.mk0 (coverPolynomial F (2+1) (-(X : k[X])))
    (basePolynomial_map_ne_zero (neg_ne_zero.mpr X_ne_zero))

/-- The actual curve element Y−X has its full cyclic principal sum on the
same normalized polynomial, not just equality at finite marks. -/
theorem normPromiseF7_exact_cycle :
    postNormPrefix D (coverPrincipalFinsupp D a) (2+1) =
      coverPrincipalFinsupp D normPromiseF7Base := by
  apply reachedNorm_divisor D a normPromiseF7Base
  rw [a_norm,firstMarkN4Target,hder,map_zero,sub_zero,map_neg,map_one,neg_one_mul]
  rfl

end PrimeFieldFactorization.FirstMarkPositiveF7
