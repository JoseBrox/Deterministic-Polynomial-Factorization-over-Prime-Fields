module

public import FactorizationAlgebra.RetainedFirstRoundedKernelLift
public import FactorizationAlgebra.RetainedFirstRoundedRowsF7

/-! Proof-level replay: the genuine positive first F7 unit enters the
bounded coefficient nullspace. Its projected columns and all three
actual modulus columns generate its orbit maximum's ideal. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.FirstRoundedKernelF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance firstRoundedKernelF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance firstRoundedKernelF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance firstRoundedKernelF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance firstRoundedKernelF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

theorem firstRoundedF7_actual_kernel_span :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (_hroot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let c := firstRoundedReadDen (out.unit : Lf)
      let M := firstRoundedCommonModulus (q := (2+1)) c (0 : k)
      let Z := postNormOrbitMaximum D (firstRamificationLift hsep (0 : k) ht-coverPrincipalFinsupp D out.unit)
      ∃ (eliminated : FirstPassKernel k (firstRoundedSize (2+1) M.natDegree)),
        runFirstRoundedIssuedKernel D hsep h3 0 out.unit = some eliminated ∧
        let actual := firstRoundedKernelGenerators D hsep h3 0 c eliminated
        Submodule.span k[X] (Set.range actual) = (effectiveAffineIdeal
          (roundedOrbitExponents Z)).restrictScalars k[X] ∧ actual (.inr 0) ≠ 0 := by
  obtain ⟨out,hroot,A₁,hOut,hTable,hCRT,hUnit,hWrap,_⟩ := composed_success
  obtain ⟨eliminated,he,hspan⟩ := runFirstRoundedIssuedKernel_exact D hsep h3 0 ht out.unit
  refine ⟨out,hroot,hOut,eliminated,he,hspan,?_⟩
  let c := firstRoundedReadDen (out.unit : Lf)
  let M := firstRoundedCommonModulus (q := (2+1)) c (0 : k)
  let b := affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
  have hm : M.Monic := ((firstRoundedReadDen_monic _).pow _).mul (monic_X_sub_C _)
  change M • b (0 : Fin (2+1)) ≠ 0
  intro H
  have E := congrArg (fun x => b.repr x (0 : Fin (2+1))) H
  have C : (b.repr (M • b (0 : Fin (2+1)))) (0 : Fin (2+1)) = M := by
    simp
  have H0 : b.repr (0 : B) = 0 := (b.repr.toLinearMap).map_zero
  have H0' : b.repr (0 : B) (0 : Fin (2+1)) = 0 :=
    congrArg (fun f : Fin (2+1) →₀ k[X] => f 0) H0
  exact hm.ne_zero (C.symm.trans (E.trans H0'))

end
end PrimeFieldFactorization.FirstRoundedKernelF7
