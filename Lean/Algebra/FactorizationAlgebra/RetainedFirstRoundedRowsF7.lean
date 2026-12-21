module

public import FactorizationAlgebra.RetainedFirstRoundedReadback
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

/-! The finite orbit ideal of the actual positive first F7 unit admits
the row encoding. The same modulus gives a nonzero member; this does
not assert that a later canonical solve or reduced basis was produced. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstRoundedRowsF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance firstRoundedRowsF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance firstRoundedRowsF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance firstRoundedRowsF7Fd : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance firstRoundedRowsF7Gal : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local notation "J" => Fin (2+1)

theorem firstRoundedF7_actual_rows :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (_hroot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧
      let c := firstRoundedReadDen (out.unit : Lf)
      let g := firstRoundedReadNum D hsep h3 (out.unit : Lf)
      let Z := postNormOrbitMaximum D (firstRamificationLift hsep (0 : k) ht-coverPrincipalFinsupp D out.unit)
      let I := effectiveAffineIdeal (roundedOrbitExponents Z)
      let M := firstRoundedCommonModulus (q := (2+1)) c (0 : k)
      let b := affineMonomialBasis D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
      denseMarkedBranchValue (F := F) (firstRoundedReadDense (out.unit : Lf)) = (out.unit : Lf) ∧
      (∀ x : B, x ∈ I ↔ ∀ j k : J, firstRoundedRowModulus c 0 j.val k ∣
        b.repr (firstRoundedNumeratorPrefix D g j.val *
          firstRoundedRemainder D hsep h3 0 c x) k) ∧
      algebraMap k[X] B M ≠ 0 ∧ algebraMap k[X] B M ∈ I := by
  obtain ⟨out,hroot,A₁,hOut,hTable,hCRT,hUnit,hWrap,_⟩ := composed_success
  let c := firstRoundedReadDen (out.unit : Lf)
  let g := firstRoundedReadNum D hsep h3 (out.unit : Lf)
  let Z := postNormOrbitMaximum D (firstRamificationLift hsep (0 : k) ht-coverPrincipalFinsupp D out.unit)
  let I := effectiveAffineIdeal (roundedOrbitExponents Z)
  let M := firstRoundedCommonModulus (q := (2+1)) c (0 : k)
  have hc : c.Monic := firstRoundedReadDen_monic _
  have hr : algebraMap B Lf g = algebraMap k[X] Lf c * (out.unit : Lf) :=
    firstRoundedReadNum_exact D hsep h3 _
  have hM : M.Monic := (hc.pow _).mul (monic_X_sub_C _)
  refine ⟨out,hroot,hOut,firstRoundedReadDense_exact D hsep h3 _,?_,?_,?_⟩
  · intro x
    exact (firstRoundedOrbit_modulo D hsep h3 0 ht g x c hc.ne_zero out.unit hr).trans
      (firstRoundedReadUnit_membership D hsep h3 0 ht out.unit _)
  · change algebraMap k[X] B M ≠ 0
    intro H
    have H' := congrArg (algebraMap B Lf) H
    rw [map_zero,← IsScalarTower.algebraMap_apply] at H'
    exact basePolynomial_map_ne_zero hM.ne_zero H'
  ·
    have H := firstRoundedOrbit_contains_modulus D hsep h3 0 ht g (1 : B) c hc.ne_zero out.unit hr
    rw [mul_one] at H
    exact H

end
end PrimeFieldFactorization.FirstRoundedRowsF7
