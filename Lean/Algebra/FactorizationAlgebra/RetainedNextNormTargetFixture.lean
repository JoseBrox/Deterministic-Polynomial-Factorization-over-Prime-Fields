module

public import FactorizationAlgebra.RetainedNextNormTarget
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

/-! A genuinely reached preceding F7 round. This tests that precise
returned input and fresh normalized residue; it does not assert an
F7 rational next division or run the next norm solver. -/
@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization.RiemannRoch
open PrimeFieldFactorization.FirstMarkPositiveF7
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.NextNormTargetF7
noncomputable section

@[local instance] theorem residueFieldPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
@[local instance] theorem cubicIrreducible : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

def targetFixtureMark : F.roots.toFinset :=
  ⟨0, Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr ht)⟩

/-- The fresh target is prepared from the same actual returned F7 unit,
and its exact marked unit part at the original 0 is 1. The raw base norm
proves an equality on the entire current divisor, not just at that mark. -/
theorem nextNormTarget_actual_F7 :
    ∃ (p : FirstMarkRootedN4Result k Lf 2 3) (W : V),
      runFirstMarkPostNorm D hsep h3 port tp F_prod hp targetFixtureMark = some (p,W) ∧
      let U := firstMarkReferenceDividend D hsep targetFixtureMark
      let Z := postNormOrbitMaximum D (U-divD p.unit)
      let r := nextNormRoundingMultiplicity Z
      let G := nextNormTargetFromReached D hsep h3 0 ht W
      let P := branchNormUnitPart F G r
      0 ≤ r ∧ r < 3 ∧ W (.inl (markedAffineCenter hsep 0 ht)) = r ∧
        (∀ (s : k) (hr : F.IsRoot s), s ≠ 0 → W (.inl (markedAffineCenter hsep s hr)) = 0) ∧
        (∃ b : Lfˣ, (b : Lf) = coverPolynomial F (2+1)
          (nextNormBasePolynomial D Z * X^r.toNat) ∧ postNormPrefix D W (2+1) = divD b) ∧
        P.denom.eval 0 ≠ 0 ∧ P.num.eval 0 / P.denom.eval 0 = 1 := by
  have hpromise : FirstMarkNormPromise D hsep targetFixtureMark := ⟨E₀,a,a_N0,a_norm⟩
  obtain ⟨p,W,_,hRun,_,_,_,_,_,_,_⟩ :=
    runFirstMarkPostNorm_exact D hsep h3 port tp F_prod hp targetFixtureMark
      (by decide) (by decide) hsplit hpromise
  obtain ⟨_,_,_,_,_,_,hweights,hraw,hden,hunit⟩ :=
    runFirstMarkPostNorm_nextTarget_exact D hsep h3 port tp F_prod hp targetFixtureMark
      (by decide) (by decide) hsplit hpromise p W hRun
  let U := firstMarkReferenceDividend D hsep targetFixtureMark
  let Z := postNormOrbitMaximum D (U-divD p.unit)
  have hb := nextNormRoundingMultiplicity_range (q := (2+1)) (by decide) Z
  refine ⟨p,W,hRun,hb.1,hb.2,?_,?_,?_,hden,hunit⟩
  · have H := hweights 0 ht
    change W (.inl (markedAffineCenter hsep 0 ht)) = if (0 : k)=0 then _ else _ at H
    rw [ite_eq_left (rfl : (0 : k)=0)] at H
    exact H
  · intro s hr hne
    have H := hweights s hr
    change W (.inl (markedAffineCenter hsep s hr)) = if s=0 then _ else _ at H
    simpa only [ite_eq_right hne] using H
  · change ∃ b : Lfˣ, (b : Lf) =
        coverPolynomial F (2+1) (nextNormBasePolynomial D Z * (X-C (0 : k)) ^
          (nextNormRoundingMultiplicity Z).toNat) ∧ postNormPrefix D W (2+1) = divD b at hraw
    simpa only [C_0,sub_zero] using hraw

end
end PrimeFieldFactorization.NextNormTargetF7
