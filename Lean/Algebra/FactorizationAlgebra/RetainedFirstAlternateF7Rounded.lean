module

public import FactorizationAlgebra.RetainedFirstAlternateF7OrbitMinimum
public import FactorizationAlgebra.RetainedNextNormTarget

/-! Rounding the very first issued unit for the distinct [1,6,1] F7
root port gives the exact signed divisor of the checked fixed vector
plus the original N0 infinity correction. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries
open Polynomial Finsupp IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateRoundPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateRoundIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateRoundFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateRoundGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "J" => Fin (2+1)
local notation "I" => baseInfinityPullback D h3 (splitInfinity_primitive D)
local notation "deg" => splitCoverDivisorDegree
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

def alternateRoundedSigned : V := divD alternateVectorUnit+E₀

theorem alternateRoundedSigned_infinity (j : J) : alternateRoundedSigned (.inr j) = -1 := by
  obtain ⟨s,hs,hc⟩ := alternateVector_signed j
  have hs₀ : s.constantCoeff ≠ 0 := by
    rw [hc]
    fin_cases j <;> decide
  have h := congrArg (fun (t : LaurentSeries k) => t.order) hs
  have hv := (_root_.map_ne_zero (coverInfinityMap D j)).mpr alternateVector_ne_zero
  have hs' : s ≠ 0 := fun h => hs₀ (by rw [h,map_zero])
  have ho : s.order = 0 := by
    by_contra h
    exact hs₀ (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h)
  change (infinityMonomial _ * coverInfinityMap D j alternateVector).order =
    (infinityPS s : LaurentSeries k).order at h
  rw [HahnSeries.order_mul (infinityMonomial_ne_zero _) hv,HahnSeries.order_single one_ne_zero,
    laurent_order_of_powerSeries s hs',ho,ENat.toNat_zero,Nat.cast_zero] at h
  change coverInfinityOrder D j alternateVector+E₀ (.inr j) = -1
  change 1 + E₀ (.inr j) + coverInfinityOrder D j alternateVector = 0 at h
  omega

private theorem alternateE₀_affine (p : P) : E₀ (.inl p) = 0 :=
  infinityDivisorOfSheets_affine _ p

private theorem alternateI_affine (p : P) : I (.inl p) = 0 := by
  rw [baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine]

private theorem alternateI_infinity (j : J) : I (.inr j) = 1 := by
  rw [baseInfinityPullback_eq_all,infinityDivisorOfSheets_infinity]

theorem alternateRoundedEffective_nonnegative : 0 ≤ alternateRoundedSigned+I := by
  intro p
  cases p with
  | inl p =>
    rw [add_apply,alternateI_affine,add_zero,alternateRoundedSigned,add_apply,
      alternateE₀_affine,add_zero]
    exact (alternateOrbitMinimum p).1 0
  | inr j =>
    rw [add_apply,alternateI_infinity,alternateRoundedSigned_infinity]
    change (0 : ℤ) ≤ -1+1
    decide

theorem alternateRounded_lambda (h : Lfˣ)
    (hu : (h : Lf) = (a : Lf)*σ alternateVector/alternateVector) :
    E-divD h = λ₀ (alternateRoundedSigned+I) := by
  have he : h = a*coverPrincipalDeckUnits D alternateVectorUnit*alternateVectorUnit⁻¹ := by
    apply Units.ext
    have hc := normRankOne_val_deck D alternateVectorUnit 1
    change ((coverPrincipalDeckUnits D alternateVectorUnit : Lfˣ) : Lf) = (σ^1) alternateVector at hc
    rw [pow_one] at hc
    change (h : Lf) = (a : Lf) * (coverPrincipalDeckUnits D alternateVectorUnit : Lf) *
      (alternateVectorUnit : Lf)⁻¹
    rw [hu,hc,div_eq_mul_inv]
    rfl
  have hd : divD h = divD a + deckD (divD alternateVectorUnit) - divD alternateVectorUnit := by
    rw [he]
    change coverPrincipalFinsupp D
      (a*coverPrincipalDeckUnits D alternateVectorUnit*alternateVectorUnit⁻¹) = _
    rw [normRankOne_div_mul D,normRankOne_div_mul D,normRankOne_div_inv D,coverPrincipalFinsupp_deck D]
    rw [sub_eq_add_neg]
  change E-divD h = alternateRoundedSigned+I - deckD (alternateRoundedSigned+I)
  rw [a_N0,hd,map_add,postNormInfinity_deck D h3 (splitInfinity_primitive D)]
  unfold alternateRoundedSigned
  rw [map_add]
  abel

theorem alternateRounded_orbitMaximum (h : Lfˣ)
    (hu : (h : Lf) = (a : Lf)*σ alternateVector/alternateVector) :
    postNormOrbitMaximum D (E-divD h) = alternateRoundedSigned+I := by
  let Z := postNormOrbitMaximum D (E-divD h)
  have he := alternateRounded_lambda h hu
  have hinv (n : ℕ) (p : P) :
      (deckD^[n] (E₀+I)) (.inl p) = 0 := by
    induction n generalizing p with
    | zero => simp only [Function.iterate_zero_apply,add_apply,alternateE₀_affine,alternateI_affine,add_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply',coverPrincipalFinsuppDeck_apply]
      exact ih _
  have hD (A B : V) (n : ℕ) : deckD^[n] (A+B) = deckD^[n] A + deckD^[n] B := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
  have hle : Z ≤ alternateRoundedSigned+I := by
    dsimp only [Z]
    rw [he]
    exact postNormOrbitMaximum_le D _ alternateRoundedEffective_nonnegative
  apply le_antisymm hle
  intro p
  cases p with
  | inl p =>
    obtain ⟨n,hn,hn₀⟩ := (alternateOrbitMinimum p).2
    have hPrefix : postNormPrefix D (E-divD h) n =
      alternateRoundedSigned+I-deckD^[n] (alternateRoundedSigned+I) := by
      rw [he,postNormPrefix_lambda]
    have hle' : postNormPrefix D (E-divD h) n (.inl p) ≤ Z (.inl p) := by
      unfold Z
      rw [postNormOrbitMaximum_apply]
      exact Finset.le_sup' (fun i => postNormPrefix D (E-divD h) i (.inl p))
        (Finset.mem_range.mpr hn)
    rw [hPrefix,sub_apply] at hle'
    have hh : (deckD^[n] (alternateRoundedSigned+I)) (.inl p) = 0 := by
      rw [alternateRoundedSigned,add_assoc,hD,add_apply,hn₀,hinv,add_zero]
    rwa [hh,sub_zero] at hle'
  | inr j =>
    rw [add_apply,alternateI_infinity,alternateRoundedSigned_infinity,neg_add_cancel]
    exact postNormOrbitMaximum_nonnegative D _ _

theorem alternateRounded_degree (h : Lfˣ)
    (hu : (h : Lf) = (a : Lf)*σ alternateVector/alternateVector) :
    deg (postNormOrbitMaximum D (E-divD h)) = 3 := by
  have hE : deg E₀ = 0 := by
    rw [E₀,infinityDivisorOfSheets_degree,Fin.sum_univ_three]
    decide
  rw [alternateRounded_orbitMaximum h hu,alternateRoundedSigned,map_add,map_add,
    splitCoverDegree_principal,hE,baseInfinityPullback_degree]
  decide

theorem alternateRounded_exact (h : Lfˣ)
    (hu : (h : Lf) = (a : Lf)*σ alternateVector/alternateVector) :
    postNormLiftPole (deg (postNormOrbitMaximum D (E-divD h))) (2+1) = 1 ∧
    nextNormRoundingMultiplicity (postNormOrbitMaximum D (E-divD h)) = 0 ∧
    postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht E h = alternateRoundedSigned := by
  have hdeg := alternateRounded_degree h hu
  have hpole : postNormLiftPole (deg (postNormOrbitMaximum D (E-divD h))) (2+1) = 1 := by
    rw [hdeg]
    decide
  have hpad : nextNormRoundingMultiplicity (postNormOrbitMaximum D (E-divD h)) = 0 := by
    rw [nextNormRoundingMultiplicity,hpole,hdeg]
    decide
  refine ⟨hpole,hpad,?_⟩
  unfold postNormLift
  dsimp only
  rw [hpole,hdeg,alternateRounded_orbitMaximum h hu]
  have hn : ((2+1 : ℕ) : ℤ)*1-3=0 := by decide
  rw [hn,zero_smul,add_zero,one_smul,add_sub_cancel_right]

def alternateMarkedRoot : F.roots.toFinset :=
  ⟨0,Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr ht)⟩

/-- The actual unchanged first caller returns this exact signed divisor;
its original marked roots, row solve and issued unit are the same. -/
theorem alternateFirstIssued_exactRound :
    ∃ out : FirstMarkRootedN4Result k Lf 2 3,
      runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp = some out ∧
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot =
        some (out,alternateRoundedSigned) ∧
      out.roots = #v[1,6,1] ∧
      (out.unit : Lf) = (a : Lf)*σ alternateVector/alternateVector ∧
      postNormLiftPole (deg (postNormOrbitMaximum D (E-divD out.unit))) (2+1) = 1 ∧
      nextNormRoundingMultiplicity (postNormOrbitMaximum D (E-divD out.unit)) = 0 := by
  obtain ⟨out,hcall,hroots,_,_,hu⟩ := alternateFirstIssued_exactVectorUnit
  obtain ⟨hm,hr,hW⟩ := alternateRounded_exact out.unit hu
  refine ⟨out,hcall,?_,hroots,hu,hm,hr⟩
  unfold runFirstMarkPostNorm
  change (runFirstMarkRootedN4 D hsep 0 ht alternatePort tp F_prod hp).map _ = _
  rw [hcall]
  change some (out,postNormLift D h3 (splitInfinity_primitive D) hsep 0 ht E out.unit) = _
  rw [hW]

end
end PrimeFieldFactorization.FirstAlternateF7
