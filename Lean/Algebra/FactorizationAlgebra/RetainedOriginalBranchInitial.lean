module

public import FactorizationAlgebra.RetainedRootedCorrection

/-! The original initial S2 lattice for the full marked branch divisor
is diag(F,1,…,1). Its executable construction reads only the original
coefficient vector, not a root enumeration or proposed basis. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial PrimeFieldFactorization IsDedekindDomain
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d v : ℕ}

def denseOriginalBranchBasis (f : DenseMaskRow K v) :
    Fin q → Fin q → DenseMaskRow K (v+1) :=
  fun i j k => if i = j then
    if i.val = 0 then denseCertificateRead f k.val else if k.val = 0 then 1 else 0
  else 0

def originalBranchNeutral (K : Type) (q : ℕ) (hq : 1 < q) : RootedCorrectionData K q :=
  ⟨[],[],⟨0,Nat.zero_lt_of_lt hq⟩,⟨0,Nat.zero_lt_of_lt hq⟩⟩

def originalBranchReduction (K : Type) (q : ℕ) (hq : 1 < q) : RootedCorrectionData K q :=
  ⟨[],[],⟨1,hq⟩,⟨0,Nat.zero_lt_of_lt hq⟩⟩

/-- All input data for the original level zero: direct branch lattice,
neutral C, actual augmentation B=Y, and the literal order d at each
infinity sheet of the corrected target. -/
def originalBranchInitialLevel (hq : 1 < q) (d : ℕ) (f : DenseMaskRow K v) :
    RetainedFactorFreeLevel K q where
  affine := ⟨v+1,denseOriginalBranchBasis f,(originalBranchNeutral K q hq).packet,
    (originalBranchReduction K q hq).packet⟩
  req := fun _ => d

local notation "poly" => denseCertificatePolynomial

theorem denseOriginalBranchBasis_exact (f : DenseMaskRow K v) (i j : Fin q) :
    poly (denseOriginalBranchBasis f i j) =
      if i = j then (if i.val = 0 then poly f else 1) else 0 := by
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hz : i.val = 0
    · rw [ite_eq_left hz]
      ext k
      rw [denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
      by_cases hk : k < v+1
      · simp [denseOriginalBranchBasis,denseCertificateRead,hz,hk]
      · have hk' : ¬ k < v := by omega
        simp [denseCertificateRead,hk,hk']
    · rw [ite_eq_right hz]
      ext k
      rw [denseCertificatePolynomial_coeff,coeff_one]
      by_cases hk : k < v+1
      · simp [denseOriginalBranchBasis,denseCertificateRead,hz,hk]
      · have hk' : k ≠ 0 := by omega
        simp [denseCertificateRead,hk,hk']
  · simp [denseOriginalBranchBasis,h,denseCertificatePolynomial]

section Geometry
variable [NeZero q] [Fact (Nat.Prime q)] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "R" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum R
local notation "V" => SplitCoverDivisor F q
local instance : IsDedekindDomain R := integralClosure.isDedekindDomain K[X] (RatFunc K) L

variable (D : SplitKummerInfinityData F q d)
local notation "hq₁" => Nat.Prime.one_lt (Fact.out : Nat.Prime q)
local notation "Y₀" => coverBranchCoordinate (F := F) (q := q)
local notation "lamD" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D
local notation "cnt" => F.natDegree
local notation "cap" => (1+(q-1)*Nat.factorization F.natDegree q)
local notation "Wterm" => terminalInfinityDivisor (F := F) (q := q) F.natDegree
local notation "e₀" => (Finsupp.single (Sum.inr 0) 1 : V)
local notation "Bunit" => factorFreePacketUnit (F := F) (RootedCorrectionData.packet (originalBranchReduction K q hq₁))
local notation "Cunit" => factorFreePacketUnit (F := F) (RootedCorrectionData.packet (originalBranchNeutral K q hq₁))

/-- Original full branch divisor minus the original pole reference. -/
noncomputable def originalBranchInitialDivisor (hsep : F.Separable) : V :=
  actualBranchDivisor D.monic hsep - cnt • e₀

open scoped Classical in
omit [Fact (Nat.Prime q)] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem originalBranchInitialDivisor_lifts (hsep : F.Separable) (hs : F.Splits) :
    originalBranchInitialDivisor D hsep =
      ∑ t : F.roots.toFinset, firstRamificationLift (q := q) hsep t.val
        ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) := by
  classical
  rw [originalBranchInitialDivisor,actualBranchDivisor]
  simp only [firstRamificationLift,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots]

omit [FiniteDimensional (RatFunc K) L] in
theorem originalBranchInitialTarget_zero (hsep : F.Separable) (hs : F.Splits)
    (Div : ℕ → V) (hDiv : Div 0 = originalBranchInitialDivisor D hsep) :
    retainedPrincipalTarget D cap Div Wterm 0 = 0 := by
  classical
  change lamD (Div 0) - retainedInfinityAt D cnt 0 = 0
  rw [hDiv,originalBranchInitialDivisor_lifts D hsep hs,map_sum]
  simp only [firstRamificationLift_lambda,Finset.sum_const,Finset.card_univ,Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots]
  have H := terminalInfinityChain_normalized D cnt 0 (Nat.zero_le _)
  rw [Function.iterate_zero_apply] at H
  change retainedInfinityAt D cnt 0 = _ at H
  rw [H,sub_self]

include D in
omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem originalBranchReduction_value : (Bunit : L) = Y₀ := by
  rw [factorFreePacketUnit_value _ (rootedCorrectionPacket_ne_zero D.monic _),
    rootedCorrectionPacket_value]
  simp [originalBranchReduction,rootedCorrectionPolynomial,coverPolynomial]

include D in
omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem originalBranchNeutral_unit : Cunit = 1 := by
  apply Units.ext
  rw [factorFreePacketUnit_value _ (rootedCorrectionPacket_ne_zero D.monic _),
    rootedCorrectionPacket_value]
  simp [originalBranchNeutral,rootedCorrectionPolynomial,coverPolynomial]

variable (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0)

theorem originalBranchReduction_augmentation (hsep : F.Separable) (hs : F.Splits) :
    originalBranchInitialDivisor D hsep -
      (d • baseInfinityPullback D hq hz - cnt • e₀) = divisor Bunit := by
  have H := actualBranch_augmentation_principal D hq hz hs hsep
  dsimp only at H
  have hu : Bunit = Units.mk0 Y₀ (coverBranchCoordinate_ne_zero D.monic) :=
    Units.ext (originalBranchReduction_value D)
  simpa only [← hu,originalBranchInitialDivisor] using H

variable [DecidableEq K]

/-- Root enumeration is proof-only: this list never enters the
constructor of the polynomial matrix or the chosen-level solver. -/
noncomputable def originalBranchProofMarks (F : K[X]) : List (K × ℕ) :=
  F.roots.toFinset.toList.map (fun t => (t,1))

private theorem originalBranchProofMarks_mem (hm : F.Monic) (a : K × ℕ) :
    a ∈ originalBranchProofMarks F ↔ a.2 = 1 ∧ F.IsRoot a.1 := by
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,(mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp (Finset.mem_toList.mp ht))⟩
  · rintro ⟨h,ha⟩
    exact List.mem_map.mpr ⟨a.1,Finset.mem_toList.mpr
      (Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr ha)),Prod.ext rfl h.symm⟩

private theorem originalBranchProofMarks_nodup :
    ((originalBranchProofMarks F).map Prod.fst).Nodup := by
  simpa [originalBranchProofMarks,List.map_map,Function.comp_def] using F.roots.toFinset.nodup_toList

include D in
omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem originalBranchProofCoordinate (hsep : F.Separable) (hs : F.Splits) (i : Fin q) :
    mergedMarkCoordinatePoly i (originalBranchProofMarks F) = if i.val = 0 then F else 1 := by
  have hx : markedLevelExponent 1 i = if i.val = 0 then 1 else 0 := by
    simp only [markedLevelExponent,Nat.div_eq_of_lt hq₁,Nat.mod_eq_of_lt hq₁,zero_add,Nat.lt_one_iff]
  change ((F.roots.toFinset.toList.map (fun a => (a,1))).map
    (mergedMarkLinearPower i)).prod = _
  rw [List.map_map]
  change (F.roots.toFinset.toList.map (fun t => (X-C t)^markedLevelExponent 1 i)).prod = _
  rw [hx]
  by_cases h : i.val = 0
  · simp only [h,ite_true,pow_one]
    rw [← List.prod_toFinset _ F.roots.toFinset.nodup_toList,Finset.toList_toFinset]
    change (F.roots.toFinset.val.map (fun t => X-C t)).prod = F
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (nodup_roots hsep)]
    exact (hs.eq_prod_roots_of_monic D.monic).symm
  · simp only [h,ite_false,pow_zero]
    exact List.prod_map_one


include hz hq in
private theorem originalBranchCoeff_at (hsep : F.Separable) (hs : F.Splits) (t : K) (ht : F.IsRoot t) :
    actualBranchDivisor (q := q) D.monic hsep (.inl (markedAffineCenter hsep t ht)) = 1 := by
  let a := originalBranchReduction K q hq₁
  have hp : ∀ x ∈ a.positive, F.IsRoot x.1 := by simp [a,originalBranchReduction]
  have hn : ∀ x ∈ a.negative, F.IsRoot x.1 := by simp [a,originalBranchReduction]
  have H := rootedCorrectionFinite_exact D hz hq hsep hs a hp hn (markedAffineCenter (q := q) hsep t ht)
  have J := rootedCorrectionMarkedOrder_exact D hz hq hsep hs a hp hn t ht
  rw [H] at J
  simpa [a,originalBranchReduction,RootedCorrectionData.markedOrder,rootedFiniteBaseOrder] using J

/-- The basis of the real original effective finite part is generated
from F itself. The enumerated geometry used to establish the equality
is proof-only and contributes no runtime input. -/
theorem denseOriginalBranchBasis_auth (f : DenseMaskRow K v) (hf : poly f = F)
    (hsep : F.Separable) (hs : F.Splits) :
    ∃ e : P →₀ ℕ, ∃ b : Module.Basis (Fin q) K[X] ↥(affineIdealModule (effectiveAffineIdeal e)),
      denseCertificateMatrix (denseOriginalBranchBasis f) = affineIdealMatrix D.zeta hz hq hsep.squarefree b ∧
        ∀ p : P, originalBranchInitialDivisor D hsep (.inl p) = (e p : ℤ) := by
  let l := originalBranchProofMarks F
  have hr : ∀ a ∈ l, F.IsRoot a.1 := fun a ha => ((originalBranchProofMarks_mem D.monic a).mp ha).2
  obtain ⟨b,hb⟩ := denseMergedMarkBasis_auth hsep l hr originalBranchProofMarks_nodup D hz hq
  let exps := mergedMarkExponent (q := q) hsep l hr
  refine ⟨exps,b,?_,?_⟩
  · rw [← hb]
    apply Matrix.ext
    intro i j
    change poly (denseOriginalBranchBasis f i j) = poly (denseMergedMarkBasis l i j)
    rw [denseOriginalBranchBasis_exact,denseMergedMarkBasis_exact,originalBranchProofCoordinate D hsep hs,hf]
  · classical
    intro p
    have H : originalBranchInitialDivisor D hsep (.inl p) = actualBranchDivisor (q := q) D.monic hsep (.inl p) := by
      simp [originalBranchInitialDivisor,sub_apply]
    rw [H]
    by_cases h : ∃ (t : K) (ht : F.IsRoot t), p = markedAffineCenter (q := q) hsep t ht
    · obtain ⟨t,ht,he⟩ := h
      let a : l.toFinset := ⟨(t,1),List.mem_toFinset.mpr
        ((originalBranchProofMarks_mem D.monic (t,1)).mpr ⟨rfl,ht⟩)⟩
      have ha : mergedMarkPlace (q := q) hsep l hr a = p := by
        exact he.symm
      change actualBranchDivisor (q := q) D.monic hsep (.inl p) =
        (mergedMarkExponent (q := q) hsep l hr p : ℤ)
      rw [← ha,mergedMarkExponent_at hsep l hr originalBranchProofMarks_nodup]
      change actualBranchDivisor (q := q) D.monic hsep (.inl (markedAffineCenter hsep t ht)) = 1
      exact originalBranchCoeff_at D hz hq hsep hs t ht
    · have hp : ∀ a : l.toFinset, mergedMarkPlace (q := q) hsep l hr a ≠ p := by
        intro a he
        exact h ⟨a.val.1,hr a.val (List.mem_toFinset.mp a.property),he.symm⟩
      change actualBranchDivisor (q := q) D.monic hsep (.inl p) =
        (mergedMarkExponent (q := q) hsep l hr p : ℤ)
      rw [mergedMarkExponent_off hsep l hr p hp,Nat.cast_zero,actualBranchDivisor,sum_apply]
      apply Finset.sum_eq_zero
      intro t _
      apply Finsupp.single_eq_of_ne
      intro he
      have ht' : t.val ∈ F.roots :=
        (@Multiset.mem_toFinset K (fun a b => Classical.propDecidable (a = b)) _ _).mp t.property
      exact h ⟨t.val,(mem_roots D.monic.ne_zero).mp ht',Sum.inl_injective he⟩

omit [DecidableEq K] in
private theorem originalBranchReduction_infinity (j : Fin q) :
    divisor Bunit (.inr j) = -(d : ℤ) := by
  rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff,
    factorFreePacketUnit_value _ (rootedCorrectionPacket_ne_zero D.monic _)]
  simpa [coverInfinityOrder,originalBranchReduction,RootedCorrectionData.infinityOrder] using
    (rootedCorrectionInfinity_exact D (originalBranchReduction K q hq₁) j).1

local notation "A" => originalBranchInitialLevel hq₁ d
local notation "Z" => retainedPrincipalTarget D cap
local notation "T" => preparedS2Target D

set_option maxHeartbeats 600000 in
/-- The actual initial target on the original first lifts, using the
compiled nonconstant augmentation correction. No root list, proposed
basis, or signed infinity vector is supplied. -/
theorem originalBranchInitialLevel_auth (f : DenseMaskRow K v) (hf : poly f = F)
    (hsep : F.Separable) (hs : F.Splits) (Div : ℕ → V)
    (hDiv : Div 0 = originalBranchInitialDivisor D hsep) :
    RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree (A f) (Div 0)
      (T (Z Div Wterm) (fun _ => Cunit) (fun _ => Bunit) 0) := by
  have HB := denseOriginalBranchBasis_auth D hz hq f hf hsep hs
  obtain ⟨e,b,hb,he⟩ := HB
  refine ⟨⟨e,b,hb,fun p => ?_⟩,rootedCorrectionPacket_ne_zero D.monic _,
    rootedCorrectionPacket_ne_zero D.monic _,?_⟩
  · rw [hDiv,he]
  · funext j
    change (d : ℤ) = preparedPrincipalInfinity (T (Z Div Wterm) (fun _ => Cunit) (fun _ => Bunit) 0) j
    rw [preparedPrincipalInfinity,preparedS2Target,originalBranchInitialTarget_zero D hsep hs Div hDiv,
      originalBranchNeutral_unit D]
    have Ho := congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))
    change divisor 1 = 0 at Ho
    rw [Ho,sub_zero,sub_apply,zero_apply,originalBranchReduction_infinity D j,zero_sub,neg_neg]

set_option maxHeartbeats 750000 in
/-- First genuine chosen-level S2 solve, across the actual prime cover
degrees and split monic inputs. No proof witness is fed into the
executable solver. Its own numerator and computed carrier represent a
function with divisor div(1/Y) for this acquisition choice. -/
theorem solveOriginalBranchInitial_exact (f : DenseMaskRow K v) (hf : poly f = F)
    (hsep : F.Separable) (hs : F.Splits) :
    let a := A f
    let run := solveRetainedFactorFree d D.zeta a.affine f a.req
    (∃ x, run = some x) ∧ (∀ x, run = some x → ∃ g : Lˣ,
      (g : L) =
        algebraMap R L (affinePresentationValue D.zeta hz hq hsep.squarefree
          (denseAffineRawPolynomial (fun i j => x (i,j)))) /
          algebraMap K[X] L (a.affine.carrier f).poly ∧
      divisor g = divisor (Bunit⁻¹)) := by
  dsimp only
  let Div : ℕ → V := fun _ => originalBranchInitialDivisor D hsep
  let U := T (Z Div Wterm) (fun _ => Cunit) (fun _ => Bunit) 0
  have hU : U = divisor (Bunit⁻¹) := by
    have H := congrArg Multiplicative.toAdd (map_inv (coverPrincipalFinsuppHom D) Bunit)
    change divisor (Bunit⁻¹) = -divisor Bunit at H
    rw [H]
    unfold U preparedS2Target
    rw [originalBranchInitialTarget_zero D hsep hs Div rfl,originalBranchNeutral_unit D]
    have Ho := congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))
    change divisor 1 = 0 at Ho
    rw [Ho,zero_sub,sub_zero]
  have hdeg : splitCoverDivisorDegree U = 0 := by
    rw [hU,splitCoverDegree_principal D]
  have Auth := originalBranchInitialLevel_auth D hz hq f hf hsep hs Div rfl
  obtain ⟨e,b,hM,he⟩ := Auth.eBasis
  have hc := factorFreePacketUnit_value (F := F) _ Auth.nonzeroC
  have hb := factorFreePacketUnit_value (F := F) _ Auth.nonzeroB
  have H := solveRetainedFactorFree_exact D hz hq hsep.squarefree (A f).affine f hf e b hM
    cap 0 Div Wterm (terminalInfinityDivisor_affine_zero cnt) he
    (fun _ => Cunit) (fun _ => Bunit) hc hb hdeg
  have hreq := Auth.infinity
  dsimp only at H
  rw [← hreq] at H
  constructor
  · have hn : solveRetainedFactorFree d D.zeta (A f).affine f (A f).req ≠ none := by
      intro hx
      exact (H.1.mp hx) ⟨Bunit⁻¹,hU.symm⟩
    exact Option.ne_none_iff_exists'.mp hn
  · intro x hx
    obtain ⟨u,hu,hd⟩ := H.2 x hx
    exact ⟨u,hu,hd.trans hU⟩

end Geometry
end PrimeFieldFactorization.RiemannRoch
