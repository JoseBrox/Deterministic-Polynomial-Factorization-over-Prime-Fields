module

public import FactorizationAlgebra.RetainedUniformLabel
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A same-second-coordinate equality of level pairs lifts to a
principal difference of their original split-cover divisors. This is
the cancellation step, not a Frobenius fixedness or descent theorem. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FixedPairPrincipal

noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

variable (D : SplitKummerInfinityData F q d)
local notation "lamD" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

/-- The actual degree-zero integral lattice on the named infinity places. -/
def infinityLattice (F : K[X]) (q : ℕ)
    [Fact (Irreducible (coverKummerPolynomial F q))] : AddSubgroup (SplitCoverDivisor F q) where
  carrier := {U | (∀ p : HeightOneSpectrum (CoverAffineIntegral F q), U (.inl p) = 0) ∧
    splitCoverDivisorDegree U = 0}
  zero_mem' := ⟨fun _ => rfl,map_zero _⟩
  add_mem' := by
    rintro U W ⟨hU,hdu⟩ ⟨hW,hdw⟩
    exact ⟨fun p => by simp [hU p,hW p],by rw [map_add,hdu,hdw,add_zero]⟩
  neg_mem' := by
    rintro U ⟨hU,hdu⟩
    exact ⟨fun p => by simp [hU p],by rw [map_neg,hdu,neg_zero]⟩

private theorem lambda_apply (U : V) (p : CoverPrincipalPlace F q) :
    (lamD U) p = U p - U (coverPrincipalDeckIndex D p) := by
  rw [principalLambda,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_apply]
  change U p - coverPrincipalFinsuppDeck D U p = _
  rw [coverPrincipalFinsuppDeck_apply]

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] [IsGalois (RatFunc K) L] in
private theorem lattice_row (U : V) (hU : ∀ p : P, U (.inl p) = 0) :
    U = infinityDivisorOfSheets (fun i => U (.inr i)) := by
  ext p
  cases p with
  | inl p => rw [infinityDivisorOfSheets_affine,hU]
  | inr i => rw [infinityDivisorOfSheets_infinity]

/-- λ preserves the actual degree-zero infinity support: the deck
permutes the named sheets and does not create an affine coefficient. -/
theorem lambda_mem_lattice (U : V) (hU : U ∈ infinityLattice F q) :
    lamD U ∈ infinityLattice F q := by
  have ha (p : P) : (lamD U) (.inl p) = 0 := by
    rw [lambda_apply]
    change U (.inl p) - U (.inl _) = 0
    rw [hU.1,hU.1,sub_zero]
  refine ⟨ha,?_⟩
  rw [lattice_row _ ha,infinityDivisorOfSheets_degree]
  simp only [lambda_apply,coverPrincipalDeckIndex,Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  exact (Fintype.sum_equiv (finRotate q).symm _ _ fun i => rfl).symm

/-- Iteration does not introduce a kernel in the degree-zero
infinity lattice, including at the zeroth level. -/
theorem iterate_lambda_eq_zero (ell : ℕ) (U : V) (hU : U ∈ infinityLattice F q)
    (hz : (lamD^[ell]) U = 0) : U = 0 := by
  induction ell generalizing U with
  | zero => exact hz
  | succ ell ih =>
    rw [Function.iterate_succ_apply] at hz
    have H := ih (lamD U) (lambda_mem_lattice D U hU) hz
    have h0 : (0 : V) ∈ infinityLattice F q := (infinityLattice F q).zero_mem
    apply infinity_lambda_eq_of_degree_zero D U 0 hU.1 h0.1 hU.2 h0.2
    simpa only [map_zero] using H

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]

/-- The defining relation uses the *same* actual infinity correction
in both coordinates, with the original 1−σ sign. -/
def relationMap (ell : ℕ) : Additive Lˣ × infinityLattice F q →+ V × V where
  toFun x := (coverPrincipalFinsupp D x.1.toMul + x.2.val, (lamD^[ell]) x.2.val)
  map_zero' := by
    have h := congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))
    have hh : coverPrincipalFinsupp D 1 = 0 := h
    change (coverPrincipalFinsupp D 1 + 0,(lamD^[ell]) 0) = (0,0)
    rw [hh,add_zero]
    exact congrArg (Prod.mk 0) (Function.iterate_fixed (map_zero lamD) ell)
  map_add' x y := by
    obtain ⟨u,U⟩ := x
    obtain ⟨v,W⟩ := y
    have h := congrArg Multiplicative.toAdd
      (map_mul (coverPrincipalFinsuppHom D) u.toMul v.toMul)
    have hh : coverPrincipalFinsupp D (u.toMul*v.toMul) =
        coverPrincipalFinsupp D u.toMul + coverPrincipalFinsupp D v.toMul := h
    change (coverPrincipalFinsupp D (u.toMul*v.toMul) + (U.val+W.val),
      (lamD^[ell]) (U.val+W.val)) = (_, _)
    rw [hh]
    congr 1
    · change _ = (coverPrincipalFinsupp D u.toMul + U.val) +
        (coverPrincipalFinsupp D v.toMul + W.val)
      abel
    · change _ = (lamD^[ell]) U.val + (lamD^[ell]) W.val
      induction ell with
      | zero => rfl
      | succ ell ih => rw [Function.iterate_succ_apply',ih,map_add,Function.iterate_succ_apply',
          Function.iterate_succ_apply']

/-- Relation subgroup on representatives. Restricting the ambient
pair space further to the level-ℓ numerator cannot change the
comparison of two pairs already there. -/
def relations (ell : ℕ) : AddSubgroup (V × V) := (relationMap D ell).range

abbrev PairClass (ell : ℕ) := (V × V) ⧸ (relations D ell)

theorem mem_relations_iff (ell : ℕ) (Z W : V) :
    (Z,W) ∈ relations D ell ↔
      ∃ (b : Lˣ) (U : infinityLattice F q),
        Z = coverPrincipalFinsupp D b + U.val ∧ W = (lamD^[ell]) U.val := by
  constructor
  · rintro ⟨⟨b,U⟩,h⟩
    exact ⟨b.toMul,U,(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩
  · rintro ⟨b,U,hz,hw⟩
    exact ⟨(Additive.ofMul b,U),Prod.ext hz.symm hw.symm⟩

/-- A relation with literally zero second coordinate is exactly a
principal divisor in the first coordinate, not just another
infinity correction modulo principal divisors. -/
theorem zero_second_relation (ell : ℕ) (Z : V) :
    (Z,0) ∈ relations D ell ↔ ∃ b : Lˣ, Z = coverPrincipalFinsupp D b := by
  rw [mem_relations_iff]
  constructor
  · rintro ⟨b,U,hZ,hU⟩
    have h := iterate_lambda_eq_zero D ell U.val U.property hU.symm
    rw [h,add_zero] at hZ
    exact ⟨b,hZ⟩
  · rintro ⟨b,rfl⟩
    exact ⟨b,0,by simp, (Function.iterate_fixed (map_zero lamD) ell).symm⟩

/-- If two representatives are equal at level ℓ and their second
coordinates are literally the same W, their first difference is the
principal divisor of an actual unit. The converse also holds. -/
theorem fixedPair_principal (ell : ℕ) (Z Z' W : V) :
    QuotientAddGroup.mk' (relations D ell) (Z,W) =
      QuotientAddGroup.mk' (relations D ell) (Z',W) ↔
      ∃ b : Lˣ, Z - Z' = coverPrincipalFinsupp D b := by
  change (((Z,W) : V × V) : PairClass D ell) = ((Z',W) : V × V) ↔ _
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change (Z-Z', W-W) ∈ relations D ell ↔ _
  rw [sub_self,zero_second_relation]

end
end PrimeFieldFactorization.RiemannRoch.FixedPairPrincipal
