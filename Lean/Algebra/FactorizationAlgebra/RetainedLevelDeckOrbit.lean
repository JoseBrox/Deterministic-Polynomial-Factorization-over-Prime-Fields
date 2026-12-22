module

public import FactorizationAlgebra.RetainedIssuedLevelPair
public import FactorizationAlgebra.RetainedTerminalInverse
public import FactorizationAlgebra.RetainedUniformOrbitPrincipal
public import Mathlib.Algebra.Group.Hom.End

/-! The actual deck orbit sum annihilates the restricted issued
level class. Both restrictions matter: the first divisor has degree
zero and the second lies in the degree-zero infinity lattice. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.LevelDeckOrbit
noncomputable section

open IssuedLevelPair (numerator levelRelations LevelClass)
open FixedPairPrincipal (infinityLattice relations)

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "L" => CoverFunctionField F Q
local notation "DV" => SplitCoverDivisor F Q
local notation "deg" => splitCoverDivisorDegree
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d)
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divD" => coverPrincipalFinsupp D
local notation "Λ" => infinityLattice F Q

omit [FiniteDimensional (RatFunc K) L] in
theorem deck_lattice (W : DV) (hW : W ∈ Λ) : deck W ∈ Λ := by
  refine ⟨fun v => ?_,?_⟩
  · rw [coverPrincipalFinsuppDeck_apply]
    exact hW.1 _
  · rw [splitCoverDegree_deck,hW.2]

omit [FiniteDimensional (RatFunc K) L] in
private theorem deck_commute_lambda : Function.Commute (deck : DV → DV) lam := by
  intro x
  change deck (x - deck x) = deck x - deck (deck x)
  exact map_sub _ _ _

omit [FiniteDimensional (RatFunc K) L] in
def pairDeck : DV × DV →+ DV × DV :=
  (deck).toAddMonoidHom.prodMap (deck).toAddMonoidHom

theorem numerator_deck (ell : ℕ) (x : DV × DV) (hx : x ∈ numerator D ell) :
    pairDeck D x ∈ numerator D ell := by
  obtain ⟨hz,hw,b,hb⟩ := hx
  refine ⟨?_,deck_lattice D _ hw,coverPrincipalDeckUnits D b,?_⟩
  · change deg (deck x.1) = 0
    rwa [splitCoverDegree_deck]
  · change divD (coverPrincipalDeckUnits D b) = lam^[ell] (deck x.1) - deck x.2
    rw [coverPrincipalFinsupp_deck,hb,map_sub,(deck_commute_lambda D).iterate_right ell |>.eq]

theorem relations_deck (ell : ℕ) (x : DV × DV) (hx : x ∈ relations D ell) :
    pairDeck D x ∈ relations D ell := by
  obtain ⟨b,U,hz,hw⟩ := (FixedPairPrincipal.mem_relations_iff D ell x.1 x.2).mp hx
  apply (FixedPairPrincipal.mem_relations_iff D ell _ _).mpr
  let U' : Λ := ⟨deck U.val,deck_lattice D _ U.property⟩
  refine ⟨coverPrincipalDeckUnits D b,U',?_,?_⟩
  · change deck x.1 = divD (coverPrincipalDeckUnits D b) + deck U.val
    rw [hz,map_add,coverPrincipalFinsupp_deck]
  · change deck x.2 = lam^[ell] (deck U.val)
    rw [hw,(deck_commute_lambda D).iterate_right ell |>.eq]

def numeratorDeck (ell : ℕ) : numerator D ell →+ numerator D ell where
  toFun x := ⟨pairDeck D x.val,numerator_deck D ell x.val x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

/-- The literal simultaneous deck on the already existing LevelClass. -/
def classDeck (ell : ℕ) : AddMonoid.End (LevelClass D ell) :=
  QuotientAddGroup.map (levelRelations D ell) (levelRelations D ell) (numeratorDeck D ell)
    (fun x hx => relations_deck D ell x.val hx)

theorem classDeck_mk (ell : ℕ) (x : numerator D ell) :
    classDeck D ell (QuotientAddGroup.mk' (levelRelations D ell) x) =
      QuotientAddGroup.mk' (levelRelations D ell) (numeratorDeck D ell x) := rfl

private theorem end_pow_apply {M : Type*} [AddCommGroup M] (a : AddMonoid.End M) (k : ℕ) (x : M) :
    (a^k) x = (a : M → M)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Function.iterate_succ_apply']
    exact congrArg a ih

private theorem end_sum_apply {M ι : Type*} [AddCommGroup M] (s : Finset ι)
    (a : ι → AddMonoid.End M) (x : M) : (∑ i ∈ s, a i) x = ∑ i ∈ s, a i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    change a i x + (∑ j ∈ s, a j) x = _
    rw [ih]

theorem classDeck_pow_mk (ell k : ℕ) (x : numerator D ell) :
    ((classDeck D ell)^k) (QuotientAddGroup.mk' (levelRelations D ell) x) =
      QuotientAddGroup.mk' (levelRelations D ell) ((numeratorDeck D ell : _ → _)^[k] x) := by
  rw [end_pow_apply]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,classDeck_mk]

theorem numeratorDeck_iterate_val (ell k : ℕ) (x : numerator D ell) :
    (((numeratorDeck D ell : _ → _)^[k]) x).val =
      ((deck : DV → DV)^[k] x.val.1,(deck : DV → DV)^[k] x.val.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
    change pairDeck D (((numeratorDeck D ell : _ → _)^[k]) x).val = _
    rw [ih]
    rfl

variable (hq : ((n+1 : ℕ) : K) ≠ 0) (hs : F.Separable) (hsp : F.Splits)

include hq hs hsp in
/-- The full orbit of *any signed degree-zero* first divisor is
 principal. No affine-effectiveness assumption is imposed. -/
theorem degree_zero_orbit_principal (Z : DV) (hZ : deg Z = 0) :
    ∃ b : Lˣ, postNormPrefix D Z Q = divD b := by
  let S := postNormPrefix D Z Q
  have hI : deck S = S := nextNorm_orbitSum_invariant D Z
  have hM : invariantMarkedRemainder S = 0 := fullNormOrbit_markedRemainder_zero D hs hsp Z
  have hDegree := invariantDivisor_pullback_degree D hq hsp hs S hI
  rw [hM,map_zero,zero_add] at hDegree
  change deg (postNormPrefix D Z Q) = (Q : ℤ) * invariantBaseDivisorDegree S at hDegree
  rw [nextNorm_prefix_degree,hZ,mul_zero] at hDegree
  have hn : (Q : ℤ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hS : invariantBaseDivisorDegree S = 0 := (mul_eq_zero.mp hDegree.symm).resolve_left hn
  have H := invariantDivisor_baseLine D hq hsp hs S hI
  rw [hM,hS,zero_smul,add_zero,zero_add] at H
  exact ⟨_,H⟩

theorem lattice_orbit_zero (W : DV) (hW : W ∈ Λ) : postNormPrefix D W Q = 0 := by
  let S := postNormPrefix D W Q
  have keep (j : ℕ) : postNormPrefix D W j ∈ Λ := by
    induction j with
    | zero => exact (Λ).zero_mem
    | succ j ih => exact (Λ).add_mem hW (deck_lattice D _ ih)
  have hS := keep Q
  have H : S = infinityDivisorOfSheets (fun i => S (.inr i)) := by
    apply Finsupp.ext
    intro v
    cases v with
    | inl v => rw [infinityDivisorOfSheets_affine]; exact hS.1 v
    | inr i => rw [infinityDivisorOfSheets_infinity]
  have hI : deck S = S := nextNorm_orbitSum_invariant D W
  have he (j : Fin Q) : S (.inr j) = S (.inr 0) := invariantInfinity_coeff_eq D S hI j
  have hdeg : deg S = 0 := hS.2
  rw [H,infinityDivisorOfSheets_degree] at hdeg
  change (∑ i : Fin Q, S (.inr i)) = 0 at hdeg
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hdeg
  have h0 := (mul_eq_zero.mp hdeg).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)
  apply Finsupp.ext
  intro v
  cases v with
  | inl v => exact hS.1 v
  | inr i => exact (he i).trans h0

include hq hs hsp in
/-- On every actual admitted representative, the sum of its literal
deck translates is a genuine relation, with zero second coordinate. -/
theorem orbit_representative_relation (ell : ℕ) (x : numerator D ell) :
    ((∑ j ∈ Finset.range Q, (numeratorDeck D ell : _ → _)^[j] x : numerator D ell).val) ∈ relations D ell := by
  have H (j : ℕ) :
      ((∑ i ∈ Finset.range j, (numeratorDeck D ell : _ → _)^[i] x : numerator D ell).val) =
        (postNormPrefix D x.val.1 j,postNormPrefix D x.val.2 j) := by
    induction j with
    | zero => rfl
    | succ k ih =>
      rw [Finset.sum_range_succ]
      change (↑(∑ i ∈ Finset.range k, (numeratorDeck D ell : _ → _)^[i] x : numerator D ell)
        : DV × DV) + (((numeratorDeck D ell : _ → _)^[k]) x).val = _
      rw [ih,numeratorDeck_iterate_val,nextNorm_prefix_add_power,nextNorm_prefix_add_power]
      rfl
  have hz : deg x.val.1 = 0 := x.property.1
  have hw : x.val.2 ∈ Λ := x.property.2.1
  rw [H,lattice_orbit_zero D x.val.2 hw,FixedPairPrincipal.zero_second_relation]
  exact degree_zero_orbit_principal D hq hs hsp x.val.1 hz

include hq hs hsp in
/-- Annihilation is on IssuedLevelPair.LevelClass, not on all pairs or
all divisors. This is the actual range-Q sum of deck powers. -/
theorem orbit_sum_zero (ell : ℕ) : (∑ j ∈ Finset.range Q, (classDeck D ell)^j) = 0 := by
  apply AddMonoidHom.ext
  intro y
  refine Quotient.inductionOn y (fun x => ?_)
  change (∑ j ∈ Finset.range Q, (classDeck D ell)^j)
    (QuotientAddGroup.mk' (levelRelations D ell) x) = 0
  rw [end_sum_apply]
  simp only [classDeck_pow_mk]
  rw [← map_sum]
  change ((↑(∑ j ∈ Finset.range Q, (numeratorDeck D ell : _ → _)^[j] x) : LevelClass D ell)) =
    ((↑(0 : numerator D ell) : LevelClass D ell))
  rw [QuotientAddGroup.eq_iff_sub_mem,sub_zero]
  exact orbit_representative_relation D hq hs hsp ell x


/-- Lambda on the same restricted class, with the original 1-deck sign. -/
def classLambda (ell : ℕ) : AddMonoid.End (LevelClass D ell) :=
  1 - classDeck D ell

include hq hs hsp in
/-- The prime scalar is the (q−1)st lambda power times an integral
polynomial in the actual class deck. -/
theorem prime_scalar_factor [Fact (Nat.Prime (n+1))] (ell : ℕ) :
    ∃ P : ℤ[X], classLambda D ell^n * P.eval₂ (Int.castRingHom (AddMonoid.End (LevelClass D ell))) (classDeck D ell) =
      ((Q : ℕ) : AddMonoid.End (LevelClass D ell)) := by
  obtain ⟨P,hP⟩ := terminalCyclotomicScalar Q (classDeck D ell) (orbit_sum_zero D hq hs hsp ell)
  exact ⟨P,by simpa only [classLambda,Nat.add_sub_cancel] using hP⟩

end
end PrimeFieldFactorization.RiemannRoch.LevelDeckOrbit
