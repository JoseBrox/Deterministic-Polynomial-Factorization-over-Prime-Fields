module

public import FactorizationAlgebra.RetainedFixedPairPrincipal
public import FactorizationAlgebra.RetainedMountedIndividualLive
public import FactorizationAlgebra.RetainedReachedNormPromise

/-! The same owner's actual signed correction enters the degree-zero
level numerator. The quotient below is restricted to that numerator;
we do not assume fixedness or nilpotence of the ambient pair space. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedLevelPair

noncomputable section

open FixedPairPrincipal (infinityLattice lambda_mem_lattice relations PairClass)
open MountedOwnerLive (LiveAt live_edge)

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d)
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
local notation "B" => RatFunc K
local notation "dec" => splitCoverDivisorDegree
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divD" => coverPrincipalFinsupp D
local notation "η" => terminalInfinitySeed D

omit [FiniteDimensional B L] in
private theorem iterate_add (ell : ℕ) (x y : V) :
    λ₀^[ell] (x+y) = λ₀^[ell] x + λ₀^[ell] y := by
  induction ell with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,map_add,Function.iterate_succ_apply',Function.iterate_succ_apply']

omit [FiniteDimensional B L] in
private theorem iterate_neg (ell : ℕ) (x : V) : λ₀^[ell] (-x) = -λ₀^[ell] x := by
  induction ell with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,map_neg,Function.iterate_succ_apply']

/-- The actual level numerator, imposing degree zero and the same
principal test on both coordinates before taking any quotient. -/
def numerator (ell : ℕ) : AddSubgroup (V × V) where
  carrier := { z | dec z.1 = 0 ∧ z.2 ∈ infinityLattice F Q ∧
    ∃ c : Lˣ, divD c = λ₀^[ell] z.1 - z.2 }
  zero_mem' := by
    refine ⟨map_zero _,(infinityLattice F Q).zero_mem,1,?_⟩
    change divD 1 = λ₀^[ell] 0 - 0
    rw [Function.iterate_fixed (map_zero λ₀),sub_zero]
    exact congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))
  add_mem' := by
    rintro ⟨x,X⟩ ⟨y,Y⟩ ⟨hx,hX,c,hc⟩ ⟨hy,hY,b,hb⟩
    have H := congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) c b)
    refine ⟨by change dec (x+y) = 0; rw [map_add,hx,hy,zero_add],
      (infinityLattice F Q).add_mem hX hY,c*b,?_⟩
    change divD (c*b) = λ₀^[ell] (x+y) - (X+Y)
    change divD (c*b) = divD c + divD b at H
    rw [H,hc,hb,iterate_add D]
    abel
  neg_mem' := by
    rintro ⟨x,X⟩ ⟨hx,hX,c,hc⟩
    have H := congrArg Multiplicative.toAdd (map_inv (coverPrincipalFinsuppHom D) c)
    refine ⟨by change dec (-x) = 0; rw [map_neg,hx,neg_zero],
      (infinityLattice F Q).neg_mem hX,c⁻¹,?_⟩
    change divD c⁻¹ = λ₀^[ell] (-x) - (-X)
    change divD c⁻¹ = -divD c at H
    rw [H,hc,iterate_neg D]
    abel

theorem relations_le_numerator (ell : ℕ) : relations D ell ≤ numerator D ell := by
  rintro ⟨Z,W⟩ h
  obtain ⟨b,U,rfl,rfl⟩ := (FixedPairPrincipal.mem_relations_iff D ell Z W).mp h
  have H (j : ℕ) : λ₀^[j] U.val ∈ infinityLattice F Q := by
    induction j with
    | zero => exact U.property
    | succ k ih => rw [Function.iterate_succ_apply']; exact lambda_mem_lattice D _ ih
  refine ⟨by change dec (divD b+U.val) = 0; rw [map_add,splitCoverDegree_principal D,U.property.2,zero_add],
    H ell,(initialLambdaUnit D)^[ell] b,?_⟩
  change divD ((initialLambdaUnit D)^[ell] b) = λ₀^[ell] (divD b+U.val) - λ₀^[ell] U.val
  rw [initialLambdaUnit_iterate_divisor,iterate_add D,add_sub_cancel_right]

/-- Relation subgroup on the true level numerator. -/
def levelRelations (ell : ℕ) : AddSubgroup (numerator D ell) :=
  (relations D ell).comap (numerator D ell).subtype

abbrev LevelClass (ell : ℕ) := (numerator D ell) ⧸ (levelRelations D ell)

/-- Compare with the existing ambient representative quotient
without attributing any geometric property to its other elements. -/
def toAmbient (ell : ℕ) : LevelClass D ell →+ PairClass D ell :=
  QuotientAddGroup.map (levelRelations D ell) (relations D ell) (numerator D ell).subtype le_rfl

theorem toAmbient_mk (ell : ℕ) (p : numerator D ell) :
    toAmbient D ell (QuotientAddGroup.mk' (levelRelations D ell) p) =
      QuotientAddGroup.mk' (relations D ell) p.val := rfl

theorem toAmbient_injective (ell : ℕ) : Function.Injective (toAmbient D ell) := by
  intro a b
  refine Quotient.inductionOn₂ a b (fun x y h => ?_)
  rw [QuotientAddGroup.eq_iff_sub_mem]
  change x.val-y.val ∈ relations D ell
  have h' : (x.val : PairClass D ell) = (y.val : PairClass D ell) := h
  exact QuotientAddGroup.eq_iff_sub_mem.mp h'

/-- The original comparison theorem applies to genuinely admitted
pairs. Equal second coordinates do not leave a residual infinity
relation on the first coordinates. -/
theorem level_same_second_principal (ell : ℕ) (x y : numerator D ell)
    (hSecond : x.val.2 = y.val.2) :
    QuotientAddGroup.mk' (levelRelations D ell) x =
      QuotientAddGroup.mk' (levelRelations D ell) y ↔
      ∃ b : Lˣ, x.val.1 - y.val.1 = divD b := by
  rw [← (toAmbient_injective D ell).eq_iff,toAmbient_mk,toAmbient_mk]
  rcases x with ⟨⟨Z,W⟩,hZ⟩
  rcases y with ⟨⟨Z',W'⟩,hZ'⟩
  change W = W' at hSecond
  subst W'
  exact FixedPairPrincipal.fixedPair_principal D ell Z Z' W

omit [FiniteDimensional B L] in
/-- The exact one-owner seed, not the sum over all original marks,
belongs to the degree-zero lattice on the original infinity sheets. -/
theorem seed_mem : η ∈ infinityLattice F Q := by
  let S : V := Finsupp.single (.inr 0) 1
  refine ⟨?_,?_⟩
  · intro p
    rw [terminalInfinitySeed,sub_apply,coverPrincipalFinsuppDeck_apply]
    change S (.inl _) - S (.inl p) = 0
    simp [S]
  · have H : η = -λ₀ S := by
      change coverPrincipalFinsuppDeck D S - S = -(S - coverPrincipalFinsuppDeck D S)
      exact (neg_sub _ _).symm
    rw [H,map_neg,splitCoverDegree_lambda D,neg_zero]

variable (hs : F.Separable)

/-- Subtract degree times the very same original ramification place.
It is of degree one and deck fixed; λ therefore keeps the same a. -/
def normalizeAt (t : K) (ht : F.IsRoot t) (S : V) : V :=
  S - dec S • postNormMark hs t ht

theorem normalizeAt_exact (t : K) (ht : F.IsRoot t) (S : V) :
    dec (normalizeAt hs t ht S) = 0 ∧ λ₀ (normalizeAt hs t ht S) = λ₀ S := by
  have hq : ((Q : ℕ) : K) ≠ 0 := (splitInfinity_primitive D).neZero'.out
  unfold normalizeAt
  refine ⟨?_,?_⟩
  · rw [map_sub,map_zsmul,postNormMark_degree D hq (splitInfinity_primitive D) hs t ht,
      smul_eq_mul,mul_one,sub_self]
  · have H : λ₀ (postNormMark hs t ht) = 0 := by
      change postNormMark hs t ht - coverPrincipalFinsuppDeck D (postNormMark hs t ht) = 0
      rw [postNormMark_deck D hs t ht,sub_self]
    rw [map_sub,map_zsmul,H,smul_zero,sub_zero]

/-- Transfer the genuine individual live witness through the same
signed edge, with the original correction unchanged. -/
theorem admit_signed (ell : ℕ) (hell : 2 ≤ ell) (t : K) (ht : F.IsRoot t)
    (U S : V) (a : Lˣ) (edge : U = λ₀ S + divD a)
    (live : LiveAt D η (ell-2) U) :
    let V₀ := normalizeAt hs t ht S
    U = λ₀ V₀ + divD a ∧ (V₀,η) ∈ numerator D ell := by
  obtain ⟨hDegree,hLam⟩ := normalizeAt_exact D hs t ht S
  let V₀ := normalizeAt hs t ht S
  change U = λ₀ V₀ + divD a ∧ (V₀,η) ∈ numerator D ell
  have hEdge : U = λ₀ V₀ + divD a := by rw [hLam]; exact edge
  have H := (live_edge D η U V₀ (ell-2) a hEdge).mp live
  have he : ell-2+1+1 = ell := by omega
  change ∃ c : Lˣ, divD c = λ₀^[ell-2+1+1] V₀ - η at H
  rw [he] at H
  exact ⟨hEdge,hDegree,seed_mem D,H⟩

/-- At the literally issued norm, take the orbit maximum for the
same actual a. Its degree-zero representative is admitted and the
restricted class maps to the literal ambient pair. -/
theorem admit_norm (ell : ℕ) (hell : 2 ≤ ell) (t : K) (ht : F.IsRoot t)
    (U : V) (live : LiveAt D η (ell-2) U)
    (G : B) (a b : Lˣ) (hn : Algebra.norm B (a : L) = G)
    (hb : (b : L) = algebraMap B L G) (hOrbit : postNormPrefix D U Q = divD b) :
    let S := postNormOrbitMaximum D (U-divD a)
    let V₀ := normalizeAt hs t ht S
    ∃ c : numerator D ell, c.val = (V₀,η) ∧ U = λ₀ V₀ + divD a ∧
      toAmbient D ell (QuotientAddGroup.mk' (levelRelations D ell) c) =
        QuotientAddGroup.mk' (relations D ell) (V₀,η) := by
  let S := postNormOrbitMaximum D (U-divD a)
  have hCycle : postNormPrefix D (U-divD a) Q = 0 := by
    change nextNormOrbitSumHom D (U-divD a) = 0
    rw [map_sub]
    change postNormPrefix D U Q - postNormPrefix D (divD a) Q = 0
    rw [hOrbit,reachedNorm_divisor D a b (by rw [hb,hn]),sub_self]
  have hS : λ₀ S = U-divD a := postNormOrbitMaximum_lambda D _ hCycle
  have H : U = λ₀ S + divD a := by rw [hS,sub_add_cancel]
  have ⟨hV,hLevel⟩ := admit_signed D hs ell hell t ht U S a H live
  exact ⟨⟨_,hLevel⟩,rfl,hV,rfl⟩

end
end PrimeFieldFactorization.RiemannRoch.IssuedLevelPair
