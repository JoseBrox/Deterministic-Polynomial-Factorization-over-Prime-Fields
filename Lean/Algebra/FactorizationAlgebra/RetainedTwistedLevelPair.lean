module

public import FactorizationAlgebra.RetainedIssuedLevelPair
public import FactorizationAlgebra.RetainedDivisorFrobeniusDeck
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Group.Hom.End

/-! The absolute coefficient Frobenius on the already issued level
class. The second coordinate is twisted by a literal finite geometric
sum of actual deck actions; no new quotient is introduced. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.TwistedLevelPair
noncomputable section
set_option maxHeartbeats 850000

open FixedPairPrincipal (infinityLattice relations mem_relations_iff)
open IssuedLevelPair (numerator levelRelations LevelClass)

def inverseExponent (p q : ℕ) : ℕ := p ^ (orderOf (p : ZMod q) - 1)

theorem inverseExponent_valid (p q : ℕ) [NeZero q] (hp : IsUnit (p : ZMod q)) :
    p * inverseExponent p q ≡ 1 [MOD q] := by
  obtain ⟨u,hu⟩ := hp
  have he : 0 < orderOf (p : ZMod q) := by
    rw [← hu,orderOf_units]
    exact orderOf_pos u
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,inverseExponent,Nat.cast_pow,Nat.cast_one,
    ← pow_succ',Nat.sub_add_cancel (Nat.succ_le_of_lt he),pow_orderOf_eq_one]

/-- Tameness of this cover supplies the modular inverse exponent. -/
theorem tame_unit {p q : ℕ} [Fact p.Prime] {E : Type} [Field E] [Algebra (ZMod p) E]
    (hq : (q : E) ≠ 0) : IsUnit (p : ZMod q) := by
  let _ : CharP E p := charP_of_injective_algebraMap (algebraMap (ZMod p) E).injective p
  apply ZMod.isUnit_prime_of_not_dvd Fact.out
  exact fun H => hq ((CharP.cast_eq_zero_iff E p q).mpr H)

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Finite E] [Algebra (ZMod p) E]
variable {F : (ZMod p)[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "F₀" => F.map (algebraMap (ZMod p) E)
local notation "L" => CoverFunctionField F₀ Q
local notation "V" => SplitCoverDivisor F₀ Q
local notation "B" => HeightOneSpectrum (CoverAffineIntegral F₀ Q)
local notation "R" => AddMonoid.End V
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap (ZMod p) E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap (ZMod p) E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap (ZMod p) E)) (n+1))]
variable (D : SplitKummerInfinityData (F.map (algebraMap (ZMod p) E)) (n+1) d)
variable (hq : ((n+1 : ℕ) : E) ≠ 0) (hF : Squarefree (F.map (algebraMap (ZMod p) E)))
omit [Finite E] [FiniteDimensional (RatFunc E) L] in
def deckEnd : R := (coverPrincipalFinsuppDeck D).toAddMonoidHom

omit [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] in
def froEnd : R := (DivisorFrobenius.action D hq hF).toAddMonoidHom

omit [Finite E] [FiniteDimensional (RatFunc E) L] in
def lambdaEnd : R := principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom

local notation "fro" => froEnd D hq hF
local notation "dec" => splitCoverDivisorDegree
local notation "deck" => deckEnd D
local notation "lam" => lambdaEnd D
local notation "divD" => coverPrincipalFinsupp D
local notation "Λ" => infinityLattice F₀ Q
local notation "b₀" => inverseExponent p Q

omit [Finite E] [FiniteDimensional (RatFunc E) L] in
/-- The sum uses the pth deck power and the actual modular inverse exponent. -/
def geometric : R := ∑ j ∈ Finset.range b₀, ((deck : R)^p)^j

omit [FiniteDimensional (RatFunc E) L] in
/-- Absolute action on a level second coordinate. -/
def secondAction (ell : ℕ) : R := geometric D ^ ell * fro

private theorem end_pow_apply {M : Type*} [AddCommGroup M] (a : AddMonoid.End M) (k : ℕ) (x : M) :
    (a^k) x = (a : M → M)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Function.iterate_succ_apply']
    exact congrArg a ih

omit [Finite E] in
private theorem deck_pow_period : (deck : R)^Q = 1 := by
  apply AddMonoidHom.ext
  intro x
  change ((deck : R)^Q) x = x
  rw [end_pow_apply]
  exact postNormDeck_period D x

omit [Finite E] in
private theorem deck_pow_inverse (hp : IsUnit (p : ZMod Q)) :
    (deck : R)^(p*b₀) = deck := by
  have h := inverseExponent_valid p Q hp
  have hper := deck_pow_period D
  calc
    (deck : R)^(p*b₀) = (deck : R)^(p*b₀ % Q) := pow_eq_pow_mod _ hper
    _ = (deck : R)^(1 % Q) := congrArg (fun x : ℕ => (deck : R)^x) h
    _ = deck := by rw [← pow_eq_pow_mod 1 hper,pow_one]

omit [FiniteDimensional (RatFunc E) L] in
theorem fro_deck : fro * (deck : R) = (deck : R)^p * fro := by
  apply AddMonoidHom.ext
  intro x
  change fro (deck x) = (((deck : R)^p) (fro x))
  rw [end_pow_apply]
  exact DivisorFrobenius.primeField_action_deck_twist D hq hF x

/-- The geometric sum repairs the semilinear twist on one lambda step. -/
theorem geometric_lambda (hp : IsUnit (p : ZMod Q)) :
    geometric D * fro * lam = lam * fro := by
  change geometric D * fro * (1-(deck : R)) = (1-(deck : R)) * fro
  have he : fro * (1-(deck : R)) = (1-(deck : R)^p) * fro := by
    rw [mul_sub,sub_mul,mul_one,one_mul,fro_deck]
  calc
    geometric D * fro * (1-(deck : R)) = geometric D * (fro * (1-(deck : R))) := mul_assoc _ _ _
    _ = geometric D * (1-(deck : R)^p) * fro := by rw [he,mul_assoc]
    _ = (1-(deck : R)) * fro := by
      rw [geometric,geom_sum_mul_neg,← pow_mul,deck_pow_inverse D hp]

omit [Finite E] [FiniteDimensional (RatFunc E) L] in
private theorem geometric_commutes_lambda : Commute (geometric D) lam := by
  change Commute (∑ j ∈ Finset.range b₀, ((deck : R)^p)^j) (1-(deck : R))
  refine Commute.sum_left _ _ _ (fun j _ => ?_)
  exact ((Commute.one_right _).sub_right (((Commute.refl (deck : R)).pow_left p).pow_left j))

/-- The literal level exponent works because the geometric sum
commutes with lambda. It is not replaced by an assumed naturality. -/
theorem second_lambda (hp : IsUnit (p : ZMod Q)) (ell : ℕ) :
    secondAction D hq hF ell * (lam : R)^ell = (lam : R)^ell * fro := by
  induction ell with
  | zero => simp [secondAction]
  | succ k ih =>
    change geometric D^(k+1) * fro * (lam : R)^(k+1) = (lam : R)^(k+1) * fro
    have H : geometric D^k * fro * (lam : R)^k = (lam : R)^k * fro := ih
    rw [pow_succ (geometric D),pow_succ' (lam : R)]
    calc
      geometric D^k * geometric D * fro * (lam * (lam : R)^k) =
          geometric D^k * ((geometric D * fro * lam) * (lam : R)^k) := by simp only [mul_assoc]
      _ = lam * (geometric D^k * fro * (lam : R)^k) := by
        rw [geometric_lambda D hq hF hp,← mul_assoc,← mul_assoc,
          ((geometric_commutes_lambda D).pow_left k).eq]
        simp only [mul_assoc]
      _ = lam * (lam : R)^k * fro := by rw [H,mul_assoc]

theorem second_lambda_apply (hp : IsUnit (p : ZMod Q)) (ell : ℕ) (Z : V) :
    secondAction D hq hF ell ((lam : V → V)^[ell] Z) = (lam : V → V)^[ell] (fro Z) := by
  have H := DFunLike.congr_fun (second_lambda D hq hF hp ell) Z
  change secondAction D hq hF ell (((lam : R)^ell) Z) = ((lam : R)^ell) (fro Z) at H
  rwa [end_pow_apply, end_pow_apply] at H

omit [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] in
theorem fro_lattice (W : V) (hW : W ∈ Λ) : fro W ∈ Λ := by
  refine ⟨fun v => ?_,?_⟩
  · change DivisorFrobenius.action D hq hF W (.inl v) = 0
    rw [DivisorFrobenius.action_apply,DivisorFrobenius.placeReadout_finite,hW.1]
  · change dec (DivisorFrobenius.action D hq hF W) = 0
    rw [DivisorFrobenius.degree_action,hW.2]

omit [Finite E] [FiniteDimensional (RatFunc E) L] in
private theorem deck_lattice (W : V) (hW : W ∈ Λ) : deck W ∈ Λ := by
  refine ⟨fun v => ?_,?_⟩
  · change coverPrincipalFinsuppDeck D W (.inl v) = 0
    rw [coverPrincipalFinsuppDeck_apply]
    exact hW.1 _
  · change dec (coverPrincipalFinsuppDeck D W) = 0
    rw [splitCoverDegree_deck,hW.2]

private theorem keeps_pow {M : Type*} [AddCommGroup M] (S : AddSubgroup M) (a : AddMonoid.End M)
    (ha : ∀ x ∈ S, a x ∈ S) (k : ℕ) (x : M) (hx : x ∈ S) :
    (a^k) x ∈ S := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [pow_succ']
    exact ha _ ih

omit [Finite E] [FiniteDimensional (RatFunc E) L] in
private theorem geometric_keeps (S : AddSubgroup V) (hS : ∀ x ∈ S, deck x ∈ S)
    (x : V) (hx : x ∈ S) : geometric D x ∈ S := by
  change (∑ j ∈ Finset.range b₀, ((deck : R)^p)^j) x ∈ S
  have H (s : Finset ℕ) : (∑ j ∈ s, ((deck : R)^p)^j) x =
      ∑ j ∈ s, (((deck : R)^p)^j) x := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      change (((deck : R)^p)^i) x + (∑ j ∈ s, ((deck : R)^p)^j) x = _
      rw [ih]
  rw [H]
  apply S.sum_mem
  intro j _
  exact keeps_pow S ((deck : R)^p) (fun y hy => keeps_pow S deck hS p y hy) j x hx

omit [FiniteDimensional (RatFunc E) L] in
theorem second_lattice (ell : ℕ) (W : V) (hW : W ∈ Λ) :
    secondAction D hq hF ell W ∈ Λ := by
  change (geometric D^ell) (fro W) ∈ Λ
  exact keeps_pow Λ (geometric D) (geometric_keeps D Λ (deck_lattice D)) ell _
    (fro_lattice D hq hF W hW)

private def principal : AddSubgroup V := (coverPrincipalFinsuppHom D).toAdditive.range

private theorem second_principal (ell : ℕ) (c : Lˣ) :
    ∃ c' : Lˣ, divD c' = secondAction D hq hF ell (divD c) := by
  have hc : fro (divD c) ∈ principal D := by
    refine ⟨Additive.ofMul (Units.map (CoefficientFrobenius.scheduled E F Q).toMonoidHom c),?_⟩
    exact DivisorFrobenius.principal_action D hq hF c
  have hd : ∀ x ∈ principal D, deck x ∈ principal D := by
    rintro x ⟨a,rfl⟩
    exact ⟨Additive.ofMul (coverPrincipalDeckUnits D a.toMul),coverPrincipalFinsupp_deck D a.toMul⟩
  have hm : secondAction D hq hF ell (divD c) ∈ principal D :=
    keeps_pow (principal D) (geometric D) (geometric_keeps D (principal D) hd) ell _ hc
  obtain ⟨a,ha⟩ := hm
  exact ⟨a.toMul,ha⟩

omit [FiniteDimensional (RatFunc E) L] in
/-- First coordinate: actual coefficient Frobenius. Second: repaired
level action. -/
def representativeAction (ell : ℕ) : V × V →+ V × V :=
  ((fro).comp (AddMonoidHom.fst V V)).prod
    ((secondAction D hq hF ell).comp (AddMonoidHom.snd V V))

theorem numerator_preserved (hp : IsUnit (p : ZMod Q)) (ell : ℕ) (x : V × V)
    (hx : x ∈ numerator D ell) : representativeAction D hq hF ell x ∈ numerator D ell := by
  obtain ⟨hdeg,hW,c,hc⟩ := hx
  obtain ⟨c',hc'⟩ := second_principal D hq hF ell c
  refine ⟨?_,second_lattice D hq hF ell x.2 hW,c',?_⟩
  · change dec (DivisorFrobenius.action D hq hF x.1) = 0
    rwa [DivisorFrobenius.degree_action]
  · change divD c' = (lam : V → V)^[ell] (fro x.1) - secondAction D hq hF ell x.2
    change divD c = (lam : V → V)^[ell] x.1 - x.2 at hc
    rw [hc',hc,map_sub,second_lambda_apply D hq hF hp]

theorem relations_preserved (hp : IsUnit (p : ZMod Q)) (ell : ℕ) (x : V × V)
    (hx : x ∈ relations D ell) : representativeAction D hq hF ell x ∈ relations D ell := by
  obtain ⟨c,U,hc,hU⟩ := (mem_relations_iff D ell x.1 x.2).mp hx
  apply (mem_relations_iff D ell _ _).mpr
  let c' := Units.map (CoefficientFrobenius.scheduled E F Q).toMonoidHom c
  let U' : Λ := ⟨fro U.val,fro_lattice D hq hF U.val U.property⟩
  refine ⟨c',U',?_,?_⟩
  · change fro x.1 = divD c' + fro U.val
    rw [hc,map_add,DivisorFrobenius.principal_action D hq hF c]
    rfl
  · change secondAction D hq hF ell x.2 = (lam : V → V)^[ell] (fro U.val)
    change x.2 = (lam : V → V)^[ell] U.val at hU
    rw [hU,second_lambda_apply D hq hF hp]

def onNumerator (hp : IsUnit (p : ZMod Q)) (ell : ℕ) : numerator D ell →+ numerator D ell where
  toFun x := ⟨representativeAction D hq hF ell x.val,numerator_preserved D hq hF hp ell x.val x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

/-- Endomorphism of the already existing restricted LevelClass. -/
def onLevelClass (hp : IsUnit (p : ZMod Q)) (ell : ℕ) : LevelClass D ell →+ LevelClass D ell :=
  QuotientAddGroup.map (levelRelations D ell) (levelRelations D ell) (onNumerator D hq hF hp ell)
    (fun x hx => relations_preserved D hq hF hp ell x.val hx)

theorem onLevelClass_mk (hp : IsUnit (p : ZMod Q)) (ell : ℕ) (x : numerator D ell) :
    onLevelClass D hq hF hp ell (QuotientAddGroup.mk' (levelRelations D ell) x) =
      QuotientAddGroup.mk' (levelRelations D ell) (onNumerator D hq hF hp ell x) := rfl

omit [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] in
theorem fro_mark (t : ZMod p) (hsep : (F₀).Separable)
    (ht : (F₀).IsRoot (algebraMap (ZMod p) E t)) :
    fro (postNormMark hsep (algebraMap (ZMod p) E t) ht) =
      postNormMark hsep (algebraMap (ZMod p) E t) ht := by
  change DivisorFrobenius.action D hq hF (Finsupp.single (.inl _) 1) = Finsupp.single (.inl _) 1
  rw [DivisorFrobenius.action_single]
  congr 1
  apply (DivisorFrobenius.placeReadout D hq hF).symm_apply_eq.mpr
  rw [DivisorFrobenius.placeReadout_finite,DivisorFrobenius.marked_pullback D hq hF t]

theorem fixed_literal_second (hp : IsUnit (p : ZMod Q)) (ell : ℕ) (U : V) (hU : fro U = U) :
    secondAction D hq hF ell ((lam : V → V)^[ell] U) = (lam : V → V)^[ell] U := by
  rw [second_lambda_apply D hq hF hp,hU]

end
end PrimeFieldFactorization.RiemannRoch.TwistedLevelPair
