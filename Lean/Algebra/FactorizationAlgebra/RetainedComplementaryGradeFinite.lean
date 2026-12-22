module

public import FactorizationAlgebra.RetainedComplementaryPrefixIdeal
public import FactorizationAlgebra.RetainedCubicGradeTwoFinite

/-! The finite signed coefficient lattice at every grade, carried by
the complementary prefix ideal of the actual reached divisor. A
single common divisor, the different times the full-orbit polynomial,
suffices; each column is a deck translate of a supplied integral column.
This does not compute the prefix bases or their reduced infinity frames. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "Q" => (n+1)
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "J" => Fin Q
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "emb" => algebraMap B L
local notation "ord" => coverAffinePrincipalCoeff F Q
local notation "Y" => coverBranchCoordinate (F := F) (q := Q)
local notation "δ" => issuedMergeDifferent F n
local instance instComplementGradeDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L
local instance instComplementGradeFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension Kb L

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "σ" => coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A Kb L B σ
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "divL" => coverPrincipalFinsupp D

theorem complementaryNorm_constOrder (c : K) (hc : c ≠ 0) (p : P) :
    ord (algebraMap K L c) p = 0 := by
  let x := algebraMap K L c
  have hx : x ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr hc
  have hi : IsIntegral A x := by
    rw [show x = algebraMap K L c from rfl,IsScalarTower.algebraMap_apply K A L]
    exact isIntegral_algebraMap
  have hj : IsIntegral A x⁻¹ := by
    rw [show x = algebraMap K L c from rfl,← map_inv₀,IsScalarTower.algebraMap_apply K A L]
    exact isIntegral_algebraMap
  have h₁ := (coverAffine_integral_iff_nonnegative_orders _ hx).mp hi p
  have h₂ := (coverAffine_integral_iff_nonnegative_orders _ (inv_ne_zero hx)).mp hj p
  have H := normSlope_mul_order p hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,show ord (1 : L) p = 0 by simp [coverAffinePrincipalCoeff]] at H
  change ord x p = 0
  omega

include hq in
theorem complementaryNorm_differentOrder (hsplit : F.Splits) (p : P) :
    ord δ p = (n : ℤ)*actualBranchDivisor (q := Q) D.monic hs (.inl p) := by
  let c : K := (Q : ℕ)
  have hc : algebraMap K L c ≠ 0 := (_root_.map_ne_zero (algebraMap K L)).mpr hq
  have hY := coverBranchCoordinate_ne_zero (q := Q) D.monic
  have hbranch : ord Y p = actualBranchDivisor (q := Q) D.monic hs (.inl p) := by
    have H := congrArg (fun E : V => E (.inl p))
      (coverBranchCoordinate_divisor D hq (splitInfinity_primitive D) hsplit hs)
    rw [sub_apply,smul_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,smul_zero,sub_zero] at H
    exact H
  have hp (s : ℕ) : ord (Y^s) p = (s : ℤ)*ord Y p := by
    induction s with
    | zero => simp [coverAffinePrincipalCoeff]
    | succ s ih => rw [pow_succ,normSlope_mul_order p (pow_ne_zero _ hY) hY,ih,Nat.cast_succ,add_mul,one_mul]
  rw [issuedMergeDifferent,normSlope_mul_order p hc (pow_ne_zero _ hY),
    complementaryNorm_constOrder c hq,zero_add,hp,hbranch]

def complementaryNormDen (g : A) : L := δ * coverPolynomial F Q g

/-- Literal coefficient column. The numerator comes from the carried
basis at grade Q−b, transported by exactly b deck steps. -/
def complementaryNormColumn (g : A) (b : J) (a : B) : L :=
  (σ^b.val) (emb a) / complementaryNormDen (F := F) (n := n) g

include D hq in
omit [FiniteDimensional Kb L] [IsGalois Kb L] in
theorem complementaryNormDen_ne_zero (g : A) (hg : g ≠ 0) :
    complementaryNormDen (F := F) (n := n) g ≠ 0 :=
  mul_ne_zero (issuedMergeDifferent_ne_zero D hq) (basePolynomial_map_ne_zero hg)

include hq in
theorem complementaryNorm_order_complement (hsplit : F.Splits) (W : V) (g : A) (hg : g ≠ 0)
    (hgDiv : postNormPrefix D W Q =
      divL (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg))) (b : J) (p : P) :
    ord (complementaryNormDen (F := F) (n := n) g) p + normFiniteRequirement D W hs b.val p =
      (deck^[b.val] (postNormPrefix D W (Q-b.val))) (.inl p) := by
  have hp := congrArg (fun E : V => E (.inl p)) hgDiv
  change postNormPrefix D W Q (.inl p) = ord (coverPolynomial F Q g) p at hp
  have hcat := carriedNormPrefix_concat D W b.val (Q-b.val)
  rw [Nat.add_sub_of_le b.isLt.le] at hcat
  rw [complementaryNormDen,normSlope_mul_order p (issuedMergeDifferent_ne_zero D hq)
    (basePolynomial_map_ne_zero hg),complementaryNorm_differentOrder D hs hq hsplit,
    ← hp,normFiniteRequirement_apply,hcat,add_apply]
  ring

include hq in
set_option maxHeartbeats 850000 in
/-- Multiplication by the common divisor identifies the desired signed
lattice with the deck image of the carried complementary prefix.
Both inclusions use genuine finite valuations of the same cover. -/
theorem complementaryNormFinite_exact (hsplit : F.Splits) (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (g : A) (hg : g ≠ 0)
    (hgDiv : postNormPrefix D W Q =
      divL (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg)))
    (b : J) (z : L) :
    (z = 0 ∨ ∀ p : P, normFiniteRequirement D W hs b.val p ≤ ord z p) ↔
      ∃ a : B, a ∈ carriedNormPrefixIdeal D I (Q-b.val) ∧ z = complementaryNormColumn D g b a := by
  let I' := carriedNormPrefixIdeal D I (Q-b.val)
  let C₀ := complementaryNormDen (F := F) (n := n) g
  let T := deck^[b.val] (postNormPrefix D W (Q-b.val))
  have hc : C₀ ≠ 0 := complementaryNormDen_ne_zero D hq g hg
  have hi : (retainedDeckIdeal D)^[b.val] I' = effectiveAffineIdeal (roundedOrbitExponents T) := by
    unfold I' T
    rw [carriedNormPrefixIdeal_exact D I W hI hf,carriedNormPrefixDeck_exact D]
  have hT (p : P) : 0 ≤ T (.inl p) :=
    carriedNormPrefixDeck_nonnegative D _ (roundedOrbitPrefix_finite_nonnegative D W hf _) _ p
  have hExp (p : P) : (roundedOrbitExponents T p : ℤ) = T (.inl p) := Int.toNat_of_nonneg (hT p)
  by_cases hz : z = 0
  · subst z
    constructor
    · intro _
      exact ⟨0,Ideal.zero_mem _,by simp [complementaryNormColumn]⟩
    · simp
  rw [or_iff_right hz]
  have horders : (∀ p : P, normFiniteRequirement D W hs b.val p ≤ ord z p) ↔
      ∀ p : P, (roundedOrbitExponents T p : ℤ) ≤ ord (C₀*z) p := by
    apply forall_congr' fun p => ?_
    have H := complementaryNorm_order_complement D hs hq hsplit W g hg hgDiv b p
    change ord C₀ p + normFiniteRequirement D W hs b.val p = T (.inl p) at H
    rw [hExp,← H,normSlope_mul_order p hc hz,add_le_add_iff_left]
  rw [horders]
  constructor
  · intro H
    have hint := (coverAffine_integral_iff_nonnegative_orders _ (mul_ne_zero hc hz)).mpr
      (fun p => (Int.natCast_nonneg (roundedOrbitExponents T p)).trans (H p))
    obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff («A» := B)).mp hint
    have hyI : y ∈ (retainedDeckIdeal D)^[b.val] I' := by
      rw [hi,effectiveAffineIdeal_mem_iff_orders]
      exact Or.inr fun p => by rw [hy]; exact H p
    obtain ⟨a,ha,he⟩ := (carriedNormPrefixDeck_mem D I' b.val y).mp hyI
    refine ⟨a,ha,?_⟩
    change z = (σ^b.val) (emb a)/C₀
    rw [← carriedNormPrefixDeck_value D,he,hy,mul_comm C₀,mul_div_cancel_right₀ _ hc]
  · rintro ⟨a,ha,he⟩
    let y := τ^[b.val] a
    have hy : y ∈ (retainedDeckIdeal D)^[b.val] I' :=
      (carriedNormPrefixDeck_mem D I' b.val y).mpr ⟨a,ha,rfl⟩
    have hcol : complementaryNormColumn D g b a = emb y / C₀ := by
      unfold complementaryNormColumn y
      rw [carriedNormPrefixDeck_value D]
    have hyne : y ≠ 0 := by
      intro hh
      exact hz (by rw [he,hcol,hh,map_zero,zero_div])
    rw [hi,effectiveAffineIdeal_mem_iff_orders,or_iff_right hyne] at hy
    have H : emb y = C₀*z := by
      rw [he,hcol,mul_comm C₀,div_mul_cancel₀ _ hc]
    rwa [H] at hy

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
private def complementaryNormLinear (g : A) (b : J) : B →ₗ[A] L :=
  (complementaryNormDen (F := F) (n := n) g)⁻¹ •
    (((σ^b.val).restrictScalars A).toLinearEquiv.toLinearMap.comp
      (IsScalarTower.toAlgHom A B L).toLinearMap)

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
private theorem complementaryNormLinear_value (g : A) (b : J) (a : B) :
    complementaryNormLinear D g b a = complementaryNormColumn D g b a := by
  change (complementaryNormDen (F := F) (n := n) g)⁻¹ * (σ^b.val) (emb a) =
    (σ^b.val) (emb a) / complementaryNormDen (F := F) (n := n) g
  rw [div_eq_mul_inv,mul_comm]

include hq in
set_option maxHeartbeats 900000 in
/-- Transport the supplied integral basis without an adjugate or
denominator selection. The result gives actual columns and unique
expansion in the entire signed finite order lattice. -/
theorem complementaryNormBasis_exact (hsplit : F.Splits) (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hf : ∀ p : P, 0 ≤ W (.inl p)) (g : A) (hg : g ≠ 0)
    (hgDiv : postNormPrefix D W Q =
      divL (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg)))
    (b : J) (basis : Module.Basis J A ↥(affineIdealModule (carriedNormPrefixIdeal D I (Q-b.val)))) :
    let col := fun i : J => complementaryNormColumn D g b (basis i).val
    (∀ i : J, ∀ p : P, normFiniteRequirement D W hs b.val p ≤ ord (col i) p) ∧
    ∀ z : L, (z = 0 ∨ ∀ p : P, normFiniteRequirement D W hs b.val p ≤ ord z p) ↔
      ∃! c : J → A, z = ∑ i : J, (algebraMap A Kb (c i)) • col i := by
  dsimp only
  let I' := carriedNormPrefixIdeal D I (Q-b.val)
  let f := complementaryNormLinear D g b
  have hf' : Function.Injective f := by
    intro x y he
    change complementaryNormLinear D g b x = complementaryNormLinear D g b y at he
    rw [complementaryNormLinear_value,complementaryNormLinear_value] at he
    change (σ^b.val) (emb x)/_ = (σ^b.val) (emb y)/_ at he
    exact (IsIntegralClosure.algebraMap_injective B A L) ((σ^b.val).injective
      ((div_left_inj₀ (complementaryNormDen_ne_zero D hq g hg)).mp he))
  have H (y : I') :
      f y.val = ∑ i : J, (algebraMap A Kb (basis.equivFun y i)) • complementaryNormColumn D g b (basis i).val := by
    have H₀ := congrArg Subtype.val (basis.sum_repr y)
    simp only [Submodule.coe_sum,Submodule.coe_smul] at H₀
    rw [← H₀,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have h : basis.repr y i = basis.equivFun y i := rfl
    rw [map_smul,h]
    change basis.equivFun y i • f (basis i).val = (algebraMap A Kb (basis.equivFun y i)) • _
    rw [show f (basis i).val = _ from complementaryNormLinear_value D g b (basis i).val,
      Algebra.smul_def,Algebra.smul_def,IsScalarTower.algebraMap_apply A Kb L]
  have Hb (c : J → A) :
      f (basis.equivFun.symm c).val = ∑ i : J, (algebraMap A Kb (c i)) • complementaryNormColumn D g b (basis i).val := by
    have H' := H (basis.equivFun.symm c)
    rw [LinearEquiv.apply_symm_apply] at H'
    exact H'
  have hex := complementaryNormFinite_exact D hs hq hsplit I W hI hf g hg hgDiv b
  refine ⟨?_,fun z => ?_⟩
  · intro i
    have H' := (hex (complementaryNormColumn D g b (basis i).val)).mpr ⟨(basis i).val,(basis i).property,rfl⟩
    have hn : complementaryNormColumn D g b (basis i).val ≠ 0 := by
      rw [← complementaryNormLinear_value D]
      exact (map_ne_zero_iff f hf').mpr (fun H₀ => basis.ne_zero i (Subtype.ext H₀))
    exact H'.resolve_left hn
  · rw [hex]
    constructor
    · rintro ⟨a,ha,he⟩
      let a' : I' := ⟨a,ha⟩
      rw [← complementaryNormLinear_value D] at he
      refine ⟨basis.equivFun a',he.trans (H a'),?_⟩
      intro c hc
      have hh : f (basis.equivFun.symm c).val = f a'.val := (Hb c).trans (hc.symm.trans he)
      exact (LinearEquiv.symm_apply_eq _).mp (Subtype.ext (hf' hh))
    · rintro ⟨c,hc,_⟩
      exact ⟨(basis.equivFun.symm c).val,(basis.equivFun.symm c).property,
        hc.trans ((Hb c).symm.trans (complementaryNormLinear_value D g b _))⟩

end
end PrimeFieldFactorization.RiemannRoch
