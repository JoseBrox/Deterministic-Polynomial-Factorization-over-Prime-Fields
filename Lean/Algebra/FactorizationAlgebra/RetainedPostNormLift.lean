module

public import FactorizationAlgebra.RetainedPreparedInitial
public import Mathlib.Order.Preorder.Finsupp

/-! The post-norm division constructor of the public proof. Its computed
input is the adapted norm solution, not the existential effective
divisor furnishing its correctness theorem. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
open IsDedekindDomain
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K]
variable {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => CoverPrincipalPlace F q

variable (D : SplitKummerInfinityData F q d)
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

omit [FiniteDimensional (RatFunc K) L] in
private theorem postNormDeckIterate (n : ℕ) (E : V) (p : P) :
    (deck ^[n] E) p = E ((coverPrincipalDeckIndex D)^[n] p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',coverPrincipalFinsuppDeck_apply,ih,Function.iterate_succ_apply]

omit [FiniteDimensional (RatFunc K) L] in
private theorem postNormDeckIndex_finite (n : ℕ) (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
    (coverPrincipalDeckIndex D)^[n] (.inl p) =
      .inl (coverGaloisPlacePullback (A := K[X])
        ((coverKummerGenerator F q D.zeta D.zeta_pow_eq_one)^n) p) := by
  let σ := coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
  induction n with
  | zero =>
    simp only [Function.iterate_zero_apply,pow_zero]
    congr 1
    apply HeightOneSpectrum.ext
    apply Ideal.ext
    intro x
    change x ∈ p.asIdeal ↔ (galRestrict K[X] (RatFunc K) L (CoverAffineIntegral F q) 1) x ∈
      p.asIdeal
    rw [map_one]
    rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change Sum.inl (coverGaloisPlacePullback (A := K[X]) σ
      (coverGaloisPlacePullback (A := K[X]) (σ^n) p)) =
        Sum.inl (coverGaloisPlacePullback (A := K[X]) (σ^(n+1)) p)
    rw [← coverGaloisPlacePullback_comp,pow_succ]

omit [FiniteDimensional (RatFunc K) L] in
private theorem postNormDeckIndex_infinity (n : ℕ) (j : Fin q) :
    (coverPrincipalDeckIndex D)^[n] (.inr j) = .inr (j - Fin.ofNat q n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    change Sum.inr ((finRotate q).symm (j - Fin.ofNat q n)) = Sum.inr (j - Fin.ofNat q (n+1))
    rw [finRotate_symm_apply]
    congr 1
    have H : Fin.ofNat q (n+1) = Fin.ofNat q n + 1 := by
      apply Fin.ext
      exact Nat.add_mod n 1 q
    rw [H]
    abel

/-- The actual divisor transport has period q on the entire carrier,
including residue fields with non-full closed-point orbits. -/
theorem postNormDeck_period (E : V) : deck ^[q] E = E := by
  classical
  let σ := coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
  have hc : Nat.card (L ≃ₐ[RatFunc K] L) = q :=
    (IsGalois.card_aut_eq_finrank (RatFunc K) L).trans
      (coverKummer_galois_degree F (NeZero.ne q) Fact.out _ (splitInfinity_primitive D)).2
  have hs : σ ^ q = 1 := by
    exact (congrArg (fun n : ℕ => σ ^ n) hc).symm.trans pow_card_eq_one'
  ext p
  rw [postNormDeckIterate]
  cases p with
  | inl p =>
    rw [postNormDeckIndex_finite]
    change E (.inl (coverGaloisPlacePullback (A := K[X]) (σ^q) p)) = _
    rw [hs,← pow_zero σ,← postNormDeckIndex_finite D 0 p]
    rfl
  | inr j =>
    rw [postNormDeckIndex_infinity]
    simp

/-- Prefix 0 is zero. Prefix n+1 is E plus σ of prefix n. -/
def postNormPrefix (E : V) : ℕ → V
  | 0 => 0
  | n+1 => E + deck (postNormPrefix E n)

/-- Take the coefficientwise maximum of one cycle of orbit prefixes.
No search for a divisor antecedent and no enumeration of curve points. -/
def postNormOrbitMaximum (E : V) : V :=
  (Finset.range q).sup' (⟨0,Finset.mem_range.mpr (NeZero.pos q)⟩) (postNormPrefix D E)

omit [FiniteDimensional (RatFunc K) L] in
theorem postNormOrbitMaximum_apply (E : V) (p : P) :
    postNormOrbitMaximum D E p =
      (Finset.range q).sup' (⟨0,Finset.mem_range.mpr (NeZero.pos q)⟩)
        (fun i => postNormPrefix D E i p) :=
  Finset.apply_sup'_eq_sup'_comp _ (fun x : V => x p) (fun _ _ => rfl)

omit [FiniteDimensional (RatFunc K) L] in
theorem postNormPrefix_lambda (A : V) (n : ℕ) :
    postNormPrefix D (lam A) n = A - deck ^[n] A := by
  induction n with
  | zero => simp [postNormPrefix]
  | succ n ih =>
    rw [postNormPrefix,ih,map_sub,Function.iterate_succ_apply']
    change (A-deck A) + (deck A-deck (deck ^[n] A)) = _
    abel

omit [FiniteDimensional (RatFunc K) L] in
/-- Zero cyclic prefix is enough for the exact inverse identity; an
effective adapted divisor is not needed to prove the sign relation. -/
theorem postNormOrbitMaximum_lambda (E : V) (hcycle : postNormPrefix D E q = 0) :
    lam (postNormOrbitMaximum D E) = E := by
  let Z := postNormOrbitMaximum D E
  have hs : (Finset.range q).Nonempty := ⟨0,Finset.mem_range.mpr (NeZero.pos q)⟩
  have hmax (p : P) : (E+deck Z) p =
      (Finset.range q).sup' hs (fun j => postNormPrefix D E (j+1) p) := by
    change E p + (deck Z) p = _
    rw [coverPrincipalFinsuppDeck_apply]
    change E p + postNormOrbitMaximum D E (coverPrincipalDeckIndex D p) = _
    rw [postNormOrbitMaximum_apply]
    have H := Finset.apply_sup'_eq_sup'_comp hs (f := fun j =>
      postNormPrefix D E j (coverPrincipalDeckIndex D p)) (fun v => E p+v)
      (by intro a b; change E p + max a b = max (E p+a) (E p+b); omega)
    rw [H]
    congr 1
    funext j
    change E p + postNormPrefix D E j (coverPrincipalDeckIndex D p) = _
    rw [postNormPrefix,add_apply,coverPrincipalFinsuppDeck_apply]
  have he (p : P) : Z p = (E+deck Z) p := by
    rw [hmax,show Z = postNormOrbitMaximum D E from rfl,postNormOrbitMaximum_apply]
    apply le_antisymm
    · apply Finset.sup'_le
      intro i hi
      cases i with
      | zero =>
        have hj : q-1 ∈ Finset.range q := Finset.mem_range.mpr (by have := NeZero.pos q; omega)
        have hq : q-1+1 = q := by have := NeZero.pos q; omega
        have H := Finset.le_sup' (fun j => postNormPrefix D E (j+1) p) hj
        rw [hq,hcycle,zero_apply] at H
        exact H
      | succ i =>
        exact Finset.le_sup' (fun j => postNormPrefix D E (j+1) p)
          (Finset.mem_range.mpr (Nat.lt_of_succ_lt (Finset.mem_range.mp hi)))
    · apply Finset.sup'_le
      intro i hi
      have hi' := Finset.mem_range.mp hi
      by_cases hj : i+1 < q
      · exact Finset.le_sup' (fun j => postNormPrefix D E j p) (Finset.mem_range.mpr hj)
      · have hq : i+1 = q := by omega
        have H := Finset.le_sup' (fun j => postNormPrefix D E j p)
          (Finset.mem_range.mpr (NeZero.pos q))
        rw [hq,hcycle,zero_apply]
        exact H
  ext p
  have H := he p
  change Z p - (deck Z) p = E p
  change Z p = E p + (deck Z) p at H
  omega

omit [FiniteDimensional (RatFunc K) L] in
theorem postNormOrbitMaximum_nonnegative (E : V) : 0 ≤ postNormOrbitMaximum D E := by
  intro p
  rw [postNormOrbitMaximum_apply]
  exact Finset.le_sup' (fun j => postNormPrefix D E j p)
    (Finset.mem_range.mpr (NeZero.pos q))

omit [FiniteDimensional (RatFunc K) L] in
theorem postNormOrbitMaximum_finite (E : V) (hE : ∀ j, E (.inr j) = 0) (j : Fin q) :
    postNormOrbitMaximum D E (.inr j) = 0 := by
  have H (n : ℕ) (i : Fin q) : postNormPrefix D E n (.inr i) = 0 := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      change E (.inr i) + deck (postNormPrefix D E n) (.inr i) = 0
      rw [hE,coverPrincipalFinsuppDeck_apply,zero_add]
      exact ih _
  rw [postNormOrbitMaximum_apply]
  exact Finset.sup'_eq_of_forall _ _ (fun n _ => H n j)

omit [FiniteDimensional (RatFunc K) L] in
theorem postNormOrbitMaximum_le (A : V) (hA : 0 ≤ A) : postNormOrbitMaximum D (lam A) ≤ A := by
  intro p
  rw [postNormOrbitMaximum_apply]
  apply Finset.sup'_le
  intro i _
  rw [postNormPrefix_lambda,sub_apply,postNormDeckIterate]
  exact sub_le_self _ (hA _)

section Uniform

variable (hq : (q : K) ≠ 0) (hz : IsPrimitiveRoot D.zeta q)

/-- The original ramification place, with closed-point multiplicity one. -/
def postNormMark (hsep : F.Separable) (t : K) (ht : F.IsRoot t) : V :=
  Finsupp.single (Sum.inl (markedAffineCenter hsep t ht)) 1

omit [FiniteDimensional (RatFunc K) L] in
theorem postNormMark_deck (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    deck (postNormMark hsep t ht) = postNormMark hsep t ht := by
  let p : P := Sum.inl (markedAffineCenter hsep t ht)
  have he : coverPrincipalDeckEquiv D p = p := by
    rw [coverPrincipalDeckEquiv_apply]
    change Sum.inl (coverGaloisPlacePullback (A := K[X])
      (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one) (markedAffineCenter hsep t ht)) = p
    exact congrArg Sum.inl (branchGlobalPlace_deck_fixed F q t _ ht _ D.zeta D.zeta_pow_eq_one)
  change Finsupp.domCongr (coverPrincipalDeckEquiv D).symm (Finsupp.single p (1:ℤ)) =
    Finsupp.single p 1
  rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single,(Equiv.symm_apply_eq _).mpr he.symm]

theorem postNormInfinity_deck : deck (baseInfinityPullback D hq hz) = baseInfinityPullback D hq hz := by
  rw [baseInfinityPullback_eq_all]
  ext p
  rw [coverPrincipalFinsuppDeck_apply]
  cases p with
  | inl p =>
    change infinityDivisorOfSheets _ (Sum.inl _) = infinityDivisorOfSheets _ (Sum.inl p)
    simp
  | inr j =>
    change infinityDivisorOfSheets _ (Sum.inr _) = infinityDivisorOfSheets _ (Sum.inr j)
    simp

/-- Literal invariant rounding relation at the same marked root. -/
theorem postNormMark_linear_divisor (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    let lin := Units.mk0 (coverPolynomial F q (X-C t)) (basePolynomial_map_ne_zero (X_sub_C_ne_zero t))
    divisor lin = q • postNormMark hsep t ht - baseInfinityPullback D hq hz := by
  dsimp only
  rw [baseInfinityPullback_eq_all]
  ext p
  cases p with
  | inl p =>
    rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff,Units.val_mk0,markedLinear_affine_pullback hsep t ht,
      sub_apply,infinityDivisorOfSheets_affine,sub_zero,smul_apply]
    by_cases hp : p = markedAffineCenter hsep t ht
    · simp [postNormMark,hp]
    · have hne : Sum.inl p ≠ (Sum.inl (markedAffineCenter hsep t ht) : P) :=
        Sum.inl_injective.ne hp
      simp [postNormMark,hp,hne]
  | inr j =>
    rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff,Units.val_mk0,
      basePolynomial_infinityOrder (X-C t) D j (X_sub_C_ne_zero t),
      natDegree_X_sub_C,sub_apply,infinityDivisorOfSheets_infinity,smul_apply]
    simp [postNormMark]

include hq hz in
theorem postNormMark_degree (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    splitCoverDivisorDegree (postNormMark (q := q) hsep t ht) = 1 := by
  let lin := Units.mk0 (coverPolynomial F q (X-C t)) (basePolynomial_map_ne_zero (X_sub_C_ne_zero t))
  have H := splitCoverDegree_principal D lin
  rw [postNormMark_linear_divisor D hq hz hsep t ht,map_sub,map_nsmul,
    baseInfinityPullback_degree,nsmul_eq_mul,sub_eq_zero] at H
  have hn : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  exact mul_left_cancel₀ (ne_of_gt hn) (H.trans (mul_one _).symm)

/-- Uniform rounding uses integer Euclidean division, including the
empty effective divisor case. -/
def postNormLiftPole (a : ℤ) (q : ℕ) : ℤ := (a+(q : ℤ)-1)/(q : ℤ)

private theorem postNormLiftPole_pad (a : ℤ) : 0 ≤ (q : ℤ) * postNormLiftPole a q - a ∧
    (q : ℤ) * postNormLiftPole a q - a < (q : ℤ) := by
  have hn : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  let a' : ℤ := a+(q : ℤ)-1
  have H := Int.mul_ediv_add_emod a' (q : ℤ)
  have H₀ := Int.emod_nonneg a' (ne_of_gt hn)
  have H₁ := Int.emod_lt_of_pos a' hn
  change (q : ℤ) * postNormLiftPole a q + a' % (q : ℤ) = a' at H
  dsimp only [a'] at H H₀ H₁
  omega

/-- Corollary 121.7 on the actual cover: consume the represented
current dividend U and the returned norm solution h. Do not solve
another Riemann--Roch test or select an existential divisor. -/
def postNormLift (hsep : F.Separable) (t : K) (ht : F.IsRoot t) (U : V) (h : Lˣ) : V :=
  let Z := postNormOrbitMaximum D (U-divisor h)
  let a := splitCoverDivisorDegree Z
  let m := postNormLiftPole a q
  let u := (q : ℤ)*m-a
  Z + u • postNormMark hsep t ht - m • baseInfinityPullback D hq hz

/-- The non-infinity part used in the public rounding has exactly
q times the chosen pole degree. Combined with `postNormLift_exact`,
this is the actual finite effective part, not just an upper bound. -/
theorem postNormLift_finite_part (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
    (U : V) (h : Lˣ) :
    let Z := postNormOrbitMaximum D (U-divisor h)
    let a := splitCoverDivisorDegree Z
    let m := postNormLiftPole a q
    let u := (q : ℤ)*m-a
    let W := postNormLift D hq hz hsep t ht U h
    W + m • baseInfinityPullback D hq hz = Z + u • postNormMark hsep t ht ∧
      splitCoverDivisorDegree (Z + u • postNormMark hsep t ht) = (q : ℤ)*m := by
  dsimp only
  constructor
  · rw [postNormLift,sub_add_cancel]
  · rw [map_add,map_zsmul,postNormMark_degree D hq hz hsep t ht,zsmul_eq_mul,mul_one]
    let a := splitCoverDivisorDegree (postNormOrbitMaximum D (U-divisor h))
    let m := postNormLiftPole a q
    change a + ((q : ℤ)*m-a) = (q : ℤ)*m
    omega

/-- The actual post-norm output and the same h meet the signed lift
contract of RetainedPreparedInitial. Only the finite-support and
vanishing cyclic-prefix conditions are needed for this identity. -/
theorem postNormLift_exact (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
    (U : V) (h : Lˣ) (hcycle : postNormPrefix D (U-divisor h) q = 0)
    (hfinite : ∀ i, (U-divisor h) (.inr i) = 0) :
    let Z := postNormOrbitMaximum D (U-divisor h)
    let a := splitCoverDivisorDegree Z
    let m := postNormLiftPole a q
    let W := postNormLift D hq hz hsep t ht U h
    U = lam W + divisor h ∧ splitCoverDivisorDegree W = 0 ∧
      (∀ p : HeightOneSpectrum (CoverAffineIntegral F q), 0 ≤ W (.inl p)) ∧
      ∀ j : Fin q, W (.inr j) = -m := by
  dsimp only
  let Z := postNormOrbitMaximum D (U-divisor h)
  let a := splitCoverDivisorDegree Z
  let m := postNormLiftPole a q
  let u := (q : ℤ)*m-a
  let M := postNormMark (q := q) hsep t ht
  let I := baseInfinityPullback D hq hz
  have hZ : lam Z = U-divisor h := postNormOrbitMaximum_lambda D _ hcycle
  have hM : lam M = 0 := by
    change M-deck M = 0
    rw [show deck M = M from postNormMark_deck D hsep t ht,sub_self]
  have hI : lam I = 0 := by
    change I-deck I = 0
    rw [show deck I = I from postNormInfinity_deck D hq hz,sub_self]
  have hPad : 0 ≤ u := (postNormLiftPole_pad (q := q) a).1
  change U = lam (Z + u • M - m • I) + divisor h ∧
    splitCoverDivisorDegree (Z + u • M - m • I) = 0 ∧
    (∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      0 ≤ (Z + u • M - m • I) (.inl p)) ∧
    ∀ j : Fin q, (Z + u • M - m • I) (.inr j) = -m
  refine ⟨?_,?_,?_,?_⟩
  · rw [map_sub,map_add,map_zsmul,map_zsmul,hZ,hM,hI]
    simp
  · have hm : splitCoverDivisorDegree M = 1 := postNormMark_degree D hq hz hsep t ht
    have hi : splitCoverDivisorDegree I = (q : ℤ) := baseInfinityPullback_degree D hq hz
    rw [map_sub,map_add,map_zsmul,map_zsmul,hm,hi,zsmul_eq_mul,zsmul_eq_mul,mul_one]
    change a+((q : ℤ)*m-a)-m*(q : ℤ) = 0
    rw [mul_comm m (q : ℤ)]
    omega
  · intro p
    have hz0 : 0 ≤ Z (.inl p) := postNormOrbitMaximum_nonnegative D _ _
    have hM0 : 0 ≤ M (.inl p) := by
      change 0 ≤ (Finsupp.single (.inl (markedAffineCenter hsep t ht)) (1:ℤ) : V) (.inl p)
      classical
      rw [Finsupp.single_apply]
      split <;> omega
    change 0 ≤ Z (.inl p) + (u • M) (.inl p) - (m • I) (.inl p)
    rw [smul_apply,smul_apply,show I (.inl p) = 0 by simp [I,baseInfinityPullback_eq_all],
      smul_zero,sub_zero,zsmul_eq_mul]
    exact add_nonneg hz0 (mul_nonneg hPad hM0)
  · intro j
    have hz0 : Z (.inr j) = 0 := postNormOrbitMaximum_finite D _ hfinite j
    have hM0 : M (.inr j) = 0 := by simp [M,postNormMark]
    have hI1 : I (.inr j) = 1 := by simp [I,baseInfinityPullback_eq_all]
    change Z (.inr j) + (u • M) (.inr j) - (m • I) (.inr j) = -m
    rw [smul_apply,smul_apply,hz0,hM0,hI1]
    simp

omit [NeZero q] in
private theorem postNormDegree_mono {A B : V} (h : A ≤ B) :
    splitCoverDivisorDegree A ≤ splitCoverDivisorDegree B := by
  have H : 0 ≤ splitCoverDivisorDegree (B-A) := by
    change 0 ≤ (B-A).sum (fun p c => coverPlaceDegree p * c)
    exact Finset.sum_nonneg (fun p _ => mul_nonneg (coverPlaceDegree_pos p).le (sub_nonneg.mpr (h p)))
  rwa [map_sub,sub_nonneg] at H

/-- Authenticate the post-norm constructor from the *existential*
geometric output of the adapted norm theorem. The effective A in
the proof never enters postNormLift. The affine degree bound is
rounded within the same q-multiple ceiling. -/
theorem postNormLift_of_adapted (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
    (U : V) (h : Lˣ) (b : ℤ)
    (adapted : ∃ A : V, 0 ≤ A ∧ (∀ j, A (.inr j) = 0) ∧
      splitCoverDivisorDegree A ≤ (q : ℤ)*b ∧ U-divisor h = lam A) :
    let Z := postNormOrbitMaximum D (U-divisor h)
    let a := splitCoverDivisorDegree Z
    let m := postNormLiftPole a q
    let W := postNormLift D hq hz hsep t ht U h
    U = lam W + divisor h ∧ splitCoverDivisorDegree W = 0 ∧
      (∀ p : HeightOneSpectrum (CoverAffineIntegral F q), 0 ≤ W (.inl p)) ∧
      (∀ j : Fin q, W (.inr j) = -m) ∧
      splitCoverDivisorDegree Z ≤ (q : ℤ)*b ∧ (q : ℤ)*m ≤ (q : ℤ)*b := by
  dsimp only
  obtain ⟨A,hA,hAfin,hAb,he⟩ := adapted
  have hcycle : postNormPrefix D (U-divisor h) q = 0 := by
    rw [he,postNormPrefix_lambda,postNormDeck_period,sub_self]
  have hfinite (j : Fin q) : (U-divisor h) (.inr j) = 0 := by
    rw [he]
    change A (.inr j) - deck A (.inr j) = 0
    rw [coverPrincipalFinsuppDeck_apply,hAfin]
    change 0 - A (.inr ((finRotate q).symm j)) = 0
    rw [hAfin,sub_zero]
  let Z := postNormOrbitMaximum D (U-divisor h)
  let a := splitCoverDivisorDegree Z
  have ha : a ≤ (q : ℤ)*b := by
    change splitCoverDivisorDegree (postNormOrbitMaximum D (U-divisor h)) ≤ _
    rw [he]
    exact (postNormDegree_mono (postNormOrbitMaximum_le D A hA)).trans hAb
  obtain ⟨h₁,h₂,h₃,h₄⟩ := postNormLift_exact D hq hz hsep t ht U h hcycle hfinite
  refine ⟨h₁,h₂,h₃,h₄,ha,?_⟩
  have hq0 : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have hm : postNormLiftPole a q < b+1 := by
    unfold postNormLiftPole
    apply (Int.ediv_lt_iff_lt_mul hq0).mpr
    rw [add_mul,one_mul,mul_comm b (q : ℤ)]
    omega
  have hm' : postNormLiftPole a q ≤ b := by omega
  exact mul_le_mul_of_nonneg_left hm' hq0.le

end Uniform

section MarkedTower

variable [DecidableEq K]
variable (hq : (q : K) ≠ 0) (hz : IsPrimitiveRoot D.zeta q)

/-- At each step pass the actually represented dividend to the adapted
norm port, then use its exact returned unit for the next lift. -/
def postNormMarkedTower (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
    (normUnit : ℕ → V → Lˣ) : ℕ → V
  | 0 => firstRamificationLift hsep t ht
  | j+1 =>
    let U := postNormMarkedTower hsep t ht normUnit j
    postNormLift D hq hz hsep t ht U (normUnit j U)

omit [DecidableEq K] in
include hq hz in
private theorem postNormMarkedTower_initial_degree
    (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    splitCoverDivisorDegree (firstRamificationLift (q := q) hsep t ht) = 0 := by
  change splitCoverDivisorDegree (postNormMark hsep t ht -
    Finsupp.single (Sum.inr 0) 1) = 0
  rw [map_sub,postNormMark_degree D hq hz hsep t ht]
  change 1 - (Finsupp.single (Sum.inr 0 : P) (1:ℤ)).sum
    (fun p c => coverPlaceDegree p * c) = 0
  rw [Finsupp.sum_single_index (mul_zero _)]
  rfl

/-- Produce the higher levels and signed inputs in precisely the
shape required by RetainedPreparedInitial. The sole dividing port is
the adapted norm unit on each actual dynamically built dividend;
neither a λ-antecedent nor an outer reduction is substituted for it. -/
theorem postNormMarkedTower_initial_inputs (hsep : F.Separable) (N : ℕ)
    (port : F.roots.toFinset → ℕ → V → Lˣ) (b : ℤ)
    (auth : ∀ (i : F.roots.toFinset) j, j+1 < N →
      let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)
      let U := postNormMarkedTower D hq hz hsep i.val ht (port i) j
      ∃ A : V, 0 ≤ A ∧ (∀ s, A (.inr s) = 0) ∧
        splitCoverDivisorDegree A ≤ (q : ℤ)*b ∧ U-divisor (port i j U) = lam A) :
    let level (i : F.roots.toFinset) (j : ℕ) :=
      postNormMarkedTower D hq hz hsep i.val
        ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) (port i) j
    let higher := fun i j => level i (j+1)
    let liftReduce := fun i j => port i j (level i j)
    (∀ i j, j+1 < N →
      markedLiftLevels D hsep higher i j =
        lam (markedLiftLevels D hsep higher i (j+1)) + divisor (liftReduce i j)) ∧
    ∀ i j, j < N → splitCoverDivisorDegree (markedLiftLevels D hsep higher i j) = 0 := by
  dsimp only
  let rt (i : F.roots.toFinset) : F.IsRoot i.val :=
    (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)
  let level (i : F.roots.toFinset) := postNormMarkedTower D hq hz hsep i.val (rt i) (port i)
  have he (i : F.roots.toFinset) (j : ℕ) :
      markedLiftLevels D hsep (fun i j => level i (j+1)) i j = level i j := by
    cases j <;> rfl
  change (∀ i j, j+1 < N →
    markedLiftLevels D hsep (fun i j => level i (j+1)) i j =
      lam (markedLiftLevels D hsep (fun i j => level i (j+1)) i (j+1)) +
        divisor (port i j (level i j))) ∧
    ∀ i j, j < N →
      splitCoverDivisorDegree (markedLiftLevels D hsep (fun i j => level i (j+1)) i j) = 0
  simp_rw [he]
  refine ⟨?_,?_⟩
  · intro i j hj
    exact (postNormLift_of_adapted D hq hz hsep i.val (rt i) (level i j)
      (port i j (level i j)) b (auth i j hj)).1
  · intro i j hj
    cases j with
    | zero => exact postNormMarkedTower_initial_degree D hq hz hsep i.val (rt i)
    | succ j =>
      exact (postNormLift_of_adapted D hq hz hsep i.val (rt i) (level i j)
        (port i j (level i j)) b (auth i j hj)).2.1

end MarkedTower

end
end PrimeFieldFactorization.RiemannRoch
