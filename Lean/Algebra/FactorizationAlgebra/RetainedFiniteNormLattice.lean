module

public import FactorizationAlgebra.RetainedBranchCRT
public import FactorizationAlgebra.AffineIdealMatrix
public import Mathlib.RingTheory.Localization.Module

/-! The finite part of the public norm coefficient lattice
`O(E_b + ((n+1)-1)R)` on the actual normalization. This constructs its
fractional ideal from the signed prefix, and proves stability of
the selected split action away from the reduced branch divisor.
Basis choices below are proof-level, not a weighted Popov or
infinity-reduction algorithm. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F (n+1)

local instance : IsDedekindDomain B :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) L

local instance : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "divisor" => coverPrincipalFinsupp D
local notation "ord" => coverAffinePrincipalCoeff F (n+1)

/-- Finite lower-order requirements of the exact signed norm
coefficient divisor E_b + n R (q=n+1). The sign is negative because
the corrected affine ideal takes lower bounds on the function. -/
def normFiniteRequirement (E : V) (hs : F.Separable) (b : ℕ) : P →₀ ℤ :=
  -Finsupp.comapDomain Sum.inl
    (postNormPrefix D E b + n • actualBranchDivisor (q := (n+1)) D.monic hs)
    Sum.inl_injective.injOn

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
@[simp] theorem normFiniteRequirement_apply (E : V) (hs : F.Separable) (b : ℕ) (p : P) :
    normFiniteRequirement D E hs b p =
      -(postNormPrefix D E b (.inl p) + (n : ℤ) * actualBranchDivisor (q := (n+1)) D.monic hs (.inl p)) := by
  simp [normFiniteRequirement]

/-- Over-lattice coefficient columns obtained from a basis of the exact
constructed numerator ideal and its explicit clearing denominator.
The order module is not substituted by arbitrary polynomial rows. -/
def normFiniteFractionCols (E : V) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (b : Fin (n+1)) : Fin (n+1) → L :=
  let req := normFiniteRequirement D E hs b.val
  let bs := affineIdealBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    (correctedAffineIdeal req) (effectiveAffineIdeal_ne_bot _)
  affineIdealFractionBasis bs (affineNegativeDenominator req)

omit [DecidableEq K] in
/-- The genuine chosen finite columns span the specified fractional
lattice exactly, with no kernel. This is finite-basis existence and
authentication, not a compact/ fast producer. -/
theorem normFiniteFractionCols_exact (E : V) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (b : Fin (n+1)) :
    (∀ u : Fin (n+1) → K[X], hermiteEval (infinityCoverX F (n+1)) (normFiniteFractionCols D E hs hq b) u = 0 →
      u = 0) ∧
    ∀ x : L, (x = 0 ∨ ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord x p) ↔
      ∃ u : Fin (n+1) → K[X], x = hermiteEval (infinityCoverX F (n+1)) (normFiniteFractionCols D E hs hq b) u :=
  correctedAffineIdeal_fraction_coordinates _ _

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem normFiniteCoverPolynomial_map (x : K[X]) :
    coverPolynomial F (n+1) x = algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) x) := rfl

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem normFiniteOrder_hermite (x : K[X]) :
    aeval (infinityCoverX F (n+1)) x = coverPolynomial F (n+1) x := by
  change x.eval₂ (infinityCoverConst F (n+1)) (infinityCoverX F (n+1)) = _
  rw [← coverPolynomial_eq_eval₂]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem normFiniteHermite_sum (cols : Fin (n+1) → L) (u : Fin (n+1) → K[X]) :
    hermiteEval (infinityCoverX F (n+1)) cols u =
      ∑ i, (algebraMap K[X] (RatFunc K) (u i)) • cols i := by
  unfold hermiteEval
  apply Finset.sum_congr rfl
  intro i _
  rw [normFiniteOrder_hermite (F := F) (n := n)]
  rw [normFiniteCoverPolynomial_map (F := F) (n := n), Algebra.smul_def]

/-- Packed cyclic coefficient columns for the literal N4 reconstruction:
the (b,j)-th polynomial parameter addresses only the b-th coefficient. -/
def normFiniteCyclicCols (E : V) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0) :
    (Fin (n+1) × Fin (n+1)) → Fin (n+1) → L :=
  fun i b => if i.1 = b then normFiniteFractionCols D E hs hq b i.2 else 0

omit [DecidableEq K] in
theorem normFiniteChosenCoeffs_eval (E : V) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (t : Fin (n+1) × Fin (n+1) → K[X]) (b : Fin (n+1)) :
    n4ChosenBaseCoefficients (normFiniteCyclicCols D E hs hq) t b =
      hermiteEval (infinityCoverX F (n+1)) (normFiniteFractionCols D E hs hq b) (fun j => t (b,j)) := by
  classical
  unfold n4ChosenBaseCoefficients hermiteEval
  rw [Fintype.sum_prod_type]
  simp only [normFiniteCyclicCols, normFiniteOrder_hermite, mul_ite, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [DecidableEq K] in
theorem normFiniteChosenCoeffs_membership (E : V) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
    (t : Fin (n+1) × Fin (n+1) → K[X]) (b : Fin (n+1)) :
    let c := n4ChosenBaseCoefficients (normFiniteCyclicCols D E hs hq) t b
    c = 0 ∨ ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord c p := by
  dsimp only
  apply ((normFiniteFractionCols_exact D E hs hq b).2 _).2
  exact ⟨_, normFiniteChosenCoeffs_eval D E hs hq t b⟩

omit [DecidableEq K] in
private theorem normFinitePrincipal_mul (a b : Lˣ) :
    divisor (a * b) = divisor a + divisor b :=
  congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) a b)

omit [DecidableEq K] in
private theorem normFinitePrincipal_one : divisor (1 : Lˣ) = 0 :=
  congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
private theorem normFinitePrefix_add (E E' : V) (j : ℕ) :
    postNormPrefix D (E + E') j = postNormPrefix D E j + postNormPrefix D E' j := by
  induction j with
  | zero => simp [postNormPrefix]
  | succ j ih =>
    rw [postNormPrefix, ih, map_add, postNormPrefix, postNormPrefix]
    abel

private def normFiniteTwistUnit (a : Lˣ) : ℕ → Lˣ
  | 0 => 1
  | j+1 => a * coverPrincipalDeckUnits D (normFiniteTwistUnit a j)

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem normFiniteTwistUnit_val (a : Lˣ) (j : ℕ) :
    (normFiniteTwistUnit D a j : L) = n4Twist σ (a : L) j := by
  induction j with
  | zero => simp [normFiniteTwistUnit, n4Twist]
  | succ j ih =>
    rw [n4Twist_succ, ← ih]
    rfl

omit [DecidableEq K] in
private theorem normFiniteTwistUnit_divisor (a : Lˣ) (j : ℕ) :
    divisor (normFiniteTwistUnit D a j) = postNormPrefix D (divisor a) j := by
  induction j with
  | zero => exact normFinitePrincipal_one D
  | succ j ih =>
    rw [normFiniteTwistUnit, normFinitePrincipal_mul, coverPrincipalFinsupp_deck, ih]
    rfl

omit [DecidableEq K] in
private theorem normFiniteDeckPow_principal (x : Lˣ) (j : ℕ) :
    ∃ u : Lˣ, (u : L) = (σ^j) (x : L) ∧ divisor u = deck ^[j] (divisor x) := by
  induction j with
  | zero => exact ⟨x,by simp [pow_zero],rfl⟩
  | succ j ih =>
    obtain ⟨u,hu,hd⟩ := ih
    refine ⟨coverPrincipalDeckUnits D u, ?_, ?_⟩
    · change σ (u : L) = (σ^(j+1)) (x : L)
      rw [hu, pow_succ', AlgEquiv.mul_apply]
    · rw [coverPrincipalFinsupp_deck, hd, Function.iterate_succ_apply']

omit [DecidableEq K] in
/-- N0 fixes the sign of the actual split action. For each b, the
divisor of its multiplicative deck prefix is E_b - D₀ + σ^b D₀. -/
theorem normFiniteTwist_telescopes (E E₀ : V) (a : Lˣ)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (j : ℕ) :
    (∃ u : Lˣ, (u : L) = n4Twist σ (a : L) j ∧
       divisor u = postNormPrefix D E j - E₀ + deck ^[j] E₀) := by
  refine ⟨normFiniteTwistUnit D a j, normFiniteTwistUnit_val D a j, ?_⟩
  rw [normFiniteTwistUnit_divisor, hN0, normFinitePrefix_add]
  have h := postNormPrefix_lambda D E₀ j
  change postNormPrefix D (E₀ - deck E₀) j = E₀ - deck ^[j] E₀ at h
  rw [h]
  abel

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
private theorem normFinite_iterate_add (A A' : V) (j : ℕ) :
    deck ^[j] (A + A') = deck ^[j] A + deck ^[j] A' := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', ih, map_add]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
private theorem normFinite_iterate_at (A : V) (j : ℕ) (p : CoverPrincipalPlace F (n+1)) :
    (deck ^[j] A) p = A ((coverPrincipalDeckIndex D)^[j] p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', coverPrincipalFinsuppDeck_apply, ih, Function.iterate_succ_apply]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
private theorem normFinite_deck_index_finite (j : ℕ) (p : P) :
    ∃ p' : P, (coverPrincipalDeckIndex D)^[j] (.inl p) = .inl p' := by
  induction j with
  | zero => exact ⟨p,rfl⟩
  | succ j ih =>
    obtain ⟨p',hp'⟩ := ih
    rw [Function.iterate_succ_apply', hp']
    exact ⟨_,rfl⟩

omit [DecidableEq K] in
private theorem normFinite_valuation_bound (p : P) (v : L) (a : ℤ) :
    p.valuation L v ≤ exp a ↔ v = 0 ∨ -a ≤ ord v p := by
  by_cases hv : v = 0
  · simp [hv]
  · rw [or_iff_right hv, ← coverAffinePrincipalCoeff_value F (n+1) _ hv, exp_le_exp, neg_le]

omit [DecidableEq K] in
/-- Each cyclic term acts on the actual divisor-matched finite lattice
off the branch divisor. Sum the terms in the actual finite-place
valuation (including zero terms/cancellation), not in integer orders.
The marked places have genuine coupled, rather than graded, conditions. -/
theorem normFiniteSplitAct_preserves_away (E E₀ : V) (hs : F.Separable) (a : Lˣ)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (c : Fin (n+1) → L)
    (hc : ∀ b : Fin (n+1), c b = 0 ∨ ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord (c b) p)
    (x : L) (hx : x = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord x p)
    (p : P) (hp : actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) = 0) :
    let y := n4SplitAct σ (a : L) c x
    y = 0 ∨ -E₀ (.inl p) ≤ ord y p := by
  dsimp only
  apply (normFinite_valuation_bound p _ _).mp
  rw [n4SplitAct_apply]
  apply (p.valuation L).map_sum_le
  intro b _
  by_cases hc0 : c b = 0
  · simp [hc0]
  by_cases hx0 : x = 0
  · simp [hx0]
  have hc' := (hc b).resolve_left hc0
  have hx' := hx.resolve_left hx0
  let X := Units.mk0 x hx0
  let C := Units.mk0 (c b) hc0
  obtain ⟨u,hu,hd⟩ := normFiniteTwist_telescopes D E E₀ a hN0 b.val
  obtain ⟨v,hv,he⟩ := normFiniteDeckPow_principal D X b.val
  obtain ⟨p',hp'⟩ := normFinite_deck_index_finite D b.val p
  have hh : 0 ≤ (deck ^[b.val] (divisor X + E₀)) (.inl p) := by
    rw [normFinite_iterate_at, hp', add_apply]
    change 0 ≤ ord x p' + E₀ (.inl p')
    have := hx' p'
    linarith
  rw [normFinite_iterate_add, add_apply, ← he] at hh
  have hh' := hc' p
  rw [normFiniteRequirement_apply, hp, mul_zero, add_zero] at hh'
  apply (normFinite_valuation_bound p _ _).mpr
  right
  change -E₀ (.inl p) ≤ ord (↑C * n4Twist σ (a : L) b.val * (σ^b.val) x) p
  rw [show (X : L) = x from rfl] at hv
  rw [← hu, ← hv]
  change -E₀ (.inl p) ≤ divisor (C * u * v) (.inl p)
  rw [normFinitePrincipal_mul, normFinitePrincipal_mul, hd, add_apply, add_apply,
    add_apply, sub_apply]
  change -E₀ (.inl p) ≤ ord (c b) p +
    (postNormPrefix D E b.val (.inl p) - E₀ (.inl p) + (deck ^[b.val] E₀) (.inl p)) + divisor v (.inl p)
  linarith


/-- The affine norm lattice from the verifier divisor D₀, represented
by its own actual corrected numerator ideal and clearing polynomial. -/
def normFiniteMatchedRequirement (E₀ : V) : P →₀ ℤ :=
  -Finsupp.comapDomain Sum.inl E₀ Sum.inl_injective.injOn

omit [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
@[simp] theorem normFiniteMatchedRequirement_apply (E₀ : V) (p : P) :
    normFiniteMatchedRequirement E₀ p = -E₀ (.inl p) := by
  simp [normFiniteMatchedRequirement]

/-- Over k(X), the same finite fractional columns are a basis of the
actual function field. They are not switched to a local monomial basis. -/
def normFiniteMatchedBasis (E₀ : V) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0) :
    Module.Basis (Fin (n+1)) (RatFunc K) L :=
  let req := normFiniteMatchedRequirement E₀
  let bs := affineIdealBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    (correctedAffineIdeal req) (effectiveAffineIdeal_ne_bot _)
  let cols := affineIdealFractionBasis bs (affineNegativeDenominator req)
  basisOfLinearIndependentOfCardEqFinrank' cols
    ((LinearIndependent.iff_fractionRing K[X] (RatFunc K)).mp (by
      apply Fintype.linearIndependent_iff.mpr
      intro u hu i
      have hz : hermiteEval (infinityCoverX F (n+1)) cols u = 0 := by
        rw [normFiniteHermite_sum]
        simpa only [Algebra.smul_def, IsScalarTower.algebraMap_apply K[X] (RatFunc K) L] using hu
      exact congrFun ((correctedAffineIdeal_fraction_coordinates req bs).1 u hz) i))
    ((Fintype.card_fin _).trans
      (coverKummer_galois_degree F (Nat.succ_ne_zero n) Fact.out _ (splitInfinity_primitive D)).2.symm)

omit [DecidableEq K] in
private theorem normFiniteMatchedBasis_expansion (E₀ : V) (hs : F.Separable)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (x : L) :
    (x = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord x p) ↔
      ∃ u : Fin (n+1) → K[X], x = hermiteEval (infinityCoverX F (n+1))
        (normFiniteMatchedBasis D E₀ hs hq) u := by
  let req := normFiniteMatchedRequirement E₀
  let bs := affineIdealBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    (correctedAffineIdeal req) (effectiveAffineIdeal_ne_bot _)
  have he : ⇑(normFiniteMatchedBasis D E₀ hs hq) =
      affineIdealFractionBasis bs (affineNegativeDenominator req) := by
    unfold normFiniteMatchedBasis
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank']
    rfl
  rw [he]
  simpa only [req,normFiniteMatchedRequirement_apply] using
    (correctedAffineIdeal_fraction_coordinates req bs).2 x

omit [DecidableEq K] in
theorem normFiniteMatchedBasis_expansion_exact (E₀ : V) (hs : F.Separable)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (x : L) :
    (x = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord x p) ↔
      ∃ u : Fin (n+1) → K[X], x = hermiteEval (infinityCoverX F (n+1))
        (normFiniteMatchedBasis D E₀ hs hq) u :=
  normFiniteMatchedBasis_expansion D E₀ hs hq x

omit [DecidableEq K] in
/-- Finite gluing for the actual cyclic action: the unramified part
has already been proved from N0 and the finite coefficient bases.
Only preservation at the marked ramified primes is needed to
produce the literal polynomial matrix in the genuine matched basis. -/
theorem normFiniteSplitAct_matrix_of_marked (E E₀ : V) (hs : F.Separable)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (a : Lˣ)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (c : Fin (n+1) → L)
    (hc : ∀ b : Fin (n+1), c b = 0 ∨ ∀ p : P, normFiniteRequirement D E hs b.val p ≤ ord (c b) p)
    (hmark : ∀ j (p : P), actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) ≠ 0 →
      let y := n4SplitAct σ (a : L) c (normFiniteMatchedBasis D E₀ hs hq j)
      y = 0 ∨ -E₀ (.inl p) ≤ ord y p) :
    let basis := normFiniteMatchedBasis D E₀ hs hq
    ∃ M : Matrix (Fin (n+1)) (Fin (n+1)) K[X],
      LinearMap.toMatrix basis basis (n4SplitAct σ (a : L) c) = M.map (algebraMap K[X] (RatFunc K)) := by
  classical
  dsimp only
  let basis := normFiniteMatchedBasis D E₀ hs hq
  let A := n4SplitAct σ (a : L) c
  have EVAL (u : Fin (n+1) → K[X]) :
      hermiteEval (infinityCoverX F (n+1)) basis u =
        ∑ i, (algebraMap K[X] (RatFunc K) (u i)) • basis i :=
    normFiniteHermite_sum _ _
  have hb (j : Fin (n+1)) :
      basis j = 0 ∨ ∀ p : P, -E₀ (.inl p) ≤ ord (basis j) p := by
    apply (normFiniteMatchedBasis_expansion D E₀ hs hq (basis j)).2
    refine ⟨fun i => if i = j then 1 else 0, ?_⟩
    rw [EVAL]
    simp only [apply_ite,map_one,map_zero,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
  have ha (j : Fin (n+1)) : ∃ u : Fin (n+1) → K[X],
      A (basis j) = hermiteEval (infinityCoverX F (n+1)) basis u := by
    apply (normFiniteMatchedBasis_expansion D E₀ hs hq (A (basis j))).1
    by_cases hz : A (basis j) = 0
    · exact Or.inl hz
    · refine Or.inr fun p => ?_
      by_cases hp : actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) = 0
      · exact (normFiniteSplitAct_preserves_away D E E₀ hs a hN0 c hc _ (hb j) p hp).resolve_left hz
      · exact (hmark j p hp).resolve_left hz
  choose t ht using ha
  refine ⟨fun i j => t j i, ?_⟩
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (basis.repr (A (basis j))) i = _
  rw [ht j, EVAL]
  exact congrFun (basis.repr_sum_self (fun k => algebraMap K[X] (RatFunc K) (t j k))) i

omit [DecidableEq K] in
/-- Same selected multiplier vector as in the actual bounded solve.
No second solve is used to get the global polynomial matrix, and the
away-from-branch membership input is discharged by construction. -/
theorem normFiniteChosen_matrix_of_marked (E E₀ : V) (hs : F.Separable)
    (hq : ((n+1 : ℕ) : K) ≠ 0) (a : Lˣ)
    (hN0 : E = divisor a + (E₀ - deck E₀)) (t : Fin (n+1) × Fin (n+1) → K[X])
    (hmark : ∀ j (p : P), actualBranchDivisor (q := (n+1)) D.monic hs (.inl p) ≠ 0 →
      let y := n4SplitAct σ (a : L) (n4ChosenBaseCoefficients (normFiniteCyclicCols D E hs hq) t)
        (normFiniteMatchedBasis D E₀ hs hq j)
      y = 0 ∨ -E₀ (.inl p) ≤ ord y p) :
    let basis := normFiniteMatchedBasis D E₀ hs hq
    ∃ M : Matrix (Fin (n+1)) (Fin (n+1)) K[X],
      LinearMap.toMatrix basis basis (n4SplitAct σ (a : L)
          (n4ChosenBaseCoefficients (normFiniteCyclicCols D E hs hq) t)) =
        M.map (algebraMap K[X] (RatFunc K)) :=
  normFiniteSplitAct_matrix_of_marked D E E₀ hs hq a hN0 _ (normFiniteChosenCoeffs_membership D E hs hq t) hmark

end
end PrimeFieldFactorization.RiemannRoch
