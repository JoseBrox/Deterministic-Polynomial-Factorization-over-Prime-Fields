module

public import FactorizationAlgebra.RetainedPreparedS2Rows
public import FactorizationAlgebra.RetainedMarkedPullback

/-! Initial success from the actual lifted ramification representatives.
The root-indexed products below are only a proof witness for principality;
they are not a root enumeration or an additional solver invocation. -/

@[expose] public section

open scoped Polynomial BigOperators Classical
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K]
variable {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q

variable (D : SplitKummerInfinityData F q d)
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

omit [NeZero q] in
private theorem initialDiv_mul (u v : Lˣ) : divisor (u*v) = divisor u + divisor v :=
  congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) u v)

omit [NeZero q] in
private theorem initialDiv_div (u v : Lˣ) : divisor (u/v) = divisor u - divisor v :=
  congrArg Multiplicative.toAdd (map_div (coverPrincipalFinsuppHom D) u v)

omit [NeZero q] in
private theorem initialDiv_one : divisor (1 : Lˣ) = 0 :=
  congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))

omit [NeZero q] in
private theorem initialDiv_prod {ι : Type*} (s : Finset ι) (u : ι → Lˣ) :
    divisor (∏ i ∈ s, u i) = ∑ i ∈ s, divisor (u i) :=
  congrArg Multiplicative.toAdd (map_prod (coverPrincipalFinsuppHom D) u s)

/-- The literal function operation whose divisor is 1−σ, with the
same orientation as the selected test. -/
def initialLambdaUnit (u : Lˣ) : Lˣ := u / coverPrincipalDeckUnits D u

theorem initialLambdaUnit_divisor (u : Lˣ) : divisor (initialLambdaUnit D u) = lam (divisor u) := by
  rw [initialLambdaUnit,initialDiv_div,coverPrincipalFinsupp_deck]
  rfl

theorem initialLambdaUnit_iterate_divisor (n : ℕ) (u : Lˣ) :
    divisor ((initialLambdaUnit D)^[n] u) = lam^[n] (divisor u) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',initialLambdaUnit_divisor,ih,Function.iterate_succ_apply']

omit [FiniteDimensional (RatFunc K) L] in
private theorem initialLambda_iterate_add (n : ℕ) (x y : V) :
    lam^[n] (x+y) = lam^[n] x + lam^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,map_add,Function.iterate_succ_apply',Function.iterate_succ_apply']

/-- The signed unit word from the actual intermediate reduction
corrections, starting at index t and consuming exactly k edges. -/
def initialReductionWord (c : ℕ → Lˣ) (t : ℕ) : ℕ → Lˣ
  | 0 => 1
  | k+1 => c t * initialLambdaUnit D (initialReductionWord c (t+1) k)

theorem initialReductionWord_exact (A : ℕ → V) (c : ℕ → Lˣ) (t k : ℕ)
    (step : ∀ i, t ≤ i → i < t+k → A i = lam (A (i+1)) + divisor (c i)) :
    A t = lam^[k] (A (t+k)) + divisor (initialReductionWord D c t k) := by
  induction k generalizing t with
  | zero => rw [Nat.add_zero,Function.iterate_zero_apply,initialReductionWord,initialDiv_one,add_zero]
  | succ k ih =>
    have H := ih (t+1) (fun i hi hj => step i (by omega) (by omega))
    rw [initialReductionWord,initialDiv_mul,initialLambdaUnit_divisor]
    rw [show t+(k+1) = t+1+k by omega,Function.iterate_succ_apply']
    rw [step t le_rfl (by omega),H,map_add]
    abel

/-- The original public lift starts at the actual point P_t−∞₀ in
the split divisor carrier. -/
def firstRamificationLift (hsep : F.Separable) (t : K) (ht : F.IsRoot t) : V :=
  Finsupp.single (Sum.inl (markedAffineCenter hsep t ht)) 1 - Finsupp.single (Sum.inr 0) 1

omit [FiniteDimensional (RatFunc K) L] in
theorem firstRamificationLift_lambda (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    lam (firstRamificationLift hsep t ht) = terminalInfinitySeed D := by
  let a := markedAffineCenter (q := q) hsep t ht
  let P0 : CoverPrincipalPlace F q := Sum.inl a
  let f : V := Finsupp.single P0 1
  have ha : coverPrincipalDeckIndex D P0 = P0 := by
    change Sum.inl (coverGaloisPlacePullback (A := K[X])
      (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one) a) = Sum.inl a
    exact congrArg Sum.inl (branchGlobalPlace_deck_fixed F q t _ ht _ D.zeta D.zeta_pow_eq_one)
  have he : coverPrincipalDeckEquiv D P0 = P0 := (coverPrincipalDeckEquiv_apply D P0).trans ha
  have hfix : deck f = f := by
    change Finsupp.domCongr (coverPrincipalDeckEquiv D).symm (Finsupp.single P0 (1:ℤ)) =
      Finsupp.single P0 1
    rw [Finsupp.domCongr_apply,Finsupp.equivMapDomain_single,
      (Equiv.symm_apply_eq _).mpr he.symm]
  change lam (f - Finsupp.single (Sum.inr 0) 1) = _
  rw [map_sub]
  change (f-deck f) - (_ - deck _) = _
  rw [hfix,sub_self,zero_sub,neg_sub]
  rfl

local notation "cnt" => Polynomial.natDegree F
local notation "cap" => (1+(q-1)*Nat.factorization (Polynomial.natDegree F) q)
local notation "Wt" => terminalInfinityDivisor (F := F) (q := q) cnt

variable [DecidableEq K]
variable (hsep : F.Separable)

/-- Specialize the actual lift family at the original marked roots.
Only the represented higher levels are supplied; level zero is
constructed on the original cover, not chosen as a certificate. -/
def markedLiftLevels (higher : F.roots.toFinset → ℕ → V)
    (i : F.roots.toFinset) : ℕ → V
  | 0 => firstRamificationLift hsep i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property))
  | j+1 => higher i j

omit [FiniteDimensional (RatFunc K) L] in
private theorem sum_liftedInitial_lambda (hs : F.Splits)
    (higher : F.roots.toFinset → ℕ → V) :
    lam (∑ i : F.roots.toFinset, markedLiftLevels D hsep higher i 0) =
      cnt • terminalInfinitySeed D := by
  rw [map_sum]
  simp only [markedLiftLevels,firstRamificationLift_lambda,Finset.sum_const,
    Finset.card_univ,Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots]

/-- A proof-only word for the difference between the real reduced
level zero and the sum of the initial marks. The merge unit is the
signed principal correction of the final scalar sum. -/
def liftedInitialReductionWord (reduce : ℕ → Lˣ)
    (liftReduce : F.roots.toFinset → ℕ → Lˣ) (merge : Lˣ) : Lˣ :=
  (((initialLambdaUnit D)^[cap-1] merge) * initialReductionWord D reduce 0 (cap-1)) /
    initialReductionWord D (fun t => ∏ i : F.roots.toFinset, liftReduce i t) 0 (cap-1)

variable [Fact (Nat.Prime q)]

/-- Transport the actual public initial lifted-divisor witness,
using exact signed divisor identities for the represented lifts and
the final scalar sum. No principality test result is assumed. -/
theorem liftedInitialPrincipalWitness
    (hs : F.Splits) (higher : F.roots.toFinset → ℕ → V)
    (liftReduce : F.roots.toFinset → ℕ → Lˣ)
    (hlift : ∀ i t, t+1 < cap →
      markedLiftLevels D hsep higher i t =
        lam (markedLiftLevels D hsep higher i (t+1)) + divisor (liftReduce i t))
    (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hDiv : ∀ t, t+1 < cap → Div t = lam (Div (t+1)) + divisor (reduce t))
    (merge : Lˣ) (hmerge : Div (cap-1) =
      (∑ i : F.roots.toFinset, markedLiftLevels D hsep higher i (cap-1)) + divisor merge) :
    divisor (initialLambdaUnit D (liftedInitialReductionWord D reduce liftReduce merge)) =
      retainedPrincipalTarget D cap Div Wt 0 := by
  let m := cap-1
  let A (t : ℕ) := ∑ i : F.roots.toFinset, markedLiftLevels D hsep higher i t
  let c (t : ℕ) := ∏ i : F.roots.toFinset, liftReduce i t
  have hA (t : ℕ) (ht : t < m) : A t = lam (A (t+1)) + divisor (c t) := by
    change (∑ i : F.roots.toFinset, markedLiftLevels D hsep higher i t) = lam (A (t+1)) + divisor (c t)
    have hlt : t+1 < cap := by dsimp [m] at ht; omega
    simp_rw [hlift _ t hlt]
    rw [Finset.sum_add_distrib, show c t = ∏ i : F.roots.toFinset, liftReduce i t from rfl,initialDiv_prod]
    congr 1
    exact (map_sum lam _ _).symm
  have h0 := initialReductionWord_exact D Div reduce 0 m
    (fun t _ ht => hDiv t (by dsimp [m] at ht; omega))
  have h0A := initialReductionWord_exact D A c 0 m (fun t _ ht => hA t (by simpa using ht))
  rw [Nat.zero_add] at h0 h0A
  have hsum : Div m = A m + divisor merge := hmerge
  rw [hsum,initialLambda_iterate_add,← initialLambdaUnit_iterate_divisor] at h0
  have hrep : Div 0 = A 0 + divisor (liftedInitialReductionWord D reduce liftReduce merge) := by
    change Div 0 = A 0 + divisor
      ((((initialLambdaUnit D)^[m] merge) * initialReductionWord D reduce 0 m) /
        initialReductionWord D c 0 m)
    rw [initialDiv_div,initialDiv_mul,h0,h0A]
    abel
  have hW : retainedInfinityAt D cnt 0 = cnt • terminalInfinitySeed D := by
    exact terminalInfinityChain_normalized D cnt 0 (Nat.zero_le _)
  rw [initialLambdaUnit_divisor,retainedPrincipalTarget,hrep,map_add,sum_liftedInitial_lambda D hsep hs higher]
  change _ = cnt • terminalInfinitySeed D +
    lam (divisor (liftedInitialReductionWord D reduce liftReduce merge)) - retainedInfinityAt D cnt 0
  rw [hW]
  abel

section Prepared

set_option maxHeartbeats 80000 in
omit [Fact (Nat.Prime q)] in
private theorem preparedInitial_of_principal
    (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
    (N : ℕ) (hN : 0 < N) (Wlast : V) (hdeg : splitCoverDivisorDegree Wlast = 0)
    (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hDiv : ∀ t, t+1 < N → Div t = lam (Div (t+1)) + divisor (reduce t))
    (hInitial : ∃ g : Lˣ, divisor g = retainedPrincipalTarget D N Div Wlast 0)
    (C B : ℕ → Lˣ)
    (basis : PreparedPrincipalBases
      (preparedS2Target D (retainedPrincipalTarget D N Div Wlast) C B)) :
    let Z := retainedPrincipalTarget D N Div Wlast
    let T := preparedS2Target D Z C B
    (∃ u, meetTest (preparedPrincipalWidth D hz hq hF T basis)
      (preparedPrincipalOrder D hz hq hF T basis) (preparedPrincipalJets D hz hq hF T basis) 0 = some u) ∧
    ∃ v, runPreparedPrincipalFamily D hz hq hF T basis N = some v ∧ v.1 < N ∧
      (∃ g : Lˣ, (g : L) = preparedPrincipalSection D hz hq hF T basis v.1 v.2 ∧
        divisor g = T v.1) ∧
      ∀ t, v.1 < t → t < N → ¬ ∃ g : Lˣ, divisor g = Z t := by
  dsimp only
  let Z := retainedPrincipalTarget D N Div Wlast
  let T := preparedS2Target D Z C B
  let w := preparedPrincipalWidth D hz hq hF T basis
  let o := preparedPrincipalOrder D hz hq hF T basis
  let j := preparedPrincipalJets D hz hq hF T basis
  have H (t : ℕ) := preparedPrincipalTest_exact D hz hq hF T basis t
    (preparedS2Target_degree_zero D Z C B t (retainedPrincipalTarget_degree_zero D N Div Wlast hdeg t))
  have A (t : ℕ) : meetTest w o j t = none ↔ ¬ ∃ g : Lˣ, divisor g = Z t :=
    (H t).1.trans (not_congr (preparedS2Target_principal_iff D Z C B t))
  have hInit : meetTest w o j 0 ≠ none := fun hn => (A 0).mp hn hInitial
  have hZero : ∃ u, meetTest w o j 0 = some u := Option.ne_none_iff_exists'.mp hInit
  refine ⟨hZero,?_⟩
  have hup := meetFailures_up_of_principalChain w o j N
    (coverPrincipalFinsuppHom D) (coverPrincipalDeckUnits D) (AddEquiv.toAddMonoidHom deck)
      (coverPrincipalFinsupp_deck D) Div Wlast reduce hDiv (fun t _ => A t)
  have he := runBinaryRetainedMeet_eq_scan w o j N hup
  change runPreparedPrincipalFamily D hz hq hF T basis N = scanRetainedMeet w o j N at he
  have hScan : scanRetainedMeet w o j N ≠ none :=
    fun he => hInit ((scanRetainedMeet_none w o j N).mp he 0 hN)
  obtain ⟨v,hscan⟩ := Option.ne_none_iff_exists'.mp hScan
  obtain ⟨hv,htest,hmax⟩ := scanRetainedMeet_some w o j N v hscan
  exact ⟨v,he.trans hscan,hv,(H v.1).2 v.2 htest,fun t h₁ h₂ => (A t).mp (hmax t h₁ h₂)⟩

set_option maxHeartbeats 300000 in
/-- The actual prepared Hermite test at index zero succeeds, and the
unchanged retained binary caller returns its own maximal vector.
The level-zero witness supplies existence only; it is not inserted
into the solver or used in place of its returned section. -/
theorem runPreparedReducedS2_initial_and_last
    (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0) (hs : F.Splits)
    (higher : F.roots.toFinset → ℕ → V)
    (liftReduce : F.roots.toFinset → ℕ → Lˣ)
    (hlift : ∀ i t, t+1 < cap →
      markedLiftLevels D hsep higher i t =
        lam (markedLiftLevels D hsep higher i (t+1)) + divisor (liftReduce i t))
    (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hDiv : ∀ t, t+1 < cap → Div t = lam (Div (t+1)) + divisor (reduce t))
    (merge : Lˣ) (hmerge : Div (cap-1) =
      (∑ i : F.roots.toFinset, markedLiftLevels D hsep higher i (cap-1)) + divisor merge)
    (C B : ℕ → Lˣ)
    (basis : PreparedPrincipalBases
      (preparedS2Target D (retainedPrincipalTarget D cap Div Wt) C B)) :
    let Z := retainedPrincipalTarget D cap Div Wt
    let T := preparedS2Target D Z C B
    let hF := hsep.squarefree
    (∃ u, meetTest (preparedPrincipalWidth D hz hq hF T basis)
      (preparedPrincipalOrder D hz hq hF T basis) (preparedPrincipalJets D hz hq hF T basis) 0 = some u) ∧
    ∃ v, runPreparedPrincipalFamily D hz hq hF T basis cap = some v ∧ v.1 < cap ∧
      (∃ g : Lˣ, (g : L) = preparedPrincipalSection D hz hq hF T basis v.1 v.2 ∧
        divisor g = T v.1) ∧
      ∀ t, v.1 < t → t < cap → ¬ ∃ g : Lˣ, divisor g = Z t := by
  have hcap : 0 < cap := Nat.add_pos_left Nat.one_pos _
  have hInitial : ∃ g : Lˣ, divisor g = retainedPrincipalTarget D cap Div Wt 0 :=
    ⟨initialLambdaUnit D (liftedInitialReductionWord D reduce liftReduce merge),
      liftedInitialPrincipalWitness D hsep hs higher liftReduce hlift Div reduce hDiv merge hmerge⟩
  exact preparedInitial_of_principal D hz hq hsep.squarefree cap hcap Wt
    (terminalInfinityDivisor_degree_zero cnt) Div reduce hDiv hInitial C B basis

end Prepared
end
end PrimeFieldFactorization.RiemannRoch
