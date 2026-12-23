module

public import FactorizationAlgebra.RetainedPrimaryBinomialField
public import FactorizationAlgebra.RetainedScheduledFirstWindow

/-! Mount the first original norm target directly over the explicit
scheduled binomial quotient. The existing norm existence and dense
first-frame theorems apply on this same chart. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryFirstWindow
noncomputable section

/-- The extra supplied coefficient datum is the full primary generator.
The old deck root and old mark stay in the original input. -/
structure Input (p n d : ℕ) [Fact p.Prime] (K₀ : Type) [Field K₀] [Finite K₀]
    [Algebra (ZMod p) K₀] where
  original : ScheduledFirstWindow.Original p n d K₀
  omega : K₀
  omega_order : IsPrimitiveRoot omega ((n+1) ^ (Nat.card K₀ - 1).factorization (n+1))

/-- A proof-side full primary-order radicand exists in the actual finite
base. This uses cyclicity and the order formula for powers of a unit;
it is not a procedure for finding the radicand. -/
theorem exists_full_primary (K : Type*) [Field K] [Finite K] {q : ℕ} (hq : q.Prime) :
    ∃ ω : K, IsPrimitiveRoot ω (q ^ (Nat.card K - 1).factorization q) := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  let d := q ^ (Nat.card K - 1).factorization q
  have H : orderOf g = Nat.card K - 1 :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans (Nat.card_units K)
  have h₀ : orderOf g ≠ 0 := by
    rw [H]
    exact Nat.sub_ne_zero_of_lt Finite.one_lt_card
  have h₁ : d ∣ orderOf g := by
    rw [H]
    exact (hq.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt Finite.one_lt_card)).mpr le_rfl
  have S : IsPrimitiveRoot (g ^ (orderOf g / d)) d :=
    IsPrimitiveRoot.iff_orderOf.mpr (orderOf_pow_orderOf_div h₀ h₁)
  exact ⟨↑(g ^ (orderOf g / d)), IsPrimitiveRoot.coe_units_iff.mpr S⟩

/-- The first-window structure can be built from the unchanged original
base data. In particular its deck root is the original one, not a root
recovered from the independently chosen binomial radicand. -/
noncomputable def Input.ofOriginal {p n d : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
    {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
    (O : ScheduledFirstWindow.Original p n d K₀) : Input p n d K₀ :=
  let H := exists_full_primary K₀ (Fact.out : (n+1).Prime)
  ⟨O,H.choose,H.choose_spec⟩

@[simp] theorem Input.ofOriginal_original {p n d : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
    {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
    (O : ScheduledFirstWindow.Original p n d K₀) : (Input.ofOriginal O).original=O := rfl


variable {p n d : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
variable (A : Input p n d K₀)
local notation "Q" => (n+1)
local notation "B" => ZMod p

/-- The actual first scheduled depth; on an initial plateau it can be zero. -/
abbrev firstDepth (p n : ℕ) := LevelPairWindow.depth 2 (orderOf ((p : ℕ) : ZMod (n+1))) n

abbrev Coefficient := PrimaryBinomialField.At Q (firstDepth p n) A.omega

instance coefficientField : Field (Coefficient A) :=
  PrimaryBinomialField.field Fact.out (fun h => (by decide : ¬ Odd 2) (h ▸ A.original.odd))
    (PrimaryBinomialField.exponent_pos Fact.out A.original.primitive) A.omega_order _

instance coefficientFinite : Finite (Coefficient A) := by
  apply Nat.finite_of_card_ne_zero
  rw [PrimaryBinomialField.card_at (Fact.out : Nat.Prime Q)]
  exact pow_ne_zero _ (Nat.card_pos (α := K₀)).ne'

local instance literalFirstFintype : Fintype (Coefficient A) := Fintype.ofFinite _
local instance literalFirstDecEq : DecidableEq (Coefficient A) := Classical.decEq _

/-- The inclusion is the coefficient map of the literal quotient. -/
def embedding : K₀ →ₐ[B] Coefficient A :=
  (Algebra.ofId K₀ (Coefficient A)).restrictScalars B

theorem embedding_apply (x : K₀) :
    embedding A x = algebraMap K₀ (Coefficient A) x := rfl

def polynomial : (Coefficient A)[X] := A.original.source.map (algebraMap B (Coefficient A))
def mark : Coefficient A := embedding A A.original.mark
def zeta : Coefficient A := embedding A A.original.zeta

theorem zeta_primitive : IsPrimitiveRoot (zeta A) Q :=
  A.original.primitive.map_of_injective (embedding A).injective

theorem field_rank : Module.finrank B (Coefficient A) = LevelPairWindow.windowDegree p Q 2 :=
  PrimaryBinomialField.window_finrank A.original.base_rank 2 A.omega

theorem polynomial_map :
    (A.original.source.map (algebraMap B K₀)).map (embedding A).toRingHom = polynomial A := by
  rw [polynomial, Polynomial.map_map]
  rfl

theorem marked_root : (polynomial A).IsRoot (mark A) := by
  rw [← polynomial_map A]
  change ((A.original.source.map (algebraMap B K₀)).map (embedding A).toRingHom).eval
    ((embedding A).toRingHom A.original.mark) = 0
  rw [eval_map_apply, A.original.root, map_zero]

theorem separable : (polynomial A).Separable := A.original.separable.map
theorem splits : (polynomial A).Splits := A.original.splits.map _

/-- The actual original roots are carried in their supplied order,
through the very same map as the mark and deck root. -/
theorem mapped_label_product {m : ℕ} (tp : Fin m → K₀)
    (hprod : A.original.source.map (algebraMap B K₀) = ∏ j, (X-C (tp j))) :
    polynomial A = ∏ j, (X-C (embedding A (tp j))) := by
  rw [← polynomial_map A, hprod, Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rfl

def chart : SplitKummerInfinityData (polynomial A) Q d :=
  normalizedKummerInfinityData _ Q d (A.original.monic.map _)
    (by rw [polynomial, natDegree_map_eq_of_injective (algebraMap B (Coefficient A)).injective,
      A.original.degree])
    (zeta_primitive A).neZero'.out (zeta A) (zeta_primitive A)

theorem chart_zeta : (chart A).zeta = embedding A A.original.zeta := rfl

def markIndex : (polynomial A).roots.toFinset :=
  ⟨mark A, Multiset.mem_toFinset.mpr ((mem_roots (chart A).monic.ne_zero).mpr (marked_root A))⟩

theorem markIndex_val : (markIndex A).val = embedding A A.original.mark := rfl

theorem cover_irreducible : Irreducible (coverKummerPolynomial (polynomial A) Q) :=
  cover_kummer_irreducible _ Fact.out (mark A) (marked_root A)
    (stripRootDerivative _ (separable A) _ (marked_root A))

local notation "G" => polynomial A
local notation "K" => Coefficient A
local notation "L" => CoverFunctionField G Q

/-- The existing normalization agrees with transport of the original
target under the actual coefficient inclusion. -/
theorem target_map :
    FixedCoverCoordinates.ratMap (algebraMap K₀ K)
      (firstMarkN4Target (F := A.original.source.map (algebraMap B K₀)) A.original.mark) =
        firstMarkN4Target (F := G) (mark A) := by
  rw [FirstWindowNorm.target_map]
  change firstMarkN4Target
    (F := (A.original.source.map (algebraMap B K₀)).map (embedding A).toRingHom) (mark A) = _
  rw [polynomial_map A]

/-- At the unchanged target and chosen mark, use the existing first
window norm promise directly over the actual binomial quotient. -/
theorem first_promise :
    let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨cover_irreducible A⟩
    let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible A).ne_zero).finite
    let _ : IsGalois (RatFunc K) L :=
      (coverKummer_galois_degree G (Nat.succ_ne_zero n) (cover_irreducible A) _ (zeta_primitive A)).1
    FirstMarkNormPromise (chart A) (separable A) (markIndex A) := by
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨cover_irreducible A⟩
  let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible A).ne_zero).finite
  let _ : IsGalois (RatFunc K) L :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (cover_irreducible A) _ (zeta_primitive A)).1
  change FirstMarkNormPromise (chart A) (separable A) (markIndex A)
  exact FirstWindowNorm.promise_at_first_window (T := G) A.original.source rfl (chart A)
    A.original.splits (separable A) A.original.degree_pos A.original.odd (markIndex A) (field_rank A)

/-- Actual first dense frame in this field, with the original ordered
marked roots and the very same norm promise. The certified root port
and dense encoding are explicit inputs, as in the original caller. -/
theorem mounted_input {m w : ℕ} (port : RetainedScalarRootPort K Q)
    (f : DenseMaskRow K w) (hf : denseCertificatePolynomial f = G) (hw : 1 < w)
    (tp : Fin m → K₀)
    (hprod : A.original.source.map (algebraMap B K₀) = ∏ j, (X-C (tp j))) :
    ∃ input : DenseReducedN4Leading.Input K Q m w,
      MountedFirstFrame.runMountedFirstFrame port (Fact.out : Nat.Prime Q).one_lt
        f (zeta A) d (chart A).alpha (mark A) (fun j => embedding A (tp j)) = some input ∧
      runFirstMarkRootTable port ((G).derivative.eval (mark A)) (mark A)
        (fun j => embedding A (tp j)) = some input.finite.roots := by
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨cover_irreducible A⟩
  let _ : FiniteDimensional (RatFunc K) L := (AdjoinRoot.powerBasis (cover_irreducible A).ne_zero).finite
  let _ : IsGalois (RatFunc K) L :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (cover_irreducible A) _ (zeta_primitive A)).1
  obtain ⟨E₀,a,hN0,hG⟩ := first_promise A
  let hq : Nat.Prime Q := Fact.out
  obtain ⟨input,_,hframe,hroots,_⟩ := MountedFirstFrame.runMountedFirstFrame_exact
    (chart A) (separable A) (zeta_primitive A).neZero'.out port hq.one_lt f hf hw (mark A) (marked_root A)
    (fun j => embedding A (tp j)) (mapped_label_product A tp hprod) hq A.original.odd (splits A)
    A.original.degree_pos E₀ a hN0 hG
  exact ⟨input,hframe,hroots⟩

end
end PrimeFieldFactorization.RiemannRoch.PrimaryFirstWindow
