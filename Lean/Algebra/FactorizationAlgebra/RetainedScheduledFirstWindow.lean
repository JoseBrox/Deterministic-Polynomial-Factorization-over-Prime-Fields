module

public import FactorizationAlgebra.RetainedFirstWindowNorm
public import FactorizationAlgebra.RetainedScheduledField
public import FactorizationAlgebra.RetainedMountedFirstFrame

/-! Mount the first original norm target in the literal prescribed
coefficient field. The root of unity and the mark are both images of
old input values under the same authenticated embedding. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.ScheduledFirstWindow
noncomputable section

/-- The actual prime-field polynomial, its selected old mark, and its
primitive root in the base field of degree e. -/
structure Original (p n d : ℕ) [Fact p.Prime] (K₀ : Type) [Field K₀]
    [Algebra (ZMod p) K₀] where
  source : (ZMod p)[X]
  monic : source.Monic
  separable : source.Separable
  splits : source.Splits
  degree : source.natDegree = (n+1)*d
  degree_pos : 0 < d
  odd : Odd (n+1)
  base_rank : Module.finrank (ZMod p) K₀ = orderOf ((p : ℕ) : ZMod (n+1))
  zeta : K₀
  primitive : IsPrimitiveRoot zeta (n+1)
  mark : K₀
  root : (source.map (algebraMap (ZMod p) K₀)).IsRoot mark

variable {p n d : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Algebra (ZMod p) K₀]
variable (S : Original p n d K₀)
local notation "Q" => (n+1)
local notation "K₂" => ScheduledField.At p Q 2
local notation "B₀" => ZMod p

local instance scheduledFintype : Fintype K₂ := Fintype.ofFinite K₂
local instance scheduledDecEq : DecidableEq K₂ := Classical.decEq K₂

include S in
theorem tame : IsUnit ((p : ℕ) : ZMod Q) :=
  TwistedLevelPair.tame_unit S.primitive.neZero'.out

include S in
omit [Fact (Nat.Prime (n+1))] in
theorem base_dvd : Module.finrank B₀ K₀ ∣ LevelPairWindow.windowDegree p Q 2 := by
  rw [S.base_rank]
  exact dvd_mul_right _ _

/-- The single embedding used for both old input values. -/
def embedding : K₀ →ₐ[B₀] K₂ :=
  ScheduledField.embed (Fact.out : Nat.Prime Q).one_lt (tame S) (base_dvd S)

def liftedPolynomial : K₂[X] := S.source.map (algebraMap B₀ K₂)

def liftedMark : K₂ := embedding S S.mark

def liftedZeta : K₂ := embedding S S.zeta

theorem lifted_primitive : IsPrimitiveRoot (liftedZeta S) Q :=
  S.primitive.map_of_injective (embedding S).injective

theorem polynomial_map :
    (S.source.map (algebraMap B₀ K₀)).map (embedding S).toRingHom = liftedPolynomial S := by
  rw [liftedPolynomial,Polynomial.map_map]
  congr 1
  ext a
  exact (embedding S).commutes a

theorem lifted_root : (liftedPolynomial S).IsRoot (liftedMark S) := by
  rw [← polynomial_map S]
  change ((S.source.map (algebraMap B₀ K₀)).map (embedding S).toRingHom).eval
    ((embedding S).toRingHom S.mark) = 0
  rw [eval_map_apply,S.root,map_zero]

omit [Fact (Nat.Prime (n+1))] in
theorem lifted_separable : (liftedPolynomial S).Separable := S.separable.map

omit [Fact (Nat.Prime (n+1))] in
theorem lifted_splits : (liftedPolynomial S).Splits := S.splits.map _

/-- The one normalized chart over the chosen scheduled field. -/
def chart : SplitKummerInfinityData (liftedPolynomial S) Q d :=
  normalizedKummerInfinityData _ Q d (S.monic.map _)
    (by rw [liftedPolynomial,natDegree_map_eq_of_injective (algebraMap B₀ K₂).injective,S.degree])
    (lifted_primitive S).neZero'.out (liftedZeta S) (lifted_primitive S)

theorem chart_zeta : (chart S).zeta = embedding S S.zeta := rfl

def markIndex : (liftedPolynomial S).roots.toFinset :=
  ⟨liftedMark S,Multiset.mem_toFinset.mpr ((mem_roots (chart S).monic.ne_zero).mpr (lifted_root S))⟩

theorem markIndex_val : (markIndex S).val = embedding S S.mark := rfl

include S in
theorem scheduled_rank : Module.finrank B₀ K₂ = LevelPairWindow.windowDegree p Q 2 :=
  ScheduledField.finrank_at (Fact.out : Nat.Prime Q).one_lt (tame S)

theorem irreducible : Irreducible (coverKummerPolynomial (liftedPolynomial S) Q) :=
  cover_kummer_irreducible _ Fact.out (liftedMark S) (lifted_root S)
    (stripRootDerivative _ (lifted_separable S) _ (lifted_root S))

local notation "G" => liftedPolynomial S
local notation "L₂" => CoverFunctionField G Q

/-- The transported target is the same derivative-normalized
original first target, not a second choice of rational function. -/
theorem target_map :
    let _ := (embedding S).toAlgebra
    FixedCoverCoordinates.ratMap (algebraMap K₀ K₂)
      (firstMarkN4Target (F := S.source.map (algebraMap B₀ K₀)) S.mark) =
        firstMarkN4Target (F := G) (liftedMark S) := by
  let _ := (embedding S).toAlgebra
  change FixedCoverCoordinates.ratMap (algebraMap K₀ K₂)
      (firstMarkN4Target (F := S.source.map (algebraMap B₀ K₀)) S.mark) =
        firstMarkN4Target (F := G) (liftedMark S)
  rw [FirstWindowNorm.target_map]
  change firstMarkN4Target
    (F := (S.source.map (algebraMap B₀ K₀)).map (embedding S).toRingHom)
      (liftedMark S) = _
  rw [polynomial_map S]

/-- The true first bound is now supplied by the actual chosen field.
The original norm promise uses the one chart and the one selected mark. -/
theorem first_promise :
    let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨irreducible S⟩
    let _ : FiniteDimensional (RatFunc K₂) L₂ := (AdjoinRoot.powerBasis (irreducible S).ne_zero).finite
    let _ : IsGalois (RatFunc K₂) L₂ :=
      (coverKummer_galois_degree G (Nat.succ_ne_zero n) (irreducible S) _ (lifted_primitive S)).1
    FirstMarkNormPromise (chart S) (lifted_separable S) (markIndex S) := by
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨irreducible S⟩
  let _ : FiniteDimensional (RatFunc K₂) L₂ := (AdjoinRoot.powerBasis (irreducible S).ne_zero).finite
  let _ : IsGalois (RatFunc K₂) L₂ :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (irreducible S) _ (lifted_primitive S)).1
  change FirstMarkNormPromise (chart S) (lifted_separable S) (markIndex S)
  exact FirstWindowNorm.promise_at_first_window (T := G) S.source rfl (chart S) S.splits
    (lifted_separable S) S.degree_pos S.odd (markIndex S) (scheduled_rank S)

/-- Transport the exact old label order through the same map used
for the marked root and primitive root. -/
theorem mapped_label_product {m : ℕ} (tp : Fin m → K₀)
    (hprod : S.source.map (algebraMap B₀ K₀) = ∏ j, (X-C (tp j))) :
    G = ∏ j, (X-C (embedding S (tp j))) := by
  rw [← polynomial_map S,hprod,Polynomial.map_prod]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rfl

/-- The selected field and actual norm promise mount the original
first frame, when supplied its checked dense row, old labels, and
certified scalar-root port. No second choice of either mark is made. -/
theorem mounted_input {m w : ℕ} (port : RetainedScalarRootPort K₂ Q)
    (f : DenseMaskRow K₂ w) (hf : denseCertificatePolynomial f = G) (hw : 1 < w)
    (tp : Fin m → K₀)
    (hprod : S.source.map (algebraMap B₀ K₀) = ∏ j, (X-C (tp j))) :
    ∃ input : DenseReducedN4Leading.Input K₂ Q m w,
      MountedFirstFrame.runMountedFirstFrame port (Fact.out : Nat.Prime Q).one_lt
        f (liftedZeta S) d (chart S).alpha (liftedMark S) (fun j => embedding S (tp j)) = some input ∧
      runFirstMarkRootTable port ((G).derivative.eval (liftedMark S)) (liftedMark S)
        (fun j => embedding S (tp j)) = some input.finite.roots := by
  let _ : Fact (Irreducible (coverKummerPolynomial G Q)) := ⟨irreducible S⟩
  let _ : FiniteDimensional (RatFunc K₂) L₂ := (AdjoinRoot.powerBasis (irreducible S).ne_zero).finite
  let _ : IsGalois (RatFunc K₂) L₂ :=
    (coverKummer_galois_degree G (Nat.succ_ne_zero n) (irreducible S) _ (lifted_primitive S)).1
  obtain ⟨E₀,a,hN0,hG⟩ := first_promise S
  let hq : Nat.Prime Q := Fact.out
  let hd : 1 ≤ d := S.degree_pos
  obtain ⟨input,_,hframe,hroots,_⟩ := MountedFirstFrame.runMountedFirstFrame_exact
    (chart S) (lifted_separable S) (lifted_primitive S).neZero'.out port hq.one_lt f hf hw (liftedMark S) (lifted_root S)
    (fun j => embedding S (tp j)) (mapped_label_product S tp hprod) hq S.odd (lifted_splits S)
    hd E₀ a hN0 hG
  exact ⟨input,hframe,hroots⟩

end
end PrimeFieldFactorization.RiemannRoch.ScheduledFirstWindow
