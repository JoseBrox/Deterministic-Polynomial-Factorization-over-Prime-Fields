module

public import FactorizationAlgebra.RetainedValuationPackets
public import FactorizationAlgebra.SplitPivotInterpreter

/-! The original supplied ordered prime-field mark table suffices to
construct native coefficient masks from the actual original dense ideal.
There is no scan of the working extension, guessed valuation vector,
or generic descent/recognition of its coefficients. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable (p : ℕ) [Fact (Nat.Prime p)] {b q w : ℕ}

def nativeListedValuationBucket (x : Fin b → ZMod p) (ord : Fin b → ℕ) (j : Fin q) :
    (ZMod p)[X] :=
  Finset.prod ((Finset.univ : Finset (Fin b)).filter (fun i => ord i % q = j.val))
    (fun i => X-C (x i))

/-- Keep native coefficients through the computation. The only lift
into the working field is at the boundary of the existing S2 caller. -/
def nativeListedValuationRow (h : (ZMod p)[X]) (x : Fin b → ZMod p) (ord : Fin b → ℕ)
    (j : Fin q) : (ZMod p)[X] :=
  (1 - nativeListedValuationBucket p x ord j ^ (p-1)) %ₘ h

theorem nativeListedValuationBucket_eval (x : Fin b → ZMod p)
    (hinj : Function.Injective x) (ord : Fin b → ℕ) (j : Fin q) (i : Fin b) :
    (nativeListedValuationBucket p x ord j).eval (x i) = 0 ↔ ord i % q = j.val := by
  classical
  rw [nativeListedValuationBucket,eval_prod,Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k,hk,hz⟩
    have H : x i = x k := by simpa [sub_eq_zero] using hz
    rw [hinj H]
    exact (Finset.mem_filter.mp hk).2
  · intro hi
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,by simp⟩

theorem nativeListedValuationRow_eval (h : (ZMod p)[X]) (x : Fin b → ZMod p)
    (hinj : Function.Injective x) (ord : Fin b → ℕ) (j : Fin q) (i : Fin b)
    (hi : h.IsRoot (x i)) :
    (nativeListedValuationRow p h x ord j).eval (x i) =
      if ord i % q = j.val then 1 else 0 := by
  unfold nativeListedValuationRow
  rw [splitPivotResidue_eval _ _ _ hi, eval_sub, eval_one, eval_pow]
  let a := (nativeListedValuationBucket p x ord j).eval (x i)
  have he : a = 0 ↔ ord i % q = j.val := nativeListedValuationBucket_eval p x hinj ord j i
  have hp : p-1 ≠ 0 := by have := (Fact.out : p.Prime).one_lt; omega
  by_cases H : ord i % q = j.val
  · rw [ite_eq_left H, show (nativeListedValuationBucket p x ord j).eval (x i) = 0 from he.mpr H,
      zero_pow hp,sub_zero]
  · have H' : a ^ (p-1) = 1 := by
      simpa only [ZMod.card] using FiniteField.pow_card_sub_one_eq_one a (fun hz => H (he.mp hz))
    rw [ite_eq_right H, H', sub_self]

variable {K : Type} [Field K] [DecidableEq K] [Algebra (ZMod p) K]
local notation "φ" => (algebraMap (ZMod p) K)

omit [DecidableEq K] in
theorem nativeListedMarks_cover (h : (ZMod p)[X]) (x : Fin b → ZMod p)
    (hx : h = ∏ i, (X-C (x i))) (t : K) (ht : (h.map φ).IsRoot t) :
    ∃ i : Fin b, φ (x i) = t := by
  have H : (h.map φ).eval t = 0 := ht
  rw [hx,Polynomial.map_prod,eval_prod] at H
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp H
  exact ⟨i,(by simpa only [Polynomial.map_sub,map_X,map_C,eval_sub,eval_X,eval_C,sub_eq_zero] using hi :
    t = φ (x i)).symm⟩

theorem nativeListedMarks_root (h : (ZMod p)[X]) (x : Fin b → ZMod p)
    (hx : h = ∏ i, (X-C (x i))) (i : Fin b) : h.IsRoot (x i) := by
  change h.eval (x i) = 0
  rw [hx,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

omit [DecidableEq K] in
theorem nativeListedMarks_lifted_root (h : (ZMod p)[X]) (x : Fin b → ZMod p)
    (hx : h = ∏ i, (X-C (x i))) (i : Fin b) : (h.map φ).IsRoot (φ (x i)) := by
  change (h.map φ).eval (φ (x i)) = 0
  rw [eval_map,eval₂_at_apply,nativeListedMarks_root p h x hx i,map_zero]

variable [NeZero q]

/-- At each original mark evaluate the actual represented basis's Hasse
order. Then form the coefficient mask natively, on the very same table. -/
def nativeListedBasisMask (h : (ZMod p)[X]) (x : Fin b → ZMod p)
    (A : Fin q → Fin q → DenseMaskRow K w) (j : Fin q) : (ZMod p)[X] :=
  nativeListedValuationRow p h x (fun i => denseMarkedOrder A (φ (x i))) j

def nativeListedBasisMaskLift (h : (ZMod p)[X]) (x : Fin b → ZMod p)
    (A : Fin q → Fin q → DenseMaskRow K w) (j : Fin q) : MarkAlgebra (h.map φ) :=
  AdjoinRoot.mk (h.map φ) ((nativeListedBasisMask p h x A j).map φ)

theorem nativeListedBasisMaskLift_exact (h : (ZMod p)[X]) (hsep : h.Separable) (x : Fin b → ZMod p)
    (hx : h = ∏ i, (X-C (x i))) (A : Fin q → Fin q → DenseMaskRow K w)
    (t : K) (ht : (h.map φ).IsRoot t) (j : Fin q) :
    markSpecialization (h.map φ) t ht (nativeListedBasisMaskLift p h x A j) =
      if denseMarkedOrder A t % q = j.val then 1 else 0 := by
  have hinj := Polynomial.separable_prod_X_sub_C_iff.mp (hx ▸ hsep)
  obtain ⟨i,rfl⟩ := nativeListedMarks_cover p h x hx t ht
  rw [nativeListedBasisMaskLift,mark_specialization_mk,eval_map,eval₂_at_apply,nativeListedBasisMask,
    nativeListedValuationRow_eval p h x hinj _ j i (nativeListedMarks_root p h x hx i)]
  split <;> simp

variable (h : (ZMod p)[X]) {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial (h.map (algebraMap (ZMod p) K)) q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]
variable [IsGalois (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]
local notation "HF" => h.map (algebraMap (ZMod p) K)
local notation "Dv" => SplitCoverDivisor (h.map (algebraMap (ZMod p) K)) q

/-- Eliminate the supplied valuation-mask table at each genuine level
of the factor-free caller. The only ideal data used are its actual
original finite basis rows. The list is the literal original chart. -/
theorem nativeListedBasisMask_from_level
    (D : SplitKummerInfinityData HF q d) (hz : IsPrimitiveRoot D.zeta q)
    (hq : (q : K) ≠ 0) (hsep : h.Separable) (x : Fin b → ZMod p)
    (hx : h = ∏ i, (X-C (x i)))
    (a : RetainedFactorFreeLevel K q) (Div Tgt : Dv)
    (auth : RetainedFactorFreeLevel.Authentic D hz hq (hsep.map (f := φ)).squarefree a Div Tgt)
    (t : K) (ht : (HF).IsRoot t) (j : Fin q) :
    markSpecialization HF t ht (nativeListedBasisMaskLift p h x a.affine.finiteBasis j) =
      if j.val = (branchS2DivisorCoeff HF q (hsep.map (f := φ)) Div t ht : ZMod q).val then 1 else 0 := by
  rw [nativeListedBasisMaskLift_exact p h hsep x hx,
    ← denseMarkedOrder_from_level D hz hq (hsep.map (f := φ)) a Div Tgt auth t ht,
    Int.cast_natCast,ZMod.val_natCast]
  by_cases H : j.val = denseMarkedOrder a.affine.finiteBasis t % q <;> simp [H,eq_comm]

end
end PrimeFieldFactorization.RiemannRoch
