module

public import FactorizationAlgebra.RetainedMarkedGreedyPivot
public import FactorizationAlgebra.BoundedNormRelation

/-! The marked coefficient probe for the actual padded bounded norm relation. -/
@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
variable {I J R S : Type} [Fintype I] [Fintype J] [Fintype R] [Fintype S]
variable [DecidableEq I] [DecidableEq J]
variable (d : I → ℕ) (F : K[X])
local notation "Sz" => BoundedNormSize (J := J) (R := R) (S := S) d F.natDegree
local notation "Col" => boundedNormColIndex (J := J) (R := R) (S := S) d F
local notation "Row" => boundedNormRowIndex (J := J) (R := R) (S := S) d F

def markedBoundedUIndex : Fin Sz :=
  Col (.inl (boundedNormU (J := J) d F))

/-- The basis probe of the original padded coefficient order, over the
polynomial representatives of the marks. -/
def markedBoundedProbe (j : Fin Sz) (v : BoundedNormVars (J := J) d F.natDegree) : K[X] :=
  if Col (.inl v) = j then 1 else 0

def markedBoundedProbeT (j : Fin Sz) (i : I) : Polynomial (Polynomial K) :=
  ∑ e : Fin (d i+1), monomial e.val
    (markedBoundedProbe (J := J) (R := R) (S := S) d F j (.inl ⟨i,e⟩))

def markedBoundedProbeY (i : Fin Sz) (j : J) : Polynomial (Polynomial K) :=
  ∑ e : Fin F.natDegree, monomial e.val
    (markedBoundedProbe (J := J) (R := R) (S := S) d F i (.inr (.inl ⟨j,e⟩)))

/-- Inner polynomial: original mark. Outer polynomial: original x-coordinate.
The width and padding are precisely those of the scalar coefficient matrix. -/
def markedBoundedNormMatrix (C : R → I → Polynomial (Polynomial K)) (Q : R → J → K[X])
    (B : S → I → K[X]) (b : S → K[X]) : MarkedMatrix K Sz :=
  fun i j =>
    let z := markedBoundedProbe (J := J) (R := R) (S := S) d F j
    match (Row).symm i with
    | .inl (.inl (r,k)) =>
      (((∑ a, C r a * markedBoundedProbeT (J := J) (R := R) (S := S) d F j a) -
        ∑ a, Polynomial.C (Q r a) * markedBoundedProbeY (R := R) (S := S) d F j a)
        %ₘ (F.map Polynomial.C)).coeff k
    | .inl (.inr s) =>
      (∑ a, B s a * z (.inl ⟨a,⟨d a,Nat.lt_succ_self _⟩⟩)) -
        b s * z (boundedNormU (J := J) d F)
    | .inr _ => 0

omit [DecidableEq K] [DecidableEq I] [DecidableEq J] in
theorem markedBoundedProbe_specialize (j : Fin Sz) (v : BoundedNormVars (J := J) d F.natDegree)
    (x : K) :
    (markedBoundedProbe (J := J) (R := R) (S := S) d F j v).eval x =
      boundedNormUnpack (J := J) (R := R) (S := S) d F (Pi.single j 1) v := by
  by_cases h : Col (.inl v) = j <;> simp [markedBoundedProbe,boundedNormUnpack,h]

omit [DecidableEq K] in
theorem markedBoundedNormMatrix_specialize (hm : F.Monic)
    (C : R → I → Polynomial (Polynomial K)) (Q : R → J → K[X]) (B : S → I → K[X]) (b : S → K[X])
    (x : K) :
    markedSpecialize (markedBoundedNormMatrix d F C Q B b) x =
      boundedNormMatrix d F (fun r i => (C r i).map (evalRingHom x))
        (fun r j => (Q r j).eval x) (fun s i => (B s i).eval x) (fun s => (b s).eval x) := by
  ext i j
  rw [markedSpecialize,boundedNormMatrix,LinearMap.toMatrix'_apply]
  change ((markedBoundedNormMatrix d F C Q B b) i j).eval x =
    (packedBoundedNormRows d F (fun r a => (C r a).map (evalRingHom x))
      (fun r e => (Q r e).eval x) (fun s a => (B s a).eval x)
      (fun s => (b s).eval x) (Pi.single j 1)) i
  simp only [markedBoundedNormMatrix,packedBoundedNormRows,LinearMap.coe_mk,AddHom.coe_mk]
  cases h : (Row).symm i with
  | inr v => simp
  | inl v =>
    cases v with
    | inr s =>
      simp [boundedNormRows,eval_sub,eval_finsetSum,eval_mul,markedBoundedProbe_specialize]
    | inl rk =>
      have hF : (F.map (Polynomial.C : K →+* K[X])).map (evalRingHom x) = F := by
        rw [Polynomial.map_map]
        suffices ((evalRingHom x).comp Polynomial.C) = RingHom.id K by rw [this,Polynomial.map_id]
        ext a
        simp
      simp only [boundedNormRows,LinearMap.coe_mk,AddHom.coe_mk]
      change (evalRingHom x) _ = _
      rw [← coeff_map (evalRingHom x),map_modByMonic _ (hm.map _),hF]
      simp only [Polynomial.map_sub,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
        Polynomial.map_monomial,coe_evalRingHom,boundedNormResidual,markedBoundedProbeT,markedBoundedProbeY,boundedNormT,boundedNormY,
        multipliers,markedBoundedProbe_specialize]

def runMarkedBoundedPivot (C : R → I → Polynomial (Polynomial K)) (Q : R → J → K[X])
    (B : S → I → K[X]) (b : S → K[X]) : MarkedRankReply K Sz :=
  runMarkedGreedyPivot F (markedBoundedNormMatrix d F C Q B b)

/-
The specialization proof uses a literal single padded column,
not an externally supplied equality.
-/

end
end PrimeFieldFactorization.RiemannRoch
