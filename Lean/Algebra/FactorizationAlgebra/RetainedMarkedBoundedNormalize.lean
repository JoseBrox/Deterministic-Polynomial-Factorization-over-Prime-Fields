module

public import FactorizationAlgebra.RetainedMarkedBoundedPivot
public import FactorizationAlgebra.RetainedMarkedHomogenizer
public import FactorizationAlgebra.RetainedPreparedPrimeField

/-! Rank and homogenizer routing for the actual marked bounded coefficient problem. -/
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

inductive MarkedBoundedReply (K : Type) [Semiring K] (N : ℕ) where
  | rank (row col : Fin N) (word left right : K[X]) (checks : ℕ)
  | homogenizer (free : ℕ) (word left right : K[X]) (checks : ℕ)
  | empty (checks : ℕ)
  | selected (free : ℕ) (v : Fin N → K[X]) (checks : ℕ)

def runMarkedBoundedNormalize (C : R → I → Polynomial (Polynomial K)) (Q : R → J → K[X])
    (B : S → I → K[X]) (b : S → K[X]) : MarkedBoundedReply K Sz :=
  match runMarkedBoundedPivot d F C Q B b with
  | .mixed r j a g c t => .rank r j a g c t
  | .regular st =>
    match finishMarkedNativeKernel F (markedBoundedUIndex (J := J) (R := R) (S := S) d F) st with
    | .mixed j a g c t => .homogenizer j a g c t
    | .empty t => .empty t
    | .selected j v t => .selected j v t

/-- Only selected regular rows are evaluated/decoded, and the actual
same original-coefficient index maps are used. -/
def markedBoundedReadbackAt (v : Fin Sz → K[X]) (x : K) :
    (I → K[X]) × (J → K[X]) :=
  let z := boundedNormUnpack (J := J) (R := R) (S := S) d F (fun a => (v a).eval x)
  (boundedNormT d F z,boundedNormY d F z)

def MarkedBoundedExact (C : R → I → Polynomial (Polynomial K)) (Q : R → J → K[X])
    (B : S → I → K[X]) (b : S → K[X]) (out : MarkedBoundedReply K Sz) : Prop :=
  match out with
  | .rank _ _ a g c checks => checks ≤ Sz*Sz ∧ MarkedOriginalSplit F a g c
  | .homogenizer _ a g c checks => checks ≤ Sz*Sz+Sz ∧ MarkedOriginalSplit F a g c
  | .empty checks => checks ≤ Sz*Sz+Sz ∧
      ∀ x, F.eval x = 0 →
        solveBoundedNormRelation d F (fun r i => (C r i).map (evalRingHom x))
          (fun r j => (Q r j).eval x) (fun s i => (B s i).eval x) (fun s => (b s).eval x) = none
  | .selected _ v checks => checks ≤ Sz*Sz+Sz ∧
      (∀ a, (v a).natDegree < F.natDegree) ∧
      ∀ x, F.eval x = 0 →
        solveBoundedNormRelation d F (fun r i => (C r i).map (evalRingHom x))
          (fun r j => (Q r j).eval x) (fun s i => (B s i).eval x) (fun s => (b s).eval x) =
        some (markedBoundedReadbackAt (J := J) (R := R) (S := S) d F v x)

theorem runMarkedBoundedNormalize_exact (hm : F.Monic) (hn : F ≠ 1)
    (hs : F.Splits) (hsep : F.Separable)
    (C : R → I → Polynomial (Polynomial K)) (Q : R → J → K[X]) (B : S → I → K[X]) (b : S → K[X]) :
    MarkedBoundedExact d F C Q B b (runMarkedBoundedNormalize d F C Q B b) := by
  let M := markedBoundedNormMatrix d F C Q B b
  let st : MarkedRankState K Sz := ⟨M,[],[],0⟩
  let u := markedBoundedUIndex (J := J) (R := R) (S := S) d F
  let A (x : K) :=
    boundedNormMatrix d F (fun r i => (C r i).map (evalRingHom x))
      (fun r j => (Q r j).eval x) (fun s i => (B s i).eval x) (fun s => (b s).eval x)
  have HE := markedGreedyLoop_exact hm hs hsep st (List.finRange Sz)
  have HC := markedGreedyLoop_checks F st (List.finRange Sz)
  unfold runMarkedBoundedNormalize
  change MarkedBoundedExact d F C Q B b
    (match markedGreedyLoop F st (List.finRange Sz) with
      | .mixed r j a g c t => .rank r j a g c t
      | .regular st' =>
        match finishMarkedNativeKernel F u st' with
        | .mixed j a g c t => .homogenizer j a g c t
        | .empty t => .empty t
        | .selected j v t => .selected j v t)
  cases h : markedGreedyLoop F st (List.finRange Sz) with
  | mixed r j a g c t =>
      rw [h] at HE HC
      exact ⟨by simpa [markedRankChecks,st] using HC,HE⟩
  | regular out =>
      rw [h] at HE HC
      have HC' : out.checks ≤ Sz*Sz := by simpa [markedRankChecks,st] using HC
      have HA (x : K) (hx : F.eval x = 0) :
          PrimeFieldFactorization.NativeKernel.finalScan (A x) =
            ⟨markedSpecialize out.matrix x,out.rows,out.cols⟩ := by
        have E := markedBoundedNormMatrix_specialize d F hm C Q B b x
        exact (congrArg (fun a => PrimeFieldFactorization.NativeKernel.finalScan a) E).symm.trans (HE x hx)
      have H := finishMarkedNativeKernel_exact hm hs hsep u out A HA
      let v0 : Fin Sz := ⟨0,Nat.zero_lt_of_lt u.isLt⟩
      let cols := markedKernelOfState out v0
      let js := List.finRange (Sz-out.cols.length)
      have bound := markedHomogenizeLoop_checks F u cols js out.checks
      change markedKernelChecks (finishMarkedNativeKernel F u out) ≤ _ at bound
      have Nt : js.length ≤ Sz := by simp [js]
      change MarkedBoundedExact d F C Q B b (match finishMarkedNativeKernel F u out with
        | .mixed j a g c t => .homogenizer j a g c t
        | .empty t => .empty t
        | .selected j v t => .selected j v t)
      cases he : finishMarkedNativeKernel F u out with
      | empty t =>
          rw [he] at H bound
          change t ≤ out.checks + js.length at bound
          refine ⟨by omega,fun x hx => ?_⟩
          unfold solveBoundedNormRelation
          change (solveNormalizedNativeKernel (A x) u).map _ = _
          rw [H x hx]
          rfl
      | mixed j a g c t =>
          rw [he] at H bound
          change t ≤ out.checks + js.length at bound
          exact ⟨by omega,H⟩
      | selected j v t =>
          rw [he] at H bound
          change t ≤ out.checks + js.length at bound
          have hr : ∀ a, (v a).natDegree < F.natDegree :=
            markedHomogenizeLoop_reduced F hm hn u cols js out.checks j v t he
          refine ⟨by omega,hr,fun x hx => ?_⟩
          unfold solveBoundedNormRelation
          change (solveNormalizedNativeKernel (A x) u).map _ = _
          rw [H x hx]
          rfl

/-
Native early readback is in RetainedMarkedPostFirstNative. The same proof
applies before the router, keeping both eval labels and witnessing both
kinds of native marks.
-/

end
end PrimeFieldFactorization.RiemannRoch
