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

private def MarkedBoundedFullKernel
    (C : R → I → Polynomial (Polynomial K)) (Q : R → J → K[X])
    (B : S → I → K[X]) (b : S → K[X]) (out : MarkedBoundedReply K Sz) : Prop :=
  match out with
  | .selected _ v _ => ∀ x, F.eval x = 0 →
      solveNormalizedNativeKernel (markedSpecialize (markedBoundedNormMatrix d F C Q B b) x)
        (markedBoundedUIndex (J := J) (R := R) (S := S) d F) =
        some (fun i => (v i).eval x)
  | _ => True

private theorem runMarkedBoundedNormalize_full (hm : F.Monic) (hn : F ≠ 1)
    (hs : F.Splits) (hsep : F.Separable)
    (C : R → I → Polynomial (Polynomial K)) (Q : R → J → K[X])
    (B : S → I → K[X]) (b : S → K[X]) :
    MarkedBoundedExact d F C Q B b (runMarkedBoundedNormalize d F C Q B b) ∧
      MarkedBoundedFullKernel d F C Q B b (runMarkedBoundedNormalize d F C Q B b) := by
  let M := markedBoundedNormMatrix d F C Q B b
  let st : MarkedRankState K Sz := ⟨M,[],[],0⟩
  let u := markedBoundedUIndex (J := J) (R := R) (S := S) d F
  let A (x : K) := markedSpecialize M x
  let BAt (x : K) := boundedNormMatrix d F (fun r i => (C r i).map (evalRingHom x))
    (fun r j => (Q r j).eval x) (fun s i => (B s i).eval x) (fun s => (b s).eval x)
  have EA (x : K) : A x = BAt x := markedBoundedNormMatrix_specialize d F hm C Q B b x
  let P (out : MarkedBoundedReply K Sz) :=
    MarkedBoundedExact d F C Q B b out ∧ MarkedBoundedFullKernel d F C Q B b out
  have HE := markedGreedyLoop_exact hm hs hsep st (List.finRange Sz)
  have HC := markedGreedyLoop_checks F st (List.finRange Sz)
  change P (match markedGreedyLoop F st (List.finRange Sz) with
    | .mixed r j a g c t => .rank r j a g c t
    | .regular st' =>
      match finishMarkedNativeKernel F u st' with
      | .mixed j a g c t => .homogenizer j a g c t
      | .empty t => .empty t
      | .selected j v t => .selected j v t)
  cases h : markedGreedyLoop F st (List.finRange Sz) with
  | mixed r j a g c t =>
      rw [h] at HE HC
      exact ⟨⟨by simpa [markedRankChecks,st] using HC,HE⟩,trivial⟩
  | regular out =>
      rw [h] at HE HC
      have HC' : out.checks ≤ Sz*Sz := by simpa [markedRankChecks,st] using HC
      have HA (x : K) (hx : F.eval x = 0) :
          PrimeFieldFactorization.NativeKernel.finalScan (A x) =
            ⟨markedSpecialize out.matrix x,out.rows,out.cols⟩ := HE x hx
      have H := finishMarkedNativeKernel_exact hm hs hsep u out A HA
      let v0 : Fin Sz := ⟨0,Nat.zero_lt_of_lt u.isLt⟩
      let cols := markedKernelOfState out v0
      let js := List.finRange (Sz-out.cols.length)
      have bound := markedHomogenizeLoop_checks F u cols js out.checks
      change markedKernelChecks (finishMarkedNativeKernel F u out) ≤ _ at bound
      have Nt : js.length ≤ Sz := by simp [js]
      change P (match finishMarkedNativeKernel F u out with
        | .mixed j a g c t => .homogenizer j a g c t
        | .empty t => .empty t
        | .selected j v t => .selected j v t)
      cases he : finishMarkedNativeKernel F u out with
      | empty t =>
          rw [he] at H bound
          change t ≤ out.checks + js.length at bound
          refine ⟨⟨by omega,fun x hx => ?_⟩,trivial⟩
          unfold solveBoundedNormRelation
          change (solveNormalizedNativeKernel (BAt x) u).map _ = _
          rw [← EA x,H x hx]
          rfl
      | mixed j a g c t =>
          rw [he] at H bound
          change t ≤ out.checks + js.length at bound
          exact ⟨⟨by omega,H⟩,trivial⟩
      | selected j v t =>
          rw [he] at H bound
          change t ≤ out.checks + js.length at bound
          have hr : ∀ a, (v a).natDegree < F.natDegree :=
            markedHomogenizeLoop_reduced F hm hn u cols js out.checks j v t he
          refine ⟨⟨by omega,hr,fun x hx => ?_⟩,H⟩
          unfold solveBoundedNormRelation
          change (solveNormalizedNativeKernel (BAt x) u).map _ = _
          rw [← EA x,H x hx]
          rfl

theorem runMarkedBoundedNormalize_exact (hm : F.Monic) (hn : F ≠ 1)
    (hs : F.Splits) (hsep : F.Separable)
    (C : R → I → Polynomial (Polynomial K)) (Q : R → J → K[X])
    (B : S → I → K[X]) (b : S → K[X]) :
    MarkedBoundedExact d F C Q B b (runMarkedBoundedNormalize d F C Q B b) :=
  (runMarkedBoundedNormalize_full d F hm hn hs hsep C Q B b).1

private theorem mk_zero_of_marked_evals (hm : F.Monic) (hn : F ≠ 1)
    (hs : F.Splits) (hsep : F.Separable) {p : K[X]}
    (h : ∀ t, F.eval t = 0 → p.eval t = 0) : AdjoinRoot.mk F p = 0 := by
  apply (AdjoinRoot.mk_eq_zero (f := F)).2
  apply (modByMonic_eq_zero_iff_dvd (p := p) hm).1
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ F.roots.toFinset
  · intro t ht
    have ht' := (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp ht)
    change F.eval t = 0 at ht'
    exact (splitPivotResidue_eval F p t ht').trans (h t ht')
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots]
    exact natDegree_modByMonic_lt p hm hn

/-- Open the actual selected full coefficient word on the original mark quotient.
The native variable order and distinguished normalization slot are unchanged. -/
theorem openMarkedBoundedSelected (hm : F.Monic) (hn : F ≠ 1)
    (hs : F.Splits) (hsep : F.Separable)
    (C : R → I → Polynomial (Polynomial K)) (Q : R → J → K[X])
    (B : S → I → K[X]) (b : S → K[X])
    {free checks : ℕ} {v : Fin Sz → K[X]}
    (hSel : runMarkedBoundedNormalize d F C Q B b = .selected free v checks) :
    let M := markedBoundedNormMatrix d F C Q B b
    let z := fun i => AdjoinRoot.mk F (v i)
    let u := markedBoundedUIndex (J := J) (R := R) (S := S) d F
    (M.map (AdjoinRoot.mk F)).mulVec z = 0 ∧ z u = 1 ∧
      ∀ i, (v i).natDegree < F.natDegree := by
  let M := markedBoundedNormMatrix d F C Q B b
  let u := markedBoundedUIndex (J := J) (R := R) (S := S) d F
  let ρ := AdjoinRoot.mk F
  have H := runMarkedBoundedNormalize_full d F hm hn hs hsep C Q B b
  rw [hSel] at H
  have hv : ∀ i, (v i).natDegree < F.natDegree := H.1.2.1
  have HA (t : K) (ht : F.eval t = 0) :
      (markedSpecialize M t).mulVec (fun i => (v i).eval t) = 0 ∧ (v u).eval t = 1 :=
    solveNormalizedNativeKernel_sound (markedSpecialize M t) u
      (fun i => (v i).eval t) (H.2 t ht)
  change (M.map ρ).mulVec (ρ ∘ v) = 0 ∧ (ρ ∘ v) u = 1 ∧ _
  refine ⟨?_,?_,hv⟩
  · funext i
    change ((M.map ρ).mulVec (ρ ∘ v)) i = 0
    rw [← RingHom.map_mulVec ρ M v i]
    apply mk_zero_of_marked_evals F hm hn hs hsep
    intro t ht
    change (evalRingHom t) (M.mulVec v i) = 0
    rw [RingHom.map_mulVec (evalRingHom t) M v i]
    exact congrFun (HA t ht).1 i
  · change ρ (v u) = 1
    apply sub_eq_zero.mp
    rw [← map_one ρ,← map_sub]
    apply mk_zero_of_marked_evals F hm hn hs hsep
    intro t ht
    rw [eval_sub,eval_one,(HA t ht).2,sub_self]

/-
Native early readback is in RetainedMarkedPostFirstNative. The same proof
applies before the router, keeping both eval labels and witnessing both
kinds of native marks.
-/

end
end PrimeFieldFactorization.RiemannRoch
