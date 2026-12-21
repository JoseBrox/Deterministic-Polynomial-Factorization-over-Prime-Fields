module

public import FactorizationAlgebra.RetainedMarkedBoundedNormalize
public import FactorizationAlgebra.RetainedPostFirstReceivedN4

/-! Join the marked bounded normalizer with the original componentwise post-first norm caller. -/
@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "Lf" => CoverFunctionField F (n+1)
local notation "Dv" => SplitCoverDivisor F (n+1)
local notation "Sh" => Fin (n+1)
local notation "Ix" => Sh × Sh
local notation "YIdx" => N2KernelIndex (n+1)
local notation "SIdx" => NormLeadingRow n
local notation "Rts" => F.roots.toFinset

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)
variable (hp : (n+1).Prime)
variable (U : F.roots.toFinset → SplitCoverDivisor F (n+1))

structure PostFirstMarkedFrames where
  width : Ix → ℕ
  row : ∀ i : Rts, PostFirstNormRows D hs tp (U i)
  finite : Ix → Ix → Polynomial (Polynomial K)
  leading : SIdx → Ix → K[X]
  exactWidth : ∀ i, (row i).width = width
  exactFinite : ∀ (i : Rts) r j,
    (finite r j).map (evalRingHom i.val) = postFirstN4FiniteFrame D hs tp hp (row i) r j
  exactLeading : ∀ (i : Rts) s j,
    (leading s j).eval i.val = normLeadingEntries (postFirstN4LeadingFrame D hs tp (row i)) s j

variable (fr : PostFirstMarkedFrames D hs tp hp U)
local notation "Sz" => BoundedNormSize (J := YIdx) (R := Ix) (S := SIdx) fr.width F.natDegree

def runPostFirstMarkedNormalize : MarkedBoundedReply K Sz :=
  runMarkedBoundedNormalize fr.width F fr.finite
    (fun r j => C (n2KernelCols D.zeta r j)) fr.leading (fun s => C (normLeadingTarget s))

def postFirstMarkedReadbackAt (v : Fin Sz → K[X]) (i : Rts) :
    (Ix → K[X]) × (YIdx → K[X]) :=
  markedBoundedReadbackAt (J := YIdx) (R := Ix) (S := SIdx) fr.width F v i.val

inductive PostFirstMarkedReply (K : Type) [Semiring K] (V M : Type) where
  | rank (row col : ℕ) (word left right : K[X]) (checks : ℕ)
  | homogenizer (free : ℕ) (word left right : K[X]) (checks : ℕ)
  | next (free : ℕ) (W : V) (h : M)

/-- Early routes are unchanged and bypass readback/wrap. On regular branch
the same selected row is received by the post-first scalar consumer. -/
def runMarkedPostFirstStep (i : Rts) : Option (PostFirstMarkedReply K Dv Lfˣ) :=
  match runPostFirstMarkedNormalize D hs tp hp U fr with
  | .rank r j a g c t => some (.rank r.val j.val a g c t)
  | .homogenizer j a g c t => some (.homogenizer j a g c t)
  | .empty _ => none
  | .selected j v _ =>
    let ty := postFirstMarkedReadbackAt D hs tp hp U fr v i
    (consumePostFirstReceivedStep D hs hq tp (fr.row i) i ty.1).map
      (fun p => .next j p.1 p.2)

theorem postFirstMarkedSelected_auth (hn : F ≠ 1) (hsp : F.Splits)
    (i : Rts) (j : ℕ) (v : Fin Sz → K[X]) (k : ℕ)
    (hsel : runPostFirstMarkedNormalize D hs tp hp U fr = .selected j v k) :
    postFirstBoundedSelected D hs tp hp (fr.row i) =
      some (postFirstMarkedReadbackAt D hs tp hp U fr v i) := by
  have E := runMarkedBoundedNormalize_exact fr.width F D.monic hn hsp hs
    fr.finite (fun r j => C (n2KernelCols D.zeta r j)) fr.leading
    (fun s => C (normLeadingTarget s))
  change MarkedBoundedExact fr.width F _ _ _ _ (runPostFirstMarkedNormalize D hs tp hp U fr) at E
  rw [hsel] at E
  have H := E.2.2 i.val ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property))
  have C' : (fun r j => (fr.finite r j).map (evalRingHom i.val)) =
      postFirstN4FiniteFrame D hs tp hp (fr.row i) :=
    funext fun r => funext (fr.exactFinite i r)
  have L' : (fun s j => (fr.leading s j).eval i.val) =
      normLeadingEntries (postFirstN4LeadingFrame D hs tp (fr.row i)) :=
    funext fun s => funext (fr.exactLeading i s)
  unfold postFirstBoundedSelected
  rw [fr.exactWidth i,← C',← L']
  simp only [eval_C] at H
  exact H

theorem runMarkedPostFirstStep_regular (hn : F ≠ 1) (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ m, (X-C (tp m))) (hinj : Function.Injective tp)
    (i : Rts) (j : ℕ) (v : Fin Sz → K[X]) (k : ℕ)
    (hsel : runPostFirstMarkedNormalize D hs tp hp U fr = .selected j v k) :
    ∃ (W : Dv) (h : Lfˣ),
      runMarkedPostFirstStep D hs hq tp hp U fr i = some (.next j W h) ∧
      runPostFirstNormStep D hs hq tp hp i (fr.row i) = some (W,h) ∧
      postFirstBoundedSelected D hs tp hp (fr.row i) =
        some (postFirstMarkedReadbackAt D hs tp hp U fr v i) ∧
      (h : Lf) =
        n4WrapRead (coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one) (fr.row i).target
          (n4CoeffPositivePower (coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one)
            (fr.row i).target (n4ChosenBaseCoefficients (postFirstN4Pack D hs tp (fr.row i))
              (postFirstMarkedReadbackAt D hs tp hp U fr v i).1) n) ∧
      (∃ m : Marks, tp m = i.val) ∧ Algebra.norm (RatFunc K) (h : Lf) = (fr.row i).target ∧
      (∃ A : Dv, 0 ≤ A ∧ splitCoverDivisorDegree A ≤ ((n : ℤ) * (F.natDegree : ℤ)) ∧
        (∀ l : Sh, A (.inr l) = 0) ∧ coverPrincipalFinsupp D h = U i -
          principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) A) ∧
      U i = principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) W +
        coverPrincipalFinsupp D h ∧ PostFirstUniform W := by
  let ty := postFirstMarkedReadbackAt D hs tp hp U fr v i
  have E : postFirstBoundedSelected D hs tp hp (fr.row i) = some (ty.1,ty.2) :=
    postFirstMarkedSelected_auth D hs tp hp U fr hn hsp i j v k hsel
  obtain ⟨W,h,hstep,hold,hwrap,hlabel,hNorm,hA,hsigned,huni⟩ :=
    consumePostFirstReceivedStep_exact D hs hq tp hp (fr.row i) ho hsp hprod hinj i ty.1 ty.2 E
  refine ⟨W,h,?_,hold,E,hwrap,hlabel,hNorm,hA,hsigned,huni⟩
  rw [runMarkedPostFirstStep,hsel]
  change ((consumePostFirstReceivedStep D hs hq tp (fr.row i) i ty.1).map _) = _
  rw [hstep,Option.map_some]

include hq in
theorem runPostFirstMarkedNormalize_ne_empty (hn : F ≠ 1) (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ m, (X-C (tp m))) (hinj : Function.Injective tp)
    (i : Rts) (k : ℕ) :
    runPostFirstMarkedNormalize D hs tp hp U fr ≠ .empty k := by
  intro hempty
  have E := runMarkedBoundedNormalize_exact fr.width F D.monic hn hsp hs
    fr.finite (fun r j => C (n2KernelCols D.zeta r j)) fr.leading
    (fun s => C (normLeadingTarget s))
  change MarkedBoundedExact fr.width F _ _ _ _ (runPostFirstMarkedNormalize D hs tp hp U fr) at E
  rw [hempty] at E
  have H := E.2 i.val ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property))
  have C' : (fun r j => (fr.finite r j).map (evalRingHom i.val)) =
      postFirstN4FiniteFrame D hs tp hp (fr.row i) :=
    funext fun r => funext (fr.exactFinite i r)
  have L' : (fun s j => (fr.leading s j).eval i.val) =
      normLeadingEntries (postFirstN4LeadingFrame D hs tp (fr.row i)) :=
    funext fun s => funext (fr.exactLeading i s)
  have Hnone : postFirstBoundedSelected D hs tp hp (fr.row i) = none := by
    unfold postFirstBoundedSelected
    rw [fr.exactWidth i,← C',← L']
    simpa only [eval_C] using H
  obtain ⟨_,h,_,_,Hobs,_,_,_,_,_,_,_⟩ :=
    runPostFirstNormStep_exact D hs hq tp hp ho hsp hprod hinj i (fr.row i)
  obtain ⟨t,y,hsol,_⟩ := Hobs
  change postFirstBoundedSelected D hs tp hp (fr.row i) = some (t,y) at hsol
  rw [Hnone] at hsol
  contradiction

/-
Scope: componentwise scalar specialization, not a simultaneous N4 or a
complete recursive scheduler. This h is distinct from the later S2 RR h.
-/

end
end PrimeFieldFactorization.RiemannRoch
