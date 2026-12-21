module

public import FactorizationAlgebra.RetainedPostFirstNorm

/-! Consume the actual retained multipliers in the cyclic wrap and post-first lift, without another bounded solve. -/
@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

section Generic

variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}

open scoped Classical in
/-- Literal N4 read on the already selected coefficient word. No solve here. -/
def receiveCyclicN4Unit (σ : L ≃ₐ[k] L) (G : k) (c : Fin (n+1) → L) : Option Lˣ :=
  let w := n4WrapRead σ G (n4CoeffPositivePower σ G c n)
  if hw : w ≠ 0 then some (Units.mk0 w hw) else none

theorem receiveCyclicN4Unit_value (σ : L ≃ₐ[k] L) (G : k) (c : Fin (n+1) → L)
    (h : Lˣ) (hr : receiveCyclicN4Unit σ G c = some h) :
    (h : L) = n4WrapRead σ G (n4CoeffPositivePower σ G c n) := by
  unfold receiveCyclicN4Unit at hr
  dsimp only at hr
  split at hr
  · exact (congrArg (fun u : Lˣ => (u : L)) (Option.some.inj hr)).symm
  · contradiction

end Generic

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "Lf" => CoverFunctionField F (n+1)
local notation "Dv" => SplitCoverDivisor F (n+1)
local notation "Ix" => Fin (n+1)
local notation "YIx" => N2KernelIndex (n+1)
local notation "Rts" => F.roots.toFinset

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)
variable (hp : (n+1).Prime)
variable {U : SplitCoverDivisor F (n+1)} (row : PostFirstNormRows D hs tp U)

local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one
local notation "ρ" => splitInfinity_primitive D
local notation "divisor" => coverPrincipalFinsupp D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

def postFirstN4Pack : Ix × Ix → Ix → Lf :=
  normCommonPackedCols Prod.fst (normCRT_reducedCols D U hs row.basis)

def postFirstN4FiniteFrame :=
  branchSourceCRTFrame tp row.source hp hs D.zeta D.zeta_pow_eq_one (postFirstN4Pack D hs tp row)

def postFirstN4LeadingFrame :=
  (normBoundaryChange (fun _ : Ix => 1)).comp
    (normGaugeFiniteLeadingFrame D U row.target Prod.fst
      (normCRT_reducedCols D U hs row.basis) row.width)

def postFirstBoundedSelected : Option (((Ix × Ix) → K[X]) × (YIx → K[X])) :=
  solveBoundedNormRelation row.width F (postFirstN4FiniteFrame D hs tp hp row)
    (n2KernelCols D.zeta) (normLeadingEntries (postFirstN4LeadingFrame D hs tp row))
    normLeadingTarget

def consumePostFirstReceivedUnit (t : Ix × Ix → K[X]) : Option Lfˣ :=
  receiveCyclicN4Unit σ row.target (n4ChosenBaseCoefficients (postFirstN4Pack D hs tp row) t)

def consumePostFirstReceivedStep (i : Rts) (t : Ix × Ix → K[X]) : Option (Dv × Lfˣ) :=
  (consumePostFirstReceivedUnit D hs tp row t).map fun h =>
    (postNormLift D hq ρ hs i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) U h, h)

theorem consumePostFirstReceivedUnit_eq (t : Ix × Ix → K[X]) (y : YIx → K[X])
    (hsel : postFirstBoundedSelected D hs tp hp row = some (t,y)) :
    consumePostFirstReceivedUnit D hs tp row t = runPostFirstNormUnit D hs tp hp row := by
  unfold runPostFirstNormUnit solveBoundedNormN4Power solveBoundedNormN4
  dsimp only
  change _ = (postFirstBoundedSelected D hs tp hp row).bind _
  rw [hsel, Option.bind_some]
  rfl

theorem consumePostFirstReceivedStep_eq (i : Rts) (t : Ix × Ix → K[X]) (y : YIx → K[X])
    (hsel : postFirstBoundedSelected D hs tp hp row = some (t,y)) :
    consumePostFirstReceivedStep D hs hq tp row i t = runPostFirstNormStep D hs hq tp hp i row := by
  unfold consumePostFirstReceivedStep runPostFirstNormStep
  rw [consumePostFirstReceivedUnit_eq D hs tp hp row t y hsel]

theorem consumePostFirstReceivedStep_exact (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ m, (X-C (tp m))) (hinj : Function.Injective tp)
    (i : Rts) (t : Ix × Ix → K[X]) (y : YIx → K[X])
    (hsel : postFirstBoundedSelected D hs tp hp row = some (t,y)) :
    ∃ (W : Dv) (h : Lfˣ),
      consumePostFirstReceivedStep D hs hq tp row i t = some (W,h) ∧
      runPostFirstNormStep D hs hq tp hp i row = some (W,h) ∧
      (h : Lf) = n4WrapRead σ row.target
        (n4CoeffPositivePower σ row.target (n4ChosenBaseCoefficients (postFirstN4Pack D hs tp row) t) n) ∧
      (∃ m : Marks, tp m = i.val) ∧
      Algebra.norm (RatFunc K) (h : Lf) = row.target ∧
      (∃ A : Dv, 0 ≤ A ∧ splitCoverDivisorDegree A ≤ ((n : ℤ) * (F.natDegree : ℤ)) ∧
        (∀ j : Ix, A (.inr j) = 0) ∧ divisor h = U - lam A) ∧
      U = lam W + divisor h ∧ PostFirstUniform W := by
  obtain ⟨W,h,hu,hstep,_,hmark,hnorm,hA,hsigned,huni,_,_⟩ :=
    runPostFirstNormStep_exact D hs hq tp hp ho hsp hprod hinj i row
  have H := (consumePostFirstReceivedUnit_eq D hs tp hp row t y hsel).trans hu
  refine ⟨W,h,(consumePostFirstReceivedStep_eq D hs hq tp hp row i t y hsel).trans hstep,
    hstep,?_,hmark,hnorm,hA,hsigned,huni⟩
  exact receiveCyclicN4Unit_value _ _ _ h H

end
end PrimeFieldFactorization.RiemannRoch
