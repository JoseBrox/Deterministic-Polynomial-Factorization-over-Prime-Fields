module

public import FactorizationAlgebra.RetainedDenseReducedN4Frame

/-! The exact reduced packet's Laurent coefficients are mounted
once, then normalized by the original target gauge and boundary
change. The finite packet and actual selected widths pass unchanged
to the one bounded solve. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseReducedN4Leading

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s z m : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => (J × J)
local notation "E" => DenseReducedGrades.Entry K Q
local notation "φ" => denseCertificatePolynomial
local notation "rot" => Equiv.symm (finRotate Q)
local notation "Frame" => ((Ix → K) →ₗ[K] Matrix J J K)

def frozen (f : DenseMaskRow K s) (d : ℕ) (pole : ℤ) (α : J → K) (rows : J → J → E) :
    Ix → J → Option K :=
  let tab := Vector.ofFn fun b : J => Vector.ofFn fun i : J => Vector.ofFn fun j : J =>
    DenseReducedGrades.leading f d pole α rows i b j
  fun i j => tab[i.1.val][i.2.val][j.val]

theorem frozen_exact (f : DenseMaskRow K s) (d : ℕ) (pole : ℤ) (α : J → K) (rows : J → J → E) :
    frozen f d pole α rows = fun i j => DenseReducedGrades.leading f d pole α rows i.2 i.1 j := by
  funext i j
  simp only [frozen,Vector.getElem_ofFn]

/-- The nonmonic target is the polynomial supplied to admission.
Its rational-function denominator is 1, so the exact gauge ratio
is this target's leading coefficient, not the monic orbit's 1. -/
def gauge (target : DenseMaskRow K z) (read : Ix → J → Option K) (i : Ix) : Matrix J J K :=
  fun j k => if rot^[i.1.val] j = k then
    (read i j).getD 0 * normGaugeResidueTwist (denseNormLead target) i.1.val j
  else 0

/-- Apply the original boundary change to each basis matrix just once,
before forming their linear combination for the unchanged solver. -/
def normalizeColumns (target : DenseMaskRow K z) (read : Ix → J → Option K) : Ix → Matrix J J K :=
  let tab := Vector.ofFn fun b : J => Vector.ofFn fun i : J =>
    let M := normBoundaryChange (fun _ : J => 1) (gauge target read (b,i))
    Vector.ofFn fun j : J => Vector.ofFn fun k : J => M j k
  fun i j k => tab[i.1.val][i.2.val][j.val][k.val]

theorem normalizeColumns_exact (target : DenseMaskRow K z) (read : Ix → J → Option K) (i : Ix) :
    normalizeColumns target read i = normBoundaryChange (fun _ : J => 1) (gauge target read i) := by
  ext j k
  simp only [normalizeColumns,Vector.getElem_ofFn]

def prepareColumns (f : DenseMaskRow K s) (target : DenseMaskRow K z)
    (d : ℕ) (pole : ℤ) (α : J → K) (rows : J → J → E) : Option (Ix → Matrix J J K) :=
  let read := frozen f d pole α rows
  if ∀ a : Ix × J, (read a.1 a.2).isSome then some (normalizeColumns target read)
  else none

def prepare (f : DenseMaskRow K s) (target : DenseMaskRow K z)
    (d : ℕ) (pole : ℤ) (α : J → K) (rows : J → J → E) : Option Frame :=
  (prepareColumns f target d pole α rows).map (Fintype.linearCombination K)

structure Input (K : Type) [Field K] (q marks s : ℕ) where
  finite : DenseReducedN4Frame.Output K q marks s
  leading : (((Fin q × Fin q) → K) →ₗ[K] Matrix (Fin q) (Fin q) K)

def mount (f : DenseMaskRow K s) (target : DenseMaskRow K z)
    (d : ℕ) (pole : ℤ) (α : J → K) (out : DenseReducedN4Frame.Output K Q m s) :
    Option (Input K Q m s) :=
  (prepare f target d pole α out.rows).map fun l => ⟨out,l⟩

noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)

local notation "L" => CoverFunctionField F Q
local notation "V" => SplitCoverDivisor F Q
local notation "val" => denseMarkedBranchValue (F := F)
local notation "Kbase" => RatFunc K

include hq in
theorem prepare_exact (f : DenseMaskRow K s) (hf : φ f = F) (target : DenseMaskRow K z)
    (W : V) (pole : ℤ) (hi : ∀ j : J, W (.inr j) = -pole)
    (rows : J → J → E) (H : DenseReducedGrades.Semantics D hs W rows)
    (tp : Fin m → K) (row : PostFirstNormRows D hs tp W)
    (hG : row.target = algebraMap K[X] Kbase (φ target))
    (hcol : ∀ i : Ix, normCRT_reducedCols D W hs row.basis i = val (rows i.2 i.1).1)
    (hwidth : ∀ i : Ix, row.width i = (rows i.2 i.1).2) :
    prepare f target d pole D.alpha rows = some (postFirstN4LeadingFrame D hs tp row) := by
  let c (i : Ix) (j : J) := (normInfinityScaled D (fun r => postNormPrefix D W i.1.val (.inr r))
    (normCRT_reducedCols D W hs row.basis i) (-(row.width i : ℤ)) j).coeff 0
  have hread (i : Ix) (j : J) : frozen f d pole D.alpha rows i j = some (c i j) := by
    rw [frozen_exact]
    change DenseReducedGrades.leading f d pole D.alpha rows i.2 i.1 j = _
    rw [DenseReducedGrades.leading_exact D hs hq f hf W pole hi rows H]
    unfold normInfinityLead c
    rw [H.height,hcol,hwidth]
  have hcheck : ∀ a : Ix × J, (frozen f d pole D.alpha rows a.1 a.2).isSome := by
    intro a
    rw [hread]
    rfl
  unfold prepare prepareColumns
  rw [ite_eq_left hcheck,Option.map_some]
  apply congrArg some
  unfold postFirstN4LeadingFrame normGaugeFiniteLeadingFrame
  have g : denseNormLead target = row.target.num.leadingCoeff / row.target.denom.leadingCoeff := by
    rw [hG,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,Polynomial.leadingCoeff_one,div_one,denseNormLead_exact]
  let R (i : Ix) : Matrix J J K := fun j k => if rot^[i.1.val] j = k then
    c i j * normGaugeResidueTwist (row.target.num.leadingCoeff / row.target.denom.leadingCoeff) i.1.val j
    else 0
  have hg (i : Ix) : gauge target (frozen f d pole D.alpha rows) i = R i := by
    ext j k
    simp only [gauge,R,hread,Option.getD_some,g]
  apply (Pi.basisFun K Ix).ext
  intro i
  calc
    _ = normBoundaryChange (fun _ : J => 1) (R i) := by
      rw [Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul,normalizeColumns_exact,hg]
    _ = _ := by
      change _ = ((normBoundaryChange (fun _ : J => 1)).comp (Fintype.linearCombination K R))
        ((Pi.basisFun K Ix) i)
      rw [Pi.basisFun_apply,LinearMap.comp_apply,Fintype.linearCombination_apply_single,one_smul]

/-- This is the unchanged bounded reference solve on the retained
finite coefficients, widths and normalized leading frame. -/
def solve (F : K[X]) (ζ : K) (out : Input K Q m s) :
    Option ((Ix → K[X]) × (N2KernelIndex Q → K[X])) :=
  solveBoundedNormRelation (fun i => (out.finite.rows i.2 i.1).2) F
    (fun sb i => φ (out.finite.finite sb i)) (n2KernelCols ζ)
    (normLeadingEntries out.leading) normLeadingTarget

theorem solve_exact (W : V) (tp : Fin m → K) (hp : (n+1).Prime)
    (row : PostFirstNormRows D hs tp W) (out : Input K Q m s)
    (hwidth : ∀ i : Ix, row.width i = (out.finite.rows i.2 i.1).2)
    (hfinite : ∀ sb i : Ix, φ (out.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i)
    (hlead : out.leading = postFirstN4LeadingFrame D hs tp row) :
    solve F D.zeta out = postFirstBoundedSelected D hs tp hp row := by
  unfold solve postFirstBoundedSelected
  rw [← funext hwidth,funext (fun sb => funext (hfinite sb)),hlead]

/-- Feed the one selected coefficient word into the existing receiver.
The proof row is used to interpret those coordinates, not to rebuild
either input frame or to solve a second system. -/
def solveStep (W : V) (tp : Fin m → K) (row : PostFirstNormRows D hs tp W)
    (i : F.roots.toFinset) (out : Input K Q m s) : Option (V × Lˣ) :=
  (solve F D.zeta out).bind fun selected =>
    consumePostFirstReceivedStep D hs hq tp row i selected.1

theorem solveStep_on_return (W : V) (tp : Fin m → K) (hp : (n+1).Prime)
    (row : PostFirstNormRows D hs tp W) (out : Input K Q m s) (i : F.roots.toFinset)
    (hwidth : ∀ i : Ix, row.width i = (out.finite.rows i.2 i.1).2)
    (hfinite : ∀ sb i : Ix, φ (out.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i)
    (hlead : out.leading = postFirstN4LeadingFrame D hs tp row)
    (u : Ix → K[X]) (y : N2KernelIndex Q → K[X]) (h : solve F D.zeta out = some (u,y)) :
    solveStep D hs hq W tp row i out = runPostFirstNormStep D hs hq tp hp i row := by
  rw [solveStep,h,Option.bind_some]
  apply consumePostFirstReceivedStep_eq D hs hq tp hp row i u y
  rw [← solve_exact D hs W tp hp row out hwidth hfinite hlead,h]

end
end PrimeFieldFactorization.RiemannRoch.DenseReducedN4Leading
