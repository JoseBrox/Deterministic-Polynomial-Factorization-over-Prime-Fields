module

public import FactorizationAlgebra.RetainedFirstRoundedCubicCRT
public import FactorizationAlgebra.RetainedPostFirstReceivedN4

/-! Exact bridge from the reached cubic geometry and admitted branch CRT
to the existing bounded polynomial solve and same-vector N4 receiver.
This is the reference polynomial computation, not a physical tariff. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

set_option maxHeartbeats 850000

variable {K : Type} [instField : Field K] [DecidableEq K] {F : K[X]} {d m u v : ℕ}
variable [instI : Fact (Irreducible (coverKummerPolynomial F (2+1)))]
variable [instFin : FiniteDimensional (RatFunc K) (CoverFunctionField F (2+1))]
variable [instGal : IsGalois (RatFunc K) (CoverFunctionField F (2+1))]
local notation "L" => CoverFunctionField F (2+1)
local notation "V" => SplitCoverDivisor F (2+1)
local notation "J" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial

variable (D : SplitKummerInfinityData F (2+1) d) (hs : F.Separable)
variable (hq : ((2+1 : ℕ) : K) ≠ 0) (tp : Fin m → K) (hp : (2+1).Prime)
variable {W : SplitCoverDivisor F (2+1)}

/-- The conversion to the canonical corrected module changes only the
proof presentation of a basis; the fractions and signed widths are
exactly those of the reached geometry. -/
theorem cubicReceivedRows_exact
    (p : ∀ b : J, @CubicNormGradeGeometry K instField F d instI instFin instGal D hs W b) (G : RatFunc K)
    (source : ∀ j, MarkedBranchSource F (2+1) G (tp j))
    (promise : ∃ (E₀ : V) (a : Lˣ),
      W = coverPrincipalFinsupp (q := (2+1)) D a + (E₀-coverPrincipalFinsuppDeck (q := (2+1)) D E₀) ∧
        Algebra.norm (RatFunc K) (a : L) = G) :
    ∃ row : @PostFirstNormRows K instField F 2 d instI instFin instGal D hs (Fin m) tp W,
      (∀ i : J × J, normCRT_reducedCols (n := 2) D W hs row.basis i = (p i.1).column i.2) ∧
      (∀ i : J × J, row.width i = (p i.1).width i.2) ∧
      ∃ (hG : row.target = G),
        (∀ j, (hG ▸ row.source j) = source j) := by
  choose basis hBasis using fun b : J => cubicNormGradeGeometry_canonical_values D hs W b (p b)
  let row : @PostFirstNormRows K instField F 2 d instI instFin instGal D hs (Fin m) tp W := {
    target := G
    source := source
    basis := basis
    width := fun i => (p i.1).width i.2
    reduced := by
      intro b
      have H : (fun i : J => normInfinityLead (q := (2+1)) D (fun r : J => postNormPrefix (q := (2+1)) D W b.val (.inr r))
          (normCRT_reducedCols (n := 2) D W hs basis (b,i))) = (p b).leading := by
        funext i j
        rw [normCRT_reducedCols,hBasis b i]
        exact (p b).leading_exact i j
      rw [H]
      exact (p b).leading_independent
    exactWidth := by
      rintro ⟨b,i⟩
      rw [normCRT_reducedCols,hBasis b i]
      exact (p b).height_exact i
    normPromise := promise
  }
  exact ⟨row,fun i => hBasis i.1 i.2,fun _ => rfl,rfl,fun _ => rfl⟩

/-- The issued dense finite matrix is the literal solver input.
The signed infinity rows remain the exact checked reference ones. -/
def solveCubicReceivedRows (row : @PostFirstNormRows K instField F 2 d instI instFin instGal D hs (Fin m) tp W)
    (M : (J × J) → (J × J) → DenseMaskRow K v) :
    Option (((J × J) → K[X]) × (N2KernelIndex (2+1) → K[X])) :=
  solveBoundedNormRelation row.width F (fun sb i => φ (M sb i))
    (n2KernelCols D.zeta) (normLeadingEntries (postFirstN4LeadingFrame (n := 2) D hs tp row)) normLeadingTarget

theorem solveCubicReceivedRows_eq (row : @PostFirstNormRows K instField F 2 d instI instFin instGal D hs (Fin m) tp W)
    (M : (J × J) → (J × J) → DenseMaskRow K v)
    (hM : ∀ sb i, φ (M sb i) = postFirstN4FiniteFrame (n := 2) D hs tp hp row sb i) :
    solveCubicReceivedRows D hs tp row M = postFirstBoundedSelected (n := 2) D hs tp hp row := by
  unfold solveCubicReceivedRows postFirstBoundedSelected
  rw [funext fun sb => funext (hM sb)]

structure CubicReceivedNormResult (F : K[X]) (m v : ℕ)
    [Fact (Irreducible (coverKummerPolynomial F (2+1)))] where
  roots : Vector K m
  finite : (J × J) → (J × J) → DenseMaskRow K v
  u : (J × J) → K[X]
  y : N2KernelIndex (2+1) → K[X]
  next : SplitCoverDivisor F (2+1)
  unit : (CoverFunctionField F (2+1))ˣ

/-- Feed the one matrix returned by the observed branch CRT to the
polynomial solver, then feed its one selected vector to the receiver.
No reference call is executed inside this composition. -/
def runCubicRoundedReceivedN4
    (row : @PostFirstNormRows K instField F 2 d instI instFin instGal D hs (Fin m) tp W) (port : RetainedScalarRootPort K (2+1))
    (f : DenseMaskRow K v) (target : DenseMaskRow K u) (i : F.roots.toFinset)
    (table : Fin m → (J × J) → J → Option K) : Option (CubicReceivedNormResult F m v) :=
  (runRoundedBranchCRT port f target i.val tp table).bind fun crt =>
    (solveCubicReceivedRows D hs tp row crt.2).bind fun selected =>
      (consumePostFirstReceivedStep (n := 2) D hs hq tp row i selected.1).map fun next =>
        ⟨crt.1,crt.2,selected.1,selected.2,next.1,next.2⟩

theorem runCubicRoundedReceivedN4_read
    (row : @PostFirstNormRows K instField F 2 d instI instFin instGal D hs (Fin m) tp W) (port : RetainedScalarRootPort K (2+1))
    (f : DenseMaskRow K v) (target : DenseMaskRow K u) (i : F.roots.toFinset)
    (table : Fin m → (J × J) → J → Option K)
    (out : CubicReceivedNormResult F m v)
    (hCRT : runRoundedBranchCRT port f target i.val tp table = some (out.roots,out.finite))
    (hSolve : solveCubicReceivedRows D hs tp row out.finite = some (out.u,out.y))
    (hNext : consumePostFirstReceivedStep (n := 2) D hs hq tp row i out.u = some (out.next,out.unit)) :
    runCubicRoundedReceivedN4 D hs hq tp row port f target i table = some out := by
  rw [runCubicRoundedReceivedN4,hCRT,Option.bind_some,hSolve,Option.bind_some,hNext,Option.map_some]

end
end PrimeFieldFactorization.RiemannRoch
