module

public import FactorizationAlgebra.RetainedDenseN4CentralRefresh
public import FactorizationAlgebra.RetainedDenseN4WrapF7

/-! The exact original F7 first issued wrap gives the new central
words without another solve. Independently, the tiny twisted
arithmetic fixture exercises a genuinely nonconstant central norm. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseN4CentralF7

open FirstMarkPositiveF7 DenseN4Central
open DenseN4WrapF7 (fRows firstDenseF7 tinyInput)
open DenseN4Wrap (Block Fraction)

local instance denseN4CentralF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance denseN4CentralF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance denseN4CentralF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance denseN4CentralF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "φ" => denseCertificatePolynomial
local notation "read" => DenseN4Wrap.read (F := F)

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

noncomputable def firstCentralF7 (u : FirstMarkRootedN4Result k Lf 2 3)
    (hu : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some u.roots) :
    Option (DenseMarkedBranchColumn k (2+1)) :=
  (firstDenseF7 u hu).map (clear fRows D.zeta)

/-- The actual [1,3,2] first solve supplies both affine words.
The same noncanonical transformed fraction reaches the very same h.
This is not a prepared run of the later refresh kernel. -/
theorem actual_first_central :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (hroot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots)
      (a : Fraction k (2+1)) (c : DenseMarkedBranchColumn k (2+1)),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧ out.roots = #v[1,3,2] ∧
      firstDenseF7 out hroot = some a ∧ firstCentralF7 out hroot = some c ∧
      algebraMap k[X] Kb (φ c.den) = Algebra.norm Kb (read a.den) ∧ φ c.den ≠ 0 ∧
      denseMarkedBranchValue (F := F) c = (out.unit : Lf) := by
  obtain ⟨out,hroot,a,hr,hroots,ha,hNZ,hCross⟩ := DenseN4WrapF7.actual_first_wrap
  obtain ⟨_,_,hDen,hNE,_,_,hValue⟩ := clear_exact D hsep h3 fRows fRows_exact a out.unit hNZ hCross
  exact ⟨out,hroot,a,clear fRows D.zeta a,hr,hroots,ha,
    by rw [firstCentralF7,ha]; rfl,hDen,hNE,hValue⟩

/-- On the width-small q=2 arithmetic control, use F=X and the
nontrivial deck Y↦−Y. The old affine denominator was 1−X²+2Y. -/
def tinyCentral : ℕ × ℕ × List (List k) × List k × Bool :=
  let f : Fin 2 → k := ![0,1]
  let a := DenseN4Wrap.wrap f (-1) (![1,1] : Fin 2 → k) tinyInput
  let c := clear f (-1) a
  (c.nWidth,c.dWidth,
    List.ofFn fun i : Fin 2 => List.ofFn fun j : Fin 6 => denseCertificateRead (c.num i) j.val,
    List.ofFn fun j : Fin 6 => denseCertificateRead c.den j.val,
    decide (∀ j, denominatorProduct f (-1) a.den 1 j = 0))

set_option maxHeartbeats 2600000 in
theorem tiny_central :
    tinyCentral = (17,17,[[0,4,4,0,0,0],[5,5,2,2,0,0]],[1,3,5,0,1,0],true) := by
  decide +kernel

end PrimeFieldFactorization.RiemannRoch.DenseN4CentralF7
