module

public import FactorizationAlgebra.RetainedFirstMarkDenseN4Wrap
public import FactorizationAlgebra.RetainedDenseN4WrapIssued
public import FactorizationAlgebra.RetainedFirstMarkPositiveF7

/-! The original positive F7 first-mark return and an independent
small computed twisted wrap. The first is a symbolic same-issuance
certificate, not an interpreter run of the bounded reference solve. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseN4WrapF7
open FirstMarkPositiveF7 DenseN4Wrap

local instance denseN4WrapF7Prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance denseN4WrapF7Irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance denseN4WrapF7Finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance denseN4WrapF7Galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1

local notation "Ix" => Fin (2+1)
local notation "φ" => denseCertificatePolynomial

def fRows : Fin 4 → k := ![0,6,0,1]

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

noncomputable def column (i : Ix × Ix) : DenseMarkedBranchColumn k (2+1) :=
  firstFraction (by decide : 1 < 2+1) fRows 1 D.zeta 0 i.1 i.2

noncomputable def width : Ix × Ix → ℕ :=
  fun i => firstMarkInfinityWidth (n := 2) 1 i.1 i.2

noncomputable def cols : Ix × Ix → Lf :=
  fun i => firstMarkInfinityReducedValue (n := 2) D 0 i.1 i.2

noncomputable def finiteFrame (u : FirstMarkRootedN4Result k Lf 2 3)
    (hu : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some u.roots) :
    (Fin 3 × Fin 3) → Ix × Ix → k[X] :=
  let source := firstMarkSourceOfReturnedTable (n := 2) hsep 0 ht port tp F_prod u.roots hu
  branchSourceCRTFrame tp source hp hsep D.zeta D.zeta_pow_eq_one (normCommonPackedCols Prod.fst cols)

noncomputable def leadingFrame : ((Ix × Ix) → k) →ₗ[k] Matrix Ix Ix k :=
  (normBoundaryChange (fun _ : Ix => 1)).comp
    (normGaugeFiniteLeadingFrame D E (firstMarkN4Target (F := F) (0 : k)) Prod.fst cols width)

noncomputable def firstDenseF7 (u : FirstMarkRootedN4Result k Lf 2 3)
    (hu : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some u.roots) : Option (Fraction k (2+1)) :=
  (run (F := F) width (finiteFrame u hu) (n2KernelCols D.zeta) leadingFrame
    fRows D.zeta (firstMarkNormTargetRow fRows 0) Prod.fst column).map Prod.snd

set_option maxHeartbeats 1150000 in
/-- The selected word from the actual original [1,3,2] first edge
gives a fresh represented fraction, not a fresh N4 unit. Its
cross-multiplication is against that exact old issued unit. -/
theorem actual_first_wrap :
    ∃ (out : FirstMarkRootedN4Result k Lf 2 3)
      (hroot : runFirstMarkRootTable port (F.derivative.eval 0) 0 tp = some out.roots)
      (a : Fraction k (2+1)),
      runFirstMarkRootedN4 (n := 2) D hsep 0 ht port tp F_prod hp = some out ∧ out.roots = #v[1,3,2] ∧
      firstDenseF7 out hroot = some a ∧ read (F := F) a.den ≠ 0 ∧
      read (F := F) a.num = (out.unit : Lf) * read (F := F) a.den := by
  obtain ⟨out,hroot,_,hr,hroots,_,hN4,_,_,_,_,_,_⟩ := composed_success
  let G := firstMarkNormTargetRow fRows 0
  let Δ := (X - C (0 : k)) * F
  have hd : Δ ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) D.monic.ne_zero
  have hD (i : Ix × Ix) : φ (column i).den = Δ := by
    change φ (firstCentralDen fRows 0) = _
    rw [firstCentralDen_exact,fRows_exact]
  have hC : cols = fun i => denseMarkedBranchValue (F := F) (column i) :=
    funext fun i => (firstFraction_read D hsep h3 (by decide) fRows fRows_exact 0 i.1 i.2).symm
  have hG : algebraMap k[X] Kb (φ G) = firstMarkN4Target (F := F) (0 : k) :=
    firstMarkN4Target_dense (0 : k) fRows fRows_exact
  have hOld : solveBoundedNormN4Power D width (finiteFrame out hroot) (n2KernelCols D.zeta) leadingFrame
      (algebraMap k[X] Kb (φ G)) (normCommonPackedCols Prod.fst
        (fun i => denseMarkedBranchValue (F := F) (column i))) = some out.unit := by
    rw [hG,← hC]
    exact hN4
  obtain ⟨x,a,_,ha,hn,he⟩ := run_exact D hsep h3 width (finiteFrame out hroot) (n2KernelCols D.zeta)
    leadingFrame fRows fRows_exact G Prod.fst column Δ hd hD out.unit hOld
  refine ⟨out,hroot,a,hr,hroots,?_,hn,he⟩
  rw [firstDenseF7,ha]
  rfl

/-- An unrelated small numeric control. For Q=2, Y²=X, deck sends Y
to −Y, G=X+1 and coefficients (1+Y,Y), the power's wrap denominator
is 1−X²+2Y and the wrapped numerator is −2(1+X)Y. -/
def tinyInput (i : Fin 2) : Block k 2 :=
  ⟨1,fun j _ => if i = 0 ∨ j = 1 then 1 else 0⟩

def tinyOutput : List (List k) × List (List k) :=
  let v := wrap (![0,1] : Fin 2 → k) (-1) (![1,1] : Fin 2 → k) tinyInput
  let probe := fun a : Block k 2 => List.ofFn fun j : Fin 2 =>
    List.ofFn fun k : Fin 4 => denseCertificateRead (a.rows j) k.val
  (probe v.num,probe v.den)

set_option maxHeartbeats 1800000 in
theorem tiny_wrap :
    tinyOutput = ([[0,0,0,0],[5,5,0,0]],[[1,0,6,0],[2,0,0,0]]) := by
  decide +kernel

end PrimeFieldFactorization.RiemannRoch.DenseN4WrapF7
