module

public import FactorizationAlgebra.RetainedPrimaryPacket
public import FactorizationAlgebra.RetainedScalarInfinityTransfer

/-! The canonical cover at every window of one checked coefficient tower.
The initial mount and later windows share their source, mark and deck root.
No claim about extension of finite divisor support or norm availability
is part of this coefficient/chart construction. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryWindowChart
noncomputable section

open PrimaryReachedOwner (Tower Old Next scalar scalar_base)
open PrimaryFirstWindow (Input)
variable {p n d : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
variable (A : Input p n d K₀)
local notation "Q" => (n+1)

/-- The same data are read at every window; there is no second choice of
coefficient field or deck scalar. -/
def tower (ell : ℕ) : Tower K₀ p n ell :=
  ⟨Fact.out,A.original.odd,A.original.zeta,A.original.primitive,A.omega,A.omega_order⟩

abbrev Coeff (ell : ℕ) := Old (tower A ell)

def source (ell : ℕ) : (Coeff A ell)[X] :=
  A.original.source.map (algebraMap (ZMod p) (Coeff A ell))

def mark (ell : ℕ) : Coeff A ell := algebraMap K₀ (Coeff A ell) A.original.mark

def zeta (ell : ℕ) : Coeff A ell := algebraMap K₀ (Coeff A ell) A.original.zeta

/-- The existing tower's prescribed rank at every window, without
supplying another rank or choosing another field. -/
theorem field_rank (ell : ℕ) :
    Module.finrank (ZMod p) (Coeff A ell) = LevelPairWindow.windowDegree p Q ell :=
  PrimaryBinomialField.window_finrank A.original.base_rank ell A.omega

/-- Each physical cover word is the coefficient image of the one
native input. No reconstruction from a polynomial is performed. -/
def nativeWord {s : ℕ} (ell : ℕ) (f : DenseMaskRow (ZMod p) s) :
    DenseMaskRow (Coeff A ell) s :=
  FinishedFieldHandoff.mapWord (algebraMap (ZMod p) (Coeff A ell)) f

theorem nativeWord_exact {s : ℕ} (ell : ℕ) (f : DenseMaskRow (ZMod p) s)
    (hf : denseCertificatePolynomial f = A.original.source) :
    denseCertificatePolynomial (nativeWord A ell f) = source A ell :=
  (FinishedFieldHandoff.word_polynomial _ f).trans (congrArg (Polynomial.map _) hf)

/-- The literal words agree across the actual scheduler map. This
is equality of all physical slots, not just decoded polynomials. -/
theorem nativeWord_step {s : ℕ} (ell : ℕ) (f : DenseMaskRow (ZMod p) s) :
    FinishedFieldHandoff.mapWord (scalar (tower A ell)) (nativeWord A ell f) =
      nativeWord A (ell+1) f := by
  funext i
  change scalar (tower A ell) (algebraMap (ZMod p) (Coeff A ell) (f i)) =
    algebraMap (ZMod p) (Coeff A (ell+1)) (f i)
  rw [IsScalarTower.algebraMap_apply (ZMod p) K₀ (Coeff A ell),scalar_base]
  rfl

theorem degree (ell : ℕ) : (source A ell).natDegree = Q*d := by
  rw [source,natDegree_map_eq_of_injective (algebraMap (ZMod p) (Coeff A ell)).injective,A.original.degree]

theorem source_base (ell : ℕ) :
    source A ell =
      (A.original.source.map (algebraMap (ZMod p) K₀)).map (algebraMap K₀ (Coeff A ell)) := by
  rw [source,Polynomial.map_map]
  rfl

theorem root (ell : ℕ) : (source A ell).IsRoot (mark A ell) := by
  rw [source_base A ell]
  change ((A.original.source.map (algebraMap (ZMod p) K₀)).map
    (algebraMap K₀ (Coeff A ell))).eval (mark A ell) = 0
  rw [mark,eval_map_apply,A.original.root,map_zero]

theorem separable (ell : ℕ) : (source A ell).Separable := A.original.separable.map

theorem splits (ell : ℕ) : (source A ell).Splits := A.original.splits.map _

theorem zeta_order (ell : ℕ) : IsPrimitiveRoot (zeta A ell) Q :=
  A.original.primitive.map_of_injective (algebraMap K₀ (Coeff A ell)).injective

theorem tame (ell : ℕ) : ((Q : ℕ) : Coeff A ell) ≠ 0 := (zeta_order A ell).neZero'.out

/-- All cover-field obligations come from one original simple root and
the carried deck word, including after a strict change of coefficients. -/
theorem irreducible (ell : ℕ) : Irreducible (coverKummerPolynomial (source A ell) Q) :=
  cover_kummer_irreducible _ Fact.out (mark A ell) (root A ell)
    (stripRootDerivative _ (separable A ell) _ (root A ell))

abbrev coverFact (ell : ℕ) : Fact (Irreducible (coverKummerPolynomial (source A ell) Q)) :=
  ⟨irreducible A ell⟩

abbrev coverFiniteDim (ell : ℕ) : let _ := coverFact A ell
    FiniteDimensional (RatFunc (Coeff A ell)) (CoverFunctionField (source A ell) Q) :=
  let _ := coverFact A ell
  (AdjoinRoot.powerBasis (irreducible A ell).ne_zero).finite

abbrev coverGalois (ell : ℕ) : let _ := coverFact A ell
    IsGalois (RatFunc (Coeff A ell)) (CoverFunctionField (source A ell) Q) :=
  let _ := coverFact A ell
  (coverKummer_galois_degree (source A ell) (Nat.succ_ne_zero n) (irreducible A ell)
    (zeta A ell) (zeta_order A ell)).1

def chart (ell : ℕ) : SplitKummerInfinityData (source A ell) Q d :=
  normalizedKummerInfinityData _ Q d (A.original.monic.map _) (degree A ell)
    (tame A ell) (zeta A ell) (zeta_order A ell)

theorem first_chart : chart A 2 = PrimaryFirstWindow.chart A := rfl

theorem source_step (ell : ℕ) :
    (source A ell).map (scalar (tower A ell)) = source A (ell+1) := by
  rw [source_base A ell,source_base A (ell+1)]
  exact PrimaryCoefficientHandoff.adjacent_base_polynomial
    (p := p) (ell := ell) (Fact.out : Nat.Prime Q).one_lt A.omega
    (A.original.source.map (algebraMap (ZMod p) K₀))

theorem mark_step (ell : ℕ) :
    scalar (tower A ell) (mark A ell) = mark A (ell+1) :=
  scalar_base (tower A ell) A.original.mark

theorem deck_step (ell : ℕ) :
    scalar (tower A ell) (chart A ell).zeta = (chart A (ell+1)).zeta :=
  scalar_base (tower A ell) A.original.zeta

/-- The actual ordered original labels do not change, even when the
coefficient degree increases. -/
theorem labels (ell : ℕ) {m : ℕ} (tp : Fin m → K₀)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j))) :
    source A ell = ∏ j, (X-C (algebraMap K₀ (Coeff A ell) (tp j))) := by
  rw [source_base A ell,hprod,Polynomial.map_prod]
  simp

/-- Use the existing Hensel uniqueness transport with the actual
mapped source polynomial, not a supplied matching of two charts. -/
private theorem hensel_of_map {K E : Type} [Field K] [Field E] (e : K →+* E)
    {F : K[X]} {G : E[X]} {q d : ℕ} (h : F.map e = G)
    (D : SplitKummerInfinityData F q d) (D' : SplitKummerInfinityData G q d) (hq : (q : E) ≠ 0) :
    PowerSeries.map e D.S = D'.S := by
  let _ := e.toAlgebra
  subst G
  exact ScalarInfinityTransfer.hensel_map D D' hq

theorem hensel_step (ell : ℕ) :
    PowerSeries.map (scalar (tower A ell)) (chart A ell).S = (chart A (ell+1)).S :=
  hensel_of_map _ (source_step A ell) _ _ (tame A (ell+1))

theorem sheet_step (ell : ℕ) (j : Fin Q) :
    scalar (tower A ell) ((chart A ell).alpha j) = (chart A (ell+1)).alpha j := by
  rw [(chart A ell).sheet_eq,(chart A (ell+1)).sheet_eq,map_pow,map_inv₀,deck_step]
  rfl

/-- The sealed bank's literal cover, deck, degree and selected mark
are precisely those of the canonical successor chart. This removes
independently supplied mapped polynomial/deck checks from the normal
reached ingress. The next finite geometry is not part of this theorem. -/
theorem sealed_ingress {l s : ℕ} (ell : ℕ)
    (f : DenseMaskRow (Coeff A ell) s) (hf : denseCertificatePolynomial f = source A ell)
    (t : (source A ell).roots.toFinset)
    (widths : (Fin Q × Fin Q) → ℕ)
    (data : MountedOwnerWrap.Received (Coeff A ell) n s l (source A ell) widths (MountedOwnerSeal.shift n d))
    (cell : MountedOwnerSeal.Sealed (Coeff A ell) n s l d (source A ell) widths) :
    let _ := coverFact A ell
    let _ := coverFiniteDim A ell
    let _ := coverGalois A ell
    ∀ (U W : SplitCoverDivisor (source A ell) Q) (a : (CoverFunctionField (source A ell) Q)ˣ),
      MountedOwnerSeal.BankExact (chart A ell) (separable A ell) (tame A ell) f t U W a widths data cell →
      denseCertificatePolynomial (FinishedFieldHandoff.mapWord (scalar (tower A ell)) cell.2.cover) =
        source A (ell+1) ∧
      scalar (tower A ell) cell.2.zeta = (chart A (ell+1)).zeta ∧
      cell.2.d = d ∧
      scalar (tower A ell) cell.2.selected = scalar (tower A ell) t.val := by
  let _ := coverFact A ell
  let _ := coverFiniteDim A ell
  let _ := coverGalois A ell
  dsimp only
  intro U W a hBank
  obtain ⟨_,hCover,hZ,hd,hSel,_,_,_,_,_,_⟩ := hBank
  refine ⟨?_,?_,hd,congrArg (scalar (tower A ell)) hSel⟩
  · rw [FinishedFieldHandoff.word_polynomial,hCover,hf,source_step]
  · rw [hZ,deck_step]

end
end PrimeFieldFactorization.RiemannRoch.PrimaryWindowChart
