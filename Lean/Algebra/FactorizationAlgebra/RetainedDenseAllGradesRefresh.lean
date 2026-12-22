module

public import FactorizationAlgebra.RetainedDenseOrbitRefreshDen
public import FactorizationAlgebra.RetainedDenseRefreshParametric
public import FactorizationAlgebra.RetainedDenseN4CentralRefresh
public import FactorizationAlgebra.RetainedDenseN4WrapIssued

/-! The captured one-pass grade bank feeds the unchanged finite
refresh and ordered pre-bank. Its literal q F g comes from mounting,
while the same issued affine wrap has the same nonzero quotient
after centralization. The original grade builder is not called. -/

@[expose] public section

open scoped Polynomial Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseN4Central
open DenseN4Wrap (Block Fraction)

variable {K : Type} [Field K] [DecidableEq K] {n s u l : ℕ}
local notation "Ix" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

/-- Only the actual captured rows, scalar word, and affine wrap enter.
The preceding orbit is not started or replayed here. -/
def runCapturedPre (hn : 1 < n+1) (f : Fin s → K) (ζ : K)
    (out : DenseOrbitAllGrades.Output K (n+1) u l) (a : Fraction K (n+1)) (shift : Ix → ℕ) :
    Option ((k : DenseRefreshKernel.Output K n (refreshWidth n s l a.den.width)) ×
      DensePivotRun.State K (n+1) (DenseRefreshPivot.width k shift) × ℕ) :=
  (runRefresh hn f out.ready.g ζ a out.rows).bind fun k =>
    match DenseRefreshPivot.run k shift with
    | .done bank spare => some ⟨k,bank,spare⟩
    | _ => none

/-- Cyclic grade is the first component; physical bank slot is the
second. Both fields are read from the same captured entries. -/
def capturedColumn (out : DenseOrbitAllGrades.Output K (n+1) u l) (i : Ix × Ix) :
    DenseMarkedBranchColumn K (n+1) := (out.rows i.2 i.1).1

def capturedWidth (out : DenseOrbitAllGrades.Output K (n+1) u l) (i : Ix × Ix) : ℕ :=
  (out.rows i.2 i.1).2

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "P" => HeightOneSpectrum B
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "read" => DenseN4Wrap.read (F := F)
local notation "divisor" => coverPrincipalFinsupp D

set_option maxHeartbeats 2600000 in
/-- Centralization changes no unit and leaves the denominator of the
already mounted grade columns alone. The older grade production is
unneeded for the exact kernel span. -/
theorem runRefresh_exact_of_den (hn : 1 < n+1) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0) (t : F.roots.toFinset)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W (n+1) = divisor
      (Units.mk0 (coverPolynomial F (n+1) (φ g)) (basePolynomial_map_ne_zero hg)))
    (rows : Ix → Ix → DenseReducedGrades.Entry K (n+1))
    (hden : ∀ i b : Ix, φ (rows i b).1.den = C (((n+1 : ℕ) : K)) * (F * φ g))
    (hRows : DenseReducedGrades.Semantics D hs W rows)
    (a : Fraction K (n+1)) (h : Lˣ) (hb : read a.den ≠ 0)
    (he : read a.num = (h : L) * read a.den) :
    ∃ k, runRefresh hn f g D.zeta a rows = some k ∧
      Submodule.span A (Set.range fun i : k.Generator => dec (k.words i)) =
        (effectiveAffineIdeal
          (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor h)))).restrictScalars A := by
  let p := clear f D.zeta a
  obtain ⟨_,_,_,_,hDen,hCross,_⟩ := clear_exact D hs hq f hf a h hb he
  let o : DenseN4Refresh.Output B L V :=
    ⟨dec p.num,dec (scalarRows p.den),h,
      postNormLift D hq (splitInfinity_primitive D) hs t.val
        ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) W h⟩
  obtain ⟨k,hk⟩ := DenseRefreshKernel.run_total hn f g D.zeta p.num (scalarRows p.den) rows
  refine ⟨k,hk,?_⟩
  exact DenseRefreshKernel.returned_words_span_of_den D hs hq hn f hf g hg I W hI hW hsplit hgDiv
    rows hden hRows p.num (scalarRows p.den) o rfl rfl hDen hCross k hk

set_option maxHeartbeats 2200000 in
/-- A literal returned one-pass restart is enough to dispatch the
new rows. The reached geometry, issued wrap, and original mark are
retained. Only the pre-padding finite slots are asserted. -/
theorem runCapturedPre_exact (hn : 1 < n+1) (f : Fin s → K) (hf : φ f = F)
    (t : F.roots.toFinset) (pre : DensePivotRun.State K (n+1) u) (out)
    (hOut : DenseOrbitAllGrades.restart hn f D.zeta d t.val pre = some out)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hg : φ out.ready.g ≠ 0)
    (hgDiv : postNormPrefix D W (n+1) = divisor
      (Units.mk0 (coverPolynomial F (n+1) (φ out.ready.g)) (basePolynomial_map_ne_zero hg)))
    (hRows : DenseReducedGrades.Semantics D hs W out.rows)
    (a : Fraction K (n+1)) (h : Lˣ) (hb : read a.den ≠ 0)
    (he : read a.num = (h : L) * read a.den) (shift : Ix → ℕ) :
    ∃ k bank credit, runCapturedPre hn f D.zeta out a shift = some ⟨k,bank,credit⟩ ∧
      runRefresh hn f out.ready.g D.zeta a out.rows = some k ∧
      DenseRefreshPivot.run k shift = .done bank credit ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn bank j) j) ∧
      Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) =
        (effectiveAffineIdeal
          (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor h)))).restrictScalars A := by
  have hDen (i b : Ix) :
      φ (out.rows i b).1.den = C (((n+1 : ℕ) : K)) * (F * φ out.ready.g) := by
    rw [DenseOrbitAllGrades.restart_den hn f D.zeta d t.val pre out hOut i b,hf]
  obtain ⟨k,hk,hKSpan⟩ := runRefresh_exact_of_den D hs hq hn f hf out.ready.g hg t
    I W hI hW hsplit hgDiv out.rows hDen hRows a h hb he
  obtain ⟨bank,cr,hr,_,_,hp,hspan,_,_⟩ := DenseRefreshPivot.ordered_exact D hs hq k shift _
    (effectiveAffineIdeal_ne_bot _) hKSpan
  exact ⟨k,bank,cr,by rw [runCapturedPre,hk,Option.bind_some,hr],hk,hr,hp,hspan⟩

section ReceivedWord

variable {R JV : Type} [Fintype R] [Fintype JV] [DecidableEq JV] {v : ℕ}

/-- On the supplied checked finite and boundary frames, do one N4
selection, keep the exact returned word and affine wrap, and run the
old finite kernel and ordered reduction on the captured grade bank. -/
def runCapturedWithN4 (hn : 1 < n+1) (f : Fin s → K) (ζ : K) (target : Fin v → K)
    (out : DenseOrbitAllGrades.Output K (n+1) u l) (shift : Ix → ℕ)
    (crt : R → Ix × Ix → A) (twist : R → JV → K)
    (frame : ((Ix × Ix) → K) →ₗ[K] Matrix Ix Ix K) :
    Option ((src : DenseN4Wrap.Word JV (capturedWidth out) F × Fraction K (n+1)) ×
      (k : DenseRefreshKernel.Output K n (refreshWidth n s l src.2.den.width)) ×
      DensePivotRun.State K (n+1) (DenseRefreshPivot.width k shift) × ℕ) :=
  (DenseN4Wrap.run (F := F) (capturedWidth out) crt twist frame f ζ target Prod.fst
    (capturedColumn out)).bind fun src =>
    (runCapturedPre hn f ζ out src.2 shift).map fun tail => ⟨src,tail⟩

set_option maxHeartbeats 2600000 in
/-- The selected word, still in its original packed slots, erases to
the same old bounded multipliers. With their actually returned unit,
the captured columns and their literal q F g give that unit's exact
pre-padding bank. This does not certify the supplied solver frames. -/
theorem runCapturedWithN4_exact (hn : 1 < n+1) (f : Fin s → K) (hf : φ f = F)
    (t : F.roots.toFinset) (pre : DensePivotRun.State K (n+1) u) (out)
    (hOut : DenseOrbitAllGrades.restart hn f D.zeta d t.val pre = some out)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hg : φ out.ready.g ≠ 0)
    (hgDiv : postNormPrefix D W (n+1) = divisor
      (Units.mk0 (coverPolynomial F (n+1) (φ out.ready.g)) (basePolynomial_map_ne_zero hg)))
    (hRows : DenseReducedGrades.Semantics D hs W out.rows)
    (shift : Ix → ℕ) (target : Fin v → K) (crt : R → Ix × Ix → A)
    (twist : R → JV → K) (frame : ((Ix × Ix) → K) →ₗ[K] Matrix Ix Ix K)
    (h : Lˣ)
    (hIssued : solveBoundedNormN4Power D (capturedWidth out) crt twist frame
      (algebraMap A (RatFunc K) (φ target)) (normCommonPackedCols Prod.fst
        (fun i => denseMarkedBranchValue (F := F) (capturedColumn out i))) = some h) :
    ∃ x a k bank spare,
      runCapturedWithN4 (F := F) hn f D.zeta target out shift crt twist frame =
        some ⟨(x,a),k,bank,spare⟩ ∧
      solveBoundedNormRelation (capturedWidth out) F crt twist (normLeadingEntries frame)
        normLeadingTarget = some (boundedNormT (capturedWidth out) F x,boundedNormY (capturedWidth out) F x) ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn bank j) j) ∧
      Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) =
        (effectiveAffineIdeal
          (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor h)))).restrictScalars A := by
  let den := C (((n+1 : ℕ) : K)) * (F * φ out.ready.g)
  have hnDen : den ≠ 0 := mul_ne_zero ((_root_.map_ne_zero C).mpr hq) (mul_ne_zero D.monic.ne_zero hg)
  have hDen (i : Ix × Ix) : φ (capturedColumn out i).den = den := by
    change φ (out.rows i.2 i.1).1.den = den
    rw [DenseOrbitAllGrades.restart_den hn f D.zeta d t.val pre out hOut i.2 i.1,hf]
  obtain ⟨x,a,hx,ha,hb,he⟩ := DenseN4Wrap.run_exact D hs hq (capturedWidth out) crt twist frame
    f hf target Prod.fst (capturedColumn out) den hnDen hDen h hIssued
  have hp := DenseN4Wrap.selectedWord_projection (F := F) (capturedWidth out) crt twist frame
  rw [hx,Option.map_some] at hp
  obtain ⟨k,bank,cr,hRun,_,_,hpiv,hSpan⟩ := runCapturedPre_exact D hs hq hn f hf t pre out hOut
    I W hI hW hsplit hg hgDiv hRows a h hb he shift
  refine ⟨x,a,k,bank,cr,?_,hp.symm,hpiv,hSpan⟩
  rw [runCapturedWithN4,ha,Option.bind_some,hRun,Option.map_some]

end ReceivedWord

end
end PrimeFieldFactorization.RiemannRoch.DenseN4Central
