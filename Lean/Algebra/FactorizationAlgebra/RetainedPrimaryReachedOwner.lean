module

public import FactorizationAlgebra.RetainedPrimaryCoefficientHandoff
public import FactorizationAlgebra.RetainedMountedOwnerSeal

/-! Advance one actual finished owner across the next literal binomial
window. The mapped effective-ideal support and off-mark orbit divisor
are hypotheses, not fabricated by the coefficient map. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedOwner
noncomputable section

open PrimaryCoefficientHandoff
open FinishedFieldHandoff (Finished mapState mapWord)

structure Tower (K : Type) [Field K] [Finite K] (p n ell : ℕ) where
  prime : (n+1).Prime
  odd : Odd (n+1)
  zeta : K
  primitive : IsPrimitiveRoot zeta (n+1)
  omega : K
  full : IsPrimitiveRoot omega ((n+1) ^ (Nat.card K - 1).factorization (n+1))

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ}
variable (T : Tower K₀ p n ell)
local notation "Q" => (n+1)

abbrev Old := Window p Q ell T.omega
abbrev Next := Window p Q (ell+1) T.omega

instance oldField : Field (Old T) :=
  windowField T.prime (fun h => (by decide : ¬ Odd 2) (h ▸ T.odd))
    (PrimaryBinomialField.exponent_pos T.prime T.primitive) T.full

instance nextField : Field (Next T) :=
  windowField T.prime (fun h => (by decide : ¬ Odd 2) (h ▸ T.odd))
    (PrimaryBinomialField.exponent_pos T.prime T.primitive) T.full

local instance primaryReachedOldDecEq : DecidableEq (Old T) := Classical.decEq _
local instance primaryReachedNextDecEq : DecidableEq (Next T) := Classical.decEq _

def scalar : Old T →+* Next T := (adjacent T.prime.one_lt T.omega).toRingHom

theorem scalar_base (x : K₀) : scalar T (algebraMap K₀ (Old T) x) = algebraMap K₀ (Next T) x :=
  adjacent_scalar T.prime.one_lt T.omega x

variable {u s : ℕ}

local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

/-- Only the actual previously finished bank is consumed. In particular
this call neither reruns the old seal nor asks for a root in the new field. -/
def run (b : Finished (Old T) Q u s) :=
  FinishedFieldHandoff.advance (scalar T) T.prime.one_lt b

theorem rows_stride (b : Finished (Old T) Q u s) (i j : J) (k : Fin u)
    (he : depth p Q (ell+1) = depth p Q ell + 1) (l : Fin (Q ^ depth p Q (ell+1))) :
    (basis T.prime.pos (depth p Q (ell+1)) T.omega).equivFun
      (DenseRefreshPivot.rows (mapState (scalar T) b.seed) i j k) l =
    expandStride T.prime.pos ((basis T.prime.pos (depth p Q ell) T.omega).equivFun
      (DenseRefreshPivot.rows b.seed i j k)) (Fin.cast (congrArg (Q ^ ·) he) l) := by
  rw [FinishedFieldHandoff.rows_map, FinishedFieldHandoff.mapWord]
  exact adjacent_extension_coordinates T.prime.one_lt T.omega he _ l

theorem rows_plateau (b : Finished (Old T) Q u s) (i j : J) (k : Fin u)
    (he : depth p Q (ell+1) = depth p Q ell) :
    DenseRefreshPivot.rows (mapState (scalar T) b.seed) i j k =
      cast (congrArg (fun z => PrimaryBinomialField.At Q z T.omega) he.symm)
        (DenseRefreshPivot.rows b.seed i j k) := by
  rw [FinishedFieldHandoff.rows_map, FinishedFieldHandoff.mapWord]
  exact adjacent_plateau T.prime.one_lt T.omega he _

/-- A refused next build or refused reached Hasse read stays a refusal;
it is not a split or a returned bank. -/
theorem refused (b : Finished (Old T) Q u s)
    (h : match DenseOrbitAllGrades.build T.prime.one_lt (mapWord (scalar T) b.cover)
        (scalar T b.zeta) b.d (scalar T b.selected) b.inf (mapState (scalar T) b.seed) with
      | none => True
      | some o => readRoundedHasseTarget (mapWord (scalar T) b.cover) o.ready.g o.ready.selected b.r = none) :
    run T b = none := by
  unfold run FinishedFieldHandoff.advance
  dsimp only
  split at h
  · rename_i he
    rw [he]
    rfl
  · rename_i he
    rw [he]
    simp [h]

variable {P : (Old T)[X]} {F : (Next T)[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial P (n+1)))]
variable [FiniteDimensional (RatFunc (Old T)) (CoverFunctionField P (n+1))]
variable [IsGalois (RatFunc (Old T)) (CoverFunctionField P (n+1))]
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D₀ : SplitKummerInfinityData P (n+1) d) (hs₀ : P.Separable)
variable (hq₀ : ((n+1 : ℕ) : Old T) ≠ 0)
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)

local notation "L₀" => CoverFunctionField P Q
local notation "L" => CoverFunctionField F Q
local notation "V₀" => SplitCoverDivisor P Q
local notation "V" => SplitCoverDivisor F Q
local notation "B" => CoverAffineIntegral F Q
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "Dvp" => coverPrincipalFinsupp D

theorem orbit_word_nonzero (b : Finished (Old T) Q u s)
    (j : (Old T)[X]) (hj : j.eval b.selected ≠ 0) :
    ((j*(X-C b.selected)^b.r).map (scalar T)) ≠ 0 := by
  apply (Polynomial.map_ne_zero_iff (scalar T).injective).mpr
  exact mul_ne_zero (fun h => hj (by rw [h,eval_zero])) (pow_ne_zero _ (X_sub_C_ne_zero _))

/-- The extra semantic receipt concerns the mapped bank and supplied
next divisor. This is the actual remaining transport/provenance
premise, rather than a second basis or a claimed next solver answer. -/
structure NextGeometry (b : Finished (Old T) Q u s) (W : V) (j : (Old T)[X]) : Prop where
  effective : ∀ a : HeightOneSpectrum B, 0 ≤ W (.inl a)
  degree_zero : splitCoverDivisorDegree W = 0
  sheets : ∀ i : J, W (.inr i) = b.inf
  span : Submodule.span ((Next T)[X]) (Set.range fun i =>
      dec (DenseRefreshPivot.rows (mapState (scalar T) b.seed) i)) =
    (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars ((Next T)[X])
  offmark : j.eval b.selected ≠ 0
  orbit : postNormPrefix D W Q = Dvp (Units.mk0
    (coverPolynomial F Q ((j*(X-C b.selected)^b.r).map (scalar T)))
      (basePolynomial_map_ne_zero (orbit_word_nonzero T b j offmark)))

/-- Continue from the literal cell of the actual seal. The returned
orbit bank, order, original label and normalized nonmonic target
are those of one next-field build on the mapped physical rows. -/
theorem from_sealed {l m : ℕ} (f : DenseMaskRow (Old T) s) (hf : φ f = P)
    (origin : K₀[X]) (hOld : origin.map (algebraMap K₀ (Old T)) = P)
    (hNext : origin.map (algebraMap K₀ (Next T)) = F)
    (hζ₀ : D₀.zeta = algebraMap K₀ (Old T) T.zeta)
    (hζ : D.zeta = algebraMap K₀ (Next T) T.zeta)
    (tp : Fin m → K₀) (hprod : origin = ∏ j, (X-C (tp j))) (i : Fin m)
    (t : P.roots.toFinset) (ht : t.val = algebraMap K₀ (Old T) (tp i))
    (U W₀ : V₀) (a : L₀ˣ) (widths : (J × J) → ℕ)
    (data : MountedOwnerWrap.Received (Old T) n s l P widths (MountedOwnerSeal.shift n d))
    (cell : MountedOwnerSeal.Sealed (Old T) n s l d P widths)
    (hCell : MountedOwnerSeal.sealOwner P f D₀.zeta d t.val widths data = some cell)
    (hBank : MountedOwnerSeal.BankExact D₀ hs₀ hq₀ f t U W₀ a widths data cell)
    (W : V) (j : (Old T)[X]) (hGeom : NextGeometry T D hs hq cell.2 W j) :
    ∃ out target, MountedOwnerSeal.sealOwner P f D₀.zeta d t.val widths data = some cell ∧
      run T cell.2 = some (out,cell.2.r,target) ∧
      out.ready.seed = mapState (scalar T) cell.2.seed ∧
      out.ready.selected = algebraMap K₀ (Next T) (tp i) ∧
      out.ready.inf = cell.2.inf ∧ out.stages = n ∧
      F = ∏ k, (X-C (algebraMap K₀ (Next T) (tp k))) ∧
      DenseReducedGrades.Semantics D hs W out.rows ∧
      (∀ a b, φ (out.rows a b).1.den = C ((Q : ℕ) : Next T)*(F*φ out.ready.g)) ∧
      φ out.ready.g = normalize ((j*(X-C cell.2.selected)^cell.2.r).map (scalar T)) ∧
      φ target = (C (P.derivative.eval t.val ^ cell.2.r / j.eval t.val) *
        j * (X-C t.val)^cell.2.r).map (scalar T) := by
  obtain ⟨_,hCover,hZ,hd,hSel,_,_,_,_,hPiv,_⟩ := hBank
  have hF : (φ cell.2.cover).map (scalar T) = F := by
    rw [hCover,hf,← hOld,← hNext]
    exact adjacent_base_polynomial T.prime.one_lt T.omega origin
  have hDeck : scalar T cell.2.zeta = D.zeta := by
    rw [hZ,hζ₀,hζ,scalar_base]
  have hRoots : F = ∏ k, (X-C (algebraMap K₀ (Next T) (tp k))) := by
    rw [← hNext,hprod,Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro k hk
    simp
  have hsp : F.Splits := hRoots ▸ Splits.prod (fun _ _ => Splits.X_sub_C _)
  have hpiv (i : J) : ShiftPivot (fun j : J => j.val * cell.2.d) (DensePivotIdeal.bankColumn cell.2.seed i) i := by
    rw [hd]
    exact hPiv i
  obtain ⟨out,target,hRun,hSeed,hMark,hInf,hSteps,hSem,hDen,hG,hTarget⟩ :=
    FinishedFieldHandoff.advance_exact D hs hq (scalar T) T.prime.one_lt cell.2 hd hF hDeck hsp
      hpiv W hGeom.effective hGeom.degree_zero hGeom.sheets hGeom.span j hGeom.offmark
      (orbit_word_nonzero T cell.2 j hGeom.offmark) hGeom.orbit
  refine ⟨out,target,hCell,hRun,hSeed,?_,hInf,hSteps,hRoots,hSem,hDen,hG,?_⟩
  · rw [hMark,hSel,ht,scalar_base]
  · rwa [hCover,hf,hSel] at hTarget

end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedOwner
