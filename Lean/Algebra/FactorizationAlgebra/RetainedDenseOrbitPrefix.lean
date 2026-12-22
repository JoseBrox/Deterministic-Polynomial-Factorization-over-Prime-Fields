module

public import FactorizationAlgebra.RetainedDenseOrbitStage
public import FactorizationAlgebra.RetainedComplementaryPrefixIdeal

/-! Repeat the literal dense orbit stage on one fixed input packet.
The result keeps the live ordered coefficient bank; no proof-side
choice of a replacement ideal basis is a runtime input. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitPrefix

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d s u : ℕ}

/-- Width at J_(k+1), with the original I columns of width u. -/
abbrev width (u s maxShift : ℕ) : ℕ → ℕ
  | 0 => u
  | k+1 => u+(width u s maxShift k+s)+maxShift

theorem width_exact (u s maxShift k : ℕ) :
    width u s maxShift k = u+k*(u+s+maxShift) := by
  induction k with
  | zero => simp [width]
  | succ k ih =>
    change u+(width u s maxShift k+s)+maxShift = u+(k+1)*(u+s+maxShift)
    rw [ih,Nat.succ_mul]
    omega

def seed (a : Fin q → DensePivotCancel.Rows K q u) : DensePivotRun.State K q u :=
  ⟨0,DensePivotRun.pack (fun _ _ => 0),Vector.ofFn fun i : Fin q => DensePivotRun.pack (a i)⟩

omit [DecidableEq K] in
theorem seed_bankColumn (a : Fin q → DensePivotCancel.Rows K q u) (i : Fin q) :
    DensePivotIdeal.bankColumn (seed a) i = DensePivotCancel.reveal (a i) := by
  unfold DensePivotIdeal.bankColumn StreamingPivotBank.output DensePivotRun.reveal DensePivotCancel.readState
  change DensePivotCancel.reveal (DensePivotRun.unpack (Vector.ofFn (fun j => DensePivotRun.pack (a j)))[i.val]) = _
  rw [Vector.getElem_ofFn,DensePivotRun.unpack_pack]

inductive Failure (q : ℕ) where
  | guard (stage : ℕ) (pivot : Fin q)
  | fuel (stage : ℕ)

inductive Result (K : Type) (q n : ℕ) where
  | done (t : DensePivotRun.State K q n) (lastCredit : Option ℕ)
  | halted (failure : Failure q)

/-- Request J_(k+1). The seed has no reduction budget. Later stages
use the unchanged dense runner's own computed fuel for that width.
If a stage fails, report its true stage and status, not a basis. -/
def run (f : Fin s → K) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (w : Fin q → ℕ) (maxShift : ℕ) :
    (k : ℕ) → Result K q (width u s maxShift k)
  | 0 => .done (seed a) none
  | k+1 =>
      match run f ζ a w maxShift k with
      | .halted h => .halted h
      | .done t _ =>
        match DenseOrbitStage.run f ζ a t w maxShift with
        | .done t' spare => .done t' (some spare)
        | .guard _ p => .halted (.guard (k+2) p)
        | .fuel _ => .halted (.fuel (k+2))

theorem halted_stays (f : Fin s → K) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (w : Fin q → ℕ) (maxShift k : ℕ) (h : Failure q)
    (hr : run f ζ a w maxShift k = .halted h) :
    run f ζ a w maxShift (k+1) = .halted h := by rw [run,hr]

noncomputable section

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)

local notation "A" => K[X]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A (RatFunc K) L B σ

local instance instPrefixDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

/-- Mathematical interpretation of a terminal bank, at any width. -/
def bankSpan {n : ℕ} (t : DensePivotRun.State K q n) : Submodule A B :=
  Submodule.span A (Set.range fun j => (β).equivFun.symm (DensePivotIdeal.bankColumn t j))

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem first_ideal (I : Ideal B) : carriedNormPrefixIdeal D I 1 = I := by
  change I * retainedDeckIdeal D ⊤ = I
  have E : retainedDeckIdeal D (⊤ : Ideal B) = ⊤ := by
    unfold retainedDeckIdeal
    exact Ideal.map_top _
  rw [E,Ideal.mul_top]

omit [FiniteDimensional (RatFunc K) L] in
private theorem stage_of_span (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (a : Fin q → DensePivotCancel.Rows K q u) {n : ℕ} (t : DensePivotRun.State K q n)
    (w : Fin q → ℕ) (maxShift : ℕ) (hw : ∀ i, w i ≤ maxShift)
    (I J : Ideal B) (hn : I * retainedDeckIdeal D J ≠ ⊥)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (hb : bankSpan D hs hq t = J.restrictScalars A) :
    ∃ t' f', DenseOrbitStage.run f D.zeta a t w maxShift = .done t' f' ∧
      (∀ j, ShiftPivot w (DensePivotIdeal.bankColumn t' j) j) ∧
      ∃ c : Module.Basis (Fin q) A ↥(affineIdealModule (I * retainedDeckIdeal D J)),
        ∀ j, (c j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t' j) := by
  have HD := signedOuter_deckColumns_span D J
    (fun j => (β).equivFun.symm (DensePivotIdeal.bankColumn t j)) hb
  obtain ⟨t',f',h',_,hs',c,hc⟩ :=
    DensePivotIdeal.product_bank_basis D.zeta (splitInfinity_primitive D) hq hs.squarefree
      I (retainedDeckIdeal D J) hn _ _ ha HD _ w
      (DenseOrbitStage.word_value D hs hq f hf a t maxShift) (by
        intro col hc
        obtain ⟨i,j,rfl⟩ := (DensePivotIdeal.mem_columnsProduct _ _).mp hc
        exact DenseOrbitStage.words_key f D.zeta a t w maxShift hw i j)
  exact ⟨t',f',h',hs',c,hc⟩

/-- Every requested finite stage on an authenticated effective ideal
returns the same literal dense bank and its honest affine ideal span.
For actual reduced stages the retained physical order is a basis order. -/
theorem run_exact (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (a : Fin q → DensePivotCancel.Rows K q u) (w : Fin q → ℕ)
    (maxShift : ℕ) (hw : ∀ i, w i ≤ maxShift)
    (I : Ideal B) (W : SplitCoverDivisor F q)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : HeightOneSpectrum B, 0 ≤ W (.inl p))
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A) (k : ℕ) :
    ∃ t spare, run f D.zeta a w maxShift k = .done t spare ∧
      bankSpan D hs hq t = (carriedNormPrefixIdeal D I (k+1)).restrictScalars A ∧
        (0 < k → (∀ j, ShiftPivot w (DensePivotIdeal.bankColumn t j) j) ∧
          ∃ c : Module.Basis (Fin q) A ↥(affineIdealModule (carriedNormPrefixIdeal D I (k+1))),
            ∀ j, (c j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t j)) := by
  induction k with
  | zero =>
    refine ⟨seed a,none,rfl,?_,by omega⟩
    unfold bankSpan
    simp_rw [seed_bankColumn]
    rw [first_ideal]
    exact ha
  | succ k ih =>
    obtain ⟨t,spare,ht,hspan,_⟩ := ih
    let J := carriedNormPrefixIdeal D I (k+1)
    have HJ : I * retainedDeckIdeal D J = carriedNormPrefixIdeal D I (k+2) := rfl
    have Hn : I * retainedDeckIdeal D J ≠ ⊥ := by
      rw [HJ,carriedNormPrefixIdeal_exact D I W hI hW]
      exact effectiveAffineIdeal_ne_bot _
    have H := stage_of_span D hs hq f hf a t w maxShift hw I J Hn ha hspan
    rw [HJ] at H
    obtain ⟨t',unused,ht',hslots,c,hc⟩ := H
    refine ⟨t',some unused,?_,?_,fun _ => ⟨hslots,c,hc⟩⟩
    · simp only [run,ht,ht']
    · unfold bankSpan
      simp_rw [← hc]
      exact DenseOrbitStage.span_basis_values _ c

end
end PrimeFieldFactorization.RiemannRoch.DenseOrbitPrefix
