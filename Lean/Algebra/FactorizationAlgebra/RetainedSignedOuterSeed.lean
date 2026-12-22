module

public import FactorizationAlgebra.RetainedDenseOrbitStage
public import FactorizationAlgebra.RetainedSignedOuterRowZero

/-! The carried ideal itself supplies the seed for the neighbouring
sum orbit. Concatenate its coefficient rows and their exact deck image;
the already certified dense bank fills the same physical pivot slots
with a basis of the sum. No basis proposal or signed support input. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterSeed

variable {K : Type} [Field K] [DecidableEq K] {q u v s : ℕ} [NeZero q]

/-- Computed from the weights already used by the dense pivot run. -/
def shiftBound (w : Fin q → ℕ) : ℕ := Finset.univ.sup w

omit [NeZero q] in
theorem le_shiftBound (w : Fin q → ℕ) (i : Fin q) : w i ≤ shiftBound w :=
  Finset.le_sup (Finset.mem_univ i)

/-- The literal original bank followed by the deck image of every
column, padded to the bound needed by that same pivot key. -/
def words (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (w : Fin q → ℕ) : List (DensePivotRun.Words K q (u + shiftBound w)) :=
  List.ofFn fun i : Fin (q+q) => DensePivotRun.pack
    (DenseOrbitStage.pad (signedOuterJoinBanks a (fun j => DenseOrbitStage.deckRows ζ (a j)) i) _)

def run (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u) (w : Fin q → ℕ) :
    DensePivotRun.Outcome K q (u + shiftBound w) := DensePivotRun.run w (words ζ a w)

/-- Read physical slot i of the same returned bank; no row sort. -/
def rows (t : DensePivotRun.State K q u) (i : Fin q) : DensePivotCancel.Rows K q u :=
  DensePivotRun.unpack t.bank[i]

omit [DecidableEq K] [NeZero q] in
theorem rows_read (t : DensePivotRun.State K q u) (i : Fin q) :
    DensePivotCancel.reveal (rows t i) = DensePivotIdeal.bankColumn t i := rfl

omit [DecidableEq K] in
private theorem rawDegree (r : Fin u → K) (hn : denseCertificatePolynomial r ≠ 0) :
    (denseCertificatePolynomial r).natDegree < u := by
  by_contra! h
  have H := denseCertificatePolynomial_coeff r (denseCertificatePolynomial r).natDegree
  rw [coeff_natDegree] at H
  exact hn (leadingCoeff_eq_zero.mp (by simpa [denseCertificateRead,not_lt.mpr h] using H))

omit [DecidableEq K] [NeZero q] in
theorem words_read (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u) (w : Fin q → ℕ) :
    DensePivotRun.revealInputs (words ζ a w) =
      List.ofFn (fun i : Fin (q+q) =>
        DensePivotCancel.reveal (signedOuterJoinBanks a (fun j => DenseOrbitStage.deckRows ζ (a j)) i)) := by
  unfold DensePivotRun.revealInputs words
  simp only [List.map_ofFn,Function.comp_def,DensePivotRun.unpack_pack,
    DenseOrbitStage.pad_exact _ (Nat.le_add_right _ _)]

omit [NeZero q] in
theorem words_key (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u) (w : Fin q → ℕ)
    (g : StreamingPivotBank.Column K q) (hg : g ∈ DensePivotRun.revealInputs (words ζ a w)) :
    shiftedColumnKey w g ≤ q * (u + shiftBound w) := by
  rw [words_read] at hg
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
  apply StreamingPivotBank.rawWidth_bound w u (shiftBound w) _ (le_shiftBound w)
  intro j hj
  exact rawDegree _ hj

/-- Use only row zero of the final paired products. Its left operand
is the literal returned seed bank; its right operand is the deck
of the literal prefinal bank. Neither is reduced or reselected here. -/
def word (f : DenseMaskRow K s) (ζ : K) (t : DensePivotRun.State K q u)
    (p : DensePivotRun.State K q v) : DenseMaskRow K (u+(v+s)) :=
  signedOuterDenseOrbitWord f (rows t) (fun j => DenseOrbitStage.deckRows ζ (rows p j))

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)

local notation "A" => K[X]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "S" => fun (I : Ideal B) => I ⊔ retainedDeckIdeal D I

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem join_span (I : Ideal B) (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) = I.restrictScalars A) :
    Submodule.span A (Set.range fun i =>
      (β).equivFun.symm (DensePivotCancel.reveal (signedOuterJoinBanks a (fun j => DenseOrbitStage.deckRows D.zeta (a j)) i))) =
        (S I).restrictScalars A := by
  have H := signedOuter_deckColumns_span D I (fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) ha
  simp_rw [← DenseOrbitStage.deck_value D hs hq] at H
  simpa only [← DenseOrbitStage.read_value D hs hq] using
    (signedOuterJoinBanks_span D hs hq I (retainedDeckIdeal D I) a
      (fun j => DenseOrbitStage.deckRows D.zeta (a j))
      (by simpa only [← DenseOrbitStage.read_value D hs hq] using ha)
      (by simpa only [← DenseOrbitStage.read_value D hs hq] using H))

omit [FiniteDimensional (RatFunc K) L] in
/-- The issued seed completes, consumes the exact concatenation, and
has a genuine basis of the neighbouring sum at the original pivot
indices. The only input span is for the original carried ideal I. -/
theorem run_basis (I : Ideal B) (hI : I ≠ ⊥) (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) = I.restrictScalars A)
    (w : Fin q → ℕ) :
    ∃ t f, run D.zeta a w = .done t f ∧ t.loaded = q+q ∧
      (DensePivotRun.reveal t).cols none = 0 ∧
      (∀ j, ShiftPivot w (DensePivotIdeal.bankColumn t j) j) ∧
      ∃ c : Module.Basis (Fin q) A ↥(affineIdealModule (S I)),
        ∀ j, (c j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t j) := by
  obtain ⟨t,f,hr,hl,hzero,hslot,_,hspan,hd⟩ :=
    DensePivotRun.run_exact w (words D.zeta a w) (words_key D.zeta a w)
  have hS : S I ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ le_sup_left))
  let G := DensePivotIdeal.bankColumn t
  have H : Submodule.span A (Set.range fun j => (β).equivFun.symm (G j)) =
      (S I).restrictScalars A := by
    have H' : StreamingPivotBank.spanList (DensePivotRun.revealInputs (words D.zeta a w)) =
        Submodule.span A (Set.range (fun i : Fin (q+q) =>
          DensePivotCancel.reveal (signedOuterJoinBanks a (fun j => DenseOrbitStage.deckRows D.zeta (a j)) i))) := by
      rw [words_read]
      unfold StreamingPivotBank.spanList
      congr 1
      ext z
      exact List.mem_ofFn
    calc
      _ = Submodule.map (β).equivFun.symm.toLinearMap (Submodule.span A (Set.range G)) := by
        rw [Submodule.map_span,← Set.range_comp]
        rfl
      _ = _ := by
        rw [show Submodule.span A (Set.range G) = _ from hspan, H', Submodule.map_span, ← Set.range_comp]
        exact join_span D hs hq I a ha
  obtain ⟨hne,c,hc⟩ := DensePivotIdeal.ordered_basis D.zeta (splitInfinity_primitive D) hq
    hs.squarefree G w (S I) hS hd H
  exact ⟨t,f,hr,hl.trans (by simp [words]),hzero,fun j => (hslot j).resolve_left (hne j),c,hc⟩

omit [FiniteDimensional (RatFunc K) L] in
/-- Any exact completion of this seed run supplies the original pivot
indexed span needed by the next orbit stage, not a second selection. -/
theorem completed_span (I : Ideal B) (hI : I ≠ ⊥) (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) = I.restrictScalars A)
    (w : Fin q → ℕ) (t : DensePivotRun.State K q (u + shiftBound w)) (f : ℕ)
    (hr : run D.zeta a w = .done t f) :
    Submodule.span A (Set.range fun j => (β).equivFun.symm (DensePivotCancel.reveal (rows t j))) = (S I).restrictScalars A := by
  obtain ⟨t',f',h',_,_,_,c,hc⟩ := run_basis D hs hq I hI a ha w
  have h : t'=t := (DensePivotRun.Outcome.done.inj (h'.symm.trans hr)).1
  subst t'
  simpa only [rows_read,← hc] using DenseOrbitStage.span_basis_values (S I) c

/-- Same issued seed bank consumed by the proven row-zero reader.
The generic iterator is separate: its prefinal bank is authenticated
by its own genuine prefix-basis theorem. -/
theorem word_exact (hsp : F.Splits) (I : Ideal B) (W : SplitCoverDivisor F q)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hfW : ∀ p : IsDedekindDomain.HeightOneSpectrum B, 0 ≤ W (.inl p))
    (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (w : Fin q → ℕ) (t : DensePivotRun.State K q (u + shiftBound w)) (fuel : ℕ)
    (hr : run D.zeta a w = .done t fuel) (p : DensePivotRun.State K q v)
    (b : Module.Basis (Fin q) A ↥(affineIdealModule (carriedNormPrefixIdeal D (S I) (q-1))))
    (hb : ∀ j, (b j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn p j))
    (f : DenseMaskRow K s) (hf : denseCertificatePolynomial f = F) :
    let NS := denseCertificatePolynomial (word f D.zeta t p)
    NS.Monic ∧ carriedNormPrefixIdeal D (S I) q = Ideal.span {algebraMap A B NS} := by
  dsimp only
  let J := carriedNormPrefixIdeal D (S I) (q-1)
  have ht := completed_span D hs hq I (hI ▸ effectiveAffineIdeal_ne_bot _) a ha w t fuel hr
  have hp := signedOuter_deckColumns_span D J (fun j => (b j).val) (DenseOrbitStage.span_basis_values J b)
  simp_rw [hb,← rows_read p,← DenseOrbitStage.deck_value D hs hq] at hp
  exact signedOuterDenseOrbitWord_exact D hs hq hsp I W hI hfW f hf le_rfl (rows t)
    (fun j => DenseOrbitStage.deckRows D.zeta (rows p j))
    (by simpa only [← DenseOrbitStage.read_value D hs hq] using ht)
    (by simpa only [← DenseOrbitStage.read_value D hs hq] using hp)

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterSeed
