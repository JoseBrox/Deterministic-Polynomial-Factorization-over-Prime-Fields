module

public import FactorizationAlgebra.RetainedDenseRefreshKernel
public import FactorizationAlgebra.RetainedSignedOuterSeed

/-! Order the actual retained native-refresh generators in place of
proposing a separate ideal basis. The literal native columns precede
the shared modulus multiples, in their original order. Only the next
generator is packed on a load; one deterministic pivot run returns
the full physical bank of the pre-padding ideal. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshPivot
open DenseRefreshKernel
open PrimeFieldFactorization.NativeKernel

variable {K : Type} [Field K] [DecidableEq K] {n w : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

abbrev count (o : Output K n w) : ℕ :=
  (size n (denseMaskDegree o.modulusWord)-o.kernel.pivots)+Q

def order (o : Output K n w) : o.Generator ≃ Fin (count o) := finSumFinEquiv

abbrev width (o : Output K n w) (shift : J → ℕ) :=
  o.width+SignedOuterSeed.shiftBound shift

def word (o : Output K n w) (shift : J → ℕ) (i : o.Generator) :
    DensePivotRun.Words K Q (width o shift) :=
  DensePivotRun.pack (DenseOrbitStage.pad (o.words i) _)

def words (o : Output K n w) (shift : J → ℕ) : List (DensePivotRun.Words K Q (width o shift)) :=
  List.ofFn fun i : Fin (count o) => word o shift ((order o).symm i)

def source (o : Output K n w) (shift : J → ℕ) (t : ℕ) :
    Option (DensePivotRun.Words K Q (width o shift)) :=
  if h : t < count o then some (word o shift ((order o).symm ⟨t,h⟩)) else none

/-- Mount the actual native output directly. This source is not an
extra list of proposed columns or a replay of the finite solve. -/
def run (o : Output K n w) (shift : J → ℕ) : DensePivotRun.Outcome K Q (width o shift) :=
  DenseOrbitSlot.runFuel shift (source o shift) (count o*(Q*width o shift+2)+1) DensePivotRun.start

theorem source_lookup (o : Output K n w) (shift : J → ℕ) (t : ℕ) :
    source o shift t = (words o shift)[t]? := by
  rw [words,List.getElem?_ofFn]
  rfl

theorem run_exact (o : Output K n w) (shift : J → ℕ) :
    run o shift = DensePivotRun.run shift (words o shift) := by
  rw [run,DenseOrbitSlot.runFuel_exact,DensePivotRun.run,DensePivotRun.budget,words,List.length_ofFn]
  exact DenseOrbitCursor.runFuel_exact _ _ _ (source_lookup o shift) _ _

theorem word_read (o : Output K n w) (shift : J → ℕ) (i : o.Generator) :
    DensePivotIdeal.packetColumn (word o shift i) = DensePivotCancel.reveal (o.words i) := by
  unfold DensePivotIdeal.packetColumn word
  rw [DensePivotRun.unpack_pack,DenseOrbitStage.pad_exact _ (Nat.le_add_right _ _)]

omit [DecidableEq K] in
private theorem row_degree {w' : ℕ} (a : Fin w' → K) (hn : φ a ≠ 0) : (φ a).natDegree < w' := by
  by_contra! h
  have H := denseCertificatePolynomial_coeff a (φ a).natDegree
  rw [coeff_natDegree] at H
  exact (leadingCoeff_ne_zero.mpr hn)
    (by simpa only [denseCertificateRead,dite_eq_right (not_lt.mpr h)] using H)

theorem words_read (o : Output K n w) (shift : J → ℕ) :
    DensePivotRun.revealInputs (words o shift) =
      List.ofFn (fun j : Fin (count o) => DensePivotCancel.reveal (o.words ((order o).symm j))) := by
  rw [words,DensePivotRun.revealInputs,List.map_map,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => word_read o shift ((order o).symm i))

theorem words_key (o : Output K n w) (shift : J → ℕ) (a : StreamingPivotBank.Column K Q)
    (ha : a ∈ DensePivotRun.revealInputs (words o shift)) : shiftedColumnKey shift a ≤ Q*width o shift := by
  rw [words_read] at ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact StreamingPivotBank.rawWidth_bound shift _ (SignedOuterSeed.shiftBound shift) _
    (SignedOuterSeed.le_shiftBound shift) (fun j h => row_degree _ h)

def rows (out : DensePivotRun.State K Q u) (i : J) : DensePivotCancel.Rows K Q u :=
  DensePivotRun.unpack out.bank[i]

omit [DecidableEq K] in
theorem rows_read (out : DensePivotRun.State K Q u) (i : J) :
    DensePivotCancel.reveal (rows out i) = DensePivotIdeal.bankColumn out i := rfl

/-- Numerical degrees are read from the matching physical pivot rows,
not from nullity of the preceding (larger) choice matrix. -/
def pivotDegree (out : DensePivotRun.State K Q u) (i : J) : ℕ :=
  denseMaskDegree (rows out i i)

theorem pivotDegree_exact (out : DensePivotRun.State K Q u) (i : J) :
    pivotDegree out i = ((DensePivotIdeal.bankColumn out i) i).natDegree :=
  denseMaskDegree_exact (rows out i i)

def degreeSum (out : DensePivotRun.State K Q u) : ℕ := ∑ i : J, pivotDegree out i

noncomputable section

variable {F : K[X]} {d r l s a b : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "ι" => algebraMap B L
local notation "dec" => DenseRefreshMod.read D hs hq
local instance refreshPivotDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- One successful native-order reduction; every returned physical
slot is the corresponding basis element of the same original ideal. -/
theorem ordered_exact (o : Output K n w) (shift : J → ℕ) (E : Ideal B) (hE : E ≠ ⊥)
    (hspan : Submodule.span A (Set.range fun i : o.Generator => dec (o.words i)) = E.restrictScalars A) :
    ∃ (out : DensePivotRun.State K Q (width o shift)) (credit : ℕ),
      run o shift = .done out credit ∧ out.loaded = count o ∧
      (DensePivotRun.reveal out).cols none = 0 ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn out j) j) ∧
      Submodule.span A (Set.range fun j => dec (rows out j)) = E.restrictScalars A ∧
      ∃ c : Module.Basis J A ↥(affineIdealModule E), ∀ j, (c j).val = dec (rows out j) := by
  obtain ⟨out,credit,hout,hl,hzero,hslot,_,hs₀,hd⟩ :=
    DensePivotRun.run_exact shift (words o shift) (words_key o shift)
  let G := DensePivotIdeal.bankColumn out
  have Hinput : StreamingPivotBank.spanList (DensePivotRun.revealInputs (words o shift)) =
      Submodule.span A (Set.range fun i : o.Generator => DensePivotCancel.reveal (o.words i)) := by
    rw [words_read]
    unfold StreamingPivotBank.spanList
    congr 1
    ext x
    change x ∈ List.ofFn _ ↔ x ∈ Set.range _
    rw [List.mem_ofFn,Set.mem_range]
    exact ⟨fun ⟨j,h⟩ => ⟨(order o).symm j,h⟩,fun ⟨i,h⟩ => ⟨order o i,by simpa only [Equiv.symm_apply_apply] using h⟩⟩
  have houtspan : Submodule.span A (Set.range fun j => (β).equivFun.symm (G j)) =
      E.restrictScalars A := by
    calc
      _ = Submodule.map (β).equivFun.symm.toLinearMap (Submodule.span A (Set.range G)) := by
        rw [Submodule.map_span,← Set.range_comp]
        rfl
      _ = _ := by
        rw [show Submodule.span A (Set.range G) = _ from hs₀,Hinput,Submodule.map_span,← Set.range_comp]
        exact hspan
  obtain ⟨hne,c,hc⟩ := DensePivotIdeal.ordered_basis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    G shift E hE hd houtspan
  refine ⟨out,credit,(run_exact o shift).trans hout,hl.trans (List.length_ofFn),hzero,
    fun j => (hslot j).resolve_left (hne j),?_,c,?_⟩
  · simpa only [DenseRefreshMod.read,rows_read] using houtspan
  · simpa only [DenseRefreshMod.read,rows_read] using hc


/-- Compose with the actual retained finite-kernel output for the
same selected wrap. The ideal is still before marked padding. -/
theorem returned_ordered_exact (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (d₀ : ℕ) (m : ℤ) (seed : J → DensePivotCancel.Rows K Q r) (maxShift : ℕ)
    (packets : J → J → DenseReducedGrades.Entry K Q) (stages : ℕ)
    (hbuild : DenseReducedGrades.build hn f g D.zeta d₀ m seed maxShift = some (packets,stages))
    (hRows : DenseReducedGrades.Semantics D hs W packets)
    (a₀ : DensePivotCancel.Rows K Q a) (br : DensePivotCancel.Rows K Q b)
    (o : DenseN4Refresh.Output B L V) (ha : dec a₀ = o.numerator) (hb : dec br = o.denominator)
    (hbr : o.denominator ≠ 0) (hcross : ι o.numerator = ι o.denominator * (o.unit : L))
    (k : Output K n (s+(l+DenseRefreshMod.orbitWidth b s Q)))
    (hk : DenseRefreshKernel.run hn f g D.zeta a₀ br packets = some k) (shift : J → ℕ) :
    let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit)))
    ∃ (out : DensePivotRun.State K Q (width k shift)) (credit : ℕ),
      run k shift = .done out credit ∧ out.loaded = count k ∧
      (DensePivotRun.reveal out).cols none = 0 ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn out j) j) ∧
      Submodule.span A (Set.range fun j => dec (rows out j)) = E.restrictScalars A ∧
      ∃ c : Module.Basis J A ↥(affineIdealModule E), ∀ j, (c j).val = dec (rows out j) := by
  have H := DenseRefreshKernel.returned_words_span D hs hq hn f hf g hg I W hI hW hsplit hgDiv
    d₀ m seed maxShift packets stages hbuild hRows a₀ br o ha hb hbr hcross k hk
  let E := effectiveAffineIdeal
    (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit)))
  have hE : E ≠ ⊥ := effectiveAffineIdeal_ne_bot _
  exact ordered_exact D hs hq k shift E hE H

end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshPivot
