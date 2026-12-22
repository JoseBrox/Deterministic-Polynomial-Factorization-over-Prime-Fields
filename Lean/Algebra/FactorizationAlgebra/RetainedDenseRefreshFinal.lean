module

public import FactorizationAlgebra.RetainedDenseRefreshMarked

/-! A single ordered pivot run consumes the two literal marked product
blocks, without a proposed basis or another norm solve. The infinity
coefficient is computed from the preceding bank's actual degree sum. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshFinal

variable {K : Type} [Field K] [DecidableEq K] {n s u m : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

/-- All base-factor products precede all fold products, each in the
original physical slot order. -/
def index (i : Fin (Q+Q)) : Bool × J :=
  Fin.addCases (fun j => (false,j)) (fun j => (true,j)) i

theorem index_left (j : J) : index (Fin.castAdd Q j) = (false,j) :=
  Fin.addCases_left j

theorem index_right (j : J) : index (Fin.natAdd Q j) = (true,j) :=
  Fin.addCases_right j

private theorem index_surjective (N : ℕ) :
    Function.Surjective (index (n := N)) := by
  rintro ⟨b,j⟩
  cases b
  · exact ⟨Fin.castAdd (N+1) j,index_left j⟩
  · exact ⟨Fin.natAdd (N+1) j,index_right j⟩

abbrev width (u : ℕ) (shift : J → ℕ) := u+SignedOuterSeed.shiftBound shift

def word (pkt : DenseRefreshMarked.Packet K Q u) (shift : J → ℕ) (i : Fin (Q+Q)) :
    DensePivotRun.Words K Q (width u shift) :=
  DensePivotRun.pack (DenseOrbitStage.pad (pkt.columns (index i)) _)

def words (pkt : DenseRefreshMarked.Packet K Q u) (shift : J → ℕ) :
    List (DensePivotRun.Words K Q (width u shift)) :=
  List.ofFn (word pkt shift)

def source (pkt : DenseRefreshMarked.Packet K Q u) (shift : J → ℕ) (t : ℕ) :
    Option (DensePivotRun.Words K Q (width u shift)) :=
  if ht : t < Q+Q then some (word pkt shift ⟨t,ht⟩) else none

def run (pkt : DenseRefreshMarked.Packet K Q u) (shift : J → ℕ) :
    DensePivotRun.Outcome K Q (width u shift) :=
  DenseOrbitSlot.runFuel shift (source pkt shift) ((Q+Q)*(Q*width u shift+2)+1) DensePivotRun.start

omit [DecidableEq K] in
theorem source_lookup (pkt : DenseRefreshMarked.Packet K Q u) (shift : J → ℕ) (t : ℕ) :
    source pkt shift t = (words pkt shift)[t]? := by
  rw [words,List.getElem?_ofFn]
  rfl

theorem run_exact (pkt : DenseRefreshMarked.Packet K Q u) (shift : J → ℕ) :
    run pkt shift = DensePivotRun.run shift (words pkt shift) := by
  rw [run,DenseOrbitSlot.runFuel_exact,DensePivotRun.run,DensePivotRun.budget,words,List.length_ofFn]
  exact DenseOrbitCursor.runFuel_exact _ _ _ (source_lookup pkt shift) _ _

omit [DecidableEq K] in
theorem word_read (pkt : DenseRefreshMarked.Packet K Q u) (shift : J → ℕ) (i : Fin (Q+Q)) :
    DensePivotIdeal.packetColumn (word pkt shift i) = DensePivotCancel.reveal (pkt.columns (index i)) := by
  unfold DensePivotIdeal.packetColumn word
  rw [DensePivotRun.unpack_pack,DenseOrbitStage.pad_exact _ (Nat.le_add_right _ _)]

omit [DecidableEq K] in
private theorem row_degree {u' : ℕ} (a : Fin u' → K) (hn : φ a ≠ 0) : (φ a).natDegree < u' := by
  by_contra! h
  have H := denseCertificatePolynomial_coeff a (φ a).natDegree
  rw [coeff_natDegree] at H
  exact (leadingCoeff_ne_zero.mpr hn)
    (by simpa only [denseCertificateRead,dite_eq_right (not_lt.mpr h)] using H)

omit [DecidableEq K] in
theorem words_read (pkt : DenseRefreshMarked.Packet K Q u) (shift : J → ℕ) :
    DensePivotRun.revealInputs (words pkt shift) =
      List.ofFn (fun j : Fin (Q+Q) => DensePivotCancel.reveal (pkt.columns (index j))) := by
  rw [words,DensePivotRun.revealInputs,List.map_map,List.map_ofFn]
  exact congrArg List.ofFn (funext fun i => word_read pkt shift i)

theorem words_key (pkt : DenseRefreshMarked.Packet K Q u) (shift : J → ℕ)
    (a : StreamingPivotBank.Column K Q) (ha : a ∈ DensePivotRun.revealInputs (words pkt shift)) :
    shiftedColumnKey shift a ≤ Q*width u shift := by
  rw [words_read] at ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact StreamingPivotBank.rawWidth_bound shift _ (SignedOuterSeed.shiftBound shift) _
    (SignedOuterSeed.le_shiftBound shift) (fun j h => row_degree _ h)

/-- The single signed coefficient shared by the actual infinity
sheets. The selected lift, not a basis rounding heuristic, identifies it. -/
def infinityCoeff (pre : DensePivotRun.State K Q u) : ℤ :=
  -postNormLiftPole (DenseRefreshPivot.degreeSum pre : ℤ) Q

/-- Only one marked product source and one subsequent ordered pivot.
The accepted carry, indices and rows are the old runner's literal output. -/
def finish (f : Fin s → K) (t : K) (pre : DensePivotRun.State K Q u) (shift : J → ℕ) :
    Option (DensePivotRun.State K Q (width (DenseRefreshMarked.width u s) shift) × ℕ × ℤ) := do
  let pkt ← DenseRefreshMarked.build f t pre
  let .done out credit := run pkt shift | none
  pure (out,credit,infinityCoeff pre)

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "divisor" => coverPrincipalFinsupp D
local instance refreshFinalDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- Every returned slot is a pivot of the same ideal and gives the
corresponding basis element, not just some spanning ordered subset. -/
theorem ordered_exact (pkt : DenseRefreshMarked.Packet K Q u) (shift : J → ℕ)
    (E : Ideal B) (hE : E ≠ ⊥)
    (hspan : Submodule.span A (Set.range fun i => dec (pkt.columns i)) = E.restrictScalars A) :
    ∃ (out : DensePivotRun.State K Q (width u shift)) (credit : ℕ),
      run pkt shift = .done out credit ∧ out.loaded = Q+Q ∧
      (DensePivotRun.reveal out).cols none = 0 ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn out j) j) ∧
      Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows out j)) = E.restrictScalars A ∧
      ∃ c : Module.Basis J A ↥(affineIdealModule E), ∀ j, (c j).val = dec (DenseRefreshPivot.rows out j) := by
  obtain ⟨out,credit,hout,hl,hzero,hslot,_,hs₀,hd⟩ :=
    DensePivotRun.run_exact shift (words pkt shift) (words_key pkt shift)
  let G := DensePivotIdeal.bankColumn out
  have Hinput : StreamingPivotBank.spanList (DensePivotRun.revealInputs (words pkt shift)) =
      Submodule.span A (Set.range fun i => DensePivotCancel.reveal (pkt.columns i)) := by
    rw [words_read]
    unfold StreamingPivotBank.spanList
    congr 1
    ext x
    change x ∈ List.ofFn _ ↔ x ∈ Set.range _
    rw [List.mem_ofFn,Set.mem_range]
    refine ⟨fun ⟨j,h⟩ => ⟨index j,h⟩,?_⟩
    rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := index_surjective n i
    exact ⟨j,hi⟩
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
  refine ⟨out,credit,(run_exact pkt shift).trans hout,hl.trans List.length_ofFn,hzero,
    fun j => (hslot j).resolve_left (hne j),?_,c,?_⟩
  · simpa only [DenseRefreshMod.read,DenseRefreshPivot.rows_read] using houtspan
  · simpa only [DenseRefreshMod.read,DenseRefreshPivot.rows_read] using hc

/-- The actual returned divisor has this computed coefficient at every
original named infinity sheet. Only the finite colength and zero
infinity of the preceding maximal-prefix divisor enter the formula. -/
theorem issued_infinity (tp : Fin m → K) {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) (o : DenseN4Refresh.Output B L V)
    (hout : DenseN4Refresh.run D hs hq tp row t input = some o)
    (pre : DensePivotRun.State K Q u)
    (hZ : ∀ j : J, postNormOrbitMaximum D (W-divisor o.unit) (.inr j) = 0)
    (hCol : let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor o.unit)))
      Module.Finite K (B ⧸ E) ∧ Module.finrank K (B ⧸ E) = DenseRefreshPivot.degreeSum pre) :
    ∀ j : J, o.next (.inr j) = infinityCoeff pre := by
  let Z := postNormOrbitMaximum D (W-divisor o.unit)
  let E := effectiveAffineIdeal (roundedOrbitExponents Z)
  let : Module.Finite K (B ⧸ E) := hCol.1
  have hdeg := effectiveAffineIdeal_colength_eq_degree (K := K) Z (postNormOrbitMaximum_nonnegative D _) hZ
  change (Module.finrank K (B ⧸ E) : ℤ) = splitCoverDivisorDegree Z at hdeg
  rw [hCol.2] at hdeg
  obtain ⟨_,_,_,_,_,hNext⟩ := DenseN4Refresh.run_parts D hs hq tp row t input o hout
  intro j
  rw [hNext,postNormLift]
  let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
  let M := postNormMark (q := Q) hs t.val ht
  let I := baseInfinityPullback D hq (splitInfinity_primitive D)
  let p := postNormLiftPole (splitCoverDivisorDegree Z) Q
  change (Z + ((Q : ℤ)*p-splitCoverDivisorDegree Z) • M - p • I) (.inr j) = infinityCoeff pre
  have hm : M (.inr j) = 0 := by simp [M,postNormMark]
  have hi : I (.inr j) = 1 := by simp [I,baseInfinityPullback_eq_all]
  rw [sub_apply,add_apply,smul_apply,smul_apply,hZ,hm,hi]
  simp [p,infinityCoeff,hdeg]

set_option maxHeartbeats 1500000 in
/-- Literal next affine basis and equal infinity rows of the SAME
issued lift. The product-maker and pivot are not replayed; the proof
authenticates the once-run source slots and selected result. -/
theorem issued_finish (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (tp : Fin m → K) (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits)
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) (o : DenseN4Refresh.Output B L V)
    (hout : DenseN4Refresh.run D hs hq tp row t input = some o)
    (hwidth : ∀ i : J × J, row.width i = (input.finite.rows i.2 i.1).2)
    (hfinite : ∀ sb i : J × J, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i)
    (hlead : input.leading = postFirstN4LeadingFrame D hs tp row)
    (pre : DensePivotRun.State K Q u)
    (hspan : Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows pre j)) =
      (effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor o.unit)))).restrictScalars A)
    (hCol : let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor o.unit)))
      Module.Finite K (B ⧸ E) ∧ Module.finrank K (B ⧸ E) = DenseRefreshPivot.degreeSum pre)
    (shift : J → ℕ) :
    let E := effectiveAffineIdeal (roundedOrbitExponents o.next)
    ∃ out credit inf,
      finish f t.val pre shift = some (out,credit,inf) ∧ out.loaded = Q+Q ∧
      (DensePivotRun.reveal out).cols none = 0 ∧
      (∀ j : J, ShiftPivot shift (DensePivotIdeal.bankColumn out j) j) ∧
      Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows out j)) = E.restrictScalars A ∧
      (∃ c : Module.Basis J A ↥(affineIdealModule E), ∀ j, (c j).val = dec (DenseRefreshPivot.rows out j)) ∧
      ∀ j : J, o.next (.inr j) = inf := by
  obtain ⟨pkt,hPkt,_,hPktSpan⟩ := DenseRefreshMarked.issued_marked_span D hs hq hn f hf tp hp ho hsp
    hprod hinj row t input o hout hwidth hfinite hlead pre hspan hCol
  let E := effectiveAffineIdeal (roundedOrbitExponents o.next)
  obtain ⟨out,credit,hDone,hl,hzero,hpiv,hOutSpan,c,hc⟩ :=
    ordered_exact D hs hq pkt shift E (effectiveAffineIdeal_ne_bot _) hPktSpan
  have hZ := DenseRefreshMarked.same_issued_finite D hs hq tp hp ho hsp hprod hinj row t input o hout
    hwidth hfinite hlead
  refine ⟨out,credit,infinityCoeff pre,?_,hl,hzero,hpiv,hOutSpan,⟨c,hc⟩,?_⟩
  · simp [finish,hPkt,hDone]
  · exact issued_infinity D hs hq tp row t input o hout pre hZ hCol

end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshFinal
