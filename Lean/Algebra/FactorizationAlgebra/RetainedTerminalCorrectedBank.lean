module

public import FactorizationAlgebra.RetainedTerminalRoundedDenominator
public import FactorizationAlgebra.RetainedSignedOuterDenseNumerator
public import FactorizationAlgebra.RetainedIssuedMergeIdeal

/-! Terminal finite preparation without a second orbit traversal: one
deck of the actual q−1 cached prefix gives the corrected basis. The
prepared solver keeps the clearing allowance separate from its denominator. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.TerminalCorrectedBank

variable {K : Type} [Field K] [DecidableEq K] {q u s v w : ℕ} [NeZero q]
local notation "φ" => denseCertificatePolynomial

structure Packet (K : Type) (q v w : ℕ) where
  cache : DensePivotRun.State K q v
  denominator : DenseMaskRow K w

def columns (ζ : K) (p : Packet K q v w) (i : Fin q) : DensePivotCancel.Rows K q v :=
  DenseOrbitStage.deckRows ζ (SignedOuterSeed.rows p.cache i)

/-- The complement's bank is obtained by a single retained deck
action, with no second reduction. The denominator is read from the
same cached prefix and original aggregate columns. -/
def prepare (f : DenseMaskRow K s) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (shift : Fin q → ℕ) :
    Option (Packet K q (SignedOuterDenominatorCursor.cachedWidth u s shift)
      (u + (SignedOuterDenominatorCursor.cachedWidth u s shift + s))) :=
  match SignedOuterDenominatorCursor.cache f ζ a shift with
  | .halted _ => none
  | .done cache _ => some ⟨cache,SignedOuterDenominatorCursor.cachedWord f ζ a cache⟩

omit [DecidableEq K] [NeZero q] in
theorem deckRows_row (ζ : K) (a : DensePivotCancel.Rows K q v) (i : Fin q) :
    DensePivotCancel.reveal (DenseOrbitStage.deckRows ζ a) i =
      C (ζ^i.val) * DensePivotCancel.reveal a i := by
  ext j
  change (φ (fun k => ζ^i.val * a i k)).coeff j =
    (C (ζ^i.val) * φ (a i)).coeff j
  rw [coeff_C_mul,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases h : j < v <;> simp [denseCertificateRead,h]

omit [NeZero q] in
/-- Row phases are nonzero constants, preserving the original pivot
index, including the degree tie-break and literal zero rows. -/
theorem deckRows_pivot (ζ : K) (hz : ζ ≠ 0) (a : DensePivotCancel.Rows K q v)
    (shift : Fin q → ℕ) (i : Fin q) (h : ShiftPivot shift (DensePivotCancel.reveal a) i) :
    ShiftPivot shift (DensePivotCancel.reveal (DenseOrbitStage.deckRows ζ a)) i := by
  have hn (j : Fin q) : ζ^j.val ≠ 0 := pow_ne_zero _ hz
  have he (j : Fin q) : (C (ζ^j.val) * DensePivotCancel.reveal a j = 0) ↔
      DensePivotCancel.reveal a j = 0 :=
    (mul_eq_zero_iff_left (C_ne_zero.mpr (hn j)))
  have hkey : shiftedRowKey shift (DensePivotCancel.reveal (DenseOrbitStage.deckRows ζ a)) =
      shiftedRowKey shift (DensePivotCancel.reveal a) := by
    funext j
    simp only [shiftedRowKey,deckRows_row,he,natDegree_C_mul (hn j)]
  exact ⟨fun hz' => h.1 ((he i).mp ((deckRows_row ζ a i).symm.trans hz')),
    by simpa only [shiftedColumnKey,hkey] using h.2⟩

/-- Terminal requirements use the aggregate's actual named sheets,
not a deck difference. This excludes the degree of the solver
denominator from the allowance. -/
def requirements (old : Fin q → ℤ) (j : Fin q) : ℤ :=
  -(old j + ((Finset.univ.sup (fun i => (-old i).toNat) : ℕ) : ℤ))

def box (ζ : K) (p : Packet K q v w) (old : Fin q → ℤ) (i : Fin q) : ℕ :=
  infinityUniformNumeratorCap (denseMaskDegree p.denominator) (requirements old) +
    ∑ j ∈ Finset.univ.erase i, Finset.univ.sup (fun k => denseMaskDegree (columns ζ p j k))
    + 1 - ∑ j, denseMaskDegree (columns ζ p j j)

structure SectionPacket (K : Type) (q w : ℕ) where
  width : ℕ
  value : SignedOuterDenseNumerator.Packet K q width w

/-- One unchanged selected-vector call and one coefficient convolution
readback, retaining the exact numerical denominator. -/
def solve (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (p : Packet K q v w)
    (old : Fin q → ℤ) : Option (SectionPacket K q w) :=
  let width := box ζ p old
  (SignedOuterDenseHermite.selectRows f d ζ (columns ζ p) (denseMaskDegree p.denominator)
    width (requirements old)).map fun sel =>
      ⟨_,SignedOuterDenseNumerator.emit (columns ζ p) width sel p.denominator⟩

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)
local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "ρ" => splitInfinity_primitive D
local notation "β" => affineMonomialBasis D.zeta ρ hq hs.squarefree
local notation "read" => SignedOuterReturnBank.readColumn D hs hq
local notation "IOf" => fun (W : V) => effectiveAffineIdeal (roundedOrbitExponents W)
local notation "COf" => fun (W : V) => correctedAffineIdeal (-preparedPrincipalFinite W)
local instance terminalCorrectedDedekind : IsDedekindDomain B :=
  integralClosure.isDedekindDomain A (RatFunc K) L

include hs hq in
omit [DecidableEq K] in
/-- The affine complementary identity on this same terminal divisor.
This uses the checked denominator multiplicities and cancellation
of nonzero ideals, not a reconstruction from supports. -/
theorem corrected_eq_onceDeck (prime : q.Prime) (hsp : F.Splits) (W : V)
    (hf : ∀ p : P, 0 ≤ W (.inl p))
    (hNo : TerminalRoundedDenominator.NoInertSupport D W) :
    COf W = retainedDeckIdeal D (carriedNormPrefixIdeal D (IOf W) (q-1)) := by
  have he : correctedAffineExponent (-preparedPrincipalFinite W) + roundedOrbitExponents W =
      roundedOrbitExponents (postNormPrefix D W q) := by
    ext p
    apply Int.ofNat_injective
    change ((correctedAffineExponent (-preparedPrincipalFinite W) p +
      roundedOrbitExponents W p : ℕ) : ℤ) = _
    rw [Nat.cast_add,correctedAffineExponent_eq]
    have hW : (roundedOrbitExponents W p : ℤ) = W (.inl p) :=
      Int.toNat_of_nonneg (hf p)
    have hP : Int.ofNat (roundedOrbitExponents (postNormPrefix D W q) p) =
        postNormPrefix D W q (.inl p) :=
      Int.toNat_of_nonneg (roundedOrbitPrefix_finite_nonnegative D W hf q p)
    rw [hW,hP,← TerminalRoundedDenominator.denominator_order D hs hq prime hsp W hf hNo p]
    change _ + -W (.inl p) + W (.inl p) = _
    abel
  have hmul := congrArg effectiveAffineIdeal he
  rw [effectiveAffineIdeal_add_exponents,
    ← carriedNormPrefixIdeal_exact D (IOf W) W rfl hf q] at hmul
  have hStep : IOf W * retainedDeckIdeal D (carriedNormPrefixIdeal D (IOf W) (q-1)) =
      carriedNormPrefixIdeal D (IOf W) q :=
    (show _ = carriedNormPrefixIdeal D (IOf W) (q-1+1) from rfl).trans
      (congrArg (carriedNormPrefixIdeal D (IOf W)) (Nat.sub_add_cancel (NeZero.pos q)))
  apply mul_right_cancel₀ (show IOf W ≠ 0 from effectiveAffineIdeal_ne_bot _)
  exact hmul.trans (hStep.symm.trans (mul_comm _ _))

set_option maxHeartbeats 2600000 in
/-- On the odd retained branch the cache executes at least one product
stage. Its literal ordered columns, decked once, give a true
prepared basis; the supplied bank is only the original aggregate I. -/
theorem prepare_exact (prime : q.Prime) (hq3 : 3 ≤ q) (hsp : F.Splits)
    (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p))
    (hNo : TerminalRoundedDenominator.NoInertSupport D W)
    (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => read (a i)) = (IOf W).restrictScalars A)
    (shift : Fin q → ℕ) (f : DenseMaskRow K s) (hF : φ f = F) :
    ∃ (out : Packet K q _ _) (cr : Option ℕ) (b : PreparedMergeBasis W),
      prepare f D.zeta a shift = some out ∧
      SignedOuterDenominatorCursor.cache f D.zeta a shift = .done out.cache cr ∧
      φ out.denominator = TerminalRoundedDenominator.denominator W ∧
      (∀ j, ShiftPivot shift (DensePivotCancel.reveal (columns D.zeta out j)) j) ∧
      ∀ j, (b j).val = read (columns D.zeta out j) := by
  let k := q-2
  let maxS := SignedOuterSeed.shiftBound shift
  have hk : k+1 = q-1 := by dsimp [k]; omega
  have hk0 : 0 < k := by dsimp [k]; omega
  obtain ⟨cache,cr,hRun,hspan,hord⟩ := DenseOrbitPrefix.run_exact D hs hq f hF a shift maxS
    (SignedOuterSeed.le_shiftBound shift) (IOf W) W rfl hf ha k
  rw [hk] at hspan
  have hCache : SignedOuterDenominatorCursor.cache f D.zeta a shift = .done cache cr :=
    (DenseOrbitSlot.prefix_exact f D.zeta a shift maxS k).trans
      ((DenseOrbitCursor.prefix_exact (NeZero.pos q) f D.zeta a shift maxS k).trans hRun)
  let out : Packet K q _ _ := ⟨cache,SignedOuterDenominatorCursor.cachedWord f D.zeta a cache⟩
  have hP : prepare f D.zeta a shift = some out := by rw [prepare,hCache]
  obtain ⟨hm,hcI⟩ := SignedOuterDenominatorCursor.cachedWord_exact D hs hq hsp (IOf W) W rfl hf a ha
    cache hspan f hF
  have hden := (TerminalRoundedDenominator.denominator_eq_monic D hs hq prime hsp W hf hNo
    _ hm hcI).symm
  have hPivot (i : Fin q) : ShiftPivot shift (DensePivotCancel.reveal (columns D.zeta out i)) i :=
    deckRows_pivot D.zeta ((ρ).ne_zero (NeZero.ne q)) _ shift i (by
      rw [SignedOuterSeed.rows_read]; exact (hord hk0).1 i)
  have hc := corrected_eq_onceDeck D hs hq prime hsp W hf hNo
  have H := signedOuter_deckColumns_span D (carriedNormPrefixIdeal D (IOf W) (q-1))
    (fun j => read (SignedOuterSeed.rows cache j)) (by
      simpa only [SignedOuterReturnBank.readColumn,SignedOuterSeed.rows_read,DenseOrbitPrefix.bankSpan]
        using hspan)
  simp only [SignedOuterReturnBank.readColumn,← DenseOrbitStage.deck_value D hs hq] at H
  have Hspan : Submodule.span A (Set.range fun j => read (columns D.zeta out j)) =
      (COf W).restrictScalars A := by rw [hc]; exact H
  have hDist : ShiftDistinct shift (fun i => DensePivotCancel.reveal (columns D.zeta out i)) := by
    intro i j k hi hj
    exact (shiftedPivot_unique shift _ (hPivot i) hi).trans (shiftedPivot_unique shift _ hj (hPivot j))
  obtain ⟨_,b,hb⟩ := DensePivotIdeal.ordered_basis D.zeta ρ hq hs.squarefree
    (fun i => DensePivotCancel.reveal (columns D.zeta out i)) shift (COf W)
    (effectiveAffineIdeal_ne_bot _) hDist Hspan
  exact ⟨out,cr,b,hP,hCache,hden,hPivot,hb⟩

omit [DecidableEq K] [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem requirements_exact (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p)) :
    requirements (SignedOuterInfinityMerge.sheets W) = mergeInfinityRequirement W := by
  funext j
  unfold requirements mergeInfinityRequirement mergeInfinityAllowance
  rw [TerminalRoundedDenominator.allowancePolynomial_one W hf]
  simp [SignedOuterInfinityMerge.sheets]

local notation "finIn" => fun (W : V) => -preparedPrincipalFinite W

omit [DecidableEq K] in
private theorem columns_read (W : V) (p : Packet K q v w) (b : PreparedMergeBasis W)
    (hb : ∀ j, (b j).val = read (columns D.zeta p j)) :
    (fun j i => φ (columns D.zeta p j i)) =
      correctedIdealJetColumns D ρ hq hs.squarefree (finIn W) b := by
  funext j i
  unfold correctedIdealJetColumns affineIdealMatrix
  simp only [LinearMap.toMatrix_apply,Submodule.subtype_apply]
  rw [hb]
  change φ (columns D.zeta p j i) =
    (β).equivFun ((β).equivFun.symm (fun l => φ (columns D.zeta p j l))) i
  rw [LinearEquiv.apply_symm_apply]

/-- The diagonal degree sum in the actual shifted-pivot order
equals the unchanged Cramer-box statistic for these exact columns;
the finite denominator degree stays in the numerator cap. -/
theorem box_exact (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p))
    (p : Packet K q v w) (b : PreparedMergeBasis W)
    (hb : ∀ j, (b j).val = read (columns D.zeta p j))
    (hden : φ p.denominator = TerminalRoundedDenominator.denominator W)
    (shift : Fin q → ℕ) (hpiv : ∀ j, ShiftPivot shift
      (DensePivotCancel.reveal (columns D.zeta p j)) j) :
    box D.zeta p (SignedOuterInfinityMerge.sheets W) =
      correctedIdealMeetWidth D ρ hq hs.squarefree (finIn W) b (mergeInfinityRequirement W) := by
  have HC := columns_read D hs hq W p b hb
  have HM : (fun i j => φ (columns D.zeta p j i)) =
      affineIdealMatrix D.zeta ρ hq hs.squarefree b := by
    funext i j
    exact congrFun (congrFun HC j) i
  have hC (j : Fin q) : Finset.univ.sup (fun i => denseMaskDegree (columns D.zeta p j i)) =
      correctedIdealColumnDegree D ρ hq hs.squarefree (finIn W) b j := by
    simp only [correctedIdealColumnDegree,← HM,denseMaskDegree_exact]
  have hDet : (affineIdealMatrix D.zeta ρ hq hs.squarefree b).det.natDegree =
      ∑ j, denseMaskDegree (columns D.zeta p j j) := by
    let M : Matrix (Fin q) (Fin q) K[X] := fun i j =>
      DensePivotCancel.reveal (columns D.zeta p j) i
    have H := SignedOuterPivotBox.det_natDegree_eq_pivot_sum M shift hpiv
    rw [← HM]
    change M.det.natDegree = _
    simpa only [M,DensePivotCancel.reveal,denseMaskDegree_exact] using H
  funext i
  unfold box correctedIdealMeetWidth hermiteMultiplierWidth
  rw [denseMaskDegree_exact,hden,requirements_exact W hf,hDet]
  simp only [hC,TerminalRoundedDenominator.denominator]

/-- Same selected result at the existing prepared entry, with reference
basis made out of the exact cache slots. There is no comparison to a
separately chosen terminal resultant basis. -/
theorem solve_value_eq (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p))
    (p : Packet K q v w) (b : PreparedMergeBasis W)
    (hb : ∀ j, (b j).val = read (columns D.zeta p j))
    (hden : φ p.denominator = TerminalRoundedDenominator.denominator W)
    (shift : Fin q → ℕ) (hpiv : ∀ j, ShiftPivot shift
      (DensePivotCancel.reveal (columns D.zeta p j)) j)
    (f : DenseMaskRow K s) (hF : φ f = F) :
    (solve f d D.zeta p (SignedOuterInfinityMerge.sheets W)).map
      (fun out => SignedOuterDenseNumerator.value F out.value) =
      (solveCorrectedIdealPrepared D ρ hq hs.squarefree (finIn W) b
        (mergeInfinityRequirement W)).map
        (correctedIdealMeetSection D ρ hq hs.squarefree (finIn W) b (mergeInfinityRequirement W)) := by
  let old := SignedOuterInfinityMerge.sheets W
  let width := box D.zeta p old
  have hW : width = correctedIdealMeetWidth D ρ hq hs.squarefree (finIn W) b
      (mergeInfinityRequirement W) := box_exact D hs hq W hf p b hb hden shift hpiv
  have hEmit : (fun sel : CoeffIndex width → K =>
        SignedOuterDenseNumerator.value F
          (SignedOuterDenseNumerator.emit (columns D.zeta p) width sel p.denominator)) =
      hermiteCommonSection (F := F) (fun j i => φ (columns D.zeta p j i)) (φ p.denominator) width :=
    funext (fun sel => SignedOuterDenseNumerator.emit_value F _ _ sel _)
  unfold solve
  rw [Option.map_map]
  change (SignedOuterDenseHermite.selectRows f d D.zeta (columns D.zeta p)
      (denseMaskDegree p.denominator) width (requirements old)).map _ = _
  rw [show (fun out : SectionPacket K q w => SignedOuterDenseNumerator.value F out.value) ∘
      (fun sel : CoeffIndex width → K =>
        (⟨_,SignedOuterDenseNumerator.emit (columns D.zeta p) width sel p.denominator⟩ :
          SectionPacket K q w)) = _ from hEmit,
    SignedOuterDenseHermite.selectRows_eq,hF,columns_read D hs hq W p b hb,
    requirements_exact W hf,hW,denseMaskDegree_exact,hden]
  rfl

/-- Feed the once-decked bank to one actual solve and retain its literal
numerator and denominator, matching the very same prepared section. -/
theorem solve_issued (W : V) (hf : ∀ p : P, 0 ≤ W (.inl p))
    (p : Packet K q v w) (b : PreparedMergeBasis W)
    (hb : ∀ j, (b j).val = read (columns D.zeta p j))
    (hden : φ p.denominator = TerminalRoundedDenominator.denominator W)
    (shift : Fin q → ℕ) (hpiv : ∀ j, ShiftPivot shift
      (DensePivotCancel.reveal (columns D.zeta p j)) j)
    (f : DenseMaskRow K s) (hF : φ f = F) :
    ∃ (out : SectionPacket K q w) (R : V) (g : Lˣ)
      (sel : CoeffIndex (correctedIdealMeetWidth D ρ hq hs.squarefree (finIn W) b
        (mergeInfinityRequirement W)) → K),
      solve f d D.zeta p (SignedOuterInfinityMerge.sheets W) = some out ∧
      out.value.denominator = p.denominator ∧ SignedOuterDenseNumerator.value F out.value = (g : L) ∧
      runPreparedMergeIssued D ρ hq hs.squarefree W b = some (R,g,sel) ∧
      R = W + coverPrincipalFinsupp D g := by
  obtain ⟨R,g,hr,hrep,⟨sel,hsel,hval⟩,_,_,_⟩ := runPreparedMerge_exact D ρ hq hs.squarefree W b
  have hIssued : runPreparedMergeIssued D ρ hq hs.squarefree W b = some (R,g,sel) := by
    have H := (runPreparedMergeIssued_projection D ρ hq hs.squarefree W b).trans hr
    cases hc : runPreparedMergeIssued D ρ hq hs.squarefree W b with
    | none => rw [hc] at H; contradiction
    | some res =>
      obtain ⟨R',g',sel'⟩ := res
      rw [hc,Option.map_some] at H
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj H)
      have hs' := (runPreparedMergeIssued_read D ρ hq hs.squarefree W b hc).1
      have E := Option.some.inj (hs'.symm.trans hsel)
      subst sel'
      rfl
  have hV := solve_value_eq D hs hq W hf p b hb hden shift hpiv f hF
  rw [hsel,Option.map_some,← hval] at hV
  obtain ⟨out,hout,he⟩ := Option.map_eq_some_iff.mp hV
  have hd : out.value.denominator = p.denominator := by
    unfold solve at hout
    obtain ⟨u,_,hu⟩ := Option.map_eq_some_iff.mp hout
    rw [← hu]
    rfl
  exact ⟨out,R,g,sel,hout,hd,he,hIssued,hrep⟩

end
end PrimeFieldFactorization.RiemannRoch.TerminalCorrectedBank
