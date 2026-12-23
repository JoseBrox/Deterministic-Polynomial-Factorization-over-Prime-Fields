module

public import FactorizationAlgebra.RetainedSignedOuterReturnPivot
public import FactorizationAlgebra.RetainedDenseNormWidth

/-! Exact signed infinity readout of the same selected merge section.
The bounded scan discovers its first nonzero Laurent coefficient on
each original sheet, not merely its permitted pole. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterReturnSheets

variable {K : Type} [Field K] [DecidableEq K] {n s r e a b w : ℕ}

local notation "J" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

omit [Field K] [DecidableEq K] in
/-- The scan uses the literal issued numerator and denominator,
with no coefficients recovered from the reference function. -/
def column (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e) :
    DenseMarkedBranchColumn K (n+1) :=
  ⟨r,e,pkt.rows,pkt.denominator⟩

/-- All named signed coefficients. The existing bounded scan uses
at most (n+1)*H+1 coefficient positions per sheet. Missing jets
or a zero denominator are not reported as zero orders. -/
def scan (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (old : J → ℤ)
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e) : Option (Vector ℤ (n+1)) :=
  let p := column pkt
  if denseNormLead pkt.denominator = 0 then none
  else Vector.ofFnM fun j : J =>
    (denseNormFirstJet f d p (ζ⁻¹ ^ j.val)).map fun (k : ℕ) =>
      SignedOuterInfinityMerge.signedSheets old j +
        ((k : ℤ) - denseNormJetHeight d p + denseMaskDegree pkt.denominator)

structure Next (K : Type) (q w : ℕ) where
  bank : DensePivotRun.State K q w
  sheets : Vector ℤ q

/-- Carry over the very same returned ordered finite bank along with
the computed original-sheet vector. There is no call to the section
selector in this consumer. -/
def consume (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (old : J → ℤ)
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e) (ni : DenseMaskRow K w)
    (left : J → DensePivotCancel.Rows K (n+1) a) (cache : DensePivotRun.State K (n+1) b)
    (shift : J → ℕ) :
    Option (Next K (n+1) (SignedOuterReturnPivot.width
      (SignedOuterReturnBank.commonWidth r a b s e w) shift)) :=
  match SignedOuterReturnPivot.consume f ζ pkt ni left cache shift with
  | .done bank _ => (scan f d ζ old pkt).map fun sheets => ⟨bank,sheets⟩
  | .guard _ _ | .fuel _ => none

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F (n+1)
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "IOf" => fun (W : V) => effectiveAffineIdeal (roundedOrbitExponents W)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] [DecidableEq K] in
theorem column_value (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e) :
    denseMarkedBranchValue (F := F) (column pkt) = SignedOuterDenseNumerator.value F pkt := rfl

include hs hq in
set_option maxHeartbeats 1300000 in
/-- The bounded first nonzero jet gives the exact order on each
sheet, with no hypothesis of saturation of the merge inequalities. -/
theorem scan_exact (f : DenseMaskRow K s) (hf : φ f = F) (old : J → ℤ)
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e) (hc : φ pkt.denominator ≠ 0)
    (hx : SignedOuterDenseNumerator.value F pkt ≠ 0) :
    scan f d D.zeta old pkt = some (Vector.ofFn fun j =>
      SignedOuterInfinityMerge.signedSheets old j +
        coverInfinityOrder D j (SignedOuterDenseNumerator.value F pkt)) := by
  let p := column pkt
  let x := denseMarkedBranchValue (F := F) p
  let R := fun i : J => φ (p.num i)
  let series := fun j : J => poleClearedNumerator d R (infinitySheet D.S D.alpha j)
  have hc' : φ p.den ≠ 0 := hc
  have hx' : x ≠ 0 := hx
  have hnum := denseNormFraction_mul (F := F) p hc'
  have hn := (denseNormLead_exact pkt.denominator).symm ▸ (leadingCoeff_ne_zero.mpr hc)
  let exactOrder (j : J) : ℤ := SignedOuterInfinityMerge.signedSheets old j + coverInfinityOrder D j x
  have H (j : J) : (denseNormFirstJet f d p (D.zeta⁻¹ ^ j.val)).map
      (fun (k : ℕ) => SignedOuterInfinityMerge.signedSheets old j +
        ((k : ℤ) - denseNormJetHeight d p + denseMaskDegree pkt.denominator)) = some (exactOrder j) := by
    have Hval := firstNormJet_cleared_ne D x hx' (φ p.den) hc' R hnum j
    have Hord := coverInfinityOrder_localShiftAuth D x (φ p.den) hc' R hnum j Hval
    rw [← D.sheet_eq j,denseNormFirstJet_exact D hs hq f hf p hc' hx' j,Option.map_some]
    congr 1
    rw [denseNormJetHeight_exact,denseMaskDegree_exact]
    change SignedOuterInfinityMerge.signedSheets old j +
        (((series j).order.toNat : ℤ) - (infinityHeight d R : ℤ) + (φ p.den).natDegree) =
      SignedOuterInfinityMerge.signedSheets old j + coverInfinityOrder D j x
    change ((series j).order.toNat : ℤ) = (infinityHeight d R : ℤ) -
      (φ p.den).natDegree + coverInfinityOrder D j x at Hord
    omega
  unfold scan
  dsimp only
  rw [ite_eq_right hn,funext H]
  exact Vector.ofFnM_pure

include hs hq in
/-- Exact named coordinates of that very same divisorial return. -/
theorem scan_returned (f : DenseMaskRow K s) (hf : φ f = F) (W R : V) (g : Lˣ)
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e) (hc : φ pkt.denominator ≠ 0)
    (hg : SignedOuterDenseNumerator.value F pkt = (g : L))
    (hR : R = W-deck W + coverPrincipalFinsupp D g) :
    scan f d D.zeta (SignedOuterInfinityMerge.sheets W) pkt =
      some (Vector.ofFn (SignedOuterInfinityMerge.sheets R)) := by
  have hx : SignedOuterDenseNumerator.value F pkt ≠ 0 := by rw [hg]; exact g.ne_zero
  rw [scan_exact D hs hq f hf _ pkt hc hx,hg]
  apply congrArg some
  apply congrArg Vector.ofFn
  funext j
  rw [SignedOuterInfinityMerge.signedSheets_exact D W]
  change (W-deck W) (.inr j) + coverInfinityOrder D j (g : L) = R (.inr j)
  rw [hR,add_apply,coverPrincipalFinsupp_apply,coverPrincipalCoeff]

set_option maxHeartbeats 2300000 in
/-- The already issued section and original parked cache yield a
single authentic next finite-and-signed-sheet seed, without a new
selection, norm evaluation at runtime, or a proposed output divisor. -/
theorem received_exact (prime : Nat.Prime (n+1)) (hsp : F.Splits)
    (I : Ideal B) (W : V) (hI : I = IOf W) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (left : J → DensePivotCancel.Rows K (n+1) a)
    (ha : Submodule.span A (Set.range fun i => SignedOuterReturnBank.readColumn D hs hq (left i)) =
      I.restrictScalars A)
    (shift : J → ℕ) (f : DenseMaskRow K s) (hf : φ f = F)
    (ci : DenseOrbitPrefix.Result K (n+1) (SignedOuterDenominatorCursor.cachedWidth a s shift))
    (hi : SignedOuterDenominatorCursor.cache f D.zeta left shift = ci)
    (cs : SignedOuterCursor.Outcome K (n+1) (SignedOuterCursor.seedWidth a shift)
      (SignedOuterCursor.prefinalWidth a s shift) s)
    (hh : SignedOuterCursor.run f D.zeta left shift = cs) :
    ∃ (cache : DensePivotRun.State K (n+1) (SignedOuterDenominatorCursor.cachedWidth a s shift))
      (cr : Option ℕ) (prep : SignedOuterReducedMerge.Packet K (n+1) _ _)
      (den : SignedOuterDenominatorCursor.Packet K _ _)
      (bas : PreparedMergeBasis (W-deck W)) (R : V) (g : Lˣ)
      (pkt : SignedOuterDenseNumerator.Packet K (n+1) _ _) (res : Next K (n+1) _),
      ci = .done cache cr ∧
      SignedOuterReducedMerge.consume f D.zeta left shift ci cs = some prep ∧
      SignedOuterDenominatorCursor.consume f D.zeta left ci cs = some den ∧
      SignedOuterDenseNumerator.run f d D.zeta (SignedOuterInfinityMerge.sheets W) prep den.denominator = some pkt ∧
      pkt.denominator = den.denominator ∧ SignedOuterDenseNumerator.value F pkt = (g : L) ∧
      runPreparedMerge D (splitInfinity_primitive D) hq hs.squarefree (W-deck W) bas = some (R,g) ∧
      R = W-deck W + coverPrincipalFinsupp D g ∧ (∀ p : P, 0 ≤ R (.inl p)) ∧
      consume f d D.zeta (SignedOuterInfinityMerge.sheets W) pkt den.wordI left cache shift = some res ∧
      res.sheets = Vector.ofFn (SignedOuterInfinityMerge.sheets R) ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn res.bank j) j) ∧
      Submodule.span A (Set.range fun j => SignedOuterReturnBank.readColumn D hs hq
        (SignedOuterSeed.rows res.bank j)) = (IOf R).restrictScalars A := by
  obtain ⟨cache,cr,prep,den,bas,R,g,pkt,hc,hprep,hden,hpkt,hpd,_,hmD,hv,hR,hr,hfin,_,hspan⟩ :=
    SignedOuterReturnBank.received_exact D hs hq prime hsp I W hI hW left ha shift f hf ci hi cs hh
  obtain ⟨bank,credit,hbank,_,_,hpiv,houtspan,_⟩ :=
    SignedOuterReturnPivot.reduce_exact D hs hq
      (fun i j => (SignedOuterReturnBank.consume f D.zeta pkt den.wordI left cache i j).1)
      shift (IOf R) (effectiveAffineIdeal_ne_bot _) hspan
  have Hp : SignedOuterReturnPivot.consume f D.zeta pkt den.wordI left cache shift = .done bank credit := hbank
  have Hs := scan_returned D hs hq f hf W R g pkt hmD.ne_zero hv hr
  let res : Next K (n+1) _ := ⟨bank,Vector.ofFn (SignedOuterInfinityMerge.sheets R)⟩
  have Hrun : consume f d D.zeta (SignedOuterInfinityMerge.sheets W) pkt den.wordI left cache shift =
      some res := by rw [consume,Hp,Hs]; rfl
  exact ⟨cache,cr,prep,den,bas,R,g,pkt,res,hc,hprep,hden,hpkt,hpd,hv,hR,hr,hfin,Hrun,rfl,hpiv,houtspan⟩

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterReturnSheets
