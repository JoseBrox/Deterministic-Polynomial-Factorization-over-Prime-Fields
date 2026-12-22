module

public import FactorizationAlgebra.RetainedTerminalCorrectedBank
public import FactorizationAlgebra.RetainedSignedOuterReturnPivot

/-! Aggregate the literal terminal-component banks in original mark order.
Each multiplication uses the previous packed span and one original mark's
rows, not a resultant basis or an enumeration of finite prime ideals. -/

@[expose] public section

open scoped Polynomial BigOperators Pointwise
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.TerminalDenseAggregate

structure Packet (K : Type) (q : ℕ) where
  width : ℕ
  cols : Fin q → DensePivotCancel.Rows K q width
  sheets : Fin q → ℤ

variable {K : Type} [Field K] [DecidableEq K] {q s : ℕ} [NeZero q]

/-- Row-major columns of the ordinary ideal product, not of a deck product. -/
def products (f : DenseMaskRow K s) (a b : Packet K q) (ij : Fin q × Fin q) :
    DensePivotCancel.Rows K q (a.width + (b.width + s)) :=
  denseAffinePacketMul f (a.cols ij.1) (b.cols ij.2)

/-- The given ordering and shift determine the reducer; its width is
computed from the two input widths, the radicand width and the shift. -/
def combine (f : DenseMaskRow K s) (shift : Fin q → ℕ) (a b : Packet K q) :
    Option (Packet K q) :=
  match SignedOuterReturnPivot.reduce (products f a b) shift with
  | .done out _ => some ⟨_, SignedOuterSeed.rows out, fun j => a.sheets j + b.sheets j⟩
  | _ => none

/-- Left-to-right fold on the *original* nonempty mark order: at each
edge append the last mark of the corresponding prefix. -/
def run (f : DenseMaskRow K s) (shift : Fin q → ℕ) :
    (m : ℕ) → (Fin (m+1) → Packet K q) → Option (Packet K q)
  | 0, a => some (a 0)
  | m+1, a => (run f shift m (fun i => a i.castSucc)).bind
      fun out => combine f shift out (a (Fin.last (m+1)))

/-- Hand the same issued aggregate to terminal preparation, retaining its
width, original rows and signed sheets together with the corrected reply. -/
def prepareReached (f : DenseMaskRow K s) (ζ : K) (shift : Fin q → ℕ)
    (m : ℕ) (a : Fin (m+1) → Packet K q) :
    Option ((p : Packet K q) × TerminalCorrectedBank.Packet K q
      (SignedOuterDenominatorCursor.cachedWidth p.width s shift)
      (p.width + (SignedOuterDenominatorCursor.cachedWidth p.width s shift + s))) :=
  (run f shift m a).bind fun p =>
    (TerminalCorrectedBank.prepare f ζ p.cols shift).map fun out => ⟨p,out⟩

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
local notation "IOf" => fun (W : V) => effectiveAffineIdeal (roundedOrbitExponents W)
local notation "val" => SignedOuterReturnBank.readColumn D hs hq
local notation "φ" => denseCertificatePolynomial

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem products_read (f : DenseMaskRow K s) (hf : φ f = F) (a b : Packet K q)
    (ij : Fin q × Fin q) :
    val (products f a b ij) = val (a.cols ij.1) * val (b.cols ij.2) := by
  simp only [products,SignedOuterReturnBank.readColumn,DenseOrbitStage.read_value D hs hq]
  exact denseAffinePacketMul_value D.zeta (splitInfinity_primitive D) hq hs.squarefree f hf le_rfl _ _

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem products_span (f : DenseMaskRow K s) (hf : φ f = F)
    (a b : Packet K q) (I J : Ideal B)
    (ha : Submodule.span A (Set.range fun i => val (a.cols i)) = I.restrictScalars A)
    (hb : Submodule.span A (Set.range fun i => val (b.cols i)) = J.restrictScalars A) :
    Submodule.span A (Set.range fun ij => val (products f a b ij)) = (I*J).restrictScalars A := by
  simp_rw [products_read D hs hq f hf]
  have H : Set.range (fun ij : Fin q × Fin q => val (a.cols ij.1) * val (b.cols ij.2)) =
      Set.range (fun i => val (a.cols i)) * Set.range (fun i => val (b.cols i)) := by
    ext x
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact Set.mul_mem_mul (Set.mem_range_self i) (Set.mem_range_self j)
    · rintro ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩
      exact ⟨(i,j),rfl⟩
  rw [H,← Submodule.span_mul_span,ha,hb,← Ideal.restrictScalars_mul]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The selected columns are the full ordered physical pivot bank,
with exact product span. No additional basis is picked. -/
theorem combine_exact (f : DenseMaskRow K s) (hf : φ f = F)
    (shift : Fin q → ℕ) (a b : Packet K q) (I J : Ideal B) (hIJ : I*J ≠ ⊥)
    (ha : Submodule.span A (Set.range fun i => val (a.cols i)) = I.restrictScalars A)
    (hb : Submodule.span A (Set.range fun i => val (b.cols i)) = J.restrictScalars A) :
    ∃ (out : DensePivotRun.State K q _) (credit : ℕ) (p : Packet K q),
      SignedOuterReturnPivot.reduce (products f a b) shift = .done out credit ∧
      out.loaded = q*q ∧ combine f shift a b = some p ∧
      p = ⟨_, SignedOuterSeed.rows out, fun j => a.sheets j + b.sheets j⟩ ∧
      (∀ j, ShiftPivot shift (DensePivotCancel.reveal (p.cols j)) j) ∧
      Submodule.span A (Set.range fun i => val (p.cols i)) = (I*J).restrictScalars A := by
  obtain ⟨out,credit,h,hload,_,hp,hspan,_⟩ :=
    SignedOuterReturnPivot.reduce_exact D hs hq (products f a b) shift (I*J) hIJ
      (products_span D hs hq f hf a b I J ha hb)
  refine ⟨out,credit,⟨_, SignedOuterSeed.rows out, fun j => a.sheets j + b.sheets j⟩,h,hload,?_,rfl,?_,hspan⟩
  · rw [combine,h]
  · simpa only [SignedOuterSeed.rows_read] using hp

/-- Authentic rows and sheets of this same divisor; finite effectivity
and rounded support are separate geometric inputs. -/
structure Authentic (p : Packet K q) (W : V) : Prop where
  span : Submodule.span A (Set.range fun i => val (p.cols i)) = (IOf W).restrictScalars A
  sheets : ∀ j, p.sheets j = W (.inr j)

omit [DecidableEq K] [NeZero q]
    [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem sum_affine (m : ℕ) (W : Fin (m+1) → V) (hf : ∀ i p, 0 ≤ W i (.inl p)) :
    IOf (∑ i, W i) = ∏ i, IOf (W i) := by
  have E (T : V) : roundedOrbitExponents T = terminalAffineExp T := by ext; rfl
  simpa only [E] using terminalAffineIdeal_prod Finset.univ W (fun i _ => hf i)

set_option maxHeartbeats 1400000 in
omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The output is the real original aggregate, folded in the same mark
order with its exact signed sheet coefficients. A true product has q
ordered columns; the singleton deliberately preserves its input bytes. -/
theorem run_exact (f : DenseMaskRow K s) (hf : φ f = F) (shift : Fin q → ℕ)
    (m : ℕ) (a : Fin (m+1) → Packet K q) (W : Fin (m+1) → V)
    (ha : ∀ i, Authentic D hs hq (a i) (W i))
    (hW : ∀ i p, 0 ≤ W i (.inl p)) :
    ∃ p, run f shift m a = some p ∧ Authentic D hs hq p (∑ i, W i) ∧
      (0 < m → ∀ j, ShiftPivot shift (DensePivotCancel.reveal (p.cols j)) j) := by
  induction m with
  | zero =>
    refine ⟨a 0,rfl,?_,fun h => (Nat.not_lt_zero 0 h).elim⟩
    have he : (∑ i : Fin (0+1), W i) = W 0 := Fin.sum_univ_one W
    rw [he]
    exact ha 0
  | succ m ih =>
    let U : V := ∑ i : Fin (m+1), W i.castSucc
    let Vlast := W (Fin.last (m+1))
    have hSum : (∑ i, W i) = U + Vlast := Fin.sum_univ_castSucc W
    obtain ⟨x,hx,hAuth,_⟩ := ih (fun i => a i.castSucc) (fun i => W i.castSucc)
      (fun i => ha i.castSucc) (fun i => hW i.castSucc)
    change Authentic D hs hq x U at hAuth
    have hMul : IOf (∑ i, W i) = IOf U * IOf Vlast := by
      rw [sum_affine _ _ hW,Fin.prod_univ_castSucc,sum_affine m _ (fun i => hW i.castSucc)]
    have hn : IOf U * IOf Vlast ≠ ⊥ := hMul ▸ effectiveAffineIdeal_ne_bot _
    obtain ⟨out,_,p,_,_,hp,hfields,horder,hspan⟩ :=
      combine_exact D hs hq f hf shift x (a (Fin.last (m+1))) (IOf U) (IOf Vlast)
        hn hAuth.span (ha (Fin.last (m+1))).span
    refine ⟨p,?_,⟨hMul.symm ▸ hspan,?_⟩,fun _ => horder⟩
    · rw [run,hx,Option.bind_some,hp]
    · intro j
      rw [hfields,hSum,add_apply]
      exact congrArg₂ (·+·) (hAuth.sheets j) ((ha (Fin.last (m+1))).sheets j)

set_option maxHeartbeats 1800000 in
/-- Actual aggregate output feeds the unchanged terminal corrected-bank
preparation; inherited no-inert-support is used on precisely this sum. -/
theorem prepare_exact (prime : q.Prime) (hq3 : 3 ≤ q) (hsp : F.Splits)
    (f : DenseMaskRow K s) (hf : φ f = F) (shift : Fin q → ℕ)
    (m : ℕ) (a : Fin (m+1) → Packet K q) (W : Fin (m+1) → V)
    (ha : ∀ i, Authentic D hs hq (a i) (W i)) (hW : ∀ i p, 0 ≤ W i (.inl p))
    (hN : ∀ i, TerminalRoundedDenominator.NoInertSupport D (W i)) :
    let T : V := ∑ i, W i
    ∃ (p : Packet K q) (out : TerminalCorrectedBank.Packet K q
      (SignedOuterDenominatorCursor.cachedWidth p.width s shift)
      (p.width + (SignedOuterDenominatorCursor.cachedWidth p.width s shift + s)))
      (b : PreparedMergeBasis T),
      run f shift m a = some p ∧ Authentic D hs hq p T ∧
      TerminalCorrectedBank.prepare f D.zeta p.cols shift = some out ∧
      prepareReached f D.zeta shift m a = some ⟨p,out⟩ ∧
      φ out.denominator = TerminalRoundedDenominator.denominator T ∧
      (∀ j, ShiftPivot shift (DensePivotCancel.reveal (TerminalCorrectedBank.columns D.zeta out j)) j) ∧
      ∀ j, (b j).val = val (TerminalCorrectedBank.columns D.zeta out j) := by
  dsimp only
  obtain ⟨p,hp,hAuth,_⟩ := run_exact D hs hq f hf shift m a W ha hW
  have ht (r : P) : 0 ≤ (∑ i, W i) (.inl r) := by
    rw [sum_apply]
    exact Finset.sum_nonneg fun i _ => hW i r
  obtain ⟨out,_,b,hout,_,hDen,hPiv,hb⟩ :=
    TerminalCorrectedBank.prepare_exact D hs hq prime hq3 hsp (∑ i, W i)
      ht (TerminalRoundedDenominator.sum_noInert D W hN) p.cols hAuth.span shift f hf
  exact ⟨p,out,b,hp,hAuth,hout,by simp [prepareReached,hp,hout],hDen,hPiv,hb⟩

end
end PrimeFieldFactorization.RiemannRoch.TerminalDenseAggregate
