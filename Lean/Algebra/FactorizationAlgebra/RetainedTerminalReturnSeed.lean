module

public import FactorizationAlgebra.RetainedTerminalCorrectedBank
public import FactorizationAlgebra.RetainedSignedOuterAdvance
public import FactorizationAlgebra.RetainedDenseReducedSeed

/-! The terminal selected section starts the signed outer recurrence.
Its actual numerator multiplies each original aggregate column once.
Division is by the same issued denominator, and the original signed
terminal infinity coordinates are added without a deck difference. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.TerminalReturnSeed

variable {K : Type} [Field K] [DecidableEq K] {n a s r e : ℕ}
local notation "J" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

abbrev width (r a s e : ℕ) := max (r+(a+s)) e

/-- Only q actual product columns, in the original aggregate order.
No complementary product is recomputed for the returned ideal. -/
def divide (f : DenseMaskRow K s) (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e)
    (left : J → DensePivotCancel.Rows K (n+1) a) :
    J → J → DenseMaskRow K (width r a s e) × DenseMaskRow K (width r a s e) :=
  signedOuterDenseDivCells (SignedOuterDenominatorCursor.padRow pkt.denominator _)
    (fun i => DenseOrbitStage.pad (SignedOuterReturnBank.scaledRows f pkt.rows left i) _)

def quotient (f : DenseMaskRow K s) (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e)
    (left : J → DensePivotCancel.Rows K (n+1) a) (i : J) : DensePivotCancel.Rows K (n+1) (width r a s e) :=
  fun j => (divide f pkt left i j).1

/-- A zero starting vector makes the existing bounded scan return
the fraction orders themselves. Then add the terminal input sheets
literally, not their signed difference. -/
def sheets (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (old : J → ℤ)
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e) : Option (Vector ℤ (n+1)) :=
  (SignedOuterReturnSheets.scan f d ζ (fun _ => 0) pkt).map fun ords =>
    Vector.ofFn fun j : J => old j + ords[j.val]

/-- Consume an already issued section. One q-column reduction uses
the original power-basis weights; no selector occurs in this caller. -/
def consume (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (old : J → ℤ)
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e)
    (left : J → DensePivotCancel.Rows K (n+1) a) :
    Option (SignedOuterReturnSheets.Next K (n+1) (width r a s e+n*d)) :=
  match DenseReducedSeed.run (quotient f pkt left) (fun j => j.val*d) (n*d) with
  | .guard _ _ | .fuel _ => none
  | .done bank _ => (sheets f d ζ old pkt).map fun v => ⟨bank,v⟩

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
local notation "ρ" => splitInfinity_primitive D
local notation "β" => affineMonomialBasis D.zeta ρ hq hs.squarefree
local notation "read" => SignedOuterReturnBank.readColumn D hs hq
local notation "IOf" => fun (W : V) => effectiveAffineIdeal (roundedOrbitExponents W)
local notation "pspan" => fun (c : A) => (Ideal.span {algebraMap A B c} : Ideal B)
local notation "finIn" => fun (W : V) => -preparedPrincipalFinite W

local instance terminalReturnDedekind : IsDedekindDomain B :=
  integralClosure.isDedekindDomain A (RatFunc K) L

/-- The selected packet's numerator and denominator cancel the
corrected ideal exactly. No fresh representative is chosen. -/
theorem return_product (prime : Nat.Prime (n+1)) (hsp : F.Splits)
    (W R : V) (hf : ∀ p : P, 0 ≤ W (.inl p))
    (hNo : TerminalRoundedDenominator.NoInertSupport D W)
    (b : PreparedMergeBasis W) (g : Lˣ)
    {sel : CoeffIndex (correctedIdealMeetWidth D ρ hq hs.squarefree (finIn W) b
      (mergeInfinityRequirement W)) → K}
    (hi : runPreparedMergeIssued D ρ hq hs.squarefree W b = some (R,g,sel))
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e)
    (hden : φ pkt.denominator = TerminalRoundedDenominator.denominator W)
    (hv : SignedOuterDenseNumerator.value F pkt = (g : L)) :
    pspan (φ pkt.denominator) * IOf R = (Ideal.span {read pkt.rows}) * IOf W := by
  let C := correctedAffineIdeal (finIn W)
  have hc : C * IOf W = pspan (φ pkt.denominator) := by
    have H := TerminalCorrectedBank.corrected_eq_onceDeck D hs hq prime hsp W hf hNo
    change C = _ at H
    rw [H,mul_comm]
    have hstep : IOf W * retainedDeckIdeal D (carriedNormPrefixIdeal D (IOf W) (n+1-1)) =
        carriedNormPrefixIdeal D (IOf W) (n+1) := by simp [carriedNormPrefixIdeal]
    rw [hstep,hden]
    exact (TerminalRoundedDenominator.denominator_principal D hs hq prime hsp W hf hNo).2
  have H := SignedOuterReturnIdeal.packet_colon_product D hs hq W b hi pkt hden hv
  have hExp : terminalAffineExp R = roundedOrbitExponents R := by
    ext p
    rfl
  change C * effectiveAffineIdeal (terminalAffineExp R) = Ideal.span {read pkt.rows} at H
  rw [hExp] at H
  calc
    _ = (C * IOf W) * IOf R := by rw [hc]
    _ = (C * IOf R) * IOf W := by ac_rfl
    _ = _ := by rw [H]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem base_injective : Function.Injective (algebraMap A B) := by
  intro x y he
  apply sub_eq_zero.mp
  by_contra hn
  apply (basePolynomial_map_ne_zero (F := F) (q := (n+1)) hn)
  change algebraMap A L (x-y) = 0
  rw [IsScalarTower.algebraMap_apply A B L,map_sub,he,sub_self,map_zero]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem scaled_span (x : B) (I : Ideal B) (b : J → B)
    (h : Submodule.span A (Set.range b) = I.restrictScalars A) :
    Submodule.span A (Set.range fun i => x*b i) = ((Ideal.span {x})*I).restrictScalars A := by
  let f : B →ₗ[A] B := LinearMap.mulLeft A x
  change Submodule.span A (Set.range (f ∘ b)) = _
  rw [Set.range_comp,← Submodule.map_span,h]
  ext y
  rw [Submodule.mem_map]
  change (∃ z, z ∈ I ∧ x*z = y) ↔ y ∈ Ideal.span {x} * I
  exact Ideal.mem_span_singleton_mul.symm

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- Literal coefficientwise exact division of all q homogeneous
columns, including zero rows; no equality of lattices is an input
except the proved return-product identity on the same section. -/
theorem quotient_exact (f : DenseMaskRow K s) (hF : φ f = F)
    (W R : V) (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e)
    (left : J → DensePivotCancel.Rows K (n+1) a)
    (ha : Submodule.span A (Set.range fun i => read (left i)) = (IOf W).restrictScalars A)
    (hm : (φ pkt.denominator).Monic)
    (hReturn : pspan (φ pkt.denominator) * IOf R = (Ideal.span {read pkt.rows}) * IOf W) :
    (∀ i j, (divide f pkt left i j).2 = fun _ => 0) ∧
      (∀ i, algebraMap A B (φ pkt.denominator) * read (quotient f pkt left i) =
        read (SignedOuterReturnBank.scaledRows f pkt.rows left i)) ∧
      Submodule.span A (Set.range fun i => read (quotient f pkt left i)) = (IOf R).restrictScalars A := by
  let c := SignedOuterDenominatorCursor.padRow pkt.denominator (width r a s e)
  let G := fun i => DenseOrbitStage.pad (SignedOuterReturnBank.scaledRows f pkt.rows left i) (width r a s e)
  have hc : φ c = φ pkt.denominator := SignedOuterDenominatorCursor.padRow_exact _ (le_max_right _ _)
  have hG (i : J) : read (G i) = read pkt.rows * read (left i) := by
    change (β).equivFun.symm (DensePivotCancel.reveal (G i)) = _
    rw [DenseOrbitStage.pad_exact _ (le_max_left _ _)]
    exact SignedOuterReturnBank.mul_value D hs hq f hF pkt.rows (left i)
  have Hspan : Submodule.span A (Set.range (signedOuterDenseColumn (β) G)) =
      (pspan (φ c) * IOf R).restrictScalars A := by
    have Hval : signedOuterDenseColumn (β) G = fun i => read pkt.rows * read (left i) :=
      funext hG
    rw [Hval,hc,hReturn]
    exact scaled_span (read pkt.rows) _ _ ha
  have H := signedOuterDenseDivide_span (β) c (hc ▸ hm)
    (base_injective (F := F) (n := n)) G (IOf R) Hspan
  refine ⟨H.1,fun i => ?_,H.2.2⟩
  have E := H.2.1 i
  rw [hc] at E
  have Hpad : signedOuterDenseColumn (β) G i =
      read (SignedOuterReturnBank.scaledRows f pkt.rows left i) := by
    change (β).equivFun.symm (DensePivotCancel.reveal (G i)) = _
    rw [DenseOrbitStage.pad_exact _ (le_max_left _ _)]
    rfl
  exact E.trans Hpad

include hs hq in
/-- The same fraction adds its exact infinity orders to W, which
is the terminal target itself, not W−σW. -/
theorem sheets_exact (f : DenseMaskRow K s) (hF : φ f = F)
    (W R : V) (g : Lˣ) (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e)
    (hden : φ pkt.denominator ≠ 0) (hv : SignedOuterDenseNumerator.value F pkt = (g : L))
    (hR : R = W + coverPrincipalFinsupp D g) :
    sheets f d D.zeta (SignedOuterInfinityMerge.sheets W) pkt =
      some (Vector.ofFn (SignedOuterInfinityMerge.sheets R)) := by
  have hn : SignedOuterDenseNumerator.value F pkt ≠ 0 := hv.symm ▸ g.ne_zero
  rw [sheets,SignedOuterReturnSheets.scan_exact D hs hq f hF _ pkt hden hn,Option.map_some]
  congr 1
  apply congrArg Vector.ofFn
  funext j
  simp only [Vector.getElem_ofFn,SignedOuterInfinityMerge.signedSheets,sub_self,zero_add,hv]
  change W (.inr j) + coverInfinityOrder D j (g : L) = R (.inr j)
  rw [hR,add_apply,coverPrincipalFinsupp_apply,coverPrincipalCoeff]

set_option maxHeartbeats 2600000 in
/-- The exact terminal R from the same issued section starts the
first regular outer call, with all q ordered slots and actual signed
sheets. No solve or traversal of the orbit prefix occurs here. -/
theorem received_exact (prime : Nat.Prime (n+1)) (hsp : F.Splits)
    (W R : V) (hf : ∀ p : P, 0 ≤ W (.inl p))
    (hNo : TerminalRoundedDenominator.NoInertSupport D W)
    (left : J → DensePivotCancel.Rows K (n+1) a)
    (ha : Submodule.span A (Set.range fun i => read (left i)) = (IOf W).restrictScalars A)
    (f : DenseMaskRow K s) (hF : φ f = F)
    (b : PreparedMergeBasis W) (g : Lˣ)
    {sel : CoeffIndex (correctedIdealMeetWidth D ρ hq hs.squarefree (finIn W) b
      (mergeInfinityRequirement W)) → K}
    (hi : runPreparedMergeIssued D ρ hq hs.squarefree W b = some (R,g,sel))
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e)
    (hden : φ pkt.denominator = TerminalRoundedDenominator.denominator W)
    (hv : SignedOuterDenseNumerator.value F pkt = (g : L)) :
    ∃ (out : SignedOuterReturnSheets.Next K (n+1) _),
      consume f d D.zeta (SignedOuterInfinityMerge.sheets W) pkt left = some out ∧
      (∀ i j, (divide f pkt left i j).2 = fun _ => 0) ∧
      out.bank.loaded = n+1 ∧
      (∀ j, ShiftPivot (fun i => i.val*d) (DensePivotIdeal.bankColumn out.bank j) j) ∧
      SignedOuterAdvance.Authentic D hs hq R out := by
  obtain ⟨_,hRep,_,_,hfin⟩ := runPreparedMergeIssued_read D ρ hq hs.squarefree W b hi
  have hm : (φ pkt.denominator).Monic := hden ▸ (affineNegativeDenominator_clears (finIn W)).1
  obtain ⟨hRem,_,hqspan⟩ := quotient_exact D hs hq f hF W R pkt left ha hm
    (return_product D hs hq prime hsp W R hf hNo b g hi pkt hden hv)
  have hShift (i : J) : i.val*d ≤ n*d :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)
  obtain ⟨bank,cr,hRun,hl,hPiv,bc,hbv⟩ := DenseReducedSeed.ordered_seed D hs hq
    (IOf R) (effectiveAffineIdeal_ne_bot _) (quotient f pkt left) (n*d) hShift hqspan
  let out : SignedOuterReturnSheets.Next K (n+1) _ :=
    ⟨bank,Vector.ofFn (SignedOuterInfinityMerge.sheets R)⟩
  have hOut : consume f d D.zeta (SignedOuterInfinityMerge.sheets W) pkt left = some out := by
    rw [consume,hRun,sheets_exact D hs hq f hF W R g pkt hm.ne_zero hv hRep]
    rfl
  refine ⟨out,hOut,hRem,hl,hPiv,⟨hfin,?_,?_⟩⟩
  · intro j
    simp [out,SignedOuterInfinityMerge.sheets]
  · change Submodule.span A (Set.range fun j => read (SignedOuterSeed.rows bank j)) = _
    simp only [SignedOuterReturnBank.readColumn,SignedOuterSeed.rows_read,← hbv]
    exact DenseOrbitStage.span_basis_values _ bc

end
end PrimeFieldFactorization.RiemannRoch.TerminalReturnSeed
