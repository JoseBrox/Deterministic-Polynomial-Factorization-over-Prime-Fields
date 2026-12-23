module

public import FactorizationAlgebra.RetainedPrimaryPlateauHistory

/-! The selected order and all off-mark zeros are read from one actual
signed seal. At a literal plateau that same certificate supplies the
branch condition of the unchanged reached issuance. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SealedMarkedOrders
noncomputable section

open MountedOwnerSeal (BankExact RoundedBank aggregatePacket)
open FinishedFieldHandoff (Finished)
open PrimaryReachedOwner (Tower Old Next scalar)
open PrimaryReachedDrive (Issued Slot)
open PrimaryCoefficientHandoff (depth advance advance_same)

section Seal

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s l u m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
local notation "IX" => Fin Q × Fin Q

/-- The selected multiplicity is the stored nonnegative padding.
Every other original ramification center has exact order zero. -/
def Exact (hs : F.Separable) (b : Finished K Q u s) (W : V) : Prop :=
  ∀ (x : K) (hx : F.IsRoot x),
    W (.inl (markedAffineCenter (q := Q) hs x hx)) = if x = b.selected then (b.r : ℤ) else 0

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

/-- In the adaptation identity use the actual returned W itself:
the observed signed edge already says U − div(h) = λ W. -/
theorem of_lift (t : F.roots.toFinset) (f : DenseMaskRow K s)
    (w : IX → ℕ) (data : MountedOwnerWrap.Received K n s l F w (MountedOwnerSeal.shift n d))
    (cell : MountedOwnerSeal.Sealed K n s l d F w) (U W : V) (h : Lˣ)
    (hBank : BankExact D hs hq f t U W h w data cell)
    (hSigned : U = lam W + divisor h)
    (hLift : W = postNormLift D hq (splitInfinity_primitive D) hs t.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) U h) :
    Exact hs cell.2 W := by
  obtain ⟨_,_,_,_,hMark,hr,_,_,_,_,_⟩ := hBank
  have had : U - divisor h = lam W := by rw [hSigned,add_sub_cancel_right]
  have hR : (cell.2.r : ℤ) = nextNormRoundingMultiplicity
      (postNormOrbitMaximum D (U-divisor h)) := by
    rw [hr, Int.toNat_of_nonneg ((nextNormRoundingMultiplicity_range (Nat.succ_pos n) _).1)]
  intro x hx
  have H := nextNorm_round_order D hs hq t.val x
    ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) hx U h W had
  rw [← hLift] at H
  rw [H,hMark,hR]

/-- At the first seal the actual reference step already gives the
literal lift and its very same selected function. -/
theorem first (port : RetainedScalarRootPort K Q)
    (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j))) (hp : Nat.Prime Q)
    (t : F.roots.toFinset) (f : DenseMaskRow K s)
    (w : IX → ℕ) (data : MountedOwnerWrap.Received K n s l F w (MountedOwnerSeal.shift n d))
    (cell : MountedOwnerSeal.Sealed K n s l d F w) (W : V) (old : FirstMarkRootedN4Result K L n m)
    (hStep : runFirstMarkPostNorm D hs hq port tp hprod hp t = some (old,W))
    (hBank : BankExact D hs hq f t (firstMarkReferenceDividend D hs t) W old.unit w data cell)
    (hSigned : firstMarkReferenceDividend D hs t = lam W + divisor old.unit) :
    Exact hs cell.2 W := by
  have hLift : W = firstMarkReferenceRound D hs hq t old.unit := by
    obtain ⟨o,_,he⟩ := Option.map_eq_some_iff.mp hStep
    obtain ⟨ho,hw⟩ := Prod.mk.inj he
    subst o
    exact hw.symm
  exact of_lift D hs hq t f w data cell _ W old.unit hBank hSigned hLift

/-- At an ordinary seal the old row and its same selected signed step
give the orders of the actual retained bank. No solver is invoked. -/
theorem reached (tp : Fin m → K) (hp : Nat.Prime Q)
    (t : F.roots.toFinset) (f : DenseMaskRow K s)
    (w : IX → ℕ) (data : MountedOwnerWrap.Received K n s l F w (MountedOwnerSeal.shift n d))
    (cell : MountedOwnerSeal.Sealed K n s l d F w) (U W : V) (h : Lˣ)
    (row : PostFirstNormRows D hs tp U)
    (hStep : runPostFirstNormStep D hs hq tp hp t row = some (W,h))
    (hBank : BankExact D hs hq f t U W h w data cell)
    (hSigned : U = lam W + divisor h) :
    Exact hs cell.2 W := by
  obtain ⟨h',_,he⟩ := Option.map_eq_some_iff.mp hStep
  have hh : h' = h := congrArg Prod.snd he
  subst h'
  exact of_lift D hs hq t f w data cell U W h hBank hSigned (congrArg Prod.fst he).symm

end Seal

section Plateau

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "A[" v "]" => PrimaryBinomialField.At (n+1) v T.omega

local instance orderAtField (v : ℕ) : Field (PrimaryBinomialField.At (n+1) v T.omega) :=
  PrimaryBinomialField.field T.prime (fun h => (by decide : ¬ Odd 2) (h ▸ T.odd))
    (PrimaryBinomialField.exponent_pos T.prime T.primitive) T.full v
local instance orderAtDecEq (v : ℕ) : DecidableEq (PrimaryBinomialField.At (n+1) v T.omega) :=
  Classical.decEq _

variable {v w : ℕ} {P : (PrimaryBinomialField.At (n+1) v T.omega)[X]}
variable {F : (PrimaryBinomialField.At (n+1) w T.omega)[X]} {u s : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial P (n+1)))]
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (PrimaryBinomialField.At (n+1) w T.omega)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (PrimaryBinomialField.At (n+1) w T.omega)) (CoverFunctionField F (n+1))]
local notation "step" le => AlgHom.toRingHom (advance Q v w T.omega le)

/-- At equal depth there is just one divisor and one original mark.
Transport the exact selected and off-selected orders by its literal cast. -/
theorem indexed (hs₀ : P.Separable) (hs : F.Separable) (hle : v ≤ w) (he : w = v)
    (hP : P.map (step hle) = F)
    (b : Finished A[v] Q u s) (W : SplitCoverDivisor P Q) (hOrders : Exact hs₀ b W)
    (x : A[w]) (hx : F.IsRoot x) :
    let U := PrimaryPlateauHistory.indexedDividend T hle he hP W
    U (.inl (markedAffineCenter (q := Q) hs x hx)) =
      if x = (step hle) b.selected then (b.r : ℤ) else 0 := by
  subst w
  have hm : (advance Q v v T.omega hle).toRingHom = RingHom.id A[v] := by
    rw [advance_same]
    rfl
  have hf : P = F := by simpa only [hm,Polynomial.map_id] using hP
  cases hf
  dsimp only [PrimaryPlateauHistory.indexedDividend]
  simpa only [cast_eq,hm,RingHom.id_apply] using hOrders x hx

end Plateau

section Issue

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "K" => Old T
local notation "K'" => Next T
local notation "Q" => (n+1)
local instance sealedOldDecEq : DecidableEq K := Classical.decEq _
local instance sealedNewDecEq : DecidableEq K' := Classical.decEq _
variable {P : (Old T)[X]} {F : (Next T)[X]} {d u s m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial P (n+1)))]
variable [IsGalois (RatFunc (Old T)) (CoverFunctionField P (n+1))]
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D₀ : SplitKummerInfinityData P (n+1) d) (D : SplitKummerInfinityData F (n+1) d)
variable (hs₀ : P.Separable) (hs : F.Separable)
variable (hq₀ : ((n+1 : ℕ) : Old T) ≠ 0) (hq : ((n+1 : ℕ) : Next T) ≠ 0)

/-- Issue on the same retained plateau bank. Its old genuine marked
orders replace the separately supplied next-field off-selected
condition. The cofactor and orbit hypotheses are unchanged. -/
theorem issue_from_orders (he : depth p Q (ell+1) = depth p Q ell)
    (hP : P.map (scalar T) = F) (hz : scalar T D₀.zeta = D.zeta)
    (b : Finished K Q u s) (W : SplitCoverDivisor P Q)
    (hBank : RoundedBank D₀ hs₀ hq₀ (aggregatePacket b) W)
    (hOrders : Exact hs₀ b W)
    (hCover : denseCertificatePolynomial b.cover = P) (hDeck : b.zeta = D₀.zeta) (hd : b.d = d)
    (hpiv : ∀ i : Fin Q, ShiftPivot (fun j : Fin Q => j.val*b.d) (DensePivotIdeal.bankColumn b.seed i) i)
    (hsp : F.Splits) (tp : Fin m → K')
    (j : K[X]) (hj : j.eval b.selected ≠ 0)
    (hOrbit : postNormPrefix D (PrimaryPlateauHistory.retainedDividend T he hP W) Q =
      coverPrincipalFinsupp D (Units.mk0
        (coverPolynomial F Q ((j*(X-C b.selected)^b.r).map (scalar T)))
        (basePolynomial_map_ne_zero (PrimaryReachedOwner.orbit_word_nonzero T b j hj)))) :
    ∃ I : Issued T D hs hq b (PrimaryPlateauHistory.retainedDividend T he hP W) tp, I.geom = j := by
  apply PrimaryPlateauHistory.issue_from_retained T D₀ D hs₀ hs hq₀ hq he hP hz
    b W hBank hCover hDeck hd hpiv hsp tp j hj hOrbit
  intro i hi hne
  have H := indexed T hs₀ hs (by rw [he]) he hP b W hOrders (tp i) hi
  change (PrimaryPlateauHistory.retainedDividend T he hP W)
    (.inl (markedAffineCenter (q := Q) hs (tp i) hi)) =
      (if tp i = scalar T b.selected then (b.r : ℤ) else 0) at H
  exact H.trans (ite_eq_right hne)

end Issue
end
end PrimeFieldFactorization.RiemannRoch.SealedMarkedOrders
