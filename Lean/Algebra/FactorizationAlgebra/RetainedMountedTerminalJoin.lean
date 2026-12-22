module

public import FactorizationAlgebra.RetainedMountedLiveCap
public import FactorizationAlgebra.RetainedSignedOuterNative

/-! The exact sealed cap vector enters the actual terminal aggregate,
corrected solver and returned outer seed. No subsequent stage runs. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedTerminalJoin

open MountedOwnerLoop (Banks Chart Stop)
open MountedOwnerSeal (RoundedBank shift aggregatePacket)
open SignedOuterDescent (Seed)
open MountedOwnerLive (Live live_principal_add)

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s a : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

def packets (banks : Banks K n s (a+1)) : Fin (a+1) → TerminalDenseAggregate.Packet K Q :=
  fun i => aggregatePacket (banks i).2

/-- Only the issued aggregate's own sheets and original columns
enter the solve and seed consumers. The corrected columns are
used by the solve, not substituted for the original bank. -/
def run (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (banks : Banks K n s (a+1)) :
    Option (Seed K Q) := do
  let ⟨p,corrected⟩ ← TerminalDenseAggregate.prepareReached f ζ (shift n d) a (packets banks)
  let sectionWord ← TerminalCorrectedBank.solve f d ζ corrected p.sheets
  (TerminalReturnSeed.consume f d ζ p.sheets sectionWord.value p.cols).map (fun out => ⟨_,out⟩)

/-- An absence or real early split bypasses terminal preparation.
The supplied reply is the output of the one owner loop. -/
def route (c : Chart K n s (a+1)) (seen : Option (MountedOwnerLoop.Reply K n s (a+1))) :
    Option (Stop K ⊕ Seed K Q) :=
  seen.bind fun
  | .inl stop => some (.inl stop)
  | .inr banks => (run c.cover c.d c.zeta banks).map Sum.inr

theorem route_ready (c : Chart K n s (a+1)) (banks : Banks K n s (a+1)) (seed : Seed K Q)
    (h : run c.cover c.d c.zeta banks = some seed) :
    route c (some (.inr banks)) = some (.inr seed) := by
  unfold route
  rw [Option.bind_some]
  change (run c.cover c.d c.zeta banks).map Sum.inr = _
  rw [h]
  rfl

noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F Q)
local notation "divisor" => coverPrincipalFinsupp D

abbrev cacheWidth (p : TerminalDenseAggregate.Packet K (n+1)) (s d : ℕ) :=
  SignedOuterDenominatorCursor.cachedWidth p.width s (shift n d)

abbrev denWidth (p : TerminalDenseAggregate.Packet K (n+1)) (s d : ℕ) :=
  p.width + (cacheWidth p s d + s)

set_option maxHeartbeats 2600000 in
/-- Terminal acquisition is derived from the exact rounded sources.
The allowance polynomial is one, but the selected word's solver
denominator is the actual, possibly nonunit orbit polynomial. -/
theorem run_exact (prime : (n+1).Prime) (hq3 : 3 ≤ Q) (hsp : F.Splits)
    (f : DenseMaskRow K s) (hf : φ f = F) (banks : Banks K n s (a+1))
    (W : Fin (a+1) → V) (hW : ∀ i, RoundedBank D hs hq (packets banks i) (W i)) :
    let A : V := ∑ i, W i
    ∃ (p : TerminalDenseAggregate.Packet K Q)
      (corrected : TerminalCorrectedBank.Packet K Q (cacheWidth p s d) (denWidth p s d))
      (selected : TerminalCorrectedBank.SectionPacket K Q (denWidth p s d))
      (seed : Seed K Q) (R : V) (g : Lˣ),
      TerminalDenseAggregate.prepareReached f D.zeta (shift n d) a (packets banks) = some ⟨p,corrected⟩ ∧
      TerminalDenseAggregate.Authentic D hs hq p A ∧
      TerminalCorrectedBank.solve f d D.zeta corrected p.sheets = some selected ∧
      selected.value.denominator = corrected.denominator ∧
      φ selected.value.denominator = TerminalRoundedDenominator.denominator A ∧
      mergeClearingPolynomial A = 1 ∧
      SignedOuterDenseNumerator.value F selected.value = (g : L) ∧
      run f d D.zeta banks = some seed ∧
      SignedOuterNative.TerminalRead D hs hq f A R seed g ∧
      SignedOuterAdvance.Authentic D hs hq R seed.packet ∧
      R = A + divisor g ∧ splitCoverDivisorDegree R = 0 := by
  dsimp only
  let A : V := ∑ i, W i
  have hFin (i : Fin (a+1)) : ∀ r : P, 0 ≤ W i (.inl r) := (hW i).uniform.choose_spec.2.2.1
  have hEff (r : P) : 0 ≤ A (.inl r) := by
    change 0 ≤ (∑ i, W i) (.inl r)
    rw [sum_apply]
    exact Finset.sum_nonneg fun i _ => hFin i r
  have hNo := TerminalRoundedDenominator.sum_noInert D W (fun i => (hW i).noInert)
  obtain ⟨p,corrected,b,_,hA,_,hPrep,hDen,hPiv,hB⟩ :=
    TerminalDenseAggregate.prepare_exact D hs hq prime hq3 hsp f hf (shift n d)
      a (packets banks) W (fun i => (hW i).auth) hFin (fun i => (hW i).noInert)
  have hSheets : p.sheets = SignedOuterInfinityMerge.sheets A := funext hA.sheets
  obtain ⟨selected,R,g,sel,hSolve,hD,hValue,hIssued,hSigned⟩ :=
    TerminalCorrectedBank.solve_issued D hs hq A hEff corrected b hB hDen (shift n d) hPiv f hf
  have hDen' := (congrArg φ hD).trans hDen
  obtain ⟨out,hConsume,_,_,hp,hOut⟩ :=
    TerminalReturnSeed.received_exact D hs hq prime hsp A R hEff hNo p.cols hA.span f hf b g hIssued
      selected.value hDen' hValue
  let seed : Seed K Q := ⟨_,out⟩
  have hRun : run f d D.zeta banks = some seed := by
    unfold run
    rw [hPrep]
    change (TerminalCorrectedBank.solve f d D.zeta corrected p.sheets).bind
      (fun r => (TerminalReturnSeed.consume f d D.zeta p.sheets r.value p.cols).map _) = _
    rw [hSheets,hSolve,Option.bind_some,hConsume]
    rfl
  have hDegree : splitCoverDivisorDegree R = 0 := by
    rw [hSigned,map_add,splitCoverDegree_principal,add_zero]
    change splitCoverDivisorDegree (∑ i, W i) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => (hW i).uniform.choose_spec.2.1
  refine ⟨p,corrected,selected,seed,R,g,hPrep,hA,hSheets.symm ▸ hSolve,hD,hDen',
    TerminalRoundedDenominator.allowancePolynomial_one A hEff,hValue,hRun,?_,hOut,hSigned,hDegree⟩
  exact ⟨⟨p.width,selected.width,denWidth p s d,p.cols,selected.value,out,hValue,hConsume,rfl⟩,
    ⟨b,sel,hIssued⟩,hp⟩

/-- The actual cap receipt supplies the rounded banks and proof-only
accumulator. The same terminal seed then carries the accumulator
at the same level through its one issued principal merge. -/
theorem cap_live (prime : (n+1).Prime) (hq3 : 3 ≤ Q) (hsp : F.Splits)
    (c : Chart K n s (a+1)) (hf : φ c.cover = F) (hd : c.d = d) (hz : c.zeta = D.zeta)
    (banks : Banks K n s (a+1)) (later : ℕ)
    (hCap : MountedOwnerLoop.run c later = some (.inr banks))
    (hLive : MountedLiveCap.LiveBanks D hs hq banks (1+later)) :
    ∃ (seed : Seed K Q) (A R : V) (g : Lˣ),
      route c (MountedOwnerLoop.run c later) = some (.inr seed) ∧
      SignedOuterNative.TerminalRead D hs hq c.cover A R seed g ∧
      SignedOuterAdvance.Authentic D hs hq R seed.packet ∧
      R = A + divisor g ∧ splitCoverDivisorDegree R = 0 ∧ Live D (1+later) R := by
  obtain ⟨W,hW,hL⟩ := hLive
  obtain ⟨_,_,_,seed,R,g,_,_,_,_,_,_,_,hRun,hRead,hAuth,hSigned,hDeg⟩ :=
    run_exact D hs hq prime hq3 hsp c.cover hf banks W hW
  have H : run c.cover c.d c.zeta banks = some seed := by rw [hd,hz]; exact hRun
  have hL' := live_principal_add D _ _ (1+later) g hL
  exact ⟨seed,∑ i, W i,R,g,hCap ▸ route_ready c banks seed H,hRead,hAuth,hSigned,hDeg,hSigned.symm ▸ hL'⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedTerminalJoin
