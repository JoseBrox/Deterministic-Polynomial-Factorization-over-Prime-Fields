module

public import FactorizationAlgebra.RetainedMountedLiveCap

/-! The original owners carry different divisors but the same single
infinity seed. Their individual certificates are proof-only; the
owner loop, observed edges and real retained banks are unchanged. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedIndividualLive

open MountedOwnerLoop (Banks Chart prepareReached reached resume first run)
open MountedOwnerSeal (aggregatePacket RoundedBank)
open MountedOwnerLive (Live LiveAt live_edge reached_live)
open MountedLiveCap (FramesAlong LiveBanks append_one)
open MountedOwnerTraverse (Captured)

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s a : ℕ}
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
local notation "φ" => denseCertificatePolynomial
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (owner : Fin a → K) (e : ↑F.roots.toFinset ≃ Fin a) (hp : (n+1).Prime)
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

/-- Each real first ramification lift maps to one infinity seed,
not to the sum of all owners' seeds. -/
theorem reference_initial (t : ↑F.roots.toFinset) :
    LiveAt D (terminalInfinitySeed D) 0 (firstMarkReferenceDividend D hs t) := by
  refine ⟨1,?_⟩
  change coverPrincipalFinsupp D (1 : Lˣ) =
    λ₀ (firstMarkReferenceDividend D hs t) - terminalInfinitySeed D
  rw [firstMarkReferenceDividend, firstRamificationLift_lambda D hs t.val (firstMarkReferenceRoot D t),
    sub_self]
  exact congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom D).map_one)

theorem first_edge (t : ↑F.roots.toFinset) (W : V) (u : Lˣ)
    (edge : firstMarkReferenceDividend D hs t = λ₀ W + coverPrincipalFinsupp D u) :
    LiveAt D (terminalInfinitySeed D) 1 W :=
  (live_edge D _ _ W 0 u edge).mp (reference_initial D hs t)

/-- All certificates refer to the same actual rounded bank family.
The sum certificate is kept for the existing terminal route but does
not supply nor replace any of the individual certificates. -/
def IndividualBanks (b : Banks K n s a) (j : ℕ) : Prop :=
  ∃ W : Fin a → V,
    (∀ i, RoundedBank D hs hq (aggregatePacket (b i).2) (W i)) ∧
    Live D j (∑ i, W i) ∧ ∀ i, LiveAt D (terminalInfinitySeed D) j (W i)

set_option maxHeartbeats 2600000 in
/-- Transport each individual witness through precisely the signed edge
from the observed predecessor and successor banks, in owner order. -/
theorem resume_individual (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (htr : F ≠ 1) (ho : Odd Q) (hsp : F.Splits) (start : Fin a)
    (he : ∀ t : ↑F.roots.toFinset, owner (e t) = t.val)
    (seed out : Banks K n s a) (base steps : ℕ)
    (hBase : IndividualBanks D hs hq seed base)
    (hFrames : FramesAlong D hs hq owner e hp (Chart.mk F f D.zeta d D.alpha owner start port hn) seed steps)
    (hRun : resume (Chart.mk F f D.zeta d D.alpha owner start port hn) steps seed = some (.inr out)) :
    IndividualBanks D hs hq out (base+steps) := by
  let c : Chart K n s a := Chart.mk F f D.zeta d D.alpha owner start port hn
  change FramesAlong D hs hq owner e hp c seed steps at hFrames
  change resume c steps seed = some (.inr out) at hRun
  induction steps generalizing out with
  | zero =>
    have H := Sum.inr.inj (Option.some.inj hRun)
    subst out
    simpa only [Nat.add_zero] using hBase
  | succ j ih =>
    rw [append_one] at hRun
    obtain ⟨received,hPrefix,hStep⟩ := Option.bind_eq_some_iff.mp hRun
    cases received with
    | inl stop => cases hStep
    | inr b =>
      have hFrames' : FramesAlong D hs hq owner e hp c seed j := by
        intro k hk
        exact hFrames k (Nat.lt_trans hk (Nat.lt_succ_self j))
      obtain ⟨W,hW,hLive,hEach⟩ := ih b hFrames' hPrefix
      have hActual : reached c b = some (.inr out) := hStep
      unfold reached at hStep
      obtain ⟨p,hPrep,_⟩ := Option.bind_eq_some_iff.mp hStep
      obtain ⟨row,hWidths,hFinite,hLead,auth⟩ :=
        hFrames j (Nat.lt_succ_self j) b hPrefix W hW p hPrep
      have hPrior (i : Fin a) :
          TerminalDenseAggregate.Authentic D hs hq (aggregatePacket (b i).2) (W (e (e.symm i))) := by
        simpa only [Equiv.apply_symm_apply] using (hW i).auth
      have hLive' : Live D (base+j) (∑ i, W (e (e.symm i))) := by
        simpa only [Equiv.apply_symm_apply] using hLive
      obtain ⟨W',unit,hBank',hLive'⟩ := reached_live D hs hq hp f owner start e hn port hf hv htr ho hsp
        he row b out p hPrep hPrior hWidths hFinite hLead auth hActual (base+j) hLive'
      refine ⟨W',fun i => (hBank' i).2.1,hLive',fun i => ?_⟩
      have prior : LiveAt D (terminalInfinitySeed D) (base+j) (W (e (e.symm i))) := by
        simpa only [Equiv.apply_symm_apply] using hEach i
      exact (live_edge D _ _ _ (base+j) (unit i) (hBank' i).2.2.2).mp prior

set_option maxHeartbeats 2200000 in
/-- After the first real shared round, transport the individual
certificates through the observed fixed-field suffix. At manuscript
level ℓ = 3 + later the certificate index 1 + later is ℓ − 2. -/
theorem run_individual [Fact (Nat.Prime (n+1))] (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (htr : F ≠ 1) (ho : Odd Q) (hsp : F.Splits) (hd : 1 ≤ d) (start : Fin a)
    (he : ∀ t : ↑F.roots.toFinset, owner (e t) = t.val)
    (hprod : F = ∏ i, (X-C (owner i)))
    (promise : ∀ t : ↑F.roots.toFinset, FirstMarkNormPromise D hs t)
    (later : ℕ) (out : Banks K n s a)
    (hFrames : ∀ seed, first (Chart.mk F f D.zeta d D.alpha owner start port hn) = some (.inr seed) →
      FramesAlong D hs hq owner e hp (Chart.mk F f D.zeta d D.alpha owner start port hn) seed later)
    (hRun : run (Chart.mk F f D.zeta d D.alpha owner start port hn) later = some (.inr out)) :
    IndividualBanks D hs hq out (1+later) := by
  unfold run at hRun
  obtain ⟨init,hFirst,hTail⟩ := Option.bind_eq_some_iff.mp hRun
  cases init with
  | inl stop => cases hTail
  | inr seed =>
    obtain ⟨W,old,hBanks,hLive⟩ := MountedFirstLive.first_live D hs hq port hn f hf hv htr ho hsp hd
      owner start e he hprod hp promise seed hFirst
    exact resume_individual D hs hq owner e hp port hn f hf hv htr ho hsp start he seed out 1 later
      ⟨W,fun i => (hBanks i).1,hLive,
        fun i => first_edge D hs (e.symm i) (W i) (old i).unit (hBanks i).2.2.1⟩ (hFrames seed hFirst) hTail

omit [DecidableEq K] in
/-- A consumer can name its already-authenticated divisor for a
specific original slot. Uniqueness forces the same divisor that the
induction used, so neither a new history nor a different W is needed. -/
theorem scheduled_owner (b : Banks K n s a) (later ℓ : ℕ) (hLevel : ℓ = 3+later)
    (hLive : IndividualBanks D hs hq b (1+later)) (i : Fin a) (U : V)
    (obs : RoundedBank D hs hq (aggregatePacket (b i).2) U) :
    LiveAt D (terminalInfinitySeed D) (ℓ-2) U := by
  obtain ⟨W,hW,_,hEach⟩ := hLive
  have H := MountedOwnerSeal.rounded_bank_unique D hs hq _ _ _ (hW i) obs
  have hIdx : ℓ-2 = 1+later := by omega
  rw [hIdx,← H]
  exact hEach i

end
end PrimeFieldFactorization.RiemannRoch.MountedIndividualLive
