module

public import FactorizationAlgebra.RetainedMountedFirstLive

/-! A proof-only induction over the existing fixed-field owner
loop. It certifies the exact sealed cap vector without adding a
controller, a field transition or a runtime history. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedLiveCap

open MountedOwnerLoop (Banks Chart prepareReached reached resume first run)
open MountedOwnerSeal (aggregatePacket RoundedBank rounded_bank_unique)
open MountedOwnerTraverse (Captured)
open MountedOwnerLive (Live reached_live)

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s a : ℕ}
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "φ" => denseCertificatePolynomial

/-- Extending an observed prefix by one stage propagates its actual
failure or split, and otherwise consumes only its final sealed vector. -/
theorem append_one (c : Chart K n s a) (steps : ℕ) (seed : Banks K n s a) :
    resume c (steps+1) seed = (resume c steps seed).bind (fun
      | .inl stop => some (.inl stop)
      | .inr b => reached c b) := by
  induction steps generalizing seed with
  | zero =>
    rw [resume,resume,Option.bind_some]
    change _ = reached c seed
    cases h : reached c seed with
    | none => rfl
    | some r => cases r <;> rfl
  | succ j ih =>
    rw [resume,resume]
    cases h : reached c seed with
    | none => rfl
    | some r =>
      cases r with
      | inl stop => rfl
      | inr b => exact ih b

noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (owner : Fin a → K) (e : ↑F.roots.toFinset ≃ Fin a) (hp : (n+1).Prime)
local notation "Src" => (DenseReducedN4Leading.Input K Q a s × Captured K Q)

/-- Precisely the proof-side matches not supplied by numeric
frame preparation: a row on the represented previous divisor,
the literal width, finite and leading words, and the same capture. -/
def ReachedFrames (W : Fin a → V) (p : Fin a → Src) : Prop :=
  ∃ row : ∀ t : ↑F.roots.toFinset, PostFirstNormRows D hs owner (W (e t)),
    (∀ (t : ↑F.roots.toFinset) i, (row t).width i =
      MountedOwnerNormalize.profile (fun j => (p j).1) (e t) i) ∧
    (∀ (t : ↑F.roots.toFinset) r i, φ ((p (e t)).1.finite.finite r i) =
      postFirstN4FiniteFrame D hs owner hp (row t) r i) ∧
    (∀ t : ↑F.roots.toFinset, (p (e t)).1.leading = postFirstN4LeadingFrame D hs owner (row t)) ∧
    (∀ i, (p i).1.finite.rows = (p i).2.out.rows ∧
      MountedOwnerTraverse.Authentic D hs owner (W (e (e.symm i))) (row (e.symm i)) (p i).2)

def LiveBanks (b : Banks K n s a) (j : ℕ) : Prop :=
  ∃ W : Fin a → V,
    (∀ i, RoundedBank D hs hq (aggregatePacket (b i).2) (W i)) ∧
    Live D j (∑ i, W i)

/-- Only a genuinely observed, prepared strict prefix needs frame
authentication. Neither success of a preparation nor what its
shared selector or seal will return is assumed. -/
def FramesAlong (c : Chart K n s a) (seed : Banks K n s a) (steps : ℕ) : Prop :=
  ∀ j < steps, ∀ b : Banks K n s a, resume c j seed = some (.inr b) →
    ∀ W : Fin a → V, (∀ i, RoundedBank D hs hq (aggregatePacket (b i).2) (W i)) →
      ∀ p : Fin a → Src, prepareReached c b = some p → ReachedFrames D hs owner e hp W p

/-- An arithmetic provider may authenticate just one divisor
family on each observed prefix and its actual mounted packet.
Effectivity makes this witness identical to the carried one. -/
theorem framesAlong_of_exists (c : Chart K n s a) (seed : Banks K n s a) (steps : ℕ)
    (ready : ∀ j < steps, ∀ b : Banks K n s a, resume c j seed = some (.inr b) →
      ∀ p : Fin a → Src, prepareReached c b = some p →
        ∃ W : Fin a → V, (∀ i, RoundedBank D hs hq (aggregatePacket (b i).2) (W i)) ∧
          ReachedFrames D hs owner e hp W p) :
    FramesAlong D hs hq owner e hp c seed steps := by
  intro j hj b hb W hW p hp'
  obtain ⟨T,hT,hRows⟩ := ready j hj b hb p hp'
  have H : T = W := funext fun i => rounded_bank_unique D hs hq _ _ _ (hT i) (hW i)
  exact H ▸ hRows

set_option maxHeartbeats 2600000 in
/-- A successful existing numeric suffix returns an authentic cap
vector on the original labels. The initial proof certificate is
carried only by the induction, never passed to the numeric runner. -/
theorem resume_live (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (htr : F ≠ 1) (ho : Odd Q) (hsp : F.Splits) (start : Fin a)
    (he : ∀ t : ↑F.roots.toFinset, owner (e t) = t.val)
    (seed out : Banks K n s a) (base steps : ℕ)
    (hBase : LiveBanks D hs hq seed base)
    (hFrames : FramesAlong D hs hq owner e hp (Chart.mk F f D.zeta d D.alpha owner start port hn) seed steps)
    (hRun : resume (Chart.mk F f D.zeta d D.alpha owner start port hn) steps seed = some (.inr out)) :
    LiveBanks D hs hq out (base+steps) := by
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
      obtain ⟨W,hW,hLive⟩ := ih b hFrames' hPrefix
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
      obtain ⟨W',_,hBank',hLive'⟩ := reached_live D hs hq hp f owner start e hn port hf hv htr ho hsp
        he row b out p hPrep hPrior hWidths hFinite hLead auth hActual (base+j) hLive'
      exact ⟨W',fun i => (hBank' i).2.1,hLive'⟩

set_option maxHeartbeats 2200000 in
/-- Combine the actual first shared output and the exact fixed-field
suffix. At zero later rounds the first sealed vector is already
the cap vector, with no request for a succeeding frame. -/
theorem run_live [Fact (Nat.Prime (n+1))] (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (htr : F ≠ 1) (ho : Odd Q) (hsp : F.Splits) (hd : 1 ≤ d) (start : Fin a)
    (he : ∀ t : ↑F.roots.toFinset, owner (e t) = t.val)
    (hprod : F = ∏ i, (X-C (owner i)))
    (promise : ∀ t : ↑F.roots.toFinset, FirstMarkNormPromise D hs t)
    (later : ℕ) (out : Banks K n s a)
    (hFrames : ∀ seed, first (Chart.mk F f D.zeta d D.alpha owner start port hn) = some (.inr seed) →
      FramesAlong D hs hq owner e hp (Chart.mk F f D.zeta d D.alpha owner start port hn) seed later)
    (hRun : run (Chart.mk F f D.zeta d D.alpha owner start port hn) later = some (.inr out)) :
    LiveBanks D hs hq out (1+later) := by
  unfold run at hRun
  obtain ⟨init,hFirst,hTail⟩ := Option.bind_eq_some_iff.mp hRun
  cases init with
  | inl stop => cases hTail
  | inr seed =>
    obtain ⟨W,_,hBanks,hLive⟩ := MountedFirstLive.first_live D hs hq port hn f hf hv htr ho hsp hd
      owner start e he hprod hp promise seed hFirst
    exact resume_live D hs hq owner e hp port hn f hf hv htr ho hsp start he seed out 1 later
      ⟨W,fun i => (hBanks i).1,hLive⟩ (hFrames seed hFirst) hTail

end
end PrimeFieldFactorization.RiemannRoch.MountedLiveCap
