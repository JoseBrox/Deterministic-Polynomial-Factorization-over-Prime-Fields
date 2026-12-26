module

public import FactorizationAlgebra.RetainedPrimaryReachedNative
public import FactorizationAlgebra.RetainedMountedS2Join
public import FactorizationAlgebra.RetainedIssuedPowerPreflight

/-! Feed the literal primary chart's terminal reply to the existing
terminal acquisition. The live proof follows its same selected signed
edges; it does not run the old fixed-field loop. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryTerminal
noncomputable section

open MountedOwnerTraverse (Captured)
open MountedOwnerLoop (Banks Chart)
open SignedOuterDescent (Seed)
open PrimaryReachedOwner (Tower Old Next)
open PrimaryReachedDrive (Slot windowCap)

section Seed

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s a : ℕ}
variable {source : Fin (a+1) → Captured K (n+1)}

/-- Only the actual terminal cells feed the merge/section solve;
early, empty and ordinary replies are not renamed terminal. -/
def seedOf (f : DenseMaskRow K s) (ζ : K) :
    MountedOwnerSeal.Reply K n s (a+1) d F source → Option (Seed K (n+1))
  | .terminal _ _ _ _ cells =>
    MountedTerminalJoin.run f d ζ (fun i => ⟨_,(cells i).2⟩)
  | _ => none

end Seed

section Live

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "K" => Next T
local notation "Q" => (n+1)
local notation "m₀" F => ((n+1)-1)*Nat.factorization (Polynomial.natDegree F) (n+1)
local instance terminalDecEq : DecidableEq (Next T) := Classical.decEq _
variable {F : (Next T)[X]} {d s a : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q

set_option maxHeartbeats 1500000 in
/-- The sealed terminal vector uses the exact selected per-owner
correction of the observed call. The same vector produces the
terminal seed and retains its exact signed edges and cap index.
The outer seed does not require the separate signed history used by S2. The terminal tag and the actual window guard
force equality with the cap read from the original cover word.
Nothing here creates a norm or a signed history
for an unobserved chart. -/
theorem seed_of_observed (f : DenseMaskRow K s) (hf : denseCertificatePolynomial f = F)
    (hsp : F.Splits) (hWindow : 3 ≤ ell+1 ∧ ell+1 ≤ windowCap T f)
    (tp : Fin (a+1) → K) (e : ↑F.roots.toFinset ≃ Fin (a+1)) (W : Fin (a+1) → V)
    (rows : ∀ t : ↑F.roots.toFinset, PostFirstNormRows D hs tp (W (e t)))
    (start : Fin (a+1)) (pre : Fin (a+1) → Slot K n s (a+1))
    (w : Fin Q × Fin Q → ℕ) (free checks : ℕ)
    (cells : ∀ i, MountedOwnerSeal.Sealed K n s (pre i).2.v d F w)
    (obs : MountedOwnerSeal.Observed D hs hq tp T.prime rows T.prime.one_lt f tp start
      (fun i => (pre i).1) e (fun i => (pre i).2) (ell+1) (windowCap T f)
      (.terminal (ell+1) w free checks cells)) :
    ∃ (W' : Fin (a+1) → V) (u : Fin (a+1) → Lˣ) (seed : Seed K Q) (R : V) (g : Lˣ),
      (∀ i, runPostFirstNormStep D hs hq tp T.prime (e.symm i) (rows (e.symm i)) = some (W' i,u i) ∧
        (cells i).2.selected = (e.symm i).val) ∧
      seedOf f D.zeta (.terminal (source := fun i => (pre i).2) (ell+1) w free checks cells) = some seed ∧
      SignedOuterNative.TerminalRead D hs hq f (∑ i, W' i) R seed g ∧
      SignedOuterAdvance.Authentic D hs hq R seed.packet ∧
      splitCoverDivisorDegree R = 0 ∧
      (∀ i, W i = principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
        (W' i) + coverPrincipalFinsupp D (u i)) ∧
      R = (∑ i, W' i) + coverPrincipalFinsupp D g ∧ ell+1 = (m₀ F) + 1 := by
  have hq3 : 3 ≤ Q := by
    have h2 := T.prime.two_le
    by_contra! h
    have he : Q = 2 := by omega
    exact (by decide : ¬ Odd 2) (he ▸ T.odd)
  have hNoNext : ¬ell+1 < windowCap T f := by
    intro hlt
    obtain ⟨prior,_,H⟩ := obs
    cases prior with
    | widthSplit | rank | homogenizer | empty => cases H.1
    | continued _ _ _ _ =>
      obtain ⟨_,hTag,_⟩ := H
      rw [ite_eq_left hlt] at hTag
      cases hTag
  have hCap : ell+1 = windowCap T f := hWindow.2.antisymm (not_lt.mp hNoNext)
  obtain ⟨W',u,he⟩ := PrimaryReachedDrive.sealed_edges T D hs hq tp e W rows f start pre (ell+1)
    w free checks cells (windowCap T f) (by simpa only [ite_eq_right hNoNext] using obs)
  let banks : Banks K n s (a+1) := fun i => ⟨_,(cells i).2⟩
  have hW (i : Fin (a+1)) : MountedOwnerSeal.RoundedBank D hs hq
      (MountedTerminalJoin.packets banks i) (W' i) := (he i).2.2.1
  obtain ⟨_,_,_,seed,R,g,_,_,_,_,_,_,_,hRun,hRead,hAuth,hSigned,hDeg⟩ :=
    MountedTerminalJoin.run_exact D hs hq T.prime hq3 hsp f hf banks W' hW
  have hDepth : ell+1 = (m₀ F) + 1 := by rw [hCap,PrimaryReachedDrive.windowCap_exact,hf]
  exact ⟨W',u,seed,R,g,fun i => ⟨(he i).2.2.2.1,(he i).2.1⟩,
    hRun,hRead,hAuth,hDeg,fun i => (he i).1,hSigned,hDepth⟩

end Live

section Native

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "KK" => Next T
local notation "Q" => (n+1)
local instance terminalNativeDecEq : DecidableEq (Next T) := Classical.decEq _
variable {d s a : ℕ} [Fact p.Prime] [Fintype (Next T)] [CharP (Next T) p] [Algebra (ZMod p) (Next T)]
variable (h : (ZMod p)[X])
local notation "HF" => h.map (algebraMap (ZMod p) (Next T))
local notation "V" => SplitCoverDivisor HF Q
local notation "L" => CoverFunctionField HF Q

/-- Only consume a previously observed terminal reply. Its exact
scheduled cardinality is passed directly to the existing native search. -/
def nativeOfAtCard (cardK : ℕ) (hm : h.Monic) (f : DenseMaskRow KK s) (ζ : KK)
    (port : RetainedScalarRootPort KK Q) (reader : PrimeFieldScalarReader (K := KK) p)
    {G : KK[X]} {source : Fin (a+1) → Captured KK Q} (r : MountedOwnerSeal.Reply KK n s (a+1) d G source) :=
  (seedOf f ζ r).bind
    (fun seed => SignedOuterNative.descendNativeAtCard p h cardK (windowCap T f - 1) hm f d ζ
      (MountedOwnerSeal.shift n d) seed port reader)

def nativeOf (hm : h.Monic) (f : DenseMaskRow KK s) (ζ : KK)
    (port : RetainedScalarRootPort KK Q) (reader : PrimeFieldScalarReader (K := KK) p)
    {G : KK[X]} {source : Fin (a+1) → Captured KK Q} (r : MountedOwnerSeal.Reply KK n s (a+1) d G source) :=
  nativeOfAtCard T h (Fintype.card (Next T)) hm f ζ port reader r


/-- Keep the actual prepared reply and dispatch its two disjoint native
read paths, with just one call to the scheduled primary driver. -/
def runWindow (hm : h.Monic) (c : Chart KK n s (a+1)) (old : Banks (Old T) n s (a+1))
    (reader : PrimeFieldScalarReader (K := KK) p) :=
  (PrimaryReachedDrive.driveWindow T c old).map fun out =>
    (out, PrimaryReachedNative.readEarly p reader out.2,
      nativeOf T h hm c.cover c.zeta c.port reader out.2)

omit [CharP (Next T) p] in
theorem runWindow_capture (hm : h.Monic) (c : Chart KK n s (a+1)) (old : Banks (Old T) n s (a+1))
    (reader : PrimeFieldScalarReader (K := KK) p) :
    (runWindow T h hm c old reader).map Prod.fst = PrimaryReachedDrive.driveWindow T c old := by
  unfold runWindow
  cases PrimaryReachedDrive.driveWindow T c old <;> rfl

variable [Fact (Irreducible (coverKummerPolynomial
  (h.map (algebraMap (ZMod p) (Next T))) (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField
  (h.map (algebraMap (ZMod p) (Next T))) (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField
  (h.map (algebraMap (ZMod p) (Next T))) (n+1))]
variable (D : SplitKummerInfinityData (h.map (algebraMap (ZMod p) (Next T))) (n+1) d)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)

set_option maxHeartbeats 2300000 in
/-- The selected correction and marked cells of the single cap
observation feed the actual terminal seed and the existing S2/native
selector. The labels apply to the same original unpadded polynomial. -/
theorem native_of_observed
    (hm : h.Monic) (hsp : h.Splits) (hs : h.Separable) (hne : h ≠ 1)
    (f : DenseMaskRow KK s) (hf : denseCertificatePolynomial f = HF)
    (hWindow : 3 ≤ ell+1 ∧ ell+1 ≤ windowCap T f)
    (tp : Fin (a+1) → KK) (e : ↑(HF).roots.toFinset ≃ Fin (a+1)) (W : Fin (a+1) → V)
    (rows : ∀ t : ↑(HF).roots.toFinset, PostFirstNormRows D (hs.map) tp (W (e t)))
    (start : Fin (a+1)) (pre : Fin (a+1) → Slot KK n s (a+1))
    (w : Fin Q × Fin Q → ℕ) (free checks : ℕ)
    (cells : ∀ i, MountedOwnerSeal.Sealed KK n s (pre i).2.v d HF w)
    (obs : MountedOwnerSeal.Observed D (hs.map) hq tp T.prime rows T.prime.one_lt f tp start
      (fun i => (pre i).1) e (fun i => (pre i).2) (ell+1) (windowCap T f)
      (.terminal (ell+1) w free checks cells))
    (hLive : MountedOwnerLive.Live D (ell+1-2) (∑ i, W i))
    (port : RetainedScalarRootPort KK Q) (reader : PrimeFieldScalarReader (K := KK) p) :
    let m₀ := (Q-1)*(HF).natDegree.factorization Q
    ∃ (W' : Fin (a+1) → V) (u : Fin (a+1) → Lˣ) (seed : Seed KK Q)
      (x : SignedOuterDescent.Trace KK Q m₀) (reply : SignedOuterNative.NativeOut KK p Q),
      (∀ i, runPostFirstNormStep D (hs.map) hq tp T.prime (e.symm i) (rows (e.symm i)) = some (W' i,u i) ∧
        (cells i).2.selected = (e.symm i).val) ∧
      seedOf f D.zeta (.terminal (source := fun i => (pre i).2) (ell+1) w free checks cells) = some seed ∧
      SignedOuterDescent.descend f d D.zeta (MountedOwnerSeal.shift n d) m₀ seed = some x ∧
      SignedOuterNative.runNative p h hm f d D.zeta x port reader = some reply ∧
      nativeOf T h hm f D.zeta port reader
        (.terminal (source := fun i => (pre i).2) (ell+1) w free checks cells) = some reply ∧
      markedNativeReplyProper p h reply.2.2 ∧ SignedOuterNative.OnChart p h hm f D.zeta x port reply := by
  let _ : Fact (Nat.Prime Q) := ⟨T.prime⟩
  let m₀ := (Q-1)*(HF).natDegree.factorization Q
  have hM : windowCap T f - 1 = m₀ := by rw [PrimaryReachedDrive.windowCap_exact,hf,Nat.add_sub_cancel]
  obtain ⟨W',u,seed,R,g,heu,hr,ht,ha,hd,hEdges,hSigned,hDepth⟩ := seed_of_observed T D (hs.map) hq f hf
    (hsp.map _) hWindow tp e W rows start pre w free checks cells obs
  -- The outer seed is already authenticated. Only S2 needs the signed history.
  have hi : ell+1-2+1 = m₀ := by omega
  have hL' := (MountedOwnerLive.live_sum_edge D _ (ell+1-2) W W' u hEdges).mp hLive
  rw [hi] at hL'
  have hL : MountedOwnerLive.Live D m₀ R :=
    hSigned.symm ▸ MountedOwnerLive.live_principal_add D _ _ m₀ g hL'
  obtain ⟨x,_,_,t,packet,reply,hDesc,_,_,_,hn,hNative,hProper,hChart⟩ :=
    MountedS2Join.native_from_terminal p h D hq hm hsp hs hne f hf R seed ht.pivot ha hd hL
      port reader
  refine ⟨W',u,seed,x,(t,packet,reply),heu,hr,hDesc,hn,?_,hProper,hChart⟩
  rw [nativeOf,nativeOfAtCard,hr,Option.bind_some,hM]
  exact hNative

end Native

end
section AnchoredTerminal

noncomputable section

open PrimaryWindowChart (chart source tower nativeWord nativeWord_exact)
open PrimaryAnchoredDrive (owners ctx)
open IssuedPowerPreflight (AnchoredObservedOn plateauVector)
open PrimaryReachedOwner (Old Next)
open PrimaryReachedDrive (Slot windowCap)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell d s a : ℕ}
variable [Fact p.Prime] [Fact (Nat.Prime (n+1))] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
local notation "T" => tower A ell
local notation "KK" => Next T
local notation "Q" => (n+1)
local notation "h" => A.original.source
local notation "F" => source A (ell+1)
local notation "D" => chart A (ell+1)
local notation "D₀" => chart A ell
local notation "iI" => PrimaryWindowChart.coverFact A (ell+1)
local notation "iD" => PrimaryWindowChart.coverFiniteDim A (ell+1)
local notation "iG" => PrimaryWindowChart.coverGalois A (ell+1)
local notation "tame" => PrimaryWindowChart.tame A (ell+1)
local instance anchoredTerminalEq : DecidableEq KK := Classical.decEq _
variable [Fintype (Next (tower A ell))] [CharP (Next (tower A ell)) p]

set_option maxHeartbeats 2700000 in
/-- A terminal reply observed on the literal retained vector needs
only its aggregate signed history. The equal-depth cast retains the
original chart without requiring a second solver run. -/
theorem native_of_plateau_observation
    (he : PrimaryCoefficientHandoff.depth p Q (ell+1) = PrimaryCoefficientHandoff.depth p Q ell)
    (f : DenseMaskRow (ZMod p) s) (hf : denseCertificatePolynomial f = h)
    (tp : Fin (a+1) → K₀)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (start : Fin (a+1)) (port : RetainedScalarRootPort KK Q)
    (reader : PrimeFieldScalarReader (K := KK) p)
    (hWindow : 3 ≤ ell+1 ∧ ell+1 ≤ windowCap T (nativeWord A (ell+1) f))
    (W : Fin (a+1) → SplitCoverDivisor (source A ell) Q)
    (prev : let _ := PrimaryWindowChart.coverFact A ell
      let _ := PrimaryWindowChart.coverFiniteDim A ell
      let _ := PrimaryWindowChart.coverGalois A ell
      MountedOwnerLive.Live D₀ (ell+1-2) (∑ j, W j))
    (pre : Fin (a+1) → Slot KK n s (a+1))
    (w : Fin Q × Fin Q → ℕ) (free checks : ℕ)
    (cells : ∀ i, MountedOwnerSeal.Sealed KK n s (pre i).2.v d F w)
    (obs : AnchoredObservedOn A f tp hprod start port (ell+1) (windowCap T (nativeWord A (ell+1) f))
      (plateauVector A he W) ⟨pre,.terminal (ell+1) w free checks cells⟩) :
    ∃ reply : SignedOuterNative.NativeOut KK p Q,
      nativeOf T h A.original.monic (nativeWord A (ell+1) f) (D).zeta port reader
        (.terminal (source := fun j => (pre j).2) (ell+1) w free checks cells) = some reply ∧
      markedNativeReplyProper p h reply.2.2 := by
  let V := plateauVector A he W
  have H := @PrimaryPlateauHistory.retained_history K₀ _ _ p n ell T (source A ell) F d (a+1)
    (PrimaryWindowChart.coverFact A ell) (PrimaryWindowChart.coverFiniteDim A ell)
    (PrimaryWindowChart.coverGalois A ell) iI iD iG D₀ D (PrimaryWindowChart.tame A ell)
    he (PrimaryWindowChart.source_step A ell) (PrimaryWindowChart.deck_step A ell)
    W (ell+1-2)
  obtain ⟨rows,ob⟩ := obs
  have hne : h ≠ 1 := by
    intro hy
    have H := A.original.degree
    rw [hy,natDegree_one] at H
    exact (Nat.mul_pos (Nat.succ_pos n) A.original.degree_pos).ne' H.symm
  obtain ⟨_,_,_,_,out,_,_,_,_,hRun,hProper,_⟩ :=
    @native_of_observed K₀ _ _ p n ell T d s a _ _ _ _ h iI iD iG D tame
      A.original.monic A.original.splits A.original.separable hne
      (nativeWord A (ell+1) f) (nativeWord_exact A (ell+1) f hf) hWindow
      (owners A (ell+1) tp) _ V rows start pre w free checks cells ob (H.1.mp prev) port reader
  exact ⟨out,hRun,hProper⟩

end
end AnchoredTerminal

end PrimeFieldFactorization.RiemannRoch.PrimaryTerminal
