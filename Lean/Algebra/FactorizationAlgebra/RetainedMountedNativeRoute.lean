module

public import FactorizationAlgebra.RetainedMountedS2Join
public import FactorizationAlgebra.RetainedMarkedPostFirstNative

/-! Route the single fixed-field owner observation on the original
chart. Only a sealed vector can start terminal/outer/S2 work. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedNativeRoute

open MountedOwnerLoop (Banks Chart Stop)
open MountedOwnerSeal (shift)
open SignedOuterDescent (Seed Trace)
open SignedOuterNative (NativeOut OnChart descendNative)

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [Fintype K] {n s d a : ℕ}
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X])
local notation "Q" => (n+1)
local notation "HF" => (h.map (algebraMap (ZMod p) K))
local notation "m₀" => (((n+1)-1)*Nat.factorization (Polynomial.natDegree HF) (n+1))

inductive Reply (K : Type) [Field K] (p q : ℕ) [Fact (Nat.Prime p)] where
  | early (stop : Stop K) (left right : (ZMod p)[X])
  | empty (checks : ℕ)
  | terminal (out : NativeOut K p q)

def earlyPayload : Stop K → Option (K[X] × K[X] × K[X])
  | .width w g c | .rank _ _ w g c _ | .homogenizer _ w g c _ => some (w,g,c)
  | .empty _ => none

omit [CharP K p] in
def readStop (reader : PrimeFieldScalarReader (K := K) p) (stop : Stop K) : Reply K p Q :=
  match stop with
  | .width _ g c | .rank _ _ _ g c _ | .homogenizer _ _ g c _ =>
      .early stop (readPrimeFieldPolynomial p reader g) (readPrimeFieldPolynomial p reader c)
  | .empty checks => .empty checks

/-- Absence has no factor payload. An early observation never
enters the terminal merge, descent or scalar S2 code. -/
def route (c : Chart K n s (a+1)) (later : ℕ) (hm : h.Monic)
    (reader : PrimeFieldScalarReader (K := K) p)
    (seen : Option (MountedOwnerLoop.Reply K n s (a+1))) : Option (Reply K p Q) :=
  (MountedTerminalJoin.route c seen).bind fun
  | .inl stop => some (readStop p reader stop)
  | .inr seed =>
    (descendNative p h (1+later) hm c.cover c.d c.zeta (shift n c.d) seed c.port reader).map Reply.terminal

def run (c : Chart K n s (a+1)) (later : ℕ) (hm : h.Monic)
    (reader : PrimeFieldScalarReader (K := K) p) : Option (Reply K p Q) :=
  route p h c later hm reader (MountedOwnerLoop.run c later)

omit [CharP K p] in
theorem run_blocked (c : Chart K n s (a+1)) (later : ℕ) (hm : h.Monic)
    (reader : PrimeFieldScalarReader (K := K) p) (hr : MountedOwnerLoop.run c later = none) :
    run p h c later hm reader = none := by
  rw [run,hr]
  rfl

omit [CharP K p] in
theorem run_empty (c : Chart K n s (a+1)) (later checks : ℕ) (hm : h.Monic)
    (reader : PrimeFieldScalarReader (K := K) p)
    (hr : MountedOwnerLoop.run c later = some (.inl (.empty checks))) :
    run p h c later hm reader = some (.empty checks) := by
  rw [run,hr]
  rfl

/-- The gate's original split certificate authenticates the
actual early words, on the same native roots and with both labels. -/
theorem run_early (c : Chart K n s (a+1)) (later : ℕ) (hm : h.Monic) (hsp : h.Splits)
    (reader : PrimeFieldScalarReader (K := K) p) (stop : Stop K) {w g k : K[X]}
    (hr : MountedOwnerLoop.run c later = some (.inl stop)) (hw : earlyPayload stop = some (w,g,k))
    (hLabels : MarkedOriginalSplit HF w g k) :
    ∃ b : (ZMod p)[X], run p h c later hm reader = some (.early stop b (h /ₘ b)) ∧
      ProperSplit h b (h /ₘ b) ∧
      (∀ x : ZMod p, h.eval x = 0 →
        (b.eval x = 0 ↔ w.eval (algebraMap (ZMod p) K x) = 0) ∧
        ((h /ₘ b).eval x = 0 ↔ w.eval (algebraMap (ZMod p) K x) ≠ 0)) := by
  obtain ⟨b,hP,hg,hk,hPoint,_,_⟩ := markedEarlyPayload_labels p h hm hsp hLabels
  refine ⟨b,?_,hP,hPoint⟩
  rw [run,hr,route]
  change some (readStop p reader stop) = _
  cases stop <;> simp only [earlyPayload, Option.some.injEq, Prod.mk.injEq] at hw <;>
    obtain ⟨rfl,rfl,rfl⟩ := hw <;> simp [readStop,← hg,← hk]

variable [Fact (Irreducible (coverKummerPolynomial (h.map (algebraMap (ZMod p) K)) (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) (n+1))]
variable [Fact (Nat.Prime (n+1))]
variable (D : SplitKummerInfinityData (h.map (algebraMap (ZMod p) K)) (n+1) d)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)
set_option maxHeartbeats 2600000 in
/-- The issued cap banks drive the existing terminal solver. Its
same issued seed drives the one-pass native continuation. -/
theorem run_cap
    (hm : h.Monic) (hsp : h.Splits) (hs : h.Separable) (hne : h ≠ 1) (hq3 : 3 ≤ Q)
    (c : Chart K n s (a+1)) (hf : denseCertificatePolynomial c.cover = HF)
    (hd : c.d = d) (hz : c.zeta = D.zeta)
    (later : ℕ) (hDepth : 1+later = m₀) (out : Banks K n s (a+1))
    (reader : PrimeFieldScalarReader (K := K) p)
    (hRun : MountedOwnerLoop.run c later = some (.inr out))
    (hL : MountedLiveCap.LiveBanks D (hs.map) hq out (1+later)) :
    ∃ (seed : Seed K Q) (x : Trace K Q m₀) (reply : NativeOut K p Q),
      MountedTerminalJoin.route c (MountedOwnerLoop.run c later) = some (.inr seed) ∧
      SignedOuterDescent.descend c.cover d D.zeta (shift n d) m₀ seed = some x ∧
      SignedOuterNative.runNative p h hm c.cover d D.zeta x c.port reader = some reply ∧
      run p h c later hm reader = some (.terminal reply) ∧
      markedNativeReplyProper p h reply.2.2 ∧ OnChart p h hm c.cover D.zeta x c.port reply := by
  have hsep : Polynomial.Separable HF := hs.map
  obtain ⟨seed,_,R,_,hRoute,hRead,hAuth,_,hDeg,hLive⟩ :=
    MountedTerminalJoin.cap_live D hsep hq Fact.out hq3 (hsp.map _) c hf hd hz out later hRun hL
  rw [hDepth] at hLive
  obtain ⟨x,_,_,t,packet,reply,hDesc,_,_,_,hn,hNative,hProper,hChart⟩ :=
    MountedS2Join.native_from_terminal p h D hq hm hsp hs hne c.cover hf R seed hRead.pivot hAuth hDeg hLive
      c.port reader
  refine ⟨seed,x,(t,packet,reply),hRoute,hDesc,hn,?_,hProper,hChart⟩
  rw [run,route,hRoute,Option.bind_some]
  change (descendNative p h (1+later) hm c.cover c.d c.zeta (shift n c.d) seed c.port reader).map
    Reply.terminal = _
  rw [hd,hz,hDepth,hNative]
  rfl

end
end PrimeFieldFactorization.RiemannRoch.MountedNativeRoute
