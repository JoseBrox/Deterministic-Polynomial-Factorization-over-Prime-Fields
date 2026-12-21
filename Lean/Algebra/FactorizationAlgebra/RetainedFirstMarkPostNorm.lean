module

public import FactorizationAlgebra.RetainedFirstMarkRootedN4
public import FactorizationAlgebra.RetainedPostFirstNormDriver

/-! A reference first marked N4 return can start the regular retained
norm tower. The same returned unit is rounded at the original mark,
without supplying a second section or a starting divisor. The fast
V-model and its costs are separate. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "Rts" => F.roots.toFinset
local notation "q" => (n+1)
local notation "deg" => splitCoverDivisorDegree
local notation "Δ" => ((n : ℤ) * (F.natDegree : ℤ))

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "rho" => splitInfinity_primitive D
omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
include D in
theorem firstMarkReferenceRoot (i : Rts) : F.IsRoot i.val :=
  (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)

local notation "rootAt" => firstMarkReferenceRoot D
variable (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)

/-- The first dividend is the original ramification lift at this root. -/
def firstMarkReferenceDividend (i : Rts) : V := firstRamificationLift hs i.val (rootAt i)

local notation "edgeAt" => firstMarkReferenceDividend D hs

/-- Rounding uses this dividend, this ramification place, and the
unchanged supplied unit, normally the actual first solver return. -/
def firstMarkReferenceRound (i : Rts) (h : Lˣ) : V :=
  postNormLift D hq rho hs i.val (rootAt i) (edgeAt i) h

local notation "roundAt" => firstMarkReferenceRound D hs hq
variable (port : RetainedScalarRootPort K (n+1)) (tp : Fin m → K)
variable (hprod : F = ∏ j, (X-C (tp j))) (hp : (n+1).Prime)

/-- The witness is for the original first edge, not its later regular
successor. This proof side promise is not an input to either runner. -/
def FirstMarkNormPromise (i : Rts) : Prop :=
  ∃ (E₀ : V) (a : Lˣ), edgeAt i = divisor a + (E₀ - deck E₀) ∧
    Algebra.norm (RatFunc K) (a : L) = firstMarkN4Target (F := F) i.val

/-- Keep the actual first bounded vector, and round its same unit at
the original marked place. The adapted proof divisor is not read. -/
def runFirstMarkPostNorm (i : Rts) : Option (FirstMarkRootedN4Result K L n m × V) :=
  (runFirstMarkRootedN4 D hs i.val (rootAt i) port tp hprod hp).map fun out =>
    (out, roundAt i out.unit)

/-- The established adapted divisor for this very first solver return
certifies the actual rounded next level and its exact finite part. -/
theorem runFirstMarkPostNorm_exact (i : Rts)
    (hd : 1 ≤ d) (ho : Odd (n+1)) (hsp : F.Splits) (promise : FirstMarkNormPromise D hs i) :
    ∃ (out : FirstMarkRootedN4Result K L n m) (W A : V),
      runFirstMarkPostNorm D hs hq port tp hprod hp i = some (out,W) ∧
      runFirstMarkRootedN4 D hs i.val (rootAt i) port tp hprod hp = some out ∧
      W = roundAt i out.unit ∧
      Algebra.norm (RatFunc K) (out.unit : L) = firstMarkN4Target (F := F) i.val ∧
      (0 ≤ A ∧ deg A ≤ Δ ∧ (∀ j : Fin (n+1), A (.inr j) = 0) ∧ divisor out.unit = edgeAt i - lam A) ∧
      edgeAt i = lam W + divisor out.unit ∧ PostFirstUniform W ∧
      (let Z := postNormOrbitMaximum D (edgeAt i-divisor out.unit)
       let pole := postNormLiftPole (deg Z) (n+1)
       W + pole • baseInfinityPullback D hq rho =
         Z + ((((n+1 : ℕ) : ℤ)*pole-deg Z) • postNormMark hs i.val (rootAt i)) ∧
       deg (W + pole • baseInfinityPullback D hq rho) = ((n+1 : ℕ) : ℤ)*pole) := by
  obtain ⟨E₀,a,hN0,hG⟩ := promise
  obtain ⟨out,_,A,hr,_,_,hn,_,had,hA,hdeg,hfin⟩ :=
    runFirstMarkRootedN4_exact D hs i.val (rootAt i) port tp hprod hp hd E₀ a hN0 hG ho hq hsp
  let W := roundAt i out.unit
  have hAd : divisor out.unit = edgeAt i - lam A := had
  have hLam : edgeAt i-divisor out.unit = lam A := by rw [hAd]; abel
  have hceil : Δ = ((n+1 : ℕ) : ℤ)*((n : ℤ)*d) := by
    rw [D.degree_eq,Nat.cast_mul]
    ring
  obtain ⟨hsigned,hWd,hWf,hWi,_,hWbound⟩ :=
    postNormLift_of_adapted D hq rho hs i.val (rootAt i) (edgeAt i) out.unit
      ((n : ℤ)*d) ⟨A,hA,hfin,hdeg.trans_eq hceil,hLam⟩
  let Z := postNormOrbitMaximum D (edgeAt i-divisor out.unit)
  let pole := postNormLiftPole (deg Z) (n+1)
  have hz0 : 0 ≤ deg Z := by
    change 0 ≤ Z.sum (fun p c => coverPlaceDegree p * c)
    exact Finset.sum_nonneg fun p _ => mul_nonneg (coverPlaceDegree_pos p).le
      (postNormOrbitMaximum_nonnegative D _ p)
  have hp0 : 0 ≤ pole := by
    unfold pole postNormLiftPole
    have hqZ : 0 < ((n+1 : ℕ) : ℤ) := by positivity
    exact Int.ediv_nonneg (by omega) hqZ.le
  have hunif : PostFirstUniform W := ⟨pole,hp0,hWd,hWf,hWi,hWbound.trans_eq hceil.symm⟩
  have hRun : runFirstMarkPostNorm D hs hq port tp hprod hp i = some (out,W) := by
    rw [runFirstMarkPostNorm,hr]
    rfl
  obtain ⟨hB,hBdeg⟩ := postNormLift_finite_part D hq rho hs i.val (rootAt i) (edgeAt i) out.unit
  refine ⟨out,W,A,hRun,hr,rfl,hn,⟨hA,hdeg,hfin,hAd⟩,hsigned,hunif,hB,?_⟩
  rw [show W = postNormLift D hq rho hs i.val (rootAt i) (edgeAt i) out.unit from rfl, hB]
  exact hBdeg

/-- In addition to regular levels, keep the exact first packet and the
starting divisor actually passed into the regular reference tower. -/
structure RootedPostFirstNormOutput (F : K[X]) (n m : ℕ)
    [Fact (Irreducible (coverKummerPolynomial F (n+1)))] where
  packet : FirstMarkRootedN4Result K (CoverFunctionField F (n+1)) n m
  start : SplitCoverDivisor F (n+1)
  trace : PostFirstNormTraceRows F n

/-- The first returned unit and rounded W are never supplied by a
parallel tower. Later frames are requested only at reached levels. -/
def runRootedPostFirstNormTower (N : ℕ) (i : Rts)
    (prepare : ℕ → (U : V) → Option (PostFirstNormRows D hs tp U)) :
    Option (RootedPostFirstNormOutput F n m) := do
  let (packet,W) ← runFirstMarkPostNorm D hs hq port tp hprod hp i
  let out ← runPostFirstNormTower D hs hq tp hp i prepare W (N-2)
  pure ⟨packet,W,out⟩

theorem runRootedPostFirstNormTower_read (N : ℕ) (i : Rts)
    (prepare : ℕ → (U : V) → Option (PostFirstNormRows D hs tp U))
    (out : RootedPostFirstNormOutput F n m)
    (hr : runRootedPostFirstNormTower D hs hq port tp hprod hp N i prepare = some out) :
    runFirstMarkPostNorm D hs hq port tp hprod hp i = some (out.packet,out.start) ∧
    runPostFirstNormTower D hs hq tp hp i prepare out.start (N-2) = some out.trace := by
  rw [runRootedPostFirstNormTower] at hr
  obtain ⟨⟨p,W⟩,hfirst,hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨r,hTower,hEnd⟩ := Option.bind_eq_some_iff.mp hr
  have e : (⟨p,W,r⟩ : RootedPostFirstNormOutput F n m) = out := Option.some.inj hEnd
  subst out
  exact ⟨hfirst,hTower⟩

/-- Join this completed reference route to the exact signed inputs of
the retained driver. No `start`, `first` or their certificates are
separate inputs. The N0 hypotheses and the later observed recurrence
remain explicit. -/
theorem runRootedPostFirstNormTower_signed_inputs
    (hd : 1 ≤ d) (ho : Odd (n+1)) (hsp : F.Splits) (N : ℕ)
    (prepare : Rts → ℕ → (U : V) → Option (PostFirstNormRows D hs tp U))
    (promise : ∀ i, FirstMarkNormPromise D hs i)
    (out : Rts → RootedPostFirstNormOutput F n m)
    (hr : ∀ i, runRootedPostFirstNormTower D hs hq port tp hprod hp N i (prepare i) = some (out i)) :
    let rows := fun i => (out i).trace
    let first := fun i => (out i).packet.unit
    let higher := fun i j => (out i).trace.level j
    let liftReduce := postFirstNormCorrections first rows
    (∀ i, runFirstMarkRootedN4 D hs i.val (rootAt i) port tp hprod hp = some (out i).packet ∧
      (out i).start = roundAt i (liftReduce i 0) ∧ (out i).trace.level 0 = (out i).start ∧
      liftReduce i 0 = (out i).packet.unit ∧ edgeAt i = lam (out i).start + divisor (liftReduce i 0) ∧
      PostFirstUniform (out i).start) ∧
    (∀ i t, t+1 < N → markedLiftLevels D hs higher i t =
      lam (markedLiftLevels D hs higher i (t+1)) + divisor (liftReduce i t)) ∧
    ∀ i t, 0 < t → t < N → PostFirstUniform (markedLiftLevels D hs higher i t) := by
  dsimp only
  have hRead (i : Rts) := runRootedPostFirstNormTower_read D hs hq port tp hprod hp N i
    (prepare i) (out i) (hr i)
  have hFirst (i : Rts) :
      runFirstMarkRootedN4 D hs i.val (rootAt i) port tp hprod hp = some (out i).packet ∧
      (out i).start = roundAt i (out i).packet.unit ∧
      edgeAt i = lam (out i).start + divisor (out i).packet.unit ∧ PostFirstUniform (out i).start := by
    obtain ⟨p,W,_,hr',h0,hW,_,_,hS,hU,_⟩ :=
      runFirstMarkPostNorm_exact D hs hq port tp hprod hp i hd ho hsp (promise i)
    have he : (p,W) = ((out i).packet,(out i).start) := Option.some.inj (hr'.symm.trans (hRead i).1)
    injection he with hp' hW'
    subst p
    subst W
    exact ⟨h0,hW,hS,hU⟩
  have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  have hStart (i : Rts) := (hFirst i).2.2.2
  have hSigned (i : Rts) := (hFirst i).2.2.1
  refine ⟨?_, postFirstNorm_signed_inputs D hs hq tp hp ho hsp hprod hinj N prepare
    (fun i => (out i).start) (fun i => (out i).packet.unit) hStart hSigned
    (fun i => (out i).trace) (fun i => (hRead i).2)⟩
  intro i
  have hTrace := runPostFirstNormTower_exact D hs hq tp hp ho hsp hprod hinj i
    (prepare i) (out i).start (hStart i) (N-2) (out i).trace (hRead i).2
  exact ⟨(hFirst i).1,(hFirst i).2.1,hTrace.1,rfl,hSigned i,hStart i⟩

end
end PrimeFieldFactorization.RiemannRoch
