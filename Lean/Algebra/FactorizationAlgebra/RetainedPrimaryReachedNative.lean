module

public import FactorizationAlgebra.RetainedPrimaryReachedDrive
public import FactorizationAlgebra.RetainedMarkedPostFirstNative

/-! The literal adjacent-field driver can stop early in the original
chart. Its one actual shared observation already authenticates the
word and both factors; read only those coefficients back to the
original field. Keep the whole reply, including a continued bank. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedNative
noncomputable section

open MountedOwnerTraverse (Captured)
open MountedOwnerSeal (Reply Observed)

section Read

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s m : ℕ}
variable {source : Fin m → Captured K (n+1)}

def earlyWords : Reply K n s m d F source → Option (K[X] × K[X] × K[X])
  | .widthSplit w g c | .rank _ _ w g c _ | .homogenizer _ w g c _ => some (w,g,c)
  | .empty _ | .next .. | .terminal .. => none

variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]

def readEarly (reader : PrimeFieldScalarReader (K := K) p) (r : Reply K n s m d F source) :
    Option ((ZMod p)[X] × (ZMod p)[X]) :=
  (earlyWords r).map fun (_,g,c) =>
    (readPrimeFieldPolynomial p reader g, readPrimeFieldPolynomial p reader c)

theorem readEarly_of_words (reader : PrimeFieldScalarReader (K := K) p)
    (h : (ZMod p)[X]) (hm : h.Monic) (hs : h.Splits) (hF : F = h.map (algebraMap (ZMod p) K))
    (r : Reply K n s m d F source) {w g c : K[X]}
    (he : earlyWords r = some (w,g,c)) (hLabels : MarkedOriginalSplit F w g c) :
    ∃ b : (ZMod p)[X], readEarly p reader r = some (b,h /ₘ b) ∧ ProperSplit h b (h /ₘ b) ∧
      (∀ x : ZMod p, h.eval x = 0 →
        (b.eval x = 0 ↔ w.eval (algebraMap (ZMod p) K x) = 0) ∧
        ((h /ₘ b).eval x = 0 ↔ w.eval (algebraMap (ZMod p) K x) ≠ 0)) := by
  obtain ⟨b,hP,hg,hc,hPoint,_,_⟩ :=
    markedEarlyPayload_labels p h hm hs (hF ▸ hLabels)
  refine ⟨b,?_,hP,hPoint⟩
  rw [readEarly,he,Option.map_some,← hg,← hc]
  simp

end Read

section Observe

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (tp : Fin m → K) (hp : (n+1).Prime)
variable {U : ↑F.roots.toFinset → SplitCoverDivisor F (n+1)}

/-- Do not receive another split certificate: the actual width gate,
rank or homogenizer observation authenticates the literal payload. -/
theorem observed_words (row : ∀ i : ↑F.roots.toFinset, PostFirstNormRows D hs tp (U i))
    (hn : 1 < n+1) (f : DenseMaskRow K s) (owner : Fin m → K) (start : Fin m)
    (inputs : Fin m → DenseReducedN4Leading.Input K (n+1) m s) (e : ↑F.roots.toFinset ≃ Fin m)
    (source : Fin m → Captured K (n+1)) (level cap : ℕ) (r : Reply K n s m d F source)
    (obs : Observed D hs hq tp hp row hn f owner start inputs e source level cap r)
    {w g c : K[X]} (he : earlyWords r = some (w,g,c)) : MarkedOriginalSplit F w g c := by
  obtain ⟨prior,_,H⟩ := obs
  cases prior with
  | widthSplit w' g' c' =>
    rw [H.1] at he
    simp only [earlyWords,Option.some.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact H.2.1
  | rank i j w' g' c' checks =>
    rw [H.1] at he
    simp only [earlyWords,Option.some.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact H.2
  | homogenizer i w' g' c' checks =>
    rw [H.1] at he
    simp only [earlyWords,Option.some.injEq,Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact H.2
  | empty checks =>
    rw [H.1] at he
    cases he
  | continued widths j checks data =>
    obtain ⟨cells,hR,_⟩ := H
    rw [hR] at he
    split at he <;> cases he

end Observe

section Primary

open PrimaryReachedOwner (Tower Old Next scalar)
open PrimaryReachedDrive (Slot Returned ctx drive)
open FinishedFieldHandoff (mapWord)
open MountedOwnerLoop (Banks Chart)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "KK" => Next T
local notation "Q" => (n+1)
local instance reachedNativeDecEq : DecidableEq (Next T) := Classical.decEq _
variable {s m : ℕ} [Fact p.Prime] [CharP (Next T) p] [Algebra (ZMod p) (Next T)]

abbrev Capture (c : Chart KK n s m) :=
  Σ pre : Fin m → Slot KK n s m, Reply KK n s m c.d c.F (fun i => (pre i).2)

/-- Invoke the existing prepared driver once. Even when an early
pair is read, the same dependent prepared reply is retained. A
refusal stays none; an empty or continued reply carries no pair. -/
def run (c : Chart KK n s m) (old : Banks (Old T) n s m) (level : ℕ)
    (reader : PrimeFieldScalarReader (K := KK) p) :
    Option (Capture T c × Option ((ZMod p)[X] × (ZMod p)[X])) :=
  (drive T c old level).map fun r => (r,readEarly p reader r.2)

variable {F : (Next T)[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)

set_option maxHeartbeats 2300000 in
/-- The issued old banks, norm, and actual captured frames are the
inputs of the literal primary solve; the original-chart early labels
are conclusions from its one observation, not an external mask. -/
theorem run_exact_of_returned (h : (ZMod p)[X]) (hm : h.Monic) (hsp : h.Splits)
    (hF : F = h.map (algebraMap (ZMod p) KK))
    (f : DenseMaskRow KK s) (hf : denseCertificatePolynomial f = F) (hv : 1 < s) (h1 : F ≠ 1)
    (tp : Fin m → KK) (hprod : F = ∏ j, (X-C (tp j))) (start : Fin m)
    (port : RetainedScalarRootPort KK Q) (old : Banks (Old T) n s m) (level : ℕ)
    (W : Fin m → SplitCoverDivisor F Q)
    (hd : ∀ i, (old i).2.d = d) (hc : ∀ i, mapWord (scalar T) (old i).2.cover = f)
    (hz : ∀ i, scalar T (old i).2.zeta = D.zeta)
    (oldLabels : Fin m → K₀) (hTp : tp = fun i => algebraMap K₀ KK (oldLabels i))
    (hOld : ∀ i, (old i).2.selected = algebraMap K₀ (Old T) (oldLabels i))
    (R : ∀ i, Returned T D hs hq (old i).2 (W i) tp)
    (reader : PrimeFieldScalarReader (K := KK) p) :
    ∃ (r : Capture T (ctx T D f tp start port)),
      run T (ctx T D f tp start port) old level reader = some (r,readEarly p reader r.2) ∧
      (∀ i, (r.1 i).2 = ⟨(old i).1,_,(R i).out,(R i).target⟩) ∧
      (∀ i, (r.1 i).2.out.ready.selected = tp i) ∧
      (∀ w g c, earlyWords r.2 = some (w,g,c) →
        ∃ b : (ZMod p)[X], readEarly p reader r.2 = some (b,h /ₘ b) ∧ ProperSplit h b (h /ₘ b) ∧
          (∀ x : ZMod p, h.eval x = 0 →
            (b.eval x = 0 ↔ w.eval (algebraMap (ZMod p) KK x) = 0) ∧
            ((h /ₘ b).eval x = 0 ↔ w.eval (algebraMap (ZMod p) KK x) ≠ 0))) := by
  obtain ⟨pre,rows,r,_,hCapt,hLabels,hRun,hObs⟩ :=
    PrimaryReachedDrive.drive_exact T D hs hq f hf hv h1 tp hprod start port old level W hd hc hz
      oldLabels hTp hOld R
  refine ⟨⟨pre,r⟩,by rw [run,hRun]; rfl,hCapt,hLabels,?_⟩
  intro w g c hWord
  exact readEarly_of_words p reader h hm hsp hF r hWord (observed_words D hs hq tp T.prime rows
    T.prime.one_lt f tp start (fun i => (pre i).1) _ (fun i => (pre i).2) level (level+1) r hObs hWord)

end Primary
end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedNative
