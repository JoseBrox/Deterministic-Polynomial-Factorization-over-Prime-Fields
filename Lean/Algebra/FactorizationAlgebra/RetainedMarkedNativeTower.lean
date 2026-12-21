module

public import FactorizationAlgebra.RetainedMarkedPostFirstNative
public import FactorizationAlgebra.RetainedPostFirstNormTower

/-! A common observed marked post-first tower. The single marked
normalization is followed either by its native early split or by
the same selected row at every original mark. The trace is indexed
pointwise by existing marks; the controller does not traverse roots. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

inductive NativeMarkedTowerEarly (K : Type) [Semiring K] (p : ℕ) [Fact (Nat.Prime p)] where
  | rank (row col : ℕ) (word : K[X]) (left right : (ZMod p)[X]) (checks : ℕ)
  | homogenizer (free : ℕ) (word : K[X]) (left right : (ZMod p)[X]) (checks : ℕ)

def NativeMarkedTowerEarly.payload {K : Type} [Semiring K] {p : ℕ} [Fact (Nat.Prime p)] :
    NativeMarkedTowerEarly K p → K[X] × (ZMod p)[X] × (ZMod p)[X]
  | .rank _ _ word g c _ => (word,g,c)
  | .homogenizer _ word g c _ => (word,g,c)

variable {K : Type} [Field K]
variable (p : ℕ) [Fact (Nat.Prime p)] [Algebra (ZMod p) K]

/-- Consume the literal marked normalizer output. The selected vector
is passed once to the pointwise receiver and never recovered by a
second bounded solve. Early tags do not invoke that receiver. -/
def dispatchNativeMarkedStage {I V L : Type} {N : ℕ}
    (R : PrimeFieldScalarReader (K := K) p) (out : MarkedBoundedReply K N)
    (receive : (Fin N → K[X]) → I → Option (V × L)) :
    Option (NativeMarkedTowerEarly K p ⊕ (ℕ × (I → Option (V × L)))) :=
  match out with
  | .rank r j a g c checks =>
    some (.inl (.rank r.val j.val a (readPrimeFieldPolynomial p R g) (readPrimeFieldPolynomial p R c) checks))
  | .homogenizer j a g c checks =>
    some (.inl (.homogenizer j a (readPrimeFieldPolynomial p R g) (readPrimeFieldPolynomial p R c) checks))
  | .empty _ => none
  | .selected j v _ => some (.inr (j,receive v))

structure NativeMarkedTowerTrace (I V L : Type) where
  level : ℕ → I → V
  correction : ℕ → I → L
  selected : ℕ → ℕ

/-- Run one shared stage at each reached whole dividend family. An
early tag absorbs every later stage. The optional pointwise receiver
has a total trace encoding; on authenticated frames the fallback
is not taken at any original mark. -/
def runNativeMarkedTowerCore {I V L : Type} [One L]
    (step : ℕ → (I → V) → Option (NativeMarkedTowerEarly K p ⊕ (ℕ × (I → Option (V × L)))))
    (start : I → V) : ℕ → Option ((ℕ × NativeMarkedTowerEarly K p) ⊕ NativeMarkedTowerTrace I V L)
  | 0 => some (.inr ⟨fun _ => start,fun _ _ => 1,fun _ => 0⟩)
  | k+1 => do
    let old ← runNativeMarkedTowerCore step start k
    match old with
    | .inl e => some (.inl e)
    | .inr tr => do
      let out ← step k (tr.level k)
      match out with
      | .inl e => some (.inl (k,e))
      | .inr (j,next) =>
        let value i := (next i).getD (tr.level k i,1)
        some (.inr ⟨fun r i => if r = k+1 then (value i).1 else tr.level r i,
          fun r i => if r = k then (value i).2 else tr.correction r i,
          fun r => if r = k then j else tr.selected r⟩)

omit [Algebra (ZMod p) K] in
theorem runNativeMarkedTowerCore_stops {I V L : Type} [One L]
    (step : ℕ → (I → V) → Option (NativeMarkedTowerEarly K p ⊕ (ℕ × (I → Option (V × L)))))
    (start : I → V) (n k : ℕ) (e : ℕ × NativeMarkedTowerEarly K p)
    (he : runNativeMarkedTowerCore p step start n = some (.inl e)) :
    runNativeMarkedTowerCore p step start (n+k) = some (.inl e) := by
  induction k with
  | zero => exact he
  | succ k ih => rw [Nat.add_succ,runNativeMarkedTowerCore,ih]; rfl

variable [CharP K p] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "Lf" => CoverFunctionField F (n+1)
local notation "Dv" => SplitCoverDivisor F (n+1)
local notation "Rts" => F.roots.toFinset

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)
variable (hp : (n+1).Prime)

def runPostFirstMarkedNativeStage (R : PrimeFieldScalarReader (K := K) p)
    (U : Rts → Dv) (fr : PostFirstMarkedFrames D hs tp hp U) :
    Option (NativeMarkedTowerEarly K p ⊕ (ℕ × (Rts → Option (Dv × Lfˣ)))) :=
  dispatchNativeMarkedStage p R (runPostFirstMarkedNormalize D hs tp hp U fr) fun v i =>
    let ty := postFirstMarkedReadbackAt D hs tp hp U fr v i
    consumePostFirstReceivedStep D hs hq tp (fr.row i) i ty.1

abbrev NativeMarkedPrepare :=
  ℕ → (U : Rts → Dv) → Option (PostFirstMarkedFrames D hs tp hp U)

def runPostFirstMarkedNativeTower (R : PrimeFieldScalarReader (K := K) p)
    (prepare : NativeMarkedPrepare D hs tp hp) (start : Rts → Dv) (steps : ℕ) :
    Option ((ℕ × NativeMarkedTowerEarly K p) ⊕ NativeMarkedTowerTrace Rts Dv Lfˣ) :=
  runNativeMarkedTowerCore p (fun k U =>
    (prepare k U).bind (runPostFirstMarkedNativeStage p D hs hq tp hp R U)) start steps

local notation "φ" => (algebraMap (ZMod p) K)

def NativeMarkedEarlyValid (h : (ZMod p)[X]) (e : NativeMarkedTowerEarly K p) : Prop :=
  let (a,g,c) := e.payload
  ProperSplit h g c ∧
  (∀ x : ZMod p, h.eval x = 0 →
    (g.eval x = 0 ↔ a.eval (φ x) = 0) ∧ (c.eval x = 0 ↔ a.eval (φ x) ≠ 0)) ∧
  (∃ x : ZMod p, h.eval x = 0 ∧ a.eval (φ x) = 0) ∧
  (∃ x : ZMod p, h.eval x = 0 ∧ a.eval (φ x) ≠ 0)

set_option maxHeartbeats 1500000 in
/-- Each observed stage has exactly the correct route. For regular
stages the same shared selected vector is specialized, its actual
receiver succeeds everywhere, and its signed edge agrees with the
original regular stage. Native early factors keep both mark labels. -/
theorem runPostFirstMarkedNativeStage_exact
    (hn : F ≠ 1) (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ m, (X-C (tp m))) (hinj : Function.Injective tp) (i₀ : Rts)
    (R : PrimeFieldScalarReader (K := K) p)
    (h : (ZMod p)[X]) (hm : h.Monic) (hsplit : h.Splits) (hF : h.map φ = F)
    (U : Rts → Dv) (fr : PostFirstMarkedFrames D hs tp hp U) :
    match runPostFirstMarkedNativeStage p D hs hq tp hp R U fr with
    | none => False
    | some (.inl e) => NativeMarkedEarlyValid p h e
    | some (.inr (j,receive)) =>
      ∀ i : Rts, ∃ W h₀,
        receive i = some (W,h₀) ∧
        runMarkedPostFirstStep D hs hq tp hp U fr i = some (.next j W h₀) ∧
        runPostFirstNormStep D hs hq tp hp i (fr.row i) = some (W,h₀) ∧
        U i = principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom W +
          coverPrincipalFinsupp D h₀ ∧ PostFirstUniform W := by
  unfold runPostFirstMarkedNativeStage
  cases H : runPostFirstMarkedNormalize D hs tp hp U fr with
  | rank r j a g c checks =>
    have Hread : (runMarkedPostFirstStep D hs hq tp hp U fr i₀).bind postFirstMarkedEarlyPayload =
        some (a,g,c) := by rw [runMarkedPostFirstStep,H]; rfl
    have Hsplit := runMarkedPostFirstStep_earlyPayload_exact D hs hq tp hp U fr hn hsp i₀ Hread
    rw [← hF] at Hsplit
    obtain ⟨g₀,hproper,hg,hc,hlabels,h0,h1⟩ := markedEarlyPayload_labels p h hm hsplit Hsplit
    simp only [dispatchNativeMarkedStage,NativeMarkedEarlyValid,NativeMarkedTowerEarly.payload,
      ← hg,← hc,readPrimeFieldPolynomial_map]
    exact ⟨hproper,hlabels,h0,h1⟩
  | homogenizer j a g c checks =>
    have Hread : (runMarkedPostFirstStep D hs hq tp hp U fr i₀).bind postFirstMarkedEarlyPayload =
        some (a,g,c) := by rw [runMarkedPostFirstStep,H]; rfl
    have Hsplit := runMarkedPostFirstStep_earlyPayload_exact D hs hq tp hp U fr hn hsp i₀ Hread
    rw [← hF] at Hsplit
    obtain ⟨g₀,hproper,hg,hc,hlabels,h0,h1⟩ := markedEarlyPayload_labels p h hm hsplit Hsplit
    simp only [dispatchNativeMarkedStage,NativeMarkedEarlyValid,NativeMarkedTowerEarly.payload,
      ← hg,← hc,readPrimeFieldPolynomial_map]
    exact ⟨hproper,hlabels,h0,h1⟩
  | empty checks =>
    exact (runPostFirstMarkedNormalize_ne_empty D hs hq tp hp U fr hn ho hsp hprod hinj i₀ checks H).elim
  | selected j v checks =>
    simp only [dispatchNativeMarkedStage]
    intro i
    obtain ⟨W,a,hstep,hold,_,_,_,_,_,hsigned,huni⟩ :=
      runMarkedPostFirstStep_regular D hs hq tp hp U fr hn ho hsp hprod hinj i j v checks H
    refine ⟨W,a,?_,hstep,hold,hsigned,huni⟩
    rw [runMarkedPostFirstStep,H] at hstep
    change (Option.map (fun p => PostFirstMarkedReply.next j p.1 p.2)
      (consumePostFirstReceivedStep D hs hq tp (fr.row i) i
        (postFirstMarkedReadbackAt D hs tp hp U fr v i).1)) = _ at hstep
    cases he : consumePostFirstReceivedStep D hs hq tp (fr.row i) i
        (postFirstMarkedReadbackAt D hs tp hp U fr v i).1 with
    | none => rw [he] at hstep; simp at hstep
    | some z =>
      rw [he] at hstep
      obtain ⟨wz,az⟩ := z
      simp only [Option.map_some,Option.some.injEq,PostFirstMarkedReply.next.injEq,
        true_and] at hstep
      obtain ⟨rfl,rfl⟩ := hstep
      rfl

end
end PrimeFieldFactorization.RiemannRoch
