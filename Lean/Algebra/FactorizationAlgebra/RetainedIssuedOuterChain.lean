module

public import FactorizationAlgebra.RetainedIssuedOuterBasis

/-! Observe the actual terminal merge and every descending merge once.
Their original output-ideal matrices are retained next to the unchanged
divisors and correction units. The corrected input bases are still
representation inputs to this semantic controller. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "Packet" => IssuedOuterFinitePacket K (n+1)
variable (D : SplitKummerInfinityData F (n+1) d)
variable (hq : ((n+1 : ℕ) : K) ≠ 0) (hF : Squarefree F)
local notation "ρ" => splitInfinity_primitive D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

/-- Once the merge has succeeded, attach the dense original ideal packet
from that exact returned numerator and the actual corrected input matrix. -/
def runPreparedMergeFinite (A : V) (b : PreparedMergeBasis A) : Option (V × Lˣ × Packet) :=
  (runPreparedMergeIssued D ρ hq hF A b).map fun (R,g,x) =>
    (R,g,issuedOuterFinitePacket (issuedMergeRecoveredMatrix D hq hF A b x))

theorem runPreparedMergeFinite_projection (A : V) (b : PreparedMergeBasis A) :
    (runPreparedMergeFinite D hq hF A b).map (fun (R,g,_) => (R,g)) =
      runPreparedMerge D ρ hq hF A b := by
  rw [← runPreparedMergeIssued_projection D ρ hq hF A b]
  simp only [runPreparedMergeFinite,Option.map_map]
  rfl

theorem runPreparedMergeFinite_read (A : V) (b : PreparedMergeBasis A)
    {R : V} {g : Lˣ} {f : Packet} (h : runPreparedMergeFinite D hq hF A b = some (R,g,f)) :
    f.Authentic D hq hF R ∧
    ∃ x, runPreparedMergeIssued D ρ hq hF A b = some (R,g,x) ∧
      f = issuedOuterFinitePacket (issuedMergeRecoveredMatrix D hq hF A b x) := by
  unfold runPreparedMergeFinite at h
  obtain ⟨⟨R',g',x⟩,hx,he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hR,hp⟩ := Prod.mk.inj he
  obtain ⟨hg,hf⟩ := Prod.mk.inj hp
  subst R' g' f
  exact ⟨issuedMergeRecoveredFinite_auth D hq hF A b hx,x,hx,rfl⟩

/-- The extra field records original effective output columns, not
the signed corrected test ideals used at the inputs of each merge. -/
structure PreparedOuterFiniteRows (F : K[X]) (q : ℕ)
    [Fact (Irreducible (coverKummerPolynomial F q))] where
  rows : PreparedOuterRows F q
  finite : ℕ → IssuedOuterFinitePacket K q

/-- Retain the original packet from the actual step at every legal level.
The initial packet is the already-observed terminal merge packet. -/
def runPreparedOuterChainFinite (basis : PreparedOuterBases D) :
    ℕ → V → Packet → Option (PreparedOuterFiniteRows F (n+1))
  | 0, R, f => some ⟨⟨fun _ => R, fun _ => 1⟩, fun _ => f⟩
  | m+1, R, f => do
    let (prev,c,p) ← runPreparedMergeFinite D hq hF (lam R) (basis m R)
    let out ← runPreparedOuterChainFinite basis m prev p
    pure ⟨⟨fun t => if t ≤ m then out.rows.Div t else R,
      fun t => if t = m then c else out.rows.reduce t⟩,
      fun t => if t ≤ m then out.finite t else f⟩

theorem runPreparedOuterChainFinite_projection (basis : PreparedOuterBases D)
    (m : ℕ) (R : V) (f : Packet) :
    (runPreparedOuterChainFinite D hq hF basis m R f).map PreparedOuterFiniteRows.rows =
      runPreparedOuterChain D ρ hq hF basis m R := by
  induction m generalizing R f with
  | zero => rfl
  | succ m ih =>
    rw [runPreparedOuterChainFinite,runPreparedOuterChain,
      ← runPreparedMergeFinite_projection D hq hF (lam R) (basis m R)]
    cases hm : runPreparedMergeFinite D hq hF (lam R) (basis m R) with
    | none => rfl
    | some out =>
      obtain ⟨prev,g,p⟩ := out
      change Option.map PreparedOuterFiniteRows.rows
        ((runPreparedOuterChainFinite D hq hF basis m prev p).bind _) =
        (runPreparedOuterChain D ρ hq hF basis m prev).bind _
      rw [← ih prev p]
      cases runPreparedOuterChainFinite D hq hF basis m prev p <;> rfl

/-- Exact per-level same-run identity, with effective finite basis for
each actual divisor before its distinct S2 transformations. -/
structure PreparedOuterFiniteTrace (basis : PreparedOuterBases D)
    (m : ℕ) (R : V) (f : Packet) (out : PreparedOuterFiniteRows F (n+1)) : Prop where
  terminal : out.rows.Div m = R
  terminalPacket : out.finite m = f
  finite : ∀ t ≤ m, (out.finite t).Authentic D hq hF (out.rows.Div t)
  readout : ∀ t < m, runPreparedMergeFinite D hq hF
    (lam (out.rows.Div (t+1))) (basis t (out.rows.Div (t+1))) =
      some (out.rows.Div t,out.rows.reduce t,out.finite t)

set_option maxHeartbeats 1500000 in
theorem runPreparedOuterChainFinite_trace (basis : PreparedOuterBases D)
    (m : ℕ) (R : V) (f : Packet) (hR : f.Authentic D hq hF R)
    (out : PreparedOuterFiniteRows F (n+1))
    (hout : runPreparedOuterChainFinite D hq hF basis m R f = some out) :
    PreparedOuterFiniteTrace D hq hF basis m R f out := by
  induction m generalizing R f out with
  | zero =>
    simp only [runPreparedOuterChainFinite,Option.some.injEq] at hout
    subst out
    exact ⟨rfl,rfl,fun _ _ => hR,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    rw [runPreparedOuterChainFinite] at hout
    change ((runPreparedMergeFinite D hq hF (lam R) (basis m R)).bind _) = some out at hout
    generalize hm : runPreparedMergeFinite D hq hF (lam R) (basis m R) = merge at hout
    cases merge with
    | none => contradiction
    | some merge =>
      obtain ⟨prev,g,p⟩ := merge
      change ((runPreparedOuterChainFinite D hq hF basis m prev p).bind _) = some out at hout
      generalize ht : runPreparedOuterChainFinite D hq hF basis m prev p = sub at hout
      cases sub with
      | none => contradiction
      | some sub =>
        have hp := (runPreparedMergeFinite_read D hq hF (lam R) (basis m R) hm).1
        have T := ih prev p hp sub ht
        let longer : PreparedOuterFiniteRows F (n+1) :=
          ⟨⟨fun t => if t ≤ m then sub.rows.Div t else R,
              fun t => if t = m then g else sub.rows.reduce t⟩,
            fun t => if t ≤ m then sub.finite t else f⟩
        have hOut : longer = out := Option.some.inj hout
        subst out
        refine ⟨by simp [longer],by simp [longer],?_,?_⟩
        · intro t htm
          by_cases h : t ≤ m
          · simpa [longer,h] using T.finite t h
          · simpa [longer,h] using hR
        · intro t htm
          by_cases he : t = m
          · subst t
            have hn : longer.rows.Div (m+1) = R := by simp [longer]
            rw [hn]
            simpa [longer,T.terminal,T.terminalPacket] using hm
          · have ht' : t < m := by omega
            have h₁ : t ≤ m := by omega
            have h₂ : t+1 ≤ m := by omega
            have hn : longer.rows.Div (t+1) = sub.rows.Div (t+1) := by simp [longer,h₂]
            rw [hn]
            simpa [longer,h₁,he] using T.readout t ht'

/-- The terminal aggregate and every descending target are merged once,
with actual output-ideal columns retained before the next stage. -/
def runPreparedMergedOuterFinite (basis : PreparedOuterBases D)
    (m : ℕ) (A : V) (b : PreparedMergeBasis A) : Option (PreparedOuterFiniteRows F (n+1) × Lˣ) := do
  let (R,g,f) ← runPreparedMergeFinite D hq hF A b
  let out ← runPreparedOuterChainFinite D hq hF basis m R f
  pure (out,g)

theorem runPreparedMergedOuterFinite_projection (basis : PreparedOuterBases D)
    (m : ℕ) (A : V) (b : PreparedMergeBasis A) :
    (runPreparedMergedOuterFinite D hq hF basis m A b).map
      (fun (out,g) => (out.rows,g)) = runPreparedMergedOuter D ρ hq hF basis m A b := by
  rw [runPreparedMergedOuterFinite,runPreparedMergedOuter,
    ← runPreparedMergeFinite_projection D hq hF A b]
  cases hm : runPreparedMergeFinite D hq hF A b with
  | none => rfl
  | some merge =>
    obtain ⟨R,g,f⟩ := merge
    change Option.map (fun p : PreparedOuterFiniteRows F (n+1) × Lˣ => (p.1.rows,p.2))
      ((runPreparedOuterChainFinite D hq hF basis m R f).bind _) =
      (runPreparedOuterChain D ρ hq hF basis m R).bind _
    rw [← runPreparedOuterChainFinite_projection D hq hF basis m R f]
    cases runPreparedOuterChainFinite D hq hF basis m R f <;> rfl

/-- The actual terminal packet and all actual edge packets are
authenticated, from the same returns whose projection is the old run. -/
theorem runPreparedMergedOuterFinite_trace (basis : PreparedOuterBases D)
    (m : ℕ) (A : V) (b : PreparedMergeBasis A) {out : PreparedOuterFiniteRows F (n+1)}
    {g : Lˣ} (hout : runPreparedMergedOuterFinite D hq hF basis m A b = some (out,g)) :
    runPreparedMergeFinite D hq hF A b = some (out.rows.Div m,g,out.finite m) ∧
      PreparedOuterFiniteTrace D hq hF basis m (out.rows.Div m) (out.finite m) out := by
  unfold runPreparedMergedOuterFinite at hout
  change ((runPreparedMergeFinite D hq hF A b).bind _) = some (out,g) at hout
  generalize hm : runPreparedMergeFinite D hq hF A b = merge at hout
  cases merge with
  | none => contradiction
  | some merge =>
    obtain ⟨R,g',f⟩ := merge
    change ((runPreparedOuterChainFinite D hq hF basis m R f).bind _) = some (out,g) at hout
    generalize ht : runPreparedOuterChainFinite D hq hF basis m R f = sub at hout
    cases sub with
    | none => contradiction
    | some sub =>
      change some (sub,g') = some (out,g) at hout
      obtain ⟨hs,hg⟩ := Prod.mk.inj (Option.some.inj hout)
      subst sub g'
      have hf := (runPreparedMergeFinite_read D hq hF A b hm).1
      have T := runPreparedOuterChainFinite_trace D hq hF basis m R f hf out ht
      rw [T.terminal,T.terminalPacket]
      exact ⟨rfl,T⟩

/-- Success is inherited exactly from the original prepared outer run;
this does not solve again for either the terminal or descending edges. -/
theorem runPreparedMergedOuterFinite_exact (basis : PreparedOuterBases D)
    (m : ℕ) (A : V) (b : PreparedMergeBasis A) :
    ∃ (out : PreparedOuterFiniteRows F (n+1)) (g : Lˣ),
      runPreparedMergedOuterFinite D hq hF basis m A b = some (out,g) ∧
      runPreparedMergedOuter D ρ hq hF basis m A b = some (out.rows,g) ∧
      PreparedOuterFiniteTrace D hq hF basis m (out.rows.Div m) (out.finite m) out := by
  obtain ⟨rows,g,hOld,_⟩ := runPreparedMergedOuter_exact D ρ hq hF basis m A b
  have H := runPreparedMergedOuterFinite_projection D hq hF basis m A b
  obtain ⟨⟨out,g'⟩,hOut,_⟩ := Option.map_eq_some_iff.mp (H.trans hOld)
  exact ⟨out,g',hOut,by simpa only [hOut,Option.map_some] using H.symm,
    (runPreparedMergedOuterFinite_trace D hq hF basis m A b hOut).2⟩

/-- The original finite rows of every legal factor-free level are
provided by the same outer run. C/B and their signed infinity
requirements retain the exact normal caller interface. -/
theorem runPreparedMergedOuterFinite_levels (basis : PreparedOuterBases D)
    (m : ℕ) (A : V) (b : PreparedMergeBasis A) {out : PreparedOuterFiniteRows F (n+1)}
    {g : Lˣ} (hout : runPreparedMergedOuterFinite D hq hF basis m A b = some (out,g))
    (C B : ℕ → AffineSupportFractionPacket K (n+1)) (req : ℕ → Fin (n+1) → ℤ)
    (Wlast : V)
    (hC : ∀ t ≤ m, correctionRowValue F (n+1) (C t).rows ≠ 0)
    (hB : ∀ t ≤ m, correctionRowValue F (n+1) (B t).rows ≠ 0)
    (hI : ∀ t ≤ m, req t = preparedPrincipalInfinity
      (preparedS2Target D (retainedPrincipalTarget D (m+1) out.rows.Div Wlast)
        (fun i => factorFreePacketUnit (F := F) (C i))
        (fun i => factorFreePacketUnit (F := F) (B i)) t)) :
    ∀ t ≤ m, RetainedFactorFreeLevel.Authentic D ρ hq hF
      (issuedOuterS2Level (out.finite t) (C t) (B t) (req t)) (out.rows.Div t)
      (preparedS2Target D (retainedPrincipalTarget D (m+1) out.rows.Div Wlast)
        (fun i => factorFreePacketUnit (F := F) (C i))
        (fun i => factorFreePacketUnit (F := F) (B i)) t) := by
  intro t ht
  have H := (runPreparedMergedOuterFinite_trace D hq hF basis m A b hout).2
  exact issuedOuterS2Level_auth D hq hF _ _ _ _ _ _ (H.finite t ht) (hC t ht) (hB t ht) (hI t ht)

end
end PrimeFieldFactorization.RiemannRoch
