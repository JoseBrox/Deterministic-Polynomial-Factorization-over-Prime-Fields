module

public import FactorizationAlgebra.RetainedIssuedOuterChain
public import FactorizationAlgebra.RetainedTerminalSheetPacket

/-! The issued outer chain as input to the genuine unchanged factor-free
last search. The two correction packets here are literal 1/1: the
signed outer units still authenticate the chain, and the factor-free
cross equation can test the original negative target directly.
Only the named-sheet arithmetic is performed to obtain the order row. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

/-- Numeric ingress: the basis coefficients and named sheet arrays suffice.
No divisor, rational function or evaluation-oracle data occur here. -/
def issuedOuterS2NumericLevel {K : Type} [Field K] {q : ℕ} [NeZero q]
    (p : IssuedOuterFinitePacket K q) (m t : ℕ) (inf last : Fin q → ℤ) :
    RetainedFactorFreeLevel K q :=
  ⟨⟨p.width,p.cols,markedLevelOne,markedLevelOne⟩,
    fun j => markedSheetChain (m+1) last t j - markedSheetLambda inf j⟩

noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d v : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "J" => Fin (n+1)
local notation "oneRow" => markedLevelOne (K := K) (q := n+1)
variable (D : SplitKummerInfinityData F (n+1) d)
variable (hq : ((n+1 : ℕ) : K) ≠ 0) (hF : Squarefree F)
local notation "ρ" => splitInfinity_primitive D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D
local notation "Zt" => retainedPrincipalTarget D

/-- Literal coefficient layout of the unchanged factor-free solver, using
the same columns for the original divisor and a signed order row
computed from the observed named-sheet entries and terminal row only. -/
def issuedOuterS2Levels (out : PreparedOuterFiniteRows F (n+1))
    (m : ℕ) (last : J → ℤ) (t : ℕ) : RetainedFactorFreeLevel K (n+1) :=
  issuedOuterS2NumericLevel (out.finite t) m t
    (fun i => out.rows.Div t (.inr i)) last

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem issuedOuterNeutralUnit : factorFreePacketUnit (F := F) oneRow = (1 : Lˣ) := by
  apply Units.ext
  exact (factorFreePacketUnit_value _ (markedLevelOne_value (F := F) (q := n+1) ▸ one_ne_zero)).trans
    (markedLevelOne_value (F := F) (q := n+1))

private theorem issuedOuterInfinityTarget (Z : ℕ → V) (t : ℕ) :
    preparedS2Target D Z (fun _ => factorFreePacketUnit (F := F) oneRow)
      (fun _ => factorFreePacketUnit (F := F) oneRow) t = - Z t := by
  rw [preparedS2Target,sub_self,zero_sub]

omit [FiniteDimensional (RatFunc K) L] in
private theorem issuedOuterLambda_named (U : V) (j : J) :
    (lam U) (.inr j) = markedSheetLambda (fun i => U (.inr i)) j := by
  rw [principalLambda,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_apply,markedSheetLambda]
  change U (.inr j) - (coverPrincipalFinsuppDeck D) U (.inr j) = _
  rw [coverPrincipalFinsuppDeck_apply]
  rfl

omit [FiniteDimensional (RatFunc K) L] in
theorem issuedOuterS2Levels_infinity (out : PreparedOuterFiniteRows F (n+1))
    (m : ℕ) (last : J → ℤ) (t : ℕ) :
    (issuedOuterS2Levels out m last t).req =
      preparedPrincipalInfinity (-(Zt (m+1) out.rows.Div (infinityDivisorOfSheets last) t)) := by
  funext j
  change markedSheetChain (m+1) last t j -
    markedSheetLambda (fun i => out.rows.Div t (.inr i)) j = _
  rw [preparedPrincipalInfinity,neg_apply,retainedPrincipalTarget,sub_apply,
    markedSheetChain_value D,issuedOuterLambda_named D]
  ring

variable [DecidableEq K]

theorem issuedOuterS2Levels_auth (basis : PreparedOuterBases D) (m : ℕ)
    (A : V) (b : PreparedMergeBasis A) {out : PreparedOuterFiniteRows F (n+1)} {g : Lˣ}
    (hout : runPreparedMergedOuterFinite D hq hF basis m A b = some (out,g))
    (last : J → ℤ) (t : ℕ) (ht : t < m+1) :
    RetainedFactorFreeLevel.Authentic D ρ hq hF (issuedOuterS2Levels out m last t)
      (out.rows.Div t)
      (preparedS2Target D (Zt (m+1) out.rows.Div (infinityDivisorOfSheets last))
        (fun _ => factorFreePacketUnit (F := F) oneRow)
        (fun _ => factorFreePacketUnit (F := F) oneRow) t) := by
  have H := (runPreparedMergedOuterFinite_trace D hq hF basis m A b hout).2
  have h1 : correctionRowValue F (n+1) (oneRow).rows ≠ 0 :=
    markedLevelOne_value (F := F) (q := n+1) ▸ one_ne_zero
  have hr := issuedOuterS2Levels_infinity D out m last t
  rw [issuedOuterInfinityTarget D]
  exact ⟨H.finite t (by omega),h1,h1,hr⟩

/-- The signed geometry is from the exact issued merges, including the
original terminal aggregate; it does not come from neutral C/B. -/
theorem issuedOuterS2_signedChain (basis : PreparedOuterBases D) (m : ℕ)
    (A : V) (b : PreparedMergeBasis A) {out : PreparedOuterFiniteRows F (n+1)} {g : Lˣ}
    (hout : runPreparedMergedOuterFinite D hq hF basis m A b = some (out,g)) :
    out.rows.Div m = A + divisor g ∧
      ∀ t, t+1 < m+1 → out.rows.Div t =
        lam (out.rows.Div (t+1)) + divisor (out.rows.reduce t) := by
  obtain ⟨hTerminal,H⟩ := runPreparedMergedOuterFinite_trace D hq hF basis m A b hout
  obtain ⟨_,x,hIssued,_⟩ := runPreparedMergeFinite_read D hq hF A b hTerminal
  refine ⟨(runPreparedMergeIssued_read D ρ hq hF A b hIssued).2.1,?_⟩
  intro t ht
  have hh := H.readout t (by omega)
  obtain ⟨_,x,hi,_⟩ := runPreparedMergeFinite_read D hq hF
    (lam (out.rows.Div (t+1))) (basis t (out.rows.Div (t+1))) hh
  exact (runPreparedMergeIssued_read D ρ hq hF _ _ hi).2.1

/-- Preserve the original observed outer rows and merge unit, then call
the literal existing factor-free correction routine once. Keep its
failure separate from an outer merge failure. -/
def runPreparedMergedOuterS2 (basis : PreparedOuterBases D) (m : ℕ)
    (A : V) (b : PreparedMergeBasis A) (f : Fin v → K) (last : J → ℤ) :
    Option (PreparedOuterFiniteRows F (n+1) × Lˣ ×
      Option (ℕ × AffineSupportFractionPacket K (n+1))) :=
  (runPreparedMergedOuterFinite D hq hF basis m A b).map fun (out,g) =>
    (out,g,runFactorFreeRetainedCorrection d D.zeta f (issuedOuterS2Levels out m last) (m+1))

/-- A proof certificate for the exact correction returned on the actual
same outer registers. The signed target is the original Z, not its
negative tested by the bounded solver. -/
structure IssuedOuterS2Selected (f : Fin v → K) (out : PreparedOuterFiniteRows F (n+1))
    (m : ℕ) (last : J → ℤ) (s : ℕ) (a : AffineSupportFractionPacket K (n+1)) : Prop where
  legal : s < m+1
  selected : ∃ x, runFactorFreeRetained d D.zeta f (issuedOuterS2Levels out m last) (m+1) = some x ∧
    x.1 = s ∧ a = factorFreeSelectedCorrection f (issuedOuterS2Levels out m last) x
  original : ∃ g : Lˣ, correctionRowValue F (n+1) a.rows = (g : L) ∧
    divisor g = Zt (m+1) out.rows.Div (infinityDivisorOfSheets last) s ∧
    ∃ c : K, c ≠ 0 ∧ Algebra.norm (RatFunc K) (g : L) = coverConstant c
  maximal : ∀ t, s < t → t < m+1 → ¬ ∃ g : Lˣ,
    divisor g = Zt (m+1) out.rows.Div (infinityDivisorOfSheets last) t

/-- Since the infinity-only terminal row is literal, the genuine caller
has no false negative or spurious success. Every success returns its own
maximal vector's correction, with the original signed divisor and norm. -/
theorem issuedOuterS2_run_exact (basis : PreparedOuterBases D) (m : ℕ)
    (A : V) (b : PreparedMergeBasis A) {out : PreparedOuterFiniteRows F (n+1)} {g : Lˣ}
    (hout : runPreparedMergedOuterFinite D hq hF basis m A b = some (out,g))
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (last : J → ℤ)
    (hdeg : splitCoverDivisorDegree (infinityDivisorOfSheets (F := F) last) = 0) :
    let run := runFactorFreeRetainedCorrection d D.zeta f (issuedOuterS2Levels out m last) (m+1)
    (run = none ↔ ∀ t < m+1, ¬ ∃ u : Lˣ,
      divisor u = Zt (m+1) out.rows.Div (infinityDivisorOfSheets last) t) ∧
    ∀ s a, run = some (s,a) → IssuedOuterS2Selected D f out m last s a := by
  have hs := (issuedOuterS2_signedChain D hq hF basis m A b hout).2
  have H := runFactorFreeRetainedCorrection_exact D ρ hq hF f hf
    (issuedOuterS2Levels out m last) (m+1) out.rows.Div (infinityDivisorOfSheets last)
    (fun p => infinityDivisorOfSheets_affine last p) hdeg out.rows.reduce hs
    (issuedOuterS2Levels_auth D hq hF basis m A b hout last)
  refine ⟨H.1,?_⟩
  intro s a ha
  obtain ⟨hle,hw,_,_,_,_,hval,hmax⟩ := H.2 s a ha
  exact ⟨hle,hw,hval,hmax⟩

/-- The actual local solver succeeds at a specified legal level exactly
when its original signed target has a principal witness. Used only in
the proof; no additional bounded solve is made by the caller. -/
theorem issuedOuterS2_local_none_iff (basis : PreparedOuterBases D) (m : ℕ)
    (A : V) (b : PreparedMergeBasis A) {out : PreparedOuterFiniteRows F (n+1)} {g : Lˣ}
    (hout : runPreparedMergedOuterFinite D hq hF basis m A b = some (out,g))
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (last : J → ℤ)
    (hdeg : splitCoverDivisorDegree (infinityDivisorOfSheets (F := F) last) = 0)
    (t : ℕ) (ht : t < m+1) :
    let a := issuedOuterS2Levels out m last t
    solveRetainedFactorFree d D.zeta a.affine f a.req = none ↔ ¬ ∃ u : Lˣ,
      divisor u = Zt (m+1) out.rows.Div (infinityDivisorOfSheets last) t := by
  dsimp only
  let W := (infinityDivisorOfSheets (F := F) last)
  let Z := Zt (m+1) out.rows.Div W
  let u := fun _ : ℕ => factorFreePacketUnit (F := F) oneRow
  let T := preparedS2Target D Z u u
  let a := issuedOuterS2Levels out m last t
  have H := issuedOuterS2Levels_auth D hq hF basis m A b hout last t ht
  obtain ⟨e,b₀,hM,hEff⟩ := H.eBasis
  have hunit : (u t : L) = correctionRowValue F (n+1) (oneRow).rows :=
    factorFreePacketUnit_value _ H.nonzeroC
  have E := solveRetainedFactorFree_exact D ρ hq hF a.affine f hf e b₀ hM
    (m+1) t out.rows.Div W (fun p => infinityDivisorOfSheets_affine last p) hEff u u
    hunit hunit (preparedS2Target_degree_zero D Z u u t
      (retainedPrincipalTarget_degree_zero D (m+1) out.rows.Div W hdeg t))
  change solveRetainedFactorFree d D.zeta a.affine f a.req = none ↔ _
  rw [show a.req = preparedPrincipalInfinity (T t) from H.infinity]
  exact E.1.trans (not_congr (preparedS2Target_principal_iff D Z u u t))

/-- One successful original target forces this same observed caller to
return its own correction (the witness is never passed to the solver). -/
theorem runPreparedMergedOuterS2_hit (basis : PreparedOuterBases D) (m : ℕ)
    (A : V) (b : PreparedMergeBasis A) {out : PreparedOuterFiniteRows F (n+1)} {g : Lˣ}
    (hout : runPreparedMergedOuterFinite D hq hF basis m A b = some (out,g))
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (last : J → ℤ)
    (hdeg : splitCoverDivisorDegree (infinityDivisorOfSheets (F := F) last) = 0)
    (t : ℕ) (ht : t < m+1)
    (hHit : ∃ u : Lˣ, divisor u = Zt (m+1) out.rows.Div (infinityDivisorOfSheets last) t) :
    ∃ s a, runPreparedMergedOuterS2 D hq hF basis m A b f last = some (out,g,some (s,a)) ∧
      IssuedOuterS2Selected D f out m last s a ∧ t ≤ s := by
  let run := runFactorFreeRetainedCorrection d D.zeta f (issuedOuterS2Levels out m last) (m+1)
  have H := issuedOuterS2_run_exact D hq hF basis m A b hout f hf last hdeg
  have hSome : run ≠ none := fun hnone => H.1.mp hnone t ht hHit
  obtain ⟨⟨s,a⟩,hs⟩ := Option.ne_none_iff_exists'.mp hSome
  have C := H.2 s a hs
  have hle : t ≤ s := by
    by_contra! h
    exact C.maximal t h ht hHit
  refine ⟨s,a,?_,C,hle⟩
  simp only [runPreparedMergedOuterS2,hout,Option.map_some]
  exact congrArg (fun r => some (out,g,r)) hs

end
end PrimeFieldFactorization.RiemannRoch
