module

public import FactorizationAlgebra.RetainedMarkedPivotScan
public import FactorizationAlgebra.FirstPassKernel

/-! Greedy pivot elimination on polynomial representatives of the marks, with exact scalar specialization. -/
@[expose] public section

open scoped Polynomial Matrix
open Polynomial PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {N : ℕ}
abbrev MarkedMatrix (K : Type) [Semiring K] (N : ℕ) := Matrix (Fin N) (Fin N) K[X]

def markedSpecialize (A : MarkedMatrix K N) (x : K) : Matrix (Fin N) (Fin N) K :=
  fun i j => (A i j).eval x

inductive MarkedRankTest (K : Type) [Semiring K] (N : ℕ) where
  | noPivot (checks : ℕ)
  | pivot (row : Fin N) (inverse : K[X]) (checks : ℕ)
  | mixed (row : Fin N) (word left right : K[X]) (checks : ℕ)

def markedScanColumn (F : K[X]) (A : MarkedMatrix K N) (used : List (Fin N))
    (j : Fin N) : List (Fin N) → ℕ → MarkedRankTest K N
  | [], t => .noPivot t
  | r :: rs, t =>
    if r ∈ used then markedScanColumn F A used j rs t
    else match markedGuard F (A r j) with
      | .zero => markedScanColumn F A used j rs (t+1)
      | .unit b => .pivot r b (t+1)
      | .mixed g c => .mixed r (A r j) g c (t+1)

def markedPivotMatrix (F : K[X]) (A : MarkedMatrix K N)
    (r j : Fin N) (b : K[X]) : MarkedMatrix K N :=
  fun i k =>
    if i = r then (b * A r k) %ₘ F
    else (A i k - A i j * (b * A r k)) %ₘ F

theorem markedPivotMatrix_specialize {F : K[X]} (A : MarkedMatrix K N)
    (r j : Fin N) (b : K[X]) {x : K} (hx : F.eval x = 0)
    (hn : (A r j).eval x ≠ 0) (hb : b.eval x = ((A r j).eval x)⁻¹) :
    markedSpecialize (markedPivotMatrix F A r j b) x =
      discoverPivotMatrix (markedSpecialize A x) r j := by
  ext i k
  rw [discoverPivotMatrix_apply _ _ _ hn]
  by_cases H : i = r <;>
    simp [markedSpecialize, markedPivotMatrix, H, splitPivotResidue_eval _ _ _ hx, hb]

structure MarkedRankState (K : Type) [Semiring K] (N : ℕ) where
  matrix : MarkedMatrix K N
  rows : List (Fin N)
  cols : List (Fin N)
  checks : ℕ

inductive MarkedRankReply (K : Type) [Semiring K] (N : ℕ) where
  | regular (state : MarkedRankState K N)
  | mixed (row col : Fin N) (word left right : K[X]) (checks : ℕ)

def markedGreedyLoop (F : K[X]) (st : MarkedRankState K N) :
    List (Fin N) → MarkedRankReply K N
  | [] => .regular st
  | j :: js =>
    match markedScanColumn F st.matrix st.rows j (List.finRange N) st.checks with
    | .noPivot t => markedGreedyLoop F { st with checks := t } js
    | .pivot r b t => markedGreedyLoop F ⟨markedPivotMatrix F st.matrix r j b,
        r :: st.rows, j :: st.cols, t⟩ js
    | .mixed r a g c t => .mixed r j a g c t

def runMarkedGreedyPivot (F : K[X]) (A : MarkedMatrix K N) : MarkedRankReply K N :=
  markedGreedyLoop F ⟨A,[],[],0⟩ (List.finRange N)

def MarkedColumnExact (F : K[X]) (hit : MarkedRankTest K N)
    (A : MarkedMatrix K N) (used : List (Fin N)) (j : Fin N) (rs : List (Fin N)) : Prop :=
  match hit with
  | .noPivot _ => ∀ x, F.eval x = 0 →
      rs.find? (fun r => decide (r ∉ used) && decide ((A r j).eval x ≠ 0)) = none
  | .pivot r b _ => ∀ x, F.eval x = 0 →
      rs.find? (fun r => decide (r ∉ used) && decide ((A r j).eval x ≠ 0)) = some r ∧
      (A r j).eval x ≠ 0 ∧ b.eval x = ((A r j).eval x)⁻¹
  | .mixed r a g c _ => a = A r j ∧ MarkedOriginalSplit F a g c

theorem markedScanColumn_exact {F : K[X]} (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (A : MarkedMatrix K N) (used : List (Fin N)) (j : Fin N) (rs : List (Fin N)) (t : ℕ) :
    MarkedColumnExact F (markedScanColumn F A used j rs t) A used j rs := by
  induction rs generalizing t with
  | nil => simp [markedScanColumn, MarkedColumnExact]
  | cons r rs ih =>
    rw [markedScanColumn]
    by_cases hr : r ∈ used
    · rw [ite_eq_left hr]
      specialize ih t
      cases h : markedScanColumn F A used j rs t <;>
        simpa [h, MarkedColumnExact, List.find?, hr] using ih
    · rw [ite_eq_right hr]
      have H := markedGuard_exact (a := A r j) hm hs hsep
      cases h : markedGuard F (A r j) with
      | zero =>
        rw [h] at H
        change ∀ x, F.eval x = 0 → (A r j).eval x = 0 at H
        specialize ih (t+1)
        cases h' : markedScanColumn F A used j rs (t+1) with
        | noPivot =>
          intro x hx
          rw [h'] at ih
          simpa [List.find?, hr, H x hx] using ih x hx
        | pivot =>
          intro x hx
          rw [h'] at ih
          simpa [List.find?, hr, H x hx] using ih x hx
        | mixed =>
          rwa [h'] at ih
      | unit b =>
        rw [h] at H
        intro x hx
        have G := H x hx
        exact ⟨by simp [List.find?, hr, G.1],G⟩
      | mixed g c =>
        rw [h] at H
        exact ⟨rfl,H⟩

/-- Neither a second scalar solve nor a chosen row is needed here. -/
theorem markedGreedyLoop_exact {F : K[X]} (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (st : MarkedRankState K N) (js : List (Fin N)) :
    match markedGreedyLoop F st js with
    | .regular out => ∀ x, F.eval x = 0 →
        discoverStateLoop (markedSpecialize st.matrix x) st.rows st.cols js =
          ⟨markedSpecialize out.matrix x,out.rows,out.cols⟩
    | .mixed _ _ a g c _ => MarkedOriginalSplit F a g c := by
  induction js generalizing st with
  | nil => intro x hx; rfl
  | cons j js ih =>
    rw [markedGreedyLoop]
    have H := markedScanColumn_exact hm hs hsep st.matrix st.rows j (List.finRange N) st.checks
    cases h : markedScanColumn F st.matrix st.rows j (List.finRange N) st.checks with
    | noPivot t =>
      rw [h] at H
      let S : MarkedRankState K N := {st with checks := t}
      specialize ih S
      change (match markedGreedyLoop F S js with
        | .regular out => _
        | .mixed _ _ a g c _ => _)
      cases h' : markedGreedyLoop F S js with
      | regular out =>
        rw [h'] at ih
        intro x hx
        have hx' : (List.finRange N).find? (fun r => decide (r ∉ st.rows) &&
            decide (markedSpecialize st.matrix x r j ≠ 0)) = none := H x hx
        rw [discoverStateLoop]
        dsimp only
        rw [hx']
        dsimp only
        exact ih x hx
      | mixed r k a g c u =>
        rwa [h'] at ih
    | pivot r b t =>
      rw [h] at H
      let S : MarkedRankState K N :=
        ⟨markedPivotMatrix F st.matrix r j b,r::st.rows,j::st.cols,t⟩
      specialize ih S
      change (match markedGreedyLoop F S js with
        | .regular out => _
        | .mixed _ _ a g c _ => _)
      cases h' : markedGreedyLoop F S js with
      | regular out =>
        rw [h'] at ih
        intro x hx
        have Hx := H x hx
        have hx' : (List.finRange N).find? (fun r => decide (r ∉ st.rows) &&
            decide (markedSpecialize st.matrix x r j ≠ 0)) = some r := Hx.1
        rw [discoverStateLoop]
        dsimp only
        rw [hx']
        dsimp only
        rw [← markedPivotMatrix_specialize st.matrix r j b hx Hx.2.1 Hx.2.2]
        exact ih x hx
      | mixed r k a g c u =>
        rwa [h'] at ih
    | mixed r a g c t =>
      rw [h] at H
      exact H.2

def markedScanChecks : MarkedRankTest K N → ℕ
  | .noPivot t | .pivot _ _ t | .mixed _ _ _ _ t => t

theorem markedScanColumn_checks (F : K[X]) (A : MarkedMatrix K N)
    (used : List (Fin N)) (j : Fin N) (rs : List (Fin N)) (t : ℕ) :
    markedScanChecks (markedScanColumn F A used j rs t) ≤ t + rs.length := by
  induction rs generalizing t with
  | nil => simp [markedScanColumn,markedScanChecks]
  | cons r rs ih =>
    rw [markedScanColumn]
    split
    · have H := ih t
      simp only [List.length_cons]
      omega
    · cases h : markedGuard F (A r j) with
      | zero => simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (t+1)
      | unit b => change t+1 ≤ t+(r::rs).length
                  simp only [List.length_cons]
                  omega
      | mixed g c => change t+1 ≤ t+(r::rs).length
                     simp only [List.length_cons]
                     omega

def markedRankChecks : MarkedRankReply K N → ℕ
  | .regular st => st.checks
  | .mixed _ _ _ _ _ t => t

theorem markedGreedyLoop_checks (F : K[X]) (st : MarkedRankState K N) (js : List (Fin N)) :
    markedRankChecks (markedGreedyLoop F st js) ≤ st.checks + js.length * N := by
  induction js generalizing st with
  | nil => simp [markedGreedyLoop,markedRankChecks]
  | cons j js ih =>
    rw [markedGreedyLoop]
    have H := markedScanColumn_checks F st.matrix st.rows j (List.finRange N) st.checks
    cases h : markedScanColumn F st.matrix st.rows j (List.finRange N) st.checks with
    | noPivot t =>
      simp only [h, markedScanChecks,List.length_finRange] at H
      exact (ih {st with checks := t}).trans (by
        change t + js.length * N ≤ _
        rw [List.length_cons,Nat.succ_mul]
        omega)
    | pivot r b t =>
      simp only [h, markedScanChecks,List.length_finRange] at H
      exact (ih ⟨markedPivotMatrix F st.matrix r j b,r::st.rows,j::st.cols,t⟩).trans (by
        change t + js.length * N ≤ _
        rw [List.length_cons,Nat.succ_mul]
        omega)
    | mixed r a g c t =>
      simp only [h, markedScanChecks,List.length_finRange] at H
      change t ≤ _
      rw [List.length_cons,Nat.succ_mul]
      omega

end
end PrimeFieldFactorization.RiemannRoch
