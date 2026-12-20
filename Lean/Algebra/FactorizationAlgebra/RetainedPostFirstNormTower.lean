module

public import FactorizationAlgebra.RetainedPostFirstNorm

/-! Regular post-first lift levels consume the same actual N4 unit
on the same dividend. The explicit first lift, preparation of the
coefficient frames, and any early nonuniform factor stay outside
this fixed-cover regular driver. -/

@[expose] public section

open scoped Polynomial BigOperators LaurentSeries Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]

local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "Rts" => F.roots.toFinset

variable (D : SplitKummerInfinityData F (n+1) d)
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
variable (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)
variable (hp : (n+1).Prime)

/-- Level zero here is already the *explicit output level two*.
The first recorded edge is the N4 step to output level three. -/
structure PostFirstNormTraceRows (F : K[X]) (n : ℕ) where
  level : ℕ → SplitCoverDivisor F (n+1)
  correction : ℕ → (CoverFunctionField F (n+1))ˣ

/-- The caller asks the preparation port on its own actual current
dividend, never on a verifier's parallel tower. None simply stops
this regular branch; it is not asserted to exhibit a factor. -/
def runPostFirstNormTower (i : Rts)
    (prepare : ℕ → (U : V) → Option (PostFirstNormRows D hs tp U))
    (start : V) : ℕ → Option (PostFirstNormTraceRows F n)
  | 0 => some ⟨fun _ => start,fun _ => 1⟩
  | k+1 => do
    let row ← runPostFirstNormTower i prepare start k
    let frame ← prepare k (row.level k)
    let (W,h) ← runPostFirstNormStep D hs hq tp hp i frame
    pure ⟨fun j => if j = k+1 then W else row.level j,
      fun j => if j = k then h else row.correction j⟩

/-- An observed regular run retains the exact prepared frame,
returned post-norm function and signed edge at every actual level. -/
theorem runPostFirstNormTower_exact (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp)
    (i : Rts) (prepare : ℕ → (U : V) → Option (PostFirstNormRows D hs tp U))
    (start : V) (hstart : PostFirstUniform start) (steps : ℕ)
    (out : PostFirstNormTraceRows F n)
    (hRun : runPostFirstNormTower D hs hq tp hp i prepare start steps = some out) :
    out.level 0 = start ∧
    (∀ j, j ≤ steps → PostFirstUniform (out.level j)) ∧
    (∀ j, j < steps →
      ∃ frame : PostFirstNormRows D hs tp (out.level j),
        prepare j (out.level j) = some frame ∧
        runPostFirstNormUnit D hs tp hp frame = some (out.correction j) ∧
        runPostFirstNormStep D hs hq tp hp i frame = some (out.level (j+1),out.correction j) ∧
        PostFirstN4Observation D hs tp hp frame (out.correction j)) ∧
    ∀ j, j < steps → out.level j = lam (out.level (j+1)) + divisor (out.correction j) := by
  induction steps generalizing out with
  | zero =>
    simp only [runPostFirstNormTower,Option.some.injEq] at hRun
    subst out
    simp [hstart]
  | succ k ih =>
    rw [runPostFirstNormTower] at hRun
    obtain ⟨row,hRow,hRun⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨frame,hframe,hRun⟩ := Option.bind_eq_some_iff.mp hRun
    obtain ⟨⟨W,h⟩,hStep,hEnd⟩ := Option.bind_eq_some_iff.mp hRun
    have H : (⟨fun j => if j = k+1 then W else row.level j,
      fun j => if j = k then h else row.correction j⟩ : PostFirstNormTraceRows F n) = out :=
      Option.some.inj hEnd
    subst out
    obtain ⟨h0,hun,hrows,hsigned⟩ := ih row hRow
    obtain ⟨W',h',hret,hretStep,hObs,_,_,_,hdiv,huniform,_⟩ :=
      runPostFirstNormStep_exact D hs hq tp hp ho hsp hprod hinj i frame
    have hout : (W',h') = (W,h) := Option.some.inj (hretStep.symm.trans hStep)
    injection hout with hW hh
    subst W'
    subst h'
    refine ⟨by simpa using h0,?_,?_,?_⟩
    · intro j hj
      by_cases hj' : j = k+1
      · simpa [hj'] using huniform
      · simpa [hj'] using hun j (by omega)
    · intro j hj
      have hfirst : j ≠ k+1 := by omega
      let S (U : V) : Prop := ∃ p : PostFirstNormRows D hs tp U,
        prepare j U = some p ∧
        runPostFirstNormUnit D hs tp hp p = some (if j = k then h else row.correction j) ∧
        runPostFirstNormStep D hs hq tp hp i p =
          some (if j+1 = k+1 then W else row.level (j+1),if j = k then h else row.correction j) ∧
        PostFirstN4Observation D hs tp hp p (if j = k then h else row.correction j)
      change S (if j = k+1 then W else row.level j)
      rw [ite_eq_right hfirst]
      unfold S
      by_cases hj' : j = k
      · subst j
        refine ⟨frame,hframe,?_,?_,?_⟩
        · simpa using hret
        · simpa using hStep
        · simpa using hObs
      · have hlt : j < k := by omega
        have hnext : j+1 ≠ k+1 := by omega
        simpa [hj',hnext] using hrows j hlt
    · intro j hj
      have hfirst : j ≠ k+1 := by omega
      by_cases hj' : j = k
      · subst j
        simpa using hdiv
      · have hlt : j < k := by omega
        have hnext : j+1 ≠ k+1 := by omega
        simpa [hfirst,hj',hnext] using hsigned j hlt

/-- Once preparation returns genuine data on each reached regular
state, the observed tower cannot fail at its N4/post-norm step. -/
theorem runPostFirstNormTower_some (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ t, (X-C (tp t))) (hinj : Function.Injective tp)
    (i : Rts) (prepare : ℕ → (U : V) → Option (PostFirstNormRows D hs tp U))
    (start : V) (steps : ℕ)
    (ready : ∀ j < steps, ∀ row : PostFirstNormTraceRows F n,
      runPostFirstNormTower D hs hq tp hp i prepare start j = some row →
      ∃ frame, prepare j (row.level j) = some frame) :
    ∃ out, runPostFirstNormTower D hs hq tp hp i prepare start steps = some out := by
  induction steps with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨row,hRow⟩ := ih (fun j hj => ready j (by omega))
    obtain ⟨frame,hframe⟩ := ready k (Nat.lt_succ_self k) row hRow
    obtain ⟨W,h,_,hStep,_,_,_,_,_,_,_⟩ := runPostFirstNormStep_exact D hs hq tp hp ho hsp hprod hinj i frame
    rw [runPostFirstNormTower]
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨row,hRow,
      Option.bind_eq_some_iff.mpr ⟨frame,hframe,Option.bind_eq_some_iff.mpr ⟨(W,h),hStep,rfl⟩⟩⟩⟩

end
end PrimeFieldFactorization.RiemannRoch
