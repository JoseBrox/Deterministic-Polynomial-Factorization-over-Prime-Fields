module

public import FactorizationAlgebra.RetainedMarkedNativeTower

/-! Exact provenance of the observed common marked tower's native
early split or its full regular trace. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d : ℕ}
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "Lf" => CoverFunctionField F (n+1)
local notation "Dv" => SplitCoverDivisor F (n+1)
local notation "Rts" => F.roots.toFinset
local notation "φ" => (algebraMap (ZMod p) K)

variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)
variable {Marks : Type} [Fintype Marks] [DecidableEq Marks] (tp : Marks → K)
variable (hp : (n+1).Prime)
variable (R : PrimeFieldScalarReader (K := K) p)
variable (prepare : NativeMarkedPrepare D hs tp hp) (start : {x : K // x ∈ F.roots.toFinset} → SplitCoverDivisor F (n+1))

local notation "run" => runPostFirstMarkedNativeTower p D hs hq tp hp R prepare start
local notation "stage" => runPostFirstMarkedNativeStage p D hs hq tp hp R
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

set_option maxHeartbeats 1500000 in
/-- Each regular edge uses the frame acquired on the literal previous
whole divisor family and the same shared selected index. A native early
split is tied to its first stage and actual regular prefix, not to an
unrelated pivot or a rerun of an individual component. -/
theorem runPostFirstMarkedNativeTower_exact
    (hn : F ≠ 1) (ho : Odd (n+1)) (hsp : F.Splits)
    (hprod : F = ∏ m, (X-C (tp m))) (hinj : Function.Injective tp) (i₀ : Rts)
    (h : (ZMod p)[X]) (hm : h.Monic) (hsplit : h.Splits) (hF : h.map φ = F)
    (hstart : ∀ i, PostFirstUniform (F := F) (n := n) (start i))
    (steps : ℕ) (out : (ℕ × NativeMarkedTowerEarly K p) ⊕ NativeMarkedTowerTrace Rts Dv Lfˣ)
    (hout : run steps = some out) :
    match out with
    | .inl (k,e) => k < steps ∧ NativeMarkedEarlyValid p h e ∧
        ∃ tr : NativeMarkedTowerTrace Rts Dv Lfˣ, run k = some (.inr tr) ∧
          ∃ fr, prepare k (tr.level k) = some fr ∧ stage (tr.level k) fr = some (.inl e)
    | .inr tr => tr.level 0 = start ∧
        (∀ k ≤ steps, ∀ i, PostFirstUniform (tr.level k i)) ∧
        ∀ k < steps, ∃ fr : PostFirstMarkedFrames D hs tp hp (tr.level k),
          prepare k (tr.level k) = some fr ∧
          ∀ i, runMarkedPostFirstStep D hs hq tp hp (tr.level k) fr i =
              some (.next (tr.selected k) (tr.level (k+1) i) (tr.correction k i)) ∧
            runPostFirstNormStep D hs hq tp hp i (fr.row i) =
              some (tr.level (k+1) i,tr.correction k i) ∧
            tr.level k i = lam (tr.level (k+1) i) + divisor (tr.correction k i) := by
  induction steps generalizing out with
  | zero =>
    change some (.inr ⟨fun _ => start,fun _ _ => 1,fun _ => 0⟩) = some out at hout
    have Eout := Option.some.inj hout
    subst out
    refine ⟨rfl,fun _ _ i => hstart i,?_⟩
    intro k hk
    omega
  | succ k ih =>
    have Hstep : run (k+1) = (run k).bind (fun old =>
        match old with
        | .inl e => some (.inl e)
        | .inr tr => do
          let fr ← prepare k (tr.level k)
          let s ← stage (tr.level k) fr
          match s with
          | .inl e => some (.inl (k,e))
          | .inr (j,next) =>
            let value i := (next i).getD (tr.level k i,1)
            some (.inr ⟨fun r i => if r = k+1 then (value i).1 else tr.level r i,
              fun r i => if r = k then (value i).2 else tr.correction r i,
              fun r => if r = k then j else tr.selected r⟩)) := by
      unfold runPostFirstMarkedNativeTower
      rw [runNativeMarkedTowerCore]
      change (run k).bind _ = (run k).bind _
      cases run k with
      | none => rfl
      | some older =>
        cases older with
        | inl early => rfl
        | inr tr =>
          cases H : prepare k (tr.level k) with
          | none => simp [H,Bind.bind,Option.bind]
          | some fr =>
            cases HE : stage (tr.level k) fr with
            | none => simp [H,HE,Bind.bind,Option.bind]
            | some out =>
              rcases out with e | ⟨j,next⟩ <;> simp [H,HE,Bind.bind,Option.bind]
    rw [Hstep] at hout
    cases Hprev : run k with
    | none => rw [Hprev] at hout; contradiction
    | some prev =>
      rw [Hprev,Option.bind_some] at hout
      have hold := ih prev Hprev
      cases prev with
      | inl e =>
        change some (.inl e) = some out at hout
        have Eout := Option.some.inj hout
        subst out
        obtain ⟨j,e⟩ := e
        exact ⟨by have := hold.1; omega,hold.2⟩
      | inr tr =>
        change ((prepare k (tr.level k)).bind _) = some out at hout
        cases Hfr : prepare k (tr.level k) with
        | none => rw [Hfr] at hout; contradiction
        | some fr =>
          rw [Hfr,Option.bind_some] at hout
          have HA := runPostFirstMarkedNativeStage_exact p D hs hq tp hp hn ho hsp
            hprod hinj i₀ R h hm hsplit hF (tr.level k) fr
          cases HB : stage (tr.level k) fr with
          | none => rw [HB] at hout; contradiction
          | some reply =>
            rw [HB] at hout
            rw [HB] at HA
            cases reply with
            | inl e =>
              change some (.inl (k,e)) = some out at hout
              have Eout := Option.some.inj hout
              subst out
              exact ⟨Nat.lt_succ_self k,HA,tr,Hprev,fr,Hfr,HB⟩
            | inr reg =>
              obtain ⟨j,next⟩ := reg
              let value i := (next i).getD (tr.level k i,1)
              let new : NativeMarkedTowerTrace Rts Dv Lfˣ :=
                ⟨fun r i => if r = k+1 then (value i).1 else tr.level r i,
                  fun r i => if r = k then (value i).2 else tr.correction r i,
                  fun r => if r = k then j else tr.selected r⟩
              have HE : some (.inr new) = some out := hout
              have Eout := Option.some.inj HE
              subst out
              obtain ⟨h0,huni,hedge⟩ := hold
              have HT (t : ℕ) (ht : t ≤ k) : new.level t = tr.level t := by
                funext i
                simp [new,show t ≠ k+1 by omega]
              refine ⟨(HT 0 (Nat.zero_le _)).trans h0,?_,?_⟩
              · intro t ht i
                by_cases he : t = k+1
                · subst t
                  obtain ⟨W,a,hn,_,_,_,hu⟩ := HA i
                  simpa [new,value,hn] using hu
                · rw [HT t (by omega)]
                  exact huni t (by omega) i
              · intro t ht
                by_cases he : t = k
                · subst t
                  rw [HT k le_rfl]
                  refine ⟨fr,Hfr,?_⟩
                  intro i
                  obtain ⟨W,a,hn,hMarked,hScalar,hSigned,_⟩ := HA i
                  simpa [new,value,hn] using And.intro hMarked (And.intro hScalar hSigned)
                · have hlt : t < k := by omega
                  rw [HT t hlt.le,HT (t+1) (by omega)]
                  obtain ⟨fr',hf',hOld⟩ := hedge t hlt
                  refine ⟨fr',hf',fun i => ?_⟩
                  simpa [new,he] using hOld i

end
end PrimeFieldFactorization.RiemannRoch
