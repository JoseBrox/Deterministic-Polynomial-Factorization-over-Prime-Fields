module

public import FactorizationAlgebra.RetainedMountedOwnerLive
public import FactorizationAlgebra.RetainedMountedFirstContinue

/-! The proof-only signed invariant starts from the actual first
ramified shared selection, and the same sealed finite banks. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstLive

noncomputable section

open MountedOwnerLoop (Banks Chart sealBatch prepareFirst first)
open MountedOwnerSeal (aggregatePacket shift sealOwner BankExact RoundedBank)
open MountedOwnerTraverse (traverse_exact)
open MountedOwnerLive (Live live_sum_edge initial_live)
open MountedFirstShared (Received OwnerExact receiveSelected)

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s a m : ℕ}
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
local notation "Kb" => RatFunc K
local notation "B" => CoverAffineIntegral F Q
local notation "A" => K[X]
local notation "J" => Fin Q
local notation "Ix" => (J × J)
local notation "Rts" => F.roots.toFinset
local notation "φ" => denseCertificatePolynomial

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D
local notation "init" => firstMarkReferenceDividend D hs
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "read" => DenseN4Wrap.read (F := F)
local instance mountedFirstLiveDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L

set_option maxHeartbeats 2300000 in
/-- Authenticate the first marked finish from the actual shared
receiver. The ordered pre-bank supplies colength directly. -/
theorem seal_received (port : RetainedScalarRootPort K Q) (tp : Fin m → K)
    (hprod : F = ∏ j, (X-C (tp j))) (hp : (n+1).Prime)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (t : Rts)
    (input : DenseReducedN4Leading.Input K Q m s) (w : Ix → ℕ)
    (v : Fin (MountedOwnerNormalize.Size n w F) → K[X])
    (data : Received K n s F w (shift n d))
    (hr : receiveSelected F hn f D.zeta t.val input (shift n d) w v = some data)
    (hData : OwnerExact D hs hq port tp hprod hp f t input (shift n d) w v data) :
    ∃ cell, ∃ (old : FirstMarkRootedN4Result K L n m) (W : V),
      sealOwner F f D.zeta d t.val w data = some cell ∧
      runFirstMarkPostNorm D hs hq port tp hprod hp t = some (old,W) ∧
      init t = λ₀ W + divisor old.unit ∧ PostFirstUniform W ∧
      BankExact D hs hq f t (init t) W old.unit w data cell ∧
      TerminalRoundedDenominator.NoInertSupport D W := by
  obtain ⟨_,_,old,W,E,hStep,_,_,_,_,hE,had,hSigned,hUniform,hb,he,hPiv,hSpan⟩ := hData
  have hPre : MountedFirstSolve.runPre hn f D.zeta t.val input data.2.1 (shift n d) = some data.2.2 := by
    unfold receiveSelected at hr
    obtain ⟨tail,hTail,hEq⟩ := Option.map_eq_some_iff.mp hr
    rw [← hEq]
    exact hTail
  let pre := data.2.2.2.1
  let I := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (init t-divisor old.unit)))
  let G := DensePivotIdeal.bankColumn pre
  have hDistinct : ShiftDistinct (shift n d) G := by
    intro i j k hi hj
    exact (shiftedPivot_unique _ _ (hPiv i) hi).trans (shiftedPivot_unique _ _ hj (hPiv j))
  have hspan' : Submodule.span A (Set.range fun i => (β).equivFun.symm (G i)) = I.restrictScalars A := by
    simpa only [DenseRefreshMod.read,DenseRefreshPivot.rows_read] using hSpan
  obtain ⟨_,c,hc⟩ := DensePivotIdeal.ordered_basis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    G (shift n d) I (effectiveAffineIdeal_ne_bot _) hDistinct hspan'
  have hc' (i : J) : (c i).val = dec (DenseRefreshPivot.rows pre i) := by
    simpa only [DenseRefreshMod.read,DenseRefreshPivot.rows_read] using hc i
  have hCol := MountedFirstContinue.first_colength D hs hq hn f hf t input data.2.1 old.unit hb he
    (shift n d) data.2.2.1 pre data.2.2.2.2 hPre hPiv c hc'
  obtain ⟨cell,hCell,hExact⟩ := MountedOwnerSeal.seal_of_adapted D hs hq hn f hf t (init t) E old.unit
    hE had w data hSpan hCol
  have hW : W = postNormLift D hq (splitInfinity_primitive D) hs t.val (firstMarkReferenceRoot D t) (init t) old.unit := by
    unfold runFirstMarkPostNorm at hStep
    obtain ⟨other,_,H⟩ := Option.map_eq_some_iff.mp hStep
    obtain ⟨ho,hw⟩ := Prod.mk.inj H
    simpa only [ho,firstMarkReferenceRound] using hw.symm
  have hNo := TerminalRoundedDenominator.lift_noInert D hs hq t.val
    (firstMarkReferenceRoot D t) (init t) W old.unit hW hSigned
  exact ⟨cell,old,W,hCell,hStep,hSigned,hUniform,hW.symm ▸ hExact,hNo⟩

set_option maxHeartbeats 3500000 in
/-- Initialize the actual fixed-field loop after the first ramified
selection. It owns all labels in their original order. Success and
the geometric first norm promises remain explicit. -/
theorem first_live [Fact (Nat.Prime (n+1))] (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (htr : F ≠ 1) (ho : Odd Q) (hsp : F.Splits) (hd : 1 ≤ d)
    (owner : Fin a → K) (start : Fin a) (e : ↑F.roots.toFinset ≃ Fin a)
    (he : ∀ t : ↑F.roots.toFinset, owner (e t) = t.val)
    (hprod : F = ∏ i, (X-C (owner i))) (hp : (n+1).Prime)
    (promise : ∀ t : ↑F.roots.toFinset, FirstMarkNormPromise D hs t)
    (out : Banks K n s a)
    (hOut : first (Chart.mk F f D.zeta d D.alpha owner start port hn) = some (.inr out)) :
    ∃ (W : Fin a → V) (old : Fin a → FirstMarkRootedN4Result K L n a),
      (∀ i, RoundedBank D hs hq (aggregatePacket (out i).2) (W i) ∧
        runFirstMarkPostNorm D hs hq port owner hprod hp (e.symm i) = some (old i,W i) ∧
        init (e.symm i) = λ₀ (W i) + divisor (old i).unit ∧ PostFirstUniform (W i)) ∧
      Live D 1 (∑ i, W i) := by
  let ctx : Chart K n s a := Chart.mk F f D.zeta d D.alpha owner start port hn
  unfold first at hOut
  obtain ⟨inputs,hInputs,hOut⟩ := Option.bind_eq_some_iff.mp hOut
  obtain ⟨prev,hPrev,hOut⟩ := Option.bind_eq_some_iff.mp hOut
  have hMounted (i : Fin a) : MountedFirstFrame.runMountedFirstFrame port hn f D.zeta d D.alpha (owner i) owner =
      some (inputs i) := (traverse_exact _ inputs).mp hInputs i
  have hObs := MountedFirstShared.run_exact D hs hq port owner hprod hp hn f hf hv htr ho hsp hd
    owner inputs start e he (shift n d) promise hMounted
  have label (i : Fin a) : owner i = (e.symm i).val := by simpa only [Equiv.apply_symm_apply] using he (e.symm i)
  have route (r : MountedFirstShared.Reply K n s a F (shift n d))
      (hr : MountedFirstShared.run F hn f D.zeta owner inputs start (shift n d) = some r) :
      MountedOwnerLoop.sealFirst ctx r = some (.inr out) := by
    have H := Option.some.inj (hPrev.symm.trans hr)
    simpa only [← H] using hOut
  obtain ⟨entries,reply,hShared,hExact⟩ := hObs
  cases reply with
  | rank r j x g c checks =>
    have H := route _ hExact.1
    cases H
  | homogenizer j x g c checks =>
    have H := route _ hExact.1
    cases H
  | empty checks => exact False.elim hExact
  | selected j v checks =>
    obtain ⟨data,hOld,hOwners⟩ := hExact
    let w (i : Ix) := firstMarkInfinityWidth d i.1 i.2
    have hRecv (i : Fin a) : receiveSelected F hn f D.zeta (owner i) (inputs i)
        (shift n d) w v = some (data i) := by
      unfold MountedFirstShared.run at hOld
      rw [hShared,Option.bind_some] at hOld
      change ((MountedOwnerTraverse.traverse fun i => receiveSelected F hn f D.zeta (owner i) (inputs i)
        (shift n d) w v).map (MountedFirstShared.Reply.continued (shift := shift n d) w j checks)) =
          some (.continued w j checks data) at hOld
      obtain ⟨p,hp',H⟩ := Option.map_eq_some_iff.mp hOld
      cases H
      exact (traverse_exact _ _).mp hp' i
    have hSeal : (sealBatch ctx (fun _ => 2) w data).map
        (Sum.inr : Banks K n s a → MountedOwnerLoop.Reply K n s a) = some (.inr out) := route _ hOld
    obtain ⟨b,hBanks,hEq⟩ := Option.map_eq_some_iff.mp hSeal
    have H : b = out := Sum.inr.inj hEq
    subst b
    have each (i : Fin a) : ∃ (W : V) (old : FirstMarkRootedN4Result K L n a),
        RoundedBank D hs hq (aggregatePacket (out i).2) W ∧
        runFirstMarkPostNorm D hs hq port owner hprod hp (e.symm i) = some (old,W) ∧
        init (e.symm i) = λ₀ W + divisor old.unit ∧ PostFirstUniform W := by
      have hr := hRecv i
      rw [label i] at hr
      obtain ⟨cell,old,W,hCell,hStep,hSigned,hU,hBank,hNo⟩ :=
        seal_received D hs hq port owner hprod hp hn f hf (e.symm i) (inputs i)
          w v (data i) hr (hOwners i)
      have hB := (traverse_exact _ out).mp hBanks i
      rw [show ctx.owner i = (e.symm i).val from label i,hCell] at hB
      have hProj := Option.some.inj hB
      exact ⟨W,old,⟨(congrArg (fun (b : Σ w, FinishedFieldHandoff.Finished K Q w s) => aggregatePacket b.2)
        hProj) ▸ hBank.2.2.2.2.2.2.2.2.2.2,hU,hNo⟩,hStep,hSigned,hU⟩
    classical
    choose W old hW hStep hSigned hU using each
    have hSum : (∑ t : Rts, init t) = ∑ i : Fin a, init (e.symm i) :=
      Fintype.sum_equiv e _ _ fun t => by rw [Equiv.symm_apply_apply]
    have hLive : Live D 0 (∑ i : Fin a, init (e.symm i)) := hSum ▸ initial_live D hs hsp
    exact ⟨W,old,fun i => ⟨hW i,hStep i,hSigned i,hU i⟩,
      (live_sum_edge D _ 0 (fun i => init (e.symm i)) W (fun i => (old i).unit) hSigned).mp hLive⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedFirstLive
