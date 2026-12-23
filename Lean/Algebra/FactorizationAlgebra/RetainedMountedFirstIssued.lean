module

public import FactorizationAlgebra.RetainedMountedFirstLive

/-! The first callback boundary is independent of the representation of
the coefficient field. It seals the same actual shared-solver observation
and also handles the two authentic early split branches. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstIssued
noncomputable section

open MountedOwnerLoop (Banks Chart Reply prepareFirst first sealFirst sealBatch)
open MountedOwnerSeal (aggregatePacket RoundedBank shift sealOwner)
open MountedOwnerTraverse (traverse_exact)
open MountedFirstShared (receiveSelected)

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s m : ℕ}
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
local notation "Rts" => F.roots.toFinset

/-- The bijection reads positions in the given original root list,
not positions in a newly enumerated list. -/
def rootEquiv (hm : F.Monic) (hs : F.Separable) (owner : Fin m → K)
    (hprod : F = ∏ j, (X-C (owner j))) : ↥Rts ≃ Fin m := by
  let idx (i : Fin m) : ↥Rts := ⟨owner i, Multiset.mem_toFinset.mpr
    ((mem_roots hm.ne_zero).mpr (by
      rw [IsRoot.def,hprod,eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp))⟩
  have hi : Function.Injective owner := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  refine (Equiv.ofBijective idx ⟨fun i j he => hi (congrArg Subtype.val he),?_⟩).symm
  intro t
  have hE : (∏ j, (X-C (owner j))).eval t.val = 0 := by
    rw [← hprod]
    exact (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
  rw [eval_prod] at hE
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp hE
  rw [eval_sub,eval_X,eval_C,sub_eq_zero] at hj
  exact ⟨j,Subtype.ext hj.symm⟩

theorem rootEquiv_label (hm : F.Monic) (hs : F.Separable) (owner : Fin m → K)
    (hprod : F = ∏ j, (X-C (owner j))) (t : ↥Rts) :
    owner (rootEquiv hm hs owner hprod t) = t.val :=
  congrArg Subtype.val ((rootEquiv hm hs owner hprod).symm_apply_apply t)

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (port : RetainedScalarRootPort K (n+1)) (owner : Fin m → K)
variable (hprod : F = ∏ j, (X-C (owner j))) (hp : (n+1).Prime)
variable (e : ↥F.roots.toFinset ≃ Fin m)

local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D
local notation "init" => firstMarkReferenceDividend D hs

def Sealed (out : Banks K n s m) : Prop :=
  ∃ (W : Fin m → V) (old : Fin m → FirstMarkRootedN4Result K L n m),
    (∀ i, (out i).2.selected = owner i ∧ RoundedBank D hs hq (aggregatePacket (out i).2) (W i) ∧
      runFirstMarkPostNorm D hs hq port owner hprod hp (e.symm i) = some (old i,W i) ∧
      init (e.symm i) = λ₀ (W i) + divisor (old i).unit ∧ PostFirstUniform (W i)) ∧
    MountedOwnerLive.Live D 1 (∑ i, W i)

/-- Only authentic early splits or the actual sealed first banks. -/
def Exact : Reply K n s m → Prop
  | .inl (.rank _ _ a g c _) => MarkedOriginalSplit F a g c
  | .inl (.homogenizer _ a g c _) => MarkedOriginalSplit F a g c
  | .inl _ => False
  | .inr out => Sealed D hs hq port owner hprod hp e out

set_option maxHeartbeats 2700000 in
/-- Finish the already prepared vector and the one observed solver
result, without a second preparation, solver, or seal. -/
theorem from_observed (hn : 1 < Q) (f : DenseMaskRow K s)
    (hf : denseCertificatePolynomial f = F) (hsp : F.Splits)
    (he : ∀ t : ↥Rts, owner (e t) = t.val) (start : Fin m)
    (inputs : Fin m → DenseReducedN4Leading.Input K Q m s)
    (hInputs : prepareFirst (Chart.mk F f D.zeta d D.alpha owner start port hn) = some inputs)
    (hObs : MountedFirstShared.Observed D hs hq port owner hprod hp f owner inputs start e (shift n d)
      (MountedFirstShared.run F hn f D.zeta owner inputs start (shift n d))) :
    ∃ r, first (Chart.mk F f D.zeta d D.alpha owner start port hn) = some r ∧
      Exact D hs hq port owner hprod hp e r := by
  let : Fact (Nat.Prime Q) := ⟨hp⟩
  let c : Chart K n s m := Chart.mk F f D.zeta d D.alpha owner start port hn
  let finish (r : MountedFirstShared.Reply K n s m F (shift n d)) : Option (Reply K n s m) :=
    sealFirst c r
  have hRoute : first c = (MountedFirstShared.run F hn f D.zeta owner
      inputs start (shift n d)).bind finish := by
    rw [first,show prepareFirst c = some inputs from hInputs]
    rfl
  obtain ⟨entries,reply,hRun,hExact⟩ := hObs
  cases reply with
  | rank r j x g b checks =>
    exact ⟨.inl (.rank r.val j.val x g b checks),hRoute.trans (by rw [hExact.1]; rfl),hExact.2⟩
  | homogenizer j x g b checks =>
    exact ⟨.inl (.homogenizer j x g b checks),hRoute.trans (by rw [hExact.1]; rfl),hExact.2⟩
  | empty checks => exact False.elim hExact
  | selected j v checks =>
    obtain ⟨data,hShared,hCells⟩ := hExact
    let widths (i : Fin Q × Fin Q) := firstMarkInfinityWidth d i.1 i.2
    have hRecv (i : Fin m) : receiveSelected F hn f D.zeta (owner i) (inputs i)
        (shift n d) widths v = some (data i) := by
      have H := hShared
      unfold MountedFirstShared.run at H
      rw [hRun,Option.bind_some] at H
      change ((MountedOwnerTraverse.traverse fun i => receiveSelected F hn f D.zeta
        (owner i) (inputs i) (shift n d) widths v).map
          (MountedFirstShared.Reply.continued (shift := shift n d) widths j checks)) = some
            (.continued widths j checks data) at H
      obtain ⟨p,hp',he'⟩ := Option.map_eq_some_iff.mp H
      cases he'
      exact (traverse_exact _ _).mp hp' i
    have label (i : Fin m) : owner i = (e.symm i).val := by
      simpa only [Equiv.apply_symm_apply] using he (e.symm i)
    have each (i : Fin m) := by
      have h := hRecv i
      rw [label i] at h
      exact MountedFirstLive.seal_received D hs hq port owner hprod hp hn f hf (e.symm i)
        (inputs i) widths v (data i) h (hCells i)
    choose cell old W hCell hStep hSigned hUniform hBank hNo using each
    let out : Banks K n s m := fun i => ⟨_,(cell i).2⟩
    have hSeal : sealBatch c (fun _ => 2) widths data = some out := by
      apply (traverse_exact _ out).mpr
      intro i
      change (sealOwner F f D.zeta d (owner i) widths (data i)).map
        (fun p => ⟨_,p.2⟩) = some (out i)
      rw [label,hCell]
      rfl
    have hFirst : first c = some (.inr out) := by
      rw [hRoute,hShared]
      change finish (.continued widths j checks data) = _
      change (sealBatch c (fun _ => 2) widths data).map Sum.inr = _
      rw [hSeal]
      rfl
    have hLabels := MountedOwnerLoop.sealBatch_owner c (fun _ => 2) widths data out hSeal
    have hSum : (∑ t : ↥Rts, init t) = ∑ i : Fin m, init (e.symm i) :=
      Fintype.sum_equiv e _ _ fun t => by rw [Equiv.symm_apply_apply]
    have hLive : MountedOwnerLive.Live D 0 (∑ i : Fin m, init (e.symm i)) :=
      hSum ▸ MountedOwnerLive.initial_live D hs hsp
    refine ⟨.inr out,hFirst,⟨W,old,?_,?_⟩⟩
    · intro i
      exact ⟨hLabels i,⟨(hBank i).2.2.2.2.2.2.2.2.2.2,hUniform i,hNo i⟩,
        hStep i,hSigned i,hUniform i⟩
    · exact (MountedOwnerLive.live_sum_edge D _ 0 (fun i => init (e.symm i)) W
        (fun i => (old i).unit) hSigned).mp hLive

end
end PrimeFieldFactorization.RiemannRoch.MountedFirstIssued
