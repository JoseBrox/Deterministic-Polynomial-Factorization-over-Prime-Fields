module

public import FactorizationAlgebra.RetainedMountedFirstLive

/-! The first callback boundary is independent of the representation of
the coefficient field. It seals the same actual shared-solver observation
and also handles the two authentic early split branches. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SealedMarkedOrders

noncomputable section

open MountedOwnerSeal (BankExact)
open FinishedFieldHandoff (Finished)

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s l u m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
local notation "IX" => Fin Q × Fin Q

/-- The selected multiplicity is the stored nonnegative padding.
Every other original ramification center has exact order zero. -/
def Exact (hs : F.Separable) (b : Finished K Q u s) (W : V) : Prop :=
  ∀ (x : K) (hx : F.IsRoot x),
    W (.inl (markedAffineCenter (q := Q) hs x hx)) = if x = b.selected then (b.r : ℤ) else 0

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

/-- In the adaptation identity use the actual returned W itself:
the observed signed edge already says U − div(h) = λ W. -/
theorem of_lift (t : F.roots.toFinset) (f : DenseMaskRow K s)
    (w : IX → ℕ) (data : MountedOwnerWrap.Received K n s l F w (MountedOwnerSeal.shift n d))
    (cell : MountedOwnerSeal.Sealed K n s l d F w) (U W : V) (h : Lˣ)
    (hBank : BankExact D hs hq f t U W h w data cell)
    (hSigned : U = lam W + divisor h)
    (hLift : W = postNormLift D hq (splitInfinity_primitive D) hs t.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) U h) :
    Exact hs cell.2 W := by
  obtain ⟨_,_,_,_,hMark,hr,_,_,_,_,_⟩ := hBank
  have had : U - divisor h = lam W := by rw [hSigned,add_sub_cancel_right]
  have hR : (cell.2.r : ℤ) = nextNormRoundingMultiplicity
      (postNormOrbitMaximum D (U-divisor h)) := by
    rw [hr, Int.toNat_of_nonneg ((nextNormRoundingMultiplicity_range (Nat.succ_pos n) _).1)]
  intro x hx
  have H := nextNorm_round_order D hs hq t.val x
    ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) hx U h W had
  rw [← hLift] at H
  rw [H,hMark,hR]

/-- At the first seal the actual reference step already gives the
literal lift and its very same selected function. -/
theorem first (port : RetainedScalarRootPort K Q)
    (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j))) (hp : Nat.Prime Q)
    (t : F.roots.toFinset) (f : DenseMaskRow K s)
    (w : IX → ℕ) (data : MountedOwnerWrap.Received K n s l F w (MountedOwnerSeal.shift n d))
    (cell : MountedOwnerSeal.Sealed K n s l d F w) (W : V) (old : FirstMarkRootedN4Result K L n m)
    (hStep : runFirstMarkPostNorm D hs hq port tp hprod hp t = some (old,W))
    (hBank : BankExact D hs hq f t (firstMarkReferenceDividend D hs t) W old.unit w data cell)
    (hSigned : firstMarkReferenceDividend D hs t = lam W + divisor old.unit) :
    Exact hs cell.2 W := by
  have hLift : W = firstMarkReferenceRound D hs hq t old.unit := by
    obtain ⟨o,_,he⟩ := Option.map_eq_some_iff.mp hStep
    obtain ⟨ho,hw⟩ := Prod.mk.inj he
    subst o
    exact hw.symm
  exact of_lift D hs hq t f w data cell _ W old.unit hBank hSigned hLift

/-- At an ordinary seal the old row and its same selected signed step
give the orders of the actual retained bank. No solver is invoked. -/
theorem reached (tp : Fin m → K) (hp : Nat.Prime Q)
    (t : F.roots.toFinset) (f : DenseMaskRow K s)
    (w : IX → ℕ) (data : MountedOwnerWrap.Received K n s l F w (MountedOwnerSeal.shift n d))
    (cell : MountedOwnerSeal.Sealed K n s l d F w) (U W : V) (h : Lˣ)
    (row : PostFirstNormRows D hs tp U)
    (hStep : runPostFirstNormStep D hs hq tp hp t row = some (W,h))
    (hBank : BankExact D hs hq f t U W h w data cell)
    (hSigned : U = lam W + divisor h) :
    Exact hs cell.2 W := by
  obtain ⟨h',_,he⟩ := Option.map_eq_some_iff.mp hStep
  have hh : h' = h := congrArg Prod.snd he
  subst h'
  exact of_lift D hs hq t f w data cell U W h hBank hSigned (congrArg Prod.fst he).symm

end
end PrimeFieldFactorization.RiemannRoch.SealedMarkedOrders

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

/-- Proof-only readback for the very same finished bank. The stored
rows have their original pivots and the retained divisor has the exact
marked orders needed at a literal coefficient plateau. -/
structure Readback {u : ℕ} (b : FinishedFieldHandoff.Finished K Q u s) (W : V) : Prop where
  cover : denseCertificatePolynomial b.cover = F
  deck : b.zeta = D.zeta
  degree : b.d = d
  pivot : ∀ j, ShiftPivot (fun i : Fin Q => i.val * b.d) (DensePivotIdeal.bankColumn b.seed j) j
  orders : SealedMarkedOrders.Exact hs b W

def Sealed (out : Banks K n s m) : Prop :=
  ∃ (W : Fin m → V) (old : Fin m → FirstMarkRootedN4Result K L n m),
    (∀ i, (out i).2.selected = owner i ∧ RoundedBank D hs hq (aggregatePacket (out i).2) (W i) ∧
      runFirstMarkPostNorm D hs hq port owner hprod hp (e.symm i) = some (old i,W i) ∧
      init (e.symm i) = λ₀ (W i) + divisor (old i).unit ∧ Readback D hs (out i).2 (W i)) ∧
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
    have hSum : (∑ t : ↥Rts, init t) = ∑ i : Fin m, init (e.symm i) :=
      Fintype.sum_equiv e _ _ fun t => by rw [Equiv.symm_apply_apply]
    have hLive : MountedOwnerLive.Live D 0 (∑ i : Fin m, init (e.symm i)) :=
      hSum ▸ MountedOwnerLive.initial_live D hs hsp
    refine ⟨.inr out,hFirst,⟨W,old,?_,?_⟩⟩
    · intro i
      have hOrders := SealedMarkedOrders.first D hs hq port owner hprod hp (e.symm i)
        f widths (data i) (cell i) (W i) (old i) (hStep i) (hBank i) (hSigned i)
      obtain ⟨_,hCover,hDeck,hd,hSelected,_,_,_,_,hPivot,hAuth⟩ := hBank i
      exact ⟨hSelected.trans (label i).symm,⟨hAuth,hUniform i,hNo i⟩,hStep i,hSigned i,
        ⟨(congrArg denseCertificatePolynomial hCover).trans hf,hDeck,hd,
          by
            change ∀ j, ShiftPivot (shift n (cell i).2.d) (DensePivotIdeal.bankColumn (cell i).2.seed j) j
            rw [hd]
            exact hPivot,hOrders⟩⟩
    · exact (MountedOwnerLive.live_sum_edge D _ 0 (fun i => init (e.symm i)) W
        (fun i => (old i).unit) hSigned).mp hLive

end
end PrimeFieldFactorization.RiemannRoch.MountedFirstIssued
