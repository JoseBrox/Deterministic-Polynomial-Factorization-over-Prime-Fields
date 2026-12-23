module

public import FactorizationAlgebra.RetainedMountedOwnerLoop
public import FactorizationAlgebra.RetainedPreparedInitial

/-! The signed accumulator for the current actual mounted banks is
a proposition, not a second solver or a runtime history. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerLive

noncomputable section

open MountedOwnerLoop (Banks Chart sealBatch prepareReached reached)
open MountedOwnerSeal (seal_owner_exact aggregatePacket shift RoundedBank)
open MountedOwnerTraverse (Captured traverse_exact)

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s a : ℕ}
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
local notation "Kb" => RatFunc K
local notation "J" => Fin Q
local notation "Rts" => F.roots.toFinset
local notation "φ" => denseCertificatePolynomial

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d)
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

def LiveAt (I₀ : V) (j : ℕ) (T : V) : Prop :=
  ∃ g : Lˣ, divisor g = λ₀^[j+1] T - I₀

abbrev Live (j : ℕ) (T : V) : Prop :=
  LiveAt D (retainedInfinityAt D F.natDegree 0) j T

omit [DecidableEq K] [FiniteDimensional Kb L] in
private theorem iterate_add (j : ℕ) (x y : V) :
    λ₀^[j] (x+y) = λ₀^[j] x + λ₀^[j] y := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,map_add,Function.iterate_succ_apply',Function.iterate_succ_apply']

omit [DecidableEq K] in
/-- Moving through an actual signed edge changes the proof witness
by the same oriented deck operation; it need not be computed. -/
theorem live_edge (I₀ T T' : V) (j : ℕ) (h : Lˣ) (edge : T = λ₀ T' + divisor h) :
    LiveAt D I₀ j T ↔ LiveAt D I₀ (j+1) T' := by
  let c := (initialLambdaUnit D)^[j+1] h
  have hc : divisor c = λ₀^[j+1] (divisor h) := initialLambdaUnit_iterate_divisor D _ h
  have had : λ₀^[j+1] T - I₀ = (λ₀^[j+1+1] T' - I₀) + divisor c := by
    conv_lhs => rw [edge,iterate_add D,← Function.iterate_succ_apply,← hc]
    abel
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g/c,?_⟩
    change Multiplicative.toAdd ((coverPrincipalFinsuppHom D) (g/c)) = _
    rw [_root_.map_div]
    change divisor g - divisor c = _
    rw [hg,had,add_sub_cancel_right]
  · rintro ⟨g,hg⟩
    refine ⟨g*c,?_⟩
    change Multiplicative.toAdd ((coverPrincipalFinsuppHom D) (g*c)) = _
    rw [map_mul]
    change divisor g + divisor c = _
    rw [hg,had]

omit [DecidableEq K] in
/-- Issuing a principal merge changes the proof witness but not its
weighted level. The numerical merge does not read this witness. -/
theorem live_principal_add (I₀ T : V) (j : ℕ) (g : Lˣ) (live : LiveAt D I₀ j T) :
    LiveAt D I₀ j (T + divisor g) := by
  obtain ⟨u,hu⟩ := live
  refine ⟨u*(initialLambdaUnit D)^[j+1] g,?_⟩
  change Multiplicative.toAdd ((coverPrincipalFinsuppHom D) _) = _
  rw [map_mul]
  change divisor u + divisor ((initialLambdaUnit D)^[j+1] g) = _
  rw [hu,initialLambdaUnit_iterate_divisor,iterate_add D]
  abel

omit [DecidableEq K] in
theorem live_sum_edge (I₀ : V) (j : ℕ) {ι : Type} [Fintype ι]
    (T T' : ι → V) (h : ι → Lˣ) (edge : ∀ i, T i = λ₀ (T' i) + divisor (h i)) :
    LiveAt D I₀ j (∑ i, T i) ↔ LiveAt D I₀ (j+1) (∑ i, T' i) := by
  classical
  refine live_edge D I₀ _ _ j (∏ i, h i) ?_
  have eq : (∑ i, T i) = ∑ i, (λ₀ (T' i) + divisor (h i)) :=
    Finset.sum_congr rfl fun i _ => edge i
  have hp : divisor (∏ i, h i) = ∑ i, divisor (h i) :=
    congrArg Multiplicative.toAdd (map_prod (coverPrincipalFinsuppHom D) h Finset.univ)
  rw [eq,Finset.sum_add_distrib,map_sum,hp]

omit [DecidableEq K] [FiniteDimensional Kb L] in
private theorem iterate_sum {ι : Type} [Fintype ι] (k : ℕ) (W : ι → V) :
    λ₀^[k] (∑ i, W i) = ∑ i, λ₀^[k] (W i) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply',ih,map_sum]

omit [DecidableEq K] in
/-- The aggregate history is redundant when every original mark has
the same indexed infinity history and the labels exhaust the degree.
Its unit is the product of those exact witnesses. -/
theorem live_of_each [Fact (Nat.Prime (n+1))] {m : ℕ} (hm : m = F.natDegree) (k : ℕ) (W : Fin m → V)
    (H : ∀ i, LiveAt D (terminalInfinitySeed D) k (W i)) :
    Live D k (∑ i, W i) := by
  classical
  choose g h using H
  refine ⟨∏ i, g i,?_⟩
  have P : divisor (∏ i, g i) = ∑ i, divisor (g i) :=
    congrArg Multiplicative.toAdd (map_prod (coverPrincipalFinsuppHom D) g Finset.univ)
  have I : retainedInfinityAt D F.natDegree 0 = m • terminalInfinitySeed D := by
    rw [←hm]
    exact terminalInfinityChain_normalized D m 0 (Nat.zero_le _)
  rw [P,iterate_sum D,I]
  simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]

theorem initial_live [Fact (Nat.Prime (n+1))] (hs : F.Separable) (hsp : F.Splits) :
    Live D 0 (∑ t : Rts, firstMarkReferenceDividend D hs t) := by
  classical
  refine ⟨1,?_⟩
  have H (t : Rts) : λ₀ (firstMarkReferenceDividend D hs t) = terminalInfinitySeed D :=
    firstRamificationLift_lambda D hs t.val (firstMarkReferenceRoot D t)
  have hc : F.roots.toFinset.card = F.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hs),← hsp.natDegree_eq_card_roots]
  change divisor 1 = λ₀ (∑ t : Rts, firstMarkReferenceDividend D hs t) -
    retainedInfinityAt D F.natDegree 0
  rw [map_sum]
  simp only [H,Finset.sum_const,Finset.card_univ,Fintype.card_coe,hc]
  have hI : retainedInfinityAt D F.natDegree 0 = F.natDegree • terminalInfinitySeed D :=
    terminalInfinityChain_normalized D F.natDegree 0 (Nat.zero_le _)
  rw [hI,sub_self]
  exact congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom D).map_one)

variable (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0) (hp : (n+1).Prime)
variable (f : DenseMaskRow K s) (owner : Fin a → K) (start : Fin a)
variable (e : ↑F.roots.toFinset ≃ Fin a)
variable {U : ↑F.roots.toFinset → SplitCoverDivisor F (n+1)}

local notation "Src" => (DenseReducedN4Leading.Input K Q a s × Captured K Q)

set_option maxHeartbeats 2600000 in
/-- On one actual successful later round, the same received wraps
and sealed banks account for a signed step at each original label.
The old input-bank geometry and authenticated prepared observations
are explicit; none is a proposed signed output. -/
theorem reached_live (hn : 1 < n+1) (port : RetainedScalarRootPort K (n+1))
    (hf : φ f = F) (hv : 1 < s) (htr : F ≠ 1) (ho : Odd Q) (hsp : F.Splits)
    (he : ∀ t : ↑F.roots.toFinset, owner (e t) = t.val)
    (row : ∀ t : ↑F.roots.toFinset, PostFirstNormRows D hs owner (U t))
    (old out : Banks K n s a) (p : Fin a → Src)
    (hPrepare : prepareReached (Chart.mk F f D.zeta d D.alpha owner start port hn) old = some p)
    (hPrior : ∀ i, TerminalDenseAggregate.Authentic D hs hq (aggregatePacket (old i).2) (U (e.symm i)))
    (hWidth : ∀ (t : ↑F.roots.toFinset) i, (row t).width i =
      MountedOwnerNormalize.profile (fun j => (p j).1) (e t) i)
    (hFinite : ∀ (t : ↑F.roots.toFinset) r i, φ ((p (e t)).1.finite.finite r i) =
      postFirstN4FiniteFrame D hs owner hp (row t) r i)
    (hLead : ∀ t : ↑F.roots.toFinset, (p (e t)).1.leading =
      postFirstN4LeadingFrame D hs owner (row t))
    (auth : ∀ i, (p i).1.finite.rows = (p i).2.out.rows ∧
      MountedOwnerTraverse.Authentic D hs owner (U (e.symm i)) (row (e.symm i)) (p i).2)
    (hOut : reached (Chart.mk F f D.zeta d D.alpha owner start port hn) old = some (.inr out)) (k : ℕ) (hLive : Live D k (∑ i, U (e.symm i))) :
    ∃ (W : Fin a → V) (h : Fin a → Lˣ),
      (∀ i, TerminalDenseAggregate.Authentic D hs hq (aggregatePacket (old i).2) (U (e.symm i)) ∧
        RoundedBank D hs hq (aggregatePacket (out i).2) (W i) ∧
        runPostFirstNormStep D hs hq owner hp (e.symm i) (row (e.symm i)) = some (W i,h i) ∧
        U (e.symm i) = λ₀ (W i) + divisor (h i)) ∧ Live D (k+1) (∑ i, W i) := by
  let ctx : Chart K n s a := Chart.mk F f D.zeta d D.alpha owner start port hn
  let source := fun i : Fin a => (p i).2
  have hrootProd : F = ∏ t : ↑F.roots.toFinset, (X-C t.val) := by
    rw [Finset.prod_coe_sort F.roots.toFinset (fun t => X-C t)]
    change F = (F.roots.toFinset.val.map (fun t => X-C t)).prod
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (nodup_roots hs)]
    exact hsp.eq_prod_roots_of_monic D.monic
  have hprod : F = ∏ i : Fin a, (X-C (owner i)) := hrootProd.trans (Fintype.prod_equiv e _ _ fun t => by rw [he t])
  have hinj : Function.Injective owner := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  have obs := MountedOwnerTraverse.run_exact D hs hq owner hp row hn f hf hv htr ho hsp
    hprod hinj owner start (fun i => (p i).1) e he source (shift n d) hWidth hFinite hLead auth
  have route (r : MountedOwnerTraverse.Reply K n s a F source (shift n d))
      (hr : MountedOwnerTraverse.run F hn f D.zeta owner (fun i => (p i).1) start source (shift n d) = some r) :
      MountedOwnerLoop.sealReached ctx source r = some (.inr out) := by
    unfold reached at hOut
    rw [hPrepare] at hOut
    change (MountedOwnerTraverse.run F hn f D.zeta owner (fun i => (p i).1) start source (shift n d)).bind (MountedOwnerLoop.sealReached ctx source) =
      some (.inr out) at hOut
    rw [hr,Option.bind_some] at hOut
    exact hOut
  have label (i : Fin a) : owner i = (e.symm i).val := by simpa only [Equiv.apply_symm_apply] using he (e.symm i)
  obtain ⟨reply,_,hExact⟩ := obs
  cases reply with
  | widthSplit x g c =>
    have H := route _ hExact.1
    cases H
  | normalized w entries step =>
    cases step with
    | rank r j x g c checks =>
      have H := route _ hExact.1
      cases H
    | homogenizer j x g c checks =>
      have H := route _ hExact.1
      cases H
    | empty checks =>
      have H := route _ hExact.1
      cases H
    | selected free v checks =>
      obtain ⟨data,hOld,hOwners⟩ := hExact
      have hSeal : (sealBatch ctx (fun i => (source i).v) w data).map
          (Sum.inr : Banks K n s a → MountedOwnerLoop.Reply K n s a) = some (.inr out) := route _ hOld
      obtain ⟨banks,hBanks,hEq⟩ := Option.map_eq_some_iff.mp hSeal
      have hB : banks = out := Sum.inr.inj hEq
      subst banks
      have each (i : Fin a) : ∃ (W : V) (h : Lˣ),
          RoundedBank D hs hq (aggregatePacket (out i).2) W ∧
          runPostFirstNormStep D hs hq owner hp (e.symm i) (row (e.symm i)) = some (W,h) ∧
          U (e.symm i) = λ₀ W + divisor h := by
        obtain ⟨cell,hCell,W,h,hStep,_,_,hSigned,hBank,hU,hNo⟩ :=
          seal_owner_exact D hs hq owner hp hn f hf (e.symm i) (U (e.symm i)) (row (e.symm i)) (source i)
            (auth i).2 w v (data i) (hOwners i).2
        have hActual := (traverse_exact _ out).mp hBanks i
        rw [show (ctx : Chart K n s a).owner i = (e.symm i).val from label i,hCell] at hActual
        have hProj := Option.some.inj hActual
        exact ⟨W,h,⟨(congrArg (fun (b : Σ w, FinishedFieldHandoff.Finished K Q w s) =>
          aggregatePacket b.2) hProj) ▸ hBank.2.2.2.2.2.2.2.2.2.2,hU,hNo⟩,hStep,hSigned⟩
      classical
      choose W h hW hStep hEdge using each
      exact ⟨W,h,fun i => ⟨hPrior i,hW i,hStep i,hEdge i⟩,
        (live_sum_edge D _ k (fun i => U (e.symm i)) W h hEdge).mp hLive⟩

end
end PrimeFieldFactorization.RiemannRoch.MountedOwnerLive
