module

public import FactorizationAlgebra.RetainedPrimaryTerminal

/-! The individual signed witnesses suffice along the reached path.
Only the terminal reader forms their aggregate, at the same observed
terminal cells. The ordinary and early branch computations are unchanged. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryPointwiseLive
noncomputable section

open MountedOwnerLive (Live LiveAt)
open PrimaryReachedOwner (Tower Next)
open PrimaryReachedDrive (Slot)
open SignedOuterDescent (Seed)

section Sum

variable {K : Type} [Field K] {F : K[X]} {n d m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d)
local notation "Q" => (n+1)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

omit [FiniteDimensional (RatFunc K) L] in
private theorem iterate_sum (j : ℕ) (W : Fin m → V) :
    lam^[j] (∑ i, W i) = ∑ i, lam^[j] (W i) := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (Function.iterate_succ_apply' (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)
        k (W i)).symm

variable [Fact (Nat.Prime (n+1))]

/-- Multiply precisely the signed witnesses of these slots. The
terminal seed is the single seed repeated once per original mark. -/
theorem aggregate (hCount : F.natDegree = m) (j : ℕ) (W : Fin m → V)
    (hEach : ∀ i, LiveAt D (terminalInfinitySeed D) j (W i)) :
    Live D j (∑ i, W i) := by
  classical
  choose c hc using hEach
  refine ⟨∏ i, c i,?_⟩
  have hseed : retainedInfinityAt D F.natDegree 0 = F.natDegree • terminalInfinitySeed D :=
    terminalInfinityChain_normalized D F.natDegree 0 (Nat.zero_le _)
  have hDiv : coverPrincipalFinsupp D (∏ i, c i) = ∑ i, coverPrincipalFinsupp D (c i) :=
    congrArg Multiplicative.toAdd (map_prod (coverPrincipalFinsuppHom D) c Finset.univ)
  rw [hDiv,iterate_sum D,hseed,hCount]
  simp only [hc,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]

/-- An authenticated original split product fixes the seed count,
without any new root ordering or reconstructed witness. -/
theorem of_product (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (j : ℕ) (W : Fin m → V) (hEach : ∀ i, LiveAt D (terminalInfinitySeed D) j (W i)) :
    Live D j (∑ i, W i) := by
  apply aggregate D _ j W hEach
  rw [hprod,natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (tp j))]
  simp

end Sum

section Ordinary

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "K" => Next T
local notation "Q" => (n+1)
local instance pointwiseNextDecEq : DecidableEq K := Classical.decEq _
variable {F : (Next T)[X]} {d s m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q

/-- No aggregate is needed or maintained at ordinary reached rounds.
The next witnesses use the same selected units and same sealed cells
of the existing actual observation. -/
theorem continued (tp : Fin m → K) (e : ↥F.roots.toFinset ≃ Fin m) (W : Fin m → V)
    (rows : ∀ t : ↥F.roots.toFinset, PostFirstNormRows D hs tp (W (e t)))
    (f : DenseMaskRow K s) (start : Fin m) (pre : Fin m → Slot K n s m)
    (level j : ℕ) (w : (Fin Q × Fin Q) → ℕ) (free checks : ℕ)
    (cells : ∀ i, MountedOwnerSeal.Sealed K n s (pre i).2.v d F w)
    (obs : MountedOwnerSeal.Observed D hs hq tp T.prime rows T.prime.one_lt f tp start
      (fun i => (pre i).1) e (fun i => (pre i).2) level (level+1) (.next level w free checks cells))
    (hEach : ∀ i, LiveAt D (terminalInfinitySeed D) j (W i)) :
    ∃ (W' : Fin m → V) (h : Fin m → Lˣ),
      ∀ i, W i = principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (W' i) +
          coverPrincipalFinsupp D (h i) ∧
        (cells i).2.selected = (e.symm i).val ∧
        MountedOwnerSeal.RoundedBank D hs hq (MountedOwnerSeal.aggregatePacket (cells i).2) (W' i) ∧
        LiveAt D (terminalInfinitySeed D) (j+1) (W' i) := by
  obtain ⟨W',h,hE⟩ := PrimaryReachedDrive.continued_edges T D hs hq tp e W rows f start pre
    level w free checks cells obs
  refine ⟨W',h,fun i => ⟨(hE i).1,(hE i).2.1,(hE i).2.2,?_⟩⟩
  exact (MountedOwnerLive.live_edge D _ _ _ j (h i) (hE i).1).mp (hEach i)

end Ordinary

section Terminal

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "KK" => Next T
local notation "Q" => (n+1)
local instance pointwiseTerminalDecEq : DecidableEq KK := Classical.decEq _
variable {d s a : ℕ} [Fact p.Prime] [Fintype (Next T)] [CharP (Next T) p] [Algebra (ZMod p) (Next T)]
variable (h : (ZMod p)[X])
local notation "F" => h.map (algebraMap (ZMod p) (Next T))
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q
variable [Fact (Irreducible (coverKummerPolynomial (h.map (algebraMap (ZMod p) (Next T))) (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField (h.map (algebraMap (ZMod p) (Next T))) (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField (h.map (algebraMap (ZMod p) (Next T))) (n+1))]
variable (D : SplitKummerInfinityData (h.map (algebraMap (ZMod p) (Next T))) (n+1) d)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)

/-- Use the very same terminal observation of the reached driver; it
already indexes every original marked root once. Form the aggregate
only here, then use the unchanged terminal reader and native selector.
An early, ordinary or refused reply cannot be passed to this theorem. -/
theorem native_of_individual
    (hm : h.Monic) (hsp : h.Splits) (hs : h.Separable) (hne : h ≠ 1)
    (f : DenseMaskRow KK s) (hf : denseCertificatePolynomial f = F)
    (hq3 : 3 ≤ Q) (hWindow : 3 ≤ ell+1 ∧ ell+1 ≤ PrimaryReachedDrive.windowCap T f)
    (tp : Fin (a+1) → KK) (e : ↥(F).roots.toFinset ≃ Fin (a+1)) (W : Fin (a+1) → V)
    (rows : ∀ t : ↥(F).roots.toFinset, PostFirstNormRows D (hs.map) tp (W (e t)))
    (start : Fin (a+1)) (pre : Fin (a+1) → Slot KK n s (a+1))
    (w : Fin Q × Fin Q → ℕ) (free checks : ℕ)
    (cells : ∀ i, MountedOwnerSeal.Sealed KK n s (pre i).2.v d F w)
    (obs : MountedOwnerSeal.Observed D (hs.map) hq tp T.prime rows T.prime.one_lt f tp start
      (fun i => (pre i).1) e (fun i => (pre i).2) (ell+1) (PrimaryReachedDrive.windowCap T f)
      (.terminal (ell+1) w free checks cells))
    (hEach : ∀ i, LiveAt D (terminalInfinitySeed D) (ell+1-2) (W i))
    (port : RetainedScalarRootPort KK Q) (reader : PrimeFieldScalarReader (K := KK) p) :
    let m₀ := (Q-1)*(F).natDegree.factorization Q
    ∃ (x : SignedOuterDescent.Trace KK Q m₀) (reply : SignedOuterNative.NativeOut KK p Q),
      PrimaryTerminal.nativeOf T h hm f D.zeta port reader
        (.terminal (source := fun i => (pre i).2) (ell+1) w free checks cells) = some reply ∧
      markedNativeReplyProper p h reply.2.2 ∧ SignedOuterNative.OnChart p h hm f D.zeta x port reply := by
  let _ : Fact (Nat.Prime Q) := ⟨T.prime⟩
  have hCount : (F).natDegree = a+1 := by
    have hc := Fintype.card_congr e
    rw [Fintype.card_fin,Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots (hs.map))] at hc
    exact (hsp.map _).natDegree_eq_card_roots.trans hc
  have hLive := aggregate D hCount (ell+1-2) W hEach
  obtain ⟨_,_,_,x,r,_,_,_,_,hr,hProper,hChart⟩ :=
    PrimaryTerminal.native_of_observed T h D hq hm hsp hs hne f hf hq3 hWindow tp e W rows start pre
      w free checks cells obs hLive port reader
  exact ⟨x,r,hr,hProper,hChart⟩

end Terminal
end
end PrimeFieldFactorization.RiemannRoch.PrimaryPointwiseLive
