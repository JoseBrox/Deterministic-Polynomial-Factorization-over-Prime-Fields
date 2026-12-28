import FactorizationAlgebra.RetainedPrimaryPairWindow

/-!
# First scheduled observation before opening owners

A supplied primary packet fixes the coefficient field. The first
observation can return a certified rank or homogenizer split before the
original owner chart is used. A selected observation is retained for its
existing consumer rather than normalized again.
-/

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.OwnerFreeFirstStop

noncomputable section

private abbrev Ix (n : ℕ) := Fin (n+1) × Fin (n+1)
private abbrev Entries (K : Type) [Field K] (n : ℕ) :=
  MarkedOuterFrame.Entries K (Ix n) (Ix n) (NormLeadingRow n)
private abbrev Pair (p : ℕ) := (ZMod p)[X] × (ZMod p)[X]

section Observe

variable {K : Type} [Field K] [DecidableEq K] {n s : ℕ}

/-- The literal grade-zero observation prefix; no Chart owner or start. -/
noncomputable def observe (F : K[X]) (f : DenseMaskRow K s)
    (p cardK d₀ d : ℕ) (ζ : K) (hn : 1 < n+1) (α : Fin (n+1) → K) :
    Option (MountedOwnerNormalize.Reply K n F) :=
  let prepared := FirstNativePhase.mountWithAdmission (n := n) true false false f p cardK d₀ d₀ d ζ
  let read := FirstPairAssembly.readPairsOfMount (n := n) f d₀ d₀ prepared
  let finite : Option (Ix n → Ix n → FirstPairJets.Word K d₀ d₀) :=
    some fun sb ij => (read sb ij).value
  let assembled := FirstPairLeading.assembleFrom (n := n) f d₀ d ζ hn α finite
  FirstPairLeading.runAssembled (n := n) F d ζ assembled

/-- Compatibility at the existing public stop, without using owners
until after observing the actual tag. -/
theorem observe_gradeZero {a : ℕ} [Fintype K] (c : MountedOwnerLoop.Chart K n s a)
    (p cardK d₀ : ℕ) (cert : FirstPairReceive.GradeZeroIngress c cardK d₀) :
    FirstPairReceive.runGradeZeroAtDegree c p cardK d₀ cert =
      FirstPairReceive.runObserved c (observe c.F c.cover p cardK d₀ c.d c.zeta c.order c.alpha) :=
  rfl

theorem dispatch_rank {a : ℕ} (c : MountedOwnerLoop.Chart K n s a)
    (w : Ix n → ℕ) (E : Entries K n)
    (r j : Fin (MountedOwnerNormalize.Size n w c.F))
    (tag g b : K[X]) (checks : ℕ) :
    FirstPairReceive.runObserved c (some (.normalized w E (.rank r j tag g b checks))) =
      some (.inl (.rank r.val j.val tag g b checks)) := rfl

theorem dispatch_homogenizer {a : ℕ} (c : MountedOwnerLoop.Chart K n s a)
    (w : Ix n → ℕ) (E : Entries K n) (j : ℕ)
    (tag g b : K[X]) (checks : ℕ) :
    FirstPairReceive.runObserved c (some (.normalized w E (.homogenizer j tag g b checks))) =
      some (.inl (.homogenizer j tag g b checks)) := rfl

end Observe

section Native

variable {K : Type} [Field K] {n : ℕ}
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

/-- Same literal native pair as in the public first-stop consumer.
A selected state keeps the entire existing observation, unchanged. -/
def route (R : PrimeFieldScalarReader (K := K) p) {F : K[X]} :
    Option (MountedOwnerNormalize.Reply K n F) →
      Option (Pair p ⊕ MountedOwnerNormalize.Reply K n F)
  | some (.normalized _ _ (.rank _ _ _ g b _)) =>
      some (.inl (readPrimeFieldPolynomial p R g, readPrimeFieldPolynomial p R b))
  | some (.normalized _ _ (.homogenizer _ _ g b _)) =>
      some (.inl (readPrimeFieldPolynomial p R g, readPrimeFieldPolynomial p R b))
  | some (.normalized w E (.selected j v checks)) =>
      some (.inr (.normalized w E (.selected j v checks)))
  | _ => none

private def EarlyProper (R : PrimeFieldScalarReader (K := K) p) (h : (ZMod p)[X]) :
    Option (MountedOwnerNormalize.Reply K n (h.map (algebraMap (ZMod p) K))) → Prop
  | some (.normalized _ _ (.rank _ _ _ g b _)) =>
      ProperSplit h (readPrimeFieldPolynomial p R g) (readPrimeFieldPolynomial p R b)
  | some (.normalized _ _ (.homogenizer _ _ g b _)) =>
      ProperSplit h (readPrimeFieldPolynomial p R g) (readPrimeFieldPolynomial p R b)
  | _ => True

private theorem earlyPayloadProper [CharP K p] [DecidableEq K]
    (R : PrimeFieldScalarReader (K := K) p) (h : (ZMod p)[X])
    (hm : h.Monic) (hs : h.Splits) {a g b : K[X]}
    (H : MarkedOriginalSplit (h.map (algebraMap (ZMod p) K)) a g b) :
    ProperSplit h (readPrimeFieldPolynomial p R g) (readPrimeFieldPolynomial p R b) := by
  obtain ⟨_, hp, hg, hb, _, _, _⟩ := markedEarlyPayload_labels p h hm hs H
  rw [← hg, ← hb]
  simpa only [readPrimeFieldPolynomial_map] using hp

private theorem assembled_earlyProper [CharP K p] [DecidableEq K]
    (R : PrimeFieldScalarReader (K := K) p) (h : (ZMod p)[X])
    (hm : h.Monic) (hn : h ≠ 1) (hs : h.Splits) (hsep : h.Separable) (d : ℕ) (ζ : K)
    (entries : Option (Entries K n)) :
    EarlyProper p R h
      (FirstPairLeading.runAssembled (h.map (algebraMap (ZMod p) K)) d ζ entries) := by
  cases entries with
  | none => trivial
  | some E =>
    let F := h.map (algebraMap (ZMod p) K)
    let w : Ix n → ℕ := fun i => firstMarkInfinityWidth d i.1 i.2
    let step := runMarkedBoundedNormalize w F E.finite
      (fun r j => C (n2KernelCols ζ r j)) E.leading (fun s => C (normLeadingTarget s))
    have hF : F ≠ 1 := by
      intro h1
      apply hn
      apply Polynomial.map_injective _ (algebraMap (ZMod p) K).injective
      simpa [F] using h1
    have H : MarkedBoundedExact w F E.finite (fun r j => C (n2KernelCols ζ r j))
        E.leading (fun s => C (normLeadingTarget s)) step :=
      runMarkedBoundedNormalize_exact w F (hm.map _) hF (hs.map _) (hsep.map)
        E.finite (fun r j => C (n2KernelCols ζ r j)) E.leading (fun s => C (normLeadingTarget s))
    change EarlyProper p R h (some (.normalized w E step))
    cases he : step with
    | rank r j a g b checks =>
      simp only [he, MarkedBoundedExact] at H
      simpa only [he, EarlyProper] using earlyPayloadProper p R h hm hs H.2
    | homogenizer j a g b checks =>
      simp only [he, MarkedBoundedExact] at H
      simpa only [he, EarlyProper] using earlyPayloadProper p R h hm hs H.2
    | empty checks => simp only [EarlyProper]
    | selected j v checks => simp only [EarlyProper]

private theorem route_earlyProper (R : PrimeFieldScalarReader (K := K) p) (h : (ZMod p)[X])
    (obs : Option (MountedOwnerNormalize.Reply K n (h.map (algebraMap (ZMod p) K))))
    (H : EarlyProper p R h obs) {g b : (ZMod p)[X]}
    (hr : route p R obs = some (.inl (g,b))) : ProperSplit h g b := by
  cases obs with
  | none => simp [route] at hr
  | some out =>
    cases out with
    | widthSplit a u v => simp [route] at hr
    | normalized w E r =>
      cases r with
      | rank i j a u v checks =>
        have e : (readPrimeFieldPolynomial p R u, readPrimeFieldPolynomial p R v) = (g,b) :=
          Sum.inl.inj (Option.some.inj hr)
        rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]
        exact H
      | homogenizer j a u v checks =>
        have e : (readPrimeFieldPolynomial p R u, readPrimeFieldPolynomial p R v) = (g,b) :=
          Sum.inl.inj (Option.some.inj hr)
        rw [← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2]
        exact H
      | empty checks => simp [route] at hr
      | selected j v checks => simp [route] at hr

end Native

section Schedule

open PrimaryReachedOwner (Next)
open PrimaryCoefficientHandoff (depth modulus_monic modulus_degree)
variable {p n s : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
local notation "Q" => (n+1)
variable (P : PrimaryPacket.Packet p Q) (ho : Odd Q)

abbrev FirstField (P : PrimaryPacket.Packet p Q) (ho : Odd Q) : Type :=
  PrimaryReachedOwner.Next (K₀ := PrimaryPacket.Base (n := n) P)
    (p := p) (n := n) (ell := 1) (PrimaryPacket.toTower (p := p) (n := n) P ho 1)

/-- Literal coefficient-zero reader on the same pair of scheduled
quotients. This is the existing packetNativeReader construction with
its unused marked original Input removed. -/
def packetFirstReader (P : PrimaryPacket.Packet p Q) (ho : Odd Q) : PrimeFieldScalarReader (K := FirstField P ho) p := by
  letI : Fact (Irreducible P.modulus) := ⟨P.irreducible⟩
  let R : PrimeFieldScalarReader (K := PrimaryPacket.Base P) p :=
    adjoinRootPrimeFieldScalarReader p P.monic
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible P.irreducible))
  let w := depth p Q 2
  let M := PrimaryBinomialField.modulus Q w (PrimaryPacket.omega P)
  let hM : M.Monic := modulus_monic (Nat.succ_pos n) w (PrimaryPacket.omega P)
  have hpos : 0 < M.natDegree := by
    change 0 < (PrimaryBinomialField.modulus Q w (PrimaryPacket.omega P)).natDegree
    rw [modulus_degree]
    exact pow_pos (Nat.succ_pos n) _
  let read : FirstField P ho → ZMod p :=
    fun x => R.read ((AdjoinRoot.modByMonicHom hM x).coeff 0)
  have readNative (c : ZMod p) :
      read (algebraMap (ZMod p) (FirstField P ho) c) = c := by
    rw [IsScalarTower.algebraMap_apply (ZMod p) (PrimaryPacket.Base P) (FirstField P ho)]
    change R.read ((AdjoinRoot.modByMonicHom hM
      (AdjoinRoot.mk M (C (algebraMap (ZMod p) (PrimaryPacket.Base P) c)))).coeff 0) = c
    rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hM).mpr,
      coeff_C_zero, R.onNative]
    exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hpos)
  exact ⟨read, readNative⟩

noncomputable def scheduledObservation (P : PrimaryPacket.Packet p Q) (ho : Odd Q)
    (h : (ZMod p)[X]) (f : DenseMaskRow (ZMod p) s)
    (d : ℕ) :
    Option (MountedOwnerNormalize.Reply (FirstField P ho) n
      (h.map (algebraMap (ZMod p) (FirstField P ho)))) :=
  letI : DecidableEq (FirstField P ho) := Classical.decEq _
  let e : (ZMod p) →+* FirstField P ho := algebraMap (ZMod p) (FirstField P ho)
  let ζ : FirstField P ho := algebraMap (PrimaryPacket.Base P) (FirstField P ho) (PrimaryPacket.zeta P)
  observe (n := n) (h.map e) (FinishedFieldHandoff.mapWord e f) p (PrimaryPairWindow.cardWord p n)
    (Q*d) d ζ (Fact.out : Nat.Prime Q).one_lt (fun j => ζ⁻¹ ^ j.val)

noncomputable def runScheduled (P : PrimaryPacket.Packet p Q) (ho : Odd Q)
    (h : (ZMod p)[X]) (f : DenseMaskRow (ZMod p) s) (d : ℕ) :
    Option (Pair p ⊕ MountedOwnerNormalize.Reply (FirstField P ho) n
      (h.map (algebraMap (ZMod p) (FirstField P ho)))) :=
  route p (packetFirstReader P ho) (scheduledObservation P ho h f d)

theorem runScheduled_proper (P : PrimaryPacket.Packet p Q) (ho : Odd Q)
    (h : (ZMod p)[X]) (f : DenseMaskRow (ZMod p) s) (d : ℕ)
    (hm : h.Monic) (hn : h ≠ 1) (hs : h.Splits) (hsep : h.Separable)
    {g b : (ZMod p)[X]}
    (hr : runScheduled P ho h f d = some (Sum.inl (g,b))) : ProperSplit h g b := by
  let : DecidableEq (FirstField P ho) := Classical.decEq _
  let : CharP (FirstField P ho) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (FirstField P ho)).injective p
  apply route_earlyProper p (packetFirstReader P ho) h (scheduledObservation P ho h f d) _ hr
  unfold scheduledObservation observe
  apply assembled_earlyProper p _ h hm hn hs hsep

/-- Where a marked first chart already exists, the observation and native
scalar reader are the same ones in the current GradeZero receiver. The
marked chart is used only in this comparison, not in `runScheduled`. -/
theorem scheduled_sameChart (P : PrimaryPacket.Packet p Q) (ho : Odd Q) {d a : ℕ}
    (h : (ZMod p)[X]) (f : DenseMaskRow (ZMod p) s) (_hm : h.Monic)
    (_hsep : h.Separable) (_hs : h.Splits) (_hdeg : h.natDegree = Q*d) (_hd : 0 < d)
    (t : ZMod p) (_ht : h.IsRoot t)
    (tp : Fin a → PrimaryPacket.Base P) (start : Fin a)
    (hE : 1 < orderOf (p : ZMod Q)) (hf : denseCertificatePolynomial f = h)
    (fallback : RetainedScalarRootPort
      (PrimaryFirstWindow.Coefficient (PrimaryPacket.firstInput (n := n) P ho h _hm _hsep _hs _hdeg _hd t _ht)) Q) :
    let A := PrimaryPacket.firstInput (n := n) P ho h _hm _hsep _hs _hdeg _hd t _ht
    letI : DecidableEq (PrimaryFirstWindow.Coefficient A) := Classical.decEq _
    letI : Fintype (PrimaryFirstWindow.Coefficient A) := Fintype.ofFinite _
    let c := PrimaryPairWindow.firstChart A f tp start hE fallback
    let cert := PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf
    FirstPairReceive.runGradeZeroAtDegree c p (PrimaryPairWindow.cardWord p n) (Q*d) cert =
      FirstPairReceive.runObserved c (scheduledObservation P ho h f d) ∧
    (packetFirstReader P ho).read = (PrimaryPairWindow.packetNativeReader P A 1).read := by
  exact ⟨rfl, rfl⟩

end Schedule
end
end PrimeFieldFactorization.RiemannRoch.OwnerFreeFirstStop
