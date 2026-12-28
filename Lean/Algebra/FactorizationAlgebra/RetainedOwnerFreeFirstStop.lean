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

/-!
## Leading reflection of the selected first-mark data

The following proof relates the cyclic coefficient action to the
regular leading section. It does not construct an additional solver
input or change the execution path.
-/

section SelectedRegularReflection

open scoped LaurentSeries Matrix

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
local notation "Ap" => K[X]
local notation "L" => CoverFunctionField F (n+1)
local notation "B" => RatFunc K
local notation "Kb" => RatFunc K
local notation "T" => LaurentSeries K
local notation "V" => SplitCoverDivisor F (n+1)
local notation "J" => Fin (n+1)

variable (D : SplitKummerInfinityData F (n+1) d)
variable (hs : F.Separable) (t : K) (ht : F.IsRoot t)
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one
local notation "ev" => coverInfinityMap D
local notation "rot" => Equiv.symm (finRotate (n+1))
local notation "Efirst" => firstRamificationLift (q := (n+1)) hs t ht

private theorem selectedGauge_rot_iter (b : ℕ) (j : J) :
    (rot^[b]) j = j - Fin.ofNat (n+1) b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply',ih,finRotate_symm_apply]
    have H : Fin.ofNat (n+1) (b+1) = Fin.ofNat (n+1) b + 1 := by
      apply Fin.ext
      exact Nat.add_mod b 1 (n+1)
    rw [H]
    abel

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional B L] [IsGalois B L] in
private theorem selectedGaugeWeightedShift_mul_apply (γ : T) (A : Matrix J J T) (i k : J) :
    let w (j : J) : T := if j = 0 then γ else 1
    let U : Matrix J J T := fun j l => if rot j = l then w j else 0
    (U * A) i k = w i * A (rot i) k := by
  let w (j : J) : T := if j = 0 then γ else 1
  let U : Matrix J J T := fun j l => if rot j = l then w j else 0
  change (U * A) i k = w i * A (rot i) k
  rw [Matrix.mul_apply,Finset.sum_eq_single (rot i)]
  · simp [U]
  · intro l _ hl
    change (if rot i = l then w i else 0) * A l k = 0
    rw [ite_eq_right (Ne.symm hl),zero_mul]
  · simp

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional B L] [IsGalois B L] in
private theorem selectedGaugeWeightedShift_pow_entries (γ : T) (b : ℕ) (hb : b ≤ n+1) (i k : J) :
    let U : Matrix J J T := fun j l => if rot j = l then (if j = 0 then γ else 1) else 0
    (U ^ b) i k = if (rot^[b]) i = k then (if i.val < b then γ else 1) else 0 := by
  let w (j : J) : T := if j = 0 then γ else 1
  let U : Matrix J J T := fun j l => if rot j = l then w j else 0
  have hrow (A : Matrix J J T) (j l : J) :
      (U * A) j l = w j * A (rot j) l :=
    selectedGaugeWeightedShift_mul_apply γ A j l
  have hr0 : rot (0 : J) = Fin.last n :=
    (Equiv.symm_apply_eq _).mpr finRotate_last.symm
  have hpow : ∀ b : ℕ, b ≤ n+1 → ∀ i k : J,
      (U ^ b) i k = if (rot^[b]) i = k then (if i.val < b then γ else 1) else 0 := by
    intro b
    induction b with
    | zero =>
        intro _ i k
        simp [Matrix.one_apply]
    | succ b ih =>
        intro hb i k
        rw [pow_succ' U b,hrow,ih (by omega) (rot i) k,Function.iterate_succ_apply]
        by_cases hi : i = 0
        · subst i
          simp [w,hr0,show ¬ n < b by omega,mul_ite]
        · have hi' : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_ne_zero_iff.mpr hi)
          have hlt : (rot i).val < b ↔ i.val < b+1 := by
            rw [coe_finRotate_symm_of_ne_zero hi]
            omega
          simp only [w,ite_eq_right hi,one_mul,hlt]
  exact hpow b hb i k

omit [FiniteDimensional B L] [IsGalois B L] in
/-- The diagonal of the proof-side cyclic action's power reads the actual
grade-zero coefficient. The Laurent shift needs no field norm witness. -/
private theorem selectedGaugeWeightedPower_diagonal (G : B) (a : J → L) (m : ℕ) (j : J) :
    let U : Matrix J J T := fun i k =>
      if rot i = k then (if i = 0 then infinityRatFuncMap G else 1) else 0
    let A : Matrix J J T :=
      ∑ b : J, Matrix.diagonal (fun i => ev i (a b)) * U ^ b.val
    (A ^ (m+1)) j j = ev j (n4CoeffPositivePower σ G a m 0) := by
  classical
  let γ : T := infinityRatFuncMap G
  let w (i : J) : T := if i = 0 then γ else 1
  let U : Matrix J J T := fun i k => if rot i = k then w i else 0
  let Δ : L →+* Matrix J J T :=
    { toFun := fun x => Matrix.diagonal (fun i => ev i x)
      map_one' := by simp
      map_mul' := by intro x y; simp only [map_mul,Matrix.diagonal_mul_diagonal']
      map_zero' := by simp
      map_add' := by intro x y; simp only [map_add,Matrix.diagonal_add] }
  let Φ : (J → L) →+ Matrix J J T :=
    { toFun := fun v => ∑ b : J, Δ (v b) * U ^ b.val
      map_zero' := by simp
      map_add' := by
        intro u v
        simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib] }
  have hpow (b : ℕ) (hb : b ≤ n+1) (i k : J) :
      (U ^ b) i k = if (rot^[b]) i = k then (if i.val < b then γ else 1) else 0 :=
    selectedGaugeWeightedShift_pow_entries γ b hb i k
  have hfix (i : J) : (rot^[n+1]) i = i := by
    rw [selectedGauge_rot_iter,
      show Fin.ofNat (n+1) (n+1) = (0 : J) from Fin.ext (Nat.mod_self _),sub_zero]
  have hcycle : U^(n+1) = Δ (algebraMap B L G) := by
    have H : U^(n+1) = Matrix.diagonal (fun _ : J => γ) := by
      apply Matrix.ext
      intro i k
      rw [hpow _ le_rfl i k,hfix,ite_eq_left i.isLt,Matrix.diagonal_apply]
    rw [H]
    change Matrix.diagonal (fun _ : J => γ) =
      Matrix.diagonal (fun i => ev i (algebraMap B L G))
    apply congrArg Matrix.diagonal
    funext i
    rw [AdjoinRoot.algebraMap_eq,coverInfinityMap_of]
  have hcomm (x : L) : U * Δ x = Δ (σ x) * U := by
    apply Matrix.ext
    intro i k
    change (U * Matrix.diagonal (fun l => ev l x)) i k =
      (Matrix.diagonal (fun l => ev l (σ x)) * U) i k
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : rot i = k
    · subst k
      have e : ev i (σ x) = ev (rot i) x :=
        RingHom.congr_fun (coverInfinityMap_deck D i) x
      rw [e,mul_comm]
    · change (if rot i = k then w i else 0) * ev k x =
        ev i (σ x) * (if rot i = k then w i else 0)
      rw [ite_eq_right h,zero_mul,mul_zero]
  have hshift (v : J → L) : Φ (n4CoeffShift σ G v) = U * Φ v := by
    let old (b : J) := U * (Δ (v b) * U ^ b.val)
    let next (b : J) := Δ (n4CoeffShift σ G v b) * U ^ b.val
    have hsucc (b : Fin n) : next b.succ = old b.castSucc := by
      change Δ (σ (v b.castSucc)) * U^(b.val+1) =
        U * (Δ (v b.castSucc) * U^b.val)
      calc
        _ = (Δ (σ (v b.castSucc)) * U) * U^b.val := by rw [pow_succ' U b.val,mul_assoc]
        _ = _ := by rw [← hcomm,mul_assoc]
    have hzero : next 0 = old (Fin.last n) := by
      change Δ ((algebraMap B L G) * σ (v (Fin.last n))) * U^0 =
        U * (Δ (v (Fin.last n)) * U^n)
      calc
        _ = Δ (σ (v (Fin.last n))) * U^(n+1) := by
          rw [pow_zero,mul_one,hcycle,← map_mul,
            mul_comm (algebraMap B L G)]
        _ = _ := by rw [pow_succ' U n,← mul_assoc,← hcomm,mul_assoc]
    change (∑ b, next b) = U * ∑ b : J, Δ (v b) * U^b.val
    rw [Matrix.mul_sum]
    change (∑ b, next b) = ∑ b, old b
    rw [Fin.sum_univ_succ next,Fin.sum_univ_castSucc old]
    simp only [hsucc,hzero]
    exact add_comm _ _
  have hiter (v : J → L) (b : ℕ) :
      Φ ((n4CoeffShift σ G)^[b] v) = U^b * Φ v := by
    induction b with
    | zero => simp
    | succ b ih => rw [Function.iterate_succ_apply',hshift,ih,pow_succ',mul_assoc]
  have hscale (x : L) (v : J → L) : Φ (x • v) = Δ x * Φ v := by
    change (∑ b : J, Δ ((x • v) b) * U^b.val) = Δ x * ∑ b : J, Δ (v b) * U^b.val
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,Matrix.mul_sum,mul_assoc]
  have hmul (u v : J → L) : Φ (n4CoeffMul σ G u v) = Φ u * Φ v := by
    rw [n4CoeffMul,map_sum]
    simp only [hscale,hiter]
    rw [show Φ u = ∑ b : J, Δ (u b) * U^b.val from rfl,Matrix.sum_mul]
    simp only [mul_assoc]
  have hp (s : ℕ) : Φ (n4CoeffPositivePower σ G a s) = (Φ a)^(s+1) := by
    induction s with
    | zero => simp [n4CoeffPositivePower]
    | succ s ih =>
        rw [n4CoeffPositivePower,hmul,ih]
        exact (pow_succ' _ (s+1)).symm
  have hd (b : J) (hb : b ≠ 0) : (U^b.val) j j = 0 := by
    have hne : (rot^[b.val]) j ≠ j := by
      rw [selectedGauge_rot_iter,
        show Fin.ofNat (n+1) b.val = b from Fin.ext (Nat.mod_eq_of_lt b.isLt)]
      intro h
      have H := congrArg (fun x : J => x + b) h
      rw [sub_add_cancel] at H
      exact hb (add_left_cancel (show j+b = j+0 by simpa only [add_zero] using H.symm))
    rw [hpow _ b.isLt.le j j,ite_eq_right hne]
  change ((Φ a)^(m+1)) j j = _
  rw [← hp m]
  let c := n4CoeffPositivePower σ G a m
  change (∑ b : J, Matrix.diagonal (fun i => ev i (c b)) * U^b.val) j j = ev j (c 0)
  rw [Matrix.sum_apply,Finset.sum_eq_single (0 : J)]
  · simp
  · intro b _ hb
    rw [Matrix.diagonal_mul,hd b hb,mul_zero]
  · simp

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional B L] [IsGalois B L] in
private theorem selectedGaugeTwist_short (E : V) (G : B) (b : ℕ) (hb : b ≤ n+1) (j : J) :
    normGaugeTwist E G b j = if j.val < b then normGaugeWrap E G else 1 := by
  let γ := normGaugeWrap E G
  let U : Matrix J J T := fun i k => if rot i = k then (if i = 0 then γ else 1) else 0
  have hrow (A : Matrix J J T) (i k : J) :
      (U * A) i k = normGaugeWeight E G i * A (rot i) k :=
    selectedGaugeWeightedShift_mul_apply γ A i k
  have H (m : ℕ) (i : J) : normGaugeTwist E G m i = (U ^ m) i ((rot^[m]) i) := by
    induction m generalizing i with
    | zero => simp [normGaugeTwist,Matrix.one_apply_eq]
    | succ m ih =>
        rw [normGaugeTwist,ih (rot i),pow_succ' U m,hrow,Function.iterate_succ_apply]
  have hp : (U ^ b) j ((rot^[b]) j) =
      if (rot^[b]) j = (rot^[b]) j then (if j.val < b then γ else 1) else 0 :=
    selectedGaugeWeightedShift_pow_entries γ b hb j ((rot^[b]) j)
  rw [H b j,hp,ite_eq_left rfl]

omit [FiniteDimensional Kb L] [IsGalois Kb L] in
/-- The actual first ramification lift contributes just the single
infinity shift. Its literal derivative-scaled target therefore has the
displayed regular reflected series, without selecting a norm witness. -/
private theorem selectedFirstMarkGauge_reflect :
    let g : Ap := C (F.derivative.eval t) * (X-C t)
    let G := firstMarkN4Target (F := F) t
    let W := normGaugeWrap Efirst G
    W = infinityZ * infinityRatFuncMap G ∧
      W = infinityPS (boundedInfinityReflect 1 g) ∧
      W ∈ branchNormRegular := by
  classical
  let g : Ap := C (F.derivative.eval t) * (X-C t)
  let G := firstMarkN4Target (F := F) t
  let W := normGaugeWrap Efirst G
  have hSheet (j : J) : Efirst (.inr j) = if j = 0 then (-1 : ℤ) else 0 := by
    by_cases h : j = 0 <;> simp [firstRamificationLift,h]
  have hSum : (∑ j : J, Efirst (.inr j)) = (-1 : ℤ) := by
    rw [Finset.sum_eq_single (0 : J)]
    · exact (hSheet (0 : J)).trans (ite_eq_left rfl)
    · intro j _ hj
      exact (hSheet j).trans (ite_eq_right hj)
    · simp
  have hShift : W = infinityZ * infinityRatFuncMap G := by
    change infinityMonomial (-(∑ j : J, Efirst (.inr j))) * infinityRatFuncMap G = _
    simp only [hSum,neg_neg,infinityMonomial,infinityZ]
  have hDegree : g.natDegree ≤ 1 := by
    change (C (F.derivative.eval t) * (X-C t)).natDegree ≤ 1
    exact (natDegree_C_mul_le (F.derivative.eval t) (X-C t)).trans_eq (natDegree_X_sub_C t)
  have hReflect : W = infinityPS (boundedInfinityReflect 1 g) := by
    rw [hShift]
    change infinityMonomial 1 * infinityRatFuncMap (algebraMap Ap Kb g) =
      infinityPS (boundedInfinityReflect 1 g)
    rw [infinityRatFuncMap_ofPolynomial]
    exact boundedInfinityReflect_map 1 g hDegree
  change W = infinityZ * infinityRatFuncMap G ∧
    W = infinityPS (boundedInfinityReflect 1 g) ∧ W ∈ branchNormRegular
  exact ⟨hShift,hReflect,⟨boundedInfinityReflect 1 g,hReflect.symm⟩⟩

omit [FiniteDimensional Kb L] in
private theorem selectedFirstMarkWeighted_reflect
    (hd : 1 ≤ d) (u : J × J → Ap)
    (hu : ∀ i, (u i).natDegree ≤ firstMarkInfinityWidth d i.1 i.2) :
    let w (i : J × J) := firstMarkInfinityWidth d i.1 i.2
    let c (i : J × J) := firstMarkInfinityReducedValue D t i.1 i.2
    let G := firstMarkN4Target (F := F) t
    let a := n4ChosenBaseCoefficients (F := F) (normCommonPackedCols Prod.fst c) u
    let r : J → J := (finRotate (n+1)).symm
    let U : Matrix J J (LaurentSeries K) := fun j k =>
      if r j = k then (if j = 0 then infinityRatFuncMap G else 1) else 0
    ∃ P : J × J → Matrix J J (PowerSeries K),
      (∑ b : J, Matrix.diagonal (fun j => coverInfinityMap D j (a b)) * U^b.val) =
        (n4LeadingSection w u P).map infinityPS ∧
      normGaugeLeadingFrame D Efirst G Prod.fst c w = n4NormalizedLeadingFrame P := by
  classical
  let w (i : J × J) := firstMarkInfinityWidth d i.1 i.2
  let c (i : J × J) := firstMarkInfinityReducedValue D t i.1 i.2
  let G := firstMarkN4Target (F := F) t
  let γ := infinityRatFuncMap G
  let a := n4ChosenBaseCoefficients (F := F) (normCommonPackedCols Prod.fst c) u
  let r : J → J := (finRotate (n+1)).symm
  let U : Matrix J J (LaurentSeries K) := fun j k =>
    if r j = k then (if j = 0 then γ else 1) else 0
  let M : Matrix J J (LaurentSeries K) :=
    ∑ b : J, Matrix.diagonal (fun j => coverInfinityMap D j (a b)) * U^b.val
  have hShift : normGaugeWrap Efirst G = infinityMonomial 1 * γ :=
    (selectedFirstMarkGauge_reflect hs t ht).1
  have hReg : normGaugeWrap Efirst G ∈ branchNormRegular :=
    (selectedFirstMarkGauge_reflect hs t ht).2.2
  have hHeight (i : J × J) :
      normInfinityHeight D (fun j => postNormPrefix D Efirst i.1.val (.inr j)) (c i) ≤ -(w i : ℤ) := by
    have H : (fun j => postNormPrefix D Efirst i.1.val (.inr j)) = firstMarkInfinityWeight i.1 :=
      funext fun j => firstMarkInfinityPrefix D hs t ht i.1.val (Nat.le_of_lt_succ i.1.isLt) j
    rw [H]
    exact (firstMarkInfinityHeight_exact D t hd i.1 i.2).le
  let P := normGaugePreparedColumns D Efirst G Prod.fst c w hReg hHeight
  have hEval (p : Ap) (j : J) :
      coverInfinityMap D j (coverPolynomial F (n+1) p) = infinityPolynomialMap p :=
    (coverInfinityMap_of D j (algebraMap Ap Kb p)).trans (infinityRatFuncMap_ofPolynomial p)
  have hSum (j k : J) : M j k = ∑ i : J × J,
      infinityPolynomialMap (u i) * (coverInfinityMap D j (c i) * (U^i.1.val) j k) := by
    simp only [M,Matrix.sum_apply,Matrix.diagonal_mul,a,n4ChosenBaseCoefficients,map_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i.1]
    · rw [normCommonPackedCols,Pi.single_eq_same,map_mul,hEval,mul_assoc]
    · intro b _ hb
      have hzero : (normCommonPackedCols Prod.fst c) i b = 0 := by
        simp [normCommonPackedCols,hb]
      rw [hzero,mul_zero,map_zero,zero_mul]
    · simp
  have hTerm (i : J × J) (j k : J) :
      infinityPolynomialMap (u i) * (coverInfinityMap D j (c i) * (U^i.1.val) j k) =
        infinityPS (boundedInfinityReflect (w i) (u i) * P i j k) := by
    have hP : infinityPS (P i j k) =
        normGaugeLocalColumn D Efirst G i.1.val (c i) (-(w i : ℤ)) j k :=
      congrArg (fun N : Matrix J J (LaurentSeries K) => N j k)
        (normGaugePowerColumn_map D Efirst G i.1.val (c i) (-(w i : ℤ)) hReg (hHeight i))
    have hPath : (U^i.1.val) j k =
        if (r^[i.1.val]) j = k then (if j.val < i.1.val then γ else 1) else 0 :=
      selectedGaugeWeightedShift_pow_entries γ i.1.val i.1.isLt.le j k
    rw [map_mul,← boundedInfinityReflect_map (w i) (u i) (hu i),hP,hPath]
    change _ = _ * (if (r^[i.1.val]) j = k then
      normInfinityScaled D (fun l => postNormPrefix D Efirst i.1.val (.inr l))
        (c i) (-(w i : ℤ)) j * normGaugeTwist Efirst G i.1.val j else 0)
    by_cases hRoute : (r^[i.1.val]) j = k
    · simp only [ite_eq_left hRoute]
      rw [normInfinityScaled,firstMarkInfinityPrefix D hs t ht i.1.val
        (Nat.le_of_lt_succ i.1.isLt) j,
        selectedGaugeTwist_short Efirst G i.1.val i.1.isLt.le j]
      by_cases hWrap : j.val < i.1.val
      · simp only [ite_eq_left hWrap,hShift]
        have hCancel : (infinityMonomial (w i : ℤ) *
            (infinityMonomial (-(w i : ℤ)+(-1)) * infinityMonomial 1) :
              LaurentSeries K) = 1 := by
          rw [infinityMonomial_mul,infinityMonomial_mul,
            show (w i : ℤ) + (-(w i : ℤ)+(-1)+1) = 0 by omega]
          simp [infinityMonomial]
        calc
          _ = (infinityMonomial (w i : ℤ) *
                (infinityMonomial (-(w i : ℤ)+(-1)) * infinityMonomial 1)) *
                (infinityPolynomialMap (u i) * (coverInfinityMap D j (c i) * γ)) := by
              rw [hCancel,one_mul]
          _ = _ := by ring
      · simp only [ite_eq_right hWrap,mul_one]
        have hCancel : (infinityMonomial (w i : ℤ) *
            infinityMonomial (-(w i : ℤ)+0) : LaurentSeries K) = 1 := by
          rw [infinityMonomial_mul]
          simp [infinityMonomial]
        calc
          _ = (infinityMonomial (w i : ℤ) * infinityMonomial (-(w i : ℤ)+0)) *
                (infinityPolynomialMap (u i) * coverInfinityMap D j (c i)) := by
              rw [hCancel,one_mul]
          _ = _ := by ring
    · simp only [ite_eq_right hRoute,mul_zero]
  change ∃ P : J × J → Matrix J J (PowerSeries K),
      M = (n4LeadingSection w u P).map infinityPS ∧
      normGaugeLeadingFrame D Efirst G Prod.fst c w = n4NormalizedLeadingFrame P
  refine ⟨P,?_,normGaugeLeadingFrame_eq D Efirst G Prod.fst c w hReg hHeight⟩
  apply Matrix.ext
  intro j k
  rw [hSum]
  change _ = infinityPS ((n4LeadingSection w u P) j k)
  simp only [n4LeadingSection,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,map_sum]
  exact Finset.sum_congr rfl (fun i _ => hTerm i j k)

include hs ht in
/-- The selected word from the accepted first assembly has a nonzero
wrap denominator at each original mark. This uses the same word and
leading rows, without a separate scalar solve or norm witness. -/
theorem selectedFirstMarkDenominator_ne_zero [DecidableEq K] {s : ℕ}
    (hn : 1 < n+1) (hq : ((n+1 : ℕ) : K) ≠ 0) (hd : 1 ≤ d)
    (hsp : F.Splits) (hDegree : 1 < F.natDegree)
    (f : DenseMaskRow K s) (hf : denseCertificatePolynomial f = F)
    (finite : Option (Ix n → Ix n → FirstPairJets.Word K F.natDegree F.natDegree))
    (entry : Entries K n) (free checks : ℕ)
    (v : Fin (MountedOwnerNormalize.Size n (fun i => firstMarkInfinityWidth d i.1 i.2) F) → Ap)
    (hAssembly : FirstPairLeading.assembleFrom f F.natDegree d D.zeta hn D.alpha finite = some entry)
    (hSelected : runMarkedBoundedNormalize (fun i => firstMarkInfinityWidth d i.1 i.2) F
        entry.finite (fun r j => C (n2KernelCols D.zeta r j))
        entry.leading (fun s => C (normLeadingTarget s)) = .selected free v checks) :
    let w (i : Ix n) := firstMarkInfinityWidth d i.1 i.2
    let x := MountedOwnerNormalize.readWord w F v t
    let raw := DenseN4Wrap.fromWord (F := F) w f D.zeta (firstMarkNormTargetRow f t)
      Prod.fst (fun i => DenseN4Wrap.firstFraction hn f d D.zeta t i.1 i.2) x
    DenseN4Wrap.read (F := F) raw.den ≠ 0 := by
  classical
  let w (i : Ix n) := firstMarkInfinityWidth d i.1 i.2
  let x := MountedOwnerNormalize.readWord w F v t
  let u := boundedNormT w F x
  let y := boundedNormY w F x
  let target := firstMarkNormTargetRow f t
  let col (i : Ix n) := DenseN4Wrap.firstFraction hn f d D.zeta t i.1 i.2
  let c (i : Ix n) := firstMarkInfinityReducedValue D t i.1 i.2
  let bank := MountedFirstFrame.rows hn f d D.zeta t
  let G := firstMarkN4Target (F := F) t
  let a := n4ChosenBaseCoefficients (F := F) (normCommonPackedCols Prod.fst c) u
  have hF : F ≠ 1 := by
    intro e
    rw [e,natDegree_one] at hDegree
    omega
  have H := runMarkedBoundedNormalize_exact w F D.monic hF hsp hs entry.finite
    (fun r j => C (n2KernelCols D.zeta r j)) entry.leading (fun s => C (normLeadingTarget s))
  rw [hSelected] at H
  have hx := H.2.2 t ht
  change solveBoundedNormRelation w F (fun r i => (entry.finite r i).map (evalRingHom t))
     (fun r j => (C (n2KernelCols D.zeta r j)).eval t) (fun s i => (entry.leading s i).eval t)
     (fun s => (C (normLeadingTarget s)).eval t) = some (u,y) at hx
  have hSpec := (solveBoundedNormRelation_sound w F _ _ _ _ D.monic u y hx).1
  have hu (i : Ix n) : (u i).natDegree ≤ w i :=
    natDegree_le_iff_coeff_eq_zero.mpr (hSpec.1 i)
  unfold FirstPairLeading.assembleFrom at hAssembly
  obtain ⟨_,_,hAssembly'⟩ := Option.bind_eq_some_iff.mp hAssembly
  obtain ⟨l,hl,hEntry⟩ := Option.bind_eq_some_iff.mp hAssembly'
  have he : entry.leading = fun s i => denseCertificatePolynomial (l s i) :=
    congrArg (fun E : Entries K n => E.leading) ((Option.some.inj hEntry).symm)
  have hReady : ∀ a : Ix n × J,
      (FirstPairLeading.samples hn f d D.zeta D.alpha a.1 a.2).ok = true := by
    have H := hl
    unfold FirstPairLeading.leadingWords at H
    dsimp only at H
    split at H
    next h => exact h
    next _ => cases H
  obtain ⟨l',hl',hOld⟩ :=
    FirstPairLeading.leading_read_exact f hf D.monic hDegree hn d D.zeta D.alpha hReady
  have heL : l' = l := Option.some.inj (hl'.symm.trans hl)
  have hOldT := hOld t ht
  rw [heL] at hOldT
  have hMapped :
      (MountedFirstFrame.prepareLeading f target d D.alpha bank).map normLeadingEntries =
        some (fun s i => (entry.leading s i).eval t) := by
    simpa only [he,target,bank] using hOldT
  let Bf := normGaugeFiniteLeadingFrame D Efirst G Prod.fst c w
  let Cchg := normBoundaryChange (fun _ : J => (1 : K))
  let wp (i : Ix n) (j : J) := postNormPrefix D Efirst i.1.val (.inr j)
  have hwp (i : Ix n) : wp i = firstMarkInfinityWeight i.1 :=
    funext fun j => firstMarkInfinityPrefix D hs t ht i.1.val (Nat.le_of_lt_succ i.1.isLt) j
  have hHeight (i : Ix n) : normInfinityHeight D (wp i) (c i) ≤ -(w i : ℤ) := by
    rw [hwp]
    exact (firstMarkInfinityHeight_exact D t hd i.1 i.2).le
  have hBank (i : Ix n) : bank i.2 i.1 = (col i,w i) :=
    MountedFirstFrame.rows_exact hn f d D.zeta t i.2 i.1
  have hW (i : Ix n) : (bank i.2 i.1).2 = w i := congrArg Prod.snd (hBank i)
  have hCol (i : Ix n) : denseMarkedBranchValue (F := F) (col i) = c i :=
    DenseN4Wrap.firstFraction_read D hs hq hn f hf t i.1 i.2
  have hVal (i : Ix n) : denseMarkedBranchValue (F := F) (bank i.2 i.1).1 = c i := by
    rw [hBank]
    exact hCol i
  have hSem := MountedFirstFrame.rows_semantics D hs hq hn f hf t ht hsp hd
  let q (i : Ix n) (j : J) := (normInfinityScaled D (wp i) (c i) (-(w i : ℤ)) j).coeff 0
  have hRead (i : Ix n) (j : J) :
      MountedFirstFrame.firstRead f d D.alpha bank i j = some (q i j) := by
    rw [MountedFirstFrame.firstRead_exact,← congrFun (hwp i) j]
    have H := denseNormLeadingRead_exact D hq f hf (bank i.2 i.1).1
      (hSem.den i.2 i.1) (hSem.nonzero i.2 i.1) (-((bank i.2 i.1).2 : ℤ))
      (wp i) (hSem.height i.2 i.1).le j
    rw [hVal i,hW i] at H
    rw [hW i]
    exact H
  have hPass (a : Ix n × J) :
      (MountedFirstFrame.firstRead f d D.alpha bank a.1 a.2).isSome := by
    rw [hRead]
    rfl
  have hTarget : algebraMap Ap Kb (denseCertificatePolynomial target) = G :=
    firstMarkN4Target_dense t f hf
  have hGLead : denseNormLead target = G.num.leadingCoeff / G.denom.leadingCoeff := by
    rw [← hTarget,RatFunc.num_algebraMap,RatFunc.denom_algebraMap,
      Polynomial.leadingCoeff_one,div_one,denseNormLead_exact]
  let R (i : Ix n) : Matrix J J K := fun j k => if (rot^[i.1.val]) j = k then
      q i j * normGaugeResidueTwist (G.num.leadingCoeff / G.denom.leadingCoeff) i.1.val j
    else 0
  have hGauge (i : Ix n) :
      DenseReducedN4Leading.gauge target (MountedFirstFrame.firstRead f d D.alpha bank) i = R i := by
    ext j k
    simp only [DenseReducedN4Leading.gauge,R,hRead,Option.getD_some,hGLead]
  have hPrep : MountedFirstFrame.prepareLeading f target d D.alpha bank = some (Cchg.comp Bf) := by
    unfold MountedFirstFrame.prepareLeading
    rw [ite_eq_left hPass]
    apply congrArg some
    change Fintype.linearCombination K (DenseReducedN4Leading.normalizeColumns target
        (MountedFirstFrame.firstRead f d D.alpha bank)) =
      (normBoundaryChange (fun _ : J => 1)).comp (Fintype.linearCombination K R)
    apply (Pi.basisFun K (Ix n)).ext
    intro i
    calc
      _ = normBoundaryChange (fun _ : J => 1) (R i) := by
        rw [Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul,
          DenseReducedN4Leading.normalizeColumns_exact,hGauge]
      _ = _ := by
        rw [Pi.basisFun_apply,LinearMap.comp_apply,Fintype.linearCombination_apply_single,one_smul]
  have hEntries (ss : NormLeadingRow n) (i : Ix n) :
      (entry.leading ss i).eval t = normLeadingEntries (Cchg.comp Bf) ss i := by
    rw [hPrep,Option.map_some] at hMapped
    exact (congrFun (congrFun (Option.some.inj hMapped) ss) i).symm
  let dt := F.derivative.eval t
  let gp : Ap := C dt * (X-C t)
  let rG := boundedInfinityReflect 1 gp
  have hdt : dt ≠ 0 := stripRootDerivative F hs t ht
  have hgp : gp ≠ 0 := mul_ne_zero (C_ne_zero.mpr hdt) (X_sub_C_ne_zero _)
  have hG : G ≠ 0 := RatFunc.algebraMap_ne_zero hgp
  have hcG : rG.constantCoeff = dt := by
    change (boundedInfinityReflect 1 gp).constantCoeff = dt
    rw [boundedInfinityReflect_const]
    change (C dt * (X-C t)).coeff 1 = dt
    have hC1 : (C t : Ap).coeff 1 = 0 := Polynomial.coeff_C_succ (n := 0)
    rw [coeff_C_mul,coeff_sub,coeff_X_one,hC1,sub_zero,mul_one]
  have hConst : rG.constantCoeff ≠ 0 := hcG.symm ▸ hdt
  have hrG : rG ≠ 0 := fun h => hConst (by rw [h,map_zero])
  have hrO : rG.order = 0 := by
    by_contra h
    exact hConst (PowerSeries.order_ne_zero_iff_constCoeff_eq_zero.mp h)
  have hOrd : (normGaugeWrap Efirst G).order = 0 := by
    have H : normGaugeWrap Efirst G = infinityPS rG :=
      (selectedFirstMarkGauge_reflect hs t ht).2.1
    calc
      _ = (infinityPS rG).order := congrArg HahnSeries.order H
      _ = (rG.order.toNat : ℤ) := laurent_order_of_powerSeries rG hrG
      _ = 0 := by simp [hrO]
  obtain ⟨P,hMatrix,hFrame⟩ := selectedFirstMarkWeighted_reflect D hs t ht hd u hu
  let S := n4LeadingSection w u P
  let M0 := S.map PowerSeries.constantCoeff
  have hFf : Bf = normGaugeLeadingFrame D Efirst G Prod.fst c w :=
    normGaugeFiniteLeadingFrame_eq D Efirst G hG hOrd Prod.fst c w hHeight
  have hM0 : M0 = Bf (fun i => (u i).coeff (w i)) := by
    rw [hFf,hFrame]
    exact n4NormalizedLeadingFrame_eq w u P
  let UU : Matrix J J T := fun j k =>
    if rot j = k then (if j = 0 then infinityRatFuncMap G else 1) else 0
  let M : Matrix J J T := ∑ b : J, Matrix.diagonal (fun j => ev j (a b)) * UU^b.val
  have hMatrix' : M = S.map infinityPS := hMatrix
  have hDiagonal (j : J) :
      (M^(n+1)) j j = ev j (n4CoeffPositivePower σ G a n 0) :=
    selectedGaugeWeightedPower_diagonal D G a n j
  let CM := Cchg M0
  have hObs (s : NormLeadingRow n) :
      normLeadingObserve s CM = normLeadingTarget s := by
    change normLeadingObserve s (Cchg M0) = _
    rw [hM0]
    change normLeadingObserve s ((Cchg.comp Bf) (fun i => (u i).coeff (w i))) = _
    rw [← normLeadingEntries_auth]
    have Hs := hSpec.2.2.2 s
    simpa only [hEntries,eval_C] using Hs
  have hId : IsIdempotentElem CM := (normLeading_rankOne CM hObs).1
  have hDiag (j : Fin n) : CM j.succ j.succ = 0 := hObs (.inl (j,j.succ))
  have h00 : CM 0 0 = 1 := hObs (.inr ())
  have hTrace : Matrix.trace (M0^(n+1)) = 1 := by
    let R : Matrix J J K := 1 + normBoundaryShift (fun _ : J => 1)
    let Lc : Matrix J J K := 1 - normBoundaryShift (fun _ : J => 1)
    have hRL : R * Lc = 1 := (normBoundaryChange_inverse (fun _ : J => (1:K)) rfl).1
    calc
      _ = Matrix.trace (((M0 * R) * Lc)^(n+1)) := by rw [mul_assoc,hRL,mul_one]
      _ = Matrix.trace ((Lc * (M0 * R))^(n+1)) :=
        (Matrix.trace_mul_pow_comm Lc (M0*R) (n+1)).symm
      _ = Matrix.trace (CM^(n+1)) := by
        change _ = Matrix.trace (((Lc*M0)*R)^(n+1))
        rw [mul_assoc]
      _ = 1 := by
        rw [hId.pow_succ_eq n]
        change (∑ j : J, CM j j) = 1
        rw [Fin.sum_univ_succ,h00]
        simp [hDiag]
  have h0 : n4CoeffPositivePower σ G a n 0 ≠ 0 := by
    intro hz
    have hDiagS (j : J) : (S^(n+1)) j j = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      change ((S^(n+1)).map infinityPS) j j = infinityPS (0 : PowerSeries K)
      simp only [Matrix.map_pow,← hMatrix',hDiagonal,hz,map_zero]
    have H0 (j : J) : (M0^(n+1)) j j = 0 := by
      change ((S.map PowerSeries.constantCoeff)^(n+1)) j j = 0
      rw [← Matrix.map_pow]
      change PowerSeries.constantCoeff ((S^(n+1)) j j) = 0
      rw [hDiagS j,map_zero]
    simp [Matrix.trace,H0] at hTrace
  let Δ := (X-C t)*F
  have hΔ : Δ ≠ 0 := mul_ne_zero (X_sub_C_ne_zero _) D.monic.ne_zero
  have hDen (i : Ix n) : denseCertificatePolynomial (col i).den = Δ := by
    change denseCertificatePolynomial (DenseN4Wrap.firstCentralDen f t) = Δ
    rw [DenseN4Wrap.firstCentralDen_exact,hf]
  let N := DenseN4Wrap.chosen w Prod.fst col (fun i k => x (.inl ⟨i,k⟩))
  have hChosen : (fun b => DenseN4Wrap.read (F := F) (N b)) =
      fun b => coverPolynomial F (n+1) Δ * a b := by
    simpa only [N,a,hCol] using (DenseN4Wrap.chosen_read w Prod.fst col Δ hΔ hDen x)
  have HP := DenseN4Wrap.positivePower_read D hs hq f hf target N n
  rw [hChosen] at HP
  change (fun j => DenseN4Wrap.read (F := F)
    (DenseN4Wrap.positivePower f D.zeta target N n j)) =
      n4CoeffPositivePower σ (algebraMap Ap Kb (denseCertificatePolynomial target))
        (fun b => coverPolynomial F (n+1) Δ * a b) n at HP
  rw [hTarget] at HP
  have HP' := HP.trans (DenseN4Wrap.positivePower_scale σ G a (algebraMap Ap Kb Δ) n)
  change DenseN4Wrap.read (F := F) (DenseN4Wrap.positivePower f D.zeta target N n 0) ≠ 0
  rw [congrFun HP' 0,map_pow]
  exact mul_ne_zero (pow_ne_zero _ (basePolynomial_map_ne_zero hΔ)) h0

end SelectedRegularReflection

end
end PrimeFieldFactorization.RiemannRoch.OwnerFreeFirstStop
