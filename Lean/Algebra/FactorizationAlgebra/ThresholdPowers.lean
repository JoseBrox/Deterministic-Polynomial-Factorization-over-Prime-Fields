module
public import FactorizationAlgebra.ThresholdBlocks

@[expose] public section
namespace PrimeFieldFactorization.ThresholdPowers
open ArrayLeverrier ThresholdBlocks Polynomial

variable {K : Type*} [Field K]

/-- Fixed width pack. It truncates generally; exactness is proved under the
degree invariant, not assumed by the coefficient representation. -/
noncomputable def pack (h x : K[X]) : Vector K h.natDegree :=
  Vector.ofFn fun i => x.coeff i.val

private theorem getOfFn {A : Type*} {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp only [Vector.getElem_ofFn]

theorem unpack_pack {h x : K[X]} (hm : h.Monic) (hx : x.degree < h.degree) :
    unpack (pack h x) = x := by
  ext i
  rw [unpack_coeff]
  by_cases hi : i < h.natDegree
  · rw [pull0,dite_eq_left hi,pack,getOfFn]
  · have hh : h.natDegree ≤ i := Nat.le_of_not_gt hi
    have hz : x.coeff i = 0 := by
      rw [degree_eq_natDegree hm.ne_zero,degree_lt_iff_coeff_zero] at hx
      exact hx i hh
    rw [pull0,dite_eq_right hi,hz]

structure PowerState (K : Type*) [Field K] (h : K[X]) (b : ℕ) where
  babies : Vector (Vector K h.natDegree) b
  giant : K[X]
  products : ℕ

/-- State at size n+1 holds the first n+1 baby powers and the next power.
Each successor packs the stored giant once and performs one product/remainder.
Input c should already be reduced; no initial division is silently charged. -/
noncomputable def prepareSucc (h c : K[X]) : (n : ℕ) → PowerState K h (n+1)
  | 0 => ⟨#v[pack h 1],c,0⟩
  | n+1 =>
    let prev := prepareSucc h c n
    ⟨prev.babies.push (pack h prev.giant), (prev.giant*c) %ₘ h, prev.products+1⟩

noncomputable def prepare (h c : K[X]) (b : ℕ) (hb : 0 < b) : PowerState K h b :=
  match b with
  | 0 => False.elim (Nat.lt_irrefl _ hb)
  | n+1 => prepareSucc h c n

theorem prepareSucc_count (h c : K[X]) (n : ℕ) : (prepareSucc h c n).products = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [prepareSucc,ih]

theorem prepare_count (h c : K[X]) (b : ℕ) (hb : 0 < b) :
    (prepare h c b hb).products = b-1 := by
  cases b with
  | zero => omega
  | succ n => exact prepareSucc_count h c n

private theorem norm_one {h : K[X]} (hm : h.Monic) (hp : 0 < h.natDegree) :
    (1 : K[X]).degree < h.degree := by
  rw [degree_one,degree_eq_natDegree hm.ne_zero]
  exact_mod_cast hp

theorem prepareSucc_giant_small {h c : K[X]} (hm : h.Monic) (hc : c.degree < h.degree)
    (n : ℕ) : (prepareSucc h c n).giant.degree < h.degree := by
  cases n with
  | zero => exact hc
  | succ n => exact degree_modByMonic_lt _ hm

theorem prepareSucc_giant_value (h c : K[X]) (n : ℕ) :
    AdjoinRoot.mk h (prepareSucc h c n).giant = (AdjoinRoot.mk h c)^(n+1) := by
  induction n with
  | zero => simp [prepareSucc]
  | succ n ih =>
    change AdjoinRoot.mk h (((prepareSucc h c n).giant*c) %ₘ h) = _
    rw [show AdjoinRoot.mk h (((prepareSucc h c n).giant*c) %ₘ h) =
      AdjoinRoot.mk h ((prepareSucc h c n).giant*c) from
        AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _),map_mul,ih,← pow_succ]

theorem prepareSucc_baby_value {h c : K[X]} (hm : h.Monic) (hp : 0 < h.natDegree)
    (hc : c.degree < h.degree) (n : ℕ) (i : Fin (n+1)) :
    AdjoinRoot.mk h (unpack ((prepareSucc h c n).babies.get i)) =
      (AdjoinRoot.mk h c)^i.val := by
  induction n with
  | zero =>
    have i0 : i.val = 0 := by have hi := i.isLt; omega
    change AdjoinRoot.mk h (unpack (#v[pack h (1 : K[X])])[i.val]) = _
    rw [Vector.getElem_singleton,unpack_pack hm (norm_one hm hp),map_one,i0,pow_zero]
  | succ n ih =>
    change AdjoinRoot.mk h (unpack ((prepareSucc h c n).babies.push
      (pack h (prepareSucc h c n).giant))[i.val]) = _
    by_cases hi : i.val < n+1
    · rw [Vector.getElem_push_lt hi]
      exact ih ⟨i.val,hi⟩
    · have ie : i.val = n+1 := by have ii := i.isLt; omega
      simp only [Vector.getElem_push,ie,dite_eq_right (Nat.lt_irrefl _)]
      rw [unpack_pack hm (prepareSucc_giant_small hm hc n), prepareSucc_giant_value]

theorem prepare_baby_value {h c : K[X]} (hm : h.Monic) (hp : 0 < h.natDegree)
    (hc : c.degree < h.degree) (b : ℕ) (hb : 0 < b) (i : Fin b) :
    AdjoinRoot.mk h (unpack ((prepare h c b hb).babies.get i)) = (AdjoinRoot.mk h c)^i.val := by
  cases b with
  | zero => omega
  | succ n => exact prepareSucc_baby_value hm hp hc n i

theorem prepare_giant_value (h c : K[X]) (b : ℕ) (hb : 0 < b) :
    AdjoinRoot.mk h (prepare h c b hb).giant = (AdjoinRoot.mk h c)^b := by
  cases b with
  | zero => omega
  | succ n => exact prepareSucc_giant_value h c n

theorem prepare_baby_small {h c : K[X]} (hm : h.Monic) (b : ℕ) (hb : 0 < b) (i : Fin b) :
    (unpack ((prepare h c b hb).babies.get i)).degree < h.degree := by
  rw [degree_eq_natDegree hm.ne_zero]
  exact unpack_degree_lt _

theorem prepare_giant_small {h c : K[X]} (hm : h.Monic) (hc : c.degree < h.degree)
    (b : ℕ) (hb : 0 < b) : (prepare h c b hb).giant.degree < h.degree := by
  cases b with
  | zero => omega
  | succ n => exact prepareSucc_giant_small hm hc n

theorem prepare_baby_remainder {h c : K[X]} (hm : h.Monic) (hp : 0 < h.natDegree)
    (hc : c.degree < h.degree) (b : ℕ) (hb : 0 < b) (i : Fin b) :
    unpack ((prepare h c b hb).babies.get i) = (c^i.val) %ₘ h := by
  have E := congrArg (AdjoinRoot.modByMonicHom hm) (prepare_baby_value hm hp hc b hb i)
  rw [← map_pow,AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hm).mpr (prepare_baby_small hm b hb i)] at E
  exact E

theorem prepare_giant_remainder {h c : K[X]} (hm : h.Monic) (hc : c.degree < h.degree)
    (b : ℕ) (hb : 0 < b) : (prepare h c b hb).giant = (c^b) %ₘ h := by
  have E := congrArg (AdjoinRoot.modByMonicHom hm) (prepare_giant_value h c b hb)
  rw [← map_pow,AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hm).mpr (prepare_giant_small hm hc b hb)] at E
  exact E

example (h c : K[X]) : (prepare h c 1 (by decide)).products = 0 ∧
    (prepare h c 1 (by decide)).giant = c := ⟨rfl,rfl⟩

/-- Three separate semantic issue counters. Neither a field multiplier
nor a polynomial product represents an elapsed-time or bit bound. -/
structure IssueCounts where
  powerProducts : ℕ
  squares : ℕ
  hornerProducts : ℕ
  deriving DecidableEq

section Compose
variable [DecidableEq K]

/-- At zero outer polynomial do not start power preparation. Otherwise
run the literal normalized power chain, then the existing square-block
threshold program. The retained input c is not normalized again. -/
noncomputable def composeReduced {b : ℕ} (hb : 0 < b) (mul : ProductExec K b)
    (h c Q : K[X]) (width : Q.natDegree+1 ≤ b*b) : K[X] × IssueCounts :=
  if Q = 0 then (0,⟨0,0,0⟩) else
    let P := prepare h c b hb
    let R := composePrepared hb mul h P.giant Q P.babies width
    (R.1,⟨P.products,R.2.1,R.2.2⟩)

theorem composeReduced_counts {b : ℕ} (hb : 0 < b) (mul : ProductExec K b)
    (h c Q : K[X]) (width : Q.natDegree+1 ≤ b*b) :
    (composeReduced hb mul h c Q width).2 =
      if Q = 0 then ⟨0,0,0⟩ else
        ⟨b-1,cols h.natDegree b,cols (Q.natDegree+1) b-1⟩ := by
  by_cases hq : Q = 0
  · rw [composeReduced,ite_eq_left hq,ite_eq_left hq]
  · simp only [composeReduced,ite_eq_right hq,prepare_count,composePrepared_bill]

theorem composeReduced_exact {b : ℕ} (hb : 0 < b) (mul : ProductExec K b) (ok : ProductCorrect mul)
    {h c : K[X]} (hm : h.Monic) (hp : 0 < h.natDegree) (hc : c.degree < h.degree)
    (Q : K[X]) (width : Q.natDegree+1 ≤ b*b) :
    (composeReduced hb mul h c Q width).1 = (Q.comp c) %ₘ h := by
  by_cases hq : Q = 0
  · simp [composeReduced,hq]
  · simp only [composeReduced,ite_eq_right hq]
    exact composePrepared_exact hb mul ok hm c _ Q _ width
      (prepare_baby_value hm hp hc b hb) (prepare_giant_value h c b hb)

end Compose

/-- Drop-in normalized threshold boundary. This does not change the
surrounding recursion, and does not ask the caller for powers. -/
noncomputable def thresholdReduced {p : ℕ} [Fact p.Prime] {b : ℕ} (hb : 0 < b)
    (mul : ProductExec (ZMod p) b) (h c : (ZMod p)[X])
    (width : (thresholdOuter h).natDegree+1 ≤ b*b) : (ZMod p)[X] × IssueCounts :=
  composeReduced hb mul h c (thresholdOuter h) width

theorem thresholdOuter_monic {p : ℕ} [Fact p.Prime] (h : (ZMod p)[X]) :
    (thresholdOuter h).Monic := monic_prod_X_sub_C _ _

theorem thresholdReduced_counts {p : ℕ} [Fact p.Prime] {b : ℕ} (hb : 0 < b)
    (mul : ProductExec (ZMod p) b) (h c : (ZMod p)[X])
    (width : (thresholdOuter h).natDegree+1 ≤ b*b) :
    (thresholdReduced hb mul h c width).2 =
      ⟨b-1,cols h.natDegree b,cols ((thresholdOuter h).natDegree+1) b-1⟩ := by
  rw [thresholdReduced,composeReduced_counts,ite_eq_right (thresholdOuter_monic h).ne_zero]

theorem thresholdReduced_exact {p : ℕ} [Fact p.Prime] {b : ℕ} (hb : 0 < b)
    (mul : ProductExec (ZMod p) b) (ok : ProductCorrect mul)
    {h c : (ZMod p)[X]} (hm : h.Monic) (hp : 0 < h.natDegree) (hc : c.degree < h.degree)
    (width : (thresholdOuter h).natDegree+1 ≤ b*b) :
    (thresholdReduced hb mul h c width).1 = NativePrimaryTournament.retainedThreshold h c := by
  rw [target_threshold]
  exact composeReduced_exact hb mul ok hm hp hc _ width

/-- Direct adapter for the established root-controller state invariant.
No third polynomial, block oracle, or normalization step is inserted. -/
theorem thresholdReduced_on_state {p : ℕ} [Fact p.Prime] {b : ℕ} (hb : 0 < b)
    (mul : ProductExec (ZMod p) b) (ok : ProductCorrect mul) {h c : (ZMod p)[X]}
    (hm : h.Monic) (hp : 0 < h.natDegree) (D : NativePrimaryTournament.Bi p)
    (H : c = BalancedRootRecursion.degreeRep h (NativePrimaryTournament.degreePolynomial D h))
    (width : (thresholdOuter h).natDegree+1 ≤ b*b) :
    (thresholdReduced hb mul h c width).1 =
      BalancedRootRecursion.thresholdPolynomial h (NativePrimaryTournament.degreePolynomial D h) := by
  have hc : c.degree < h.degree := by
    rw [H,BalancedRootRecursion.degreeRep]
    exact degree_modByMonic_lt _ hm
  rw [thresholdReduced_exact hb mul ok hm hp hc,NativePrimaryTournament.retainedThreshold_exact D h c H]

end PrimeFieldFactorization.ThresholdPowers
