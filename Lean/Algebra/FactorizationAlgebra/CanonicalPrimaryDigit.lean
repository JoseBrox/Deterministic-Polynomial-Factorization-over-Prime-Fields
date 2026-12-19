module
public import FactorizationAlgebra.RootedPrimaryCallback
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

namespace PrimeFieldFactorization.NativePrimaryTournament
open Polynomial BalancedRootRecursion
open scoped BigOperators

variable {p : ℕ} [Fact p.Prime]

def PrimaryData.period (S : PrimaryData p) : ℕ := 2*S.half

theorem PrimaryData.period_pos (S : PrimaryData p) : 0 < S.period := by
  have H := S.half_pos
  unfold period
  omega

theorem PrimaryData.pow_period (S : PrimaryData p) : S.u^S.period = 1 := by
  rw [show S.period = orderOf S.u from S.order_u.symm,pow_orderOf_eq_one]

theorem PrimaryData.pow_inj (S : PrimaryData p) {i j : ℕ}
    (hi : i < S.period) (hj : j < S.period) (h : S.u^i = S.u^j) : i = j := by
  exact pow_injOn_Iio_orderOf (x := S.u) (S.order_u.symm ▸ hi) (S.order_u.symm ▸ hj) h

/-- All roots of X^q−1 are exactly the q distinct powers of the common
primary scalar. There is no supplied per-component discrete-log witness. -/
theorem PrimaryData.power_cover (S : PrimaryData p) {z : F p} (hz : z^S.period = 1) :
    ∃ i < S.period, S.u^i = z := by
  let _ : NeZero S.period := ⟨Nat.ne_of_gt S.period_pos⟩
  have H : IsPrimitiveRoot S.u S.period := IsPrimitiveRoot.iff_orderOf.mpr S.order_u
  exact H.eq_pow_of_pow_eq_one hz

/-- A direct primary-table certificate can check one half-order power.
The odd characteristic guard prevents -1 from coinciding with 1. -/
def PrimaryData.ofHalfCheck (u : F p) (k t : ℕ) (h2 : (2 : F p) ≠ 0)
    (ht : Odd t) (ha : p-1 = (2*2^k)*t) (hc : u^(2^k) = -1) : PrimaryData p := by
  refine ⟨u,k,t,ht,?_,ha⟩
  have hn : u^(2^k) ≠ 1 := by
    intro he
    have H := hc.symm.trans he
    apply h2
    linear_combination -H
  have hs : u^(2^(k+1)) = 1 := by rw [pow_succ,pow_mul,hc]; ring
  simpa only [pow_succ, Nat.mul_comm] using orderOf_eq_prime_pow (p := 2) hn hs

theorem PrimaryData.projected_power (S : PrimaryData p) {z : F p} (hn : z ≠ 0) :
    ((z^S.t)^S.period) = 1 := by
  rw [← pow_mul,mul_comm,show S.period*S.t = p-1 from S.ambient.symm]
  exact ZMod.pow_card_sub_one_eq_one hn

/-- Literal finite reference for the highest digit. It uses only consecutive
powers of the supplied common generator, not input root labels. No fast
binary recursion or smaller degree representation is asserted. -/
noncomputable def highHalfPolynomial (S : PrimaryData p) : (F p)[X] :=
  ∏ j ∈ Finset.range S.half, (X-C (S.u^(S.half+j)))

theorem highHalf_zero_iff (S : PrimaryData p) {i : ℕ} (hi : i < S.period) :
    (highHalfPolynomial S).eval (S.u^i) = 0 ↔ S.half ≤ i := by
  rw [highHalfPolynomial,eval_prod,Finset.prod_eq_zero_iff]
  simp only [Finset.mem_range,eval_sub,eval_X,eval_C,sub_eq_zero]
  constructor
  · rintro ⟨j,hj,hpow⟩
    have hh : S.half+j < S.period := by unfold PrimaryData.period; omega
    have h := S.pow_inj hi hh hpow
    omega
  · intro hn
    refine ⟨i-S.half, ?_, ?_⟩
    · unfold PrimaryData.period at hi
      omega
    · rw [Nat.add_comm S.half,Nat.sub_add_cancel hn]

noncomputable def scalarLift : F p →+* Bi p :=
  (Polynomial.C : (F p)[X] →+* Bi p).comp (Polynomial.C : F p →+* (F p)[X])

noncomputable def pairHom (x y : F p) : Bi p →+* F p :=
  (evalRingHom y).comp (Polynomial.mapRingHom (evalRingHom x))

theorem pairHom_scalar (x y a : F p) : pairHom x y (scalarLift a) = a := by
  simp [pairHom,scalarLift]

noncomputable def rawDigit (S : PrimaryData p) : Bi p :=
  let Z := (delta p)^S.t
  let Q := (highHalfPolynomial S).eval₂ scalarLift Z
  unitMask p * (1-Q^(p-1))

theorem rawDigit_eval (S : PrimaryData p) (x y : F p) :
    atPair (rawDigit S) x y =
      (if x=y then 0 else 1) *
        (1-(highHalfPolynomial S).eval ((x-y)^S.t)^(p-1)) := by
  change pairHom x y _ = _
  unfold rawDigit
  rw [map_mul,map_sub,map_one,map_pow]
  have H : pairHom x y ((highHalfPolynomial S).eval₂ scalarLift ((delta p)^S.t)) =
      (highHalfPolynomial S).eval ((x-y)^S.t) := by
    rw [Polynomial.hom_eval₂]
    have hx : pairHom x y ((delta p)^S.t) = (x-y)^S.t := by
      rw [map_pow]
      exact congrArg (· ^ S.t) (atPair_delta x y)
    have hcomp : (pairHom x y).comp scalarLift = RingHom.id (F p) :=
      RingHom.ext (pairHom_scalar x y)
    rw [hcomp,hx,eval₂_id]
  change atPair (unitMask p) x y * (1-(pairHom x y
    ((highHalfPolynomial S).eval₂ scalarLift ((delta p)^S.t)))^(p-1)) = _
  rw [H,atPair_mask]

theorem rawDigit_authentic (S : PrimaryData p) (h : (F p)[X]) :
    AuthenticDigit S h (rawDigit S) := by
  constructor
  · intro x _
    rw [rawDigit_eval,ite_eq_left rfl,zero_mul]
  · intro x _ y _ hne
    obtain ⟨i,hi,hu⟩ := S.power_cover (S.projected_power (sub_ne_zero.mpr hne))
    refine ⟨i,hi,hu,?_⟩
    rw [rawDigit_eval,ite_eq_right hne,one_mul,← hu]
    by_cases H : i < S.half
    · have hq : (highHalfPolynomial S).eval (S.u^i) ≠ 0 :=
        fun z => (not_le_of_gt H) ((highHalf_zero_iff S hi).mp z)
      rw [ite_eq_left H,ZMod.pow_card_sub_one_eq_one hq,sub_self]
    · have hq := (highHalf_zero_iff S hi).mpr (Nat.le_of_not_gt H)
      rw [ite_eq_right H,hq,zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt),sub_zero]

/-- Lift the same original h to the outer U polynomial. -/
noncomputable def liftU (h : (F p)[X]) : Bi p :=
  h.map (Polynomial.C : F p →+* (F p)[X])

noncomputable def reduceT (h : (F p)[X]) (P : Bi p) : Bi p :=
  P.sum (fun j a => monomial j (a %ₘ h))

/-- Ordinary tensor-coordinate normalization: monic division in U, then
monic division by the same h in every T coefficient. -/
noncomputable def reduceTensor (h : (F p)[X]) (P : Bi p) : Bi p :=
  reduceT h (P %ₘ liftU h)

theorem reduceT_coeff (h : (F p)[X]) (P : Bi p) (j : ℕ) :
    (reduceT h P).coeff j = P.coeff j %ₘ h := by
  rw [reduceT,Polynomial.sum_def,finsetSum_coeff]
  simp only [coeff_monomial_apply]
  by_cases hj : j ∈ P.support
  · simp [hj]
  · have H : P.coeff j = 0 := notMem_support_iff.mp hj
    simp [hj,H]

theorem pairHom_monomial (x y : F p) (j : ℕ) (a : (F p)[X]) :
    pairHom x y (monomial j a) = a.eval x * y^j := by
  simp [pairHom]

theorem reduceT_preserves_pair {h : (F p)[X]} (P : Bi p) {x y : F p}
    (hx : h.IsRoot x) :
    atPair (reduceT h P) x y = atPair P x y := by
  change pairHom x y (∑ j ∈ P.support, monomial j (P.coeff j %ₘ h)) = _
  rw [map_sum,atPair_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [pairHom_monomial,eval_remainder_at_root _ hx]

theorem pairHom_liftU (h : (F p)[X]) (x y : F p) : pairHom x y (liftU h) = h.eval y := by
  have H : (evalRingHom x).comp (Polynomial.C : F p →+* (F p)[X]) = RingHom.id (F p) := by
    ext a
    simp
  simp [pairHom,liftU,Polynomial.map_map,H]

theorem reduceTensor_preserves_pair {h : (F p)[X]} (P : Bi p) {x y : F p}
    (hx : h.IsRoot x) (hy : h.IsRoot y) :
    atPair (reduceTensor h P) x y = atPair P x y := by
  rw [reduceTensor,reduceT_preserves_pair _ hx]
  change pairHom x y (P %ₘ liftU h) = pairHom x y P
  rw [modByMonic_eq_sub_mul_div,map_sub,map_mul,pairHom_liftU,hy,zero_mul,sub_zero]

/-- At every (U-degree, T-degree) cell outside the n by n window the
ordinary coefficient is zero. This also covers a unit modulus. -/
def TensorBound (h : (F p)[X]) (P : Bi p) : Prop :=
  (∀ j, h.natDegree ≤ j → P.coeff j = 0) ∧
  (∀ j, (P.coeff j).degree < (h.natDegree : WithBot ℕ))

theorem reduceTensor_bound {h : (F p)[X]} (hm : h.Monic) (P : Bi p) :
    TensorBound h (reduceTensor h P) := by
  have hU : (liftU h).Monic := hm.map _
  have hUdeg : (liftU h).degree = (h.natDegree : WithBot ℕ) := by
    rw [degree_eq_natDegree hU.ne_zero]
    exact congrArg (fun n : ℕ => (n : WithBot ℕ)) (hm.natDegree_map _)
  have hdeg : (P %ₘ liftU h).degree < (h.natDegree : WithBot ℕ) :=
    (degree_modByMonic_lt _ hU).trans_eq hUdeg
  constructor
  · intro j hj
    have H : (P %ₘ liftU h).coeff j = 0 :=
      coeff_eq_zero_of_degree_lt (hdeg.trans_le (by exact_mod_cast hj))
    rw [reduceTensor,reduceT_coeff,H,zero_modByMonic]
  · intro j
    rw [reduceTensor,reduceT_coeff,← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt _ hm

theorem atT_natDegree_lt {h : (F p)[X]} {P : Bi p} (H : TensorBound h P)
    (hp : 0 < h.natDegree) (x : F p) : (atT P x).natDegree < h.natDegree := by
  by_cases hz : atT P x = 0
  · simpa [hz] using hp
  · by_contra! hle
    apply hz
    have H' := H.1 (atT P x).natDegree hle
    have Hz : (atT P x).coeff (atT P x).natDegree = 0 := by
      change (P.map (evalRingHom x)).coeff (atT P x).natDegree = 0
      rw [coeff_map,H',map_zero]
    exact leadingCoeff_eq_zero.mp Hz

/-- On the split reduced quotient the rectangular representative is unique;
two successive one-dimensional interpolation checks certify this assertion. -/
theorem tensor_bound_ext {h : (F p)[X]} (G : SplitDomain h) (hp : 0 < h.natDegree)
    {A B : Bi p} (hA : TensorBound h A) (hB : TensorBound h B)
    (H : ∀ x y, h.IsRoot x → h.IsRoot y → atPair A x y = atPair B x y) :
    A = B := by
  let R := h.roots.toFinset
  have hr {x : F p} (hx : x ∈ R) : h.IsRoot x :=
    (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hx)
  have hT (x : F p) (hx : x ∈ R) : atT A x = atT B x := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ R
    · intro y hy
      exact H x y (hr hx) (hr hy)
    · rw [show R.card = h.natDegree from G.root_card, max_lt_iff]
      exact ⟨atT_natDegree_lt hA hp x,atT_natDegree_lt hB hp x⟩
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ R
  · intro x hx
    have h := congrArg (fun q : (F p)[X] => q.coeff j) (hT x hx)
    exact (by simpa [atT,coeff_map] using h)
  · rw [show R.card = h.natDegree from G.root_card,max_lt_iff]
    have sub (P : Bi p) (hP : TensorBound h P) : (P.coeff j).natDegree < h.natDegree := by
      by_cases hz : P.coeff j = 0
      · simpa [hz] using hp
      · exact (natDegree_lt_iff_degree_lt hz).mpr (hP.2 j)
    exact ⟨sub A hA,sub B hB⟩

theorem reduceTensor_idempotent {h : (F p)[X]} (G : SplitDomain h) (hp : 0 < h.natDegree)
    (P : Bi p) : reduceTensor h (reduceTensor h P) = reduceTensor h P := by
  apply tensor_bound_ext G hp (reduceTensor_bound G.monic _) (reduceTensor_bound G.monic _)
  intro x y hx hy
  exact reduceTensor_preserves_pair _ hx hy

/-- Sequential AdjoinRoot presentation of the actual doubly reduced tensor
quotient: T is the root of h, then U is a root of h over that coefficient
ring. The coefficient map applies the exact same original h to both slots. -/
noncomputable def tensorMap (h : (F p)[X]) :
    Bi p →+* AdjoinRoot (h.map (AdjoinRoot.of h)) :=
  (AdjoinRoot.mk (h.map (AdjoinRoot.of h))).comp (Polynomial.mapRingHom (AdjoinRoot.mk h))

theorem liftU_map (h : (F p)[X]) :
    (liftU h).map (AdjoinRoot.mk h) = h.map (AdjoinRoot.of h) := by
  rw [liftU,Polynomial.map_map]
  congr 1

/-- Not just matching scalar evaluations: normalization preserves the
exact element in the actual doubly specialized quotient. -/
theorem tensorMap_reduceTensor {h : (F p)[X]} (hm : h.Monic) (P : Bi p) :
    tensorMap h (reduceTensor h P) = tensorMap h P := by
  have H (Q : Bi p) : (reduceT h Q).map (AdjoinRoot.mk h) =
      Q.map (AdjoinRoot.mk h) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [coeff_map,coeff_map,reduceT_coeff]
    exact AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
  change AdjoinRoot.mk _ ((reduceTensor h P).map (AdjoinRoot.mk h)) =
    AdjoinRoot.mk _ (P.map (AdjoinRoot.mk h))
  rw [reduceTensor,H,map_modByMonic (AdjoinRoot.mk h) (show (liftU h).Monic from hm.map _),liftU_map]
  exact AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)

/-- The rectangular normal form is unique in the actual doubly specialized
quotient, even without splitness or squarefreeness. -/
theorem tensorMap_injective_bounded {h : (F p)[X]} (hm : h.Monic)
    {A B : Bi p} (hA : TensorBound h A) (hB : TensorBound h B)
    (he : tensorMap h A = tensorMap h B) : A = B := by
  by_cases hn : h.natDegree = 0
  · apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    have H : h.natDegree ≤ j := by omega
    exact (hA.1 j H).trans (hB.1 j H).symm
  let _ : Nontrivial (AdjoinRoot h) := AdjoinRoot.nontrivial h (by
    rw [degree_eq_natDegree hm.ne_zero]
    simpa using hn)
  let g := h.map (AdjoinRoot.of h)
  have hg : g.Monic := hm.map _
  have d (Q : Bi p) (hQ : TensorBound h Q) :
      (Q.map (AdjoinRoot.mk h)) %ₘ g = Q.map (AdjoinRoot.mk h) := by
    apply (modByMonic_eq_self_iff hg).mpr
    have hgdeg : g.degree = (h.natDegree : WithBot ℕ) := by
      rw [degree_eq_natDegree hg.ne_zero]
      exact congrArg (fun n : ℕ => (n : WithBot ℕ)) (hm.natDegree_map _)
    rw [hgdeg,degree_lt_iff_coeff_zero]
    intro j hj
    rw [coeff_map,hQ.1 j hj,map_zero]
  have H := congrArg (AdjoinRoot.modByMonicHom hg) he
  change AdjoinRoot.modByMonicHom hg (AdjoinRoot.mk g (A.map (AdjoinRoot.mk h))) =
    AdjoinRoot.modByMonicHom hg (AdjoinRoot.mk g (B.map (AdjoinRoot.mk h))) at H
  rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,d A hA,d B hB] at H
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  have E := congrArg (fun Q : (AdjoinRoot h)[X] => Q.coeff j) H
  rw [coeff_map,coeff_map] at E
  have E' := congrArg (AdjoinRoot.modByMonicHom hm) E
  have hsmall (P : Bi p) (hP : TensorBound h P) : P.coeff j %ₘ h = P.coeff j :=
    (modByMonic_eq_self_iff hm).mpr
      ((hP.2 j).trans_eq (degree_eq_natDegree hm.ne_zero).symm)
  rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,hsmall A hA,hsmall B hB] at E'
  exact E'

theorem reduceTensor_unique {h : (F p)[X]} (hm : h.Monic) (P : Bi p) :
    ∃! Q, TensorBound h Q ∧ tensorMap h Q = tensorMap h P := by
  refine ⟨reduceTensor h P,⟨reduceTensor_bound hm P,tensorMap_reduceTensor hm P⟩,?_⟩
  intro Q HQ
  exact tensorMap_injective_bounded hm HQ.1 (reduceTensor_bound hm P)
    (HQ.2.trans (tensorMap_reduceTensor hm P).symm)

/-- The reference producer fills the existing input-indexed callback packet
using only the common scalar record and the received original h. -/
noncomputable def initialDigit (S : PrimaryData p) (h : (F p)[X]) : InitialDigit h :=
  ⟨S,reduceTensor h (rawDigit S)⟩

theorem initialDigit_bound (S : PrimaryData p) {h : (F p)[X]} (hm : h.Monic) :
    TensorBound h (initialDigit S h).repr :=
  reduceTensor_bound hm _

theorem initialDigit_authentic (S : PrimaryData p) (h : (F p)[X]) :
    AuthenticDigit (initialDigit S h).primary h (initialDigit S h).repr := by
  have H := rawDigit_authentic S h
  constructor
  · intro x hx
    change atPair (reduceTensor h (rawDigit S)) x x = 0
    rw [reduceTensor_preserves_pair _ hx hx]
    exact H.diagonal x hx
  · intro x hx y hy hn
    obtain ⟨i,hi,hu,hd⟩ := H.offDiagonal x hx y hy hn
    refine ⟨i,hi,hu,?_⟩
    change atPair (reduceTensor h (rawDigit S)) x y = _
    rw [reduceTensor_preserves_pair _ hx hy]
    exact hd

section Callback
variable {Context : Type*}

/-- The narrower source interface: a common genuine scalar record, and
the separately open proper-divisor routine. It contains no digit, root,
row-degree output, or per-fibre problem solution. -/
structure SharedPrimaryBackend (p : ℕ) [Fact p.Prime] (Context : Type*) where
  primary : Context → PrimaryData p
  ready : Context → ℕ → Prop
  proper : Context → (F p)[X] → (F p)[X] → (F p)[X]
  proper_exact : ∀ c h, SplitDomain h → ready c h.natDegree →
    Odd p → 1 < h.natDegree → h.natDegree < p →
    ProperDivisorSpecBelow h (proper c h) h.natDegree

noncomputable def SharedPrimaryBackend.reference (W : SharedPrimaryBackend p Context) :
    RootedBackend p Context where
  ready := W.ready
  init c h := initialDigit (W.primary c) h
  proper := W.proper
  authentic c h _ _ _ _ _ := initialDigit_authentic (W.primary c) h
  proper_exact := W.proper_exact

noncomputable def SharedPrimaryBackend.balancedPort (W : SharedPrimaryBackend p Context) :
    NativeBerlekampCaller.BalancedSplitPort p Context :=
  rootedBalancedPort W.reference

theorem SharedPrimaryBackend.balancedPort_exact (W : SharedPrimaryBackend p Context)
    (c : Context) (h : (F p)[X]) (G : SplitDomain h) (hr : W.ready c h.natDegree)
    (ho : Odd p) (hn : 1 < h.natDegree) (hp : h.natDegree < p) :
    ∃ xs, W.balancedPort.run c h = some xs ∧ rootProduct xs = h ∧
      (xs : Multiset (F p)) = h.roots ∧ xs.Nodup ∧
      (∀ a, a ∈ xs ↔ h.IsRoot a) ∧ xs.length = h.natDegree :=
  rootedBalancedPort_exact W.reference c h G hr ho hn hp

end Callback

section F17Control
private instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private abbrev K17 := F 17

private def primary17 : PrimaryData 17 :=
  PrimaryData.ofHalfCheck 3 3 1 (by decide) ⟨0,rfl⟩ (by decide) (by decide)

private noncomputable def h17 : K17[X] := X*(X-C 1)

private theorem from_index17 {x y : K17} (hx : h17.IsRoot x) (hy : h17.IsRoot y)
    (hne : x ≠ y) (i : ℕ) (hi : i < primary17.period)
    (hval : primary17.u^i = (x-y)^primary17.t) :
    atPair (initialDigit primary17 h17).repr x y = if i < primary17.half then 0 else 1 := by
  obtain ⟨k,hk,hz,hbit⟩ := (initialDigit_authentic primary17 h17).offDiagonal x hx y hy hne
  have E : k = i := primary17.pow_inj hk hi (hz.trans hval.symm)
  simpa only [initialDigit,E] using hbit

-- Nontrivial 16-element primary subgroup: original quotient reduction
-- preserves the actual high-bit gate on both orientations. No exponent
-- information was supplied to initialDigit.
example : TensorBound h17 (initialDigit primary17 h17).repr ∧
    atPair (initialDigit primary17 h17).repr 0 1 = (1:K17) ∧
    atPair (initialDigit primary17 h17).repr 1 0 = 0 ∧
    atPair (initialDigit primary17 h17).repr 1 1 = 0 := by
  have h0 : h17.IsRoot 0 := by simp [h17,IsRoot.def]
  have h1 : h17.IsRoot 1 := by simp [h17,IsRoot.def]
  have hm : h17.Monic := monic_X.mul (monic_X_sub_C 1)
  have fwd := from_index17 h0 h1 (by decide) 8 (by decide) (by decide)
  have rev := from_index17 h1 h0 (by decide) 0 (by decide) (by decide)
  exact ⟨initialDigit_bound primary17 hm, fwd.trans (by decide), rev.trans (by decide),
    (initialDigit_authentic primary17 h17).diagonal 1 h1⟩

end F17Control


end PrimeFieldFactorization.NativePrimaryTournament
