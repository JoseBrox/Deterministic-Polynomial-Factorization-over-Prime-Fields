import FactorizationAlgebra.ConductorPrimaryProduct

namespace PrimeFieldFactorization.ConductorRayComplement

open Polynomial ExactMonic CyclotomicReferenceInput ConductorPrimaryProduct
open Function
open scoped BigOperators

/-- Literal coefficient substitution in the actual, unchanged ray quotient. -/
def evalAt {A : Type*} (o : CoeffOps A) {n : Nat} (f x w : Fin n → A) : Fin n → A :=
  let O := tailOps o f
  (List.finRange n).foldr (fun j s => O.add
    (O.mul (constantVec o n (w j)) (powerOps O x j.val)) s) O.zero

theorem read_evalAt {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f x w : Fin n → A) :
    (tailModel b hn f).read (evalAt o f x w) =
      (readVector b w).eval₂ (AdjoinRoot.of (tailPoly b f)) ((tailModel b hn f).read x) := by
  let M := tailModel b hn f
  let O := tailOps o f
  have hd : (readVector b w).natDegree < n := by
    by_cases hz : readVector b w = 0
    · simpa [hz] using hn
    · exact (natDegree_lt_iff_degree_lt hz).mpr (poly_degree_lt _ _)
  rw [Polynomial.as_sum_range_C_mul_X_pow' _ hd]
  change M.read _ = (eval₂RingHom (AdjoinRoot.of (tailPoly b f)) (M.read x)) _
  rw [map_sum]
  have hlist : ∀ l : List (Fin n),
      M.read (l.foldr (fun j s => O.add
        (O.mul (constantVec o n (w j)) (powerOps O x j.val)) s) O.zero) =
        (l.map (fun j => AdjoinRoot.of (tailPoly b f) (b.read (w j)) * (M.read x)^j.val)).sum := by
    intro l
    induction l with
    | nil => exact M.zero_spec
    | cons j l ih =>
      rw [List.foldr_cons,List.map_cons,List.sum_cons,M.add_spec,M.mul_spec,ih,
        tailModel_constant b hn f,powerOps_read M]
  change M.read ((List.finRange n).foldr _ O.zero) = _
  rw [hlist]
  have hv : (List.finRange n).Nodup := List.nodup_finRange n
  rw [← List.sum_toFinset _ hv]
  rw [List.toFinset_finRange, Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  change _ = (C ((readVector b w).coeff j) * X^j).eval₂
    (AdjoinRoot.of (tailPoly b f)) (M.read x)
  rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,coeff_readVector]
  simp [hj']

/-- The image of the ray variable is accepted only when the original
    monic relation holds at that exact word. -/
def actionFlag {A : Type*} (o : CoeffOps A) {n : Nat} (f x : Fin n → A) : Bool :=
  let O := tailOps o f
  O.eq (O.add (powerOps O x n) (evalAt o f x f)) O.zero

theorem actionFlag_exact {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f x : Fin n → A) :
    actionFlag o f x = true ↔
      (tailPoly b f).eval₂ (AdjoinRoot.of (tailPoly b f)) ((tailModel b hn f).read x) = 0 := by
  let M := tailModel b hn f
  change (tailOps o f).eq ((tailOps o f).add (powerOps (tailOps o f) x n)
    (evalAt o f x f)) (tailOps o f).zero = true ↔ _
  rw [M.eq_spec,M.zero_spec,M.add_spec,powerOps_read M,read_evalAt b hn]
  let i := AdjoinRoot.of (tailPoly b f)
  have he : (X^n+readVector b f).eval₂ i (M.read x) =
      (M.read x)^n + (readVector b f).eval₂ i (M.read x) := by
    change (eval₂RingHom i (M.read x)) (X^n+readVector b f) = _
    rw [map_add,map_pow]
    simp only [coe_eval₂RingHom,eval₂_X]
  change (M.read x)^n + (readVector b f).eval₂ i (M.read x) = 0 ↔
    (X^n+readVector b f).eval₂ i (M.read x) = 0
  rw [he]

noncomputable def action {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f x : Fin n → A)
    (hx : actionFlag o f x = true) : AdjoinRoot (tailPoly b f) →+* AdjoinRoot (tailPoly b f) :=
  AdjoinRoot.lift (AdjoinRoot.of (tailPoly b f)) ((tailModel b hn f).read x)
    ((actionFlag_exact b hn f x).mp hx)

theorem read_action {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f x w : Fin n → A)
    (hx : actionFlag o f x = true) :
    (tailModel b hn f).read (evalAt o f x w) =
      action b hn f x hx ((tailModel b hn f).read w) := by
  rw [read_evalAt]
  calc
    _ = action b hn f x hx (AdjoinRoot.mk (tailPoly b f) (readVector b w)) :=
      (AdjoinRoot.lift_mk ((actionFlag_exact b hn f x).mp hx) (readVector b w)).symm
    _ = _ := congrArg (action b hn f x hx) (tailModel_read b hn f w).symm

theorem read_iterate {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f x w : Fin n → A)
    (hx : actionFlag o f x = true) (j : Nat) :
    (tailModel b hn f).read ((evalAt o f x)^[j] w) =
      (action b hn f x hx)^[j] ((tailModel b hn f).read w) := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply',read_action b hn f x _ hx,ih]

/-- Reference computation of the ordered product along the r-step orbit. -/
def complementNorm {W : Type*} (o : CoeffOps W) (step : W → W) (r m : Nat) (u : W) : W :=
  ((List.range m).map fun j => (step^[r*j]) u).foldr o.mul o.one

theorem read_norm {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f x w : Fin n → A)
    (hx : actionFlag o f x = true) (r m : Nat) :
    (tailModel b hn f).read (complementNorm (tailOps o f) (evalAt o f x) r m w) =
      ∏ j ∈ Finset.range m, (action b hn f x hx)^[r*j] ((tailModel b hn f).read w) := by
  let M := tailModel b hn f
  let O := tailOps o f
  let g := action b hn f x hx
  have hlist : ∀ l : List Nat,
      M.read ((l.map fun j => (evalAt o f x)^[r*j] w).foldr O.mul O.one) =
        (l.map fun j => g^[r*j] (M.read w)).prod := by
    intro l
    induction l with
    | nil => exact M.one_spec
    | cons j l ih =>
      rw [List.map_cons,List.map_cons,List.foldr_cons,List.prod_cons,M.mul_spec,ih,read_iterate b hn f x w hx]
  rw [complementNorm,hlist]
  rw [← List.prod_toFinset _ List.nodup_range,List.toFinset_range]

section Semantic

variable {S : Type*} [CommRing S]

theorem orbit_fix {σ : S →+* S} {k : Nat} {u : S} (h : σ^[k] u = u) (j : Nat) :
    σ^[k*j] u = u := by
  rw [iterate_mul]
  exact IsFixedPt.iterate h j

theorem orbit_eigen {σ : S →+* S} {m : Nat} {l u : S}
    (hfix : σ^[m] l = l) (h : σ^[m] u = l*u) (c : Nat) :
    σ^[m*c] u = l^c*u := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ,Nat.add_comm,iterate_add_apply,ih,iterate_map_mul,iterate_map_pow,hfix,h,pow_succ]
    ring

private theorem action_prod {I : Type*} (σ : S →+* S) (n : Nat) (s : Finset I)
    (F : I → S) :
    σ^[n] (∏ i ∈ s, F i) = ∏ i ∈ s, σ^[n] (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj,Finset.prod_insert hj,iterate_map_mul,ih]

private theorem fixed_product (σ : S →+* S) (r m : Nat) (u : S)
    (hm : 0 < m) (h : σ^[r*m] u = u) :
    σ^[r] (∏ j ∈ Finset.range m, σ^[r*j] u) =
      ∏ j ∈ Finset.range m, σ^[r*j] u := by
  rw [action_prod]
  have hp (j : Nat) : σ^[r] (σ^[r*j] u) = σ^[r*(j+1)] u := by
    rw [← iterate_add_apply,Nat.mul_succ,Nat.add_comm]
  simp_rw [hp]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Finset.prod_range_succ,Finset.prod_range_succ',h]
  simp [mul_comm]

private theorem eigen_product (σ : S →+* S) (r m : Nat) (z u : S)
    (hz : σ z = z) (hu : σ^[m] u = z*u) :
    σ^[m] (∏ j ∈ Finset.range m, σ^[r*j] u) =
      z^m * ∏ j ∈ Finset.range m, σ^[r*j] u := by
  rw [action_prod]
  have hz' : ∀ k, σ^[k] z = z := fun k => IsFixedPt.iterate hz k
  have h (j : Nat) : σ^[m] (σ^[r*j] u) = z * σ^[r*j] u := by
    rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply,hu,iterate_map_mul,hz']
  simp_rw [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range]

/-- The literal complement norm has the desired character after the
    inverse-of-m correction. The only required period is on the checked input. -/
theorem complement_eigen (σ : S →+* S) (r m c t : Nat) (z u : S)
    (hm : 0 < m) (hc : c*m % r = 1) (hz : σ z = z) (hzr : z^r = 1)
    (hper : σ^[r*m] u = u) (heig : σ^[m] u = z^(m*t)*u) :
    let w := ∏ j ∈ Finset.range m, σ^[r*j] u
    σ (w^c) = z^t * w^c ∧ σ ((w^c)^r) = (w^c)^r := by
  let w := ∏ j ∈ Finset.range m, σ^[r*j] u
  have hw := fixed_product σ r m u hm hper
  have hz' : ∀ k, σ^[k] z = z := fun k => IsFixedPt.iterate hz k
  have hE := eigen_product σ r m (z^(m*t)) u (by rw [map_pow,hz]) heig
  have hLambda : σ^[m] ((z^(m*t))^m) = ((z^(m*t))^m) := by rw [iterate_map_pow,iterate_map_pow,hz']
  have hrw : σ^[r] (w^c) = w^c := by rw [iterate_map_pow,hw]
  have hmod : 1+r*(c*m/r) = c*m := by simpa only [hc] using Nat.mod_add_div (c*m) r
  have hraw : σ^[m*c] w = ((z^(m*t))^m)^c*w := orbit_eigen hLambda hE c
  have hread : σ^[m*c] (w^c) = σ (w^c) := by
    rw [Nat.mul_comm m c,← hmod,iterate_add_apply,orbit_fix hrw,iterate_one]
  have hzc : z^(m*c) = z := by
    rw [Nat.mul_comm m c,← hmod,pow_add,pow_mul,hzr,one_pow,mul_one,pow_one]
  have hchar : (((z^(m*t))^m)^c)^c = z^t := by
    simp only [← pow_mul]
    rw [show ((m*t)*m)*c*c = (m*c)*((m*c)*t) by ac_rfl,pow_mul,hzc,pow_mul,hzc]
  have hfinal : σ (w^c) = z^t * w^c := by
    rw [← hread,iterate_map_pow,hraw,mul_pow,hchar]
  refine ⟨hfinal,?_⟩
  rw [map_pow,hfinal,mul_pow,← pow_mul,Nat.mul_comm t r,pow_mul,hzr,one_pow,one_mul]

theorem norm_isUnit (σ : S →+* S) (r m : Nat) {u : S} (hu : IsUnit u) :
    IsUnit (∏ j ∈ Finset.range m, σ^[r*j] u) := by
  have hh (k : Nat) : IsUnit (σ^[k] u) := by
    induction k with
    | zero => exact hu
    | succ k ih => rw [iterate_succ_apply']; exact ih.map σ
  exact IsUnit.prod_iff.mpr (fun j _ => hh _)

end Semantic

/-- The inverse exponent is actually selected; it is not supplied with the unit. -/
def correction (r m : Nat) : Option Nat :=
  (List.range r).find? fun c => decide (c*m % r = 1)

theorem correction_sound (r m c : Nat) (h : correction r m = some c) :
    c*m % r = 1 := by
  unfold correction at h
  have hc : (fun a : Nat => decide (a*m % r = 1)) c = true := List.find?_some (p := fun j : Nat => decide (j*m % r = 1)) h
  exact of_decide_eq_true hc

def clockFlag {A : Type*} (o : CoeffOps A) {n : Nat} (f x u inv z : Fin n → A)
    (r m t : Nat) : Bool :=
  let O := tailOps o f
  let step := evalAt o f x
  O.eq ((step^[r*m]) u) u &&
  O.eq ((step^[m]) u) (O.mul (powerOps O z (m*t)) u) &&
  O.eq (O.mul u inv) O.one

/-- No output unit is supplied. Check the original represented endomorphism,
    root-of-unity power, and (on the nontrivial branch) seed period, eigen
    equation and inverse. Then execute the actual complementary product. -/
def compile {A : Type*} (o : CoeffOps A) {n : Nat} (f x u inv : Fin n → A)
    (z : A) (r m t : Nat) : Option (Fin n → A) :=
  let O := tailOps o f
  let zw := constantVec o n z
  if (decide (0 < m ∧ n = r*m ∧ t < r) &&
      actionFlag o f x && O.eq (powerOps O zw r) O.one) = true then
    if t = 0 then some O.one
    else if clockFlag o f x u inv zw r m t = true then
      (correction r m).map fun c => powerOps O (complementNorm O (evalAt o f x) r m u) c
    else none
  else none

theorem compile_sound {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f x u inv v : Fin n → A)
    (z : A) (r m t : Nat) (hv : compile o f x u inv z r m t = some v) :
    let M := tailModel b hn f
    let zv := AdjoinRoot.of (tailPoly b f) (b.read z)
    ∃ hx : actionFlag o f x = true, IsUnit (M.read v) ∧
      action b hn f x hx (M.read v) = zv^t * M.read v ∧
      action b hn f x hx ((M.read v)^r) = (M.read v)^r := by
  let O := tailOps o f
  let M := tailModel b hn f
  let zw := constantVec o n z
  let zv := AdjoinRoot.of (tailPoly b f) (b.read z)
  have hzv : M.read zw = zv := tailModel_constant b hn f z
  let shape := decide (0 < m ∧ n = r*m ∧ t < r) &&
    actionFlag o f x && O.eq (powerOps O zw r) O.one
  change (if shape = true then
    if t = 0 then some O.one
    else if clockFlag o f x u inv zw r m t = true then
      (correction r m).map fun c => powerOps O (complementNorm O (evalAt o f x) r m u) c
    else none
    else none) = some v at hv
  by_cases hh : shape = true
  · rw [ite_eq_left hh] at hv
    have hh' : (decide (0 < m ∧ n = r*m ∧ t < r) &&
        actionFlag o f x && O.eq (powerOps O zw r) O.one) = true := hh
    obtain ⟨hshapeX,hzr⟩ := Bool.and_eq_true_iff.mp hh'
    obtain ⟨hshape,hx⟩ := Bool.and_eq_true_iff.mp hshapeX
    have hm := (of_decide_eq_true hshape : 0 < m ∧ n = r*m ∧ t < r).1
    have hzrp : zv^r = 1 := by
      have hh := (M.eq_spec _ _).mp hzr
      rw [powerOps_read M,M.one_spec,hzv] at hh
      exact hh
    let σ := action b hn f x hx
    have hz : σ zv = zv := by
      exact AdjoinRoot.lift_of (x := b.read z) _
    refine ⟨hx,?_⟩
    split at hv
    · rename_i hzero
      subst t
      have he := Option.some.inj hv
      subst v
      change IsUnit (M.read O.one) ∧ σ (M.read O.one) = zv^0 * M.read O.one ∧
        σ ((M.read O.one)^r) = (M.read O.one)^r
      have hOne : M.read O.one = 1 := M.one_spec
      rw [hOne]
      simp
    · split at hv
      · rename_i hclock
        change (O.eq ((evalAt o f x)^[r*m] u) u &&
          O.eq ((evalAt o f x)^[m] u) (O.mul (powerOps O zw (m*t)) u) &&
          O.eq (O.mul u inv) O.one) = true at hclock
        obtain ⟨hpe,hi⟩ := Bool.and_eq_true_iff.mp hclock
        obtain ⟨hp,he⟩ := Bool.and_eq_true_iff.mp hpe
        obtain ⟨c,hc,hv⟩ := Option.map_eq_some_iff.mp hv
        have hper := (M.eq_spec _ _).mp hp
        rw [read_iterate b hn f x u hx] at hper
        have heig := (M.eq_spec _ _).mp he
        rw [read_iterate b hn f x u hx,M.mul_spec,powerOps_read M,hzv] at heig
        have hu : IsUnit (M.read u) := by
          have hinv := (M.eq_spec _ _).mp hi
          rw [M.mul_spec,M.one_spec] at hinv
          exact IsUnit.of_mul_eq_one _ hinv
        let w := ∏ j ∈ Finset.range m, σ^[r*j] (M.read u)
        have hw : M.read v = w^c := by
          rw [← hv,powerOps_read M,read_norm b hn f x u hx]
        change IsUnit (M.read v) ∧ σ (M.read v) = zv^t * M.read v ∧
          σ ((M.read v)^r) = (M.read v)^r
        rw [hw]
        exact ⟨(norm_isUnit σ r m hu).pow c,
          complement_eigen σ r m c t zv (M.read u) hm (correction_sound r m c hc) hz hzrp hper heig⟩
      · cases hv
  · rw [ite_eq_right hh] at hv
    cases hv

section Fibres

variable {A R I L : Type*} [CommRing R] [Nontrivial R] [Field L]
  {o : CoeffOps A} (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f : Fin n → A)
  (base : I → R →+* L) (roots : I → Fin n → L)
  (hroot : ∀ i j, (tailPoly b f).eval₂ (base i) (roots i j) = 0)

noncomputable def fibrePoint (i : I) (j : Fin n) : AdjoinRoot (tailPoly b f) →+* L :=
  AdjoinRoot.lift (base i) (roots i j) (hroot i j)

/-- Descent is not an input equality about the produced word. A single
    geometric δ-orbit over each jointly faithful base fibre forces any
    fixed represented word to have no positive ray coordinates. -/
theorem fixed_word_is_constant (hb : Function.Injective b.read)
    (hj : ∀ a c : R, (∀ i, base i a = base i c) → a = c)
    (hsep : ∀ i, Function.Injective (roots i))
    (σ : AdjoinRoot (tailPoly b f) →+* AdjoinRoot (tailPoly b f))
    (hOrbit : ∀ i j, ∃ k : Nat, ∀ y, fibrePoint b f base roots hroot i j y =
      fibrePoint b f base roots hroot i ⟨0,hn⟩ (σ^[k] y))
    (w : Fin n → A) (hw : σ ((tailModel b hn f).read w) = (tailModel b hn f).read w) :
    w = constantVec o n (w ⟨0,hn⟩) := by
  let P := readVector b w
  let j0 : Fin n := ⟨0,hn⟩
  let M := tailModel b hn f
  have hp : P.natDegree < n := by
    by_cases hz : P = 0
    · simpa [hz] using hn
    · exact (natDegree_lt_iff_degree_lt hz).mpr (poly_degree_lt _ _)
  have he (i : I) (j : Fin n) : fibrePoint b f base roots hroot i j (M.read w) =
      (P.map (base i)).eval (roots i j) := by
    rw [fibrePoint]
    change AdjoinRoot.lift (base i) (roots i j) (hroot i j) (M.read w) = _
    rw [show M.read w = AdjoinRoot.mk (tailPoly b f) P from tailModel_read b hn f w,
      AdjoinRoot.lift_mk,Polynomial.eval_map]
  have hconstant (i : I) : P.map (base i) = C ((P.map (base i)).eval (roots i j0)) := by
    apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ (hsep i)
    · intro j
      obtain ⟨k,hk⟩ := hOrbit i j
      rw [eval_C,← he i j,← he i j0,hk,IsFixedPt.iterate hw]
    · rw [natDegree_C,max_eq_left (Nat.zero_le _),Fintype.card_fin]
      exact lt_of_le_of_lt natDegree_map_le hp
  funext j
  by_cases hh : j.val = 0
  · have hJ : j = j0 := Fin.ext hh
    subst j
    simp [constantVec,j0]
  · have hz : b.read (w j) = 0 := by
      apply hj
      intro i
      have hC := congrArg (fun Q : L[X] => Q.coeff j.val) (hconstant i)
      simpa [P,coeff_map,coeff_readVector,cut,j.isLt,coeff_C,hh,Ne.symm hh] using hC
    apply hb
    simp [constantVec,hh,hz,b.zero_spec]

end Fibres

structure RegularFrame {A R I L : Type*} [CommRing R] [Nontrivial R] [Field L]
    {o : CoeffOps A} (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f x : Fin n → A) where
  base : I → R →+* L
  roots : I → Fin n → L
  rootSpec : ∀ i j, (tailPoly b f).eval₂ (base i) (roots i j) = 0
  faithful : ∀ a c : R, (∀ i, base i a = base i c) → a = c
  distinct : ∀ i, Function.Injective (roots i)
  orbit : ∀ (hx : actionFlag o f x = true) i j, ∃ k : Nat, ∀ y,
    fibrePoint b f base roots rootSpec i j y =
      fibrePoint b f base roots rootSpec i ⟨0,hn⟩ ((action b hn f x hx)^[k] y)

theorem compile_power_descent {A R I L : Type*} [CommRing R] [Nontrivial R] [Field L]
    {o : CoeffOps A} (b : CoeffModel (R := R) o) (hb : Function.Injective b.read)
    {n : Nat} (f x u inv v : Fin (n+1) → A) (z : A) (r m t : Nat)
    (F : RegularFrame (I := I) (L := L) b n.succ_pos f x)
    (hv : compile o f x u inv z r m t = some v) :
    let w := powerOps (tailOps o f) v r
    constantAt o w = some (w 0) := by
  obtain ⟨hx,_,_,hp⟩ := compile_sound b n.succ_pos f x u inv v z r m t hv
  let w := powerOps (tailOps o f) v r
  change constantAt o w = some (w 0)
  rw [constantAt_exact b hb]
  exact fixed_word_is_constant b n.succ_pos f F.base F.roots F.rootSpec hb F.faithful F.distinct
    (action b n.succ_pos f x hx) (F.orbit hx) w (by
      simpa only [w,powerOps_read (tailModel b n.succ_pos f)] using hp)

structure Seed (p d h : Nat) where
  degreePred : Nat
  tail : Fin (degreePred+1) → Hilbert p d h
  image : Fin (degreePred+1) → Hilbert p d h
  eigenunit : Fin (degreePred+1) → Hilbert p d h
  inverse : Fin (degreePred+1) → Hilbert p d h

/-- Use the very same original cyclotomic mark, base Hilbert tail and ray
    tail. The only output field word is assembled by the complement loop. -/
def produceRay {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r m k : Nat)
    (D : Seed p P.degree (h+1)) : Option (RayInput p P.degree (h+1)) :=
  let z := constantVec (cycloOps P) (h+1) (fun j => P.mark[j.val])
  (compile (hilbertOps P t) D.tail D.image D.eigenunit D.inverse z r m k).map
    fun u => ⟨D.degreePred,D.tail,u⟩

/-- The existing projectRay consumes the actual computed RayInput, not a
    supplied conjugate, equivalent word, or scalar. -/
def produceProjected {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r m k : Nat)
    (D : Seed p P.degree (h+1)) :
    Option (RayInput p P.degree (h+1) × Hilbert p P.degree (h+1)) :=
  (produceRay P t r m k D).bind fun R => (projectRay P t r R).map fun b => (R,b)

theorem produceProjected_exact {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (m k : Nat) (D : Seed p P.degree (h+1))
    (R : RayInput p P.degree (h+1)) (b : Hilbert p P.degree (h+1)) :
    produceProjected P t r m k D = some (R,b) ↔
      produceRay P t r m k D = some R ∧
      (rayModel P H t R).read R.unit ^ r =
        AdjoinRoot.of (rayPoly P H t R) ((hilbertModel P H t).read b) := by
  simp only [produceProjected,Option.bind_eq_some_iff,Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨RR,hRR,bb,hbb,rfl,rfl⟩
    exact ⟨hRR,(projectRay_exact P H t RR bb).mp hbb⟩
  · rintro ⟨hR,hb⟩
    exact ⟨R,hR,b,(projectRay_exact P H t R b).mpr hb,rfl,rfl⟩

private theorem hilbertPositive {p r h : Nat} [Fact p.Prime] (P : Packet p)
    (H : Authentic r P) (t : Fin (h+1) → ZMod p) :
    Nontrivial (AdjoinRoot (hilbertPoly P H t)) := by
  let _ : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
  have hm := tailPoly_monic (cycloModel P H) (hilbertTail P t)
  have hd := tailPoly_degree (cycloModel P H) (hilbertTail P t)
  apply AdjoinRoot.nontrivial
  change (tailPoly (cycloModel P H) (hilbertTail P t)).degree ≠ 0
  rw [degree_eq_natDegree hm.ne_zero,hd]
  exact_mod_cast (Nat.succ_ne_zero h)

/-- Proof-only model of the real ray geometry supplied upstream.
    Its regularity concerns the full ray, not just one short orbit. -/
abbrev RayFrame {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (D : Seed p P.degree (h+1)) (I L : Type*) [Field L] :=
  let _ : Nontrivial (AdjoinRoot (hilbertPoly P H t)) := hilbertPositive P H t
  RegularFrame (I := I) (L := L) (hilbertModel P H t) D.degreePred.succ_pos D.tail D.image

/-- An accepted complement kernel and a genuine full-fibre action give an
    actual return from the unchanged scalar readback. No scalar is supplied. -/
theorem produceProjected_of_frame {p r h : Nat} {I L : Type*} [Field L] [Fact p.Prime]
    (P : Packet p) (H : Authentic r P) (t : Fin (h+1) → ZMod p) (m k : Nat)
    (D : Seed p P.degree (h+1)) (F : RayFrame P H t D I L)
    (R : RayInput p P.degree (h+1)) (hR : produceRay P t r m k D = some R) :
    ∃ b, produceProjected P t r m k D = some (R,b) := by
  let _ : Nontrivial (AdjoinRoot (hilbertPoly P H t)) := hilbertPositive P H t
  let z := constantVec (cycloOps P) (h+1) (fun j => P.mark[j.val])
  have hC : (compile (hilbertOps P t) D.tail D.image D.eigenunit D.inverse z r m k).map
      (fun u => (⟨D.degreePred,D.tail,u⟩ : RayInput p P.degree (h+1))) = some R := hR
  obtain ⟨v,hv,he⟩ := Option.map_eq_some_iff.mp hC
  subst R
  have hF := compile_power_descent (hilbertModel P H t) (hilbertModel_injective P H t)
    D.tail D.image D.eigenunit D.inverse v z r m k F hv
  let w := powerOps (tailOps (hilbertOps P t) D.tail) v r
  refine ⟨w 0,?_⟩
  rw [produceProjected,hR,Option.bind_some]
  change (constantAt (hilbertOps P t) w).map _ = _
  rw [hF]
  rfl

end PrimeFieldFactorization.ConductorRayComplement
