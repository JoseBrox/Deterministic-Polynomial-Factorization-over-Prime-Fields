import FactorizationAlgebra.ConductorRayDenominator

namespace PrimeFieldFactorization.ConductorRayCrossRow

open Polynomial ExactMonic CyclotomicReferenceInput ConductorPrimaryProduct
open ConductorRayComplement

/-- Apply the base lift to every coefficient before substituting the
    ray coordinate. A constant-coefficient ray substitution is not enough. -/
def semi {A : Type*} (o : CoeffOps A) {n : Nat} (f : Fin n → A)
    (base : A → A) (x w : Fin n → A) : Fin n → A :=
  evalAt o f x (fun i => base (w i))

def liftFlag {A : Type*} (o : CoeffOps A) {n : Nat} (f : Fin n → A)
    (base : A → A) (x : Fin n → A) : Bool :=
  let O := tailOps o f
  O.eq (O.add (powerOps O x n) (semi o f base x f)) O.zero

theorem read_map {A R : Type*} [CommRing R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) (base : A → A) (σ : R →+* R)
    (hb : ∀ a, b.read (base a) = σ (b.read a)) {n : Nat} (w : Fin n → A) :
    readVector b (fun i => base (w i)) = (readVector b w).map σ := by
  ext i
  rw [coeff_map,coeff_readVector,coeff_readVector]
  by_cases hi : i < n <;> simp [hi,hb]

theorem read_semi {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f : Fin n → A)
    (base : A → A) (σ : R →+* R) (hb : ∀ a, b.read (base a) = σ (b.read a))
    (x w : Fin n → A) :
    (tailModel b hn f).read (semi o f base x w) =
      (readVector b w).eval₂ ((AdjoinRoot.of (tailPoly b f)).comp σ)
        ((tailModel b hn f).read x) := by
  rw [semi,read_evalAt,read_map b base σ hb,Polynomial.eval₂_map]

theorem liftFlag_exact {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f : Fin n → A)
    (base : A → A) (σ : R →+* R) (hb : ∀ a, b.read (base a) = σ (b.read a))
    (x : Fin n → A) :
    liftFlag o f base x = true ↔
      (tailPoly b f).eval₂ ((AdjoinRoot.of (tailPoly b f)).comp σ)
        ((tailModel b hn f).read x) = 0 := by
  let M := tailModel b hn f
  let i := (AdjoinRoot.of (tailPoly b f)).comp σ
  change (tailOps o f).eq ((tailOps o f).add (powerOps (tailOps o f) x n)
    (semi o f base x f)) (tailOps o f).zero = true ↔ _
  rw [M.eq_spec,M.zero_spec,M.add_spec,powerOps_read M,read_semi b hn f base σ hb]
  have he : (X^n+readVector b f).eval₂ i (M.read x) =
      (M.read x)^n + (readVector b f).eval₂ i (M.read x) := by
    change (eval₂RingHom i (M.read x)) (X^n+readVector b f) = _
    rw [map_add,map_pow]
    simp only [coe_eval₂RingHom,eval₂_X]
  change (M.read x)^n + (readVector b f).eval₂ i (M.read x) = 0 ↔
    (X^n+readVector b f).eval₂ i (M.read x) = 0
  rw [he]

noncomputable def rayLift {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f : Fin n → A)
    (base : A → A) (σ : R →+* R) (hb : ∀ a, b.read (base a) = σ (b.read a))
    (x : Fin n → A) (hx : liftFlag o f base x = true) :
    AdjoinRoot (tailPoly b f) →+* AdjoinRoot (tailPoly b f) :=
  AdjoinRoot.lift ((AdjoinRoot.of (tailPoly b f)).comp σ) ((tailModel b hn f).read x)
    ((liftFlag_exact b hn f base σ hb x).mp hx)

theorem read_rayLift {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f : Fin n → A)
    (base : A → A) (σ : R →+* R) (hb : ∀ a, b.read (base a) = σ (b.read a))
    (x w : Fin n → A) (hx : liftFlag o f base x = true) :
    (tailModel b hn f).read (semi o f base x w) =
      rayLift b hn f base σ hb x hx ((tailModel b hn f).read w) := by
  rw [read_semi b hn f base σ hb]
  calc
    _ = rayLift b hn f base σ hb x hx (AdjoinRoot.mk (tailPoly b f) (readVector b w)) :=
      (AdjoinRoot.lift_mk ((liftFlag_exact b hn f base σ hb x).mp hx) (readVector b w)).symm
    _ = _ := congrArg (rayLift b hn f base σ hb x hx) (tailModel_read b hn f w).symm

/-- The base compatibility is built into semi, and the remaining
    commutation check is on the same literal ray generator. -/
def commuteFlag {A : Type*} (o : CoeffOps A) {n : Nat} (f : Fin n → A)
    (base : A → A) (d x : Fin n → A) : Bool :=
  (tailOps o f).eq (semi o f base x d) (evalAt o f d x)

theorem checked_commute {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f : Fin n → A)
    (base : A → A) (σ : R →+* R) (hb : ∀ a, b.read (base a) = σ (b.read a))
    (d x : Fin n → A) (hd : actionFlag o f d = true) (hx : liftFlag o f base x = true)
    (hc : commuteFlag o f base d x = true) :
    let δ := action b hn f d hd
    let ρ := rayLift b hn f base σ hb x hx
    ρ.comp δ = δ.comp ρ := by
  let δ := action b hn f d hd
  let ρ := rayLift b hn f base σ hb x hx
  let ofQ := AdjoinRoot.of (tailPoly b f)
  let y := AdjoinRoot.root (tailPoly b f)
  have hlo (a : R) : ρ (ofQ a) = ofQ (σ a) :=
    AdjoinRoot.lift_of ((liftFlag_exact b hn f base σ hb x).mp hx)
  have hdo (a : R) : δ (ofQ a) = ofQ a :=
    AdjoinRoot.lift_of ((actionFlag_exact b hn f d).mp hd)
  have hly : ρ y = (tailModel b hn f).read x :=
    AdjoinRoot.lift_root ((liftFlag_exact b hn f base σ hb x).mp hx)
  have hdy : δ y = (tailModel b hn f).read d :=
    AdjoinRoot.lift_root ((actionFlag_exact b hn f d).mp hd)
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro a
    change ρ (δ (ofQ a)) = δ (ρ (ofQ a))
    rw [hdo,hlo,hdo]
  · change ρ (δ y) = δ (ρ y)
    rw [hdy,hly,← read_rayLift b hn f base σ hb x d hx,← read_action b hn f d x hd]
    exact ((tailModel b hn f).eq_spec _ _).mp hc

/-- Cross-multiplied numerator; no ray inverse and no ratio supplied. -/
def crossNumerator {A : Type*} (o : CoeffOps A) {n : Nat} (f : Fin n → A)
    (base : A → A) (x u : Fin n → A) (r : Nat) : Fin n → A :=
  let O := tailOps o f
  O.mul (semi o f base x u) (powerOps O u (r-1))

def crossRead {A : Type*} (o : CoeffOps A) {n : Nat} (f : Fin (n+1) → A)
    (base : A → A) (d x u : Fin (n+1) → A) (r : Nat) : Option A :=
  if (actionFlag o f d && liftFlag o f base x && commuteFlag o f base d x) = true then
    constantAt o (crossNumerator o f base x u r)
  else none

theorem crossRead_exact {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (b : CoeffModel (R := R) o) (hB : Function.Injective b.read)
    {n : Nat} (f : Fin (n+1) → A) (base : A → A) (σ : R →+* R)
    (hb : ∀ a, b.read (base a) = σ (b.read a))
    (d x u : Fin (n+1) → A) (r : Nat) (v : A) :
    crossRead o f base d x u r = some v ↔
      ∃ (_hd : actionFlag o f d = true) (hx : liftFlag o f base x = true),
        commuteFlag o f base d x = true ∧
        let M := tailModel b n.succ_pos f
        rayLift b n.succ_pos f base σ hb x hx (M.read u) * (M.read u)^(r-1) =
          AdjoinRoot.of (tailPoly b f) (b.read v) := by
  let M := tailModel b n.succ_pos f
  unfold crossRead
  by_cases hc : (actionFlag o f d && liftFlag o f base x && commuteFlag o f base d x) = true
  · rw [ite_eq_left hc]
    obtain ⟨h0,hc0⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨hd,hx⟩ := Bool.and_eq_true_iff.mp h0
    rw [constantAt_exact b hB,← (tailModel_injective b n.succ_pos f hB).eq_iff,
      tailModel_constant b n.succ_pos f]
    change M.read ((tailOps o f).mul (semi o f base x u)
      (powerOps (tailOps o f) u (r-1))) = _ ↔ _
    rw [M.mul_spec,powerOps_read M,read_rayLift b n.succ_pos f base σ hb x u hx]
    exact ⟨fun h => ⟨hd,hx,hc0,h⟩,fun ⟨_,_,_,h⟩ => h⟩
  · rw [ite_eq_right hc]
    constructor
    · intro h
      cases h
    · rintro ⟨hd,hx,hc0,_⟩
      exact (hc (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hd,hx⟩,hc0⟩)).elim

/-- Why the checked cross numerator descends on a genuine regular ray. -/
theorem cross_fixed {S : Type*} [CommRing S] (δ ρ : S →+* S) (lam u : S) (r : Nat)
    (hr : 0 < r) (hComm : ρ.comp δ = δ.comp ρ) (hlam : ρ lam = lam)
    (hl : lam^r = 1) (hu : δ u = lam*u) :
    δ (ρ u * u^(r-1)) = ρ u * u^(r-1) := by
  have hc : δ (ρ u) = ρ (δ u) := (congrArg (fun f : S →+* S => f u) hComm).symm
  rw [map_mul,hc,map_pow,hu,map_mul,hlam,mul_pow]
  calc
    _ = (lam * lam^(r-1)) * (ρ u * u^(r-1)) := by ac_rfl
    _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ r),hl,one_mul]

theorem crossRead_of_frame {A R I L : Type*} [CommRing R] [Nontrivial R] [Field L]
    {o : CoeffOps A} (b : CoeffModel (R := R) o) (hB : Function.Injective b.read)
    {n : Nat} (f : Fin (n+1) → A) (base : A → A) (σ : R →+* R)
    (hb : ∀ a, b.read (base a) = σ (b.read a))
    (d x u : Fin (n+1) → A) (r : Nat) (hr : 0 < r)
    (hd : actionFlag o f d = true) (hx : liftFlag o f base x = true)
    (hc : commuteFlag o f base d x = true)
    (F : RegularFrame (I := I) (L := L) b n.succ_pos f d)
    (lam : AdjoinRoot (tailPoly b f))
    (hfix : rayLift b n.succ_pos f base σ hb x hx lam = lam)
    (hl : lam^r = 1)
    (he : action b n.succ_pos f d hd ((tailModel b n.succ_pos f).read u) =
      lam * (tailModel b n.succ_pos f).read u) :
    crossRead o f base d x u r = some ((crossNumerator o f base x u r) 0) := by
  let w := crossNumerator o f base x u r
  let M := tailModel b n.succ_pos f
  let δ := action b n.succ_pos f d hd
  let ρ := rayLift b n.succ_pos f base σ hb x hx
  have hRead : M.read w = ρ (M.read u) * (M.read u)^(r-1) := by
    change M.read ((tailOps o f).mul (semi o f base x u)
      (powerOps (tailOps o f) u (r-1))) = _
    rw [M.mul_spec,powerOps_read M,read_rayLift b n.succ_pos f base σ hb x u hx]
  have hfixed : δ (M.read w) = M.read w := by
    rw [hRead]
    exact cross_fixed δ ρ lam (M.read u) r hr
      (checked_commute b n.succ_pos f base σ hb d x hd hx hc) hfix hl he
  have hw := fixed_word_is_constant b n.succ_pos f F.base F.roots F.rootSpec hB
    F.faithful F.distinct δ (F.orbit hd) w hfixed
  have hh : (actionFlag o f d && liftFlag o f base x && commuteFlag o f base d x) = true :=
    Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hd,hx⟩,hc⟩
  rw [crossRead,ite_eq_left hh]
  exact (constantAt_exact b hB w (w 0)).mpr hw

/-- Every retained ray is still identified by its own supplied denominator
    and local action. The common lift supplies only its represented X image. -/
structure LiftRay (p d h : Nat) where
  data : ConductorRayDenominator.DenominatorSeed p d h
  complement : Nat
  localExponent : Nat
  commonImage : Fin (data.degreePred+1) → Hilbert p d h

/-- Consume the actual returned projected ray and its b_i, rather than a
    proposed equivalent unit or scalar. The arity cast does not change any word. -/
def fromRay {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (base : Hilbert p P.degree (h+1) → Hilbert p P.degree (h+1))
    (s : LiftRay p P.degree (h+1)) :
    Option (Hilbert p P.degree (h+1) × Hilbert p P.degree (h+1)) :=
  (ConductorRayDenominator.produceProjected P t r s.complement s.localExponent s.data).bind fun q =>
    if hsize : q.1.degreePred = s.data.degreePred then
      let d := fun j : Fin (q.1.degreePred+1) => s.data.image ⟨j.val, by simpa [hsize] using j.isLt⟩
      let x := fun j : Fin (q.1.degreePred+1) => s.commonImage ⟨j.val, by simpa [hsize] using j.isLt⟩
      (crossRead (hilbertOps P t) q.1.tail base d x q.1.unit r).map fun a => (a,q.2)
    else none

theorem fromRay_exact_of_projected {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r : Nat) (base : Hilbert p P.degree (h+1) → Hilbert p P.degree (h+1))
    (s : LiftRay p P.degree (h+1)) (R : RayInput p P.degree (h+1))
    (a b : Hilbert p P.degree (h+1))
    (hR : ConductorRayDenominator.produceProjected P t r s.complement s.localExponent s.data =
      some (R,b)) (hs : R.degreePred = s.data.degreePred)
    (ha : crossRead (hilbertOps P t) R.tail base
      (fun j => s.data.image ⟨j.val, by simpa [hs] using j.isLt⟩)
      (fun j => s.commonImage ⟨j.val, by simpa [hs] using j.isLt⟩) R.unit r = some a) :
    fromRay P t r base s = some (a,b) := by
  rw [fromRay,hR,Option.bind_some,dite_eq_left hs]
  dsimp only
  rw [ha,Option.map_some]

def products {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (base : Hilbert p P.degree (h+1) → Hilbert p P.degree (h+1)) :
    List (LiftRay p P.degree (h+1)) →
      Option (Hilbert p P.degree (h+1) × Hilbert p P.degree (h+1))
  | [] => some ((hilbertOps P t).one,(hilbertOps P t).one)
  | s::ss => (fromRay P t r base s).bind fun head =>
      (products P t r base ss).map fun tail =>
        ((hilbertOps P t).mul head.1 tail.1,(hilbertOps P t).mul head.2 tail.2)

/-- The equation is multiplied through by the actual common unit denominator. -/
def residual {A : Type*} (o : CoeffOps A) (base : A → A) (a b z v : A) : A :=
  o.sub (o.mul a (base v)) (o.mul (o.mul z b) v)

theorem residual_read {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (base : A → A) (σ : R →+* R)
    (hb : ∀ v, m.read (base v) = σ (m.read v)) (a b z v : A) :
    m.read (residual o base a b z v) =
      m.read a * σ (m.read v) - m.read z * m.read b * m.read v := by
  rw [residual,m.sub_spec,m.mul_spec,m.mul_spec,m.mul_spec,hb]

structure Row (p d h : Nat) where
  numerator : Hilbert p d h
  denominator : Hilbert p d h
  columns : Fin h → Hilbert p d h

def emit {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (base : Hilbert p P.degree (h+1) → Hilbert p P.degree (h+1))
    (a b z : Hilbert p P.degree (h+1)) : Row p P.degree (h+1) :=
  ⟨a,b,fun j => residual (hilbertOps P t) base a b z
    (fun i => if i=j then (cycloOps P).one else (cycloOps P).zero)⟩

/-- No v is passed in. Emit each column of the equation on its original
    monic basis word after computing all actual numerator/denominator factors. -/
def run {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r xj : Nat) (jImage : Hilbert p P.degree (h+1)) (rays : List (LiftRay p P.degree (h+1))) :
    Option (Row p P.degree (h+1)) :=
  if (decide (xj < r) && actionFlag (cycloOps P) (hilbertTail P t) jImage) = true then
    let base := evalAt (cycloOps P) (hilbertTail P t) jImage
    let z := constantVec (cycloOps P) (h+1) (fun j => P.mark[j.val])
    (products P t r base rays).map fun q => emit P t base q.1 q.2
      (powerOps (hilbertOps P t) z xj)
  else none

theorem run_exact {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r xj : Nat) (jImage : Hilbert p P.degree (h+1)) (rays : List (LiftRay p P.degree (h+1)))
    (R : Row p P.degree (h+1)) :
    run P t r xj jImage rays = some R ↔
      xj < r ∧ actionFlag (cycloOps P) (hilbertTail P t) jImage = true ∧
      ∃ q, products P t r (evalAt (cycloOps P) (hilbertTail P t) jImage) rays = some q ∧
        R = emit P t (evalAt (cycloOps P) (hilbertTail P t) jImage) q.1 q.2
          (powerOps (hilbertOps P t) (constantVec (cycloOps P) (h+1)
            (fun j => P.mark[j.val])) xj) := by
  unfold run
  by_cases hc : (decide (xj < r) && actionFlag (cycloOps P) (hilbertTail P t) jImage) = true
  · rw [ite_eq_left hc]
    obtain ⟨hx,hj⟩ := Bool.and_eq_true_iff.mp hc
    simp [of_decide_eq_true hx,hj,eq_comm]
  · rw [ite_eq_right hc]
    constructor
    · intro h
      cases h
    · rintro ⟨hx,hj,_⟩
      exact (hc (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hx,hj⟩)).elim

end PrimeFieldFactorization.ConductorRayCrossRow
