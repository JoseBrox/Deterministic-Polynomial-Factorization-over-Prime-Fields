import FactorizationAlgebra.ConductorRayCrossRow

namespace PrimeFieldFactorization.ConductorRayNormalizedLift

open ExactMonic CyclotomicReferenceInput ConductorRayComplement ConductorPrimaryProduct
open ConductorRayCrossRow Polynomial

/-- Literal normalized target coefficients and proposed inverse words.
    No CM geometry or isogeny is inferred from this data. -/
structure Target (A : Type*) where
  a : A
  b : A
  discInv : A
  scaleInv : A

def disc {A : Type*} (o : CoeffOps A) (c : Nat → A) (s : Target A) : A :=
  o.add (o.mul (c 4) (powerOps o s.a 3)) (o.mul (c 27) (powerOps o s.b 2))

def targetJ {A : Type*} (o : CoeffOps A) (c : Nat → A) (s : Target A) : A :=
  o.mul (c 1728) (o.mul (o.mul (c 4) (powerOps o s.a 3)) s.discInv)

def canonA {A : Type*} (o : CoeffOps A) (c : Nat → A) (j : A) : A :=
  o.sub o.zero (o.mul (c 3) (o.mul j (o.sub j (c 1728))))

def canonB {A : Type*} (o : CoeffOps A) (c : Nat → A) (j : A) : A :=
  o.sub o.zero (o.mul (c 2) (o.mul j (powerOps o (o.sub j (c 1728)) 2)))

def declaredScale {A : Type*} (o : CoeffOps A) (c : Nat → A) (s : Target A) : A :=
  o.mul (o.mul (canonB o c (targetJ o c s)) s.a) s.scaleInv

def normalizeFlag {A : Type*} (o : CoeffOps A) (c : Nat → A) (s : Target A) : Bool :=
  let j := targetJ o c s
  let z := declaredScale o c s
  o.eq (o.mul (disc o c s) s.discInv) o.one &&
  o.eq (o.mul (o.mul (canonA o c j) s.b) s.scaleInv) o.one &&
  o.eq (o.mul (powerOps o z 2) s.a) (canonA o c j) &&
  o.eq (o.mul (powerOps o z 3) s.b) (canonB o c j)

def normalized {A : Type*} (o : CoeffOps A) (c : Nat → A) (s : Target A) : Option (A × A) :=
  if normalizeFlag o c s then some (targetJ o c s,declaredScale o c s) else none

theorem normalized_exact {A : Type*} (o : CoeffOps A) (c : Nat → A) (s : Target A) (j z : A) :
    normalized o c s = some (j,z) ↔
      normalizeFlag o c s = true ∧ j = targetJ o c s ∧ z = declaredScale o c s := by
  by_cases h : normalizeFlag o c s = true <;> simp [normalized,h,eq_comm]

/-- The scale really is the normalized-model ratio in unit
    coordinates, and both prescribed changes of coefficients hold. -/
theorem normalized_read {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (c : Nat → A) (hc : ∀ n, m.read (c n) = n)
    (s : Target A) (j z : A) (h : normalized o c s = some (j,z)) :
    let a := m.read s.a
    let b := m.read s.b
    let j' := m.read j
    let κ := m.read z
    let ac := -3*j'*(j'-1728)
    let bc := -2*j'*(j'-1728)^2
    (4*a^3+27*b^2)*m.read s.discInv = 1 ∧
    j' = 1728*(4*a^3)*m.read s.discInv ∧
    (ac*b)*m.read s.scaleInv = 1 ∧ κ = (bc*a)*m.read s.scaleInv ∧
    κ^2*a = ac ∧ κ^3*b = bc := by
  obtain ⟨hf,rfl,rfl⟩ := (normalized_exact o c s j z).mp h
  have hj : m.read (targetJ o c s) = 1728*(4*m.read s.a^3)*m.read s.discInv := by
    rw [targetJ,m.mul_spec,m.mul_spec,m.mul_spec,powerOps_read m,hc,hc]
    ring
  have ha (j : A) : m.read (canonA o c j) = -3*(m.read j)*(m.read j-1728) := by
    rw [canonA,m.sub_spec,m.zero_spec,m.mul_spec,m.mul_spec,m.sub_spec,hc,hc]
    ring
  have hb (j : A) : m.read (canonB o c j) = -2*(m.read j)*(m.read j-1728)^2 := by
    rw [canonB,m.sub_spec,m.zero_spec,m.mul_spec,m.mul_spec,powerOps_read m,m.sub_spec,hc,hc]
    ring
  have hz : m.read (declaredScale o c s) =
      ((-2)*(m.read (targetJ o c s))*(m.read (targetJ o c s)-1728)^2*m.read s.a)*m.read s.scaleInv := by
    rw [declaredScale,m.mul_spec,m.mul_spec,hb]
  obtain ⟨h0,hb3⟩ := Bool.and_eq_true_iff.mp hf
  obtain ⟨h0,ha2⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨hd,hden⟩ := Bool.and_eq_true_iff.mp h0
  have hD := (m.eq_spec _ _).mp hd
  have hDen := (m.eq_spec _ _).mp hden
  have hA := (m.eq_spec _ _).mp ha2
  have hB := (m.eq_spec _ _).mp hb3
  rw [disc,m.mul_spec,m.add_spec,m.mul_spec,m.mul_spec,powerOps_read m,powerOps_read m,hc,hc,m.one_spec] at hD
  rw [m.mul_spec,m.mul_spec,ha,m.one_spec] at hDen
  rw [m.mul_spec,powerOps_read m,ha] at hA
  rw [m.mul_spec,powerOps_read m,hb] at hB
  exact ⟨hD,hj,hDen,hz,hA,hB⟩

/-- Literal X in a degree at least two monic basis. Degree one is
    explicitly outside this compiler's accepted scope. -/
def literalX {A : Type*} (o : CoeffOps A) (n : Nat) : Fin (n+1) → A :=
  fun i => if i.val = 1 then o.one else o.zero

theorem read_literalX {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f : Fin (n+1) → A) :
    (tailModel m n.succ_pos f).read (literalX o n) = AdjoinRoot.root (tailPoly m f) := by
  rw [tailModel_read,← AdjoinRoot.mk_X]
  congr 1
  ext j
  rw [coeff_readVector,coeff_X]
  by_cases hj : j < n+1
  · by_cases he : j = 1
    · simp [literalX,he,m.one_spec,Nat.ne_of_gt hn]
    · simp [hj,literalX,he,m.zero_spec]
  · have hne : j ≠ 1 := by omega
    simp [hj,hne]

/-- Evaluate the supplied full coefficient list, not a separately
    proposed reduced word. Coefficients are in increasing degree. -/
def evalList {A : Type*} (o : CoeffOps A) {n : Nat} (f : Fin (n+1) → A) :
    List A → Fin (n+1) → A
  | [] => (tailOps o f).zero
  | w::ws => (tailOps o f).add (constantVec o (n+1) w)
      ((tailOps o f).mul (literalX o n) (evalList o f ws))

noncomputable def listPoly {A R : Type*} [CommRing R] {o : CoeffOps A} (m : CoeffModel (R := R) o) :
    List A → R[X]
  | [] => 0
  | w::ws => Polynomial.C (m.read w) + X*listPoly m ws

theorem read_evalList {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {n : Nat} (hn : 0 < n) (f : Fin (n+1) → A) (ws : List A) :
    (tailModel m n.succ_pos f).read (evalList o f ws) =
      (listPoly m ws).eval₂ (AdjoinRoot.of (tailPoly m f)) (AdjoinRoot.root (tailPoly m f)) := by
  let M := tailModel m n.succ_pos f
  induction ws with
  | nil => exact M.zero_spec
  | cons w ws ih =>
    change M.read ((tailOps o f).add (constantVec o (n+1) w)
      ((tailOps o f).mul (literalX o n) (evalList o f ws))) = _
    rw [M.add_spec,M.mul_spec,tailModel_constant m n.succ_pos f,read_literalX m hn f,ih,listPoly,
      eval₂_add,eval₂_mul,eval₂_C,eval₂_X]

def scaledImage {A : Type*} (o : CoeffOps A) {n : Nat} (f : Fin (n+1) → A)
    (scale : A) (N : List A) (Di : Fin (n+1) → A) : Fin (n+1) → A :=
  (tailOps o f).mul (constantVec o (n+1) scale) ((tailOps o f).mul (evalList o f N) Di)

def mapDenFlag {A : Type*} (o : CoeffOps A) {n : Nat} (f : Fin (n+1) → A)
    (D : List A) (Di : Fin (n+1) → A) : Bool :=
  (tailOps o f).eq ((tailOps o f).mul (evalList o f D) Di) (tailOps o f).one

def checkedImage {A : Type*} (o : CoeffOps A) {n : Nat} (f : Fin (n+1) → A)
    (base : A → A) (d : Fin (n+1) → A) (scale : A) (N D : List A)
    (Di : Fin (n+1) → A) : Option (Fin (n+1) → A) :=
  let x := scaledImage o f scale N Di
  if (decide (0 < n) && mapDenFlag o f D Di && actionFlag o f d &&
      liftFlag o f base x && commuteFlag o f base d x) then some x else none

theorem checkedImage_exact {A : Type*} (o : CoeffOps A) {n : Nat} (f : Fin (n+1) → A)
    (base : A → A) (d : Fin (n+1) → A) (scale : A) (N D : List A)
    (Di x : Fin (n+1) → A) :
    checkedImage o f base d scale N D Di = some x ↔ 0 < n ∧
      mapDenFlag o f D Di = true ∧ actionFlag o f d = true ∧ liftFlag o f base x = true ∧
      commuteFlag o f base d x = true ∧ x = scaledImage o f scale N Di := by
  unfold checkedImage
  dsimp only
  split
  · rename_i h
    obtain ⟨h,hc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h,hl⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h,hd⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hn,hD⟩ := Bool.and_eq_true_iff.mp h
    aesop
  · rename_i h
    refine ⟨by simp,?_⟩
    rintro ⟨hn,hD,hd,hl,hc,rfl⟩
    exact (h (by simp [hn,hD,hd,hl,hc])).elim

/-- The accepted X image and inverse describe the literal rational map
    in the actual monic quotient. They also give the accepted two
    substitution actions and their commutation there. -/
theorem checkedImage_read {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {n : Nat} (f : Fin (n+1) → A)
    (base : A → A) (σ : R →+* R) (hb : ∀ w, m.read (base w) = σ (m.read w))
    (d : Fin (n+1) → A) (scale : A) (N D : List A) (Di x : Fin (n+1) → A)
    (h : checkedImage o f base d scale N D Di = some x) :
    let M := tailModel m n.succ_pos f
    let Q := tailPoly m f
    let Y := AdjoinRoot.root Q
    (listPoly m D).eval₂ (AdjoinRoot.of Q) Y * M.read Di = 1 ∧
    M.read x = AdjoinRoot.of Q (m.read scale) *
      ((listPoly m N).eval₂ (AdjoinRoot.of Q) Y * M.read Di) ∧
    ∃ (hd : actionFlag o f d = true) (hx : liftFlag o f base x = true),
      (rayLift m n.succ_pos f base σ hb x hx).comp (action m n.succ_pos f d hd) =
      (action m n.succ_pos f d hd).comp (rayLift m n.succ_pos f base σ hb x hx) := by
  let M := tailModel m n.succ_pos f
  obtain ⟨hn,hD,hd,hx,hC,hxw⟩ := (checkedImage_exact o f base d scale N D Di x).mp h
  have hD' := (M.eq_spec _ _).mp hD
  rw [M.mul_spec,M.one_spec,read_evalList m hn f] at hD'
  refine ⟨hD',?_,hd,hx,checked_commute m n.succ_pos f base σ hb d x hd hx hC⟩
  change M.read x = _
  rw [hxw,scaledImage,M.mul_spec,M.mul_spec,tailModel_constant m n.succ_pos f,read_evalList m hn f]

def primeConstant {p h : Nat} (P : Packet p) (j : Nat) : Hilbert p P.degree (h+1) :=
  constantVec (cycloOps P) (h+1) (constantVec (baseOps (ZMod p)) P.degree (j : ZMod p))

theorem primeConstant_read {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (j : Nat) :
    (hilbertModel P H t).read (primeConstant P j) = j := by
  let _ : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
  let c := cycloModel P H
  let w := constantVec (baseOps (ZMod p)) P.degree (j : ZMod p)
  have hc : c.read w = AdjoinRoot.of P.modulus (j : ZMod p) :=
    sizedModel_constant (baseModel (ZMod p)) P.modulus (monicPoly_monic P.tail) P.degree
      (monicPoly_degree P.tail) H.positive _ (fun i => (monicPoly_coeff P.tail i).symm) (j : ZMod p)
  change (tailModel c (Nat.succ_pos h) (hilbertTail P t)).read
    (constantVec (cycloOps P) (h+1) w) = _
  rw [tailModel_constant c (Nat.succ_pos h) (hilbertTail P t),hc,map_natCast,map_natCast]
  rfl

structure MapInput (p d h : Nat) where
  ray : ConductorRayDenominator.DenominatorSeed p d h
  complement : Nat
  localExponent : Nat
  numerator : List (Hilbert p d h)
  denominator : List (Hilbert p d h)
  inverse : Fin (ray.degreePred+1) → Hilbert p d h

structure Receipt (p d h : Nat) where
  ray : RayInput p d h
  jImage : Hilbert p d h
  scale : Hilbert p d h
  xImage : Fin (ray.degreePred+1) → Hilbert p d h
  cross : Hilbert p d h
  projected : Hilbert p d h

/-- Use the checked computed base image on the exact returned ray.
    No calls to isogeny discovery, and neither image word is supplied. -/
def prepare {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (M : MapInput p P.degree (h+1))
    (j z : Hilbert p P.degree (h+1)) (R : RayInput p P.degree (h+1))
    (b : Hilbert p P.degree (h+1)) : Option (Receipt p P.degree (h+1)) :=
  if actionFlag (cycloOps P) (hilbertTail P t) j then
    if hs : R.degreePred = M.ray.degreePred then
      let i := fun k : Fin (R.degreePred+1) => (⟨k.val, by simpa [hs] using k.isLt⟩ : Fin (M.ray.degreePred+1))
      let base := evalAt (cycloOps P) (hilbertTail P t) j
      let d := fun k => M.ray.image (i k)
      let I := fun k => M.inverse (i k)
      (checkedImage (hilbertOps P t) R.tail base d z M.numerator M.denominator I).bind fun x =>
        (crossRead (hilbertOps P t) R.tail base d x R.unit r).map fun a => ⟨R,j,z,x,a,b⟩
    else none
  else none

def run {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (s : Target (Hilbert p P.degree (h+1))) (M : MapInput p P.degree (h+1)) :
    Option (Receipt p P.degree (h+1)) :=
  (normalized (hilbertOps P t) (primeConstant P) s).bind fun n =>
    (ConductorRayDenominator.produceProjected P t r M.complement M.localExponent M.ray).bind fun q =>
      prepare P t r M n.1 n.2 q.1 q.2

theorem run_exact {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (s : Target (Hilbert p P.degree (h+1))) (M : MapInput p P.degree (h+1))
    (out : Receipt p P.degree (h+1)) :
    run P t r s M = some out ↔
      ∃ (n : Hilbert p P.degree (h+1) × Hilbert p P.degree (h+1))
        (q : RayInput p P.degree (h+1) × Hilbert p P.degree (h+1)),
        normalized (hilbertOps P t) (primeConstant P) s = some n ∧
        ConductorRayDenominator.produceProjected P t r M.complement M.localExponent M.ray = some q ∧
        prepare P t r M n.1 n.2 q.1 q.2 = some out := by
  simp only [run,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨n,hn,q,hq,h⟩
    exact ⟨n,q,hn,hq,h⟩
  · rintro ⟨n,q,hn,hq,h⟩
    exact ⟨n,hn,q,hq,h⟩

theorem prepare_exact {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (M : MapInput p P.degree (h+1))
    (j z : Hilbert p P.degree (h+1)) (R : RayInput p P.degree (h+1))
    (b : Hilbert p P.degree (h+1)) (out : Receipt p P.degree (h+1)) :
    prepare P t r M j z R b = some out ↔
    actionFlag (cycloOps P) (hilbertTail P t) j = true ∧
    ∃ (hs : R.degreePred = M.ray.degreePred)
      (x : Fin (R.degreePred+1) → Hilbert p P.degree (h+1)) (a : Hilbert p P.degree (h+1)),
      let i := fun k : Fin (R.degreePred+1) => (⟨k.val, by simpa [hs] using k.isLt⟩ : Fin (M.ray.degreePred+1))
      let base := evalAt (cycloOps P) (hilbertTail P t) j
      let d := fun k => M.ray.image (i k)
      let I := fun k => M.inverse (i k)
      checkedImage (hilbertOps P t) R.tail base d z M.numerator M.denominator I = some x ∧
      crossRead (hilbertOps P t) R.tail base d x R.unit r = some a ∧
      out = ⟨R,j,z,x,a,b⟩ := by
  unfold prepare
  by_cases hj : actionFlag (cycloOps P) (hilbertTail P t) j = true
  · rw [ite_eq_left hj]
    by_cases hs : R.degreePred = M.ray.degreePred
    · rw [dite_eq_left hs]
      constructor
      · intro h
        obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨a,ha,ho⟩ := Option.map_eq_some_iff.mp h
        exact ⟨hj,hs,x,a,hx,ha,ho.symm⟩
      · rintro ⟨_,_,x,a,hx,ha,ho⟩
        exact Option.bind_eq_some_iff.mpr ⟨x,hx,Option.map_eq_some_iff.mpr ⟨a,ha,ho.symm⟩⟩
    · simp [hj,hs]
  · simp [hj]

/-- Every saved field of the accepted receipt is tied to the same
    normalization result and the exact projected source, not a second map. -/
theorem run_retains {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (s : Target (Hilbert p P.degree (h+1))) (M : MapInput p P.degree (h+1))
    (out : Receipt p P.degree (h+1)) (h : run P t r s M = some out) :
    normalized (hilbertOps P t) (primeConstant P) s = some (out.jImage,out.scale) ∧
    ConductorRayDenominator.produceProjected P t r M.complement M.localExponent M.ray =
      some (out.ray,out.projected) ∧
    actionFlag (cycloOps P) (hilbertTail P t) out.jImage = true ∧
    ∃ (hs : out.ray.degreePred = M.ray.degreePred),
      let i := fun k : Fin (out.ray.degreePred+1) =>
        (⟨k.val, by simpa [hs] using k.isLt⟩ : Fin (M.ray.degreePred+1))
      let base := evalAt (cycloOps P) (hilbertTail P t) out.jImage
      let d := fun k => M.ray.image (i k)
      let I := fun k => M.inverse (i k)
      checkedImage (hilbertOps P t) out.ray.tail base d out.scale M.numerator M.denominator I =
        some out.xImage ∧
      crossRead (hilbertOps P t) out.ray.tail base d out.xImage out.ray.unit r = some out.cross := by
  obtain ⟨⟨j,z⟩,⟨R,b⟩,hn,hp,hprep⟩ := (run_exact P t r s M out).mp h
  obtain ⟨hJ,hs,x,a,hx,ha,rfl⟩ := (prepare_exact P t r M j z R b out).mp hprep
  exact ⟨hn,hp,hJ,hs,hx,ha⟩

end PrimeFieldFactorization.ConductorRayNormalizedLift
