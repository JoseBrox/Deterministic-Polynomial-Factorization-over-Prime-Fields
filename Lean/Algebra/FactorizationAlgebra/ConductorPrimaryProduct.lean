import FactorizationAlgebra.ConductorPrimaryFinish
import FactorizationAlgebra.NestedMonicRuntime

namespace PrimeFieldFactorization.ConductorPrimaryProduct
open Polynomial ExactMonic CyclotomicReferenceInput ConductorPrimaryFinish

abbrev Base (p d : Nat) := Fin d → ZMod p
abbrev Hilbert (p d h : Nat) := Fin h → Base p d

/-- Literal coefficients of a monic polynomial from its bounded tail. -/
def monicCoeffs {A : Type*} (o : CoeffOps A) (d : Nat) (t : Fin d → A) (i : Nat) : A :=
  if i=d then o.one else cut o t i

noncomputable def tailPoly {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : Nat} (t : Fin d → A) : R[X] :=
  X^d+readVector m t

theorem tailPoly_monic {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : Nat} (t : Fin d → A) : (tailPoly m t).Monic :=
  monic_X_pow_add (ExactMonic.poly_degree_lt d _)

theorem tailPoly_degree {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : Nat} (t : Fin d → A) : (tailPoly m t).natDegree=d := by
  unfold tailPoly
  rw [natDegree_add_eq_left_of_degree_lt,natDegree_X_pow]
  simpa only [degree_X_pow,readVector] using ExactMonic.poly_degree_lt d (m.read ∘ cut o t)

theorem tailPoly_coeff {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : Nat} (t : Fin d → A) (i : Nat) :
    m.read (monicCoeffs o d t i) = (tailPoly m t).coeff i := by
  rw [tailPoly,coeff_add,coeff_X_pow,coeff_readVector]
  by_cases h : i=d
  · subst i; simp [monicCoeffs,m.one_spec]
  · by_cases hi : i < d <;> simp [monicCoeffs,h,cut,hi,m.zero_spec]

noncomputable def sizedModel {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (Q : R[X]) (hQ : Q.Monic) (d : Nat) (hd : Q.natDegree=d)
    (hp : 0 < d) (f : Nat → A) (hf : ∀ i, m.read (f i) = Q.coeff i) :
    CoeffModel (R := AdjoinRoot Q) (quotientOps o d f) := by
  subst d
  exact quotientModel m Q hQ hp f hf

theorem sizedModel_read {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (Q : R[X]) (hQ : Q.Monic) (d : Nat) (hd : Q.natDegree=d)
    (hp : 0 < d) (f : Nat → A) (hf : ∀ i, m.read (f i) = Q.coeff i) (x : Fin d → A) :
    (sizedModel m Q hQ d hd hp f hf).read x = AdjoinRoot.mk Q (readVector m x) := by
  subst d
  rfl

theorem sizedModel_injective {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (hm : Function.Injective m.read)
    (Q : R[X]) (hQ : Q.Monic) (d : Nat) (hd : Q.natDegree=d)
    (hp : 0 < d) (f : Nat → A) (hf : ∀ i, m.read (f i) = Q.coeff i) :
    Function.Injective (sizedModel m Q hQ d hd hp f hf).read := by
  subst d
  exact quotient_read_injective m hm Q hQ hp f hf

theorem sizedModel_constant {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (Q : R[X]) (hQ : Q.Monic) (d : Nat) (hd : Q.natDegree=d)
    (hp : 0 < d) (f : Nat → A) (hf : ∀ i, m.read (f i) = Q.coeff i) (c : A) :
    (sizedModel m Q hQ d hd hp f hf).read (constantVec o d c) = AdjoinRoot.of Q (m.read c) := by
  subst d
  exact quotient_read_constant m Q hQ hp f hf c

/-- Materialize each bounded row once so later coefficient reads do not
recompute a previously evaluated chain of inner reductions. -/
@[noinline]
def materialize {A : Type*} {n : Nat} (f : Fin n → A) : Fin n → A :=
  let v : Vector A n := Vector.ofFn f
  v.get

theorem materialize_eq {A : Type*} {n : Nat} (f : Fin n → A) : materialize f = f := by
  funext i
  change (Vector.ofFn f)[i.val]'i.isLt = f i
  exact Vector.getElem_ofFn i.isLt

def packedOps {A : Type*} {d : Nat} (o : CoeffOps (Fin d → A)) : CoeffOps (Fin d → A) :=
  { o with
    add := fun a b => materialize (o.add a b)
    sub := fun a b => materialize (o.sub a b)
    mul := fun a b => materialize (o.mul a b) }

def packedModel {A R : Type*} [CommRing R] {d : Nat} {o : CoeffOps (Fin d → A)}
    (m : CoeffModel (R := R) o) : CoeffModel (R := R) (packedOps o) where
  read := m.read
  zero_spec := m.zero_spec
  one_spec := m.one_spec
  add_spec := by intro a b; simpa only [packedOps,materialize_eq] using m.add_spec a b
  sub_spec := by intro a b; simpa only [packedOps,materialize_eq] using m.sub_spec a b
  mul_spec := by intro a b; simpa only [packedOps,materialize_eq] using m.mul_spec a b
  eq_spec := m.eq_spec

def tailOps {A : Type*} (o : CoeffOps A) {d : Nat} (t : Fin d → A) :
    CoeffOps (Fin d → A) := packedOps (quotientOps o d (monicCoeffs o d t))

noncomputable def tailModel {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : Nat} (hp : 0 < d) (t : Fin d → A) :
    CoeffModel (R := AdjoinRoot (tailPoly m t)) (tailOps o t) :=
  packedModel (sizedModel m (tailPoly m t) (tailPoly_monic m t) d (tailPoly_degree m t) hp _ (tailPoly_coeff m t))

theorem tailModel_read {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : Nat} (hp : 0 < d) (t : Fin d → A) (x : Fin d → A) :
    (tailModel m hp t).read x = AdjoinRoot.mk (tailPoly m t) (readVector m x) :=
  sizedModel_read m _ _ _ _ hp _ _ x

theorem tailModel_injective {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : Nat} (hp : 0 < d) (t : Fin d → A)
    (hm : Function.Injective m.read) : Function.Injective (tailModel m hp t).read :=
  sizedModel_injective m hm _ _ _ _ hp _ _

theorem tailModel_constant {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : Nat} (hp : 0 < d) (t : Fin d → A) (c : A) :
    (tailModel m hp t).read (constantVec o d c) = AdjoinRoot.of (tailPoly m t) (m.read c) :=
  sizedModel_constant m _ _ _ _ hp _ _ c

def cycloOps {p : Nat} (P : Packet p) : CoeffOps (Base p P.degree) :=
  packedOps (quotientOps (baseOps (ZMod p)) P.degree (monicRead P.tail))

noncomputable def cycloModel {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P) :
    CoeffModel (R := AdjoinRoot P.modulus) (cycloOps P) :=
  packedModel (sizedModel (baseModel (ZMod p)) P.modulus (monicPoly_monic P.tail) P.degree
    (monicPoly_degree P.tail) H.positive _ (fun i => (monicPoly_coeff P.tail i).symm))

theorem cycloModel_injective {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P) :
    Function.Injective (cycloModel P H).read :=
  sizedModel_injective _ Function.injective_id _ _ _ _ H.positive _ _

theorem cycloModel_word {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (x : Base p P.degree) : (cycloModel P H).read x = P.value (Vector.ofFn x) := by
  have hR : (cycloModel P H).read x = AdjoinRoot.mk P.modulus (readVector (baseModel (ZMod p)) x) :=
    sizedModel_read (baseModel (ZMod p)) P.modulus (monicPoly_monic P.tail) P.degree
      (monicPoly_degree P.tail) H.positive _ (fun i => (monicPoly_coeff P.tail i).symm) x
  rw [hR,Packet.value]
  congr 1
  ext i
  rw [coeff_readVector,ExactMonic.coeff_poly]
  by_cases hi : i < P.degree <;> simp [hi,NativeFrobenius.read,baseModel]

/-- The Hilbert polynomial is supplied by its actual residue over Fp;
the coefficient lift writes only a constant row of the same cyclotomic word. -/
def hilbertTail {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) :
    Hilbert p P.degree (h+1) :=
  fun i => constantVec (baseOps (ZMod p)) P.degree (t i)

def hilbertOps {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) :
    CoeffOps (Hilbert p P.degree (h+1)) := tailOps (cycloOps P) (hilbertTail P t)

noncomputable def hilbertPoly {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) : (AdjoinRoot P.modulus)[X] :=
  tailPoly (cycloModel P H) (hilbertTail P t)

private theorem cyclo_nontrivial {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P) :
    Nontrivial (AdjoinRoot P.modulus) := by
  let _ : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
  infer_instance

noncomputable def hilbertModel {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) : CoeffModel (R := AdjoinRoot (hilbertPoly P H t)) (hilbertOps P t) :=
  let _ : Nontrivial (AdjoinRoot P.modulus) := cyclo_nontrivial P H
  tailModel (cycloModel P H) (Nat.succ_pos h) (hilbertTail P t)

theorem hilbertModel_injective {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) : Function.Injective (hilbertModel P H t).read := by
  let _ : Nontrivial (AdjoinRoot P.modulus) := cyclo_nontrivial P H
  exact tailModel_injective _ (Nat.succ_pos h) _ (cycloModel_injective P H)

def toHilbertRows {p h : Nat} (P : Packet p) (x : Hilbert p P.degree (h+1)) : HilbertRows P h :=
  Vector.ofFn fun i => Vector.ofFn (x i)

theorem hilbertModel_rows {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (x : Hilbert p P.degree (h+1)) :
    (hilbertModel P H t).read x = hilbertValue P (hilbertPoly P H t) (toHilbertRows P x) := by
  let _ : Nontrivial (AdjoinRoot P.modulus) := cyclo_nontrivial P H
  unfold hilbertModel hilbertValue hilbertPoly
  rw [tailModel_read]
  congr 1
  ext i
  rw [coeff_readVector,ExactMonic.coeff_poly]
  by_cases hi : i < h+1
  · simp [hi,hilbertRead,toHilbertRows,cycloModel_word]
  · simp [hi]

/-- Both the actual monic horizontal torsion polynomial and the actual
represented candidate unit at that ray are retained. The array length
is the ray rank, not a purported base scalar. -/
structure RayInput (p d h : Nat) where
  degreePred : Nat
  tail : Fin (degreePred+1) → Hilbert p d h
  unit : Fin (degreePred+1) → Hilbert p d h

private theorem hilbert_nontrivial {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) : Nontrivial (AdjoinRoot (hilbertPoly P H t)) := by
  let _ : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
  have hm := tailPoly_monic (cycloModel P H) (hilbertTail P t)
  have hd := tailPoly_degree (cycloModel P H) (hilbertTail P t)
  apply AdjoinRoot.nontrivial
  change (tailPoly (cycloModel P H) (hilbertTail P t)).degree ≠ 0
  rw [degree_eq_natDegree hm.ne_zero,hd]
  exact_mod_cast (Nat.succ_ne_zero h)

noncomputable def rayPoly {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (R : RayInput p P.degree (h+1)) :
    (AdjoinRoot (hilbertPoly P H t))[X] := tailPoly (hilbertModel P H t) R.tail

noncomputable def rayModel {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (R : RayInput p P.degree (h+1)) :
    CoeffModel (R := AdjoinRoot (rayPoly P H t R)) (tailOps (hilbertOps P t) R.tail) :=
  let _ : Nontrivial (AdjoinRoot (hilbertPoly P H t)) := hilbert_nontrivial P H t
  tailModel (hilbertModel P H t) (Nat.succ_pos R.degreePred) R.tail

def powerOps {A : Type*} (o : CoeffOps A) (x : A) (n : Nat) : A :=
  binaryPowerWith o.one x o.mul n

theorem powerOps_read {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (x : A) (n : Nat) :
    m.read (powerOps o x n)=(m.read x)^n :=
  binaryPowerWith_image _ _ _ m.read m.one_spec m.mul_spec n

/-- Test the entire ray residue for descent, including all positive
torsion coordinates. No fibre selection or norm is used. -/
def constantAt {A : Type*} (o : CoeffOps A) {n : Nat} (x : Fin (n+1) → A) : Option A :=
  let c := x 0
  if (List.finRange (n+1)).all (fun i => o.eq (x i) (constantVec o (n+1) c i)) then some c else none

theorem constantAt_exact {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (hm : Function.Injective m.read)
    {n : Nat} (x : Fin (n+1) → A) (c : A) :
    constantAt o x=some c ↔ x=constantVec o (n+1) c := by
  have he (a b : A) : o.eq a b = true ↔ a=b := (m.eq_spec a b).trans hm.eq_iff
  have hcheck : ((List.finRange (n+1)).all
      (fun i => o.eq (x i) (constantVec o (n+1) (x 0) i))) = true ↔
      x=constantVec o (n+1) (x 0) := by
    simp [List.all_eq_true,List.mem_finRange,he,funext_iff]
  constructor
  · intro h
    change (if (List.finRange (n+1)).all
      (fun i => o.eq (x i) (constantVec o (n+1) (x 0) i)) then some (x 0) else none)=some c at h
    split at h
    · rename_i ht
      rw [← Option.some.inj h]
      exact hcheck.mp ht
    · cases h
  · rintro rfl
    simp [constantAt,constantVec,he]

/-- Compute b_i = u_i^r in the actual supplied ray presentation, then
project only if it is literally a scalar over the Hilbert quotient. -/
def projectRay {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (R : RayInput p P.degree (h+1)) : Option (Hilbert p P.degree (h+1)) :=
  constantAt (hilbertOps P t) (powerOps (tailOps (hilbertOps P t) R.tail) R.unit r)

theorem projectRay_exact {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (R : RayInput p P.degree (h+1)) (b : Hilbert p P.degree (h+1)) :
    projectRay P t r R=some b ↔ (rayModel P H t R).read R.unit ^ r =
      AdjoinRoot.of (rayPoly P H t R) ((hilbertModel P H t).read b) := by
  let _ : Nontrivial (AdjoinRoot (hilbertPoly P H t)) := hilbert_nontrivial P H t
  let m := hilbertModel P H t
  let mr := rayModel P H t R
  have hm := hilbertModel_injective P H t
  have hj : Function.Injective mr.read :=
    tailModel_injective m (Nat.succ_pos R.degreePred) R.tail hm
  have hc : mr.read (constantVec (hilbertOps P t) (R.degreePred+1) b) =
      AdjoinRoot.of (rayPoly P H t R) (m.read b) :=
    tailModel_constant m (Nat.succ_pos R.degreePred) R.tail b
  rw [projectRay,constantAt_exact m hm,← powerOps_read mr,← hc]
  exact hj.eq_iff.symm

def rayProduct {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat) :
    List (RayInput p P.degree (h+1)) → Option (Hilbert p P.degree (h+1))
  | [] => some (hilbertOps P t).one
  | R::rs => (projectRay P t r R).bind fun b =>
      (rayProduct P t r rs).map fun prod => (hilbertOps P t).mul b prod

theorem rayProduct_sound {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (rs : List (RayInput p P.degree (h+1)))
    (prod : Hilbert p P.degree (h+1)) (hp : rayProduct P t r rs=some prod) :
    ∃ bs : List (Hilbert p P.degree (h+1)),
      List.Forall₂ (fun R b => (rayModel P H t R).read R.unit ^ r =
        AdjoinRoot.of (rayPoly P H t R) ((hilbertModel P H t).read b)) rs bs ∧
        (hilbertModel P H t).read prod=(bs.map (hilbertModel P H t).read).prod := by
  induction rs generalizing prod with
  | nil =>
    have he := Option.some.inj hp
    subst prod
    exact ⟨[],.nil,(hilbertModel P H t).one_spec⟩
  | cons R rs ih =>
    rw [rayProduct] at hp
    obtain ⟨b,hb,hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨w,hw,he⟩ := Option.map_eq_some_iff.mp hp
    subst prod
    obtain ⟨bs,hs,hr⟩ := ih w hw
    exact ⟨b::bs,.cons ((projectRay_exact P H t R b).mp hb) hs,by
      simp only [(hilbertModel P H t).mul_spec,List.map_cons,List.prod_cons,hr]⟩

/-- The actual residue v^r∏ b_i. The maximal-order branch supplies
an empty ray list; the horizontal branch replays each own ray unit. -/
def assemble {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p) (r : Nat)
    (v : Hilbert p P.degree (h+1)) (rs : List (RayInput p P.degree (h+1))) :
    Option (HilbertRows P h) :=
  (rayProduct P t r rs).map fun w => toHilbertRows P
    ((hilbertOps P t).mul (powerOps (hilbertOps P t) v r) w)

theorem assemble_sound {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (v : Hilbert p P.degree (h+1))
    (rs : List (RayInput p P.degree (h+1))) (a : HilbertRows P h)
    (ha : assemble P t r v rs=some a) :
    ∃ bs : List (Hilbert p P.degree (h+1)),
      List.Forall₂ (fun R b => (rayModel P H t R).read R.unit ^ r =
        AdjoinRoot.of (rayPoly P H t R) ((hilbertModel P H t).read b)) rs bs ∧
      hilbertValue P (hilbertPoly P H t) a =
        ((hilbertModel P H t).read v)^r * (bs.map (hilbertModel P H t).read).prod := by
  obtain ⟨w,hw,he⟩ := Option.map_eq_some_iff.mp ha
  subst a
  obtain ⟨bs,hs,hb⟩ := rayProduct_sound P H t rs w hw
  refine ⟨bs,hs,?_⟩
  rw [← hilbertModel_rows P H t,(hilbertModel P H t).mul_spec,powerOps_read,hb]

structure Presented (p d h : Nat) where
  tail : Fin h → ZMod p
  v : Hilbert p d h
  rays : List (RayInput p d h)

/-- No supplied b_i or a_*: the selected branch provides a presentation,
and only the attempted exact ray/Hilbert arithmetic feeds the finish.
In particular the unselected presentation is never replayed. -/
def finishPresentation {p h : Nat} (a u r : Nat) (P : Packet p) (inverse : Bool)
    (maximal horizontal : Option (Presented p P.degree (h+1))) :
    Option (Route × Word P) :=
  if P.branch = .higher then
    (chooseRoute a p u r).bind fun route =>
      (routeWitness route maximal horizontal).bind fun M =>
        (assemble P M.tail r M.v (if route = .horizontal then M.rays else [])).bind fun rows =>
          (finishQuotient r P inverse rows).map fun out => (route,out)
  else
    none

theorem finishPresentation_exact {p h : Nat} (a u r : Nat) (P : Packet p) (inverse : Bool)
    (maximal horizontal : Option (Presented p P.degree (h+1))) (route : Route) (x : Word P) :
    finishPresentation a u r P inverse maximal horizontal = some (route,x) ↔
      P.branch = .higher ∧ chooseRoute a p u r = some route ∧
        ∃ (M : Presented p P.degree (h+1)) (rows : HilbertRows P h),
          routeWitness route maximal horizontal = some M ∧
          assemble P M.tail r M.v (if route = .horizontal then M.rays else []) = some rows ∧
          finishQuotient r P inverse rows = some x := by
  unfold finishPresentation
  by_cases hb : P.branch = .higher
  · rw [ite_eq_left hb]
    simp only [hb,true_and]
    constructor
    · intro h
      obtain ⟨rt,hRt,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨M,hM,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rows,hRows,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨out,hOut,he⟩ := Option.map_eq_some_iff.mp h
      have hR : rt=route := congrArg Prod.fst he
      have hX : out=x := congrArg Prod.snd he
      subst rt
      subst out
      exact ⟨hRt,M,rows,hM,hRows,hOut⟩
    · rintro ⟨hRt,M,rows,hM,hRows,hOut⟩
      exact Option.bind_eq_some_iff.mpr ⟨route,hRt,Option.bind_eq_some_iff.mpr
        ⟨M,hM,Option.bind_eq_some_iff.mpr
          ⟨rows,hRows,Option.map_eq_some_iff.mpr ⟨x,hOut,rfl⟩⟩⟩⟩
  · simp [hb]

theorem finishPresentation_sound {p h : Nat} [Fact p.Prime] (a u r : Nat)
    (P : Packet p) (H : Authentic r P) (inverse : Bool)
    (maximal horizontal : Option (Presented p P.degree (h+1))) (route : Route) (x : Word P)
    (hx : finishPresentation a u r P inverse maximal horizontal = some (route,x)) :
    (P.value x)^(r^(P.height-1))=P.value P.mark ∧ orderOf (P.value x)=r^P.height := by
  obtain ⟨_,_,_,rows,_,_,h⟩ := (finishPresentation_exact a u r P inverse maximal horizontal route x).mp hx
  unfold finishQuotient at h
  obtain ⟨z,_,hz⟩ := Option.bind_eq_some_iff.mp h
  exact finish_sound P H inverse z x hz

end PrimeFieldFactorization.ConductorPrimaryProduct
