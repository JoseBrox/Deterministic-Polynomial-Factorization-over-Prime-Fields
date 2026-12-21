import FactorizationAlgebra.ConductorPrimaryProduct
import FactorizationAlgebra.ConductorClassCharacter
import Mathlib.LinearAlgebra.Lagrange

namespace PrimeFieldFactorization.ConductorClassProjector

open Polynomial ExactMonic ConductorPrimaryProduct
open scoped BigOperators

abbrev Word (k : Type*) (h : Nat) := Fin (h+1) → k

section Runtime
variable {k L G : Type*} [Field k] [DecidableEq k] [Field L] [DecidableEq L]
variable {h : Nat}

def ops (f : Word k h) : CoeffOps (Word k h) := tailOps (baseOps k) f

noncomputable def modulus (f : Word k h) : k[X] := tailPoly (baseModel k) f

noncomputable def model (f : Word k h) :
    CoeffModel (R := AdjoinRoot (modulus f)) (ops f) :=
  tailModel (baseModel k) h.succ_pos f

noncomputable abbrev read (f : Word k h) : Word k h → AdjoinRoot (modulus f) :=
  (model f).read

theorem read_injective (f : Word k h) : Function.Injective (read f) :=
  tailModel_injective (baseModel k) h.succ_pos f Function.injective_id

/-- Literal coefficient evaluation, needing no quotient operations
or splitting-field search. -/
def evalWord (i : k →+* L) (w : Word k h) (z : L) : L :=
  ((List.range (h+1)).map fun n => i (cut (baseOps k) w n) * z^n).sum

omit [DecidableEq L] in
private theorem toFinset_sum [DecidableEq G] (q : List G) (hq : q.Nodup) (F : G → L) :
    (q.map F).sum = ∑ g ∈ q.toFinset, F g := by
  induction q with
  | nil => simp
  | cons g q ih =>
    obtain ⟨hg,ht⟩ := List.nodup_cons.mp hq
    rw [List.map_cons,List.sum_cons,ih ht,List.toFinset_cons,
      Finset.sum_insert (by simpa using hg)]

private theorem word_poly_degree (w : Word k h) :
    (readVector (baseModel k) w).natDegree < h+1 := by
  by_cases hz : readVector (baseModel k) w = 0
  · simp [hz]
  · exact (natDegree_lt_iff_degree_lt hz).mpr (poly_degree_lt _ _)

omit [DecidableEq L] in
theorem evalWord_read (i : k →+* L) (w : Word k h) (z : L) :
    evalWord i w z = (readVector (baseModel k) w).eval₂ i z := by
  rw [evalWord,toFinset_sum _ List.nodup_range,List.toFinset_range]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' _ (word_poly_degree w)]
  change _ = (eval₂RingHom i z) (∑ n ∈ Finset.range (h+1),
    Polynomial.C ((readVector (baseModel k) w).coeff n) * X^n)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hn := Finset.mem_range.mp hn
  change _ = (Polynomial.C ((readVector (baseModel k) w).coeff n) * X^n).eval₂ i z
  rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,coeff_readVector]
  simp [hn,baseModel,cut]

/-- Every checked label is a root of the literal monic modulus. -/
def rootFlag (i : k →+* L) (f : Word k h) (gs : List G) (roots : G → L) : Bool :=
  gs.all fun g => decide ((roots g)^(h+1) + evalWord i f (roots g) = 0)

/-- Test the supplied monic-coordinate action word on every named
root at every class, not merely on one Frobenius orbit. -/
def permutationFlag [Mul G] (i : k →+* L) (gs : List G) (roots : G → L)
    (action : G → Word k h) : Bool :=
  gs.all fun b => gs.all fun g => decide (evalWord i (action b) (roots g) = roots (g*b))

theorem rootFlag_iff (i : k →+* L) (f : Word k h) (gs : List G) (roots : G → L) :
    rootFlag i f gs roots = true ↔ ∀ g ∈ gs, (modulus f).eval₂ i (roots g)=0 := by
  simp [rootFlag,evalWord_read,modulus,tailPoly]

theorem permutationFlag_iff [Mul G] (i : k →+* L) (gs : List G) (roots : G → L)
    (action : G → Word k h) :
    permutationFlag i gs roots action = true ↔
      ∀ b ∈ gs, ∀ g ∈ gs, evalWord i (action b) (roots g) = roots (g*b) := by
  simp [permutationFlag]

/-- Actual evaluation homomorphism of the same (possibly reducible)
monic quotient, at an already authenticated label. -/
noncomputable def point (i : k →+* L) (f : Word k h) (z : L)
    (hz : (modulus f).eval₂ i z = 0) : AdjoinRoot (modulus f) →+* L :=
  AdjoinRoot.lift i z hz

theorem read_poly (f w : Word k h) :
    read f w = AdjoinRoot.mk (modulus f) (readVector (baseModel k) w) :=
  tailModel_read (baseModel k) h.succ_pos f w

theorem read_constant (f : Word k h) (c : k) :
    read f (constantVec (baseOps k) (h+1) c) = AdjoinRoot.of (modulus f) c :=
  tailModel_constant (baseModel k) h.succ_pos f c

omit [DecidableEq L] in
theorem point_read (i : k →+* L) (f w : Word k h) (z : L)
    (hz : (modulus f).eval₂ i z = 0) :
    point i f z hz (read f w) = evalWord i w z := by
  rw [evalWord_read,read_poly,point,AdjoinRoot.lift_mk]

def scale (c : k) (w : Word k h) : Word k h := fun j => c * w j

theorem read_scale (f : Word k h) (c : k) (w : Word k h) :
    read f (scale c w) = AdjoinRoot.of (modulus f) c * read f w := by
  rw [read_poly,read_poly,← AdjoinRoot.mk_C,← map_mul]
  congr 1
  ext n
  rw [coeff_C_mul,coeff_readVector,coeff_readVector]
  by_cases hn : n < h+1 <;> simp [hn,scale,baseModel,baseOps]

/-- The basis cases 0 and 1 retain the actual one word and action word. -/
def wordPow (f w : Word k h) : Nat → Word k h
  | 0 => (ops f).one
  | 1 => w
  | n+2 => powerOps (ops f) w (n+2)

theorem read_wordPow (f w : Word k h) (n : Nat) :
    read f (wordPow f w n) = (read f w)^n := by
  obtain _ | _ | n := n
  · simpa only [wordPow,pow_zero] using (model f).one_spec
  · simp [wordPow]
  · exact powerOps_read (model f) w _

/-- Actual full-class projector of a monomial: each summand is the
stored image of J raised in the original bounded monic arithmetic.
No r-term Frobenius subloop or division by the class number. -/
def project (f : Word k h) (gs : List G) (lam : G → k) (action : G → Word k h)
    (n : Nat) : Word k h :=
  ((gs.map fun b => scale (lam b)⁻¹ (wordPow f (action b) n)).foldr (ops f).add (ops f).zero)

theorem project_read (f : Word k h) (gs : List G) (lam : G → k) (action : G → Word k h)
    (n : Nat) :
    read f (project f gs lam action n) =
      (gs.map fun b => AdjoinRoot.of (modulus f) (lam b)⁻¹ * read f (wordPow f (action b) n)).sum := by
  change (model f).read _ = _
  rw [project,fold_add_read (model f),List.map_map]
  congr 1
  exact List.map_congr_left (fun b _ => read_scale f _ _)

theorem project_point [Mul G] [DecidableEq G]
    (i : k →+* L) (f : Word k h) (gs : List G) (hn : gs.Nodup)
    (roots : G → L) (lam : G → k) (action : G → Word k h)
    (hp : permutationFlag i gs roots action = true) (n : Nat) (g : G) (hg : g ∈ gs)
    (hz : (modulus f).eval₂ i (roots g) = 0) :
    point i f (roots g) hz (read f (project f gs lam action n)) =
      ∑ b ∈ gs.toFinset, i ((lam b)⁻¹) * (roots (g*b))^n := by
  rw [project_read,map_list_sum,List.map_map,toFinset_sum _ hn]
  apply Finset.sum_congr rfl
  intro b hb
  have hb' : b ∈ gs := List.mem_toFinset.mp hb
  have hh := (permutationFlag_iff i gs roots action).mp hp b hb' g hg
  rw [Function.comp_apply,map_mul,point,AdjoinRoot.lift_of]
  change i ((lam b)⁻¹) * point i f (roots g) hz (read f (wordPow f (action b) n)) = _
  rw [read_wordPow,map_pow,point_read,hh]

/-- Execute substitution by the literal monic-basis image of J. -/
def substitute (f x w : Word k h) : Word k h :=
  ((List.range (h+1)).map fun n => scale (cut (baseOps k) w n) (wordPow f x n)).foldr
    (ops f).add (ops f).zero

omit [DecidableEq L] in
theorem substitute_point (i : k →+* L) (f x w : Word k h) (z : L)
    (hz : (modulus f).eval₂ i z = 0) :
    point i f z hz (read f (substitute f x w)) =
      evalWord i w (evalWord i x z) := by
  change point i f z hz ((model f).read _) = _
  rw [substitute,fold_add_read (model f),map_list_sum,List.map_map,List.map_map,evalWord]
  congr 1
  apply List.map_congr_left
  intro n _
  simp only [Function.comp_apply,read_scale,read_wordPow,map_mul,map_pow]
  rw [point_read]
  exact congrArg (· * (evalWord i x z)^n) (AdjoinRoot.lift_of (x := cut (baseOps k) w n) hz)

/-- Both tests use the exact word representation in the original fibre.
There is no choice of geometric component. -/
def checkWord (f w : Word k h) (r : Nat) : Option k :=
  if (ops f).eq w (ops f).zero then none
  else constantAt (baseOps k) (wordPow f w r)

theorem checkWord_exact (f w : Word k h) (r : Nat) (c : k) :
    checkWord f w r = some c ↔
      read f w ≠ 0 ∧ wordPow f w r = constantVec (baseOps k) (h+1) c := by
  have hE : (ops f).eq w (ops f).zero = true ↔ read f w = 0 := by
    simpa only [(model f).zero_spec] using (model f).eq_spec w (ops f).zero
  have hC := constantAt_exact (baseModel k) Function.injective_id (wordPow f w r) c
  cases h : (ops f).eq w (ops f).zero with
  | false => simp [checkWord,h,hC,← hE]
  | true => simp [checkWord,h,← hE]

def attempt (f : Word k h) (gs : List G) (lam : G → k) (action : G → Word k h)
    (r n : Nat) : Option (Nat × Word k h × k) :=
  let v := project f gs lam action n
  (checkWord f v r).map fun c => (n,v,c)

def solve (f : Word k h) (gs : List G) (lam : G → k) (action : G → Word k h)
    (r : Nat) : Option (Nat × Word k h × k) :=
  (List.range (h+1)).findSome? (attempt f gs lam action r)
end Runtime

section Correctness
variable {k L G : Type*} [Field k] [DecidableEq k] [Field L] [DecidableEq L]
  [Group G] [DecidableEq G] {h : Nat}

structure Labels (i : k →+* L) (f : Word k h) (gs : List G) (roots : G → L) : Prop where
  cover : ∀ g, g ∈ gs
  nodup : gs.Nodup
  size : gs.length=h+1
  injective : Function.Injective roots
  rootCheck : rootFlag i f gs roots = true

noncomputable def labelPoint (i : k →+* L) (f : Word k h) {gs : List G} {roots : G → L}
    (H : Labels i f gs roots) (g : G) : AdjoinRoot (modulus f) →+* L :=
  point i f (roots g) ((rootFlag_iff i f gs roots).mp H.rootCheck g (H.cover g))

structure Character (r : Nat) (lam : G → k) : Prop where
  one : lam 1 = 1
  mul : ∀ a b, lam (a*b) = lam a*lam b
  nonzero : ∀ a, lam a ≠ 0
  exp : ∀ a, lam a ^ r = 1

/-- Use the checked additive character directly in the projector
weights; there is no independently supplied multiplicative character. -/
def characterValues {r : Nat} (z : k) (chi : Additive G →+ ZMod r) (g : G) : k :=
  z ^ (chi (Additive.ofMul g)).val

omit [DecidableEq k] [DecidableEq G] in
theorem characterValues_auth {r : Nat} [NeZero r] (z : k) (hz : z ≠ 0)
    (hPow : z^r = 1) (chi : Additive G →+ ZMod r) : Character r (characterValues z chi) := by
  refine ⟨?_,?_,fun a => pow_ne_zero _ hz,?_⟩
  · change z^(chi 0).val = 1
    rw [map_zero,ZMod.val_zero,pow_zero]
  · intro a b
    change z^(chi (Additive.ofMul a+Additive.ofMul b)).val =
      z^(chi (Additive.ofMul a)).val*z^(chi (Additive.ofMul b)).val
    rw [map_add,ZMod.val_add,← pow_eq_pow_mod _ hPow,pow_add]
  · intro a
    unfold characterValues
    rw [← pow_mul,Nat.mul_comm,pow_mul,hPow,one_pow]

omit [DecidableEq k] [DecidableEq G] in
theorem characterValues_normalized {r : Nat} (hr : 1 < r) (z : k)
    (chi : Additive G →+ ZMod r) (c : G) (hc : chi (Additive.ofMul c)=1) :
    characterValues z chi c=z := by
  rw [characterValues,hc,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hr,pow_one]

open ConductorCMOrder ConductorClassEquiv
open scoped NumberField

omit [DecidableEq k] in
/-- Use of the executable reference class-character row: this theorem
explains each literal exponent weight over the actual class at that
index; the input action labels remain a separate certificate. -/
theorem actual_row_weights {a r : Nat} [Fact a.Prime] [NeZero r] (ha : 3 < a)
    (j : ConductorClassCharacter.Ix a) (w : ConductorClassCharacter.Word a r)
    (hw : ConductorClassCharacter.flag (ConductorClassCharacter.table a) j w = true)
    (hr : 1 < r) (z : k) (hz : z ≠ 0) (hPow : z^r=1) :
    ∃ (chi : Additive (ClassGroup (𝓞 (RawCM a))) →+ ZMod r),
      Character r (characterValues z chi) ∧ characterValues z chi (classAt ha j) = z ∧
      ∀ b : ConductorClassCharacter.Ix a, z^(w.get b).val = characterValues z chi (classAt ha b) := by
  obtain ⟨chi,hNorm,hRead⟩ := ConductorClassCharacter.flag_sound ha j w hw
  refine ⟨chi,characterValues_auth z hz hPow chi,characterValues_normalized hr z chi _ hNorm,?_⟩
  intro b
  rw [hRead,characterValues]

variable (i : k →+* L) (f : Word k h) (gs : List G) (roots : G → L)
    (lam : G → k) (action : G → Word k h)

omit [DecidableEq k] [DecidableEq L] in
private theorem full_sum_translate {r : Nat} (C : Character r lam) (hall : ∀ g, g ∈ gs)
    (g : G) (n : Nat) :
    (∑ b ∈ gs.toFinset, i ((lam b)⁻¹)*(roots (g*b))^n) =
      i (lam g) * ∑ b ∈ gs.toFinset, i ((lam b)⁻¹)*(roots b)^n := by
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun b _ => g*b) ?_ ?_ ?_ ?_
  · intro b _
    exact List.mem_toFinset.mpr (hall _)
  · intro b _ c _ hh
    exact mul_left_cancel hh
  · intro b hb
    exact ⟨g⁻¹*b,List.mem_toFinset.mpr (hall _),by simp⟩
  · intro b hb
    rw [C.mul,mul_inv,← mul_assoc,← map_mul,← mul_assoc,mul_inv_cancel₀ (C.nonzero g),one_mul]

/-- Every label value is related to the identity label by the full
character. In particular these are all linked even if one Frobenius
generator has several orbits. -/
theorem project_eigen {r : Nat} (H : Labels i f gs roots) (C : Character r lam)
    (hp : permutationFlag i gs roots action = true) (n : Nat) (g : G) :
    labelPoint i f H g (read f (project f gs lam action n)) =
      i (lam g) * labelPoint i f H 1 (read f (project f gs lam action n)) := by
  unfold labelPoint
  rw [project_point i f gs H.nodup roots lam action hp n g (H.cover g),
    project_point i f gs H.nodup roots lam action hp n 1 (H.cover 1)]
  simp only [one_mul]
  exact full_sum_translate i gs roots lam C H.cover g n

/-- A proof-only Lagrange delta forces one of the actual h+1
monomial projections to have nonzero value at the identity. -/
theorem exists_project_nonzero (H : Labels i f gs roots)
    (hp : permutationFlag i gs roots action = true) (hlam : lam 1 ≠ 0) :
    ∃ n < h+1, labelPoint i f H 1 (read f (project f gs lam action n)) ≠ 0 := by
  classical
  by_contra! hz
  let s := gs.toFinset
  let D := Lagrange.basis s roots (1 : G)
  have h1 : (1 : G) ∈ s := List.mem_toFinset.mpr (H.cover 1)
  have hc : s.card=h+1 := (List.toFinset_card_of_nodup H.nodup).trans H.size
  have hd : D.natDegree < h+1 := by
    rw [Lagrange.natDegree_basis H.injective.injOn h1,hc]
    omega
  let l : L[X] →ₗ[L] L :=
    ∑ b ∈ s, i ((lam b)⁻¹) • Polynomial.leval (roots b)
  have hl (Q : L[X]) : l Q = ∑ b ∈ s, i ((lam b)⁻¹)*Q.eval (roots b) := by
    simp [l,LinearMap.sum_apply,Polynomial.leval_apply,smul_eq_mul]
  have hmono (n : Nat) (hn : n < h+1) : l (X^n) = 0 := by
    have hh := hz n hn
    unfold labelPoint at hh
    rw [project_point i f gs H.nodup roots lam action hp n 1 (H.cover 1)] at hh
    simpa [hl,s] using hh
  have hzero : l D = 0 := by
    conv_lhs => rw [D.as_sum_range_C_mul_X_pow' hd]
    rw [map_sum]
    refine Finset.sum_eq_zero fun n hn => ?_
    have he : C (D.coeff n) * X^n = (D.coeff n) • ((X : L[X])^n) := by
      exact (smul_eq_C_mul _).symm
    rw [he,map_smul,hmono n (Finset.mem_range.mp hn),smul_zero]
  have hone : l D = i ((lam 1)⁻¹) := by
    rw [hl,Finset.sum_eq_single (1 : G)]
    · simp [D,Lagrange.eval_basis_self H.injective.injOn h1]
    · intro b hb hb1
      rw [show D.eval (roots b) = 0 from Lagrange.eval_basis_of_ne hb1.symm hb,mul_zero]
    · exact fun hn => (hn h1).elim
  exact (((_root_.map_ne_zero i).mpr (inv_ne_zero hlam))) (hone.symm.trans hzero)

omit [Group G] in
private theorem coefficient_of_constant_points (H : Labels i f gs roots)
    (w : Word k h) (z : L) (hw : ∀ g, labelPoint i f H g (read f w) = z) :
    w = constantVec (baseOps k) (h+1) (w ⟨0,h.succ_pos⟩) ∧ i (w ⟨0,h.succ_pos⟩) = z := by
  classical
  let s : Finset L := gs.toFinset.image roots
  have hs : s.card=h+1 := by
    rw [Finset.card_image_of_injective _ H.injective,List.toFinset_card_of_nodup H.nodup,H.size]
  let Q := readVector (baseModel k) w
  have he : Q.map i = Polynomial.C z := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ s
    · intro x hx
      obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hx
      rw [Polynomial.eval_C,Polynomial.eval_map,← evalWord_read]
      exact (point_read i f w _ _).symm.trans (hw g)
    · rw [hs,Polynomial.natDegree_C,Nat.max_zero]
      exact Polynomial.natDegree_map_le.trans_lt (word_poly_degree w)
  have hcoeff (n : Nat) :
      i (if hn : n < h+1 then w ⟨n,hn⟩ else 0) = if n=0 then z else 0 := by
    have hv := congrArg (fun P : L[X] => P.coeff n) he
    simpa [Polynomial.coeff_map,Polynomial.coeff_C,Q,coeff_readVector,baseModel] using hv
  have hzero : i (w ⟨0,h.succ_pos⟩)=z := by simpa using hcoeff 0
  refine ⟨?_,hzero⟩
  funext n
  by_cases hn : n.val=0
  · have hh : n=⟨0,h.succ_pos⟩ := Fin.ext hn
    subst n
    rfl
  · have hh := hcoeff n.val
    simp only [dite_eq_left n.isLt,ite_eq_right hn] at hh
    simpa [constantVec,baseOps,hn] using i.injective (hh.trans (map_zero i).symm)

omit [Group G] in
/-- Agreement at the certified root labels is equality of literal
monic words, not only agreement at a chosen point. -/
theorem label_words_ext (H : Labels i f gs roots) (w v : Word k h)
    (he : ∀ g, labelPoint i f H g (read f w) = labelPoint i f H g (read f v)) : w=v := by
  let d := (ops f).sub w v
  have hd : ∀ g, labelPoint i f H g (read f d) = 0 := by
    intro g
    change labelPoint i f H g ((model f).read ((ops f).sub w v)) = 0
    rw [(model f).sub_spec,map_sub]
    exact sub_eq_zero.mpr (he g)
  obtain ⟨hh,h0⟩ := coefficient_of_constant_points i f gs roots H d 0 hd
  have h0' : d ⟨0,h.succ_pos⟩=0 := i.injective (h0.trans (map_zero i).symm)
  apply read_injective f
  apply sub_eq_zero.mp
  change (model f).read w - (model f).read v = 0
  rw [← (model f).sub_spec]
  change read f d = 0
  rw [hh,h0',read_constant,map_zero]

/-- The asserted eigenrelation is equality after the actual checked
word substitution, on the same modulus and original coordinate J. -/
theorem project_eigen_word {r : Nat} (H : Labels i f gs roots) (C : Character r lam)
    (hp : permutationFlag i gs roots action = true) (n : Nat) (b : G) :
    substitute f (action b) (project f gs lam action n) =
      scale (lam b) (project f gs lam action n) := by
  apply label_words_ext i f gs roots H
  intro g
  let v := project f gs lam action n
  let hz := (rootFlag_iff i f gs roots).mp H.rootCheck g (H.cover g)
  have he := (permutationFlag_iff i gs roots action).mp hp b (H.cover b) g (H.cover g)
  change point i f (roots g) hz (read f (substitute f (action b) v)) =
    point i f (roots g) hz (read f (scale (lam b) v))
  rw [substitute_point,he,read_scale,map_mul]
  have hL : evalWord i v (roots (g*b)) = labelPoint i f H (g*b) (read f v) :=
    (point_read i f v _ _).symm
  have hG : point i f (roots g) hz (read f v) = labelPoint i f H g (read f v) := rfl
  have hC : point i f (roots g) hz (AdjoinRoot.of (modulus f) (lam b)) = i (lam b) :=
    AdjoinRoot.lift_of hz
  rw [hC,hL,hG]
  rw [project_eigen i f gs roots lam action H C hp n (g*b),
    project_eigen i f gs roots lam action H C hp n g,C.mul,map_mul]
  ring

/-- All labels, not just a single orbit, give the same rth power.
The positive-degree coefficients of the computed word vanish in k. -/
theorem project_scalar {r : Nat} (H : Labels i f gs roots) (C : Character r lam)
    (hp : permutationFlag i gs roots action = true) (n : Nat) :
    let v := project f gs lam action n
    let w := wordPow f v r
    w = constantVec (baseOps k) (h+1) (w ⟨0,h.succ_pos⟩) ∧
    i (w ⟨0,h.succ_pos⟩) = (labelPoint i f H 1 (read f v))^r := by
  dsimp only
  apply coefficient_of_constant_points i f gs roots H
  intro g
  rw [read_wordPow,map_pow,project_eigen i f gs roots lam action H C hp,mul_pow,← map_pow,C.exp,map_one,one_mul]

private theorem project_check_of_point {r : Nat} (H : Labels i f gs roots)
    (C : Character r lam) (hp : permutationFlag i gs roots action = true)
    (n : Nat) (hn : labelPoint i f H 1 (read f (project f gs lam action n)) ≠ 0) :
    ∃ c, checkWord f (project f gs lam action n) r = some c := by
  obtain ⟨hw,_⟩ := project_scalar i f gs roots lam action H C hp n
  exact ⟨_,(checkWord_exact f _ r _).mpr ⟨fun hz => hn (by rw [hz,map_zero]),hw⟩⟩

theorem solve_complete {r : Nat} (H : Labels i f gs roots)
    (C : Character r lam) (hp : permutationFlag i gs roots action = true) :
    ∃ n v c, solve f gs lam action r = some (n,v,c) := by
  obtain ⟨n,hn,hN⟩ := exists_project_nonzero i f gs roots lam action H hp (C.nonzero 1)
  obtain ⟨c,hc⟩ := project_check_of_point i f gs roots lam action H C hp n hN
  cases hs : solve f gs lam action r with
  | none =>
    have hh := (List.findSome?_eq_none_iff.mp hs) n (List.mem_range.mpr hn)
    simp [attempt,hc] at hh
  | some out =>
    obtain ⟨n,v,c⟩ := out
    exact ⟨n,v,c,rfl⟩

/-- A successful literal word is an eigenword on every named class
coordinate and a unit of the actual monic quotient. Its rth power
is the very scalar returned by the coefficient check. -/
theorem solve_sound {r : Nat} (hr : r ≠ 0) (H : Labels i f gs roots)
    (C : Character r lam) (hp : permutationFlag i gs roots action = true)
    (n : Nat) (v : Word k h) (c : k) (hs : solve f gs lam action r = some (n,v,c)) :
    n < h+1 ∧ v = project f gs lam action n ∧
    (∀ g, labelPoint i f H g (read f v) = i (lam g) * labelPoint i f H 1 (read f v)) ∧
    (read f v)^r = AdjoinRoot.of (modulus f) c ∧ c ≠ 0 ∧ IsUnit (read f v) := by
  obtain ⟨m,hm,ha⟩ := List.exists_of_findSome?_eq_some hs
  obtain ⟨b,hb,he⟩ := Option.map_eq_some_iff.mp ha
  change (m,project f gs lam action m,b) = (n,v,c) at he
  have hm' : m = n := congrArg Prod.fst he
  have hb' : b = c := congrArg (fun x => x.2.2) he
  have hv : project f gs lam action m = v := congrArg (fun x => x.2.1) he
  subst m
  subst b
  subst v
  obtain ⟨hNZ,hPower⟩ := (checkWord_exact f _ r _).mp hb
  have heig := project_eigen i f gs roots lam action H C hp n
  have hPow : (read f (project f gs lam action n))^r = AdjoinRoot.of (modulus f) c := by
    rw [← read_wordPow,hPower,read_constant]
  have hpoint : labelPoint i f H 1 (read f (project f gs lam action n)) ≠ 0 := by
    intro hz
    obtain ⟨hw,hc⟩ := coefficient_of_constant_points i f gs roots H (project f gs lam action n) 0
      (fun g => by rw [heig g,hz,mul_zero])
    have h0 := i.injective (hc.trans (map_zero i).symm)
    apply hNZ
    calc
      _ = read f (constantVec (baseOps k) (h+1) ((project f gs lam action n) ⟨0,h.succ_pos⟩)) :=
        congrArg (read f) hw
      _ = 0 := by rw [h0,read_constant,map_zero]
  have hb₀ : c ≠ 0 := by
    intro hz
    have hh := congrArg (labelPoint i f H 1) hPow
    rw [map_pow,hz,map_zero,map_zero] at hh
    exact (pow_ne_zero _ hpoint) hh
  have hU : IsUnit (read f (project f gs lam action n)) := by
    apply (isUnit_pow_iff hr).mp
    rw [hPow]
    exact (isUnit_iff_ne_zero.mpr hb₀).map (AdjoinRoot.of (modulus f))
  exact ⟨List.mem_range.mp hm,rfl,heig,hPow,hb₀,hU⟩

end Correctness

end PrimeFieldFactorization.ConductorClassProjector
