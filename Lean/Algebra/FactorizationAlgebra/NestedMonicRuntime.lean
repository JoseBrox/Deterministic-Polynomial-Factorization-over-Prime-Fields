module

public import FactorizationAlgebra.MarkedExecutableMonic

@[expose] public section

namespace PrimeFieldFactorization.ExactMonic
open Polynomial

/-- Executable coefficient operations, even when the semantic coefficient
ring is a noncomputable quotient. -/
structure CoeffOps (A : Type*) where
  zero : A
  one : A
  add : A → A → A
  sub : A → A → A
  mul : A → A → A
  eq : A → A → Bool

structure CoeffModel {A R : Type*} [CommRing R] (o : CoeffOps A) where
  read : A → R
  zero_spec : read o.zero = 0
  one_spec : read o.one = 1
  add_spec : ∀ a b, read (o.add a b) = read a + read b
  sub_spec : ∀ a b, read (o.sub a b) = read a - read b
  mul_spec : ∀ a b, read (o.mul a b) = read a * read b
  eq_spec : ∀ a b, o.eq a b = true ↔ read a = read b

def baseOps (R : Type*) [CommRing R] [DecidableEq R] : CoeffOps R :=
  ⟨0, 1, (· + ·), (· - ·), (· * ·), fun a b => decide (a = b)⟩

def baseModel (R : Type*) [CommRing R] [DecidableEq R] :
    CoeffModel (R := R) (baseOps R) :=
  ⟨id, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => Iff.of_eq decide_eq_true_eq⟩

def cut {A : Type*} (o : CoeffOps A) {d : ℕ} (a : Fin d → A) (i : ℕ) : A :=
  if hi : i < d then a ⟨i, hi⟩ else o.zero

def cancelBy {A : Type*} (o : CoeffOps A) (f : ℕ → A) (shift k : ℕ)
    (a : ℕ → A) (i : ℕ) : A :=
  o.sub (a i) (if shift ≤ i then o.mul (a k) (f (i-shift)) else o.zero)

def reduceBy {A : Type*} (o : CoeffOps A) (d : ℕ) (f : ℕ → A) :
    ℕ → (ℕ → A) → (ℕ → A)
  | 0, a => a
  | c+1, a => reduceBy o d f c (cancelBy o f c (d+c) a)

theorem reduceBy_read {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (d : ℕ) (f : ℕ → A) (c : ℕ) (a : ℕ → A)
    (i : ℕ) :
    m.read (reduceBy o d f c a i) =
      reduce d (m.read ∘ f) c (m.read ∘ a) i := by
  induction c generalizing a with
  | zero => rfl
  | succ c ih =>
      rw [reduceBy, ih, reduce]
      congr 2
      funext j
      simp only [Function.comp_apply, cancelBy, cancel, m.sub_spec]
      split <;> simp [m.mul_spec, m.zero_spec]

def convolution {A : Type*} (o : CoeffOps A) {d : ℕ} (a b : Fin d → A)
    (i : ℕ) : A :=
  ((List.range (i+1)).map (fun j => o.mul (cut o a j) (cut o b (i-j)))).foldr o.add o.zero

theorem fold_add_read {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (xs : List A) :
    m.read (xs.foldr o.add o.zero) = (xs.map m.read).sum := by
  induction xs with
  | nil => exact m.zero_spec
  | cons x xs ih => simp [m.add_spec, ih]

theorem cut_read {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : ℕ} (a : Fin d → A) (i : ℕ) :
    m.read (cut o a i) = if hi : i < d then m.read (a ⟨i, hi⟩) else 0 := by
  simp only [cut]
  split <;> simp [m.zero_spec]

theorem convolution_read {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : ℕ} (a b : Fin d → A) (i : ℕ) :
    m.read (convolution o a b i) =
      productCoeffs d (m.read ∘ cut o a) (m.read ∘ cut o b) i := by
  simp only [convolution, fold_add_read m, List.map_map, Function.comp_def,
    productCoeffs, m.mul_spec, bounded]
  congr 1
  apply List.map_congr_left
  intro j _
  by_cases x : j < d <;> by_cases y : i-j < d <;> simp [cut, x, y, m.zero_spec]

/-- Every arithmetic result has exactly d coefficient slots, regardless of
the input value or the presence of zero divisors. No semantic quotient
operation occurs in this execution path. -/
def quotientOps {A : Type*} (o : CoeffOps A) (d : ℕ) (f : ℕ → A) :
    CoeffOps (Fin d → A) where
  zero := fun _ => o.zero
  one := fun i => if i.val = 0 then o.one else o.zero
  add := fun a b i => o.add (a i) (b i)
  sub := fun a b i => o.sub (a i) (b i)
  mul := fun a b i => reduceBy o d f d (convolution o a b) i
  eq := fun a b => (List.finRange d).all (fun i => o.eq (a i) (b i))

noncomputable def readVector {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : ℕ} (a : Fin d → A) : R[X] :=
  poly d (m.read ∘ cut o a)

theorem coeff_readVector {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : ℕ} (a : Fin d → A) (i : ℕ) :
    (readVector m a).coeff i = if hi : i < d then m.read (a ⟨i, hi⟩) else 0 := by
  simp only [readVector, coeff_poly, Function.comp_apply, cut_read m]
  split <;> simp_all

theorem quotientOps_mul_read {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {d : ℕ} (f : ℕ → A) (a b : Fin d → A) :
    readVector m ((quotientOps o d f).mul a b) =
      poly d (normalMul d (m.read ∘ f) (m.read ∘ cut o a) (m.read ∘ cut o b)) := by
  ext i
  rw [coeff_readVector, coeff_poly]
  by_cases hi : i < d
  · simp only [hi, dite_true, ite_true, quotientOps, reduceBy_read m, normalMul]
    congr 2
    exact funext (convolution_read m a b)
  · simp [hi]

/-- Runtime bounded carrier with a proof-only map to the actual quotient.
The same constructor can be iterated with its own output. -/
noncomputable def quotientModel {A R : Type*} [CommRing R] [Nontrivial R]
    {o : CoeffOps A} (m : CoeffModel (R := R) o) (F : R[X]) (h : F.Monic)
    (hpos : 0 < F.natDegree) (f : ℕ → A) (hf : ∀ i, m.read (f i) = F.coeff i) :
    CoeffModel (R := AdjoinRoot F) (quotientOps o F.natDegree f) where
  read := fun a => AdjoinRoot.mk F (readVector m a)
  zero_spec := by
    have H : readVector m ((quotientOps o F.natDegree f).zero) = 0 := by
      ext i
      rw [coeff_readVector]
      simp [quotientOps, m.zero_spec]
    rw [H, map_zero]
  one_spec := by
    have H : readVector m ((quotientOps o F.natDegree f).one) = poly F.natDegree oneCoeffs := by
      ext i
      rw [coeff_readVector, coeff_poly]
      by_cases hi : i < F.natDegree <;> simp [hi, quotientOps, oneCoeffs, m.one_spec, m.zero_spec, apply_ite]
    rw [H, onePoly _ hpos, map_one]
  add_spec := by
    intro a b
    rw [← map_add]
    congr 1
    ext i
    rw [coeff_add, coeff_readVector, coeff_readVector, coeff_readVector]
    by_cases hi : i < F.natDegree <;> simp [hi, quotientOps, m.add_spec]
  sub_spec := by
    intro a b
    rw [← map_sub]
    congr 1
    ext i
    rw [coeff_sub, coeff_readVector, coeff_readVector, coeff_readVector]
    by_cases hi : i < F.natDegree <;> simp [hi, quotientOps, m.sub_spec]
  mul_spec := by
    intro a b
    rw [quotientOps_mul_read, show (m.read ∘ f) = F.coeff from funext hf]
    exact normalMul_image F h _ _
  eq_spec := by
    intro a b
    change (List.finRange F.natDegree).all _ = true ↔
      AdjoinRoot.mk F (poly F.natDegree (m.read ∘ cut o a)) =
        AdjoinRoot.mk F (poly F.natDegree (m.read ∘ cut o b))
    rw [eq_image_iff F h]
    simp only [List.all_eq_true, List.mem_finRange, m.eq_spec, true_implies, Function.comp_apply]
    exact ⟨fun H i hi => by simpa [cut, hi] using H ⟨i, hi⟩, fun H i => by
      simpa [cut, i.isLt] using H i i.isLt⟩

def CoeffOps.toReply {A : Type*} (o : CoeffOps A) : ReplyOps A :=
  ⟨o.one, o.mul, (o.eq · o.one)⟩

def CoeffModel.toReply {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) : ReplyModel (S := R) o.toReply where
  read := m.read
  read_one := m.one_spec
  read_mul := m.mul_spec
  eqOne_spec := fun a => by simp [CoeffOps.toReply, m.eq_spec, m.one_spec]

/-- Embed a coefficient as the constant slot, with explicit zeros. -/
def constantVec {A : Type*} (o : CoeffOps A) (d : ℕ) (c : A) : Fin d → A :=
  fun i => if i.val = 0 then c else o.zero

theorem readVector_constant {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (d : ℕ) (hd : 0 < d) (c : A) :
    readVector m (constantVec o d c) = C (m.read c) := by
  ext i
  rw [coeff_readVector, coeff_C]
  by_cases e : i = 0
  · subst i
    simp [hd, constantVec]
  · by_cases hi : i < d <;> simp [e, hi, constantVec, m.zero_spec]

theorem quotient_read_constant {A R : Type*} [CommRing R] [Nontrivial R]
    {o : CoeffOps A} (m : CoeffModel (R := R) o) (F : R[X]) (h : F.Monic)
    (hpos : 0 < F.natDegree) (f : ℕ → A) (hf : ∀ i, m.read (f i) = F.coeff i)
    (c : A) :
    (quotientModel m F h hpos f hf).read (constantVec o F.natDegree c) =
      AdjoinRoot.of F (m.read c) := by
  change AdjoinRoot.mk F (readVector m _) = _
  rw [readVector_constant m _ hpos]
  rfl

/-- Componentwise ring laws hold on canonical vectors if the incoming
coefficient model is injective. This is stronger than Boolean soundness. -/
theorem quotient_read_injective {A R : Type*} [CommRing R] [Nontrivial R]
    {o : CoeffOps A} (m : CoeffModel (R := R) o) (hm : Function.Injective m.read)
    (F : R[X]) (h : F.Monic) (hpos : 0 < F.natDegree) (f : ℕ → A)
    (hf : ∀ i, m.read (f i) = F.coeff i) :
    Function.Injective (quotientModel m F h hpos f hf).read := by
  intro a b hab
  change AdjoinRoot.mk F (poly F.natDegree (m.read ∘ cut o a)) =
    AdjoinRoot.mk F (poly F.natDegree (m.read ∘ cut o b)) at hab
  have H := (eq_image_iff F h _ _).mp hab
  funext i
  apply hm
  simpa [cut, i.isLt] using H i i.isLt

/-- Three representative laws, inherited from the semantic ring through
the injective model. The same proof transports all commutative-ring laws;
we deliberately do not install a competing pointwise function Ring instance. -/
theorem CoeffModel.rep_laws {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (hm : Function.Injective m.read) (a b c : A) :
    o.mul (o.mul a b) c = o.mul a (o.mul b c) ∧
      o.mul a (o.add b c) = o.add (o.mul a b) (o.mul a c) ∧
      o.sub a a = o.zero := by
  refine ⟨hm ?_, hm ?_, hm ?_⟩
  · simp [m.mul_spec, mul_assoc]
  · simp [m.mul_spec, m.add_spec, mul_add]
  · simp [m.sub_spec, m.zero_spec]

def nestedFirstOps {K : Type*} [CommRing K] [DecidableEq K]
    (d : ℕ) (p : ℕ → K) := quotientOps (baseOps K) d p

/-- The second modulus F is supplied over K, so mapping its coefficients
into the first quotient only writes a constant in each row. -/
def nestedSecondOps {K : Type*} [CommRing K] [DecidableEq K]
    (d e : ℕ) (p f : ℕ → K) :=
  quotientOps (nestedFirstOps d p) e (fun i => constantVec (baseOps K) d (f i))

theorem second_modulus_coeff {K : Type*} [Field K] [DecidableEq K]
    (P F : K[X]) (hP : P.Monic) (hd : 0 < P.natDegree)
    (p f : ℕ → K) (hp : ∀ i, p i = P.coeff i) (hf : ∀ i, f i = F.coeff i) (i : ℕ) :
    (quotientModel (baseModel K) P hP hd p hp).read
        (constantVec (baseOps K) P.natDegree (f i)) =
      (F.map (AdjoinRoot.of P)).coeff i := by
  rw [Polynomial.coeff_map]
  exact (quotient_read_constant (baseModel K) P hP hd p hp (f i)).trans
    (congrArg (AdjoinRoot.of P) (hf i))

noncomputable def nestedSecondModel {K : Type*} [Field K] [DecidableEq K]
    (P F : K[X]) (hP : P.Monic) (hF : F.Monic) (hd : 0 < P.natDegree)
    (he : 0 < (F.map (AdjoinRoot.of P)).natDegree)
    (p f : ℕ → K) (hp : ∀ i, p i = P.coeff i) (hf : ∀ i, f i = F.coeff i) :
    CoeffModel (R := RamificationMarkAlgebra P F)
      (nestedSecondOps P.natDegree (F.map (AdjoinRoot.of P)).natDegree p f) :=
  haveI : Nontrivial (MarkAlgebra P) := AdjoinRoot.nontrivial P (by
    rw [degree_eq_natDegree hP.ne_zero]
    exact_mod_cast hd.ne')
  quotientModel (quotientModel (baseModel K) P hP hd p hp)
    _ (hF.map _) he _ (second_modulus_coeff P F hP hd p f hp hf)

structure NestedRows (K : Type*) (d e q : ℕ) where
  numerator : Fin q → Fin e → Fin d → K
  denominator : Fin q → Fin e → Fin d → K
  gamma : Fin d → K

/-- Neither a quotient instance nor an interpretation is in the runtime path. -/
def checkNestedRows {K : Type*} [Field K] [DecidableEq K]
    (κ d e q : ℕ) (hq : q ≠ 0) (p f : ℕ → K) (raw : NestedRows K d e q) : Bool :=
  let a := nestedFirstOps d p
  let b := nestedSecondOps d e p f
  let j : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
  markedCongruencesBool a.toReply b.toReply (constantVec a e) κ q
    (raw.numerator j) (raw.denominator j) raw.gamma

/-- The arithmetic input encodes the public tagged reply with exactly
the two quotient coefficient bounds; no phase readout is supplied. -/
noncomputable def interpretNestedRows {K : Type*} [Field K] [DecidableEq K]
    (P F : K[X]) (hP : P.Monic) (hd : 0 < P.natDegree) (p : ℕ → K)
    (hp : ∀ i, p i = P.coeff i) {q : ℕ}
    (raw : NestedRows K P.natDegree (F.map (AdjoinRoot.of P)).natDegree q) :
    CyclicPolynomialReply P q :=
  let m := quotientModel (baseModel K) P hP hd p hp
  ⟨fun j => readVector m (raw.numerator j), fun j => readVector m (raw.denominator j),
    m.read raw.gamma⟩

theorem checkNestedRows_exact {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (P F : K[X]) (hP : P.Monic) (hF : F.Monic)
    (hd : 0 < P.natDegree) (he : 0 < (F.map (AdjoinRoot.of P)).natDegree)
    (q : ℕ) (hq : q ≠ 0) (p f : ℕ → K)
    (hp : ∀ i, p i = P.coeff i) (hf : ∀ i, f i = F.coeff i)
    (raw : NestedRows K P.natDegree (F.map (AdjoinRoot.of P)).natDegree q) :
    checkNestedRows (Fintype.card K) _ _ q hq p f raw = true ↔
      MarkedReplyValid P F q hq
        (adaptCyclicPolynomialReply P F q hq (interpretNestedRows P F hP hd p hp raw)) := by
  let a := quotientModel (baseModel K) P hP hd p hp
  let b := nestedSecondModel P F hP hF hd he p f hp hf
  have : Nontrivial (MarkAlgebra P) := AdjoinRoot.nontrivial P (by
    rw [degree_eq_natDegree hP.ne_zero]
    exact_mod_cast hd.ne')
  exact markedCongruencesBool_adapter P F q hq _ a.toReply b.toReply
    _ (quotient_read_constant a _ (hF.map _) he _ (second_modulus_coeff P F hP hd p f hp hf))
    _ _ _ rfl rfl rfl

/-- Public execution takes explicit dimensions; semantic degrees are used
only in the typing witness for the proof-side decoder. -/
theorem checkNestedRows_exact_widths {K : Type*} [Field K] [DecidableEq K] [Fintype K]
    (P F : K[X]) (hP : P.Monic) (hF : F.Monic)
    (hd : 0 < P.natDegree) (he : 0 < (F.map (AdjoinRoot.of P)).natDegree)
    (d e q : ℕ) (hq : q ≠ 0) (p f : ℕ → K)
    (hp : ∀ i, p i = P.coeff i) (hf : ∀ i, f i = F.coeff i)
    (sd : d = P.natDegree) (se : e = (F.map (AdjoinRoot.of P)).natDegree)
    (raw : NestedRows K d e q) :
    checkNestedRows (Fintype.card K) d e q hq p f raw = true ↔
      MarkedReplyValid P F q hq (adaptCyclicPolynomialReply P F q hq
        (interpretNestedRows P F hP hd p hp
          (cast (congrArg₂ (fun d e => NestedRows K d e q) sd se) raw))) := by
  subst d e
  exact checkNestedRows_exact P F hP hF hd he q hq p f hp hf raw

section CharTwo

private abbrev K₂ := ZMod 2
private def p₂ (i : ℕ) : K₂ := if i = 2 ∨ i = 0 then 1 else 0
private def f₂ (i : ℕ) : K₂ := if i < 3 then 1 else 0
private def a₂ := nestedFirstOps (K := K₂) 2 p₂
private def b₂ := nestedSecondOps (K := K₂) 2 2 p₂ f₂
private def T₂ : Fin 2 → K₂ := fun i => if i.val = 1 then 1 else 0
private def U₂ : Fin 2 → Fin 2 → K₂ :=
  fun i => if i.val = 1 then a₂.one else a₂.zero

private def nestedExample (d : Fin 2 → Fin 2 → K₂) : NestedRows K₂ 2 2 1 :=
  ⟨fun _ => d, fun _ => d, a₂.one⟩

/-- T²=1 while T+1 is a nonzero nilpotent in the first quotient. -/
example : a₂.eq (a₂.mul T₂ T₂) a₂.one = true := by decide
example : a₂.eq (a₂.add T₂ a₂.one) a₂.zero = false := by decide
example : a₂.eq (a₂.mul (a₂.add T₂ a₂.one) (a₂.add T₂ a₂.one)) a₂.zero = true := by decide
/-- U²+U+1=0 is checked by the actual nested multiplication. -/
example : b₂.eq (b₂.add (b₂.add (b₂.mul U₂ U₂) U₂) b₂.one) b₂.zero = true := by decide


example : checkNestedRows 2 2 2 1 (by decide) p₂ f₂ (nestedExample b₂.one) = true :=
  by decide
example : checkNestedRows 2 2 2 1 (by decide) p₂ f₂
    (nestedExample (constantVec a₂ 2 (a₂.add T₂ a₂.one))) = false := by decide

end CharTwo

end PrimeFieldFactorization.ExactMonic
