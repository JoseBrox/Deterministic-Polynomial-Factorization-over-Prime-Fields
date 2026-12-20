module

public import FactorizationAlgebra.RetainedPrimeBinomialFibre
public import FactorizationAlgebra.NativeFrobeniusDiscovery
public import Mathlib.FieldTheory.Finite.Basic

/-! Executable root and no-root tags on the actual finite residue field.
Zero and nonsplit fibres use dense arithmetic and a power test. A positive
power test invokes a deterministic enumeration of coefficient words.
This enumeration is a finite reference, not a polynomial-bit root solver. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace RetainedResidueRoot
open ExactMonic NativeFrobenius

variable {K : Type} [Field K] {u v d k q : ℕ}

/-- Read a packed canonical representative as a quotient element. -/
noncomputable def value (π : K[X]) (a : Vector K d) : AdjoinRoot π :=
  AdjoinRoot.mk π (poly d (NativeFrobenius.read a))

theorem value_dense (π : K[X]) (a : Vector K d) :
    value π a = AdjoinRoot.mk π (denseCertificatePolynomial a.get) := by
  unfold value
  congr 1
  ext j
  rw [coeff_poly,denseCertificatePolynomial_coeff,denseCertificateRead]
  by_cases hj : j < d <;> simp [NativeFrobenius.read,hj]
  rfl

theorem value_pack (π : K[X]) (a : Fin d → K) :
    value π (Vector.ofFn a) = AdjoinRoot.mk π (denseCertificatePolynomial a) := by
  rw [value_dense]
  congr 2
  funext j
  change (Vector.ofFn a)[j.val] = a j
  simp

theorem value_dense_bijective (π : K[X]) (hm : π.Monic) :
    Function.Bijective (fun a : Fin π.natDegree → K => AdjoinRoot.mk π (denseCertificatePolynomial a)) := by
  constructor
  · intro a b hab
    have H := (eq_image_iff π hm (NativeFrobenius.read (Vector.ofFn a))
      (NativeFrobenius.read (Vector.ofFn b))).mp (by
        change value π (Vector.ofFn a) = value π (Vector.ofFn b)
        simpa only [value_pack] using hab)
    funext j
    simpa [NativeFrobenius.read,j.isLt] using H j.val j.isLt
  · intro x
    let a := fun i : Fin π.natDegree => (AdjoinRoot.modByMonicHom hm x).coeff i.val
    refine ⟨a,?_⟩
    have E : denseCertificatePolynomial a = AdjoinRoot.modByMonicHom hm x := by
      ext i
      rw [denseCertificatePolynomial_coeff,denseCertificateRead]
      by_cases hi : i < π.natDegree
      · simp [hi,a]
      · rw [dite_eq_right hi]
        obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective x
        rw [← hp,AdjoinRoot.modByMonicHom_mk hm]
        have H := degree_modByMonic_lt p hm
        rw [degree_eq_natDegree hm.ne_zero,degree_lt_iff_coeff_zero] at H
        exact (H i (Nat.le_of_not_gt hi)).symm
    change AdjoinRoot.mk π (denseCertificatePolynomial a) = x
    rw [E,AdjoinRoot.mk_leftInverse hm]

/-- `d` is the modulus degree; use the existing materialized monic reducer. -/
def radicand (d : ℕ) (base : Fin u → K) (f : Fin v → K) : Vector K d :=
  reducePacked d (denseCertificateRead base) v (pack (d+v) (denseCertificateRead f))

theorem value_radicand (π : K[X]) (hm : π.Monic) (base : Fin u → K)
    (hb : denseCertificatePolynomial base = π) (f : Fin v → K) :
    value π (radicand π.natDegree base f) = AdjoinRoot.mk π (denseCertificatePolynomial f) := by
  have E : denseCertificateRead base = π.coeff := by
    funext i
    rw [← hb,denseCertificatePolynomial_coeff]
  rw [radicand,E,reducePacked_pack]
  change image π (pack π.natDegree (reduce π.natDegree π.coeff v (denseCertificateRead f))) = _
  rw [image_pack,reduce_image π hm]
  congr 1
  ext i
  rw [coeff_poly,denseCertificatePolynomial_coeff]
  by_cases hv : i < v
  · simp [show i < π.natDegree+v by omega]
  · simp [denseCertificateRead,hv]

/-- Compute a representative power with a fixed-width multiplication after each product. -/
def power (base : Fin u → K) (a : Vector K d) (e : ℕ) : Vector K d :=
  binaryPowerWith (NativeFrobenius.one d) a (NativeFrobenius.mul (denseCertificateRead base)) e

theorem value_power (π : K[X]) (hm : π.Monic) (hd : 0 < π.natDegree)
    (base : Fin u → K) (hb : denseCertificatePolynomial base = π)
    (a : Vector K π.natDegree) (e : ℕ) : value π (power base a e) = value π a ^ e := by
  have E : denseCertificateRead base = π.coeff := by
    funext i
    rw [← hb,denseCertificatePolynomial_coeff]
  rw [power,E]
  exact binaryPowerWith_image _ _ _ (image π) (image_one π hd) (image_mul π hm) e

/-- Exact, executable equality of canonical representatives. -/
def same [DecidableEq K] (a b : Vector K d) : Bool :=
  eqVec d (NativeFrobenius.read a) (NativeFrobenius.read b)

theorem same_iff [DecidableEq K] (π : K[X]) (hm : π.Monic)
    (a b : Vector K π.natDegree) : same a b = true ↔ value π a = value π b :=
  (eqVec_true _ _ _).trans (eq_image_iff π hm _ _).symm

theorem value_zero (π : K[X]) : value π (pack d (fun _ => 0)) = 0 := by
  rw [value_dense]
  have H : (pack d (fun _ : ℕ => (0 : K))).get = fun _ => 0 := by
    funext j
    change (pack d (fun _ : ℕ => (0 : K)))[j.val] = 0
    simp [pack]
  rw [H]
  simp [denseCertificatePolynomial]

/-- Deterministic reference search of the coefficient words. The recursion
only extends a pending prefix; it never constructs the whole residue field. -/
def search (alphabet : List K) : (d : ℕ) → ((Fin d → K) → Bool) → Option (Fin d → K)
  | 0, test => if test Fin.elim0 then some Fin.elim0 else none
  | d+1, test => alphabet.findSome? fun a =>
      (search alphabet d fun f => test (Fin.cons a f)).map (Fin.cons a)

omit [Field K] in
theorem search_sound (alphabet : List K) (d : ℕ) (test : (Fin d → K) → Bool)
    (w : Fin d → K) (h : search alphabet d test = some w) : test w = true := by
  induction d with
  | zero =>
    rw [search] at h
    by_cases H : test Fin.elim0 = true
    · have h' : (Fin.elim0 : Fin 0 → K) = w := by simpa [H] using h
      rwa [← h']
    · simp [H] at h
  | succ d ih =>
    rw [search,List.findSome?_eq_some_iff] at h
    obtain ⟨xs,a,ys,_,ha,_⟩ := h
    cases H : search alphabet d (fun f => test (Fin.cons a f)) with
    | none => simp [H] at ha
    | some f =>
      have hf : Fin.cons a f = w := by simpa [H] using ha
      rw [← hf]
      exact ih _ f H

omit [Field K] in
theorem search_none (alphabet : List K) (ha : ∀ a : K, a ∈ alphabet) (d : ℕ)
    (test : (Fin d → K) → Bool) (h : search alphabet d test = none) (w : Fin d → K) :
    test w ≠ true := by
  induction d with
  | zero =>
    have E : w = Fin.elim0 := funext (fun z => Fin.elim0 z)
    subst w
    intro H
    simp [search,H] at h
  | succ d ih =>
    rw [search,List.findSome?_eq_none_iff] at h
    have H := h (w 0) (ha _)
    have H' : search alphabet d (fun f => test (Fin.cons (w 0) f)) = none := by
      cases E : search alphabet d (fun f => test (Fin.cons (w 0) f)) <;> simp_all
    have E : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
    simpa only [E] using ih _ H' (Fin.tail w)

/-- Cardinality of the actual residue field, computed from the coefficient
alphabet size and the degree, without enumerating the field. -/
theorem residueCard (π : K[X]) (hm : π.Monic) (alphabet : Fin k → K)
    (ha : Function.Bijective alphabet) : Nat.card (AdjoinRoot π) = k^π.natDegree := by
  let e := Equiv.ofBijective alphabet ha
  let v := Equiv.ofBijective _ (value_dense_bijective π hm)
  rw [← Nat.card_congr v]
  exact (Nat.card_congr (Equiv.piCongrRight fun _ : Fin π.natDegree => e.symm)).trans (by
    simp [Nat.card_eq_fintype_card, Fintype.card_pi])

/-- A nonzero value is a qth power exactly when its `(card-1)/q` power
is one, assuming q divides the size of the multiplicative group. -/
theorem power_gate {E : Type} [Field E] [Fintype E] {q : ℕ} (hq : 0 < q)
    (hdiv : q ∣ Fintype.card E - 1) (a : E) (ha : a ≠ 0) :
    a^((Fintype.card E - 1)/q) = 1 ↔ ∃ z : E, z^q = a := by
  let m := (Fintype.card E - 1)/q
  have hs : q*m = Fintype.card E - 1 := Nat.mul_div_cancel' hdiv
  have hgcard : Nat.card Eˣ = Fintype.card E - 1 := by
    rw [Nat.card_units,Nat.card_eq_fintype_card]
  constructor
  · intro h
    let au : Eˣ := Units.mk0 a ha
    have hau : au^m = 1 := by
      apply Units.ext
      change a^m = 1
      exact h
    obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Eˣ)
    obtain ⟨j,hj⟩ := show au ∈ Submonoid.powers g from mem_powers_iff_mem_zpowers.mpr (hg au)
    change g^j = au at hj
    have he : orderOf g = q*m := (orderOf_eq_card_of_forall_mem_zpowers hg).trans (hgcard.trans hs.symm)
    have hjm : q*m ∣ j*m := by
      rw [← he,orderOf_dvd_iff_pow_eq_one,pow_mul,hj]
      exact hau
    have hm : 0 < m := by
      have H : 1 < Fintype.card E := Fintype.one_lt_card
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,mul_zero] at hs
      omega
    obtain ⟨r,hr⟩ := Nat.dvd_of_mul_dvd_mul_right hm hjm
    refine ⟨(g : E)^r,?_⟩
    rw [← pow_mul,mul_comm r q,← hr]
    have H := congrArg (fun z : Eˣ => (z : E)) hj
    change (g : E)^j = a at H
    exact H
  · rintro ⟨z,hz⟩
    have H : z ≠ 0 := by
      intro H
      exact ha (by rw [← hz,H,zero_pow (Nat.ne_of_gt hq)])
    rw [← hz,← pow_mul,hs]
    exact FiniteField.pow_card_sub_one_eq_one z H

variable [DecidableEq K]

/-- The nonzero residue power criterion on the very packets used by `tag`. -/
theorem dense_gate_exact (q d : ℕ) (hq : 0 < q) (ζ : K) (hζ : IsPrimitiveRoot ζ q)
    (alphabet : Fin k → K) (ha : Function.Bijective alphabet) (base : Fin u → K)
    (hm : (denseCertificatePolynomial base).Monic) (hi : Irreducible (denseCertificatePolynomial base))
    (hd : d = (denseCertificatePolynomial base).natDegree) (f : Fin v → K)
    (hnz : AdjoinRoot.mk (denseCertificatePolynomial base) (denseCertificatePolynomial f) ≠ 0) :
    same (power base (radicand d base f) ((k^d-1)/q)) (NativeFrobenius.one d) = true ↔
      ∃ z : AdjoinRoot (denseCertificatePolynomial base), z^q =
        AdjoinRoot.mk (denseCertificatePolynomial base) (denseCertificatePolynomial f) := by
  subst d
  let π := denseCertificatePolynomial base
  let θ := AdjoinRoot.mk π
  let : Fact (Irreducible π) := ⟨hi⟩
  let ek := Equiv.ofBijective alphabet ha
  let e := (Equiv.piCongrRight (fun _ : Fin π.natDegree => ek)).trans
    (Equiv.ofBijective _ (value_dense_bijective π hm))
  let : Fintype (AdjoinRoot π) := Fintype.ofEquiv _ e
  have hc : Fintype.card (AdjoinRoot π) = k^π.natDegree := by
    rw [← Nat.card_eq_fintype_card]
    exact residueCard π hm alphabet ha
  let η := AdjoinRoot.of π ζ
  have hη : IsPrimitiveRoot η q := hζ.map_of_injective (AdjoinRoot.of π).injective
  let ηu := Units.mk0 η (hη.ne_zero hq.ne')
  have hdiv : q ∣ Fintype.card (AdjoinRoot π) - 1 := by
    have H := orderOf_dvd_natCard ηu
    rw [Nat.card_units,Nat.card_eq_fintype_card] at H
    have Hq : orderOf ηu = q := orderOf_units.symm.trans hη.eq_orderOf.symm
    rwa [Hq] at H
  change same (power base (radicand π.natDegree base f) ((k^π.natDegree-1)/q))
      (NativeFrobenius.one π.natDegree) = true ↔ ∃ z : AdjoinRoot π, z^q = θ (denseCertificatePolynomial f)
  rw [same_iff π hm, value_power π hm hi.natDegree_pos base rfl, value_radicand π hm base rfl, ← hc]
  change _ = image π (NativeFrobenius.one π.natDegree) ↔ _
  rw [image_one π hi.natDegree_pos]
  exact power_gate hq hdiv _ hnz

/-- Use the exact power gate first. Only a positive gate can enumerate
coefficient words; repeated and inert fibres never need to enumerate. -/
def tag (q d : ℕ) (alphabet : Fin k → K) (base : Fin u → K) (f : Fin v → K) :
    PrimeBinomialFibreTag K :=
  let a := radicand d base f
  if same a (pack d fun _ => 0) then .zero
  else if same (power base a ((k^d-1)/q)) (NativeFrobenius.one d) then
    match search ((List.finRange k).map alphabet) d
        (fun w => same (power base (Vector.ofFn w) q) a) with
    | none => .noRoot
    | some w => .root d w
  else .noRoot

/-- The executable search is a root decision and returns a genuine lift.
Its correctness uses no assumed root certificate. -/
theorem tag_accepts (q d : ℕ) (hq : 0 < q) (ζ : K) (hζ : IsPrimitiveRoot ζ q)
    (alphabet : Fin k → K) (ha : Function.Bijective alphabet) (base : Fin u → K)
    (hm : (denseCertificatePolynomial base).Monic) (hi : Irreducible (denseCertificatePolynomial base))
    (hd : d = (denseCertificatePolynomial base).natDegree) (f : Fin v → K) :
    (tag q d alphabet base f).Accepts q (denseCertificatePolynomial base) (denseCertificatePolynomial f) := by
  subst d
  let π := denseCertificatePolynomial base
  let θ := AdjoinRoot.mk π
  let a := radicand π.natDegree base f
  have ha' : value π a = θ (denseCertificatePolynomial f) := value_radicand π hm base rfl f
  have hz : same a (pack π.natDegree fun _ => 0) = true ↔ θ (denseCertificatePolynomial f) = 0 := by
    rw [same_iff π hm,ha',value_zero]
  let test := fun w : Fin π.natDegree → K => same (power base (Vector.ofFn w) q) a
  unfold tag
  dsimp only
  split
  next H => exact hz.mp H
  next H =>
    have hnz : θ (denseCertificatePolynomial f) ≠ 0 := fun h => H (hz.mpr h)
    have Hg := dense_gate_exact q π.natDegree hq ζ hζ alphabet ha base hm hi rfl f hnz
    have ht (w : Fin π.natDegree → K) : test w = true ↔
        (θ (denseCertificatePolynomial w))^q = θ (denseCertificatePolynomial f) := by
      change same (power base (Vector.ofFn w) q) a = true ↔ _
      rw [same_iff π hm, value_power π hm hi.natDegree_pos base rfl, value_pack,ha']
    split
    next G =>
      obtain ⟨z,hz'⟩ := Hg.mp G
      obtain ⟨w,hw⟩ := (value_dense_bijective π hm).2 z
      have hw' : test w = true := (ht w).mpr (by change θ (denseCertificatePolynomial w) = z at hw; rwa [hw])
      have hAll (x : K) : x ∈ (List.finRange k).map alphabet := by
        obtain ⟨i,rfl⟩ := ha.2 x
        exact List.mem_map.mpr ⟨i, List.mem_finRange _,rfl⟩
      split
      next hs => exact (search_none _ hAll _ test hs w hw').elim
      next r hs => exact ⟨hnz,(ht r).mp (search_sound _ _ test r hs)⟩
    next G => exact fun z hz' => G (Hg.mpr ⟨z,hz'⟩)

/-- Enumerate one coefficient of the prime field by its usual numeral. -/
def primeAlphabet (p : ℕ) [Fact p.Prime] (i : Fin p) : ZMod p := (i.val : ZMod p)

omit [Field K] [DecidableEq K] in
theorem primeAlphabet_bijective (p : ℕ) [Fact p.Prime] : Function.Bijective (primeAlphabet p) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  constructor
  · intro i j h
    apply Fin.ext
    have H := congrArg ZMod.val h
    simpa only [primeAlphabet,ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] using H
  · intro x
    exact ⟨⟨x.val,ZMod.val_lt x⟩,ZMod.natCast_zmod_val x⟩

end RetainedResidueRoot

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q k v : ℕ}

/-- The downstairs polynomial and the actual signed rows indexed by the
order of the *computed* factors. No residue-root tag is an input. -/
structure RetainedResidueSlot (K : Type) where
  baseWidth : ℕ
  base : Fin baseWidth → K
  degree : ℕ
  signed : ℕ → ℤ

def RetainedResidueSlot.compile (s : RetainedResidueSlot K) (q : ℕ)
    (alphabet : Fin k → K) (f : Fin v → K) : RetainedPrimeBinomialInput K q :=
  ⟨s.baseWidth,s.base,RetainedResidueRoot.tag q s.degree alphabet s.base f,fun i => s.signed i.val⟩

structure RetainedResidueSlot.Valid (s : RetainedResidueSlot K) : Prop where
  monic : (denseCertificatePolynomial s.base).Monic
  irreducible : Irreducible (denseCertificatePolynomial s.base)
  degree : s.degree = (denseCertificatePolynomial s.base).natDegree

theorem RetainedResidueSlot.compile_valid (s : RetainedResidueSlot K) (hs : s.Valid)
    (hq : 0 < q) (ζ : K) (hζ : IsPrimitiveRoot ζ q) (alphabet : Fin k → K)
    (ha : Function.Bijective alphabet) (f : Fin v → K) (hf : denseCertificatePolynomial f = F) :
    (s.compile q alphabet f).Valid F := by
  refine ⟨hs.monic,hs.irreducible,?_⟩
  rw [← hf]
  exact RetainedResidueRoot.tag_accepts q s.degree hq ζ hζ alphabet ha s.base hs.monic hs.irreducible hs.degree f

structure RetainedResidueSuite (K : Type) (q : ℕ) where
  count : ℕ
  slots : Fin count → RetainedResidueSlot K
  req : Fin q → ℤ

def RetainedResidueSuite.compile (A : RetainedResidueSuite K q)
    (alphabet : Fin k → K) (f : Fin v → K) : RetainedPrimeBinomialSuite K q :=
  ⟨A.count,fun i => (A.slots i).compile q alphabet f,A.req⟩

section Actual

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q

variable {d : ℕ} (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
variable (hp : Nat.Prime q) (alphabet : Fin k → K) (ha : Function.Bijective alphabet)
variable (f : Fin v → K) (hf : denseCertificatePolynomial f = F)

/-- Authentication of geometric inputs, not arithmetic outcomes: the
outcome certificate for every slot is now constructed internally. -/
def RetainedResidueSuite.Authentic (A : RetainedResidueSuite K q) (W : SplitCoverDivisor F q) : Prop :=
  ∃ hbase : ∀ i, (A.slots i).Valid,
    Function.Injective (fun i => denseCertificatePolynomial (A.slots i).base) ∧
    (∀ p ∈ (preparedPrincipalFinite W).support,
      ∃ i, affinePrimeBasePolynomial p = denseCertificatePolynomial (A.slots i).base) ∧
    A.req = preparedPrincipalInfinity W ∧
    ∀ i j, (A.slots i).signed j.val = preparedPrincipalFinite W
      ((RetainedPrimeBinomialInput.Valid.certified ((A.slots i).compile q alphabet f)
        (RetainedResidueSlot.compile_valid (A.slots i) (hbase i) hp.pos D.zeta hz alphabet ha f hf)
        hp D.zeta hz f hf).place D hz hq hF j)

theorem RetainedResidueSuite.Authentic.toBinomial (A : RetainedResidueSuite K q) (W : SplitCoverDivisor F q)
    (hA : RetainedResidueSuite.Authentic D hz hq hF hp alphabet ha f hf A W) :
    RetainedPrimeBinomialSuite.Authentic D hz hq hF hp f hf (A.compile alphabet f) W := by
  obtain ⟨hbase,hinj,hcov,hreq,hsign⟩ := hA
  exact ⟨fun i => RetainedResidueSlot.compile_valid (A.slots i) (hbase i) hp.pos D.zeta hz alphabet ha f hf,
    hinj,hcov,hreq,hsign⟩

/-- Actual retained runner with residue-field arithmetic in place of supplied
root outcomes. Only the coefficient alphabet and represented geometric data
are passed in. -/
def runRetainedJointFromResidueData (d : ℕ) (ζ : K) (alphabet : Fin k → K) (f : Fin v → K)
    (A : ℕ → RetainedResidueSuite K q) (N : ℕ) :
    Option (JointRetainedSelected (fun t => (((A t).compile alphabet f).fibres ζ f).signedInput.compile.level f)) :=
  runRetainedJointFromBinomialTags d ζ f (fun t => (A t).compile alphabet f) N

theorem runRetainedJointFromResidueData_exact
    (N : ℕ) (divisors : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q)
    (hW : splitCoverDivisorDegree Wlast = 0)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
       principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
         coverPrincipalFinsupp D (correction t))
    (Cval Bval : ℕ → Lˣ) (Crows Brows : ℕ → CorrectionRows K)
    (hC : ∀ t, correctionRowValue F q (Crows t) = (Cval t : L))
    (hB : ∀ t, correctionRowValue F q (Brows t) = (Bval t : L))
    (A : ℕ → RetainedResidueSuite K q)
    (auth : ∀ t < N, RetainedResidueSuite.Authentic D hz hq hF hp alphabet ha f hf (A t)
      (preparedS2Target D (retainedPrincipalTarget D N divisors Wlast) Cval Bval t)) :
    let Z := retainedPrincipalTarget D N divisors Wlast
    let T := preparedS2Target D Z Cval Bval
    let out := runRetainedJointFromResidueData d D.zeta alphabet f A N
    (out = none ↔ ∀ t < N, ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) ∧
    (∀ v, out = some v →
      let r := retainedJointRows Crows Brows v
      let p := retainedCircuitRows F q r
      v.1 < N ∧ p.num ≠ 0 ∧ p.den ≠ 0 ∧
        (∃ g h : Lˣ, correctionRowValue F q r.sectionFunction = (g : L) ∧
          coverPrincipalFinsupp D g = T v.1 ∧
          h = PrincipalCircuit.principalCorrection (Cval v.1) (Bval v.1) g ∧
          retainedCorrectionValue F q r = (h : L) ∧ coverPrincipalFinsupp D h = Z v.1) ∧
        ∀ t, v.1 < t → t < N → ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) :=
  runRetainedJointFromBinomialTags_exact D hz hq hF hp f hf N divisors Wlast hW correction hD Cval Bval
    Crows Brows hC hB (fun t => (A t).compile alphabet f)
    (fun t ht => RetainedResidueSuite.Authentic.toBinomial D hz hq hF hp alphabet ha f hf (A t) _ (auth t ht))

end Actual
end PrimeFieldFactorization.RiemannRoch
