import FactorizationAlgebra.ConductorRayComplement
import Mathlib.Algebra.Polynomial.Reverse

namespace PrimeFieldFactorization.ConductorRayDenominator

open Polynomial ExactMonic CyclotomicReferenceInput ConductorPrimaryProduct
open scoped BigOperators

/-- The already known interior terms of the next reverse coefficient. -/
def cross {A : Type*} (o : CoeffOps A) (a : Nat → A) (i : Nat) : A :=
  ((List.range i).map fun j => o.mul (a (j+1)) (a (i-j))).foldr o.add o.zero

/-- From constant coefficient 1 in the reversed basis, append exactly
    one next coefficient, dividing only by the supplied verified half. -/
def reverseBuild {A : Type*} (o : CoeffOps A) (half : A) (d : Nat → A) :
    Nat → Nat → A
  | 0 => fun i => if i = 0 then o.one else o.zero
  | k+1 =>
      let a := reverseBuild o half d k
      let fresh := o.mul half (o.sub (d (k+1)) (cross o a k))
      fun i => if i = k+1 then fresh else a i

theorem reverseBuild_congr {A : Type*} (o : CoeffOps A) (half : A) (d e : Nat → A)
    (n : Nat) (h : ∀ i ≤ n, d i = e i) :
    reverseBuild o half d n = reverseBuild o half e n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have he := ih (fun i hi => h i (by omega))
    simp only [reverseBuild,he,h (k+1) le_rfl]

def upper {A : Type*} (o : CoeffOps A) {n : Nat} (D : Fin (2*n+1) → A) (i : Nat) : A :=
  cut o D (2*n-i)

/-- Read the computed reverse coefficients back in the unchanged monic basis. -/
def candidate {A : Type*} (o : CoeffOps A) (half : A) {n : Nat}
    (D : Fin (2*n+1) → A) : Fin n → A :=
  let a := reverseBuild o half (upper o D) n
  fun i => a (n-i.val)

theorem candidate_congr_upper {A : Type*} (o : CoeffOps A) (half : A) {n : Nat}
    (D E : Fin (2*n+1) → A) (h : ∀ i ≤ n, upper o D i = upper o E i) :
    candidate o half D = candidate o half E := by
  unfold candidate
  rw [reverseBuild_congr o half _ _ n h]

theorem cross_read {A R : Type*} [CommRing R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (a : Nat → A) (i : Nat) :
    m.read (cross o a i) = ∑ j ∈ Finset.range i, m.read (a (j+1)) * m.read (a (i-j)) := by
  simp only [cross,fold_add_read m,List.map_map,Function.comp_def,m.mul_spec]
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range]

/-- For monic Q the constant of reverse Q is 1, so the two boundary
    terms contribute 2 times the next coefficient even with zero divisors. -/
theorem square_reverse_coeff {R : Type*} [CommRing R] [Nontrivial R]
    (Q : R[X]) (hQ : Q.Monic) (i : Nat) :
    (Q*Q).reverse.coeff (i+1) = 2*Q.reverse.coeff (i+1) +
      ∑ j ∈ Finset.range i, Q.reverse.coeff (j+1) * Q.reverse.coeff (i-j) := by
  rw [reverse_mul (by simp [hQ.leadingCoeff]),coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ,Finset.sum_range_succ']
  simp only [Nat.sub_self,Nat.sub_zero,coeff_zero_reverse,hQ.leadingCoeff,one_mul,mul_one]
  have hj : ∀ j ∈ Finset.range i, i+1-(j+1) = i-j := by
    intro j _
    omega
  rw [Finset.sum_congr rfl (fun j hj' => by rw [hj j hj'])]
  ring

theorem reverseBuild_spec {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (half : A) (hh : m.read half + m.read half = 1)
    (d : Nat → A) (Q : R[X]) (hQ : Q.Monic) (n : Nat)
    (hd : ∀ j ≤ n, m.read (d j) = (Q*Q).reverse.coeff j) :
    ∀ i ≤ n, m.read (reverseBuild o half d n i) = Q.reverse.coeff i := by
  induction n with
  | zero =>
    intro i hi
    have hi0 : i=0 := by omega
    subst i
    simp [reverseBuild,m.one_spec,hQ.leadingCoeff]
  | succ k ih =>
    have hk := ih (fun j hj => hd j (by omega))
    intro i hi
    by_cases h : i=k+1
    · subst i
      simp only [reverseBuild,ite_eq_left rfl]
      rw [m.mul_spec,m.sub_spec,hd _ le_rfl,square_reverse_coeff Q hQ,cross_read]
      have hCross : (∑ j ∈ Finset.range k,
          m.read (reverseBuild o half d k (j+1)) * m.read (reverseBuild o half d k (k-j))) =
          ∑ j ∈ Finset.range k, Q.reverse.coeff (j+1) * Q.reverse.coeff (k-j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [hk _ (by omega),hk _ (by omega)]
      rw [hCross,add_sub_cancel_right]
      calc
        _ = (m.read half + m.read half) * Q.reverse.coeff (k+1) := by ring
        _ = _ := by rw [hh,one_mul]
    · simp only [reverseBuild,ite_eq_right h]
      exact hk i (by omega)

def fullMonic {A : Type*} (o : CoeffOps A) {n : Nat} (t : Fin n → A) : Fin (n+1) → A :=
  fun i => monicCoeffs o n t i.val

theorem fullMonic_read {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {n : Nat} (t : Fin n → A) :
    readVector m (fullMonic o t) = tailPoly m t := by
  ext i
  rw [coeff_readVector]
  by_cases hi : i < n+1
  · rw [dite_eq_left hi]
    exact tailPoly_coeff m t i
  · rw [dite_eq_right hi,coeff_eq_zero_of_natDegree_lt]
    rw [tailPoly_degree]
    omega

/-- The entire original denominator is checked, including the low half
    which the reconstruction did not use. -/
def squareFlag {A : Type*} (o : CoeffOps A) {n : Nat}
    (D : Fin (2*n+1) → A) (t : Fin n → A) : Bool :=
  let f := fullMonic o t
  (List.finRange (2*n+1)).all fun i => o.eq (convolution o f f i.val) (D i)

theorem squareFlag_exact {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) {n : Nat} (D : Fin (2*n+1) → A) (t : Fin n → A) :
    squareFlag o D t = true ↔ readVector m D = tailPoly m t * tailPoly m t := by
  have hcoeff (i : Nat) : m.read (convolution o (fullMonic o t) (fullMonic o t) i) =
      (tailPoly m t * tailPoly m t).coeff i := by
    rw [convolution_read,productCoeffs_spec]
    change (readVector m (fullMonic o t)*readVector m (fullMonic o t)).coeff i = _
    rw [fullMonic_read]
  have hdeg : (tailPoly m t * tailPoly m t).natDegree = 2*n := by
    rw [natDegree_mul' (by simp [(tailPoly_monic m t).leadingCoeff]),tailPoly_degree]
    omega
  simp only [squareFlag,List.all_eq_true,List.mem_finRange,true_implies,m.eq_spec,hcoeff]
  constructor
  · intro h
    ext i
    rw [coeff_readVector]
    by_cases hi : i < 2*n+1
    · rw [dite_eq_left hi]
      exact (h ⟨i,hi⟩).symm
    · rw [dite_eq_right hi,coeff_eq_zero_of_natDegree_lt]
      omega
  · intro h i
    rw [← h,coeff_readVector,dite_eq_left i.isLt]

theorem candidate_of_square {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (hm : Function.Injective m.read)
    (half : A) (hh : m.read half + m.read half = 1) {n : Nat}
    (D : Fin (2*n+1) → A) (t : Fin n → A)
    (hD : readVector m D = tailPoly m t * tailPoly m t) :
    candidate o half D = t := by
  let Q := tailPoly m t
  have hQ : Q.Monic := tailPoly_monic m t
  have hdeg : (Q*Q).natDegree = 2*n := by
    rw [natDegree_mul' (by simp [hQ.leadingCoeff])]
    change (tailPoly m t).natDegree + (tailPoly m t).natDegree = _
    rw [tailPoly_degree]
    omega
  have hd : ∀ j ≤ n, m.read (upper o D j) = (Q*Q).reverse.coeff j := by
    intro j hj
    rw [coeff_reverse,hdeg,revAt_le (by omega),← hD,coeff_readVector,upper,cut_read]
  funext i
  apply hm
  change m.read (reverseBuild o half (upper o D) n (n-i.val)) = _
  rw [reverseBuild_spec m half hh _ Q hQ n hd _ (by omega),coeff_reverse]
  change ((tailPoly m t).coeff (revAt (tailPoly m t).natDegree (n-i.val))) = _
  rw [tailPoly_degree,revAt_le (by omega),show n-(n-i.val) = i.val by omega,← tailPoly_coeff]
  simp [monicCoeffs,cut,i.isLt,i.isLt.ne]

def recover {A : Type*} (o : CoeffOps A) (half : A) {n : Nat}
    (D : Fin (2*n+1) → A) : Option (Fin n → A) :=
  if o.eq (o.add half half) o.one = true then
    let t := candidate o half D
    if squareFlag o D t = true then some t else none
  else none

/-- Exact, complete fixed-width monic recovery for this supplied denominator. -/
theorem recover_exact {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (hm : Function.Injective m.read)
    (half : A) {n : Nat} (D : Fin (2*n+1) → A) (t : Fin n → A) :
    recover o half D = some t ↔ m.read half + m.read half = 1 ∧
      readVector m D = tailPoly m t * tailPoly m t := by
  have hh : o.eq (o.add half half) o.one = true ↔ m.read half + m.read half = 1 := by
    rw [m.eq_spec,m.add_spec,m.one_spec]
  unfold recover
  by_cases he : o.eq (o.add half half) o.one = true
  · rw [ite_eq_left he]
    dsimp only
    by_cases hs : squareFlag o D (candidate o half D) = true
    · rw [ite_eq_left hs]
      constructor
      · intro ht
        rw [← Option.some.inj ht]
        exact ⟨hh.mp he,(squareFlag_exact m _ _).mp hs⟩
      · rintro ⟨_,hD⟩
        exact congrArg some (candidate_of_square m hm half (hh.mp he) D t hD)
    · rw [ite_eq_right hs]
      constructor
      · intro h
        cases h
      · rintro ⟨hhalf,hD⟩
        have ht := candidate_of_square m hm half hhalf D t hD
        exact (hs (ht.symm ▸ (squareFlag_exact m D t).mpr hD)).elim
  · rw [ite_eq_right he]
    simp [show ¬ (m.read half + m.read half = 1) from mt hh.mpr he]

theorem reject_same_upper {A R : Type*} [CommRing R] [Nontrivial R] {o : CoeffOps A}
    (m : CoeffModel (R := R) o) (hm : Function.Injective m.read)
    (half : A) (hh : m.read half + m.read half = 1) {n : Nat}
    (D E : Fin (2*n+1) → A) (t : Fin n → A)
    (hD : readVector m D = tailPoly m t * tailPoly m t)
    (hE : readVector m E ≠ readVector m D)
    (hu : ∀ i ≤ n, upper o D i = upper o E i) :
    recover o half E = none := by
  cases h : recover o half E with
  | none => rfl
  | some v =>
    obtain ⟨_,hs⟩ := (recover_exact m hm half E v).mp h
    have ht := candidate_of_square m hm half hh D t hD
    have hv := candidate_of_square m hm half hh E v hs
    have he := candidate_congr_upper o half D E hu
    have eq : v = t := hv.symm.trans (he.symm.trans ht)
    rw [eq] at hs
    exact (hE (hs.trans hD.symm)).elim

/-- Literal coefficient 1/2 written in the original prime-field,
    cyclotomic, and Hilbert bases. The recover guard checks its value. -/
def halfWord {p h : Nat} (P : Packet p) : Hilbert p P.degree (h+1) :=
  constantVec (cycloOps P) (h+1) (constantVec (baseOps (ZMod p)) P.degree ((2 : ZMod p)⁻¹))

theorem halfWord_exact {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (hp : p ≠ 2) :
    (hilbertModel P H t).read (halfWord (h := h) P) +
      (hilbertModel P H t).read (halfWord (h := h) P) = 1 := by
  let _ : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
  let v : ZMod p := 2⁻¹
  let C := cycloModel P H
  have hc : C.read (constantVec (baseOps (ZMod p)) P.degree v) = AdjoinRoot.of P.modulus v :=
    sizedModel_constant (baseModel (ZMod p)) P.modulus (monicPoly_monic P.tail) P.degree
      (monicPoly_degree P.tail) H.positive _ (fun i => (monicPoly_coeff P.tail i).symm) v
  have hb : (hilbertModel P H t).read (halfWord (h := h) P) =
      AdjoinRoot.of (hilbertPoly P H t) (AdjoinRoot.of P.modulus v) := by
    have hh := tailModel_constant C (Nat.succ_pos h) (hilbertTail P t)
      (constantVec (baseOps (ZMod p)) P.degree v)
    rw [hc] at hh
    exact hh
  have hn : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast hz)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h1 | h2
    · exact (Fact.out : Nat.Prime p).ne_one h1
    · exact hp h2
  have hv : v+v=1 := by
    change (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1
    rw [← two_mul,mul_inv_cancel₀ hn]
  rw [hb,← map_add,← map_add,hv,map_one,map_one]

/-- Supply the represented normalized-map denominator, not a second
    torsion tail. Action/seed words are still separate certificates. -/
structure DenominatorSeed (p d h : Nat) where
  degreePred : Nat
  denominator : Fin (2*(degreePred+1)+1) → Hilbert p d h
  image : Fin (degreePred+1) → Hilbert p d h
  eigenunit : Fin (degreePred+1) → Hilbert p d h
  inverse : Fin (degreePred+1) → Hilbert p d h

def recoverSeed {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (D : DenominatorSeed p P.degree (h+1)) :
    Option (ConductorRayComplement.Seed p P.degree (h+1)) :=
  (recover (hilbertOps P t) (halfWord P) D.denominator).map
    fun f => ⟨D.degreePred,f,D.image,D.eigenunit,D.inverse⟩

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

theorem recoverSeed_of_square {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (hp : p ≠ 2) (D : DenominatorSeed p P.degree (h+1))
    (f : Fin (D.degreePred+1) → Hilbert p P.degree (h+1))
    (hD : readVector (hilbertModel P H t) D.denominator =
      tailPoly (hilbertModel P H t) f * tailPoly (hilbertModel P H t) f) :
    recoverSeed P t D = some ⟨D.degreePred,f,D.image,D.eigenunit,D.inverse⟩ := by
  let _ : Nontrivial (AdjoinRoot (hilbertPoly P H t)) := hilbertPositive P H t
  have h := (recover_exact (hilbertModel P H t) (hilbertModel_injective P H t)
    (halfWord P) D.denominator f).mpr ⟨halfWord_exact P H t hp,hD⟩
  rw [recoverSeed,h]
  rfl

/-- Only the recovered tail goes into the compiled ray and its existing
    scalar projection; the caller never provides a duplicate tail. -/
def produceProjected {p h : Nat} (P : Packet p) (t : Fin (h+1) → ZMod p)
    (r m k : Nat) (D : DenominatorSeed p P.degree (h+1)) :
    Option (RayInput p P.degree (h+1) × Hilbert p P.degree (h+1)) :=
  (recoverSeed P t D).bind (ConductorRayComplement.produceProjected P t r m k)

theorem produceProjected_exact {p r h : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (t : Fin (h+1) → ZMod p) (hp : p ≠ 2) (m k : Nat) (D : DenominatorSeed p P.degree (h+1))
    (R : RayInput p P.degree (h+1)) (b : Hilbert p P.degree (h+1)) :
    produceProjected P t r m k D = some (R,b) ↔
      ∃ (f : Fin (D.degreePred+1) → Hilbert p P.degree (h+1)),
        readVector (hilbertModel P H t) D.denominator =
          tailPoly (hilbertModel P H t) f * tailPoly (hilbertModel P H t) f ∧
        ConductorRayComplement.produceProjected P t r m k
          ⟨D.degreePred,f,D.image,D.eigenunit,D.inverse⟩ = some (R,b) := by
  let _ : Nontrivial (AdjoinRoot (hilbertPoly P H t)) := hilbertPositive P H t
  rw [produceProjected,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨d,hd,hR⟩
    rw [recoverSeed,Option.map_eq_some_iff] at hd
    obtain ⟨f,hf,rfl⟩ := hd
    exact ⟨f,((recover_exact (hilbertModel P H t) (hilbertModel_injective P H t)
      (halfWord P) D.denominator f).mp hf).2,hR⟩
  · rintro ⟨f,hf,hR⟩
    exact ⟨_,recoverSeed_of_square P H t hp D f hf,hR⟩

end PrimeFieldFactorization.ConductorRayDenominator
