import FactorizationAlgebra.ConductorClassEquiv
import Mathlib.Data.Int.GCD

namespace PrimeFieldFactorization.ConductorClassMultiply

open ConductorCMOrder ConductorPrincipalWords ConductorIdealTrace ConductorReducedForm
  ConductorGaussReduce ConductorIdealClass QuadraticConductorBatch
open SharedCMWitness (discriminantSize)
open scoped NumberField nonZeroDivisors

def wordSpan (xs : List IntPair) : Submodule ℤ IntPair :=
  Submodule.span ℤ {w | w ∈ xs}

private theorem word_mem {xs : List IntPair} {w : IntPair} (h : w ∈ xs) :
    w ∈ wordSpan xs := Submodule.subset_span h

private theorem pair_span (p q w : IntPair) :
    w ∈ wordSpan (words (p,q)) ↔ ∃ m n : Int, m • p+n • q = w := by
  have he : {z | z ∈ words (p,q)} = ({p,q} : Set IntPair) := by
    ext z
    simp [words]
  rw [wordSpan,he,Submodule.mem_span_pair]

/-- Retain a Bézout *vector*, not just its coordinate gcd. -/
def gcdVector (phi : IntPair →ₗ[ℤ] ℤ) : List IntPair → IntPair
  | [] => 0
  | w :: ws =>
    let v := gcdVector phi ws
    Int.gcdA (phi w) (phi v) • w + Int.gcdB (phi w) (phi v) • v

theorem gcdVector_mem (phi : IntPair →ₗ[ℤ] ℤ) (xs : List IntPair) :
    gcdVector phi xs ∈ wordSpan xs := by
  induction xs with
  | nil => exact (wordSpan []).zero_mem
  | cons w ws ih =>
    have hv : gcdVector phi ws ∈ wordSpan (w::ws) :=
      (Submodule.span_mono (by intro x hx; exact List.mem_cons_of_mem _ hx)) ih
    exact (wordSpan _).add_mem ((wordSpan _).smul_mem _ (word_mem (by simp)))
      ((wordSpan _).smul_mem _ hv)

theorem gcdVector_cons (phi : IntPair →ₗ[ℤ] ℤ) (w : IntPair) (ws : List IntPair) :
    phi (gcdVector phi (w::ws)) = (Int.gcd (phi w) (phi (gcdVector phi ws)) : Int) := by
  simp only [gcdVector,map_add,map_smul,smul_eq_mul]
  have h := Int.gcd_eq_gcd_ab (phi w) (phi (gcdVector phi ws))
  linear_combination -h

theorem gcdVector_nonneg (phi : IntPair →ₗ[ℤ] ℤ) (xs : List IntPair) :
    0 ≤ phi (gcdVector phi xs) := by
  cases xs
  · simp [gcdVector]
  · rw [gcdVector_cons]
    positivity

theorem gcdVector_dvd (phi : IntPair →ₗ[ℤ] ℤ) (xs : List IntPair)
    (w : IntPair) (hw : w ∈ xs) : phi (gcdVector phi xs) ∣ phi w := by
  induction xs with
  | nil => simp at hw
  | cons v vs ih =>
    rw [gcdVector_cons]
    rcases List.mem_cons.mp hw with rfl|hm
    · exact Int.gcd_dvd_left _ _
    · exact (Int.gcd_dvd_right _ _).trans (ih hm)

/-- Clear a second coordinate by one explicitly divided multiple. -/
def clearAt (w x : IntPair) : IntPair := x-(x.2/w.2) • w

private theorem clearAt_snd (w x : IntPair) (h : w.2∣x.2) : (clearAt w x).2=0 := by
  change x.2-(x.2/w.2)*w.2=0
  rw [Int.ediv_mul_cancel h,sub_self]

def secondGcd (xs : List IntPair) : IntPair := gcdVector (LinearMap.snd ℤ ℤ ℤ) xs

def cleared (xs : List IntPair) : List IntPair := xs.map (clearAt (secondGcd xs))

def firstGcd (xs : List IntPair) : IntPair := gcdVector (LinearMap.fst ℤ ℤ ℤ) (cleared xs)

/-- Actual triangular generator computes two gcd vectors, retaining both
coordinates of the second vector. Nothing supplies the resulting basis. -/
def triangularize (xs : List IntPair) : Two := (firstGcd xs,secondGcd xs)

private theorem cleared_in_span (xs : List IntPair) (w : IntPair) (hw : w ∈ cleared xs) :
    w ∈ wordSpan xs := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact (wordSpan xs).sub_mem (word_mem hv)
    ((wordSpan xs).smul_mem _ (gcdVector_mem _ _))

private theorem cleared_second_zero (xs : List IntPair) (w : IntPair) (hw : w ∈ cleared xs) :
    w.2=0 := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
  exact clearAt_snd _ _ (gcdVector_dvd (LinearMap.snd ℤ ℤ ℤ) xs v hv)

theorem triangularize_shape (xs : List IntPair) :
    (triangularize xs).1.2=0 ∧ 0≤(triangularize xs).1.1 ∧ 0≤(triangularize xs).2.2 := by
  have hl : wordSpan (cleared xs) ≤ LinearMap.ker (LinearMap.snd ℤ ℤ ℤ) :=
    Submodule.span_le.mpr (fun x hx => LinearMap.mem_ker.mpr (cleared_second_zero xs x hx))
  exact ⟨LinearMap.mem_ker.mp (hl (gcdVector_mem _ _)),
    gcdVector_nonneg (LinearMap.fst ℤ ℤ ℤ) (cleared xs),
    gcdVector_nonneg (LinearMap.snd ℤ ℤ ℤ) xs⟩

theorem triangularize_span (xs : List IntPair) :
    wordSpan (words (triangularize xs)) = wordSpan xs := by
  let v := firstGcd xs
  let w := secondGcd xs
  let ys := cleared xs
  let S := wordSpan (words (triangularize xs))
  have hv : v ∈ S := word_mem (by simp [words,triangularize,v])
  have hw : w ∈ S := word_mem (by simp [words,triangularize,w])
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    change x ∈ words (triangularize xs) at hx
    simp only [words,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · have hle : wordSpan (cleared xs) ≤ wordSpan xs :=
        Submodule.span_le.mpr (fun z hz => cleared_in_span xs z hz)
      exact hle (gcdVector_mem _ _)
    · exact gcdVector_mem _ _
  · apply Submodule.span_le.mpr
    intro x hx
    have hm : clearAt w x ∈ ys := List.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨m,he⟩ := gcdVector_dvd (LinearMap.fst ℤ ℤ ℤ) ys (clearAt w x) hm
    have hh : m • v = clearAt w x := by
      apply Prod.ext
      · change m*v.1 = (clearAt w x).1
        exact (mul_comm _ _).trans he.symm
      · change m*v.2 = (clearAt w x).2
        have h0 : v.2 = 0 := (triangularize_shape xs).1
        rw [h0,cleared_second_zero xs _ hm,mul_zero]
    have hsum : m • v+(x.2/w.2) • w = x := by
      rw [hh]
      exact sub_add_cancel _ _
    exact hsum ▸ S.add_mem (S.smul_mem _ hv) (S.smul_mem _ hw)

/-! The raw product lattice of two valid forms is stable under ω. -/

def mulRight (T N : Nat) (q : IntPair) : IntPair →ₗ[ℤ] IntPair where
  toFun p := mulWord T N p q
  map_add' x y := by
    apply Prod.ext <;> simp [mulWord] <;> ring
  map_smul' n x := by
    apply Prod.ext <;> simp [mulWord] <;> ring

private theorem left_span_mul (T N : Nat) (xs ys : List IntPair) (q : IntPair) (hq : q ∈ ys)
    (x : IntPair) (hx : x ∈ wordSpan xs) :
    mulWord T N x q ∈ wordSpan (mulWords T N xs ys) := by
  have he : wordSpan xs ≤ (wordSpan (mulWords T N xs ys)).comap (mulRight T N q) :=
    Submodule.span_le.mpr (fun v hv => word_mem
      (List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨q,hq,rfl⟩⟩))
  exact he hx

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

private theorem decode_inj : Function.Injective (decode a ha) := by
  intro x y he
  simpa only [encode_decode] using congrArg (fun z : 𝓞 (RawCM a) => encode a z) he

private theorem decode_zero : decode a ha (0,0) = 0 := by simp [decode,intImage]

noncomputable def decodeLinear : IntPair →ₗ[ℤ] 𝓞 (RawCM a) where
  toFun := decode a ha
  map_add' x y := decode_add a ha x y
  map_smul' n x := by
    change decode a ha (scaleWord n x) = n • decode a ha x
    rw [decode_scale, zsmul_eq_mul]

theorem mem_genIdeal_of_span (xs : List IntPair) (w : IntPair) (h : w ∈ wordSpan xs) :
    decode a ha w ∈ genIdeal ha xs := by
  have hle : wordSpan xs ≤ ((genIdeal ha xs).restrictScalars ℤ).comap (decodeLinear ha) :=
    Submodule.span_le.mpr (fun x hx => Ideal.subset_span ⟨x,hx,rfl⟩)
  exact hle h

theorem genIdeal_span_congr {xs ys : List IntPair} (he : wordSpan xs = wordSpan ys) :
    genIdeal ha xs = genIdeal ha ys := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z ⟨w,hw,rfl⟩
    exact mem_genIdeal_of_span ha ys w (he ▸ word_mem hw)
  · apply Ideal.span_le.mpr
    rintro z ⟨w,hw,rfl⟩
    exact mem_genIdeal_of_span ha xs w (he.symm ▸ word_mem hw)

private theorem span_of_formIdeal (f : Form) (hf : Reduced (discriminantSize a) f)
    (w : IntPair) (hm : decode a ha w ∈ formIdeal ha f) :
    w ∈ wordSpan (words (formWords (wT a) f)) := by
  obtain ⟨mn,hq,_⟩ := (formIdeal_lattice ha f hf _).mp hm
  refine (pair_span _ _ _).mpr ⟨mn.1,mn.2,decode_inj ha ?_⟩
  rw [← hq]
  congr 1
  apply Prod.ext
  · change mn.1*(f.A : Int)+mn.2*(-shiftWord (wT a) f) =
      (f.A : Int)*mn.1-shiftWord (wT a) f*mn.2
    ring
  · simp

private theorem span_form_omega (ha0 : 3 < a) (f : Form) (hf : Reduced (discriminantSize a) f)
    (w : IntPair) (hm : w ∈ wordSpan (words (formWords (wT a) f))) :
    mulWord (wT a) (wN a) w (0,1) ∈ wordSpan (words (formWords (wT a) f)) := by
  apply span_of_formIdeal ha0 f hf
  rw [decode_mul,mul_comm]
  exact Ideal.mul_mem_left _ _ (mem_genIdeal_of_span ha0 _ w hm)

/-- The four computed products of canonical input rows. -/
def rawRows (a : Nat) (f g : Form) : List IntPair :=
  mulWords (wT a) (wN a) (words (formWords (wT a) f)) (words (formWords (wT a) g))

private theorem raw_span_omega (ha0 : 3 < a) (f g : Form) (hf : Reduced (discriminantSize a) f)
    (w : IntPair) (hm : w ∈ wordSpan (rawRows a f g)) :
    mulWord (wT a) (wN a) w (0,1) ∈ wordSpan (rawRows a f g) := by
  have hle : wordSpan (rawRows a f g) ≤
      (wordSpan (rawRows a f g)).comap (mulRight (wT a) (wN a) (0,1)) := by
    apply Submodule.span_le.mpr
    intro z hz
    obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    change mulWord (wT a) (wN a) (mulWord (wT a) (wN a) x y) (0,1) ∈ wordSpan (rawRows a f g)
    have hh : mulWord (wT a) (wN a) (mulWord (wT a) (wN a) x y) (0,1) =
        mulWord (wT a) (wN a) (mulWord (wT a) (wN a) x (0,1)) y := by
      apply Prod.ext <;> dsimp [mulWord] <;> ring
    rw [hh]
    exact left_span_mul _ _ _ _ _ hy _ (span_form_omega ha0 f hf x (word_mem hx))
  exact hle hm

private theorem raw_span_mul (ha0 : 3 < a) (f g : Form) (hf : Reduced (discriminantSize a) f)
    (y w : IntPair) (hm : w ∈ wordSpan (rawRows a f g)) :
    mulWord (wT a) (wN a) y w ∈ wordSpan (rawRows a f g) := by
  have he : mulWord (wT a) (wN a) y w =
      y.1 • w+y.2 • mulWord (wT a) (wN a) w (0,1) := by
    apply Prod.ext <;> simp [mulWord] <;> ring
  rw [he]
  exact (wordSpan _).add_mem ((wordSpan _).smul_mem _ hm)
    ((wordSpan _).smul_mem _ (raw_span_omega ha0 f g hf w hm))

/-- The raw product span is an actual ideal, not merely a sublattice
contained in the product. This is what licenses extracting its content. -/
noncomputable def rawSpanIdeal (ha0 : 3 < a) (f g : Form) (hf : Reduced (discriminantSize a) f) :
    Ideal (𝓞 (RawCM a)) where
  carrier := {z | encode a z ∈ wordSpan (rawRows a f g)}
  zero_mem' := by
    change encode a (0 : 𝓞 (RawCM a)) ∈ wordSpan (rawRows a f g)
    rw [← decode_zero ha0,encode_decode]
    exact (wordSpan _).zero_mem
  add_mem' := by
    intro x y hx hy
    obtain ⟨u,rfl⟩ := decode_surj a ha0 x
    obtain ⟨v,rfl⟩ := decode_surj a ha0 y
    change encode a (decode a ha0 u) ∈ wordSpan (rawRows a f g) at hx
    change encode a (decode a ha0 v) ∈ wordSpan (rawRows a f g) at hy
    change encode a ((decode a ha0 u+decode a ha0 v : 𝓞 (RawCM a)) : RawCM a) ∈ wordSpan (rawRows a f g)
    rw [← decode_add,encode_decode]
    rw [encode_decode] at hx hy
    exact (wordSpan _).add_mem hx hy
  smul_mem' := by
    intro x y hy
    obtain ⟨u,rfl⟩ := decode_surj a ha0 x
    obtain ⟨v,rfl⟩ := decode_surj a ha0 y
    change encode a (decode a ha0 v) ∈ wordSpan (rawRows a f g) at hy
    change encode a ((decode a ha0 u*decode a ha0 v : 𝓞 (RawCM a)) : RawCM a) ∈ wordSpan (rawRows a f g)
    rw [← decode_mul,encode_decode]
    rw [encode_decode] at hy
    exact raw_span_mul ha0 f g hf u v hy

theorem raw_span_membership (f g : Form) (hf : Reduced (discriminantSize a) f) (w : IntPair) :
    decode a ha w ∈ genIdeal ha (rawRows a f g) ↔ w ∈ wordSpan (rawRows a f g) := by
  refine ⟨?_,mem_genIdeal_of_span ha _ w⟩
  have hle : genIdeal ha (rawRows a f g) ≤ rawSpanIdeal ha f g hf := by
    apply Ideal.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    change encode a (decode a ha z) ∈ wordSpan (rawRows a f g)
    rw [encode_decode]
    exact word_mem hz
  intro h
  have he := hle h
  change encode a (decode a ha w) ∈ wordSpan (rawRows a f g) at he
  rwa [encode_decode] at he

/-! Positivity and exact content removal on the numeric triangular basis. -/

omit [Fact a.Prime] in
private theorem raw_leading_product (f g : Form) :
    ((f.A : Int)*(g.A : Int),0) ∈ rawRows a f g := by
  have he : mulWord (wT a) (wN a) (formWords (wT a) f).1 (formWords (wT a) g).1 =
      ((f.A : Int)*(g.A : Int),0) := by simp [mulWord,formWords]
  exact List.mem_flatMap.mpr ⟨_,by simp [words],List.mem_map.mpr ⟨_,by simp [words],he⟩⟩

omit [Fact a.Prime] in
private theorem raw_nonzero_row (f g : Form) :
    ((f.A : Int)*(-shiftWord (wT a) g),(f.A : Int)) ∈ rawRows a f g := by
  have he : mulWord (wT a) (wN a) (formWords (wT a) f).1 (formWords (wT a) g).2 =
      ((f.A : Int)*(-shiftWord (wT a) g),(f.A : Int)) := by simp [mulWord,formWords]
  exact List.mem_flatMap.mpr ⟨_,by simp [words],List.mem_map.mpr ⟨_,by simp [words],he⟩⟩

omit [Fact a.Prime] in
theorem raw_triangle_positive (f g : Form) (hf : Reduced (discriminantSize a) f)
    (hg : Reduced (discriminantSize a) g) :
    let b := triangularize (rawRows a f g)
    0 < b.1.1 ∧ 0 < b.2.2 := by
  let xs := rawRows a f g
  let b := triangularize xs
  have hb := triangularize_shape xs
  change b.1.2 = 0 ∧ 0 ≤ b.1.1 ∧ 0 ≤ b.2.2 at hb
  have hm := word_mem (raw_nonzero_row (a := a) f g)
  change _ ∈ wordSpan xs at hm
  rw [← triangularize_span xs] at hm
  obtain ⟨u,v,he⟩ := (pair_span b.1 b.2 _).mp hm
  have haI : (0 : Int) < f.A := by exact_mod_cast hf.1
  have haJ : (0 : Int) < g.A := by exact_mod_cast hg.1
  have hw : 0 < b.2.2 := by
    by_contra! h
    have hz : b.2.2=0 := by omega
    have hh := congrArg Prod.snd he
    change u*b.1.2+v*b.2.2=(f.A : Int) at hh
    simp [hb.1,hz] at hh
    omega
  have hm' := word_mem (raw_leading_product (a := a) f g)
  change _ ∈ wordSpan xs at hm'
  rw [← triangularize_span xs] at hm'
  obtain ⟨m,n,he'⟩ := (pair_span b.1 b.2 _).mp hm'
  have hn : n=0 := by
    have hh := congrArg Prod.snd he'
    change m*b.1.2+n*b.2.2=0 at hh
    rw [hb.1,mul_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_right hw.ne'
  change 0 < b.1.1 ∧ 0 < b.2.2
  refine ⟨?_,hw⟩
  by_contra! h
  have hz : b.1.1=0 := by omega
  have hh := congrArg Prod.fst he'
  change m*b.1.1+n*b.2.1=(f.A : Int)*(g.A : Int) at hh
  simp only [hz,hn,mul_zero,zero_mul,zero_add] at hh
  exact (mul_pos haI haJ).ne' hh.symm

/-- The arithmetic output instantiates the previously proved abstract
triangular theorem, with exactly these integers as its witnesses. -/
noncomputable def checkedTriangle (f g : Form) (hf : Reduced (discriminantSize a) f)
    (hg : Reduced (discriminantSize a) g) :
    Triangular ha (genIdeal ha (rawRows a f g)) := by
  let xs := rawRows a f g
  let b := triangularize xs
  have hb := triangularize_shape xs
  change b.1.2 = 0 ∧ 0 ≤ b.1.1 ∧ 0 ≤ b.2.2 at hb
  have hp := raw_triangle_positive (a := a) f g hf hg
  change 0 < b.1.1 ∧ 0 < b.2.2 at hp
  have hs : (b.1.1.toNat : Int) = b.1.1 := Int.toNat_of_nonneg hb.2.1
  have ht : (b.2.2.toNat : Int) = b.2.2 := Int.toNat_of_nonneg hb.2.2
  have hm (w : IntPair) :
      decode a ha w ∈ genIdeal ha xs ↔ ∃ m n : Int, m • b.1+n • b.2=w := by
    rw [raw_span_membership ha f g hf,← triangularize_span xs]
    exact pair_span _ _ _
  refine ⟨b.1.1.toNat,b.2.2.toNat,b.2.1,by omega,by omega,?_,?_,?_⟩
  · intro u
    rw [hm,hs]
    constructor
    · rintro ⟨m,n,he⟩
      have hh := congrArg Prod.snd he
      change m*b.1.2+n*b.2.2=0 at hh
      rw [hb.1,mul_zero,zero_add] at hh
      have hn := (mul_eq_zero.mp hh).resolve_right hp.2.ne'
      refine ⟨m,?_⟩
      have he' := congrArg Prod.fst he
      change m*b.1.1+n*b.2.1=u at he'
      simpa [hn,mul_comm] using he'.symm
    · rintro ⟨m,he⟩
      refine ⟨m,0,Prod.ext ?_ ?_⟩
      · change m*b.1.1+0*b.2.1=u
        simp [he,mul_comm]
      · change m*b.1.2+0*b.2.2=0
        simp [hb.1]
  · apply (hm _).mpr
    refine ⟨0,1,Prod.ext ?_ ?_⟩
    · change 0*b.1.1+1*b.2.1=b.2.1
      simp
    · change 0*b.1.2+1*b.2.2=(b.2.2.toNat : Int)
      simp [ht]
  · intro w hw
    obtain ⟨m,n,he⟩ := (hm _).mp hw
    refine ⟨n,?_⟩
    have he' := congrArg Prod.snd he
    change m*b.1.2+n*b.2.2=w.2 at he'
    simpa [hb.1,ht,mul_comm] using he'.symm

/-- Compute the normalized class form directly from the integer gcd
basis. Division by the content is justified in class_product_form. -/
def productForm (a : Nat) (f g : Form) : Form :=
  let b := triangularize (rawRows a f g)
  let t := b.2.2.toNat
  fromNormalized (wT a) (wN a) (b.1.1.toNat/t) (b.2.1/(t : Int))

theorem class_product_form (f g : Form) (hf : Reduced (discriminantSize a) f)
    (hg : Reduced (discriminantSize a) g) :
    ∃ hp : Valid (discriminantSize a) (productForm a f g),
      formClass ha (productForm a f g) hp.1 = formClass ha f hf.1 * formClass ha g hg.1 := by
  let H := checkedTriangle ha f g hf hg
  let A := H.s/H.t
  let u := H.b/(H.t : Int)
  obtain ⟨hs,hb⟩ := triangular_scale_dvd ha H
  have hS : H.s = H.t*A := by
    exact (Nat.mul_div_cancel' hs).symm
  have hB : H.b = (H.t : Int)*u := by
    change H.b = (H.t : Int)*(H.b/(H.t : Int))
    rw [mul_comm,Int.ediv_mul_cancel hb]
  have hA : 0 < A := by
    by_contra! he
    have hz : A=0 := Nat.eq_zero_of_le_zero he
    have hh := H.s_pos
    rw [hz,mul_zero] at hS
    omega
  have hValid : Valid (discriminantSize a) (productForm a f g) :=
    fromNormalized_valid ha A hA u (triangular_root_dvd ha H A u hS hB)
  refine ⟨hValid,?_⟩
  unfold formClass
  rw [← map_mul]
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨(H.t : 𝓞 (RawCM a)),1,Nat.cast_ne_zero.mpr H.t_pos.ne',one_ne_zero,?_⟩
  change Ideal.span {(H.t : 𝓞 (RawCM a))}*formIdeal ha (productForm a f g) =
      Ideal.span {1}*(formIdeal ha f*formIdeal ha g)
  rw [Ideal.span_singleton_one,← Ideal.one_eq_top,one_mul]
  have hmul :
      genIdeal ha (rawRows a f g) = formIdeal ha f*formIdeal ha g := genIdeal_mulWords ha _ _
  rw [← hmul,formIdeal]
  change _*genIdeal ha (words (formWords (wT a) (fromNormalized (wT a) (wN a) A u))) = _
  rw [fromNormalized_words (a := a)]
  exact (triangular_factor ha H A u hS hB).symm

/-- An executable multiplication of canonical reduced inputs. Wrong
discriminants or non-reduced inputs are rejected before word arithmetic. -/
def multiply (a : Nat) (f g : Form) : Option Form :=
  if Reduced (discriminantSize a) f ∧ Reduced (discriminantSize a) g then
    (reduce (productForm a f g)).map Prod.fst
  else none

/-- Total correctness on the existing finite reduced list: the output is
reduced and has the actual product class, hence is the canonical entry
by the separate uniqueness theorem. No bit-cost claim is used. -/
theorem multiply_sound (f g : Form) (hf : Reduced (discriminantSize a) f)
    (hg : Reduced (discriminantSize a) g) :
    ∃ (w : Form) (hw : Reduced (discriminantSize a) w), multiply a f g = some w ∧
      w ∈ ConductorReducedEnum.enumerate (discriminantSize a) ∧
      formClass ha w hw.1 = formClass ha f hf.1 * formClass ha g hg.1 := by
  obtain ⟨hp,hpclass⟩ := class_product_form ha f g hf hg
  obtain ⟨w,_,_,hr,_,hmem,hc⟩ := reduce_cm_class ha (productForm a f g) hp
  refine ⟨w,(ConductorReducedEnum.mem_enumerate _ _).mp hmem,?_,hmem,hc.symm.trans hpclass⟩
  simp [multiply,hf,hg,hr]

def equalForm (f g : Form) : Bool := decide (f.A=g.A ∧ f.B=g.B ∧ f.C=g.C)

theorem equalForm_correct (f g : Form) : equalForm f g = true ↔ f = g := by
  cases f
  cases g
  simp [equalForm,Form.mk.injEq]

/-- Class multiplication on canonical list indices. Malformed indices
return none. The lookup searches only the already verified finite list. -/
def multiplyIndex (a i j : Nat) : Option Nat := do
  let L := ConductorReducedEnum.enumerate (discriminantSize a)
  let f ← L[i]?
  let g ← L[j]?
  let w ← multiply a f g
  L.findIdx? (equalForm w)

theorem multiplyIndex_sound
    (i j : Fin (ConductorReducedEnum.enumerate (discriminantSize a)).length) :
    ∃ k : Fin (ConductorReducedEnum.enumerate (discriminantSize a)).length,
      multiplyIndex a i j = some k.val ∧
        ConductorClassEquiv.classAt ha k =
          ConductorClassEquiv.classAt ha i * ConductorClassEquiv.classAt ha j := by
  let L := ConductorReducedEnum.enumerate (discriminantSize a)
  have hi : Reduced (discriminantSize a) (L.get i) :=
    (ConductorReducedEnum.mem_enumerate _ _).mp (List.get_mem ..)
  have hj : Reduced (discriminantSize a) (L.get j) :=
    (ConductorReducedEnum.mem_enumerate _ _).mp (List.get_mem ..)
  obtain ⟨w,hw,hm,hmem,hc⟩ := multiply_sound ha (L.get i) (L.get j) hi hj
  have he : ∃ f, f ∈ L ∧ equalForm w f := ⟨w,hmem,(equalForm_correct w w).mpr rfl⟩
  have hk := List.findIdx?_eq_some_of_exists he
  obtain ⟨hkl,hkt,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  let k : Fin L.length := ⟨L.findIdx (equalForm w),hkl⟩
  have hkw : w = L.get k := (equalForm_correct _ _).mp hkt
  refine ⟨k,?_,?_⟩
  · have h1 : L[i.val]? = some (L.get i) := List.getElem?_eq_getElem i.isLt
    have h2 : L[j.val]? = some (L.get j) := List.getElem?_eq_getElem j.isLt
    change ((L[i.val]?).bind fun f => (L[j.val]?).bind fun g =>
      (multiply a f g).bind fun h => L.findIdx? (equalForm h)) = some k.val
    simp only [h1,h2,Option.bind_some,hm,hk,k]
  · have hkR : Reduced (discriminantSize a) (L.get k) :=
      (ConductorReducedEnum.mem_enumerate _ _).mp (List.get_mem ..)
    have hcl : formClass ha (L.get k) hkR.1 = formClass ha w hw.1 := by
      unfold formClass
      apply congrArg ClassGroup.mk0
      apply Subtype.ext
      exact congrArg (formIdeal ha) hkw.symm
    exact hcl.trans hc

end PrimeFieldFactorization.ConductorClassMultiply
