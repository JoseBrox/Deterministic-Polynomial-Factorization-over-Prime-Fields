import FactorizationAlgebra.ConductorInputSite

namespace PrimeFieldFactorization.ConductorAlphaProducer
open ConductorCMOrder ConductorPrincipalWords ConductorIdealTrace ConductorReducedForm
  ConductorGaussReduce ConductorClassEquiv ConductorClassMultiply ConductorInputSite
  ConductorWitnessTransfer QuadraticConductorBatch ConductorFixedAssembly
open SharedCMWitness (discriminantSize)
open scoped NumberField

/-- Adjoin the omega multiple of each row. Over the actual quadratic
order this turns the integer span into the entire generated ideal. -/
def closedRows (T N : Nat) (xs : List IntPair) : List IntPair :=
  xs.flatMap (principalWords T N)

private theorem row_mem {xs : List IntPair} {w : IntPair} (h : w ∈ xs) :
    w ∈ wordSpan xs := Submodule.subset_span h

private theorem close_mem (T N : Nat) (xs : List IntPair) {w : IntPair} (h : w ∈ xs) :
    w ∈ closedRows T N xs :=
  List.mem_flatMap.mpr ⟨w,h,by simp [principalWords]⟩

private theorem omega_close_mem (T N : Nat) (xs : List IntPair) {w : IntPair} (h : w ∈ xs) :
    mulWord T N w (0,1) ∈ closedRows T N xs :=
  List.mem_flatMap.mpr ⟨w,h,by simp [principalWords]⟩

private theorem closed_omega (T N : Nat) (xs : List IntPair) (w : IntPair)
    (h : w ∈ wordSpan (closedRows T N xs)) :
    mulWord T N w (0,1) ∈ wordSpan (closedRows T N xs) := by
  let S := wordSpan (closedRows T N xs)
  have he : S ≤ S.comap (mulRight T N (0,1)) := by
    apply Submodule.span_le.mpr
    intro w' hw
    change w' ∈ closedRows T N xs at hw
    change mulWord T N w' (0,1) ∈ S
    obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp hw
    simp only [principalWords,List.mem_cons,List.mem_nil_iff,or_false] at he
    rcases he with rfl | rfl
    · exact row_mem (omega_close_mem T N xs hv)
    · have hq : mulWord T N (mulWord T N v (0,1)) (0,1) =
          (T : Int) • mulWord T N v (0,1) + (-(N : Int)) • v := by
        apply Prod.ext <;> simp [mulWord] <;> ring
      rw [hq]
      exact S.add_mem (S.smul_mem _ (row_mem (omega_close_mem T N xs hv)))
        (S.smul_mem _ (row_mem (close_mem T N xs hv)))
  exact he h

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

private theorem decode_inj : Function.Injective (decode a ha) := by
  intro x y he
  simpa only [encode_decode] using congrArg (fun z : 𝓞 (RawCM a) => encode a z) he

private theorem decode_scalar (n : Int) : decode a ha (n,0) = (n : 𝓞 (RawCM a)) := by
  simp [decode,intImage]

private noncomputable def closedIdeal (xs : List IntPair) : Ideal (𝓞 (RawCM a)) where
  carrier := {z | encode a z ∈ wordSpan (closedRows (wT a) (wN a) xs)}
  zero_mem' := by
    change encode a (0 : 𝓞 (RawCM a)) ∈ wordSpan _
    rw [show (0 : 𝓞 (RawCM a)) = decode a ha (0,0) by simp [decode_scalar ha], encode_decode]
    exact (wordSpan _).zero_mem
  add_mem' := by
    intro x y hx hy
    obtain ⟨u,rfl⟩ := decode_surj a ha x
    obtain ⟨v,rfl⟩ := decode_surj a ha y
    change encode a (decode a ha u) ∈ wordSpan _ at hx
    change encode a (decode a ha v) ∈ wordSpan _ at hy
    change encode a ((decode a ha u + decode a ha v : 𝓞 (RawCM a)) : RawCM a) ∈ wordSpan _
    rw [← decode_add,encode_decode]
    rw [encode_decode] at hx hy
    exact (wordSpan _).add_mem hx hy
  smul_mem' := by
    intro x y hy
    obtain ⟨u,rfl⟩ := decode_surj a ha x
    obtain ⟨v,rfl⟩ := decode_surj a ha y
    change encode a (decode a ha v) ∈ wordSpan _ at hy
    change encode a ((decode a ha u * decode a ha v : 𝓞 (RawCM a)) : RawCM a) ∈ wordSpan _
    rw [← decode_mul,encode_decode]
    rw [encode_decode] at hy
    have he : mulWord (wT a) (wN a) u v =
        u.1 • v+u.2 • mulWord (wT a) (wN a) v (0,1) := by
      apply Prod.ext <;> simp [mulWord] <;> ring
    rw [he]
    exact (wordSpan _).add_mem ((wordSpan _).smul_mem _ hy)
      ((wordSpan _).smul_mem _ (closed_omega _ _ _ _ hy))

theorem closedRows_ideal (xs : List IntPair) :
    genIdeal ha (closedRows (wT a) (wN a) xs) = genIdeal ha xs := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro z ⟨w,hw,rfl⟩
    obtain ⟨v,hv,hh⟩ := List.mem_flatMap.mp hw
    simp only [principalWords,List.mem_cons,List.mem_nil_iff,or_false] at hh
    have hm : decode a ha v ∈ genIdeal ha xs := Ideal.subset_span ⟨v,hv,rfl⟩
    rcases hh with rfl | rfl
    · exact hm
    · rw [decode_mul,mul_comm]
      exact Ideal.mul_mem_left _ _ hm
  · apply Ideal.span_le.mpr
    rintro z ⟨w,hw,rfl⟩
    exact Ideal.subset_span ⟨w,close_mem _ _ _ hw,rfl⟩

theorem closedRows_mem (xs : List IntPair) (w : IntPair) :
    w ∈ wordSpan (closedRows (wT a) (wN a) xs) ↔ decode a ha w ∈ genIdeal ha xs := by
  refine ⟨?_,?_⟩
  · intro hm
    rw [← closedRows_ideal ha xs]
    exact mem_genIdeal_of_span ha _ w hm
  · have hh : genIdeal ha xs ≤ closedIdeal ha xs := by
      apply Ideal.span_le.mpr
      rintro z ⟨v,hv,rfl⟩
      change encode a (decode a ha v) ∈ wordSpan _
      rw [encode_decode]
      exact row_mem (close_mem _ _ _ hv)
    intro hm
    have he := hh hm
    change encode a (decode a ha w) ∈ wordSpan _ at he
    rwa [encode_decode] at he

/-- Compute triangular coordinates, including the zero-projection case.
Zero divisors in the coordinate tests are ordinary integer divisibility. -/
def triangleMem (b : Two) (w : IntPair) : Bool :=
  if b.2.2 = 0 then decide (w.2 = 0 ∧ (Int.gcd b.1.1 b.2.1 : Int) ∣ w.1)
  else decide (b.2.2 ∣ w.2 ∧ b.1.1 ∣ w.1-(w.2/b.2.2)*b.2.1)

theorem triangleMem_iff (b : Two) (w : IntPair) (h0 : b.1.2 = 0) :
    triangleMem b w = true ↔ w ∈ wordSpan (words b) := by
  have he : {z | z ∈ words b} = ({b.1,b.2} : Set IntPair) := by
    ext z
    simp [words]
  rw [wordSpan,he,Submodule.mem_span_pair]
  by_cases hz : b.2.2 = 0
  · rw [triangleMem,ite_eq_left hz,decide_eq_true_eq]
    constructor
    · rintro ⟨hw,k,hk⟩
      refine ⟨b.1.1.gcdA b.2.1*k,b.1.1.gcdB b.2.1*k,Prod.ext ?_ ?_⟩
      · change (b.1.1.gcdA b.2.1*k)*b.1.1+(b.1.1.gcdB b.2.1*k)*b.2.1=w.1
        rw [hk, Int.gcd_eq_gcd_ab]
        ring
      · change _*b.1.2+_*b.2.2=w.2
        simp [h0,hz,hw]
    · rintro ⟨m,n,hh⟩
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      change m*b.1.1+n*b.2.1=w.1 at h1
      change m*b.1.2+n*b.2.2=w.2 at h2
      refine ⟨by simpa [h0,hz] using h2.symm,?_⟩
      rw [← h1,mul_comm m,mul_comm n]
      exact dvd_add (dvd_mul_of_dvd_left (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_left (Int.gcd_dvd_right _ _) _)
  · rw [triangleMem,ite_eq_right hz,decide_eq_true_eq]
    constructor
    · rintro ⟨hw,k,hk⟩
      refine ⟨k,w.2/b.2.2,Prod.ext ?_ ?_⟩
      · change k*b.1.1+w.2/b.2.2*b.2.1=w.1
        rw [mul_comm k, ← hk]
        ring
      · change k*b.1.2+w.2/b.2.2*b.2.2=w.2
        simp [h0,Int.ediv_mul_cancel hw]
    · rintro ⟨m,n,hh⟩
      have h1 := congrArg Prod.fst hh
      have h2 := congrArg Prod.snd hh
      change m*b.1.1+n*b.2.1=w.1 at h1
      change m*b.1.2+n*b.2.2=w.2 at h2
      have h2' : n*b.2.2=w.2 := by simpa [h0] using h2
      have hd : b.2.2 ∣ w.2 := ⟨n,by rw [← h2',mul_comm]⟩
      refine ⟨hd,m,?_⟩
      have hn : w.2/b.2.2=n := by
        exact mul_right_cancel₀ hz ((Int.ediv_mul_cancel hd).trans h2'.symm)
      rw [hn,← h1,mul_comm b.1.1]
      ring

/-- Recompute an exact two-way ideal comparison, with no supplied
coordinate matrices. -/
def idealLE (T N : Nat) (xs ys : List IntPair) : Bool :=
  let b := triangularize (closedRows T N ys)
  xs.all (triangleMem b)

theorem idealLE_iff (xs ys : List IntPair) :
    idealLE (wT a) (wN a) xs ys = true ↔ genIdeal ha xs ≤ genIdeal ha ys := by
  simp only [idealLE,List.all_eq_true]
  constructor
  · intro h
    apply Ideal.span_le.mpr
    rintro z ⟨w,hw,rfl⟩
    apply (closedRows_mem ha ys w).mp
    rw [← triangularize_span (closedRows (wT a) (wN a) ys)]
    exact (triangleMem_iff _ _ (triangularize_shape _).1).mp (h w hw)
  · intro h w hw
    apply (triangleMem_iff _ _ (triangularize_shape _).1).mpr
    rw [triangularize_span]
    exact (closedRows_mem ha ys w).mpr (h (Ideal.subset_span ⟨w,hw,rfl⟩))

def principalFlag (T N : Nat) (xs : List IntPair) (w : IntPair) : Bool :=
  let ys := principalWords T N w
  idealLE T N xs ys && idealLE T N ys xs

theorem principalFlag_iff (xs : List IntPair) (w : IntPair) :
    principalFlag (wT a) (wN a) xs w = true ↔ Ideal.span {decode a ha w} = genIdeal ha xs := by
  simp only [principalFlag,Bool.and_eq_true_iff,idealLE_iff ha,genIdeal_principalWords ha]
  exact ⟨fun ⟨h1,h2⟩ => le_antisymm h2 h1,fun h => ⟨h.ge,h.le⟩⟩

/-- Actual normalized arithmetic products; at every stage use the
computed two-word basis, not an external certificate. -/
def productRows (T N : Nat) (xs ys : List IntPair) : List IntPair :=
  words (triangularize (closedRows T N (mulWords T N xs ys)))

theorem productRows_ideal (xs ys : List IntPair) :
    genIdeal ha (productRows (wT a) (wN a) xs ys) = genIdeal ha xs * genIdeal ha ys := by
  unfold productRows
  rw [genIdeal_span_congr ha (triangularize_span _),closedRows_ideal ha,genIdeal_mulWords ha]

def powerRows (T N : Nat) (xs : List IntPair) : Nat → List IntPair :=
  Nat.binaryRecFromOne (words oneWords) xs
    (fun bit _ _ y => let z := productRows T N y y; if bit then productRows T N z xs else z)

theorem powerRows_ideal (xs : List IntPair) (r : Nat) :
    genIdeal ha (powerRows (wT a) (wN a) xs r) = genIdeal ha xs ^ r := by
  induction r using Nat.binaryRecFromOne with
  | zero => simp [powerRows,genIdeal_oneWords ha]
  | one => simp [powerRows]
  | bit bit r hr ih =>
    rw [powerRows,Nat.binaryRecFromOne_eq _ _ hr]
    let y := powerRows (wT a) (wN a) xs r
    change genIdeal ha (if bit then
      productRows (wT a) (wN a) (productRows (wT a) (wN a) y y) xs
      else productRows (wT a) (wN a) y y) = genIdeal ha xs ^ Nat.bit bit r
    change genIdeal ha y = _ at ih
    cases bit <;>
      simp only [Bool.false_eq_true,ite_false,ite_true,productRows_ideal ha,
        Nat.bit_false_apply,Nat.bit_true_apply,pow_add,pow_one,ih,two_mul]


private theorem norm_identity (a : Nat) (w : IntPair) :
    4*normZ (wT a) (wN a) w =
      (2*w.1+(wT a : Int)*w.2)^2+(discriminantSize a : Int)*w.2^2 := by
  have hh : (wT a : Int)^2+(discriminantSize a : Int)=4*(wN a : Int) := by
    exact_mod_cast parity_parameters a
  unfold normZ
  linear_combination -w.2^2*hh

private theorem norm_nonneg (a : Nat) (w : IntPair) : 0 ≤ normZ (wT a) (wN a) w := by
  have h := norm_identity a w
  have hD : 0 ≤ (discriminantSize a : Int) := by positivity
  nlinarith [mul_nonneg hD (sq_nonneg w.2),sq_nonneg (2*w.1+(wT a : Int)*w.2)]

/-- An integral divisor of the nonzero scalar m has both coordinates
in [-2m,2m]. This elementary square bound does not assume production
of a small generator or invoke a class-group computation. -/
theorem normBox_of_scalar_dvd (m : Nat) (hm : 0 < m) (w : IntPair)
    (hd : decode a ha w ∣ (m : 𝓞 (RawCM a))) :
    |w.1| ≤ 2*(m : Int) ∧ |w.2| ≤ 2*(m : Int) := by
  obtain ⟨z,hz⟩ := hd
  obtain ⟨v,rfl⟩ := decode_surj a ha z
  have he : mulWord (wT a) (wN a) w v = ((m : Int),0) := by
    apply decode_inj ha
    rw [decode_mul,decode_scalar,Int.cast_natCast,hz]
  have hprod : normZ (wT a) (wN a) w * normZ (wT a) (wN a) v = (m : Int)^2 := by
    rw [← normZ_mulWord,he]
    simp [normZ,pow_two]
  have hmI : 0 < (m : Int) := by exact_mod_cast hm
  have hv : 0 < normZ (wT a) (wN a) v := by
    have hn := norm_nonneg a v
    by_contra! h
    have h0 : normZ (wT a) (wN a) v = 0 := by omega
    rw [h0,mul_zero] at hprod
    nlinarith [sq_pos_of_pos hmI]
  have hn := norm_nonneg a w
  have hle : normZ (wT a) (wN a) w ≤ (m : Int)^2 := by
    have hz : 0 ≤ normZ (wT a) (wN a) v-1 := by omega
    nlinarith [mul_nonneg hn hz]
  have hD : 1 ≤ (discriminantSize a : Int) := by
    rcases SharedCMWitness.discriminantSize_choice a with h | h <;> omega
  have hsum := norm_identity a w
  have hDy := mul_nonneg (show 0 ≤ (discriminantSize a : Int)-1 by omega) (sq_nonneg w.2)
  have hy : w.2^2 ≤ (2*(m : Int))^2 := by
    nlinarith [sq_nonneg (2*w.1+(wT a : Int)*w.2)]
  have hx : (2*w.1+(wT a : Int)*w.2)^2 ≤ (2*(m : Int))^2 := by
    nlinarith [sq_nonneg w.2]
  have hY := abs_le_of_sq_le_sq hy (by positivity)
  have hX := abs_le_of_sq_le_sq hx (by positivity)
  refine ⟨?_,hY⟩
  rw [abs_le] at hY hX ⊢
  by_cases ht : a%4=3
  · simp [wT,traceParam,ht] at hX
    omega
  · simp [wT,traceParam,ht] at hX
    omega

/-- Intentionally a reference box of (4m+1)^2 candidates, not the
headline's bit-efficient tracked principal-generator algorithm. -/
def scalarBox (m : Nat) : List IntPair :=
  let v := (List.range (4*m+1)).map fun n : Nat => (n : Int)-2*(m : Int)
  v.flatMap fun x => v.map fun y => (x,y)

theorem scalarBox_complete (m : Nat) (w : IntPair)
    (h : |w.1| ≤ 2*(m : Int) ∧ |w.2| ≤ 2*(m : Int)) : w ∈ scalarBox m := by
  let v := (List.range (4*m+1)).map fun n : Nat => (n : Int)-2*(m : Int)
  have hmem (z : Int) (hz : |z| ≤ 2*(m : Int)) : z ∈ v := by
    obtain ⟨hm,hM⟩ := abs_le.mp hz
    let n := (z+2*(m : Int)).toNat
    have hN : (n : Int) = z+2*(m : Int) := Int.toNat_of_nonneg (by omega)
    have hi : n < 4*m+1 := by omega
    change z ∈ (List.range (4*m+1)).map (fun n : Nat => (n : Int)-2*(m : Int))
    apply (List.mem_map (f := fun n : Nat => (n : Int)-2*(m : Int))).mpr
    exact ⟨n,List.mem_range.mpr hi,by omega⟩
  rcases w with ⟨x,y⟩
  exact List.mem_flatMap.mpr ⟨x,hmem x h.1,List.mem_map.mpr ⟨y,hmem y h.2,rfl⟩⟩

def findAlpha (T N : Nat) (xs : List IntPair) (m : Nat) : Option IntPair :=
  (scalarBox m).find? (principalFlag T N xs)

theorem findAlpha_sound (xs : List IntPair) (m : Nat) (w : IntPair)
    (h : findAlpha (wT a) (wN a) xs m = some w) :
    Ideal.span {decode a ha w} = genIdeal ha xs :=
  (principalFlag_iff ha xs w).mp (List.find?_some h)

theorem findAlpha_isSome_iff (xs : List IntPair) (m : Nat) (hm : 0 < m)
    (hI : (m : 𝓞 (RawCM a)) ∈ genIdeal ha xs) :
    (findAlpha (wT a) (wN a) xs m).isSome = true ↔
      ∃ z : 𝓞 (RawCM a), Ideal.span {z} = genIdeal ha xs := by
  constructor
  · cases h : findAlpha (wT a) (wN a) xs m with
    | none => simp
    | some w =>
      intro _
      exact ⟨decode a ha w,findAlpha_sound ha xs m w h⟩
  · rintro ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := decode_surj a ha z
    have hdiv : decode a ha w ∣ (m : 𝓞 (RawCM a)) := Ideal.mem_span_singleton.mp (hz ▸ hI)
    have hw := scalarBox_complete m w (normBox_of_scalar_dvd ha m hm w hdiv)
    have hp := (principalFlag_iff ha xs w).mpr hz
    cases h : findAlpha (wT a) (wN a) xs m with
    | none => exact ((List.find?_eq_none.mp h w hw) hp).elim
    | some w => rfl

/-- The assigned orientation is used in the actual prime ideal factor.
The reduced form is reflected before its true ideal power, not after
reducing its class. -/
def affineRows (a p u : Nat) (f : Form) (r : Nat) : List IntPair :=
  productRows (wT a) (wN a) (words (siteWords p u))
    (powerRows (wT a) (wN a) (words (formWords (wT a) (reflected f))) r)

theorem affineRows_ideal {p u : Nat} [Fact p.Prime] (hs : rootFlag a p u = true)
    (f : Form) (hf : Reduced (discriminantSize a) f) (r : Nat) :
    genIdeal ha (affineRows a p u f r) =
      cmSiteIdeal ha (orientedSite hs) * ((formIdeal ha f).map (conjIntegers a).toRingHom)^r := by
  unfold affineRows
  rw [productRows_ideal ha,powerRows_ideal ha,siteWords_ideal ha hs,← formIdeal_conjugate ha f hf]
  rfl

/-- A concrete scalar in the affine product, giving an unconditional
bound for the search if this authenticated product happens to be principal. -/
theorem affineRows_scalar (p u : Nat) (f : Form) (r : Nat) :
    (↑(p*f.A^r) : 𝓞 (RawCM a)) ∈ genIdeal ha (affineRows a p u f r) := by
  unfold affineRows
  rw [productRows_ideal ha,powerRows_ideal ha]
  have hp : (p : 𝓞 (RawCM a)) ∈ genIdeal ha (words (siteWords p u)) := by
    have hP : decode a ha ((p : Int),0) ∈ genIdeal ha (words (siteWords p u)) :=
      Ideal.subset_span ⟨_,by simp [words,siteWords],rfl⟩
    simpa only [decode_scalar ha,Int.cast_natCast] using hP
  have hf : (f.A : 𝓞 (RawCM a)) ∈ genIdeal ha (words (formWords (wT a) (reflected f))) := by
    have hF : decode a ha ((f.A : Int),0) ∈
        genIdeal ha (words (formWords (wT a) (reflected f))) :=
      Ideal.subset_span ⟨_,by simp [words,formWords,reflected],rfl⟩
    simpa only [decode_scalar ha,Int.cast_natCast] using hF
  rw [Nat.cast_mul,Nat.cast_pow]
  exact Ideal.mul_mem_mul hp (Ideal.pow_mem_pow hf r)

def affineAlpha (a p u : Nat) (f : Form) (r : Nat) : Option IntPair :=
  if rootFlag a p u ∧ Reduced (discriminantSize a) f then
    findAlpha (wT a) (wN a) (affineRows a p u f r) (p*f.A^r)
  else none

theorem affineAlpha_sound {p u : Nat} [Fact p.Prime] (f : Form) (r : Nat) (w : IntPair)
    (h : affineAlpha a p u f r = some w) :
    ∃ (hs : rootFlag a p u = true),
      Reduced (discriminantSize a) f ∧
        Ideal.span {decode a ha w} =
          cmSiteIdeal ha (orientedSite hs) * ((formIdeal ha f).map (conjIntegers a).toRingHom)^r := by
  unfold affineAlpha at h
  split at h
  · rename_i hgood
    exact ⟨hgood.1,hgood.2,
      (findAlpha_sound ha _ _ _ h).trans (affineRows_ideal ha hgood.1 f hgood.2 r)⟩
  · cases h

theorem affineAlpha_isSome_iff {p u : Nat} [Fact p.Prime] (hs : rootFlag a p u = true)
    (f : Form) (hf : Reduced (discriminantSize a) f) (r : Nat) :
    (affineAlpha a p u f r).isSome = true ↔
      ∃ z : 𝓞 (RawCM a), Ideal.span {z} =
        cmSiteIdeal ha (orientedSite hs) * ((formIdeal ha f).map (conjIntegers a).toRingHom)^r := by
  have hm : 0 < p*f.A^r := Nat.mul_pos (Fact.out : Nat.Prime p).pos (pow_pos hf.1 _)
  rw [affineAlpha,ite_eq_left (And.intro hs hf),findAlpha_isSome_iff ha _ _ hm (affineRows_scalar ha p u f r),
    affineRows_ideal ha hs f hf r]

/-- Receipt-free fixed beta₀ packet, suitable for the existing scan. -/
def affineBeta (a p u : Nat) (f : Form) (r : Nat) : Option Fixed :=
  (affineAlpha a p u f r).map fun w => [(w,1)]

theorem affineBeta_sound {p u : Nat} [Fact p.Prime] (f : Form) (r : Nat) (W : Fixed)
    (h : affineBeta a p u f r = some W) :
    ∃ (hs : rootFlag a p u = true) (w : IntPair)
      (hp : Ideal.span {decode a ha w} =
        cmSiteIdeal ha (orientedSite hs) * ((formIdeal ha f).map (conjIntegers a).toRingHom)^r),
      W = prepare a [affineWord (cmSiteIdeal ha (orientedSite hs))
          ((formIdeal ha f).map (conjIntegers a).toRingHom) r (decode a ha w) hp] := by
  cases hA : affineAlpha a p u f r with
  | none => simp [affineBeta,hA] at h
  | some w =>
    have hW : [(w,1)] = W := by simpa [affineBeta,hA] using h
    obtain ⟨hs,_,hp⟩ := affineAlpha_sound ha f r w hA
    exact ⟨hs,w,hp,by rw [← hW]; simp [prepare,affineWord,encode_decode]⟩

theorem affineBeta_isSome_iff {p u : Nat} [Fact p.Prime] (hs : rootFlag a p u = true)
    (f : Form) (hf : Reduced (discriminantSize a) f) (r : Nat) :
    (affineBeta a p u f r).isSome = true ↔
      ∃ z : 𝓞 (RawCM a), Ideal.span {z} =
        cmSiteIdeal ha (orientedSite hs) * ((formIdeal ha f).map (conjIntegers a).toRingHom)^r := by
  simpa only [affineBeta,Option.isSome_map] using affineAlpha_isSome_iff ha hs f hf r

end PrimeFieldFactorization.ConductorAlphaProducer
