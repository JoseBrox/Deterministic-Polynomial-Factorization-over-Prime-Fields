import FactorizationAlgebra.ConductorIdealClass

namespace PrimeFieldFactorization.ConductorClassEquiv

open ConductorCMOrder ConductorPrincipalWords ConductorIdealTrace ConductorReducedForm
  ConductorGaussReduce ConductorWitnessTransfer QuadraticConductorBatch
open SharedCMWitness (discriminantSize)
open scoped NumberField

def applyMat (M : Transform) (p : IntPair) : IntPair :=
  (M.u*p.1+M.v*p.2,M.s*p.1+M.t*p.2)

theorem applyMat_comp (M N : Transform) (p : IntPair) :
    applyMat (comp M N) p = applyMat M (applyMat N p) := by
  apply Prod.ext <;> dsimp [applyMat,comp] <;> ring

theorem det_comp (M N : Transform) : det (comp M N) = det M*det N := by
  unfold det comp
  ring

def columns (p q : IntPair) : Transform := ⟨p.1,q.1,p.2,q.2⟩

private theorem eq_of_columns (M N : Transform)
    (h1 : applyMat M (1,0) = applyMat N (1,0))
    (h2 : applyMat M (0,1) = applyMat N (0,1)) : M = N := by
  cases M with
  | mk u v s t =>
    cases N with
    | mk u' v' s' t' =>
      simp [applyMat] at h1 h2
      rcases h1 with ⟨rfl,rfl⟩
      rcases h2 with ⟨rfl,rfl⟩
      rfl

/-- Choose (A,-(ω-k)), so the associated norm form has the input sign +B.
Using this same basis orientation on both ideals matters for det=+1. -/
def normBasis (T : Nat) (f : Form) : Transform :=
  ⟨f.A,shiftWord T f,0,-1⟩

def timesWord (T N : Nat) (w : IntPair) : Transform :=
  ⟨w.1,-(N : Int)*w.2,w.2,w.1+(T : Int)*w.2⟩

theorem apply_timesWord (T N : Nat) (w p : IntPair) :
    applyMat (timesWord T N w) p = mulWord T N w p := by
  apply Prod.ext <;> dsimp [applyMat,timesWord,mulWord] <;> ring

theorem det_timesWord (T N : Nat) (w : IntPair) :
    det (timesWord T N w) = normZ T N w := by
  dsimp [det,timesWord,normZ]
  ring

theorem normZ_mulWord (T N : Nat) (w p : IntPair) :
    normZ T N (mulWord T N w p) = normZ T N w * normZ T N p := by
  unfold normZ mulWord
  dsimp
  ring

theorem normBasis_norm (a : Nat) (f : Form) (h : Reduced (discriminantSize a) f)
    (p : IntPair) :
    normZ (wT a) (wN a) (applyMat (normBasis (wT a) f) p) =
      (f.A : Int)*evaluate f p.1 p.2 := by
  have he := shiftWord_exact a f h
  have hh := form_root_identity a f h
  dsimp [normZ,applyMat,normBasis,evaluate]
  linear_combination ((f.A : Int)*p.1*p.2)*he + p.2^2*hh

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

private theorem decode_injective : Function.Injective (decode a ha) := by
  intro x y he
  simpa only [encode_decode] using congrArg (fun z : 𝓞 (RawCM a) => encode a z) he

private theorem decode_zero : decode a ha (0,0) = 0 := by
  simp [decode,intImage]

omit [Fact a.Prime] in
private theorem normZ_pos_of_ne_zero (ha0 : 3 < a) (w : IntPair) (hw : w ≠ (0,0)) :
    0 < normZ (wT a) (wN a) w := by
  have hD : 0 < discriminantSize a := by
    rcases SharedCMWitness.discriminantSize_choice a with he | he <;> omega
  have hd : (0 : Int) < discriminantSize a := by exact_mod_cast hD
  have ht : (wT a : Int)^2+(discriminantSize a : Int) = 4*(wN a : Int) := by
    exact_mod_cast parity_parameters a
  have he : 4*normZ (wT a) (wN a) w =
      (2*w.1+(wT a : Int)*w.2)^2+(discriminantSize a : Int)*w.2^2 := by
    unfold normZ
    linear_combination -w.2^2*ht
  by_cases hy : w.2 = 0
  · have hx : w.1 ≠ 0 := fun h => hw (Prod.ext h hy)
    rw [hy] at he
    norm_num at he
    nlinarith [sq_pos_of_ne_zero hx]
  · have hp := mul_pos hd (sq_pos_of_ne_zero hy)
    nlinarith [sq_nonneg (2*w.1+(wT a : Int)*w.2)]

private theorem normBasis_mem (f : Form) (h : Reduced (discriminantSize a) f) (p : IntPair) :
    decode a ha (applyMat (normBasis (wT a) f) p) ∈ formIdeal ha f := by
  change _ ∈ genIdeal ha (words (formWords (wT a) f))
  rw [formIdeal_membership ha f h]
  refine ⟨p.1,?_⟩
  dsimp [applyMat,normBasis]
  ring

private theorem normBasis_coordinates (f : Form) (h : Reduced (discriminantSize a) f)
    (x : 𝓞 (RawCM a)) (hm : x ∈ formIdeal ha f) :
    ∃ p : IntPair, decode a ha (applyMat (normBasis (wT a) f) p) = x := by
  obtain ⟨p,hp,_⟩ := (formIdeal_lattice ha f h x).mp hm
  refine ⟨(p.1,-p.2),?_⟩
  rw [← hp]
  congr 1
  apply Prod.ext <;> simp [applyMat,normBasis,sub_eq_add_neg]

def scaledBasis (T N : Nat) (x : IntPair) (f : Form) : Transform :=
  comp (timesWord T N x) (normBasis T f)

theorem scaledBasis_word (T N : Nat) (x : IntPair) (f : Form) (p : IntPair) :
    applyMat (scaledBasis T N x f) p =
      mulWord T N x (applyMat (normBasis T f) p) := by
  rw [scaledBasis,applyMat_comp,apply_timesWord]

theorem det_scaledBasis (T N : Nat) (x : IntPair) (f : Form) :
    det (scaledBasis T N x f) = -(normZ T N x * (f.A : Int)) := by
  rw [scaledBasis,det_comp,det_timesWord]
  simp [normBasis,det]

private theorem scaledBasis_transfer (f g : Form)
    (hf : Reduced (discriminantSize a) f) (hg : Reduced (discriminantSize a) g)
    (x y : IntPair)
    (he : Ideal.span {decode a ha x}*formIdeal ha f =
      Ideal.span {decode a ha y}*formIdeal ha g)
    (p : IntPair) :
    ∃ q, applyMat (scaledBasis (wT a) (wN a) x f) q =
      applyMat (scaledBasis (wT a) (wN a) y g) p := by
  have hm : decode a ha y * decode a ha (applyMat (normBasis (wT a) g) p) ∈
      Ideal.span {decode a ha x}*formIdeal ha f := by
    rw [he,Ideal.mem_span_singleton_mul]
    exact ⟨_,normBasis_mem ha g hg p,rfl⟩
  obtain ⟨z,hz,hzz⟩ := Ideal.mem_span_singleton_mul.mp hm
  obtain ⟨q,hq⟩ := normBasis_coordinates ha f hf z hz
  refine ⟨q,decode_injective ha ?_⟩
  rw [scaledBasis_word,scaledBasis_word,decode_mul,decode_mul,hq,hzz]

private theorem scaledBasis_matrix (f g : Form)
    (hf : Reduced (discriminantSize a) f) (hg : Reduced (discriminantSize a) g)
    (x y : IntPair)
    (he : Ideal.span {decode a ha x}*formIdeal ha f =
      Ideal.span {decode a ha y}*formIdeal ha g) :
    ∃ M : Transform, comp (scaledBasis (wT a) (wN a) x f) M =
      scaledBasis (wT a) (wN a) y g := by
  obtain ⟨p,hp⟩ := scaledBasis_transfer ha f g hf hg x y he (1,0)
  obtain ⟨q,hq⟩ := scaledBasis_transfer ha f g hf hg x y he (0,1)
  refine ⟨columns p q,eq_of_columns _ _ ?_ ?_⟩
  · simpa [applyMat,comp,columns] using hp
  · simpa [applyMat,comp,columns] using hq

/-- An equality of ACTUAL CM ideal classes yields an integral
determinant-one substitution of the associated norm forms. The
positive CM norms ensure the two scaled bases have the same orientation. -/
theorem class_eq_represents (f g : Form)
    (hf : Reduced (discriminantSize a) f) (hg : Reduced (discriminantSize a) g)
    (hc : formClass ha f hf.1 = formClass ha g hg.1) :
    ∃ M, Represents f g M := by
  obtain ⟨x,y,hx,hy,he⟩ := ClassGroup.mk0_eq_mk0_iff.mp hc
  change Ideal.span {x}*formIdeal ha f = Ideal.span {y}*formIdeal ha g at he
  obtain ⟨X,rfl⟩ := decode_surj a ha x
  obtain ⟨Y,rfl⟩ := decode_surj a ha y
  have hX : X ≠ (0,0) := fun h => hx (h ▸ decode_zero ha)
  have hY : Y ≠ (0,0) := fun h => hy (h ▸ decode_zero ha)
  obtain ⟨M,hM⟩ := scaledBasis_matrix ha f g hf hg X Y he
  obtain ⟨N,hN⟩ := scaledBasis_matrix ha g f hg hf Y X he.symm
  have hxD := congrArg det hM
  have hyD := congrArg det hN
  rw [det_comp,det_scaledBasis,det_scaledBasis] at hxD hyD
  let c := normZ (wT a) (wN a) X*(f.A : Int)
  let d := normZ (wT a) (wN a) Y*(g.A : Int)
  have hc' : 0 < c := mul_pos (normZ_pos_of_ne_zero ha X hX) (by exact_mod_cast hf.1)
  have hd' : 0 < d := mul_pos (normZ_pos_of_ne_zero ha Y hY) (by exact_mod_cast hg.1)
  change -c*det M = -d at hxD
  change -d*det N = -c at hyD
  have hp : 0 < det M := by
    by_contra! h
    have hh := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc'.le) h
    omega
  have he1 : det M*det N = 1 := by
    apply mul_left_cancel₀ (neg_ne_zero.mpr hc'.ne')
    rw [← mul_assoc,hxD,hyD,mul_one]
  have hdet := Int.eq_one_of_mul_eq_one_right hp.le he1
  have hcd : c = d := by rw [hdet,mul_one] at hxD; omega
  refine ⟨M,hdet,?_⟩
  intro u v
  have heval := congrArg (fun x => applyMat x (u,v)) hM
  rw [applyMat_comp,scaledBasis_word,scaledBasis_word] at heval
  have hn := congrArg (normZ (wT a) (wN a)) heval
  rw [normZ_mulWord,normZ_mulWord,normBasis_norm a f hf,normBasis_norm a g hg] at hn
  rw [← mul_assoc,← mul_assoc] at hn
  change c * evaluate f (M.u*u+M.v*v) (M.s*u+M.t*v) = d * evaluate g u v at hn
  rw [← hcd] at hn
  exact (mul_left_cancel₀ hc'.ne' hn).symm

/-! Canonical uniqueness: minimum vectors distinguish the chamber sides. -/

private theorem abs_sq (x : Int) : (x.natAbs : Int)^2 = x^2 := by
  simpa only [pow_two] using (Int.natAbs_mul_self' (a := x))

private theorem eval_abs_lower (f : Form) (x y : Int) :
    (f.A : Int)*(x.natAbs : Int)^2 -
        (f.B.natAbs : Int)*(x.natAbs : Int)*(y.natAbs : Int) +
        (f.C : Int)*(y.natAbs : Int)^2 ≤ evaluate f x y := by
  have hh := Int.le_natAbs (a := -(f.B*x*y))
  rw [Int.natAbs_neg] at hh
  simp only [Int.natAbs_mul,Nat.cast_mul] at hh
  unfold evaluate
  rw [abs_sq,abs_sq]
  omega

private theorem eval_coarse {D : Nat} {f : Form} (h : Reduced D f) (x y : Int) :
    (f.A : Int)*((x.natAbs : Int)^2-(x.natAbs : Int)*(y.natAbs : Int)+(y.natAbs : Int)^2)
      ≤ evaluate f x y := by
  have hb : (f.B.natAbs : Int) ≤ f.A := by exact_mod_cast h.2.1
  have hc : (f.A : Int) ≤ f.C := by exact_mod_cast h.2.2.1
  have hB := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb (show 0 ≤ (x.natAbs : Int) by positivity))
    (show 0 ≤ (y.natAbs : Int) by positivity)
  have hC := mul_le_mul_of_nonneg_right hc (sq_nonneg (y.natAbs : Int))
  have hl := eval_abs_lower f x y
  linear_combination hB + hC + hl

theorem reduced_min {D : Nat} {f : Form} (h : Reduced D f) (x y : Int)
    (hn : x ≠ 0 ∨ y ≠ 0) : (f.A : Int) ≤ evaluate f x y := by
  let X : Int := x.natAbs
  let Y : Int := y.natAbs
  let Q : Int := X^2-X*Y+Y^2
  have hq : 1 ≤ Q := by
    by_contra! he
    have hc : Q ≤ 0 := by omega
    change X^2-X*Y+Y^2 ≤ 0 at hc
    have hy : Y = 0 := by
      by_contra hh
      nlinarith [sq_nonneg (2*X-Y),sq_pos_of_ne_zero hh]
    have hx : X = 0 := by
      rw [hy] at hc
      by_contra hh
      nlinarith [sq_pos_of_ne_zero hh]
    change (x.natAbs : Int) = 0 at hx
    change (y.natAbs : Int) = 0 at hy
    exact hn.elim (fun h => h (Int.natAbs_eq_zero.mp (by exact_mod_cast hx)))
      (fun h => h (Int.natAbs_eq_zero.mp (by exact_mod_cast hy)))
  have ht := mul_le_mul_of_nonneg_left hq (show 0 ≤ (f.A : Int) by positivity)
  simpa only [mul_one] using ht.trans (eval_coarse h x y)

private theorem reduced_interval {D : Nat} {f : Form} (h : Reduced D f) :
    -(f.A : Int) < f.B ∧ f.B ≤ f.A := by
  have hlow := Int.le_natAbs (a := -f.B)
  have hhigh := Int.le_natAbs (a := f.B)
  rw [Int.natAbs_neg] at hlow
  have hab := h.2.1
  have hA := h.1
  refine ⟨?_,by omega⟩
  by_contra! hn
  have hb : f.B = -(f.A : Int) := by omega
  have he : f.B.natAbs = f.A := by rw [hb, Int.natAbs_neg, Int.natAbs_natCast]
  have ht := h.2.2.2.1 (Or.inl he)
  omega

theorem reduced_shortest {D : Nat} {f : Form} (hD : 4 < D) (h : Reduced D f)
    (x y : Int) (hn : x ≠ 0 ∨ y ≠ 0) (hval : evaluate f x y ≤ f.A) :
    (x.natAbs = 1 ∧ y = 0) ∨ (x = 0 ∧ y.natAbs = 1 ∧ f.A = f.C) := by
  let X : Int := x.natAbs
  let Y : Int := y.natAbs
  have hA : (0 : Int) < f.A := by exact_mod_cast h.1
  have hco : X^2-X*Y+Y^2 ≤ 1 := by
    have hh := (eval_coarse h x y).trans hval
    change (f.A : Int)*(X^2-X*Y+Y^2) ≤ (f.A : Int) at hh
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hh) hA
  have hx1 : X ≤ 1 := by
    by_contra! he
    have hh : (2 : Int) ≤ X := by omega
    nlinarith [sq_nonneg (2*Y-X),pow_le_pow_left₀ (by decide : (0 : Int) ≤ 2) hh 2]
  have hy1 : Y ≤ 1 := by
    by_contra! he
    have hh : (2 : Int) ≤ Y := by omega
    nlinarith [sq_nonneg (2*X-Y),pow_le_pow_left₀ (by decide : (0 : Int) ≤ 2) hh 2]
  by_cases hx : x = 0
  · have hy : y ≠ 0 := hn.resolve_left (by simp [hx])
    have hya : y.natAbs = 1 := by
      have hh := Int.natAbs_eq_zero.not.mpr hy
      change (y.natAbs : Int) ≤ 1 at hy1
      omega
    have hy2 := abs_sq y
    rw [hya] at hy2
    have hC : (f.C : Int) ≤ f.A := by
      simpa [evaluate,hx,← hy2] using hval
    exact Or.inr ⟨hx,hya,le_antisymm h.2.2.1 (by exact_mod_cast hC)⟩
  · have hxa : x.natAbs = 1 := by
      have hh := Int.natAbs_eq_zero.not.mpr hx
      change (x.natAbs : Int) ≤ 1 at hx1
      omega
    by_cases hy : y = 0
    · exact Or.inl ⟨hxa,hy⟩
    · have hya : y.natAbs = 1 := by
        have hh := Int.natAbs_eq_zero.not.mpr hy
        change (y.natAbs : Int) ≤ 1 at hy1
        omega
      have hl := (eval_abs_lower f x y).trans hval
      rw [hxa,hya] at hl
      simp only [Nat.cast_one,one_pow,mul_one] at hl
      have hB : (f.B.natAbs : Int) ≤ f.A := by exact_mod_cast h.2.1
      have hC : (f.A : Int) ≤ f.C := by exact_mod_cast h.2.2.1
      have heB' : (f.B.natAbs : Int) = f.A := by omega
      have heC' : (f.C : Int) = f.A := by omega
      have heB : f.B.natAbs = f.A := by exact_mod_cast heB'
      have heC : f.C = f.A := by exact_mod_cast heC'
      have hcontent := h.2.2.2.2.1
      rw [heB,heC,Nat.gcd_self,Nat.gcd_self] at hcontent
      have hd := h.2.2.2.2.2
      rw [← abs_sq,heB,heC,hcontent] at hd
      norm_num at hd
      omega

private theorem interval_unique (A x y m : Int) (hA : 0 < A)
    (hx : -A<x ∧ x≤A) (hy : -A<y ∧ y≤A) (he : y=x+2*A*m) :
    y=x ∧ m=0 := by
  have hp : 0 ≤ 2*A := by omega
  have hm : m=0 := by
    by_contra hz
    rcases lt_or_gt_of_ne hz with h | h
    · have hh := mul_le_mul_of_nonneg_left (show m≤-1 by omega) hp
      rw [mul_neg_one] at hh
      omega
    · have hh := mul_le_mul_of_nonneg_left (show 1≤m by omega) hp
      rw [mul_one] at hh
      omega
  exact ⟨by simp [he,hm],hm⟩

theorem canonical_reduced {D : Nat} {f g : Form} (hD : 4 < D)
    (hf : Reduced D f) (hg : Reduced D g) (M : Transform) (hM : Represents f g M) :
    f = g := by
  obtain ⟨hd,hq⟩ := hM
  change M.u*M.t-M.v*M.s=1 at hd
  have hnl : M.u≠0 ∨ M.s≠0 := by
    by_contra! hn
    simp [hn.1,hn.2] at hd
  have hnr : M.t≠0 ∨ -M.s≠0 := by
    by_contra! hn
    have hs : M.s=0 := neg_eq_zero.mp hn.2
    simp [hn.1,hs] at hd
  have hfirst : evaluate f M.u M.s = (g.A : Int) := by
    have he := hq 1 0
    simpa [evaluate] using he.symm
  have hrev : evaluate g M.t (-M.s) = (f.A : Int) := by
    have he := hq M.t (-M.s)
    have h1 : M.u*M.t+M.v*(-M.s)=1 := by linear_combination hd
    have h0 : M.s*M.t+M.t*(-M.s)=0 := by ring
    rw [h1,h0] at he
    simpa [evaluate] using he
  have hfa := reduced_min hf M.u M.s hnl
  have hga := reduced_min hg M.t (-M.s) hnr
  rw [hfirst] at hfa
  rw [hrev] at hga
  have hAg : g.A = f.A := by exact_mod_cast le_antisymm hga hfa
  have hA : (0 : Int) < f.A := by exact_mod_cast hf.1
  have hB1 := reduced_interval hf
  have hB2 := reduced_interval hg
  rw [hAg] at hB2
  have hCformula : (g.C : Int) = (f.A : Int)*M.v^2 + f.B*M.v*M.t + (f.C : Int)*M.t^2 := by
    simpa [evaluate] using hq 0 1
  have hBformula : g.B = 2*(f.A : Int)*M.u*M.v +
      f.B*(M.u*M.t+M.v*M.s)+2*(f.C : Int)*M.s*M.t := by
    have h11 := hq 1 1
    have h10 := hq 1 0
    have h01 := hq 0 1
    simp [evaluate] at h11 h10 h01
    linear_combination h11-h10-h01
  have hvalue : evaluate f M.u M.s ≤ f.A := by rw [hfirst,hAg]
  have finish (hb : f.B=g.B) (hc : f.C=g.C) : f = g := by
    cases f
    cases g
    simp only [Form.mk.injEq]
    exact ⟨hAg.symm,hb,hc⟩
  rcases reduced_shortest hD hf M.u M.s hnl hvalue with ⟨hu,hs⟩ | ⟨hu,hs,hac⟩
  · have hu2 := abs_sq M.u
    rw [hu] at hu2
    norm_num at hu2
    have hun : M.u ≠ 0 := fun h => by simp [h] at hu2
    rw [hs,mul_zero,sub_zero] at hd
    have htu : M.t=M.u := by
      apply mul_left_cancel₀ hun
      rw [hd,← pow_two,← hu2]
    have hb : g.B=f.B+2*(f.A : Int)*(M.u*M.v) := by
      rw [htu,hs] at hBformula
      linear_combination hBformula - f.B*hu2
    obtain ⟨hbe,hv0⟩ := interval_unique (f.A : Int) f.B g.B (M.u*M.v) hA hB1 hB2 hb
    have hv := (mul_eq_zero.mp hv0).resolve_left hun
    rw [htu,hv,← hu2] at hCformula
    simp at hCformula
    exact finish hbe.symm (by exact_mod_cast hCformula.symm)
  · have hs2 := abs_sq M.s
    rw [hs] at hs2
    norm_num at hs2
    have hsn : M.s ≠ 0 := fun h => by simp [h] at hs2
    rw [hu,zero_mul,zero_sub] at hd
    have hvs : M.v= -M.s := by
      apply mul_right_cancel₀ hsn
      have hh : M.v*M.s = -1 := by omega
      rw [hh,neg_mul,← pow_two,← hs2]
    have hB0 : 0 ≤ f.B := hf.2.2.2.1 (Or.inr hac)
    have hBlt : f.B < (f.A : Int) := by
      by_contra! h
      have hh : f.B = (f.A : Int) := by omega
      have hab : f.B.natAbs=f.A := by simp [hh]
      have hcontent := hf.2.2.2.2.1
      rw [hab,← hac,Nat.gcd_self,Nat.gcd_self] at hcontent
      have he := hf.2.2.2.2.2
      rw [hh,← hac,hcontent] at he
      norm_num at he
      omega
    have hneg : -(f.A : Int) < -f.B ∧ -f.B ≤ f.A := by omega
    have hb : g.B= -f.B+2*(f.A : Int)*(M.s*M.t) := by
      rw [hu,hvs,← hac] at hBformula
      linear_combination hBformula + f.B*hs2
    obtain ⟨hbe,ht0⟩ := interval_unique (f.A : Int) (-f.B) g.B (M.s*M.t) hA hneg hB2 hb
    have ht := (mul_eq_zero.mp ht0).resolve_left hsn
    have hCe : g.C=f.A := by
      rw [hvs,ht,neg_pow_two,← hs2] at hCformula
      simp at hCformula
      exact_mod_cast hCformula
    have hb' : 0 ≤ g.B := hg.2.2.2.1 (Or.inr (hAg.trans hCe.symm))
    exact finish (by omega) (hac.symm.trans hCe.symm)

/-- Exactly one of the checked reduced tuples can represent a given
actual CM ideal class; this includes both boundary sign conventions. -/
theorem reduced_class_unique (f g : Form)
    (hf : Reduced (discriminantSize a) f) (hg : Reduced (discriminantSize a) g)
    (hc : formClass ha f hf.1 = formClass ha g hg.1) : f=g := by
  have hd : 4 < discriminantSize a := by
    have hp : a.Prime := Fact.out
    have ho := hp.mod_two_eq_one_iff_ne_two.mpr (by omega)
    rcases SharedCMWitness.discriminantSize_choice a with he | he <;> omega
  obtain ⟨M,hm⟩ := class_eq_represents ha f g hf hg hc
  exact canonical_reduced hd hf hg M hm

/-- The order on the executable list is now an indexing of actual
classes. Only referring to the abstract class object is noncomputable. -/
noncomputable def classAt
    (i : Fin (ConductorReducedEnum.enumerate (discriminantSize a)).length) :
    ClassGroup (𝓞 (RawCM a)) :=
  let f := (ConductorReducedEnum.enumerate (discriminantSize a)).get i
  let hf := (ConductorReducedEnum.mem_enumerate _ f).mp (List.get_mem ..)
  formClass ha f hf.1

theorem classAt_bijective : Function.Bijective (classAt ha) := by
  let L := ConductorReducedEnum.enumerate (discriminantSize a)
  constructor
  · intro i j he
    have hi : Reduced (discriminantSize a) (L.get i) :=
      (ConductorReducedEnum.mem_enumerate _ _).mp (List.get_mem ..)
    have hj : Reduced (discriminantSize a) (L.get j) :=
      (ConductorReducedEnum.mem_enumerate _ _).mp (List.get_mem ..)
    exact (ConductorReducedEnum.enumerate_nodup _).get_inj_iff.mp
      (reduced_class_unique ha _ _ hi hj he)
  · intro c
    obtain ⟨f,hA,hm,hc⟩ := ConductorIdealClass.reduced_list_covers_classes ha c
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
    exact ⟨i,by simpa only [classAt,hi] using hc⟩

/-- An exact class number, given by the length of the existing executable
enumeration. This does not give the ideal-class multiplication table. -/
theorem class_number_eq_length (ha0 : 3 < a) :
    Nat.card (ClassGroup (𝓞 (RawCM a))) =
      (ConductorReducedEnum.enumerate (discriminantSize a)).length := by
  rw [Nat.card_congr (Equiv.ofBijective (classAt ha0) (classAt_bijective ha0)).symm,
    Nat.card_fin]

-- A kernel-checked count of the actual class group in the two conventions.
example [Fact (Nat.Prime 23)] : Nat.card (ClassGroup (𝓞 (RawCM 23))) = 3 := by
  rw [class_number_eq_length (a := 23) (by decide)]
  change (ConductorReducedEnum.enumerate 23).length = 3
  have h : Nat.sqrt (23/3) = 2 := by symm; exact Nat.eq_sqrt.mpr (by decide)
  unfold ConductorReducedEnum.enumerate ConductorReducedEnum.candidates ConductorReducedEnum.leading
  rw [h]
  decide

example [Fact (Nat.Prime 5)] : Nat.card (ClassGroup (𝓞 (RawCM 5))) = 2 := by
  rw [class_number_eq_length (a := 5) (by decide)]
  change (ConductorReducedEnum.enumerate 20).length = 2
  have h : Nat.sqrt (20/3) = 2 := by symm; exact Nat.eq_sqrt.mpr (by decide)
  unfold ConductorReducedEnum.enumerate ConductorReducedEnum.candidates ConductorReducedEnum.leading
  rw [h]
  decide

end PrimeFieldFactorization.ConductorClassEquiv
