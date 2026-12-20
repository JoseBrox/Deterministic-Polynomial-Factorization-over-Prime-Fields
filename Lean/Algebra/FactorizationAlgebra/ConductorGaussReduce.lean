import FactorizationAlgebra.ConductorReducedEnum
import Mathlib.RingTheory.ClassGroup.Basic

namespace PrimeFieldFactorization.ConductorGaussReduce
open ConductorCMOrder ConductorPrincipalWords ConductorIdealTrace ConductorReducedForm QuadraticConductorBatch
open SharedCMWitness (discriminantSize)
open scoped NumberField nonZeroDivisors

def content (f : Form) : Nat := Nat.gcd f.A (Nat.gcd f.B.natAbs f.C)

def Valid (D : Nat) (f : Form) : Prop :=
  0 < f.A ∧ 0 < f.C ∧ content f = 1 ∧ f.B^2+(D : Int) = 4*(f.A : Int)*(f.C : Int)

def shearC (f : Form) (m : Int) : Int := f.C+f.B*m+(f.A : Int)*m^2

def shear (f : Form) (m : Int) : Form :=
  ⟨f.A,f.B+2*(f.A : Int)*m,(shearC f m).toNat⟩

def turn (f : Form) : Form := ⟨f.C,-f.B,f.A⟩

def shift (f : Form) : Int := ((f.A : Int)-f.B)/(2*(f.A : Int))

private theorem shear_disc (D : Nat) (f : Form) (m : Int) (h : Valid D f) :
    (shear f m).B^2+(D : Int) = 4*(f.A : Int)*shearC f m := by
  dsimp [shear,shearC]
  linear_combination h.2.2.2

private theorem shear_cast_C (D : Nat) (f : Form) (m : Int) (hD : 0 < D) (h : Valid D f) :
    ((shear f m).C : Int) = shearC f m := by
  have ha : (0 : Int) < f.A := by exact_mod_cast h.1
  have hd : (0 : Int) < D := by exact_mod_cast hD
  have he := shear_disc D f m h
  have hc : 0 < shearC f m := by
    by_contra! hz
    have hh := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4*(f.A : Int) by positivity) hz
    nlinarith [sq_nonneg (shear f m).B]
  exact Int.toNat_of_nonneg hc.le

private theorem content_dvd (f : Form) (d : Nat) :
    d ∣ content f ↔ (d : Int) ∣ (f.A : Int) ∧ (d : Int) ∣ f.B ∧ (d : Int) ∣ (f.C : Int) := by
  rw [content, Nat.dvd_gcd_iff, Nat.dvd_gcd_iff]
  exact and_congr Int.natCast_dvd_natCast.symm
    (and_congr (Int.natCast_dvd_natCast.symm.trans Int.dvd_natAbs)
      Int.natCast_dvd_natCast.symm)

private theorem shear_content (D : Nat) (f : Form) (m : Int) (hD : 0 < D) (h : Valid D f) :
    content (shear f m) = content f := by
  have hc := shear_cast_C D f m hD h
  have iff_dvd (d : Nat) : d ∣ content (shear f m) ↔ d ∣ content f := by
    rw [content_dvd,content_dvd,hc]
    change ((d : Int) ∣ (f.A : Int) ∧ (d : Int) ∣ (f.B+2*(f.A : Int)*m) ∧
        (d : Int) ∣ shearC f m) ↔ _
    apply and_congr_right
    intro ha
    have da (z : Int) : (d : Int) ∣ (f.A : Int)*z := dvd_mul_of_dvd_left ha _
    have dam : (d : Int) ∣ 2*(f.A : Int)*m := by
      simpa only [mul_assoc, mul_comm (2 : Int) (f.A : Int)] using da (2*m)
    constructor
    · rintro ⟨hb,hc'⟩
      have hb' : (d : Int) ∣ f.B := by
        simpa using dvd_sub hb dam
      refine ⟨hb',?_⟩
      have hx := dvd_sub (dvd_sub hc' (da (m^2))) (dvd_mul_of_dvd_left hb' m)
      simpa [shearC, add_sub_cancel_right] using hx
    · rintro ⟨hb,hd⟩
      exact ⟨dvd_add hb dam, dvd_add (dvd_add hd (dvd_mul_of_dvd_left hb m)) (da (m^2))⟩
  exact Nat.dvd_antisymm ((iff_dvd _).mp dvd_rfl) ((iff_dvd _).mpr dvd_rfl)

theorem shear_valid (D : Nat) (f : Form) (m : Int) (hD : 0 < D) (h : Valid D f) :
    Valid D (shear f m) := by
  have hc := shear_cast_C D f m hD h
  have hd : (0 : Int) < D := by exact_mod_cast hD
  refine ⟨h.1,?_,(shear_content D f m hD h).trans h.2.2.1,?_⟩
  · have hh := shear_disc D f m h
    by_contra! hn
    have hn0 : (shear f m).C = 0 := by omega
    rw [hn0, Nat.cast_zero] at hc
    rw [← hc, mul_zero] at hh
    nlinarith [sq_nonneg (shear f m).B]
  · change (shear f m).B^2+(D : Int) = 4*(f.A : Int)*((shear f m).C : Int)
    rw [hc,shear_disc D f m h]

theorem turn_valid (D : Nat) (f : Form) (h : Valid D f) : Valid D (turn f) := by
  refine ⟨h.2.1,h.1,?_,?_⟩
  · simpa [content,turn,Nat.gcd_comm,Nat.gcd_left_comm,Nat.gcd_assoc] using h.2.2.1
  · simpa [turn,mul_left_comm,mul_comm,mul_assoc] using h.2.2.2

theorem normalized_middle (f : Form) (h : 0 < f.A) :
    -(f.A : Int) < (shear f (shift f)).B ∧ (shear f (shift f)).B ≤ f.A := by
  have ha : (0 : Int) < f.A := by exact_mod_cast h
  let d : Int := 2*(f.A : Int)
  let q : Int := ((f.A : Int)-f.B)/d
  let r : Int := ((f.A : Int)-f.B)%d
  have hp : 0 < d := by dsimp [d]; omega
  have hl : 0 ≤ r := Int.emod_nonneg _ hp.ne'
  have hu : r < d := Int.emod_lt_of_pos _ hp
  have hh : q*d+r = (f.A : Int)-f.B := Int.ediv_mul_add_emod _ _
  rw [mul_comm q d] at hh
  change -(f.A : Int) < f.B+d*q ∧ f.B+d*q ≤ f.A
  change r < 2*(f.A : Int) at hu
  omega

private theorem toReduced {D : Nat} {f : Form} (h : Valid D f)
    (hB : -(f.A : Int) < f.B ∧ f.B ≤ f.A)
    (hc : f.A ≤ f.C) (htie : f.A = f.C → 0 ≤ f.B) : Reduced D f := by
  have hb : f.B.natAbs ≤ f.A := by
    rcases Int.natAbs_eq f.B with he | he <;> omega
  refine ⟨h.1,hb,hc,?_,h.2.2.1,h.2.2.2⟩
  rintro (he|he)
  · rcases Int.natAbs_eq f.B with hB'|hB' <;> omega
  · exact htie he

private theorem tieReduced {D : Nat} {f : Form} (h : Valid D f)
    (hB : -(f.A : Int) < f.B ∧ f.B ≤ f.A)
    (he : f.C = f.A) (hn : f.B < 0) : Reduced D (turn f) := by
  apply toReduced (turn_valid D f h)
  · change -(f.C : Int) < -f.B ∧ -f.B ≤ f.C
    omega
  · exact he.le
  · intro _
    exact (neg_pos.mpr hn).le

/-- An explicit integral change of variables, not a bare equivalence tag. -/
structure Transform where
  u : Int
  v : Int
  s : Int
  t : Int

def det (x : Transform) : Int := x.u*x.t-x.v*x.s

def comp (x y : Transform) : Transform :=
  ⟨x.u*y.u+x.v*y.s,x.u*y.v+x.v*y.t,x.s*y.u+x.t*y.s,x.s*y.v+x.t*y.t⟩

def translation (m : Int) : Transform := ⟨1,m,0,1⟩
def rotation : Transform := ⟨0,-1,1,0⟩
def evaluate (f : Form) (x y : Int) : Int := f.A*x^2+f.B*x*y+f.C*y^2

def Represents (f g : Form) (M : Transform) : Prop :=
  det M = 1 ∧ ∀ x y, evaluate g x y = evaluate f (M.u*x+M.v*y) (M.s*x+M.t*y)

theorem represents_comp {f g h : Form} {X Y : Transform}
    (hx : Represents f g X) (hy : Represents g h Y) : Represents f h (comp X Y) := by
  constructor
  · have he : det (comp X Y) = det X*det Y := by unfold det comp; ring
    simp [he,hx.1,hy.1]
  · intro x y
    rw [hy.2,hx.2]
    unfold comp
    congr 1 <;> ring

theorem represents_shear (D : Nat) (f : Form) (m : Int) (hD : 0 < D) (h : Valid D f) :
    Represents f (shear f m) (translation m) := by
  refine ⟨by simp [det,translation],?_⟩
  intro x y
  unfold evaluate
  rw [shear_cast_C D f m hD h]
  dsimp [shear,translation,shearC]
  ring

theorem represents_turn (f : Form) : Represents f (turn f) rotation := by
  refine ⟨by simp [det,rotation],?_⟩
  intro x y
  simp [evaluate,turn,rotation]
  ring

/-- The arithmetic moves are retained separately for the actual ideal
interpretation, rather than asking a caller to assert that the endpoint
ideal is in the input class. -/
inductive Moves : Form → Form → Prop
  | refl (f : Form) : Moves f f
  | shearStep (f : Form) (m : Int) {g : Form} (rest : Moves (shear f m) g) : Moves f g
  | turnStep (f : Form) {g : Form} (rest : Moves (turn f) g) : Moves f g

def reduceFuel : Nat → Form → Option (Form × Transform)
  | 0, _ => none
  | fuel+1, f =>
    let m := shift f
    let g := shear f m
    if g.C < g.A then do
      let p ← reduceFuel fuel (turn g)
      pure (p.1, comp (comp (translation m) rotation) p.2)
    else if g.C = g.A ∧ g.B < 0 then some (turn g,comp (translation m) rotation)
    else some (g,translation m)

theorem reduceFuel_ok (D fuel : Nat) (hD : 0 < D) (f : Form)
    (h : Valid D f) (hf : f.A ≤ fuel) :
    ∃ g M, reduceFuel fuel f = some (g,M) ∧ Reduced D g ∧ Represents f g M ∧ Moves f g := by
  induction fuel generalizing f with
  | zero => have hp := h.1; omega
  | succ fuel ih =>
    let m := shift f
    let g := shear f m
    have hg := shear_valid D f m hD h
    have hb := normalized_middle f h.1
    have hu := represents_shear D f m hD h
    by_cases hlt : g.C < g.A
    · have hsmall : (turn g).A ≤ fuel := by
        change g.C ≤ fuel
        have hga : g.A = f.A := rfl
        omega
      obtain ⟨w,M,hr,hw,hv,hm⟩ := ih (turn g) (turn_valid D g hg) hsmall
      refine ⟨w,comp (comp (translation m) rotation) M,?_,hw,
        represents_comp (represents_comp hu (represents_turn g)) hv,
        .shearStep f m (.turnStep g hm)⟩
      change (if g.C < g.A then (do
        let p ← reduceFuel fuel (turn g)
        pure (p.1, comp (comp (translation m) rotation) p.2)) else _) = _
      rw [ite_eq_left hlt, hr]
      rfl
    · by_cases ht : g.C = g.A ∧ g.B < 0
      · refine ⟨turn g,comp (translation m) rotation,?_,tieReduced hg hb ht.1 ht.2,
          represents_comp hu (represents_turn g),.shearStep f m (.turnStep g (.refl _))⟩
        change (if g.C < g.A then _ else if g.C = g.A ∧ g.B < 0 then
          some (turn g,comp (translation m) rotation) else
          some (g,translation m)) = _
        rw [ite_eq_right hlt,ite_eq_left ht]
      · have hc : g.A ≤ g.C := by omega
        have hs : g.A = g.C → 0 ≤ g.B := fun hh => le_of_not_gt (fun hn => ht ⟨hh.symm,hn⟩)
        refine ⟨g,translation m,?_,toReduced hg hb hc hs,hu,.shearStep f m (.refl _)⟩
        change (if g.C < g.A then _ else if g.C = g.A ∧ g.B < 0 then
          some (turn g,comp (translation m) rotation) else some (g,translation m)) = _
        rw [ite_eq_right hlt,ite_eq_right ht]

/-- Every recursive transition has a strictly smaller positive leading
coefficient. The input A is therefore sufficient fuel; no claim about
a sharper count or bit cost is made. -/
def reduce (f : Form) : Option (Form × Transform) := reduceFuel f.A f

theorem reduce_ok (D : Nat) (hD : 0 < D) (f : Form) (h : Valid D f) :
    ∃ g M, reduce f = some (g,M) ∧ Reduced D g ∧ Represents f g M ∧ Moves f g :=
  reduceFuel_ok D f.A hD f h le_rfl

/-! The two moves on actual CM ideals. These identities apply before
reduction, so they cannot assume the reduced endpoint is in the input class. -/

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

omit [Fact a.Prime] in
private theorem valid_shift_exact (f : Form) (h : Valid (discriminantSize a) f) :
    2*shiftWord (wT a) f = f.B+(wT a : Int) := by
  have ht := parity_parameters a
  have ht' : (wT a : ℤ)^2 + (discriminantSize a : ℤ) = 4*(wN a : ℤ) := by
    exact_mod_cast ht
  have hh : f.B^2+(wN a : ℤ)*4 = (wT a : ℤ)^2+((f.A : ℤ)*(f.C : ℤ))*4 := by
    linear_combination h.2.2.2-ht'
  have hm := congrArg (fun z : ℤ => z%4) hh
  simp only [Int.add_mul_emod_self_right, Int.sq_emod_four] at hm
  have hr : (f.B+(wT a : ℤ))%2 = 0 := by omega
  unfold shiftWord
  omega

omit [Fact a.Prime] in
private theorem valid_root (f : Form) (h : Valid (discriminantSize a) f) :
    let k := shiftWord (wT a) f
    k^2-(wT a : ℤ)*k+(wN a : ℤ) = (f.A : ℤ)*f.C := by
  let k := shiftWord (wT a) f
  change k^2-(wT a : ℤ)*k+(wN a : ℤ) = _
  have hk := valid_shift_exact f h
  change 2*k = f.B+(wT a : ℤ) at hk
  have he : (2*k-(wT a : ℤ))^2 = f.B^2 := by rw [hk, add_sub_cancel_right]
  have ht : (wT a : ℤ)^2+(discriminantSize a : ℤ) = 4*(wN a : ℤ) := by
    exact_mod_cast parity_parameters a
  nlinarith [h.2.2.2,he]

omit [Fact a.Prime] in
private theorem disc_pos (h : 3 < a) : 0 < discriminantSize a := by
  rcases SharedCMWitness.discriminantSize_choice a with he | he <;> omega

noncomputable def formIdeal (f : Form) : Ideal (𝓞 (RawCM a)) :=
  genIdeal ha (words (formWords (wT a) f))

private theorem decode_const (n : Int) : decode a ha (n,0) = (n : 𝓞 (RawCM a)) := by
  simp [decode,intImage]

private theorem formIdeal_pair (f : Form) :
    formIdeal ha f =
      Ideal.span {(f.A : 𝓞 (RawCM a)), decode a ha (-shiftWord (wT a) f,1)} := by
  unfold formIdeal genIdeal
  congr 1
  ext z
  simp [genSet, words, formWords, decode_const, eq_comm]

private theorem formIdeal_ne_zero (f : Form) (hA : 0 < f.A) : formIdeal ha f ≠ 0 := by
  intro he
  have hm : (f.A : 𝓞 (RawCM a)) ∈ formIdeal ha f := by
    rw [formIdeal_pair ha]
    exact Ideal.subset_span (by simp)
  have hz : (f.A : 𝓞 (RawCM a)) = 0 := by
    rw [he] at hm
    exact Ideal.mem_bot.mp hm
  exact (Nat.cast_ne_zero.mpr hA.ne') hz

noncomputable def formClass (f : Form) (hA : 0 < f.A) : ClassGroup (𝓞 (RawCM a)) :=
  ClassGroup.mk0 ⟨formIdeal ha f,mem_nonZeroDivisors_iff_ne_zero.mpr (formIdeal_ne_zero ha f hA)⟩

/-- A shear changes the second literal word by an integral multiple
of the first, so the two generated ideals coincide, not just their classes. -/
theorem shear_formIdeal (f : Form) (m : Int) (h : Valid (discriminantSize a) f) :
    formIdeal ha (shear f m) = formIdeal ha f := by
  have hs := shear_valid _ f m (disc_pos ha) h
  have h1 := valid_shift_exact f h
  have h2 := valid_shift_exact (shear f m) hs
  have hk : shiftWord (wT a) (shear f m) = shiftWord (wT a) f+(f.A : ℤ)*m := by
    change 2*shiftWord (wT a) (shear f m) = f.B+2*(f.A : ℤ)*m+(wT a : ℤ) at h2
    have hh : 2*(f.A : ℤ)*m = 2*((f.A : ℤ)*m) := by ring
    omega
  let w := decode a ha (-shiftWord (wT a) f,1)
  let A := (f.A : 𝓞 (RawCM a))
  have hd : decode a ha (-shiftWord (wT a) (shear f m),1) = w + ((-m : ℤ) : 𝓞 (RawCM a))*A := by
    have hc : decode a ha ((f.A : ℤ),0) = A := by simp [decode_const,A]
    rw [← hc]
    change _ = decode a ha (-shiftWord (wT a) f,1)+((-m : ℤ) : 𝓞 (RawCM a))*decode a ha ((f.A : ℤ),0)
    rw [← decode_scale, ← decode_add]
    congr 1
    apply Prod.ext
    · simp [addWord,scaleWord,hk]
      ring
    · simp [addWord,scaleWord]
  rw [formIdeal_pair ha, formIdeal_pair ha, hd]
  change Ideal.span {A,w+((-m : ℤ) : 𝓞 (RawCM a))*A} = Ideal.span {A,w}
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro x hmem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.add_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · apply Ideal.span_le.mpr
    intro x hmem
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hmem
    rcases hmem with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · have he : w + ((-m : ℤ) : 𝓞 (RawCM a))*A - ((-m : ℤ) : 𝓞 (RawCM a))*A = w := by ring
      exact he ▸ Ideal.sub_mem _ (Ideal.subset_span (by simp))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- The orientation-preserving quarter-turn scales the two actual
ideals by nonzero principal factors: (C)I=(ω−k)I_turn. -/
theorem turn_formClass (f : Form) (h : Valid (discriminantSize a) f) :
    formClass ha f h.1 = formClass ha (turn f) h.2.1 := by
  have ht := turn_valid _ f h
  let k := shiftWord (wT a) f
  let k' := shiftWord (wT a) (turn f)
  have he : k' = (wT a : ℤ)-k := by
    have h1 := valid_shift_exact f h
    have h2 := valid_shift_exact (turn f) ht
    change 2*k=f.B+(wT a : ℤ) at h1
    change 2*k'= -f.B+(wT a : ℤ) at h2
    omega
  let x := decode a ha (-k,1)
  let y := decode a ha (-k',1)
  let A := (f.A : 𝓞 (RawCM a))
  let C := (f.C : 𝓞 (RawCM a))
  have hx : x ≠ 0 := by
    intro hz
    have hh : decode a ha (-k,1) = decode a ha (0,0) := by
      rw [decode_const,Int.cast_zero]
      exact hz
    have he := congrArg (fun u : 𝓞 (RawCM a) => encode a u) hh
    simp only [encode_decode, Prod.mk.injEq, one_ne_zero, and_false] at he
  have hxy : x*y = -(C*A) := by
    change decode a ha (-k,1)*decode a ha (-k',1) = _
    rw [← decode_mul]
    have hw : mulWord (wT a) (wN a) (-k,1) (-k',1) = (-(f.A : ℤ)*f.C,0) := by
      have hh := valid_root f h
      change k^2-(wT a : ℤ)*k+(wN a : ℤ) = (f.A : ℤ)*f.C at hh
      apply Prod.ext
      · change (-k)*(-k')-(wN a : ℤ)*1*1 = -(f.A : ℤ)*f.C
        rw [he]
        nlinarith
      · change (-k)*1+1*(-k')+(wT a : ℤ)*1*1 = 0
        rw [he]
        ring
    rw [hw,decode_const]
    simp [C,A,mul_comm]
  apply ClassGroup.mk0_eq_mk0_iff.mpr
  refine ⟨C,x,Nat.cast_ne_zero.mpr h.2.1.ne',hx,?_⟩
  change Ideal.span {C}*formIdeal ha f = Ideal.span {x}*formIdeal ha (turn f)
  rw [formIdeal_pair ha, formIdeal_pair ha]
  change Ideal.span {C}*Ideal.span {A,x} = Ideal.span {x}*Ideal.span {C,y}
  rw [Ideal.span_insert,Ideal.span_insert,Ideal.mul_sup,Ideal.mul_sup]
  simp only [Ideal.span_singleton_mul_span_singleton,hxy,Ideal.span_singleton_neg]
  rw [mul_comm x C, sup_comm]

theorem moves_formClass {f g : Form} (m : Moves f g) (h : Valid (discriminantSize a) f) :
    ∃ hg : Valid (discriminantSize a) g, formClass ha f h.1 = formClass ha g hg.1 := by
  induction m with
  | refl f => exact ⟨h,rfl⟩
  | shearStep f n rest ih =>
    have hv := shear_valid _ f n (disc_pos ha) h
    obtain ⟨hg,he⟩ := ih hv
    have hh : formClass ha f h.1 = formClass ha (shear f n) hv.1 := by
      unfold formClass
      apply congrArg ClassGroup.mk0
      apply Subtype.ext
      exact (shear_formIdeal ha f n h).symm
    exact ⟨hg,hh.trans he⟩
  | turnStep f rest ih =>
    obtain ⟨hg,he⟩ := ih (turn_valid _ f h)
    exact ⟨hg,(turn_formClass ha f h).trans he⟩

/-- A supplied positive primitive form has an actual representative of
the same CM ideal class in the executable reduced list. This does not
assert that every ideal class has already been supplied as a form. -/
theorem reduce_cm_class (f : Form) (h : Valid (discriminantSize a) f) :
    ∃ (g : Form) (M : Transform) (hg : 0 < g.A),
      reduce f = some (g,M) ∧ Represents f g M ∧
        g ∈ ConductorReducedEnum.enumerate (discriminantSize a) ∧
        formClass ha f h.1 = formClass ha g hg := by
  obtain ⟨g,M,he,hr,hM,hm⟩ := reduce_ok _ (disc_pos ha) f h
  obtain ⟨hg,hc⟩ := moves_formClass ha hm h
  exact ⟨g,M,hg.1,he,hM,(ConductorReducedEnum.mem_enumerate _ _).mpr hr,hc⟩

-- A true recursive swap, the boundary sign, and the final A=C tie.
example : (reduce ⟨6,1,1⟩).map (fun p => (p.1.A,p.1.B,p.1.C,det p.2)) =
    some (1,1,6,1) := by decide
example : (reduce ⟨2,-2,3⟩).map (fun p => (p.1.A,p.1.B,p.1.C)) =
    some (2,2,3) := by decide
example : (reduce ⟨2,-1,2⟩).map (fun p => (p.1.A,p.1.B,p.1.C)) =
    some (2,1,2) := by decide

end PrimeFieldFactorization.ConductorGaussReduce
