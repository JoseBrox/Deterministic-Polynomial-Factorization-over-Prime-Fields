import FactorizationAlgebra.CyclotomicDegree
import FactorizationAlgebra.NativeFrobeniusDiscovery
import Mathlib.Data.Nat.PadicValNat

namespace PrimeFieldFactorization.CyclotomicReferenceInput
open Polynomial CyclotomicPrimary
open scoped BigOperators

/-- Exhaustive dense finite coefficient table. Used only for a
reference producer, not in the advertised tariff. -/
def words (p : Nat) : (d : Nat) → List (Vector (ZMod p) d)
  | 0 => [#v[]]
  | d+1 => (words p d).flatMap fun w => (List.range p).map (fun c : Nat => w.push (c : ZMod p))

theorem words_complete (p : Nat) [NeZero p] (d : Nat) (w : Vector (ZMod p) d) :
    w ∈ words p d := by
  induction d with
  | zero => simp [words,Vector.eq_empty (xs := w)]
  | succ d ih =>
    apply List.mem_flatMap.mpr
    refine ⟨w.pop,ih w.pop,List.mem_map.mpr ⟨w.back.val,List.mem_range.mpr (ZMod.val_lt _),?_⟩⟩
    rw [ZMod.natCast_zmod_val,Vector.push_pop_back]

def monicRead {p d : Nat} (t : Vector (ZMod p) d) (i : Nat) : ZMod p :=
  if i=d then 1 else NativeFrobenius.read t i

noncomputable def monicPoly {p d : Nat} (t : Vector (ZMod p) d) : (ZMod p)[X] :=
  X^d+ExactMonic.poly d (NativeFrobenius.read t)

theorem monicPoly_monic {p d : Nat} [Fact p.Prime] (t : Vector (ZMod p) d) : (monicPoly t).Monic :=
  monic_X_pow_add (ExactMonic.poly_degree_lt d _)

theorem monicPoly_degree {p d : Nat} [Fact p.Prime] (t : Vector (ZMod p) d) : (monicPoly t).natDegree=d := by
  unfold monicPoly
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  simpa only [degree_X_pow] using ExactMonic.poly_degree_lt d (NativeFrobenius.read t)

theorem monicPoly_coeff {p d : Nat} (t : Vector (ZMod p) d) (i : Nat) :
    (monicPoly t).coeff i = monicRead t i := by
  rw [monicPoly,coeff_add,coeff_X_pow,ExactMonic.coeff_poly,monicRead]
  by_cases h : i=d
  · subst i
    simp
  · by_cases hi : i<d <;> simp [h,hi,NativeFrobenius.read]

theorem monicPoly_surjective {p : Nat} (f : (ZMod p)[X]) (hf : f.Monic) :
    ∃ t : Vector (ZMod p) f.natDegree, monicPoly t=f := by
  refine ⟨NativeFrobenius.pack f.natDegree f.coeff,?_⟩
  ext i
  rw [monicPoly_coeff,monicRead]
  by_cases h : i=f.natDegree
  · subst i
    simp [hf.coeff_natDegree]
  · by_cases hi : i<f.natDegree
    · simp [h,NativeFrobenius.read_pack _ _ hi]
    · have hlt : f.natDegree < i := by omega
      simp [h,NativeFrobenius.read,hi,coeff_eq_zero_of_natDegree_lt hlt]

def geometricWord (p r : Nat) (i : Nat) : ZMod p := if i<r then 1 else 0

theorem geometricWord_coeff (p r i : Nat) :
    (primeCyclotomic p r).coeff i = geometricWord p r i := by
  simp only [primeCyclotomic,finsetSum_coeff,coeff_X_pow]
  simpa only [geometricWord,Finset.mem_range] using
    (Finset.sum_ite_eq (Finset.range r) i (fun _ => (1 : ZMod p)))

private theorem geometricWord_poly (p r c : Nat) (h : r ≤ c) :
    ExactMonic.poly c (geometricWord p r)=primeCyclotomic p r := by
  ext i
  rw [ExactMonic.coeff_poly,geometricWord_coeff]
  by_cases hi : i<c
  · simp [hi]
  · have hh : ¬ i<r := by omega
    simp [hi,geometricWord,hh]

private theorem cyclo_ne_zero (p r : Nat) [Fact p.Prime] (hr : 1<r) : primeCyclotomic p r ≠ 0 := by
  intro h
  have he := congrArg (fun f : (ZMod p)[X] => f.coeff 1) h
  simp [geometricWord_coeff,geometricWord,hr] at he

private theorem cyclo_not_unit (p r : Nat) [Fact p.Prime] (hr : 1<r) : ¬ IsUnit (primeCyclotomic p r) := by
  intro hu
  have h := coeff_eq_zero_of_natDegree_lt (show (primeCyclotomic p r).natDegree < 1 by
    rw [natDegree_eq_zero_of_isUnit hu]; decide)
  simp [geometricWord_coeff,geometricWord,hr] at h

private theorem cyclo_degree_bound (p r : Nat) :
    (primeCyclotomic p r).natDegree ≤ r-1 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [geometricWord_coeff,geometricWord,show ¬i<r by omega]

/-- Real candidate division using the existing dense monic reduction,
with the full geometric-sum word as numerator. -/
def divisorFlag {p d : Nat} (r : Nat) (t : Vector (ZMod p) d) : Bool :=
  decide (NativeFrobenius.reducePacked d (monicRead t) r
    (NativeFrobenius.pack (d+r) (geometricWord p r)) = NativeFrobenius.pack d (fun _ => 0))

private theorem zero_reduction_iff {p d : Nat} [Fact p.Prime] (f : (ZMod p)[X])
    (hf : f.Monic) (hd : f.natDegree=d) (c : Nat) (A : ℕ → ZMod p) :
    NativeFrobenius.reducePacked d f.coeff c (NativeFrobenius.pack (d+c) A) =
      NativeFrobenius.pack d (fun _ => 0) ↔ f ∣ ExactMonic.poly (d+c) A := by
  subst d
  rw [NativeFrobenius.reducePacked_pack,← AdjoinRoot.mk_eq_zero,← ExactMonic.reduce_image f hf]
  have hZ : ExactMonic.poly f.natDegree (fun _ => (0 : ZMod p)) = 0 := by simp [ExactMonic.poly]
  have h0 : AdjoinRoot.mk f (ExactMonic.poly f.natDegree (fun _ => (0 : ZMod p))) = 0 := by
    rw [hZ,map_zero]
  rw [← h0,ExactMonic.eq_image_iff f hf]
  constructor
  · intro h i hi
    have hh := congrArg (fun w : Vector (ZMod p) f.natDegree => NativeFrobenius.read w i) h
    simpa [NativeFrobenius.read_pack _ _ hi] using hh
  · intro h
    apply Vector.ext
    intro i hi
    simpa [NativeFrobenius.pack] using h i hi

theorem divisorFlag_iff {p d : Nat} [Fact p.Prime] (r : Nat) (t : Vector (ZMod p) d) :
    divisorFlag r t = true ↔ monicPoly t ∣ primeCyclotomic p r := by
  rw [divisorFlag,decide_eq_true_eq]
  have hCoeff : monicRead t = (monicPoly t).coeff := funext (fun i => (monicPoly_coeff t i).symm)
  rw [hCoeff,zero_reduction_iff _ (monicPoly_monic t) (monicPoly_degree t),
    geometricWord_poly _ _ _ (by omega)]

def period (p r : Nat) : Option Nat :=
  (List.range' 1 (r-1)).find? (fun e => (CyclotomicDegree.check p r e).1)

private theorem characteristic_distinct (p r : Nat) [Fact p.Prime] (hr : r.Prime) (hne : p≠r) :
    (r : ZMod p) ≠ 0 := by
  intro h
  have hd := (ZMod.natCast_eq_zero_iff r p).mp h
  rcases (Nat.dvd_prime hr).mp hd with hp | he
  · exact (Fact.out : Nat.Prime p).ne_one hp
  · exact hne he

theorem period_exact (p r : Nat) [Fact p.Prime] (hr : r.Prime) (hne : p≠r) :
    period p r = some (orderOf (p : ZMod r)) := by
  obtain ⟨f,hm,hi,hd⟩ :=
    Polynomial.exists_monic_irreducible_factor (primeCyclotomic p r) (cyclo_not_unit p r hr.one_lt)
  let _ : Fact (Irreducible f) := ⟨hi⟩
  have hE := CyclotomicDegree.authenticated_degree_eq_order p r hr
    (characteristic_distinct p r hr hne) f hm hd
  rw [← hE,period,List.find?_range'_eq_some]
  obtain ⟨hpos,hfirst,hmin⟩ := CyclotomicDegree.least_positive_period p r hr
    (characteristic_distinct p r hr hne) f hm hd
  have hb := natDegree_le_of_dvd hd (cyclo_ne_zero p r hr.one_lt)
  have hc := cyclo_degree_bound p r
  refine ⟨hfirst,List.mem_range'_1.mpr ⟨by omega,by omega⟩,?_⟩
  intro j hjh hj
  cases hjt : (CyclotomicDegree.check p r j).1 with
  | false => rfl
  | true => exact (hj.not_ge (hmin j (by omega) hjt)).elim

/-- The full-degree factor is forced: emit its geometric-sum tail
without visiting the coefficient table. -/
def chooseFactor (p r e : Nat) : Option (Vector (ZMod p) e) :=
  if 1 < r ∧ e = r-1 then some (NativeFrobenius.pack e (fun _ => 1))
  else (words p e).find? (divisorFlag r)

private theorem monicPoly_geometricTail (p r : Nat) (hr : 1 < r) :
    monicPoly (NativeFrobenius.pack (r-1) (fun _ => (1 : ZMod p))) =
      primeCyclotomic p r := by
  ext i
  rw [monicPoly_coeff,monicRead,geometricWord_coeff]
  by_cases h : i = r-1
  · simp [h,geometricWord,show r-1 < r by omega]
  · by_cases hi : i < r-1
    · simp [h,NativeFrobenius.read_pack _ _ hi,geometricWord,show i < r by omega]
    · simp [h,NativeFrobenius.read,hi,geometricWord,show ¬ i < r by omega]

/-- Same literal tail as the exhaustive selector, including on the fast
branch. In particular this does not change the reference generator. -/
theorem chooseFactor_eq_search (p r e : Nat) [Fact p.Prime] :
    chooseFactor p r e = (words p e).find? (divisorFlag r) := by
  unfold chooseFactor
  split
  · rename_i h
    obtain ⟨hr,rfl⟩ := h
    let w : Vector (ZMod p) (r-1) := NativeFrobenius.pack (r-1) (fun _ => 1)
    have hw : monicPoly w = primeCyclotomic p r := monicPoly_geometricTail p r hr
    change some w = (words p (r-1)).find? (divisorFlag r)
    cases hf : (words p (r-1)).find? (divisorFlag r) with
    | none =>
      exact ((List.find?_eq_none.mp hf w (words_complete _ _ _))
        ((divisorFlag_iff r w).2 (hw.symm ▸ dvd_rfl))).elim
    | some t =>
      have hd : monicPoly t ∣ monicPoly w := by
        rw [hw]
        exact (divisorFlag_iff r t).1 (List.find?_some hf)
      have hp := eq_of_monic_of_dvd_of_natDegree_le (monicPoly_monic t)
        (monicPoly_monic w) hd (by rw [monicPoly_degree,monicPoly_degree])
      congr 1
      apply Vector.ext
      intro i hi
      have hh := congrArg (fun f : (ZMod p)[X] => f.coeff i) hp
      simpa [monicPoly_coeff,monicRead,show i ≠ r-1 by omega,NativeFrobenius.read,hi] using hh
  · rfl

theorem chooseFactor_total (p r e : Nat) [Fact p.Prime] (hr : r.Prime) (hne : p≠r)
    (he : e = orderOf (p : ZMod r)) :
    ∃ t, chooseFactor p r e = some t := by
  obtain ⟨f,hm,hi,hd⟩ :=
    Polynomial.exists_monic_irreducible_factor (primeCyclotomic p r) (cyclo_not_unit p r hr.one_lt)
  let _ : Fact (Irreducible f) := ⟨hi⟩
  have hh := CyclotomicDegree.authenticated_degree_eq_order p r hr
    (characteristic_distinct p r hr hne) f hm hd
  obtain ⟨t,ht⟩ := monicPoly_surjective f hm
  rw [show e=f.natDegree from he.trans hh.symm]
  have hf := (divisorFlag_iff r t).mpr (ht.symm ▸ hd)
  cases hz : chooseFactor p r f.natDegree with
  | none => exact ((List.find?_eq_none.mp ((chooseFactor_eq_search _ _ _).symm.trans hz) t (words_complete _ _ _)) hf).elim
  | some t => exact ⟨t,rfl⟩

/-- Any passing divisor at the authenticated period is irreducible:
an irreducible monic subfactor of it has that exact same degree. -/
theorem chooseFactor_sound (p r e : Nat) [Fact p.Prime] (hr : r.Prime) (hne : p≠r)
    (he : e = orderOf (p : ZMod r)) (t : Vector (ZMod p) e)
    (ht : chooseFactor p r e = some t) :
    monicPoly t ∣ primeCyclotomic p r ∧ Irreducible (monicPoly t) := by
  let f := monicPoly t
  have hF := (divisorFlag_iff r t).mp (List.find?_some ((chooseFactor_eq_search _ _ _).symm.trans ht))
  have hD := monicPoly_degree t
  have hp0 : 0<e := by
    rw [he]
    have hn : (p : ZMod r) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff p r).mp h
      rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp hd with h1 | h2
      · exact hr.ne_one h1
      · exact hne h2.symm
    let _ : Fact r.Prime := ⟨hr⟩
    exact (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨r-1,by have h := hr.one_lt; omega, ZMod.pow_card_sub_one_eq_one hn⟩).orderOf_pos
  have hunit : ¬ IsUnit f := fun hu => hp0.ne' (hD.symm.trans (natDegree_eq_zero_of_isUnit hu))
  obtain ⟨g,hm,hi,hg⟩ := Polynomial.exists_monic_irreducible_factor f hunit
  let _ : Fact (Irreducible g) := ⟨hi⟩
  have hG := CyclotomicDegree.authenticated_degree_eq_order p r hr
    (characteristic_distinct p r hr hne) g hm (hg.trans hF)
  have hx : f = g := eq_of_monic_of_dvd_of_natDegree_le hm (monicPoly_monic t) hg
    (by rw [hG,← he,monicPoly_degree])
  refine ⟨hF,?_⟩
  change Irreducible f
  rw [hx]
  exact hi


inductive Branch where
  | binary | scalar | valuationOne | higher
  deriving DecidableEq, Repr

def dispatch (r e b : Nat) : Branch :=
  if r=2 then .binary else if e=1 then .scalar else if b=1 then .valuationOne else .higher

theorem dispatch_higher_iff (r e b : Nat) (he : 0<e) (hb : 0<b) :
    dispatch r e b = .higher ↔ r≠2 ∧ 1<e ∧ 2≤b := by
  by_cases h : r=2
  · simp [dispatch,h]
  · by_cases hE : e=1
    · simp [dispatch,h,hE]
    · by_cases hB : b=1
      · simp [dispatch,h,hE,hB]
      · simp [dispatch,h,hE,hB,show 1<e by omega,show 2≤b by omega]

/-- The irreducible modulus, original X mark and exact valuation are
materialized as runtime data; no quotient field oracle is carried. -/
structure Packet (p : Nat) where
  degree : Nat
  tail : Vector (ZMod p) degree
  mark : Vector (ZMod p) degree
  height : Nat
  cofactor : Nat
  branch : Branch

def construct (p r : Nat) : Option (Packet p) :=
  if p.Prime ∧ r.Prime ∧ p≠r then
    (period p r).bind fun e =>
      (chooseFactor p r e).bind fun t =>
        let pm := Nat.maxPowDvdDiv r (p^e-1)
        some ⟨e,t,NativeFrobenius.reducedX e (monicRead t),pm.1,pm.2,dispatch r e pm.1⟩
  else none

noncomputable abbrev Packet.modulus {p : Nat} (P : Packet p) := monicPoly P.tail

noncomputable def Packet.value {p : Nat} (P : Packet p) (x : Vector (ZMod p) P.degree) :
    AdjoinRoot P.modulus :=
  AdjoinRoot.mk P.modulus (ExactMonic.poly P.degree (NativeFrobenius.read x))

structure Authentic {p : Nat} (r : Nat) (P : Packet p) : Prop where
  rPrime : r.Prime
  distinct : p≠r
  positive : 0<P.degree
  period_exact : P.degree=orderOf (p : ZMod r)
  divides : P.modulus ∣ primeCyclotomic p r
  irreducible : Irreducible P.modulus
  root_word : P.value P.mark = AdjoinRoot.root P.modulus
  primitive : IsPrimitiveRoot (P.value P.mark) r
  height_exact : P.height = multiplicity r (p^P.degree-1)
  factorization : r^P.height * P.cofactor = p^P.degree-1
  residual : ¬r ∣ P.cofactor
  height_pos : 0<P.height
  branch_exact : P.branch = dispatch r P.degree P.height

private theorem read_X {p d : Nat} [Fact p.Prime] (f : (ZMod p)[X]) (hf : f.Monic) (hd : f.natDegree=d) :
    AdjoinRoot.mk f (ExactMonic.poly d (NativeFrobenius.read (NativeFrobenius.reducedX d f.coeff))) =
      AdjoinRoot.root f := by
  subst d
  rw [← AdjoinRoot.mk_X]
  exact NativeFrobenius.image_x f hf

theorem construct_sound (p r : Nat) [Fact p.Prime] (P : Packet p)
    (h : construct p r = some P) : Authentic r P := by
  unfold construct at h
  split at h
  · rename_i hpr
    obtain ⟨e,he,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    have hh := Option.some.inj h
    subst P
    have hr := hpr.2.1
    have hne := hpr.2.2
    have he' : e=orderOf (p : ZMod r) :=
      Option.some.inj (he.symm.trans (period_exact p r hr hne))
    obtain ⟨hD,hIr⟩ := chooseFactor_sound p r e hr hne he' t ht
    let f := monicPoly t
    let _ : Fact (Irreducible f) := ⟨hIr⟩
    have he0 : 0<e := by simpa [f,monicPoly_degree] using hIr.natDegree_pos
    have hN0 : 0<p^e-1 := by
      have hh := (Fact.out : p.Prime).one_lt
      have hp := one_lt_pow₀ hh he0.ne'
      omega
    let b := (Nat.maxPowDvdDiv r (p^e-1)).1
    let m := (Nat.maxPowDvdDiv r (p^e-1)).2
    have hb : b=multiplicity r (p^e-1) := Nat.padicValNat_def
    have hm : r^b*m=p^e-1 := by
      rw [hb]
      exact Nat.pow_multiplicity_mul_divMaxPow _ _
    have hm' : ¬r∣m := Nat.not_dvd_divMaxPow hr.one_lt hN0.ne'
    have hPow : ((p^e : Nat) : ZMod r) = 1 := by
      rw [Nat.cast_pow,he',pow_orderOf_eq_one]
    have hn : r ∣ p^e-1 := by
      rw [← Nat.modEq_iff_dvd' (show 1≤p^e by omega)]
      exact (ZMod.natCast_eq_natCast_iff 1 (p^e) r).mp (by simpa using hPow.symm)
    have hb0 : 0<b := by
      rw [hb]
      apply (Nat.pow_dvd_iff_le_multiplicity hr.ne_one hN0.ne').mp
      simpa using hn
    have hRead : monicRead t = f.coeff := funext (fun i => (monicPoly_coeff t i).symm)
    have hMark :
        AdjoinRoot.mk f (ExactMonic.poly e (NativeFrobenius.read (NativeFrobenius.reducedX e (monicRead t)))) =
          AdjoinRoot.root f := by
      rw [hRead]
      exact read_X f (monicPoly_monic t) (monicPoly_degree t)
    refine ⟨hr,hne,he0,he',hD,hIr,hMark,?_,hb,hm,hm',hb0,rfl⟩
    change IsPrimitiveRoot
      (AdjoinRoot.mk f (ExactMonic.poly e (NativeFrobenius.read (NativeFrobenius.reducedX e (monicRead t))))) r
    rw [hMark]
    exact root_primitive p r hr (characteristic_distinct p r hr hne) f hD
  · cases h

theorem construct_total (p r : Nat) (hp : p.Prime) (hr : r.Prime) (hne : p≠r) :
    ∃ P, construct p r = some P := by
  let _ : Fact p.Prime := ⟨hp⟩
  let e := orderOf (p : ZMod r)
  obtain ⟨t,ht⟩ := chooseFactor_total p r e hr hne rfl
  let pm := Nat.maxPowDvdDiv r (p^e-1)
  refine ⟨⟨e,t,NativeFrobenius.reducedX e (monicRead t),pm.1,pm.2,dispatch r e pm.1⟩,?_⟩
  have he : period p r = some e := period_exact p r hr hne
  simp [construct,hp,hr,hne,he,ht,pm]

theorem construct_none_iff (p r : Nat) :
    construct p r = none ↔ ¬ (p.Prime ∧ r.Prime ∧ p≠r) := by
  constructor
  · intro hn h
    obtain ⟨P,hP⟩ := construct_total p r h.1 h.2.1 h.2.2
    rw [hP] at hn
    cases hn
  · intro h
    simp [construct,h]

theorem higher_packet_iff (p r : Nat) [Fact p.Prime] (P : Packet p) (h : construct p r = some P) :
    P.branch = .higher ↔ r≠2 ∧ 1<orderOf (p : ZMod r) ∧ r^2 ∣ p^P.degree-1 := by
  have ha := construct_sound p r P h
  have hN : p^P.degree-1≠0 := by
    have hp := one_lt_pow₀ (Fact.out : p.Prime).one_lt ha.positive.ne'
    omega
  rw [ha.branch_exact,dispatch_higher_iff _ _ _ ha.positive ha.height_pos,
    ← ha.period_exact,Nat.pow_dvd_iff_le_multiplicity ha.rPrime.ne_one hN,ha.height_exact]

/-- Exact reference marked-root test. The requested lift retains the
original X mark rather than choosing an unrelated primitive rth root. -/
def generatorFlag {p : Nat} (r : Nat) (P : Packet p) (x : Vector (ZMod p) P.degree) : Bool :=
  decide (binaryPowerWith (NativeFrobenius.one P.degree) x
    (NativeFrobenius.mul (monicRead P.tail)) (r^(P.height-1)) = P.mark)

def chooseGenerator {p : Nat} (r : Nat) (P : Packet p) : Option (Vector (ZMod p) P.degree) :=
  (words p P.degree).find? (generatorFlag r P)

private theorem valuation_view_injective {p d : Nat} [Fact p.Prime] (f : (ZMod p)[X])
    (hf : f.Monic) (hd : f.natDegree=d) :
    Function.Injective (fun w : Vector (ZMod p) d => AdjoinRoot.mk f (ExactMonic.poly d (NativeFrobenius.read w))) := by
  subst d
  intro x y he
  have hh := (ExactMonic.eq_image_iff f hf _ _).mp he
  apply Vector.ext
  intro i hi
  simpa [NativeFrobenius.read,hi] using hh i hi

private theorem valuation_view_pow {p d : Nat} [Fact p.Prime] (f : (ZMod p)[X])
    (hf : f.Monic) (hd : f.natDegree=d) (h0 : 0<d) (x : Vector (ZMod p) d) (k : Nat) :
    AdjoinRoot.mk f (ExactMonic.poly d (NativeFrobenius.read
      (binaryPowerWith (NativeFrobenius.one d) x (NativeFrobenius.mul f.coeff) k))) =
        (AdjoinRoot.mk f (ExactMonic.poly d (NativeFrobenius.read x)))^k := by
  subst d
  exact binaryPowerWith_image _ _ _ (NativeFrobenius.image f)
    (NativeFrobenius.image_one f h0) (NativeFrobenius.image_mul f hf) k

theorem generatorFlag_iff {p : Nat} [Fact p.Prime] (r : Nat) (P : Packet p) (h : Authentic r P)
    (x : Vector (ZMod p) P.degree) :
    generatorFlag r P x = true ↔ (P.value x)^(r^(P.height-1)) = P.value P.mark := by
  rw [generatorFlag,decide_eq_true_eq]
  have hRead : monicRead P.tail = P.modulus.coeff := funext (fun i => (monicPoly_coeff P.tail i).symm)
  rw [hRead]
  have he := valuation_view_pow P.modulus (monicPoly_monic P.tail) (monicPoly_degree P.tail)
    h.positive x (r^(P.height-1))
  have hE : P.value (binaryPowerWith (NativeFrobenius.one P.degree) x
      (NativeFrobenius.mul P.modulus.coeff) (r^(P.height-1))) = (P.value x)^(r^(P.height-1)) := he
  rw [← hE]
  exact (valuation_view_injective P.modulus (monicPoly_monic P.tail) (monicPoly_degree P.tail)).eq_iff.symm

theorem chooseGenerator_sound {p : Nat} [Fact p.Prime] (r : Nat) (P : Packet p) (h : Authentic r P)
    (x : Vector (ZMod p) P.degree) (hx : chooseGenerator r P=some x) :
    (P.value x)^(r^(P.height-1)) = P.value P.mark ∧ orderOf (P.value x)=r^P.height := by
  have hl := (generatorFlag_iff r P h x).mp (List.find?_some hx)
  let y := P.value x
  have hb : P.height-1+1=P.height := by have hp := h.height_pos; omega
  have hE : r^P.height=r^(P.height-1)*r := by rw [← pow_succ,hb]
  have hk : y^(r^P.height)=1 := by
    change (P.value x)^(r^P.height)=1
    rw [hE,pow_mul,hl]
    exact h.primitive.pow_eq_one
  obtain ⟨j,hj,hOrd⟩ := (Nat.dvd_prime_pow h.rPrime).mp (orderOf_dvd_of_pow_eq_one hk)
  have he : j=P.height := by
    by_contra hn
    have hi : j≤P.height-1 := by omega
    have he := orderOf_dvd_iff_pow_eq_one.mp (hOrd ▸ pow_dvd_pow r hi)
    have hz : P.value P.mark=1 := hl.symm.trans he
    have hO := IsPrimitiveRoot.iff_orderOf.mp h.primitive
    rw [hz,orderOf_one] at hO
    exact h.rPrime.ne_one hO.symm
  exact ⟨hl,he ▸ hOrd⟩


/-- Every actual quotient-field element has its standard bounded word. -/
theorem value_surjective {p : Nat} [Fact p.Prime] (P : Packet p) :
    Function.Surjective P.value := by
  intro y
  let f := P.modulus
  have hf : f.Monic := monicPoly_monic P.tail
  let rem := AdjoinRoot.modByMonicHom hf y
  have hr : rem.degree < (P.degree : WithBot Nat) := by
    obtain ⟨g,hg⟩ := AdjoinRoot.mk_surjective y
    have hR : rem = g %ₘ f := by
      change AdjoinRoot.modByMonicHom hf y = _
      rw [← hg,AdjoinRoot.modByMonicHom_mk]
    rw [hR]
    calc
      (g %ₘ f).degree < f.degree := degree_modByMonic_lt g hf
      _ = (P.degree : WithBot Nat) := by
        rw [degree_eq_natDegree hf.ne_zero]
        exact congrArg (fun n : Nat => (n : WithBot Nat)) (monicPoly_degree P.tail)
  let w := NativeFrobenius.pack P.degree rem.coeff
  have hW : ExactMonic.poly P.degree (NativeFrobenius.read w) = rem := by
    ext i
    rw [ExactMonic.coeff_poly]
    by_cases hi : i<P.degree
    · simp [w,hi,NativeFrobenius.read_pack _ _ hi]
    · simp [hi,(degree_lt_iff_coeff_zero _ _).mp hr i (by omega)]
  refine ⟨w,?_⟩
  change AdjoinRoot.mk f _ = y
  rw [hW]
  exact AdjoinRoot.mk_leftInverse hf y

/-- Only the proved cyclicity of a finite field's unit group is used
for existence. No prescribed fast method for finding the lift is assumed. -/
theorem exists_marked_lift {K : Type*} [Field K] [Fintype K] (r b m : Nat)
    (hr : r.Prime) (hb : 0<b) (hSize : r^b*m=Fintype.card K-1)
    {z : K} (hz : IsPrimitiveRoot z r) : ∃ y : K, y^(r^(b-1))=z := by
  let _ : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have ho : orderOf g=Fintype.card K-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_units,Nat.card_eq_fintype_card]
  let k := r^(b-1)*m
  have hB : b-1+1=b := by omega
  have hK : k*r=Fintype.card K-1 := by
    calc
      k*r = r^(b-1+1)*m := by dsimp [k]; rw [pow_succ]; ac_rfl
      _ = _ := by rw [hB,hSize]
  have hkpos : 0<k := by
    have hcard : 1<Fintype.card K := Fintype.one_lt_card
    by_contra hn
    have h0 : k=0 := by omega
    rw [h0,zero_mul] at hK
    omega
  have hkdiv : k ∣ orderOf g := ⟨r,ho.trans hK.symm⟩
  let ξ := ((g^k : Kˣ) : K)
  have hξ : orderOf ξ=r := by
    rw [show orderOf ξ = orderOf (g^k) from orderOf_units (y := g^k),
      orderOf_pow,Nat.gcd_eq_right hkdiv,ho,← hK,Nat.mul_div_cancel_left _ hkpos]
  have hPrim : IsPrimitiveRoot ξ r := IsPrimitiveRoot.iff_orderOf.mpr hξ
  obtain ⟨i,_,hi⟩ := hPrim.eq_pow_of_pow_eq_one hz.pow_eq_one
  refine ⟨((g : K)^m)^i,?_⟩
  calc
    (((g : K)^m)^i)^(r^(b-1)) = ξ^i := by
      simp only [ξ,k,Units.val_pow_eq_pow_val,← pow_mul]
      congr 1
      ac_rfl
    _ = z := hi

/-- Reference full primary generator acquisition always succeeds on
authentic input, with no GRH/ERH or external witness premise. -/
theorem chooseGenerator_total {p : Nat} [Fact p.Prime] (r : Nat) (P : Packet p)
    (h : Authentic r P) :
    ∃ x, chooseGenerator r P=some x := by
  let _ : Fact (Irreducible P.modulus) := ⟨h.irreducible⟩
  let eqv : AdjoinRoot P.modulus ≃ (Fin P.modulus.natDegree → ZMod p) :=
    (AdjoinRoot.powerBasisAux' (monicPoly_monic P.tail)).equivFun.toEquiv
  let _ : Fintype (AdjoinRoot P.modulus) := Fintype.ofEquiv _ eqv.symm
  have hSize : r^P.height*P.cofactor=Fintype.card (AdjoinRoot P.modulus)-1 := by
    rw [← Nat.card_eq_fintype_card,card_quotient p _ (monicPoly_monic P.tail),
      monicPoly_degree P.tail]
    exact h.factorization
  obtain ⟨y,hy⟩ := exists_marked_lift r P.height P.cofactor h.rPrime h.height_pos hSize h.primitive
  obtain ⟨x,hx⟩ := value_surjective P y
  have ht := (generatorFlag_iff r P h x).mpr (by rw [hx,hy])
  cases he : chooseGenerator r P with
  | none => exact ((List.find?_eq_none.mp he x (words_complete _ _ _)) ht).elim
  | some x => exact ⟨x,rfl⟩

/-- Complete reference input: the original modulus, mark and branch
plus the authenticated word for the full primary part. -/
structure FullPacket (p : Nat) where
  input : Packet p
  generator : Vector (ZMod p) input.degree

/-- Height one has no lifting step: return the original marked word.
The higher-height reference search is unchanged. -/
private def fullWord {p : Nat} (r : Nat) (P : Packet p) :
    Option (Vector (ZMod p) P.degree) :=
  if P.height = 1 then some P.mark else chooseGenerator r P

private theorem fullWord_eq {p : Nat} [Fact p.Prime] (r : Nat) (P : Packet p)
    (h : Authentic r P) : fullWord r P = chooseGenerator r P := by
  by_cases H : P.height = 1
  · obtain ⟨x,hx⟩ := chooseGenerator_total r P h
    have Hx := (chooseGenerator_sound r P h x hx).1
    have V : P.value x = P.value P.mark := by simpa [H] using Hx
    have E : x = P.mark :=
      valuation_view_injective P.modulus (monicPoly_monic P.tail) (monicPoly_degree P.tail) V
    simp [fullWord,H,hx,E]
  · simp [fullWord,H]

def constructFull (p r : Nat) : Option (FullPacket p) :=
  (construct p r).bind fun P => (fullWord r P).map (FullPacket.mk P)

theorem constructFull_sound (p r : Nat) [Fact p.Prime] (F : FullPacket p)
    (h : constructFull p r = some F) :
    Authentic r F.input ∧
    (F.input.value F.generator)^(r^(F.input.height-1))=F.input.value F.input.mark ∧
    orderOf (F.input.value F.generator)=r^F.input.height := by
  obtain ⟨P,hP,hF⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp hF
  subst F
  have H := construct_sound p r P hP
  exact ⟨H,chooseGenerator_sound r P H x ((fullWord_eq r P H) ▸ hx)⟩

theorem constructFull_none_iff (p r : Nat) :
    constructFull p r = none ↔ ¬ (p.Prime ∧ r.Prime ∧ p≠r) := by
  constructor
  · intro hn h
    let _ : Fact p.Prime := ⟨h.1⟩
    obtain ⟨P,hP⟩ := construct_total p r h.1 h.2.1 h.2.2
    have H := construct_sound p r P hP
    obtain ⟨x,hx⟩ := chooseGenerator_total r P H
    simp [constructFull,hP,fullWord_eq r P H,hx] at hn
  · intro h
    simp [constructFull,(construct_none_iff p r).mpr h]

private def wordsAndHeight {p : Nat} (F : FullPacket p) :
    List Nat :=
  [F.input.degree, F.input.height, F.input.cofactor] ++
    F.input.tail.toList.map ZMod.val ++ F.input.mark.toList.map ZMod.val ++
    F.generator.toList.map ZMod.val

set_option maxRecDepth 8192 in
/-- The height-one path returns the literal mark; the height-two control
still returns the reference search's distinct generator. -/
theorem constructFull_height_fixtures :
    (constructFull 5 3).map wordsAndHeight = some [2,1,8,1,1,0,1,0,1] ∧
    (constructFull 17 3).map wordsAndHeight = some [2,2,32,1,1,0,1,2,8] := by
  constructor <;> decide +kernel

end PrimeFieldFactorization.CyclotomicReferenceInput
