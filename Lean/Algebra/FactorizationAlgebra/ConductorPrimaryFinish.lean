import FactorizationAlgebra.CyclotomicReferenceInput
import FactorizationAlgebra.ConductorAdmissibleClass

namespace PrimeFieldFactorization.ConductorPrimaryFinish
open Polynomial CyclotomicReferenceInput
open ConductorInputSite ConductorAdmissibleClass ConductorClassEquiv ConductorCMOrder
open scoped NumberField nonZeroDivisors

inductive Route where
  | maximalOrder | horizontal
  deriving DecidableEq, Repr

/-- Decide at the literal oriented input site. In particular a failed
class lookup is not mistaken for nonmembership in the power subgroup. -/
def chooseRoute (a p u r : Nat) : Option Route :=
  (siteIndex a p u).map fun i =>
    if (findRootIndex a i r).isSome then .horizontal else .maximalOrder

theorem chooseRoute_exact {a p u : Nat} [Fact a.Prime] [Fact p.Prime] (ha : 3 < a)
    (hu : rootFlag a p u = true) (r : Nat) :
    ∃ hp : ConductorPrincipalWords.cmSiteIdeal ha (orientedSite hu) ∈ (Ideal (𝓞 (RawCM a)))⁰,
      let C := ClassGroup.mk0 ⟨ConductorPrincipalWords.cmSiteIdeal ha (orientedSite hu),hp⟩
      (chooseRoute a p u r = some .horizontal ↔ ∃ c : ClassGroup (𝓞 (RawCM a)), c^r=C) ∧
      (chooseRoute a p u r = some .maximalOrder ↔ ¬ ∃ c : ClassGroup (𝓞 (RawCM a)), c^r=C) := by
  obtain ⟨i,hp,hi,hC⟩ := siteIndex_sound ha hu
  refine ⟨hp,?_⟩
  dsimp only
  rw [← hC,chooseRoute,hi,Option.map_some]
  have h := findRootIndex_isSome_iff ha i r
  cases hb : (findRootIndex a i.val r).isSome <;>
    simp_all

theorem chooseRoute_none_iff {a p u r : Nat} [Fact a.Prime] [Fact p.Prime] (ha : 3 < a) :
    chooseRoute a p u r = none ↔ rootFlag a p u = false := by
  cases hb : rootFlag a p u with
  | false => simp [chooseRoute,siteIndex,hb]
  | true =>
    obtain ⟨i,_,hi,_⟩ := siteIndex_sound ha hb
    simp [chooseRoute,hi]

abbrev Word {p : Nat} (P : Packet p) := Vector (ZMod p) P.degree

/-- Use literal packed multiplication in the original cyclotomic basis. -/
def powerWord {p : Nat} (P : Packet p) (x : Word P) (n : Nat) : Word P :=
  binaryPowerWith (NativeFrobenius.one P.degree) x
    (NativeFrobenius.mul (monicRead P.tail)) n

private theorem image_pow {p d : Nat} [Fact p.Prime] (f : (ZMod p)[X]) (hf : f.Monic)
    (hd : f.natDegree = d) (h0 : 0 < d) (x : Vector (ZMod p) d) (n : Nat) :
    AdjoinRoot.mk f (ExactMonic.poly d (NativeFrobenius.read
      (binaryPowerWith (NativeFrobenius.one d) x (NativeFrobenius.mul f.coeff) n))) =
        (AdjoinRoot.mk f (ExactMonic.poly d (NativeFrobenius.read x)))^n := by
  subst d
  exact binaryPowerWith_image _ _ _ (NativeFrobenius.image f)
    (NativeFrobenius.image_one f h0) (NativeFrobenius.image_mul f hf) n

theorem powerWord_read {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (x : Word P) (n : Nat) : P.value (powerWord P x n) = (P.value x)^n := by
  have hr : monicRead P.tail = P.modulus.coeff := funext (fun i => (monicPoly_coeff P.tail i).symm)
  unfold powerWord Packet.value
  rw [hr]
  exact image_pow _ (monicPoly_monic P.tail) (monicPoly_degree P.tail) H.positive x n

private theorem image_injective {p d : Nat} [Fact p.Prime] (f : (ZMod p)[X])
    (hf : f.Monic) (hd : f.natDegree=d) :
    Function.Injective (fun w : Vector (ZMod p) d => AdjoinRoot.mk f (ExactMonic.poly d (NativeFrobenius.read w))) := by
  subst d
  intro x y he
  have hh := (ExactMonic.eq_image_iff f hf _ _).mp he
  apply Vector.ext
  intro i hi
  simpa [NativeFrobenius.read,hi] using hh i hi

theorem value_injective {p : Nat} [Fact p.Prime] (P : Packet p) :
    Function.Injective P.value :=
  image_injective _ (monicPoly_monic P.tail) (monicPoly_degree P.tail)

theorem value_zero {p : Nat} [Fact p.Prime] (P : Packet p) :
    P.value (NativeFrobenius.pack P.degree (fun _ => 0)) = 0 := by
  unfold Packet.value
  have h0 : ExactMonic.poly P.degree (NativeFrobenius.read
      (NativeFrobenius.pack P.degree (fun _ => (0 : ZMod p)))) = 0 := by
    ext i
    rw [ExactMonic.coeff_poly,coeff_zero]
    by_cases hi : i < P.degree <;> simp [hi,NativeFrobenius.read_pack]
  rw [h0,map_zero]

/-- Exponent attached to the actual Frobenius convention. For inverse
Artin it represents `-e` modulo r without dividing a residue word. -/
def signDegree (r e : Nat) (inverse : Bool) : Nat := if inverse then r-e else e

private theorem degree_lt_r {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P) :
    P.degree < r := by
  let _ : Fact r.Prime := ⟨H.rPrime⟩
  have h₀ : (p : ZMod r) ≠ 0 := by
    intro hn
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp ((ZMod.natCast_eq_zero_iff p r).mp hn) with h | h
    · exact H.rPrime.ne_one h
    · exact H.distinct h.symm
  have h := (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h₀))
  rw [← H.period_exact] at h
  have hr := H.rPrime.one_lt
  have hlt := Nat.le_of_dvd (show 0 < r-1 by omega) h
  omega

theorem signDegree_bounds {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (inverse : Bool) : 0 < signDegree r P.degree inverse ∧ signDegree r P.degree inverse < r := by
  have h0 := H.positive
  have h1 := degree_lt_r P H
  cases inverse <;> simp [signDegree] <;> omega

theorem signDegree_inverse_mul {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P) :
    (P.value P.mark)^(signDegree r P.degree true) * (P.value P.mark)^P.degree = 1 := by
  rw [← pow_add]
  have he : signDegree r P.degree true + P.degree = r := by
    have := degree_lt_r P H
    simp [signDegree,Nat.sub_add_cancel (by omega : P.degree ≤ r)]
  rw [he]
  exact H.primitive.pow_eq_one

/-- The inverse of the small exponent modulo r, not a discrete logarithm
in either the cyclotomic or the ray algebra. -/
def inverseExponent (r k : Nat) : Nat := ((k : ZMod r)⁻¹).val

theorem inverseExponent_mod {r k : Nat} (hr : r.Prime) (hk0 : 0 < k) (hk : k < r) :
    k*inverseExponent r k % r = 1 := by
  let _ : Fact r.Prime := ⟨hr⟩
  have hNZ : (k : ZMod r) ≠ 0 := by
    intro he
    exact (Nat.not_le_of_lt hk) (Nat.le_of_dvd hk0 ((ZMod.natCast_eq_zero_iff k r).mp he))
  have he : ((k*inverseExponent r k : Nat) : ZMod r) = 1 := by
    rw [Nat.cast_mul,inverseExponent,ZMod.natCast_zmod_val,mul_inv_cancel₀ hNZ]
  have hm := (ZMod.natCast_eq_natCast_iff' (k*inverseExponent r k) 1 r).mp (by simpa using he)
  simpa [Nat.mod_eq_of_lt hr.one_lt] using hm

/-- The exact paper equation, applied before taking the primary part. -/
def witnessFlag {p : Nat} (r : Nat) (P : Packet p) (inverse : Bool) (a : Word P) : Bool :=
  decide (powerWord P a ((p^P.degree-1)/r) = powerWord P P.mark (signDegree r P.degree inverse))

theorem witnessFlag_iff {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (inverse : Bool) (a : Word P) : witnessFlag r P inverse a = true ↔
      (P.value a)^((p^P.degree-1)/r) = (P.value P.mark)^(signDegree r P.degree inverse) := by
  rw [witnessFlag,decide_eq_true_eq,← powerWord_read P H,← powerWord_read P H]
  exact (value_injective P).eq_iff.symm

def normalizedWord {p : Nat} (r : Nat) (P : Packet p) (inverse : Bool) (a : Word P) : Word P :=
  powerWord P (powerWord P a P.cofactor) (inverseExponent r (signDegree r P.degree inverse))

private theorem anchor_order {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (x : Word P) (h : (P.value x)^(r^(P.height-1))=P.value P.mark) :
    orderOf (P.value x)=r^P.height := by
  have hb : P.height-1+1=P.height := by have hp := H.height_pos; omega
  have hE : r^P.height=r^(P.height-1)*r := by rw [← pow_succ,hb]
  have hk : (P.value x)^(r^P.height)=1 := by rw [hE,pow_mul,h]; exact H.primitive.pow_eq_one
  obtain ⟨j,hj,hOrd⟩ := (Nat.dvd_prime_pow H.rPrime).mp (orderOf_dvd_of_pow_eq_one hk)
  have he : j=P.height := by
    by_contra hn
    have hi : j ≤ P.height-1 := by omega
    have he := orderOf_dvd_iff_pow_eq_one.mp (hOrd ▸ pow_dvd_pow r hi)
    have hz : P.value P.mark=1 := h.symm.trans he
    have hO := IsPrimitiveRoot.iff_orderOf.mp H.primitive
    rw [hz,orderOf_one] at hO
    exact H.rPrime.ne_one hO.symm
  exact he ▸ hOrd

theorem normalizedWord_anchor {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (inverse : Bool) (a : Word P) (ha : witnessFlag r P inverse a = true) :
    (P.value (normalizedWord r P inverse a))^(r^(P.height-1)) = P.value P.mark := by
  let k := signDegree r P.degree inverse
  let c := inverseExponent r k
  have hs := (witnessFlag_iff P H inverse a).mp ha
  have hb : P.height-1+1=P.height := by have hp := H.height_pos; omega
  have hN : p^P.degree-1 = r*(r^(P.height-1)*P.cofactor) := by
    calc
      _ = r^P.height*P.cofactor := H.factorization.symm
      _ = _ := by
        conv_lhs => rw [← hb,pow_succ]
        ac_rfl
  have hQ : (p^P.degree-1)/r = r^(P.height-1)*P.cofactor := by
    rw [hN,Nat.mul_div_cancel_left _ H.rPrime.pos]
  obtain ⟨hk0,hk⟩ := signDegree_bounds P H inverse
  have hc : k*c%r=1 := inverseExponent_mod H.rPrime hk0 hk
  have hr := IsPrimitiveRoot.iff_orderOf.mp H.primitive
  have hm : (P.value P.mark)^(k*c)=P.value P.mark := by
    have hp := pow_mod_orderOf (P.value P.mark) (k*c)
    rw [hr,hc,pow_one] at hp
    exact hp.symm
  unfold normalizedWord
  rw [powerWord_read P H,powerWord_read P H]
  change (((P.value a)^P.cofactor)^c)^(r^(P.height-1)) = _
  calc
    _ = ((P.value a)^((p^P.degree-1)/r))^c := by
      simp only [hQ,← pow_mul]
      congr 1
      ac_rfl
    _ = (P.value P.mark)^(k*c) := by rw [hs,pow_mul]
    _ = _ := hm

/-- A supplied witness is accepted only after the actual Frobenius
power and, independently, the original X anchor are checked. -/
def finish {p : Nat} (r : Nat) (P : Packet p) (inverse : Bool) (a : Word P) : Option (Word P) :=
  if witnessFlag r P inverse a then
    let x := normalizedWord r P inverse a
    if generatorFlag r P x then some x else none
  else none

theorem finish_exact {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (inverse : Bool) (a x : Word P) :
    finish r P inverse a = some x ↔
      witnessFlag r P inverse a = true ∧ normalizedWord r P inverse a=x := by
  cases h : witnessFlag r P inverse a with
  | false => simp [finish,h]
  | true =>
    have hx := (generatorFlag_iff r P H (normalizedWord r P inverse a)).mpr
      (normalizedWord_anchor P H inverse a h)
    simp [finish,h,hx]

theorem finish_sound {p r : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (inverse : Bool) (a x : Word P) (hx : finish r P inverse a = some x) :
    (P.value x)^(r^(P.height-1))=P.value P.mark ∧ orderOf (P.value x)=r^P.height := by
  obtain ⟨ha,hx⟩ := (finish_exact P H inverse a x).mp hx
  subst x
  have h := normalizedWord_anchor P H inverse a ha
  exact ⟨h,anchor_order P H _ h⟩

/-- Hilbert quotient coefficients are delivered as literal dense words over
the original cyclotomic quotient. The scalar extraction is an exact
row check; it does not choose or average any geometric component. -/
abbrev HilbertRows {p : Nat} (P : Packet p) (n : Nat) := Vector (Word P) (n+1)

def zeroWord {p : Nat} (P : Packet p) : Word P := NativeFrobenius.pack P.degree (fun _ => 0)

def scalarRows {p : Nat} (P : Packet p) (n : Nat) (w : Word P) : HilbertRows P n :=
  Vector.ofFn fun i => if i.val=0 then w else zeroWord P

def hilbertRead {p n : Nat} (P : Packet p) (x : HilbertRows P n) (i : Nat) : Word P :=
  if hi : i < n+1 then x[i] else zeroWord P

def scalarAt {p n : Nat} (P : Packet p) (x : HilbertRows P n) : Option (Word P) :=
  let w := hilbertRead P x 0
  if x=scalarRows P n w then some w else none

private theorem scalarRows_read_zero {p n : Nat} (P : Packet p) (w : Word P) :
    hilbertRead P (scalarRows P n w) 0=w := by
  simp [hilbertRead,scalarRows]

theorem scalarAt_exact {p n : Nat} (P : Packet p) (x : HilbertRows P n) (w : Word P) :
    scalarAt P x = some w ↔ x=scalarRows P n w := by
  constructor
  · intro h
    change (if x=scalarRows P n (hilbertRead P x 0) then some (hilbertRead P x 0)
      else none) = some w at h
    split at h
    · rename_i he
      rw [← Option.some.inj h]
      exact he
    · cases h
  · rintro rfl
    simp [scalarAt,scalarRows_read_zero]

noncomputable def hilbertValue {p n : Nat} (P : Packet p) (Q : (AdjoinRoot P.modulus)[X])
    (x : HilbertRows P n) : AdjoinRoot Q :=
  AdjoinRoot.mk Q (ExactMonic.poly (n+1) (fun i => P.value (hilbertRead P x i)))

theorem hilbertValue_injective {p r n : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (Q : (AdjoinRoot P.modulus)[X]) (hQ : Q.Monic) (hd : Q.natDegree=n+1) :
    Function.Injective (hilbertValue (n := n) P Q) := by
  let _ : Fact (Irreducible P.modulus) := ⟨H.irreducible⟩
  intro x y he
  unfold hilbertValue at he
  have he' : AdjoinRoot.mk Q (ExactMonic.poly Q.natDegree (fun i => P.value (hilbertRead P x i))) =
      AdjoinRoot.mk Q (ExactMonic.poly Q.natDegree (fun i => P.value (hilbertRead P y i))) := by
    simpa [hd] using he
  have he'' := (ExactMonic.eq_image_iff Q hQ _ _).mp he'
  apply Vector.ext
  intro i hi
  apply value_injective P
  simpa [hilbertRead,hi] using he'' i (by rwa [hd])

theorem hilbertValue_scalar {p n : Nat} [Fact p.Prime] (P : Packet p)
    (Q : (AdjoinRoot P.modulus)[X]) (w : Word P) :
    hilbertValue P Q (scalarRows P n w) = AdjoinRoot.of Q (P.value w) := by
  unfold hilbertValue
  change _ = AdjoinRoot.mk Q (C (P.value w))
  congr 1
  ext i
  rw [ExactMonic.coeff_poly,coeff_C]
  by_cases hi : i < n+1
  · by_cases hz : i=0
    · subst i
      simp [hi,scalarRows_read_zero]
    · have htail : hilbertRead P (scalarRows P n w) i = zeroWord P := by
        simp [hilbertRead,scalarRows,hi,hz]
      simp [hi,hz,htail,zeroWord,value_zero]
  · have hn : i≠0 := by omega
    simp [hi,hn]

/-- Being accepted as a scalar means equality in the actual monic
Hilbert quotient, not equality at a single coordinate. -/
theorem scalarAt_iff_quotient {p r n : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (Q : (AdjoinRoot P.modulus)[X]) (hQ : Q.Monic) (hd : Q.natDegree=n+1)
    (x : HilbertRows P n) (w : Word P) :
    scalarAt P x = some w ↔ hilbertValue P Q x = AdjoinRoot.of Q (P.value w) := by
  rw [← hilbertValue_scalar (n := n) P Q w,scalarAt_exact]
  exact (hilbertValue_injective P H Q hQ hd).eq_iff.symm

def finishQuotient {p n : Nat} (r : Nat) (P : Packet p) (inverse : Bool)
    (a : HilbertRows P n) : Option (Word P) :=
  (scalarAt P a).bind (finish r P inverse)

theorem finishQuotient_exact {p r n : Nat} [Fact p.Prime] (P : Packet p) (H : Authentic r P)
    (inverse : Bool) (Q : (AdjoinRoot P.modulus)[X]) (hQ : Q.Monic) (hd : Q.natDegree=n+1)
    (a : HilbertRows P n) (out : Word P) :
    finishQuotient r P inverse a = some out ↔
      ∃ w : Word P, hilbertValue P Q a = AdjoinRoot.of Q (P.value w) ∧
        (P.value w)^((p^P.degree-1)/r) = (P.value P.mark)^(signDegree r P.degree inverse) ∧
        normalizedWord r P inverse w = out := by
  simp only [finishQuotient,Option.bind_eq_some_iff,scalarAt_iff_quotient P H Q hQ hd,
    finish_exact P H,witnessFlag_iff P H]

/-- Select exactly the witness slot associated with the decided CM route. -/
def routeWitness {A : Type*} (route : Route) (maximal horizontal : Option A) : Option A :=
  match route with | .maximalOrder => maximal | .horizontal => horizontal

/-- Do not try the other route after failure: the only consumed witness
is the one from the class test, and it keeps the original cyclotomic mark. -/
def finishChosen {p n : Nat} (a u r : Nat) (P : Packet p) (inverse : Bool)
    (maximal horizontal : Option (HilbertRows P n)) : Option (Route × Word P) :=
  if P.branch = .higher then
    (chooseRoute a p u r).bind fun route =>
      (routeWitness route maximal horizontal).bind fun w =>
        (finishQuotient r P inverse w).map fun z => (route,z)
  else
    none

theorem finishChosen_exact {p n : Nat} (a u r : Nat) (P : Packet p) (inverse : Bool)
    (maximal horizontal : Option (HilbertRows P n)) (route : Route) (x : Word P) :
    finishChosen a u r P inverse maximal horizontal = some (route,x) ↔
      P.branch = .higher ∧ chooseRoute a p u r = some route ∧
      ∃ w, routeWitness route maximal horizontal = some w ∧
        finishQuotient r P inverse w = some x := by
  unfold finishChosen
  by_cases hb : P.branch = .higher
  · rw [ite_eq_left hb]
    simp only [hb,true_and]
    constructor
    · intro h
      obtain ⟨rt,hRt,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨w,hW,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨z,hZ,hR⟩ := Option.map_eq_some_iff.mp h
      have hRt' : rt=route := congrArg Prod.fst hR
      have hZ' : z=x := congrArg Prod.snd hR
      subst rt
      subst z
      exact ⟨hRt,w,hW,hZ⟩
    · rintro ⟨hRt,w,hW,hZ⟩
      exact Option.bind_eq_some_iff.mpr ⟨route,hRt,Option.bind_eq_some_iff.mpr
        ⟨w,hW,Option.map_eq_some_iff.mpr ⟨x,hZ,rfl⟩⟩⟩
  · simp [hb]

theorem finishChosen_sound {p n : Nat} [Fact p.Prime] (a u r : Nat) (P : Packet p)
    (H : Authentic r P) (inverse : Bool) (maximal horizontal : Option (HilbertRows P n))
    (route : Route) (x : Word P)
    (h : finishChosen a u r P inverse maximal horizontal = some (route,x)) :
    (P.value x)^(r^(P.height-1))=P.value P.mark ∧ orderOf (P.value x)=r^P.height := by
  obtain ⟨_,_,w,_,hw⟩ := (finishChosen_exact a u r P inverse maximal horizontal route x).mp h
  unfold finishQuotient at hw
  obtain ⟨z,_,hz⟩ := Option.bind_eq_some_iff.mp hw
  exact finish_sound P H inverse z x hz

end PrimeFieldFactorization.ConductorPrimaryFinish
