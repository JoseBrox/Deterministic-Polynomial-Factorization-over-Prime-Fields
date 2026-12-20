import FactorizationAlgebra.ConductorTorsionBasis
import Mathlib.FieldTheory.Finite.Basic

namespace PrimeFieldFactorization.ConductorObservations
open ConductorCMOrder ConductorPrincipalWords ConductorResidueIdeal ConductorSplitSite
  ConductorFixedAssembly ConductorWitnessTransfer ConductorInputSite ConductorTorsionPackets
  ConductorTorsionBasis QuadraticConductorBatch
open SharedCMWitness (discriminantSize)
open scoped NumberField

def evalWord (q : Nat) (u : ZMod q) (w : IntPair) : ZMod q :=
  (w.1 : ZMod q) + w.2*u

/-- Literal selected-site multiplicative observation. Both reductions
must be nonzero. No cyclic coordinate or logarithm is computed. -/
def observeWord (a q r u : Nat) [Fact q.Prime] (w : IntPair) : Option (ZMod q) :=
  let x := evalWord q u w
  let y := evalWord q ((wT a : ZMod q)-u) w
  if x ≠ 0 ∧ y ≠ 0 then some ((x/y)^((q-1)/r)) else none

theorem observeWord_iff {a q r u : Nat} [Fact q.Prime] (hs : rootFlag a q u = true)
    (w : IntPair) (v : ZMod q) :
    observeWord a q r u w = some v ↔
      evalWord q (orientedSite hs).left w ≠ 0 ∧ evalWord q (orientedSite hs).right w ≠ 0 ∧
        v = (evalWord q (orientedSite hs).left w/evalWord q (orientedSite hs).right w)^((q-1)/r) := by
  change _ ↔ evalWord q u w ≠ 0 ∧ evalWord q ((wT a : ZMod q)-u) w ≠ 0 ∧
    v = (evalWord q u w/evalWord q ((wT a : ZMod q)-u) w)^((q-1)/r)
  by_cases h : evalWord q u w ≠ 0 ∧ evalWord q ((wT a : ZMod q)-u) w ≠ 0
  · simp [observeWord,h,eq_comm]
  · constructor
    · simp [observeWord,h]
    · rintro ⟨hl,hr,_⟩
      exact (h ⟨hl,hr⟩).elim

private theorem nonzero_of_support {a q u : Nat} [Fact q.Prime] (hs : rootFlag a q u = true)
    (w : IntPair) (hw : ¬ (q : Int) ∣ normZ (wT a) (wN a) w) :
    evalWord q (orientedSite hs).left w ≠ 0 ∧ evalWord q (orientedSite hs).right w ≠ 0 := by
  let s := orientedSite hs
  have he : evalWord q s.left w * evalWord q s.right w = (normZ (wT a) (wN a) w : ZMod q) := by
    simp only [evalWord,normZ,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    rw [← s.trace_eq,← s.norm_eq]
    ring
  exact mul_ne_zero_iff.mp (he ▸ fun h => hw ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))

variable {a q u r : Nat} [Fact a.Prime] [Fact q.Prime] (ha : 3 < a)

/-- The executable scalar values are the actual two reductions in O_K,
and on the admissible congruence the observation is an rth root of one. -/
theorem observation_actual (hs : rootFlag a q u = true) (hr : r ∣ q-1)
    (w : IntPair) (v : ZMod q) (h : observeWord a q r u w = some v) :
    let s := orientedSite hs
    let x := reduceCMAt ha s (decode a ha w)
    let y := reduceCMAt ha (opposite s) (decode a ha w)
    x ≠ 0 ∧ y ≠ 0 ∧ v = (x/y)^((q-1)/r) ∧ v^r = 1 := by
  obtain ⟨hl,hy,hv⟩ := (observeWord_iff hs w v).mp h
  have hpow : v^r = 1 := by
    rw [hv,← pow_mul,Nat.div_mul_cancel hr]
    exact ZMod.pow_card_sub_one_eq_one (div_ne_zero hl hy)
  simpa only [reduceCMAt_decode,evalWord,opposite] using And.intro hl (And.intro hy (And.intro hv hpow))

def observeWords (a q r u : Nat) [Fact q.Prime] (ws : List IntPair) : Option (List (ZMod q)) :=
  ws.mapM (observeWord a q r u)

omit [Fact a.Prime] in
theorem observeWords_total (hs : rootFlag a q u = true) (ws : List IntPair)
    (h : ∀ w ∈ ws, ¬ (q : Int) ∣ normZ (wT a) (wN a) w) :
    ∃ vs, observeWords a q r u ws = some vs ∧
      List.Forall₂ (fun w v => observeWord a q r u w = some v) ws vs := by
  induction ws with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons w ws ih =>
    obtain ⟨hl,hy⟩ := nonzero_of_support hs w (h w (by simp))
    let v := (evalWord q (orientedSite hs).left w/evalWord q (orientedSite hs).right w)^((q-1)/r)
    have hv := (observeWord_iff hs w v).mpr ⟨hl,hy,rfl⟩
    obtain ⟨vs,hvs,hRel⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    exact ⟨v::vs,by simp [observeWords,List.mapM_cons,hv,show ws.mapM _ = _ from hvs],.cons hv hRel⟩

private theorem evalWord_conjugate {q T N : Nat} (s : Site q T N) (w : IntPair) :
    evalWord q s.left (conjugateWord T w) = evalWord q s.right w := by
  simp only [evalWord,conjugateWord,Int.cast_add,Int.cast_mul,Int.cast_neg,Int.cast_natCast]
  rw [← s.trace_eq]
  ring

private theorem zpow_signed_ratio {F : Type*} [Field F] (x y : F) (z : Int) :
    (if z<0 then y else x)^z.natAbs/(if z<0 then x else y)^z.natAbs = (x/y)^z := by
  by_cases h : z<0
  · obtain ⟨n,he⟩ := Int.exists_eq_neg_ofNat h.le
    simp only [ite_eq_left h,← div_pow]
    rw [he,Int.natAbs_neg,Int.natAbs_natCast,zpow_neg,zpow_natCast,← inv_pow,inv_div]
  · obtain ⟨n,he⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ z)
    simp only [ite_eq_right h,← div_pow]
    rw [he,Int.natAbs_natCast,zpow_natCast]

private theorem ratioHead {a q : Nat} [Fact q.Prime] (s : Site q (wT a) (wN a))
    (w : IntPair) (z : Int) (xs : Fixed) :
    evalFixed q (wT a) s.left ((w,z)::xs)/evalFixed q (wT a) s.right ((w,z)::xs) =
      (evalWord q s.left w/evalWord q s.right w)^z *
        (evalFixed q (wT a) s.left xs/evalFixed q (wT a) s.right xs) := by
  have hl : evalWord q s.left (factorWords (wT a) (w,z)).1 =
      if z < 0 then evalWord q s.right w else evalWord q s.left w := by
    by_cases h : z < 0 <;> simp [factorWords,h,evalWord_conjugate s]
  have hr : evalWord q s.right (factorWords (wT a) (w,z)).1 =
      if z < 0 then evalWord q s.left w else evalWord q s.right w := by
    have hh := evalWord_conjugate (opposite s) w
    change evalWord q s.right (conjugateWord (wT a) w) = evalWord q s.left w at hh
    by_cases h : z < 0 <;> simp [factorWords,h,hh]
  change (evalWord q s.left (factorWords (wT a) (w,z)).1 ^ z.natAbs *
      evalFixed q (wT a) s.left xs) /
    (evalWord q s.right (factorWords (wT a) (w,z)).1 ^ z.natAbs *
      evalFixed q (wT a) s.right xs) = _
  rw [← div_mul_div_comm,hl,hr,zpow_signed_ratio]

private theorem pow_after_zpow {F : Type*} [Field F] (x : F) (z : Int) (n : Nat) :
    (x^z)^n = (x^n)^z := by
  calc
    (x^z)^n = (x^z)^(n : Int) := (zpow_natCast _ _).symm
    _ = x^(z*(n : Int)) := (zpow_mul _ _ _).symm
    _ = (x^n)^z := by rw [mul_comm z,zpow_mul,zpow_natCast]

omit [Fact a.Prime] in
/-- Every signed basis vector has exactly the same observation whether
one combines the gathered powers or evaluates the literal fixed packet
used by the existing packed conductor scan. -/
theorem observed_signed_packet (hs : rootFlag a q u = true)
    (ws : List IntPair) (vs : List (ZMod q))
    (h : List.Forall₂ (fun w v => observeWord a q r u w = some v) ws vs)
    (zs : List Int) (hz : zs.length = ws.length) :
    let s := orientedSite hs
    let xs := List.zipWith Prod.mk ws zs
    (evalFixed q (wT a) s.left xs / evalFixed q (wT a) s.right xs)^((q-1)/r) =
      (List.zipWith (fun v z => v^z) vs zs).prod := by
  induction h generalizing zs with
  | nil =>
    cases zs with
    | nil => simp [evalFixed]
    | cons z zs => simp at hz
  | @cons w v ws vs hw hrest ih =>
    cases zs with
    | nil => simp at hz
    | cons z zs =>
      have hz' : zs.length = ws.length := by simpa using hz
      have hv := ((observeWord_iff hs w v).mp hw).2.2
      simp only [List.zipWith_cons_cons,List.prod_cons]
      rw [ratioHead,mul_pow,pow_after_zpow,← hv,ih zs hz']

/-- The selected conductor is oriented only after the actual reference
scan accepts. The row contains canonical residue representatives. -/
structure Selected where
  prime : Nat
  root : Nat
  values : List Nat
  deriving Repr

def gatherAt (a q r : Nat) [Fact q.Prime] (es : List Entry) : Option Selected := do
  let u ← chooseRoot a q
  let vs ← observeWords a q r u (es.map Entry.generator)
  return ⟨q,u,vs.map ZMod.val⟩

def gatherSelected (a : Nat) (d : ConductorScan.Data) (xs : Fixed) (bound : Nat)
    (es : List Entry) : Option Selected := do
  let q ← (ConductorFixedScan.search d (wT a) (wN a) xs bound).1
  if h : q.Prime then
    letI : Fact q.Prime := ⟨h⟩
    gatherAt a q d.r es
  else none

/-- A real bounded hit produces all basis observations if the selected
prime avoids their actual integral supports. The witness/cutoff is
supplied. This theorem does not posit an analytic prime or coordinate
identification with a Kummer character. -/
theorem gatherSelected_of_hit (d : ConductorScan.Data) (xs : Fixed) (bound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (hHit : (ConductorFixedScan.search d (wT a) (wN a) xs bound).1 = some q)
    (hAway : ∀ e ∈ es, ¬ (q : Int) ∣ normZ (wT a) (wN a) e.generator) :
    ∃ (u : Nat) (hs : rootFlag a q u = true) (vs : List (ZMod q)),
      gatherSelected a d xs bound es = some ⟨q,u,vs.map ZMod.val⟩ ∧
      (∀ j < u, rootFlag a q j = false) ∧
      ConductorScan.arithmeticGate d q ∧ (2 ≤ q ∧ q ≤ bound) ∧
      List.Forall₂ (fun e v =>
        let s := orientedSite hs
        let x := reduceCMAt ha s (decode a ha e.generator)
        let y := reduceCMAt ha (opposite s) (decode a ha e.generator)
        x ≠ 0 ∧ y ≠ 0 ∧ v = (x/y)^((q-1)/d.r) ∧ v^d.r = 1) es vs ∧
      (∀ e ∈ es, Certified ha d.r e) := by
  have hTN : wT a^2+d.D = 4*wN a := hD.symm ▸ parity_parameters a
  obtain ⟨⟨hg,hp,s,_,_⟩,hbound,_⟩ :=
    (ConductorFixedScan.search_first_iff d _ _ xs hr hTN bound q).mp hHit
  have hR : d.r ∣ q-1 := (ConductorScan.arithmeticGate_valuationOne d q hr hg).1
  have hs0 : chooseRoot a q ≠ none := fun h => ((chooseRoot_none_iff a q).mp h) ⟨s⟩
  cases hR0 : chooseRoot a q with
  | none => exact (hs0 hR0).elim
  | some u =>
    obtain ⟨hs,hmin⟩ := (chooseRoot_first a q u).mp hR0
    have hW : ∀ w ∈ es.map Entry.generator, ¬ (q : Int) ∣ normZ (wT a) (wN a) w := by
      intro w hw
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
      exact hAway e he
    obtain ⟨vs,hvs,hRel⟩ := observeWords_total (r := d.r) hs _ hW
    obtain ⟨st',_,es',he',_,_,_,_,_,_,hC⟩ := basisPackets_spec ha d.r
    have hEq : es' = es := congrArg Prod.snd (Option.some.inj (he'.symm.trans he))
    have hC' : ∀ e ∈ es, Certified ha d.r e := hEq ▸ hC
    refine ⟨u,hs,vs,?_,hmin,hg,hbound,?_,hC'⟩
    · simp [gatherSelected,hHit,gatherAt,hR0,hp,hvs]
    · have hmap := (List.forall₂_map_left_iff (f := Entry.generator)).mp hRel
      exact hmap.imp (fun _ _ h => observation_actual ha hs hR _ _ h)

end PrimeFieldFactorization.ConductorObservations
