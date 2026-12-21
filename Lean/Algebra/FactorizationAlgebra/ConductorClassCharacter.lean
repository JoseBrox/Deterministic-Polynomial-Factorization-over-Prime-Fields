import FactorizationAlgebra.ConductorPrimaryFinish
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace PrimeFieldFactorization.ConductorClassCharacter

open ConductorCMOrder ConductorClassEquiv ConductorClassMultiply ConductorInputSite
open ConductorAdmissibleClass ConductorPrimaryFinish ConductorPrincipalWords
open SharedCMWitness (discriminantSize)
open scoped NumberField nonZeroDivisors

abbrev count (a : Nat) := (ConductorReducedEnum.enumerate (discriminantSize a)).length
abbrev Ix (a : Nat) := Fin (count a)
abbrev Word (a r : Nat) := Vector (ZMod r) (count a)
abbrev Table (a : Nat) := Vector (Vector (Option (Ix a)) (count a)) (count a)

/-- Quotient by rth powers is used only in the existence proof. No
basis of that quotient, nor a class-group operation oracle, is needed
by the executable reference producer. -/
theorem existsNormalized {G : Type*} [CommGroup G] {r : Nat} [Fact r.Prime] (c : G)
    (hc : ¬ ∃ x : G, x^r=c) :
    ∃ χ : Additive G →+ ZMod r, χ (Additive.ofMul c) = 1 := by
  let G' := Additive G
  let q : G' →+ ModN G' r := ModN.mkQ r
  have hn : q (Additive.ofMul c) ≠ 0 := by
    intro hz
    have hm : (Additive.ofMul c : G') ∈
        LinearMap.range (LinearMap.lsmul ℤ G' r) :=
      (Submodule.Quotient.mk_eq_zero _).mp hz
    obtain ⟨x,hx⟩ := hm
    have hh : r • x = Additive.ofMul c := by
      simpa only [LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul] using hx
    exact hc ⟨x.toMul, congrArg Additive.toMul hh⟩
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod r) hn
  exact ⟨f.toAddMonoidHom.comp q,hf⟩

theorem normalized_not_power {G : Type*} [CommGroup G] {r : Nat} [Fact r.Prime]
    (c : G) (χ : Additive G →+ ZMod r) (hn : χ (Additive.ofMul c) = 1) :
    ¬ ∃ x : G, x^r=c := by
  rintro ⟨x,hx⟩
  have he : r • Additive.ofMul x = Additive.ofMul c := congrArg Additive.ofMul hx
  rw [← he,map_nsmul,ZModModule.char_nsmul_eq_zero] at hn
  exact zero_ne_one hn

private theorem get_ofFn_exact {A : Type*} {n : Nat} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val]'i.isLt = f i
  exact Vector.getElem_ofFn i.isLt

def productAt (a : Nat) (i j : Ix a) : Option (Ix a) :=
  (multiplyIndex a i.val j.val).bind fun k =>
    if h : k < count a then some ⟨k,h⟩ else none

/-- Literal precomputed table from the verified canonical CM arithmetic;
a failed or out-of-range product is not treated as a relation. -/
def table (a : Nat) : Table a :=
  Vector.ofFn fun i : Ix a => Vector.ofFn fun j : Ix a => productAt a i j

theorem table_sound {a : Nat} [Fact a.Prime] (ha : 3 < a) (i j : Ix a) :
    ∃ k : Ix a, ((table a).get i).get j = some k ∧
      classAt ha k = classAt ha i * classAt ha j := by
  obtain ⟨k,hk,hc⟩ := multiplyIndex_sound ha i j
  refine ⟨k,?_,hc⟩
  have hb : k.val < count a := k.isLt
  simp only [table,get_ofFn_exact,productAt,hk,Option.bind_some,dite_eq_left hb]

def flag {a r : Nat} (T : Table a) (c : Ix a) (w : Word a r) : Bool :=
  decide (w.get c = 1) &&
    (List.finRange (count a)).all fun i =>
      (List.finRange (count a)).all fun j =>
        match (T.get i).get j with
        | none => false
        | some k => decide (w.get k = w.get i + w.get j)

theorem flag_exact {a r : Nat} (T : Table a) (c : Ix a) (w : Word a r) :
    flag T c w = true ↔ w.get c = 1 ∧
      ∀ i j : Ix a, ∃ k : Ix a, (T.get i).get j = some k ∧
        w.get k = w.get i + w.get j := by
  simp only [flag,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_finRange,true_implies]
  apply and_congr_right
  intro _
  constructor
  · intro h i j
    specialize h i j
    cases hk : (T.get i).get j with
    | none => simp [hk] at h
    | some k => exact ⟨k,rfl,by simpa [hk] using h⟩
  · intro h i j
    obtain ⟨k,hk,hw⟩ := h i j
    simp [hk,hw]

/-- Passing all literal multiplication rows gives an additive character
of the actual class group, not just of an unverified table. -/
theorem flag_sound {a r : Nat} [Fact a.Prime] (ha : 3 < a) (c : Ix a) (w : Word a r)
    (hf : flag (table a) c w = true) :
    ∃ χ : Additive (ClassGroup (𝓞 (RawCM a))) →+ ZMod r,
      χ (Additive.ofMul (classAt ha c)) = 1 ∧
      ∀ i : Ix a, w.get i = χ (Additive.ofMul (classAt ha i)) := by
  let e := Equiv.ofBijective (classAt ha) (classAt_bijective ha)
  have he (i : Ix a) : e.symm (classAt ha i) = i := e.symm_apply_apply i
  have hEval (x : ClassGroup (𝓞 (RawCM a))) : classAt ha (e.symm x) = x := e.apply_symm_apply x
  obtain ⟨hn,hrows⟩ := (flag_exact (table a) c w).mp hf
  let read (x : Additive (ClassGroup (𝓞 (RawCM a)))) := w.get (e.symm x.toMul)
  have hadd (x y : Additive (ClassGroup (𝓞 (RawCM a)))) : read (x+y)=read x+read y := by
    let i := e.symm x.toMul
    let j := e.symm y.toMul
    obtain ⟨k,hk,hc⟩ := table_sound ha i j
    obtain ⟨l,hl,hr⟩ := hrows i j
    have hkl : l = k := Option.some.inj (hl.symm.trans hk)
    subst l
    have hh : classAt ha k = (x+y).toMul := by
      rw [hc,hEval,hEval]; rfl
    change w.get (e.symm (x+y).toMul) = w.get i + w.get j
    rwa [← hh,he]
  have hz : read 0 = 0 := by
    have hh := hadd 0 0
    simp only [add_zero] at hh
    exact add_left_cancel (hh.symm.trans (add_zero (read 0)).symm)
  let χ : Additive (ClassGroup (𝓞 (RawCM a))) →+ ZMod r :=
    { toFun := read, map_zero' := hz, map_add' := hadd }
  refine ⟨χ,?_,?_⟩
  · change read (Additive.ofMul (classAt ha c)) = 1
    rwa [show read (Additive.ofMul (classAt ha c)) = w.get c from congrArg w.get (he c)]
  · intro i
    change w.get i = w.get (e.symm (classAt ha i))
    rw [he]

theorem flag_complete {a r : Nat} [Fact a.Prime] (ha : 3 < a) (c : Ix a)
    (χ : Additive (ClassGroup (𝓞 (RawCM a))) →+ ZMod r)
    (hn : χ (Additive.ofMul (classAt ha c)) = 1) :
    flag (table a) c (Vector.ofFn fun i : Ix a => χ (Additive.ofMul (classAt ha i))) = true := by
  refine (flag_exact (table a) c _).mpr ⟨by simpa only [get_ofFn_exact] using hn,?_⟩
  intro i j
  obtain ⟨k,hk,hc⟩ := table_sound ha i j
  refine ⟨k,hk,?_⟩
  rw [get_ofFn_exact,get_ofFn_exact,get_ofFn_exact,hc]
  exact map_add χ _ _

/-- Exhaustive finite correctness reference. The table is built once
before enumerating rows; no fast linear solver or tariff is asserted. -/
def scan (a r : Nat) (c : Ix a) : Option (Word a r) :=
  let T := table a
  (CyclotomicReferenceInput.words r (count a)).find? (flag T c)

theorem scan_sound {a r : Nat} [Fact a.Prime] (ha : 3 < a) (c : Ix a) (w : Word a r)
    (hw : scan a r c = some w) :
    ∃ χ : Additive (ClassGroup (𝓞 (RawCM a))) →+ ZMod r,
      χ (Additive.ofMul (classAt ha c)) = 1 ∧
      ∀ i : Ix a, w.get i = χ (Additive.ofMul (classAt ha i)) :=
  flag_sound ha c w (List.find?_some hw)

theorem scan_iff {a r : Nat} [Fact a.Prime] [Fact r.Prime] (ha : 3 < a) (c : Ix a) :
    (∃ w, scan a r c = some w) ↔
      ¬ ∃ x : ClassGroup (𝓞 (RawCM a)), x^r=classAt ha c := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨χ,hχ,_⟩ := scan_sound ha c w hw
    exact normalized_not_power _ χ hχ
  · intro hn
    obtain ⟨χ,hχ⟩ := existsNormalized (classAt ha c) hn
    let w : Word a r := Vector.ofFn fun i : Ix a => χ (Additive.ofMul (classAt ha i))
    have ht : flag (table a) c w = true := flag_complete ha c χ hχ
    have hp : r.Prime := Fact.out
    let _ : NeZero r := ⟨hp.ne_zero⟩
    cases hs : scan a r c with
    | none => exact ((List.find?_eq_none.mp hs w
        (CyclotomicReferenceInput.words_complete _ _ w)) ht).elim
    | some x => exact ⟨x,rfl⟩

/-- Same input orientation and class index as the maximal-order
decision. A malformed index is rejected, not assigned a class. -/
def fromSite (a p u r : Nat) : Option (Ix a × Word a r) := do
  if r.Prime then
    let j ← siteIndex a p u
    if hj : j < count a then
      let c : Ix a := ⟨j,hj⟩
      (scan a r c).map (fun w => (c,w))
    else none
  else none

theorem fromSite_exact {a p u r : Nat} [Fact r.Prime] (c : Ix a) (w : Word a r) :
    fromSite a p u r = some (c,w) ↔
      siteIndex a p u = some c.val ∧ scan a r c = some w := by
  have hp : r.Prime := Fact.out
  unfold fromSite
  simp only [hp,ite_true]
  constructor
  · intro h
    obtain ⟨j,hj,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp h
      cases he
      exact ⟨hj,hx⟩
    · cases h
  · rintro ⟨hj,hw⟩
    have hc : c.val < count a := c.isLt
    simp [hj,hc,hw]

theorem fromSite_sound {a p u r : Nat} [Fact a.Prime] [Fact p.Prime] [Fact r.Prime]
    (ha : 3 < a) (hu : rootFlag a p u = true) (c : Ix a) (w : Word a r)
    (hw : fromSite a p u r = some (c,w)) :
    ∃ (I : (Ideal (𝓞 (RawCM a)))⁰) (χ : Additive (ClassGroup (𝓞 (RawCM a))) →+ ZMod r),
      I.1 = cmSiteIdeal ha (orientedSite hu) ∧
      χ (Additive.ofMul (ClassGroup.mk0 I)) = 1 ∧
      ∀ i : Ix a, w.get i = χ (Additive.ofMul (classAt ha i)) := by
  obtain ⟨hc,hs⟩ := (fromSite_exact c w).mp hw
  obtain ⟨j,hI,hj,hclass⟩ := siteIndex_sound ha hu
  have he : j = c := Fin.ext (Option.some.inj (hj.symm.trans hc))
  subst j
  obtain ⟨χ,hn,hread⟩ := scan_sound ha c w hs
  exact ⟨⟨_,hI⟩,χ,rfl,hclass ▸ hn,hread⟩

/-- Exact availability at an authenticated site, including the case
where the selected class has order strictly larger than r. -/
theorem fromSite_iff_maximal {a p u r : Nat} [Fact a.Prime] [Fact p.Prime] [Fact r.Prime]
    (ha : 3 < a) (hu : rootFlag a p u = true) :
    (∃ c w, fromSite a p u r = some (c,w)) ↔ chooseRoute a p u r = some .maximalOrder := by
  obtain ⟨j,hI,hj,hclass⟩ := siteIndex_sound ha hu
  obtain ⟨hI',he⟩ := chooseRoute_exact ha hu r
  have hroute : chooseRoute a p u r = some .maximalOrder ↔
      ¬ ∃ x : ClassGroup (𝓞 (RawCM a)), x^r=classAt ha j := by
    rw [hclass]
    exact he.2
  rw [hroute,← scan_iff ha j]
  constructor
  · rintro ⟨c,w,hw⟩
    obtain ⟨hc,hs⟩ := (fromSite_exact c w).mp hw
    have h : c = j := Fin.ext (Option.some.inj (hc.symm.trans hj))
    exact ⟨w,h ▸ hs⟩
  · rintro ⟨w,hw⟩
    exact ⟨j,w,(fromSite_exact j w).mpr ⟨hj,hw⟩⟩

end PrimeFieldFactorization.ConductorClassCharacter
