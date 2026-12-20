import FactorizationAlgebra.ConductorAdmissibleClass
import Mathlib.Algebra.Group.Subgroup.Lattice

namespace PrimeFieldFactorization.ConductorTorsionPackets
open ConductorCMOrder ConductorPrincipalWords ConductorIdealTrace ConductorReducedForm
  ConductorGaussReduce ConductorClassEquiv ConductorInputSite ConductorAlphaProducer
  ConductorAdmissibleClass ConductorFixedAssembly QuadraticConductorBatch
open SharedCMWitness (discriminantSize)
open scoped NumberField nonZeroDivisors

private abbrev forms (a : Nat) := ConductorReducedEnum.enumerate (discriminantSize a)
private abbrev Ix (a : Nat) := Fin (forms a).length

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

/-- Exhaustive finite reference list of the canonical r-torsion classes,
including the neutral class. It is not assumed to be a basis. -/
def torsionIndices (a r : Nat) : List Nat :=
  match unitIndex a with
  | none => []
  | some j => (List.range (forms a).length).filter fun i => powerIndex a i r == some j

theorem mem_torsionIndices (r i : Nat) :
    i ∈ torsionIndices a r ↔ ∃ (hi : i < (forms a).length), (classAt ha (⟨i,hi⟩ : Ix a))^r = 1 := by
  obtain ⟨j,hj,hunit⟩ := unitIndex_sound ha
  simp only [torsionIndices,hj,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨hi,hflag⟩
    obtain ⟨k,hk,hpow⟩ := powerIndex_sound ha (⟨i,hi⟩ : Ix a) r
    have hh := beq_iff_eq.mp hflag
    rw [hk] at hh
    have he : k = j := Fin.ext (Option.some.inj hh)
    exact ⟨hi, hpow.symm.trans (he ▸ hunit)⟩
  · rintro ⟨hi,he⟩
    obtain ⟨k,hk,hpow⟩ := powerIndex_sound ha (⟨i,hi⟩ : Ix a) r
    have he' : k = j := (classAt_bijective ha).1 (hpow.trans (he.trans hunit.symm))
    exact ⟨hi,beq_iff_eq.mpr (he' ▸ hk)⟩

theorem torsionIndices_nodup (a r : Nat) : (torsionIndices a r).Nodup := by
  unfold torsionIndices
  split
  · exact List.nodup_nil
  · exact List.Nodup.filter _ List.nodup_range

/-- Its actual subgroup in the ideal class group. -/
def torsionGroup (a : Nat) [Fact a.Prime] (r : Nat) : Subgroup (ClassGroup (𝓞 (RawCM a))) where
  carrier := {c | c^r = 1}
  one_mem' := one_pow _
  mul_mem' := by
    intro x y hx hy
    change x^r=1 at hx
    change y^r=1 at hy
    change (x*y)^r=1
    rw [mul_pow,hx,hy,mul_one]
  inv_mem' := by
    intro x hx
    change x^r=1 at hx
    change (x⁻¹)^r=1
    rw [inv_pow,hx,inv_one]

/-- Every actual torsion class, not merely every syntax-level form, is
represented in this list. Thus the packet list has a proved spanning
class family even though it may contain redundant entries. -/
theorem torsionIndices_span (r : Nat) :
    Subgroup.closure {c : ClassGroup (𝓞 (RawCM a)) |
      ∃ (i : Ix a), i.val ∈ torsionIndices a r ∧ classAt ha i = c} =
      torsionGroup a r := by
  apply le_antisymm
  · apply (Subgroup.closure_le (torsionGroup a r)).mpr
    rintro c ⟨i,hi,rfl⟩
    obtain ⟨_,hpow⟩ := (mem_torsionIndices ha r i.val).mp hi
    exact hpow
  · intro c hc
    obtain ⟨i,hi⟩ := (classAt_bijective ha).2 c
    apply Subgroup.subset_closure
    refine ⟨i,(mem_torsionIndices ha r i.val).mpr ⟨i.isLt,?_⟩,hi⟩
    change c^r=1 at hc
    rwa [hi]

/-- One literal integral generator associated to an exact canonical
reduced ideal, retaining the actual class-list address. -/
structure Entry where
  index : Nat
  form : Form
  generator : IntPair

def torsionEntry (a r i : Nat) : Option Entry := do
  let f ← (forms a)[i]?
  let w ← findAlpha (wT a) (wN a) (powerRows (wT a) (wN a)
    (words (formWords (wT a) f)) r) (f.A^r)
  pure ⟨i,f,w⟩

/-- Exact authenticity of a produced torsion row, not a predicate
assumed about the executable input. -/
def Certified (r : Nat) (e : Entry) : Prop :=
  ∃ i : Ix a, i.val = e.index ∧ (forms a).get i = e.form ∧ classAt ha i ^ r = 1 ∧
    Ideal.span {decode a ha e.generator} = (formIdeal ha e.form)^r

private theorem form_scalar (f : Form) : (f.A : 𝓞 (RawCM a)) ∈ formIdeal ha f := by
  have he : decode a ha ((f.A : Int),0) ∈ formIdeal ha f :=
    Ideal.subset_span ⟨_,by simp [words,formWords],rfl⟩
  simpa [decode,intImage] using he

theorem torsionEntry_total (r i : Nat) (hi : i ∈ torsionIndices a r) :
    ∃ e, torsionEntry a r i = some e ∧ e.index = i ∧ Certified ha r e := by
  obtain ⟨hil,hc⟩ := (mem_torsionIndices ha r i).mp hi
  let j : Ix a := ⟨i,hil⟩
  let f := (forms a).get j
  let rows := powerRows (wT a) (wN a) (words (formWords (wT a) f)) r
  let m := f.A^r
  have hf : Reduced (discriminantSize a) f :=
    (ConductorReducedEnum.mem_enumerate _ _).mp (List.get_mem ..)
  have hn : formIdeal ha f ∈ (Ideal (𝓞 (RawCM a)))⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr (formIdeal_ne_bot ha f hf)
  have hp : (formIdeal ha f ^ r).IsPrincipal := (ClassGroup.mk0_pow_eq_one_iff hn r).mp hc
  obtain ⟨⟨alpha,hα⟩⟩ := hp
  have hrows : genIdeal ha rows = formIdeal ha f^r := powerRows_ideal ha _ _
  have hm : 0 < m := pow_pos hf.1 _
  have hM : (m : 𝓞 (RawCM a)) ∈ genIdeal ha rows := by
    rw [hrows]
    change (↑(f.A^r) : 𝓞 (RawCM a)) ∈ _
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_pow (form_scalar ha f) r
  have hSome := (findAlpha_isSome_iff ha rows m hm hM).mpr ⟨alpha,hα.symm.trans hrows.symm⟩
  cases hW : findAlpha (wT a) (wN a) rows m with
  | none => simp [hW] at hSome
  | some w =>
    have hg : (forms a)[i]? = some f := List.getElem?_eq_getElem hil
    have hgen : Ideal.span {decode a ha w} = formIdeal ha f^r :=
      (findAlpha_sound ha _ _ _ hW).trans hrows
    refine ⟨⟨i,f,w⟩,?_,rfl,⟨j,rfl,rfl,hc,hgen⟩⟩
    change ((forms a)[i]?).bind (fun f' => (findAlpha (wT a) (wN a)
      (powerRows (wT a) (wN a) (words (formWords (wT a) f')) r) (f'.A^r)).bind
        (fun w' => some (Entry.mk i f' w'))) = some (Entry.mk i f w)
    rw [hg,Option.bind_some]
    change (findAlpha (wT a) (wN a) rows m).bind _ = _
    rw [hW,Option.bind_some]

/-- Complete fixed torsion-word producer. No principal-generator
certificates or bit-size guidance are supplied to this reference routine. -/
def torsionEntries (a r : Nat) : Option (List Entry) :=
  (torsionIndices a r).mapM (torsionEntry a r)

private theorem entryList_total (r : Nat) (is : List Nat)
    (h : ∀ i ∈ is, i ∈ torsionIndices a r) :
    ∃ es : List Entry, is.mapM (torsionEntry a r) = some es ∧
      es.map Entry.index = is ∧ ∀ e ∈ es, Certified ha r e := by
  induction is with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons i is ih =>
    obtain ⟨e,he,hi,hC⟩ := torsionEntry_total ha r i (h i (by simp))
    obtain ⟨es,hes,his,hCs⟩ := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    refine ⟨e::es,?_,by simp [hi,his],?_⟩
    · simp [List.mapM_cons,he,hes]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hC
      · exact hCs w hw

theorem torsionEntries_total (r : Nat) :
    ∃ es : List Entry, torsionEntries a r = some es ∧
      es.map Entry.index = torsionIndices a r ∧ ∀ e ∈ es, Certified ha r e :=
  entryList_total ha r _ (fun _ h => h)

/-- Signed exponent lists must specify every recorded position. The
word is an assembly of ratios, not a finite-field logarithm calculation. -/
def correction (es : List Entry) (zs : List Int) : Option Fixed :=
  if es.length = zs.length then some (List.zipWith (fun e z => (e.generator,z)) es zs)
  else none

private theorem correction_matches (r : Nat) (es : List Entry) (zs : List Int) (W : Fixed)
    (hC : ∀ e ∈ es, Certified ha r e) (h : correction es zs = some W) :
    ∃ ws : List (PrincipalWord a), prepare a ws = W ∧
      ws.map PrincipalWord.exponent = zs ∧
      List.Forall₂ (fun e w => w.idealFactors = [(formIdeal ha e.form,r)] ∧
        w.generator = decode a ha e.generator) es ws := by
  induction es generalizing zs W with
  | nil =>
    cases zs with
    | nil =>
      have he : [] = W := by simpa [correction] using h
      exact ⟨[],he,rfl,.nil⟩
    | cons z zs => simp [correction] at h
  | cons e es ih =>
    cases zs with
    | nil => simp [correction] at h
    | cons z zs =>
      by_cases hl : es.length = zs.length
      · let V := List.zipWith (fun e z => (e.generator,z)) es zs
        have hV : correction es zs = some V := by simp [correction,hl,V]
        have hW : (e.generator,z)::V = W := by
          simpa [correction,hl,V] using h
        obtain ⟨ws,hw,hzs,hrel⟩ := ih zs V (fun w hw => hC w (List.mem_cons_of_mem _ hw)) hV
        obtain ⟨_,_,_,_,hgen⟩ := hC e (by simp)
        let w := basisWord (formIdeal ha e.form) r (decode a ha e.generator) hgen z
        refine ⟨w::ws,?_,?_,.cons ⟨rfl,rfl⟩ hrel⟩
        · simpa [w,basisWord,prepare,encode_decode] using congrArg (List.cons (e.generator,z)) hw |>.trans hW
        · simpa [w,basisWord] using hzs
      · simp [correction,hl] at h

theorem correction_prepared (r : Nat) (es : List Entry) (zs : List Int) (W : Fixed)
    (he : torsionEntries a r = some es) (hW : correction es zs = some W) :
    ∃ ws : List (PrincipalWord a), prepare a ws = W ∧
      ws.map PrincipalWord.exponent = zs ∧
      List.Forall₂ (fun e w => w.idealFactors = [(formIdeal ha e.form,r)] ∧
        w.generator = decode a ha e.generator) es ws := by
  obtain ⟨es',he',_,hC⟩ := torsionEntries_total ha r
  have heq : es' = es := Option.some.inj (he'.symm.trans he)
  exact correction_matches ha r es zs W (heq ▸ hC) hW

/-- A fixed affine scan packet assembled from the real offset and the
entire authenticated finite torsion generator list. The use of all
torsion classes here does not assert efficient independent coordinates. -/
def affineCorrection (a p u r : Nat) (zs : List Int) : Option (Form × Fixed) := do
  let base ← admissibleBeta a p u r
  let es ← torsionEntries a r
  let W ← correction es zs
  pure (base.1,base.2 ++ W)


theorem affineCorrection_isSome_iff {p u : Nat} [Fact p.Prime] (hs : rootFlag a p u = true)
    (r : Nat) (zs : List Int)
    (hP : cmSiteIdeal ha (orientedSite hs) ∈ (Ideal (𝓞 (RawCM a)))⁰) :
    (affineCorrection a p u r zs).isSome = true ↔
      (∃ c : ClassGroup (𝓞 (RawCM a)),
        c^r = ClassGroup.mk0 ⟨cmSiteIdeal ha (orientedSite hs),hP⟩) ∧
        zs.length = (torsionIndices a r).length := by
  obtain ⟨es,he,hidx,_⟩ := torsionEntries_total ha r
  have hlen : es.length = (torsionIndices a r).length := by
    simpa using congrArg List.length hidx
  have hyes := admissibleBeta_isSome_iff ha hs r hP
  cases hB : admissibleBeta a p u r with
  | none =>
    have hn : ¬ ∃ c : ClassGroup (𝓞 (RawCM a)),
        c^r = ClassGroup.mk0 ⟨cmSiteIdeal ha (orientedSite hs),hP⟩ := by
      intro h
      simpa [hB] using hyes.mpr h
    simp [affineCorrection,hB,hn]
  | some b =>
    have hy := hyes.mp (by simp [hB])
    by_cases h : es.length = zs.length
    · simp [affineCorrection,hB,he,correction,h,hy,← hlen]
    · simp [affineCorrection,hB,he,correction,h,hy,← hlen,Ne.symm h]

theorem affineCorrection_prepared {p u : Nat} [Fact p.Prime] (hs : rootFlag a p u = true)
    (r : Nat) (zs : List Int) (f : Form) (W : Fixed)
    (h : affineCorrection a p u r zs = some (f,W)) :
    ∃ (hf : Reduced (discriminantSize a) f)
      (hP : cmSiteIdeal ha (orientedSite hs) ∈ (Ideal (𝓞 (RawCM a)))⁰),
        (formClass ha f hf.1)^r = ClassGroup.mk0 ⟨cmSiteIdeal ha (orientedSite hs),hP⟩ ∧
        ∃ (alpha : IntPair) (hα : Ideal.span {decode a ha alpha} =
          cmSiteIdeal ha (orientedSite hs) * ((formIdeal ha f).map (conjIntegers a).toRingHom)^r)
          (es : List Entry) (ws : List (PrincipalWord a)),
            torsionEntries a r = some es ∧ ws.map PrincipalWord.exponent = zs ∧
            List.Forall₂ (fun e w => w.idealFactors = [(formIdeal ha e.form,r)] ∧
              w.generator = decode a ha e.generator) es ws ∧
            W = prepare a (affineWord (cmSiteIdeal ha (orientedSite hs))
              ((formIdeal ha f).map (conjIntegers a).toRingHom) r (decode a ha alpha) hα :: ws) := by
  obtain ⟨es,he,_,_⟩ := torsionEntries_total ha r
  cases hB : admissibleBeta a p u r with
  | none => simp [affineCorrection,hB] at h
  | some b =>
    obtain ⟨g,V⟩ := b
    cases hW : correction es zs with
    | none => simp [affineCorrection,hB,he,hW] at h
    | some U =>
      have hEq : g = f ∧ V++U = W := by simpa [affineCorrection,hB,he,hW] using h
      obtain ⟨rfl,rfl⟩ := hEq
      obtain ⟨hf,hP,hF,alpha,hα,hV⟩ := admissibleBeta_sound ha hs r g V hB
      obtain ⟨ws,hU,hzs,hrel⟩ := correction_prepared ha r es zs U he hW
      refine ⟨hf,hP,hF,alpha,hα,es,ws,he,hzs,hrel,?_⟩
      rw [hV,← hU]
      rfl

end PrimeFieldFactorization.ConductorTorsionPackets
