import FactorizationAlgebra.ConductorClassMultiply
import FactorizationAlgebra.ConductorFixedScan

namespace PrimeFieldFactorization.ConductorInputSite

open ConductorCMOrder ConductorPrincipalWords ConductorSplitSite ConductorResidueIdeal
  ConductorGaussReduce ConductorIdealClass ConductorIdealTrace ConductorReducedForm
  ConductorClassEquiv ConductorClassMultiply ConductorFixedAssembly QuadraticConductorBatch QuadraticConductorSymbol
open SharedCMWitness (discriminantSize)
open scoped NumberField nonZeroDivisors

/-- Arithmetic validator for a scalar root without a repeated residue factor. -/
def rootFlag (a p u : Nat) : Bool :=
  decide (u < p ∧ (u : ZMod p)^2 + (-(wT a : ZMod p) * u + wN a) = 0 ∧
    2*(u : ZMod p) ≠ (wT a : ZMod p))

theorem rootFlag_iff (a p u : Nat) : rootFlag a p u = true ↔
    u < p ∧ (poly p (wT a) (wN a)).IsRoot (u : ZMod p) ∧
      2*(u : ZMod p) ≠ (wT a : ZMod p) := by
  simp [rootFlag, Polynomial.IsRoot, poly]

/-- A reference orientation, choosing the least representative of a
simple root. A fast root extractor can instead call the same validator. -/
def chooseRoot (a p : Nat) : Option Nat := (List.range p).find? (rootFlag a p)

theorem chooseRoot_first (a p u : Nat) : chooseRoot a p = some u ↔
    rootFlag a p u = true ∧ ∀ v < u, rootFlag a p v = false := by
  simp only [chooseRoot, List.find?_range_eq_some, List.mem_range, Bool.not_eq_true']
  constructor
  · exact fun ⟨h,_,hs⟩ => ⟨h,hs⟩
  · intro ⟨h,hs⟩
    exact ⟨h, ((rootFlag_iff a p u).mp h).1, hs⟩

def orientedSite {a p u : Nat} (h : rootFlag a p u = true) : Site p (wT a) (wN a) :=
  Site.ofSimpleRoot (u : ZMod p) ((rootFlag_iff a p u).mp h).2.1
    ((rootFlag_iff a p u).mp h).2.2

theorem chooseRoot_none_iff (a p : Nat) [Fact p.Prime] :
    chooseRoot a p = none ↔ ¬ Nonempty (Site p (wT a) (wN a)) := by
  constructor
  · intro hn ⟨s⟩
    have hu := ZMod.val_lt s.left
    have he : rootFlag a p s.left.val = true := by
      apply (rootFlag_iff a p s.left.val).mpr
      rw [ZMod.natCast_zmod_val]
      refine ⟨hu, ?_, ?_⟩
      · rw [s.factor]
        simp [Polynomial.IsRoot]
      · intro hh
        apply s.distinct
        linear_combination hh - s.trace_eq
    have hd := List.find?_eq_none.mp hn s.left.val (List.mem_range.mpr hu)
    exact hd he
  · intro hn
    cases he : chooseRoot a p with
    | none => rfl
    | some u => exact (hn ⟨orientedSite ((chooseRoot_first a p u).mp he).1⟩).elim

/-- The non-normalized prime ideal must be preserved in the affine power
product, even after computing its much smaller canonical class form. -/
def siteWords (p u : Nat) : Two := (((p : Int),0), (-(u : Int),1))

theorem siteForm_valid {a p u : Nat} [Fact a.Prime] (ha : 3 < a)
    (h : rootFlag a p u = true) :
    Valid (discriminantSize a) (fromNormalized (wT a) (wN a) p (-(u : Int))) := by
  apply fromNormalized_valid ha p (by have := ((rootFlag_iff a p u).mp h).1; omega)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have hh := ((rootFlag_iff a p u).mp h).2.1
  simp only [Polynomial.IsRoot, poly, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C] at hh
  push_cast
  calc
    (-(u : ZMod p))^2 + (wT a : ZMod p)*(-(u : ZMod p)) + (wN a : ZMod p) =
      (u : ZMod p)^2 + (-(wT a : ZMod p)*(u : ZMod p) + (wN a : ZMod p)) := by ring
    _ = 0 := hh

variable {a p u : Nat} [Fact a.Prime] (ha : 3 < a)

/-- The literal integer words generate the *actual* prime ideal above p,
with exactly the residue orientation certified by the validator. -/
theorem siteWords_ideal [Fact p.Prime] (h : rootFlag a p u = true) :
    genIdeal ha (words (siteWords p u)) = cmSiteIdeal ha (orientedSite h) := by
  let e := cmOrderEquiv a ha
  have hk : (orientedSite h).left.val = u :=
    ZMod.val_natCast_of_lt ((rootFlag_iff a p u).mp h).1
  unfold cmSiteIdeal residueIdeal
  change _ = (Ideal.span {(p : O (wT a) (wN a)),
    omegaWord (wT a) (wN a) - ((orientedSite h).left.val : O (wT a) (wN a))}).comap e.symm.toRingHom
  rw [RingEquiv.toRingHom_eq_coe, ← Ideal.map_comap_of_equiv e, Ideal.map_span, hk]
  unfold genIdeal
  congr 1
  have hp : decode a ha ((p : Int),0) = e (p : O (wT a) (wN a)) := by
    simp [decode, intImage]
  have hw : decode a ha (-(u : Int),1) =
      e (omegaWord (wT a) (wN a) - (u : O (wT a) (wN a))) := by
    simp [decode, intImage, omegaWord, sub_eq_neg_add, e]
  ext z
  simp [genSet, words, siteWords, hp, hw, eq_comm]

/-- Canonical index of the chosen ideal, not of its other split site. -/
def siteIndex (a p u : Nat) : Option Nat := do
  if rootFlag a p u then
    let x ← reduce (fromNormalized (wT a) (wN a) p (-(u : Int)))
    (ConductorReducedEnum.enumerate (discriminantSize a)).findIdx? (equalForm x.1)
  else
    none

theorem siteIndex_sound [Fact p.Prime] (h : rootFlag a p u = true) :
    ∃ (i : Fin (ConductorReducedEnum.enumerate (discriminantSize a)).length)
      (hp : cmSiteIdeal ha (orientedSite h) ∈ (Ideal (𝓞 (RawCM a)))⁰),
      siteIndex a p u = some i.val ∧
        classAt ha i = ClassGroup.mk0 ⟨cmSiteIdeal ha (orientedSite h),hp⟩ := by
  let f := fromNormalized (wT a) (wN a) p (-(u : Int))
  have hv := siteForm_valid ha h
  obtain ⟨g,M,hg,hr,_,hmem,hcl⟩ := reduce_cm_class ha f hv
  let L := ConductorReducedEnum.enumerate (discriminantSize a)
  have he : ∃ w, w ∈ L ∧ equalForm g w := ⟨g,hmem,(equalForm_correct g g).mpr rfl⟩
  have hk := List.findIdx?_eq_some_of_exists he
  obtain ⟨hkl,hkt,_⟩ := List.findIdx?_eq_some_iff_getElem.mp hk
  let i : Fin L.length := ⟨L.findIdx (equalForm g),hkl⟩
  have hgi : g = L.get i := (equalForm_correct _ _).mp hkt
  have hfp : formIdeal ha f = cmSiteIdeal ha (orientedSite h) := by
    unfold formIdeal
    rw [fromNormalized_words (a := a)]
    exact siteWords_ideal ha h
  have hp : cmSiteIdeal ha (orientedSite h) ∈ (Ideal (𝓞 (RawCM a)))⁰ := by
    rw [← hfp]
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    intro hz
    have hm : decode a ha ((p : Int),0) ∈ formIdeal ha f := by
      unfold formIdeal
      rw [fromNormalized_words (a := a)]
      exact Ideal.subset_span ⟨_, by simp [words],rfl⟩
    rw [hz, Ideal.zero_eq_bot] at hm
    have hn := Ideal.mem_bot.mp hm
    have hh : decode a ha ((p : Int),0) = (p : 𝓞 (RawCM a)) := by
      simp [decode,intImage]
    exact (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero) (hh ▸ hn)
  refine ⟨i,hp,?_,?_⟩
  · unfold siteIndex
    rw [ite_eq_left h]
    change ((reduce f).bind fun x => L.findIdx? (equalForm x.1)) = some i.val
    rw [hr,Option.bind_some,hk]
  · have hh : classAt ha i = formClass ha g hg := by
      unfold classAt formClass
      apply congrArg ClassGroup.mk0
      apply Subtype.ext
      exact congrArg (formIdeal ha) hgi.symm
    rw [hh, ← hcl]
    unfold formClass
    exact congrArg ClassGroup.mk0 (Subtype.ext hfp)

/-- The selected orientation is returned alongside its canonical class
index, so callers can retain the same literal prime at every r. -/
def chooseInput (a p : Nat) : Option (Nat × Nat) := do
  let u ← chooseRoot a p
  let i ← siteIndex a p u
  pure (u,i)

/-- An authenticated nonzero Euler discriminant guarantees that the
reference orientation stage and the canonical class lookup both succeed. -/
theorem chooseInput_of_split [Fact p.Prime] (hp : 2 < p)
    (h : ConductorFixedScan.splitFlag (discriminantSize a) p = true) :
    ∃ (u : Nat) (hs : rootFlag a p u = true)
      (i : Fin (ConductorReducedEnum.enumerate (discriminantSize a)).length)
      (hP : cmSiteIdeal ha (orientedSite hs) ∈ (Ideal (𝓞 (RawCM a)))⁰),
      chooseInput a p = some (u,i.val) ∧
        (∀ v < u, rootFlag a p v = false) ∧
        classAt ha i = ClassGroup.mk0 ⟨cmSiteIdeal ha (orientedSite hs),hP⟩ := by
  have hex : Nonempty (Site p (wT a) (wN a)) :=
    (ConductorFixedScan.discriminant_iff_site _ _ _ _ hp (parity_parameters a)).mp
      ((ConductorFixedScan.splitFlag_iff_discriminant _ _ hp).mp h)
  cases hu : chooseRoot a p with
  | none => exact ((chooseRoot_none_iff a p).mp hu hex).elim
  | some u =>
    obtain ⟨hs,hmin⟩ := (chooseRoot_first a p u).mp hu
    obtain ⟨i,hP,hi,hC⟩ := siteIndex_sound ha hs
    exact ⟨u,hs,i,hP,by simp [chooseInput,hu,hi],hmin,hC⟩

/-- Produce the actual fixed scan packet after checking a binary ideal
power receipt. The prime factor is the literal site ideal, not a
class-equivalent reduced ideal. Receipt production remains separate. -/
def affinePacket (a p u : Nat) (f : Form) (r : Nat)
    (rs : List ConductorIdealPower.Receipt) (alpha : IntPair)
    (xy yx : List (List Int)) : Option Fixed :=
  if rootFlag a p u && verifyAffineReduced a (siteWords p u) f r rs alpha xy yx then
    some [(alpha,1)]
  else none

theorem affinePacket_sound [Fact p.Prime] (f : Form) (r : Nat)
    (rs : List ConductorIdealPower.Receipt) (alpha : IntPair)
    (xy yx : List (List Int)) (W : Fixed)
    (h : affinePacket a p u f r rs alpha xy yx = some W) :
    ∃ (hs : rootFlag a p u = true),
      Reduced (discriminantSize a) f ∧
      ∃ (hp : Ideal.span {decode a ha alpha} = cmSiteIdeal ha (orientedSite hs) *
        ((formIdeal ha f).map (conjIntegers a).toRingHom)^r),
      W = prepare a [affineWord (cmSiteIdeal ha (orientedSite hs))
          ((formIdeal ha f).map (conjIntegers a).toRingHom) r (decode a ha alpha) hp] ∧
      rs.length ≤ 2*r.log2+1 := by
  unfold affinePacket at h
  split at h
  · rename_i hv
    obtain ⟨hs,hv⟩ := Bool.and_eq_true_iff.mp hv
    obtain ⟨hf,hp',hl⟩ := verifyAffineReduced_sound ha _ _ _ _ _ _ _ hv
    rw [siteWords_ideal ha hs] at hp'
    have hz : W = [(alpha,1)] := (Option.some.inj h).symm
    refine ⟨hs,hf,hp',?_,hl⟩
    rw [hz]
    simp [prepare,affineWord,encode_decode]
  · cases h

-- Both discriminant conventions, an inert prime, and a repeated root.
example : chooseRoot 23 3 = some 0 := by decide
example : chooseRoot 5 3 = some 1 := by decide
example : chooseRoot 23 5 = none := by decide
example : chooseRoot 23 23 = none := by decide

private def smokeReceipt : ConductorIdealPower.Receipt :=
  ⟨((6,0),(0,1)), [[1,0],[0,3],[0,2],[-1,1]], [[1,0,0,0],[0,1,-1,0]]⟩

-- Smoke case for the affine arithmetic only: p=3, A=(2,ω−1),
-- and r=1, with the exact ideal (3,ω)(2,ω)=(ω).
example : affinePacket 23 3 0 ⟨2,1,3⟩ 1 [smokeReceipt] (0,1)
    [[1,-1],[1,0]] [[0,1],[-1,1]] = some [((0,1),1)] := by decide
example : affinePacket 23 3 1 ⟨2,1,3⟩ 1 [smokeReceipt] (0,1)
    [[1,-1],[1,0]] [[0,1],[-1,1]] = none := by decide

end PrimeFieldFactorization.ConductorInputSite
