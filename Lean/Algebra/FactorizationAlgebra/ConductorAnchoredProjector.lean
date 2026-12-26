import FactorizationAlgebra.ConductorClassProjector
import FactorizationAlgebra.ConductorHilbertCaller
import FactorizationAlgebra.RetainedExecutableWorkingField

namespace PrimeFieldFactorization.ConductorAnchoredProjector

open Polynomial ExactMonic CyclotomicReferenceInput ConductorPrimaryFinish
open ConductorInputSite ConductorClassEquiv ConductorCMOrder
open ConductorPrincipalWords ConductorAdmissibleClass
open RiemannRoch RiemannRoch.ExecutableWorking
open scoped NumberField BigOperators

section Field
variable {p r : Nat} [Fact p.Prime]

def originalCoefficients (P : Packet p) : Fin (P.degree+1) → ZMod p :=
  fun i => monicRead P.tail i.val

theorem originalPolynomial (P : Packet p) :
    denseCertificatePolynomial (originalCoefficients P) = P.modulus := by
  ext n
  rw [denseCertificatePolynomial_coeff,monicPoly_coeff]
  by_cases hn : n < P.degree+1
  · simp [denseCertificateRead,hn,originalCoefficients]
  · have hd : P.degree ≤ n := by omega
    have hh : n≠P.degree := by omega
    simp [denseCertificateRead,hn,monicRead,hh,NativeFrobenius.read,not_lt.mpr hd]

/-- Give the original literal modulus to the existing executable
working-field dictionary; no second cyclotomic factor is chosen. -/
def working (P : Packet p) (H : Authentic r P) : Modulus p P.degree where
  packet := originalCoefficients P
  monic := (originalPolynomial P).symm ▸ monicPoly_monic P.tail
  degree := (originalPolynomial P).symm ▸ monicPoly_degree P.tail
  positive := H.positive
  irreducible := (originalPolynomial P).symm ▸ H.irreducible

abbrev K (P : Packet p) (H : Authentic r P) := E (working P H)

private noncomputable def adjoinCongr {x y : (ZMod p)[X]} (h : x=y) : AdjoinRoot x ≃+* AdjoinRoot y :=
  h ▸ RingEquiv.refl _

private theorem adjoinCongr_mk {x y : (ZMod p)[X]} (h : x=y) (w : (ZMod p)[X]) :
    adjoinCongr h (AdjoinRoot.mk x w) = AdjoinRoot.mk y w := by cases h; rfl

noncomputable def originalRead (P : Packet p) (H : Authentic r P) :
    K P H ≃+* AdjoinRoot P.modulus :=
  (viewRingEquiv (working P H)).trans (adjoinCongr (originalPolynomial P))

theorem originalRead_word (P : Packet p) (H : Authentic r P) (w : K P H) :
    originalRead P H w = P.value w.word := by
  change adjoinCongr (originalPolynomial P)
    (AdjoinRoot.mk (denseCertificatePolynomial (originalCoefficients P)) (poly P.degree (NativeFrobenius.read w.word))) = _
  rw [adjoinCongr_mk]
  rfl

def mark (P : Packet p) (H : Authentic r P) : K P H := ⟨P.mark⟩

theorem originalRead_mark (P : Packet p) (H : Authentic r P) :
    originalRead P H (mark P H) = AdjoinRoot.root P.modulus := by
  rw [originalRead_word]
  exact H.root_word

theorem mark_primitive (P : Packet p) (H : Authentic r P) : IsPrimitiveRoot (mark P H) r := by
  constructor
  · apply (originalRead P H).injective
    rw [map_pow,map_one,originalRead_word]
    exact H.primitive.pow_eq_one
  · intro l hl
    apply H.primitive.dvd_of_pow_eq_one
    have he := congrArg (originalRead P H) hl
    simpa only [map_pow,map_one,originalRead_word,mark] using he

theorem size_field (P : Packet p) (H : Authentic r P) :
    Fintype.card (K P H) = p^P.degree :=
  ExecutableWorking.card_eq

end Field

section Caller
variable {p r : Nat} [Fact p.Prime] {P : Packet p} (H : Authentic r P)

/-- Prime-field Hilbert coefficients and literal images of J in the
original field words. Site tags do not establish global CM provenance. -/
structure Input (P : Packet p) where
  a : Nat
  u : Nat
  h : Nat
  tail : Fin (h+1) → ZMod p
  action : ConductorClassCharacter.Ix a → Fin (h+1) → Word P

def hilbertTail (D : Input P) : ConductorClassProjector.Word (K P H) D.h :=
  fun i => ExecutableWorking.const (D.tail i)

def actionWords (D : Input P) (b : ConductorClassCharacter.Ix D.a) : ConductorClassProjector.Word (K P H) D.h :=
  fun i => ⟨D.action b i⟩

def weights (D : Input P) (w : ConductorClassCharacter.Word D.a r) (b : ConductorClassCharacter.Ix D.a) : K P H :=
  (mark P H)^(w.get b).val

def originalJ (D : Input P) : ConductorClassProjector.Word (K P H) D.h :=
  fun j => if j.val=1 then 1 else 0

def relativeFlag (D : Input P) (b : ConductorClassCharacter.Ix D.a) : Bool :=
  (ConductorClassProjector.ops (hilbertTail H D)).eq (actionWords H D b)
    (ConductorClassProjector.wordPow (hilbertTail H D) (originalJ H D) (p^P.degree))

theorem relativeFlag_exact (D : Input P) (b : ConductorClassCharacter.Ix D.a) :
    relativeFlag H D b = true ↔ ConductorClassProjector.read (hilbertTail H D) (actionWords H D b) =
      (ConductorClassProjector.read (hilbertTail H D) (originalJ H D))^(p^P.degree) := by
  rw [← ConductorClassProjector.read_wordPow]
  exact (ConductorClassProjector.model (hilbertTail H D)).eq_spec _ _

theorem read_originalJ (D : Input P) (hh : 0 < D.h) :
    ConductorClassProjector.read (hilbertTail H D) (originalJ H D) = AdjoinRoot.root (ConductorClassProjector.modulus (hilbertTail H D)) := by
  rw [ConductorClassProjector.read_poly,← AdjoinRoot.mk_X]
  congr 1
  ext n
  rw [coeff_readVector,coeff_X]
  by_cases hn : n < D.h+1
  · simp [hn,originalJ,baseModel]
  · have hn' : n ≠ 1 := by omega
    simp [hn,hn']

structure Output (P : Packet p) (H : Authentic r P) (D : Input P) where
  selected : ConductorClassCharacter.Ix D.a
  relative : ConductorClassCharacter.Ix D.a
  character : ConductorClassCharacter.Word D.a r
  monomial : Nat
  eigenword : ConductorClassProjector.Word (K P H) D.h
  scalar : Word P
  generator : Word P

/-- Arithmetic Frobenius convention: obtain the actual power C^e
in the checked CM table. A relative action word not equal to J^(p^e)
is rejected before the full-class projector is tried. -/
def atSite (D : Input P) : Option (Output P H D) := do
  if P.branch = .higher ∧ 0 < D.h then
    let (c,w) ← ConductorClassCharacter.fromSite D.a p D.u r
    let j ← powerIndex D.a c.val P.degree
    if hj : j < ConductorClassCharacter.count D.a then
      let g : ConductorClassCharacter.Ix D.a := ⟨j,hj⟩
      if relativeFlag H D g then
        let (n,v,b) ← ConductorClassProjector.solve (hilbertTail H D) (List.finRange (ConductorClassCharacter.count D.a))
          (weights H D w) (actionWords H D) r
        let out ← finish r P false b.word
        pure ⟨c,g,w,n,v,b.word,out⟩
      else none
    else none
  else none

/-- Reuse the actual first bounded shared prime and least oriented
site; a payload tagged for another site is never passed to this route. -/
def run (bound : Nat) (D : Input P) : Option (Output P H D) := do
  let s ← ConductorHilbertCaller.sharedSite p bound
  if D.a = s.a ∧ D.u = s.u then atSite H D else none

theorem run_exact (bound : Nat) (D : Input P) (O : Output P H D) :
    run H bound D = some O ↔
      ConductorHilbertCaller.sharedSite p bound = some ⟨D.a,D.u⟩ ∧ atSite H D = some O := by
  unfold run
  constructor
  · intro hw
    obtain ⟨⟨a,u⟩,hs,hh⟩ := Option.bind_eq_some_iff.mp hw
    split at hh
    · rename_i h
      obtain ⟨ha,hu⟩ := h
      dsimp only at ha hu
      subst a
      subst u
      exact ⟨hs,hh⟩
    · cases hh
  · rintro ⟨hs,hw⟩
    simp [hs,hw]

theorem atSite_exact (D : Input P) (O : Output P H D) :
    atSite H D = some O ↔ P.branch = .higher ∧ 0 < D.h ∧
      ConductorClassCharacter.fromSite D.a p D.u r = some (O.selected,O.character) ∧
      powerIndex D.a O.selected.val P.degree = some O.relative.val ∧
      relativeFlag H D O.relative = true ∧
      ∃ (b : K P H),
        ConductorClassProjector.solve (hilbertTail H D) (List.finRange (ConductorClassCharacter.count D.a))
          (weights H D O.character) (actionWords H D) r = some (O.monomial,O.eigenword,b) ∧
        b.word = O.scalar ∧ finish r P false O.scalar = some O.generator := by
  unfold atSite
  constructor
  · intro hw
    split at hw
    · rename_i hh
      obtain ⟨⟨c,w⟩,hc,hw⟩ := Option.bind_eq_some_iff.mp hw
      obtain ⟨j,hj,hw⟩ := Option.bind_eq_some_iff.mp hw
      split at hw
      · rename_i hb
        dsimp only at hw
        split at hw
        · rename_i hF
          obtain ⟨⟨n,v,b⟩,hs,hw⟩ := Option.bind_eq_some_iff.mp hw
          obtain ⟨out,hout,hw⟩ := Option.bind_eq_some_iff.mp hw
          have he : (⟨c,⟨j,hb⟩,w,n,v,b.word,out⟩ : Output P H D) = O := Option.some.inj hw
          subst O
          exact ⟨hh.1,hh.2,hc,hj,hF,b,hs,rfl,hout⟩
        · cases hw
      · cases hw
    · cases hw
  · rintro ⟨hb,hh,hc,hG,hF,b,hs,hB,hout⟩
    have he : O.relative.val < ConductorClassCharacter.count D.a := O.relative.isLt
    cases O
    simp [hb,hh,hc,hG,hF,hs,he,hB,hout]

theorem atSite_anchor (D : Input P) (O : Output P H D)
    (hs : atSite H D = some O) :
    (P.value O.generator)^(r^(P.height-1)) = AdjoinRoot.root P.modulus ∧
    orderOf (P.value O.generator) = r^P.height := by
  obtain ⟨_,_,_,_,_,b,_,_,hout⟩ := (atSite_exact H D O).mp hs
  obtain ⟨ha,ho⟩ := finish_sound P H false O.scalar O.generator hout
  exact ⟨ha.trans H.root_word,ho⟩

end Caller

end PrimeFieldFactorization.ConductorAnchoredProjector

namespace PrimeFieldFactorization.ConductorAnchoredProjector
open Polynomial ExactMonic CyclotomicReferenceInput ConductorPrimaryFinish
open ConductorInputSite ConductorClassEquiv ConductorCMOrder
open ConductorPrincipalWords ConductorAdmissibleClass
open RiemannRoch RiemannRoch.ExecutableWorking
open scoped NumberField BigOperators

section Geometry
variable {p r : Nat} [Fact p.Prime] {P : Packet p} (H : Authentic r P) (D : Input P)
variable {L : Type*} [Field L] [DecidableEq L]
variable (i : K P H →+* L) (roots : ConductorClassCharacter.Ix D.a → L)

/-- Relative action check using the literal authenticated class
multiplication indices. It does not construct the CM permutations. -/
def actionFlag : Bool :=
  let gs := List.finRange (ConductorClassCharacter.count D.a)
  let T := ConductorClassCharacter.table D.a
  gs.all fun b => gs.all fun g =>
    match (T.get g).get b with
    | none => false
    | some j => decide (ConductorClassProjector.evalWord i (actionWords H D b) (roots g) = roots j)

theorem actionFlag_exact :
    actionFlag H D i roots = true ↔
      ∀ b g : ConductorClassCharacter.Ix D.a,
      ∃ j, ((ConductorClassCharacter.table D.a).get g).get b = some j ∧
        ConductorClassProjector.evalWord i (actionWords H D b) (roots g) = roots j := by
  simp only [actionFlag,List.all_eq_true,List.mem_finRange,true_implies]
  constructor
  · intro h b g
    specialize h b g
    cases hj : ((ConductorClassCharacter.table D.a).get g).get b with
    | none => simp [hj] at h
    | some j => exact ⟨j,rfl,by simpa [hj] using h⟩
  · intro h b g
    obtain ⟨j,hj,hE⟩ := h b g
    simp [hj,hE]

/-- Supply separately the geometrically authenticated labels and action,
whose algebraic checks are exact here. No singular-moduli or reciprocity
generation is implicit in this structure. -/
structure Supplied : Prop where
  size : ConductorClassCharacter.count D.a = D.h+1
  injective : Function.Injective roots
  roots_pass : ConductorClassProjector.rootFlag i (hilbertTail H D)
    (List.finRange (ConductorClassCharacter.count D.a)) roots = true
  action_pass : actionFlag H D i roots = true

private theorem projector_reindex {U V F : Type*} [Field F] [DecidableEq F] {h : Nat}
    (e : U ≃ V) (l : List U) (t : ConductorClassProjector.Word F h)
    (w : U → F) (A : U → ConductorClassProjector.Word F h) (r : Nat) :
    ConductorClassProjector.solve t (l.map e) (fun b => w (e.symm b)) (fun b => A (e.symm b)) r =
      ConductorClassProjector.solve t l w A r := by
  have he (n : Nat) :
      ConductorClassProjector.project t (l.map e) (fun b => w (e.symm b)) (fun b => A (e.symm b)) n =
        ConductorClassProjector.project t l w A n := by
    simp [ConductorClassProjector.project,List.map_map,Function.comp_def]
  have hh : ConductorClassProjector.attempt t (l.map e) (fun b => w (e.symm b))
      (fun b => A (e.symm b)) r = ConductorClassProjector.attempt t l w A r := by
    funext n
    simp [ConductorClassProjector.attempt,he]
  simp only [ConductorClassProjector.solve,hh]

variable [Fact D.a.Prime] (ha : 3 < D.a)

noncomputable def classes :
    ConductorClassCharacter.Ix D.a ≃ ClassGroup (𝓞 (RawCM D.a)) :=
  Equiv.ofBijective (classAt ha) (classAt_bijective ha)

noncomputable def lifts :=
  (List.finRange (ConductorClassCharacter.count D.a)).map (classes D ha)

noncomputable def rootsOnClasses (x : ClassGroup (𝓞 (RawCM D.a))) : L :=
  roots ((classes D ha).symm x)

noncomputable def actionOnClasses (x : ClassGroup (𝓞 (RawCM D.a))) :
    ConductorClassProjector.Word (K P H) D.h :=
  actionWords H D ((classes D ha).symm x)

theorem lifted_checks (S : Supplied H D i roots) :
    ConductorClassProjector.Labels i (hilbertTail H D) (lifts D ha) (rootsOnClasses D roots ha) ∧
    ConductorClassProjector.permutationFlag i (lifts D ha) (rootsOnClasses D roots ha)
      (actionOnClasses H D ha) = true := by
  have he (x : ConductorClassCharacter.Ix D.a) :
      classes D ha x = classAt ha x := rfl
  have hi (x : ClassGroup (𝓞 (RawCM D.a))) :
      x ∈ lifts D ha :=
    List.mem_map.mpr ⟨(classes D ha).symm x,List.mem_finRange _,(classes D ha).apply_symm_apply x⟩
  have hroot := (ConductorClassProjector.rootFlag_iff i _ _ _).mp S.roots_pass
  refine ⟨⟨hi,?_,?_,S.injective.comp (classes D ha).symm.injective,?_⟩,?_⟩
  · exact List.Nodup.map (classes D ha).injective (List.nodup_finRange _)
  · simpa [lifts] using S.size
  · apply (ConductorClassProjector.rootFlag_iff i _ _ _).mpr
    intro g _
    exact hroot ((classes D ha).symm g) (List.mem_finRange _)
  · apply (ConductorClassProjector.permutationFlag_iff i _ _ _).mpr
    intro b _ g _
    let j := (classes D ha).symm b
    let k := (classes D ha).symm g
    obtain ⟨v,hv,hC⟩ := ConductorClassCharacter.table_sound ha k j
    obtain ⟨v',hv',hE⟩ := (actionFlag_exact H D i roots).mp S.action_pass j k
    have hh : v'=v := Option.some.inj (hv'.symm.trans hv)
    subst v'
    have hV : (classes D ha).symm (g*b) = v := by
      apply (classes D ha).injective
      rw [(classes D ha).apply_symm_apply,he,hC]
      change g*b = (classes D ha ((classes D ha).symm g))*(classes D ha ((classes D ha).symm b))
      rw [(classes D ha).apply_symm_apply,(classes D ha).apply_symm_apply]
    change ConductorClassProjector.evalWord i (actionWords H D j) (roots k) =
        roots ((classes D ha).symm (g*b))
    rw [hV]
    exact hE

theorem solve_on_classes (w : ConductorClassCharacter.Word D.a r)
    (chi : Additive (ClassGroup (𝓞 (RawCM D.a))) →+ ZMod r)
    (hw : ∀ b, w.get b = chi (Additive.ofMul (classAt ha b))) :
    ConductorClassProjector.solve (hilbertTail H D) (List.finRange (ConductorClassCharacter.count D.a))
        (weights H D w) (actionWords H D) r =
      ConductorClassProjector.solve (hilbertTail H D) (lifts D ha)
        (ConductorClassProjector.characterValues (mark P H) chi) (actionOnClasses H D ha) r := by
  have hm (x : ClassGroup (𝓞 (RawCM D.a))) :
      weights H D w ((classes D ha).symm x) =
        ConductorClassProjector.characterValues (mark P H) chi x := by
    unfold weights ConductorClassProjector.characterValues
    rw [hw]
    have he : classAt ha ((classes D ha).symm x) = x := (classes D ha).apply_symm_apply x
    rw [he]
  have hev : (fun x => weights H D w ((classes D ha).symm x)) =
      ConductorClassProjector.characterValues (mark P H) chi := funext hm
  rw [← hev]
  exact (projector_reindex (classes D ha) _ _ _ _ r).symm

private theorem char_pow {G : Type*} [Group G] {lam : G → K P H}
    (C : ConductorClassProjector.Character r lam) (x : G) (n : Nat) :
    lam (x^n) = (lam x)^n := by
  induction n with
  | zero => simp [C.one]
  | succ n ih => rw [pow_succ,C.mul,ih,pow_succ]

omit [DecidableEq L] [Fact (Nat.Prime D.a)] in
private theorem evalWord_frob (w : ConductorClassProjector.Word (K P H) D.h) (z : L) :
    (ConductorClassProjector.evalWord i w z)^(p^P.degree) =
      ConductorClassProjector.evalWord i w (z^(p^P.degree)) := by
  let _ : CharP L p := charP_of_injective_ringHom (f := i) i.injective p
  let F : L →+* L := iterateFrobenius L p P.degree
  change F (ConductorClassProjector.evalWord i w z) = _
  rw [ConductorClassProjector.evalWord,ConductorClassProjector.evalWord,map_list_sum,List.map_map]
  congr 1
  apply List.map_congr_left
  intro n _
  simp only [Function.comp_apply,F,map_mul,map_pow,iterateFrobenius_def]
  rw [← map_pow,← size_field P H,FiniteField.pow_card]

include H in
omit [Fact p.Prime] in
private theorem q_minus_one_divides :
    r * ((p^P.degree-1)/r) = p^P.degree-1 := by
  apply Nat.mul_div_cancel'
  rw [← H.factorization]
  have hb : P.height-1+1=P.height := by have := H.height_pos; omega
  refine ⟨r^(P.height-1)*P.cofactor,?_⟩
  conv_lhs => rw [← hb,pow_succ]
  ac_rfl

include ha

/-- The arithmetic Frobenius identity is used at the same selected
class power and the same original J. It turns the literal computed
scalar, without a new supplied candidate, into the existing marked
primary-finishing witness. -/
theorem projector_scalar_witness [Fact r.Prime] (S : Supplied H D i roots)
    (hh : 0 < D.h) (c j : ConductorClassCharacter.Ix D.a)
    (w : ConductorClassCharacter.Word D.a r)
    (hc : ConductorClassCharacter.fromSite D.a p D.u r = some (c,w))
    (hj : powerIndex D.a c.val P.degree = some j.val)
    (hf : relativeFlag H D j = true)
    (n : Nat) (v : ConductorClassProjector.Word (K P H) D.h) (b : K P H)
    (hs : ConductorClassProjector.solve (hilbertTail H D)
      (List.finRange (ConductorClassCharacter.count D.a)) (weights H D w) (actionWords H D) r =
      some (n,v,b)) :
    ConductorClassProjector.read (hilbertTail H D) v ^ r =
      AdjoinRoot.of (ConductorClassProjector.modulus (hilbertTail H D)) b ∧
    witnessFlag r P false b.word = true := by
  classical
  have hrp : r.Prime := Fact.out
  let _ : NeZero r := ⟨hrp.ne_zero⟩
  obtain ⟨_,hsC⟩ := (ConductorClassCharacter.fromSite_exact c w).mp hc
  obtain ⟨chi,hNorm,hRead⟩ := ConductorClassCharacter.scan_sound ha c w hsC
  let lam := ConductorClassProjector.characterValues (mark P H) chi
  have hPrim := mark_primitive P H
  have hMark : mark P H ≠ 0 := by
    intro hz
    have := hPrim.pow_eq_one
    rw [hz,zero_pow hrp.ne_zero] at this
    exact zero_ne_one this
  have C : ConductorClassProjector.Character r lam :=
    ConductorClassProjector.characterValues_auth _ hMark hPrim.pow_eq_one chi
  have hnC : lam (classAt ha c) = mark P H :=
    ConductorClassProjector.characterValues_normalized hrp.one_lt _ chi _ hNorm
  obtain ⟨j',hj',hC⟩ := powerIndex_sound ha c P.degree
  have he : j'=j := Fin.ext (Option.some.inj (hj'.symm.trans hj))
  subst j'
  have hnJ : lam (classAt ha j) = (mark P H)^P.degree := by
    rw [hC,char_pow H C,hnC]
  let t := hilbertTail H D
  let rr := rootsOnClasses D roots ha
  let gg := lifts D ha
  let aa := actionOnClasses H D ha
  obtain ⟨hl,hp⟩ := lifted_checks H D i roots ha S
  have hs' : ConductorClassProjector.solve t gg lam aa r = some (n,v,b) :=
    (solve_on_classes H D ha w chi hRead).symm.trans hs
  obtain ⟨_,_,hEig,hPow,_,hU⟩ :=
    ConductorClassProjector.solve_sound i t gg rr lam aa hrp.ne_zero hl C hp n v b hs'
  refine ⟨hPow,?_⟩
  have hNormRel := (relativeFlag_exact H D j).mp hf
  let z := rr 1
  let y := ConductorClassProjector.labelPoint i t hl 1 (ConductorClassProjector.read t v)
  have heq : (classes D ha).symm (classAt ha j) = j := (classes D ha).symm_apply_apply j
  have hpJ := (ConductorClassProjector.permutationFlag_iff i gg rr aa).mp hp
    (classAt ha j) (hl.cover _) 1 (hl.cover _)
  have hRel : rr (classAt ha j) = z^(p^P.degree) := by
    rw [one_mul] at hpJ
    change ConductorClassProjector.evalWord i (actionWords H D ((classes D ha).symm (classAt ha j))) z =
      rr (classAt ha j) at hpJ
    rw [heq] at hpJ
    rw [← hpJ]
    have hF := congrArg (ConductorClassProjector.labelPoint i t hl 1) hNormRel
    rw [map_pow] at hF
    have hL : ConductorClassProjector.labelPoint i t hl 1
        (ConductorClassProjector.read t (actionWords H D j)) =
        ConductorClassProjector.evalWord i (actionWords H D j) z :=
      ConductorClassProjector.point_read i t (actionWords H D j) z _
    have hR : ConductorClassProjector.labelPoint i t hl 1
        (ConductorClassProjector.read t (originalJ H D)) = z := by
      rw [read_originalJ H D hh]
      exact AdjoinRoot.lift_root ((ConductorClassProjector.rootFlag_iff i t gg rr).mp
        hl.rootCheck 1 (hl.cover 1))
    rw [hL,hR] at hF
    exact hF
  have hy : y ≠ 0 := (hU.map (ConductorClassProjector.labelPoint i t hl 1)).ne_zero
  have hYq : y^(p^P.degree) = i ((mark P H)^P.degree)*y := by
    have hs := hEig (classAt ha j)
    have hL : ConductorClassProjector.labelPoint i t hl (classAt ha j)
        (ConductorClassProjector.read t v) =
        ConductorClassProjector.evalWord i v (rr (classAt ha j)) :=
      ConductorClassProjector.point_read i t v _ _
    have hR : y = ConductorClassProjector.evalWord i v z :=
      ConductorClassProjector.point_read i t v _ _
    rw [hL,hRel,← evalWord_frob H D i v z,← hR,hnJ] at hs
    exact hs
  have hYsmall : y^(p^P.degree-1) = i ((mark P H)^P.degree) := by
    apply mul_right_cancel₀ hy
    have hp : 0 < p^P.degree := Nat.pow_pos (Fact.out : p.Prime).pos
    rw [← pow_succ,Nat.sub_add_cancel hp,hYq]
  have hYr : y^r = i b := by
    have hh := congrArg (ConductorClassProjector.labelPoint i t hl 1) hPow
    rw [map_pow] at hh
    exact hh.trans (AdjoinRoot.lift_of (x := b)
      ((ConductorClassProjector.rootFlag_iff i t gg rr).mp hl.rootCheck 1 (hl.cover 1)))
  have hB : b^((p^P.degree-1)/r)=(mark P H)^P.degree := by
    apply i.injective
    rw [map_pow,← hYr,← pow_mul,q_minus_one_divides H,hYsmall]
  apply (witnessFlag_iff P H false b.word).mpr
  have hOut := congrArg (originalRead P H) hB
  simpa only [map_pow,originalRead_word,mark,signDegree,ite_false,Bool.false_eq_true] using hOut

/-- The higher maximal-order caller is total on the exact supplied
geometric interface and same relative-Frobenius word check. No
completion of the earlier short r-term moment is assumed. -/
theorem atSite_complete [Fact r.Prime] (S : Supplied H D i roots)
    (hHigher : P.branch = .higher) (hh : 0 < D.h) (hu : rootFlag D.a p D.u = true)
    (hroute : chooseRoute D.a p D.u r = some .maximalOrder)
    (hrel : ∀ c w j, ConductorClassCharacter.fromSite D.a p D.u r = some (c,w) →
      powerIndex D.a c.val P.degree = some j.val → relativeFlag H D j = true) :
    ∃ O, atSite H D = some O := by
  classical
  have hrp : r.Prime := Fact.out
  let _ : NeZero r := ⟨hrp.ne_zero⟩
  obtain ⟨c,w,hcw⟩ := (ConductorClassCharacter.fromSite_iff_maximal ha hu).mpr hroute
  obtain ⟨j,hj,_⟩ := powerIndex_sound ha c P.degree
  have hf := hrel c w j hcw hj
  obtain ⟨_,hscan⟩ := (ConductorClassCharacter.fromSite_exact c w).mp hcw
  obtain ⟨chi,_,hRead⟩ := ConductorClassCharacter.scan_sound ha c w hscan
  have hζ := mark_primitive P H
  have h0 : mark P H ≠ 0 := by
    intro hz
    have hh := hζ.pow_eq_one
    rw [hz,zero_pow hrp.ne_zero] at hh
    exact zero_ne_one hh
  have hC := ConductorClassProjector.characterValues_auth (mark P H) h0 hζ.pow_eq_one chi
  obtain ⟨hl,hp⟩ := lifted_checks H D i roots ha S
  obtain ⟨n,v,b,hs⟩ := ConductorClassProjector.solve_complete i (hilbertTail H D) (lifts D ha)
    (rootsOnClasses D roots ha) (ConductorClassProjector.characterValues (mark P H) chi)
    (actionOnClasses H D ha) hl hC hp
  have hs' := (solve_on_classes H D ha w chi hRead).trans hs
  have hB := (projector_scalar_witness H D i roots ha S hh c j w hcw hj hf n v b hs').2
  let out := normalizedWord r P false b.word
  have hout : finish r P false b.word = some out := (finish_exact P H false _ _).mpr ⟨hB,rfl⟩
  refine ⟨⟨c,j,w,n,v,b.word,out⟩,(atSite_exact H D _).mpr ?_⟩
  exact ⟨hHigher,hh,hcw,hj,hf,b,hs',rfl,hout⟩

theorem atSite_computed_scalar [Fact r.Prime] (S : Supplied H D i roots)
    (O : Output P H D) (hs : atSite H D = some O) :
    ConductorClassProjector.read (hilbertTail H D) O.eigenword ^ r =
        AdjoinRoot.of (ConductorClassProjector.modulus (hilbertTail H D)) (⟨O.scalar⟩ : K P H) ∧
      (P.value O.generator)^(r^(P.height-1))=AdjoinRoot.root P.modulus ∧
      orderOf (P.value O.generator)=r^P.height := by
  obtain ⟨_,hh,hcw,hj,hf,b,hp,hB,_⟩ := (atSite_exact H D O).mp hs
  have hSc := (projector_scalar_witness H D i roots ha S hh O.selected O.relative O.character
    hcw hj hf O.monomial O.eigenword b hp).1
  cases b
  cases hB
  exact ⟨hSc,atSite_anchor H D O hs⟩


/-- Same bounded caller, with the precise shared site kept fixed
through character acquisition, projection and final marking. -/
theorem run_complete_of_selected [Fact r.Prime] (S : Supplied H D i roots)
    (bound : Nat) (hs : ConductorHilbertCaller.sharedSite p bound = some ⟨D.a,D.u⟩)
    (hHigher : P.branch = .higher) (hh : 0 < D.h)
    (hroute : chooseRoute D.a p D.u r = some .maximalOrder)
    (hrel : ∀ c w j, ConductorClassCharacter.fromSite D.a p D.u r = some (c,w) →
      powerIndex D.a c.val P.degree = some j.val → relativeFlag H D j = true) :
    ∃ O, run H bound D = some O := by
  obtain ⟨_,_,_,_,hu,_⟩ := ConductorHilbertCaller.sharedSite_sound p bound _ hs
  obtain ⟨O,hO⟩ := atSite_complete H D i roots ha S hHigher hh hu hroute hrel
  exact ⟨O,(run_exact H bound D O).mpr ⟨hs,hO⟩⟩

/-- The selected Artin relation at the identity-labelled root suffices
for the relative word, once the supplied class action has been checked. -/
private theorem relativeFlag_of_identityAnchor (S : Supplied H D i roots)
    (hh : 0 < D.h) (j : ConductorClassCharacter.Ix D.a)
    (hAnchor : rootsOnClasses D roots ha (classAt ha j) =
      (rootsOnClasses D roots ha 1) ^ (p^P.degree)) :
    relativeFlag H D j = true := by
  classical
  let f := hilbertTail H D
  let rs := rootsOnClasses D roots ha
  let act := actionOnClasses H D ha
  let b := classAt ha j
  obtain ⟨hl,hp⟩ := lifted_checks H D i roots ha S
  have hperm := (ConductorClassProjector.permutationFlag_iff i (lifts D ha) rs act).mp hp
  have hall (g : ClassGroup (𝓞 (RawCM D.a))) : rs (g*b) = (rs g)^(p^P.degree) := by
    calc
      rs (g*b) = rs (b*g) := by rw [mul_comm g b]
      _ = ConductorClassProjector.evalWord i (act g) (rs b) :=
        (hperm g (hl.cover g) b (hl.cover b)).symm
      _ = ConductorClassProjector.evalWord i (act g) ((rs 1)^(p^P.degree)) := by
        rw [show rs b = (rs 1)^(p^P.degree) from hAnchor]
      _ = (ConductorClassProjector.evalWord i (act g) (rs 1))^(p^P.degree) :=
        (evalWord_frob H D i (act g) (rs 1)).symm
      _ = (rs g)^(p^P.degree) := by rw [hperm g (hl.cover g) 1 (hl.cover 1), one_mul]
  have heq : (classes D ha).symm (classAt ha j) = j :=
    (classes D ha).symm_apply_apply j
  have hact : act b = actionWords H D j := congrArg (actionWords H D) heq
  have hw : act b = ConductorClassProjector.wordPow f (originalJ H D) (p^P.degree) := by
    apply ConductorClassProjector.label_words_ext i f (lifts D ha) rs hl
    intro g
    let hz := (ConductorClassProjector.rootFlag_iff i f (lifts D ha) rs).mp
      hl.rootCheck g (hl.cover g)
    change ConductorClassProjector.point i f (rs g) hz
        (ConductorClassProjector.read f (act b)) =
      ConductorClassProjector.point i f (rs g) hz
        (ConductorClassProjector.read f
          (ConductorClassProjector.wordPow f (originalJ H D) (p^P.degree)))
    rw [ConductorClassProjector.point_read,
      ConductorClassProjector.read_wordPow, map_pow, read_originalJ H D hh]
    have hroot : ConductorClassProjector.point i f (rs g) hz
        (AdjoinRoot.root (ConductorClassProjector.modulus f)) = rs g :=
      AdjoinRoot.lift_root hz
    rw [hroot, hperm b (hl.cover b) g (hl.cover g)]
    exact hall g
  apply (relativeFlag_exact H D j).mpr
  rw [← hact, ← ConductorClassProjector.read_wordPow]
  exact congrArg (ConductorClassProjector.read f) hw

/-- At the actually selected maximal-order site, one anchored arithmetic
identity suffices; the checked caller still produces the literal word. -/
theorem run_complete_of_selected_anchor (S : Supplied H D i roots)
    (bound : Nat) (hs : ConductorHilbertCaller.sharedSite p bound = some ⟨D.a,D.u⟩)
    (hHigher : P.branch = .higher) (hh : 0 < D.h)
    (c j : ConductorClassCharacter.Ix D.a) (w : ConductorClassCharacter.Word D.a r)
    (hc : ConductorClassCharacter.fromSite D.a p D.u r = some (c,w))
    (hj : powerIndex D.a c.val P.degree = some j.val)
    (hAnchor : rootsOnClasses D roots ha (classAt ha j) =
      (rootsOnClasses D roots ha 1) ^ (p^P.degree)) :
    ∃ O, run H bound D = some O ∧
      (P.value O.generator)^(r^(P.height-1))=AdjoinRoot.root P.modulus ∧
      orderOf (P.value O.generator)=r^P.height := by
  let _ : Fact r.Prime := ⟨H.rPrime⟩
  obtain ⟨_,_,_,_,hu,_⟩ := ConductorHilbertCaller.sharedSite_sound p bound _ hs
  have hroute := (ConductorClassCharacter.fromSite_iff_maximal ha hu).mp ⟨c,w,hc⟩
  have rel (c' : ConductorClassCharacter.Ix D.a) (w' : ConductorClassCharacter.Word D.a r)
      (j' : ConductorClassCharacter.Ix D.a)
      (hc' : ConductorClassCharacter.fromSite D.a p D.u r = some (c',w'))
      (hj' : powerIndex D.a c'.val P.degree = some j'.val) : relativeFlag H D j' = true := by
    have hC : c' = c := congrArg Prod.fst (Option.some.inj (hc'.symm.trans hc))
    subst c'
    have hJ : j' = j := Fin.ext (Option.some.inj (hj'.symm.trans hj))
    subst j'
    exact relativeFlag_of_identityAnchor H D i roots ha S hh j hAnchor
  obtain ⟨O,e⟩ := run_complete_of_selected H D i roots ha S bound hs hHigher hh hroute rel
  exact ⟨O,e,atSite_anchor H D O ((run_exact H bound D O).mp e).2⟩

end Geometry
end PrimeFieldFactorization.ConductorAnchoredProjector
