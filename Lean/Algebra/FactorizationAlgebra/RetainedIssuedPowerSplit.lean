module

public import FactorizationAlgebra.RetainedPrimaryReachedDrive
public import FactorizationAlgebra.RetainedResidueRoot
public import FactorizationAlgebra.RetainedQuotientBranchFrame
public import FactorizationAlgebra.SplitTests
public import FactorizationAlgebra.RetainedQuotientNativeRead

/-! A failed local power test may be decoded before a norm or a phase
is available. The arithmetic uses the actual target and original
monic quotient. In particular it never reads the selected root. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedPowerSplit

open QuotientBranchResidues (power hasse ops model markX scalarWord model_scalar
  model_mark hasse_eval power_eval FibreRead)
open QuotientBranchFrame (model_eval)

variable {K : Type} [Field K] [DecidableEq K] {w v : ℕ}

local notation "φ" => denseCertificatePolynomial

/-- All reduction is in the caller's original monic quotient. -/
def residual (f : DenseMaskRow K w) (d cardK q : ℕ) (target : DenseMaskRow K v) :
    DenseMaskRow K d :=
  let O := ops f d
  let R := hasse O (scalarWord d) (markX (K := K) d) target 0
  O.mul R (O.sub (power O R ((cardK-1)/q)) O.one)

theorem residual_eval [Fintype K] (f : DenseMaskRow K w) {F : K[X]}
    (hf : φ f = F) (hm : F.Monic) (hd : 1 < F.natDegree) (cardK q : ℕ)
    (target : DenseMaskRow K v) (x : K) (hx : F.IsRoot x) :
    (φ (residual f F.natDegree cardK q target)).eval x =
      (φ target).eval x * ((φ target).eval x ^ ((cardK-1)/q) - 1) := by
  let O := ops f F.natDegree
  let M := model f hf hm hd x hx
  let R := hasse O (scalarWord F.natDegree) (markX (K := K) F.natDegree) target 0
  have hR : M.eval R = (φ target).eval x := by
    change M.eval (hasse O (scalarWord F.natDegree) (markX (K := K) F.natDegree) target 0) = _
    rw [hasse_eval O M _ _ x (model_scalar f hf hm hd x hx) (model_mark f hf hm hd x hx),
      denseMarkedHasse_exact,taylor_coeff_zero]
  rw [← model_eval f hf hm hd x hx]
  change M.eval (O.mul R (O.sub (power O R ((cardK-1)/q)) O.one)) = _
  rw [M.mul,M.sub,M.one,power_eval O M,hR]

omit [DecidableEq K] in
private theorem pad_poly {d : ℕ} (a : DenseMaskRow K d) (h : d ≤ w) :
    φ (fun i : Fin w => denseCertificateRead a i.val) = φ a := by
  ext i
  simp only [denseCertificatePolynomial_coeff]
  by_cases hi : i < w
  · rw [denseCertificateRead,dite_eq_left hi]
  · have hj : ¬ i < d := fun hn => hi (hn.trans_le h)
    simp [denseCertificateRead,hi,hj]

omit [DecidableEq K] in
private theorem degree_lt_width {f : DenseMaskRow K w} {F : K[X]}
    (hf : φ f = F) (hm : F.Monic) : F.natDegree < w := by
  by_contra! h
  have H := congrArg (fun (b : K[X]) => b.coeff F.natDegree) hf
  simp only [denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_right (not_lt.mpr h)] at H
  rw [coeff_natDegree,hm.leadingCoeff] at H
  exact zero_ne_one H

/-- Perform one gcd, and divide only on its strict proper branch. -/
def working (f : DenseMaskRow K w) (cardK q : ℕ) (target : DenseMaskRow K v) :
    Option (DenseMaskRow K w × DenseMaskRow K w) :=
  let d := denseMaskDegree f
  let A := residual f d cardK q target
  let g := denseMaskGcd f (fun i => denseCertificateRead A i.val)
  if 0 < denseMaskDegree g ∧ denseMaskDegree g < d then
    some (g,(denseMaskDiv f g).1)
  else none

theorem working_readback (f : DenseMaskRow K w) {F : K[X]} (hf : φ f = F)
    (hm : F.Monic) (cardK q : ℕ) (target : DenseMaskRow K v) :
    (working f cardK q target).map (fun r => (φ r.1,φ r.2)) =
      let A := φ (residual f F.natDegree cardK q target)
      let g := normalize (EuclideanDomain.gcd F A)
      if 0 < g.natDegree ∧ g.natDegree < F.natDegree then some (g,F /ₘ g) else none := by
  unfold working
  rw [denseMaskDegree_exact f,hf]
  let a := residual f F.natDegree cardK q target
  let g := denseMaskGcd f (fun i => denseCertificateRead a i.val)
  let G := normalize (EuclideanDomain.gcd F (φ a))
  have hg : φ g = G := by
    change φ (denseMaskGcd f (fun i => denseCertificateRead a i.val)) = G
    rw [denseMaskGcd_exact,hf,pad_poly a (degree_lt_width hf hm).le]
  have hG : G.Monic := monic_normalize
    (fun h => hm.ne_zero ((EuclideanDomain.gcd_eq_zero_iff.mp h).1))
  have hd := (denseMaskDiv_exact f g (hg.symm ▸ hG)).1
  rw [hf,hg] at hd
  change (if 0 < denseMaskDegree g ∧ denseMaskDegree g < F.natDegree then
    some (g,(denseMaskDiv f g).1) else none).map _ =
    if 0 < G.natDegree ∧ G.natDegree < F.natDegree then some (G,F /ₘ G) else none
  rw [denseMaskDegree_exact,hg]
  split <;> simp_all only [Option.map_none,Option.map_some]

section Native

variable {p : ℕ} [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
local notation "e" => algebraMap (ZMod p) K

/-- Read exactly the coefficients of both already returned bounded
factors. No second gcd or division, and no search in either field. -/
def native (reader : PrimeFieldScalarReader (K := K) p) (f : DenseMaskRow K w)
    (cardK q : ℕ) (target : DenseMaskRow K v) :
    Option (DenseMaskRow (ZMod p) w × DenseMaskRow (ZMod p) w) :=
  (working f cardK q target).map
    (fun r => (fun i => reader.read (r.1 i),fun i => reader.read (r.2 i)))

omit [DecidableEq K] [CharP K p] in
private theorem read_native_word (reader : PrimeFieldScalarReader (K := K) p)
    (r : DenseMaskRow K w) (a : (ZMod p)[X]) (ha : φ r = a.map e) :
    φ (fun i => reader.read (r i)) = a := by
  ext i
  have hh := congrArg (fun (b : K[X]) => b.coeff i) ha
  by_cases hi : i < w
  · simp only [denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_left hi,
      coeff_map] at hh
    simp [denseCertificatePolynomial_coeff,denseCertificateRead,hi,hh,reader.onNative]
  · simp only [denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_right hi,
      coeff_map] at hh
    apply (RingHom.injective e)
    simp [denseCertificatePolynomial_coeff,denseCertificateRead,hi,← hh]

variable [Fintype K]

/-- At each original mark this is the exact acceptance predicate of
the residue gcd. A zero target value is handled separately, before
the nonzero finite-field power criterion. -/
def Pass (q : ℕ) (target : DenseMaskRow K v) (x : K) : Prop :=
  (φ target).eval x = 0 ∨ ∃ z : K, z^q = (φ target).eval x

theorem residual_zero_iff (f : DenseMaskRow K w) {F : K[X]} (hf : φ f = F) (hm : F.Monic)
    (hd : 1 < F.natDegree) {q : ℕ} (hq : 0 < q) (hdiv : q ∣ Fintype.card K-1)
    (target : DenseMaskRow K v) (x : K) (hx : F.IsRoot x) :
    (φ (residual f F.natDegree (Fintype.card K) q target)).eval x = 0 ↔ Pass q target x := by
  rw [residual_eval f hf hm hd _ _ target x hx,mul_eq_zero,sub_eq_zero]
  unfold Pass
  by_cases h : (φ target).eval x = 0
  · simp [h]
  · exact or_congr_right (RetainedResidueRoot.power_gate hq hdiv _ h)

set_option maxHeartbeats 1300000 in
/-- Under a genuine passing mark, the only non-split result is that
all original marks pass. Any split consists of the very returned
monic factors in the original prime-field chart, with exact labels. -/
theorem native_exact (reader : PrimeFieldScalarReader (K := K) p)
    (f : DenseMaskRow K w) (h : (ZMod p)[X]) (hf : φ f = h.map e)
    (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hd : 1 < h.natDegree)
    {q : ℕ} (hq : 0 < q) (hdiv : q ∣ Fintype.card K-1) (target : DenseMaskRow K v)
    (hPass : ∃ t : K, (h.map e).IsRoot t ∧ Pass q target t) :
    let out := native reader f (Fintype.card K) q target
    (out = none ↔ ∀ x : K, (h.map e).IsRoot x → Pass q target x) ∧
    ∀ g c, out = some (g,c) → ProperSplit h (φ g) (φ c) ∧
      (∀ x : ZMod p, h.IsRoot x →
        ((φ g).IsRoot x ↔ Pass q target (e x)) ∧
        ((φ c).IsRoot x ↔ ¬ Pass q target (e x))) := by
  dsimp only
  let F := h.map e
  have hFm : F.Monic := hm.map e
  have hFs : F.Splits := hs.map e
  have hFp : F.Separable := hsep.map
  have hFd : 1 < F.natDegree := by rwa [natDegree_map]
  let A := φ (residual f F.natDegree (Fintype.card K) q target)
  let g := normalize (EuclideanDomain.gcd F A)
  let c := F /ₘ g
  have ha (x : K) (hx : F.IsRoot x) : A.eval x = 0 ↔ Pass q target x :=
    residual_zero_iff f hf hFm hFd hq hdiv target x hx
  obtain ⟨hg,hc,hMul,_,hLeft,hRight⟩ := split_test_monic_gcd F A hFm hFp
  change g * c = F at hMul
  obtain ⟨hAll,hNone,_⟩ := split_test_endpoints F A hFm hFs hFp
  have hPos : 0 < g.natDegree := by
    by_contra! hn
    obtain ⟨t,ht,htP⟩ := hPass
    exact ((hNone.mp (eq_one_of_monic_natDegree_zero hg (Nat.eq_zero_of_le_zero hn))) t ht)
      ((ha t ht).mpr htP)
  have hgDiv : g ∣ F := ⟨c,hMul.symm⟩
  have hStrict : g.natDegree < F.natDegree ↔ ¬ ∀ x : K, F.IsRoot x → Pass q target x := by
    rw [← not_le]
    constructor
    · intro hl hAllP
      have hh := hAll.mpr (fun x hx => (ha x hx).mpr (hAllP x hx))
      exact hl (le_of_eq (congrArg natDegree hh.symm))
    · intro hn hl
      have hh : g = F := (eq_of_monic_of_dvd_of_natDegree_le hg hFm hgDiv hl).symm
      exact hn (fun x hx => (ha x hx).mp (hAll.mp hh x hx))
  have hRead := working_readback f hf hFm (Fintype.card K) q target
  change (working f (Fintype.card K) q target).map (fun r => (φ r.1,φ r.2)) =
    (if 0 < g.natDegree ∧ g.natDegree < F.natDegree then some (g,c) else none) at hRead
  simp only [hPos,true_and] at hRead
  cases hW : working f (Fintype.card K) q target with
  | none =>
    rw [hW,Option.map_none] at hRead
    have hh : ¬ g.natDegree < F.natDegree := by
      intro hi
      rw [ite_eq_left hi] at hRead
      cases hRead
    have hEverything : ∀ x : K, F.IsRoot x → Pass q target x :=
      not_not.mp (mt hStrict.mpr hh)
    refine ⟨⟨fun _ => hEverything,fun _ => ?_⟩,?_⟩
    · rw [native,hW,Option.map_none]
    · intro g' c' hRun
      rw [native,hW,Option.map_none] at hRun
      cases hRun
  | some r =>
    rw [hW,Option.map_some] at hRead
    have hh : g.natDegree < F.natDegree := by
      by_contra hn
      rw [ite_eq_right hn] at hRead
      cases hRead
    rw [ite_eq_left hh] at hRead
    have hPair := Prod.mk.inj (Option.some.inj hRead)
    have hProper : ProperSplit F g c := properSplit_of_degree_test hFm hg hMul hPos hh
    obtain ⟨a,hNative,hgN,hcN⟩ := split_native_proper_pair_descends p h hm hs g c hProper
    have hpL := read_native_word reader r.1 a (hPair.1.trans hgN.symm)
    have hpR := read_native_word reader r.2 (h /ₘ a) (hPair.2.trans hcN.symm)
    refine ⟨?_,?_⟩
    · constructor
      · intro H
        rw [native,hW,Option.map_some] at H
        cases H
      · intro H
        exact False.elim ((hStrict.mp hh) H)
    · intro g' c' hRun
      have HR := Prod.mk.inj (Option.some.inj (by simpa only [native,hW,Option.map_some] using hRun :
        some ((fun i => reader.read (r.1 i)),(fun i => reader.read (r.2 i))) = some (g',c')))
      rw [← HR.1,← HR.2,hpL,hpR]
      refine ⟨hNative,fun x hx => ⟨?_,?_⟩⟩
      · have hxK : F.IsRoot (e x) := nativeRoot_in_originalChart p h x hx
        have hLocal := (hLeft (e x) hxK).trans (ha (e x) hxK)
        change a.eval x = 0 ↔ _
        rw [← (RingHom.injective e).eq_iff,map_zero,← eval₂_at_apply,← eval_map,hgN]
        exact hLocal
      · have hxK : F.IsRoot (e x) := nativeRoot_in_originalChart p h x hx
        have hLocal := (hRight (e x) hxK).trans (not_congr (ha (e x) hxK))
        change (h /ₘ a).eval x = 0 ↔ _
        rw [← (RingHom.injective e).eq_iff,map_zero,← eval₂_at_apply,← eval_map,hcN]
        exact hLocal

end Native

section Issued

open PrimaryReachedOwner (Tower Old Next scalar)
open FinishedFieldHandoff (Finished mapWord)
open PrimaryReachedDrive (Issued)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} [Fact (Nat.Prime p)]
variable (T : Tower K₀ p n ell)
local notation "KK" => Next T
local notation "Q" => (n+1)
variable [DecidableEq (Next T)] [Fintype (Next T)] [CharP (Next T) p] [Algebra (ZMod p) (Next T)]
variable {F : (Next T)[X]} {d u s m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)

set_option maxHeartbeats 1400000 in
/-- The guard uses exactly the emitted target. Its selected place,
the exhaustive mark list and the old geometry enter only this proof.
No successful norm or scalar root table is required. -/
theorem issued_native_exact (reader : PrimeFieldScalarReader (K := Next T) p)
    (b : Finished (Old T) Q u s)
    (hf : φ (mapWord (scalar T) b.cover) = F)
    (h : (ZMod p)[X]) (hF : F = h.map (algebraMap (ZMod p) KK))
    (hm : h.Monic) (hsp : h.Splits) (hsep : h.Separable) (hd : 1 < h.natDegree)
    (W : SplitCoverDivisor F Q) (tp : Fin m → KK) (hprod : F = ∏ j, (X-C (tp j)))
    (ht : F.IsRoot (scalar T b.selected)) (I : Issued T D hs hq b W tp) :
    let out := native reader (mapWord (scalar T) b.cover) (Fintype.card KK) Q I.target
    (out = none ↔ ∀ i, tp i ≠ scalar T b.selected →
      ∃ z : KK, z^Q = (φ I.target).eval (tp i)) ∧
    ∀ g c, out = some (g,c) → ProperSplit h (φ g) (φ c) ∧
      (∀ x : ZMod p, h.IsRoot x →
        let xK := algebraMap (ZMod p) KK x
        ((φ g).IsRoot x ↔ xK = scalar T b.selected ∨ ∃ z : KK, z^Q = (φ I.target).eval xK) ∧
        ((φ c).IsRoot x ↔ xK ≠ scalar T b.selected ∧ ¬ ∃ z : KK, z^Q = (φ I.target).eval xK)) := by
  dsimp only
  let t := scalar T b.selected
  have hall (x : KK) (hx : F.IsRoot x) : ∃ i, tp i = x := by
    rw [IsRoot.def,hprod,eval_prod] at hx
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hx
    have hi' : x = tp i := by simpa only [eval_sub,eval_X,eval_C,sub_eq_zero] using hi
    exact ⟨i,hi'.symm⟩
  have hroot (i : Fin m) : F.IsRoot (tp i) := cubicBranch_originalRoot tp hprod i
  obtain ⟨i,hi⟩ := hall t ht
  have hAuth := ReachedScalarAuth.of_issued T D hs hq b hf tp hprod i hi.symm W
    I.geom I.geometry I.off_selected I.target I.normalizedTarget
  have hSelected : Pass Q I.target t := by
    have H := ReachedScalarAuth.issued_formula T b hf I.geom I.target I.normalizedTarget
    have hj : (I.geom.map (scalar T)).eval t ≠ 0 := by
      change (I.geom.map (scalar T)).eval (scalar T b.selected) ≠ 0
      rw [eval_map_apply]
      exact (_root_.map_ne_zero (scalar T)).mpr I.geometry.offmark
    by_cases hr : b.r = 0
    · right
      refine ⟨1,?_⟩
      change (1:KK)^Q = (φ I.target).eval (scalar T b.selected)
      rw [H,eval_mul,eval_mul,eval_C,hr,pow_zero,pow_zero,eval_one,mul_one,
        div_mul_cancel₀ _ hj,one_pow]
    · left
      change (φ I.target).eval (scalar T b.selected) = 0
      rw [H,eval_mul,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,sub_self,
        zero_pow hr,mul_zero]
  have hCases (x : KK) (hx : F.IsRoot x) :
      Pass Q I.target x ↔ x = t ∨ ∃ z : KK, z^Q = (φ I.target).eval x := by
    by_cases he : x = t
    · subst x
      simp only [true_or]
      exact ⟨fun _ => trivial,fun _ => hSelected⟩
    · let _ : DecidableEq KK := Classical.decEq _
      obtain ⟨j,hj⟩ := hall x hx
      have nZ := hAuth.nonzero j
      rw [hj,roundedBranchScalar,ite_eq_right he,denseMarkedHasse_exact,taylor_coeff_zero] at nZ
      simp only [Pass,nZ,he,false_or]
  have hDiv : Q ∣ Fintype.card KK-1 :=
    (splitInfinity_primitive D).dvd_of_pow_eq_one _ (FiniteField.pow_card_sub_one_eq_one D.zeta
      ((splitInfinity_primitive D).ne_zero T.prime.ne_zero))
  have hRun := native_exact reader (mapWord (scalar T) b.cover) h (hf.trans hF) hm hsp hsep hd
    T.prime.pos hDiv I.target ⟨t,hF ▸ ht,hSelected⟩
  refine ⟨hRun.1.trans ⟨?_,?_⟩,?_⟩
  · intro H j hn
    exact ((hCases (tp j) (hroot j)).mp (H _ (hF ▸ hroot j))).resolve_left hn
  · intro H x hx
    apply (hCases x (hF.symm ▸ hx)).mpr
    by_cases he : x = t
    · exact Or.inl he
    · obtain ⟨j,hj⟩ := hall x (hF.symm ▸ hx)
      exact Or.inr (by simpa only [hj] using H j (hj ▸ he))
  · intro g c hgc
    obtain ⟨hPr,hLabels⟩ := hRun.2 g c hgc
    refine ⟨hPr,fun x hx => ?_⟩
    let xK := algebraMap (ZMod p) KK x
    have hxF : F.IsRoot xK := hF.symm ▸ nativeRoot_in_originalChart p h x hx
    obtain ⟨hL,hR⟩ := hLabels x hx
    exact ⟨hL.trans (hCases xK hxF),
      hR.trans ((not_congr (hCases xK hxF)).trans not_or)⟩

end Issued
end PrimeFieldFactorization.RiemannRoch.IssuedPowerSplit
