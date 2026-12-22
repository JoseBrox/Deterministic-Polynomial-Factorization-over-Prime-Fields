module

public import FactorizationAlgebra.RetainedDenseRefreshPivot
public import FactorizationAlgebra.RetainedWeightedAffineColength
public import Mathlib.RingTheory.Polynomial.Basic

/-! The quotient by the same prefactor ideal is read from the matching
pivot degrees, not the native witness-kernel dimension. A finite
weighted box surjects by scalar-modulus remainder; predictable degree
identifies its kernel with the smaller box of basis coefficients. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshColength

variable {K : Type} [Field K] [DecidableEq K] {q : ℕ}
local notation "A" => K[X]
local notation "J" => Fin q

abbrev Box (K : Type) [Field K] {q : ℕ} (cap : Fin q → ℕ) :=
  ∀ i : Fin q, Polynomial.degreeLT K (cap i)

omit [DecidableEq K] in
def boxCoeffs (cap : J → ℕ) : Box K cap →ₗ[K] (J → A) where
  toFun p i := (p i).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq K] in
theorem boxCoeffs_injective (cap : J → ℕ) : Function.Injective (boxCoeffs (K := K) cap) := by
  intro x y h
  funext i
  exact Subtype.ext (congrFun h i)

omit [DecidableEq K] in
noncomputable def boxEquiv (cap : J → ℕ) : Box K cap ≃ₗ[K] ((Σ i : J, Fin (cap i)) → K) :=
  (LinearEquiv.piCongrRight fun i => degreeLTEquiv K (cap i)).trans
    (LinearEquiv.piCurry K (fun i (_ : Fin (cap i)) => K)).symm

omit [DecidableEq K] in
noncomputable instance boxFinite (cap : J → ℕ) : Module.Finite K (Box K cap) :=
  Module.Finite.of_surjective (boxEquiv (K := K) cap).symm.toLinearMap (boxEquiv cap).symm.surjective

omit [DecidableEq K] in
theorem box_finrank (cap : J → ℕ) : Module.finrank K (Box K cap) = ∑ i, cap i := by
  rw [(boxEquiv (K := K) cap).finrank_eq,Module.finrank_pi,Fintype.card_sigma]
  simp

omit [DecidableEq K] in
/-- Zero polynomials need no width even when a threshold is zero. -/
theorem mem_box_row (D : ℕ) (p : A) :
    p ∈ degreeLT K D ↔ (p ≠ 0 → p.natDegree < D) := by
  rw [mem_degreeLT]
  by_cases hp : p = 0
  · subst p
    simp
  · rw [degree_eq_natDegree hp]
    exact ⟨fun h _ => WithBot.coe_lt_coe.mp h,fun h => WithBot.coe_lt_coe.mpr (h hp)⟩

/-- Row-wise weighted degree bounds are exactly the ambient box.
Use natDegree only after separating zero rows. -/
theorem weighted_box_iff (shift : J → ℕ) (L : ℕ) (hs : ∀ i, shift i < L) (v : J → A) :
    (∀ i, v i ∈ degreeLT K (L-shift i)) ↔ ∀ j, (shiftedExtend shift v j).natDegree ≤ L-1 := by
  have H (i : J) : shiftedExtend shift v i.val = X^(shift i) * v i := by simp [shiftedExtend,i.isLt]
  constructor
  · intro hd j
    by_cases hj : j < q
    · let i : J := ⟨j,hj⟩
      change (shiftedExtend shift v i.val).natDegree ≤ L-1
      rw [H]
      by_cases hi : v i = 0
      · simp [hi]
      · rw [natDegree_X_pow_mul _ hi]
        have h := (mem_box_row _ _).mp (hd i) hi
        have h' := hs i
        omega
    · simp [shiftedExtend,hj]
  · intro hd i
    apply (mem_box_row _ _).mpr
    intro hi
    have H' := hd i.val
    rw [H,natDegree_X_pow_mul _ hi] at H'
    have h' := hs i
    omega

omit [DecidableEq K] in
private theorem extended_combo (shift : J → ℕ) (G : J → J → A) (a : J → A) (j : ℕ) :
    shiftedExtend shift (∑ i, a i • G i) j = ∑ i, a i * shiftedExtend shift (G i) j := by
  by_cases hj : j < q
  · simp only [shiftedExtend,hj,dite_true,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · simp [shiftedExtend,hj]

/-- The basis-coefficient box is exactly the part of its image in the
ambient box. This is predictable degree for the actual rightmost
pivot i in column i, not a row-degree sup estimate. -/
theorem weighted_combo_iff (shift : J → ℕ) (G : J → J → A) (hp : ∀ i, ShiftPivot shift (G i) i)
    (L : ℕ) (hc : ∀ i, shiftedPivotDegree shift (G i) i < L) (a : J → A) :
    (∀ i, (∑ j, a j • G j) i ∈ degreeLT K (L-shift i)) ↔
      ∀ i, a i ∈ degreeLT K (L-shiftedPivotDegree shift (G i) i) := by
  have hs (i : J) : shift i < L := by
    have H := hc i
    unfold shiftedPivotDegree at H
    omega
  rw [weighted_box_iff shift L hs]
  simp_rw [extended_combo]
  rw [boundedCombination_iff (fun i => shiftedPivot_rightmost shift (G i) i (hp i))
      Fin.val_injective]
  simp_rw [mem_box_row]
  refine forall_congr' fun i => imp_congr_right (fun _ => ?_)
  have H := hc i
  omega

noncomputable section

variable {B : Type} [CommRing B] [Algebra K B] [Algebra K[X] B] [IsScalarTower K K[X] B]

omit [DecidableEq K] in
def boxRead (β : Module.Basis J A B) (cap : J → ℕ) : Box K cap →ₗ[K] B :=
  (β.equivFun.symm.toLinearMap.restrictScalars K).comp (boxCoeffs cap)

omit [DecidableEq K] in
theorem boxRead_coord (β : Module.Basis J A B) (cap : J → ℕ) (x : Box K cap) :
    β.equivFun (boxRead β cap x) = boxCoeffs cap x :=
  β.equivFun.apply_symm_apply _

omit [DecidableEq K] in
theorem boxRead_injective (β : Module.Basis J A B) (cap : J → ℕ) :
    Function.Injective (boxRead β cap) := by
  intro x y he
  apply boxCoeffs_injective cap
  rw [← boxRead_coord β cap x,← boxRead_coord β cap y,he]

omit [DecidableEq K] in
def quotientBox (β : Module.Basis J A B) (E : Ideal B) (cap : J → ℕ) :
    Box K cap →ₗ[K] (B ⧸ E) :=
  (Ideal.Quotient.mkₐ K E).toLinearMap.comp (boxRead β cap)

omit [DecidableEq K] in
theorem quotientBox_surjective (β : Module.Basis J A B) (E : Ideal B) (cap : J → ℕ)
    (M : A) (hM : M.Monic) (hME : algebraMap A B M ∈ E) (hc : ∀ i, M.natDegree ≤ cap i) :
    Function.Surjective (quotientBox β E cap) := by
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  let r : Box K cap := fun i =>
    ⟨(β.equivFun x i) %ₘ M,(degreeLT_mono (hc i)) <|
      mem_degreeLT.mpr <| (degree_modByMonic_lt _ hM).trans_le degree_le_natDegree⟩
  let u := β.equivFun.symm (fun i => β.equivFun x i /ₘ M)
  have he : x = boxRead β cap r + M • u := by
    apply β.equivFun.injective
    let T := β.equivFun.toLinearMap
    change T x = T (boxRead β cap r + M • u)
    rw [LinearMap.map_add,LinearMap.map_smul]
    change β.equivFun x = β.equivFun (boxRead β cap r) + M • β.equivFun u
    rw [boxRead_coord β cap,show β.equivFun u = _ from β.equivFun.apply_symm_apply _]
    funext j
    exact (modByMonic_add_div (β.equivFun x j) M).symm
  refine ⟨r,?_⟩
  change Ideal.Quotient.mk E (boxRead β cap r) = Ideal.Quotient.mk E x
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem,he,sub_add_eq_sub_sub,sub_self,zero_sub,Algebra.smul_def]
  exact E.neg_mem (Ideal.mul_mem_right _ _ hME)

omit [DecidableEq K] in
private def idealEval (E : Ideal B) (c : Module.Basis J A ↥(E.restrictScalars A)) : (J → A) →ₗ[A] B :=
  (E.restrictScalars A).subtype.comp c.equivFun.symm.toLinearMap

omit [DecidableEq K] [Algebra K B] [IsScalarTower K K[X] B] in
private theorem idealEval_coord (β : Module.Basis J A B) (E : Ideal B)
    (c : Module.Basis J A ↥(E.restrictScalars A)) (G : J → J → A)
    (hc : ∀ i, β.equivFun (c i).val = G i) (x : J → A) :
    β.equivFun (idealEval E c x) = ∑ i, x i • G i := by
  let T := β.equivFun.toLinearMap.comp (E.restrictScalars A).subtype
  change T (c.equivFun.symm x) = _
  rw [Module.Basis.equivFun_symm_apply,
    map_sum T (fun i : J => x i • c i) Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  rw [T.map_smul]
  exact congrArg (x i • ·) (hc i)

set_option maxHeartbeats 1500000 in
/-- The issued matching-pivot columns give a finite cap-independent
quotient dimension. No nullity of an auxiliary witness matrix occurs. -/
theorem ordered_colength_box (β : Module.Basis J A B) (E : Ideal B)
    (c : Module.Basis J A ↥(E.restrictScalars A)) (G : J → J → A) (shift : J → ℕ)
    (hp : ∀ i, ShiftPivot shift (G i) i) (hC : ∀ i, β.equivFun (c i).val = G i)
    (M : A) (hM : M.Monic) (hME : algebraMap A B M ∈ E)
    (L : ℕ) (hL : ∀ i, M.natDegree+shift i < L)
    (hP : ∀ i, shiftedPivotDegree shift (G i) i < L) :
    Module.Finite K (B ⧸ E) ∧ Module.finrank K (B ⧸ E) = ∑ i, (G i i).natDegree := by
  let cap₀ (i : J) := L-shift i
  let cap₁ (i : J) := L-shiftedPivotDegree shift (G i) i
  let f := quotientBox β E cap₀
  have hf : Function.Surjective f :=
    quotientBox_surjective β E cap₀ M hM hME (fun i => by have h := hL i; dsimp [cap₀]; omega)
  let : Module.Finite K (B ⧸ E) := Module.Finite.of_surjective f hf
  let e := (idealEval E c).restrictScalars K
  let g := ((β.equivFun.toLinearMap.restrictScalars K).comp e).comp (boxCoeffs cap₁)
  have hg (x : Box K cap₁) (i : J) : g x i ∈ degreeLT K (cap₀ i) := by
    change β.equivFun (idealEval E c (boxCoeffs cap₁ x)) i ∈ _
    rw [idealEval_coord β E c G hC]
    exact (weighted_combo_iff shift G hp L hP (boxCoeffs cap₁ x)).mpr
      (fun j => (x j).property) i
  let b : Box K cap₁ →ₗ[K] Box K cap₀ :=
    LinearMap.pi fun i => ((LinearMap.proj i).comp g).codRestrict _ (fun x => hg x i)
  have hb (x : Box K cap₁) : boxRead β cap₀ (b x) = idealEval E c (boxCoeffs cap₁ x) := by
    apply β.equivFun.injective
    rw [boxRead_coord β cap₀]
    rfl
  have hbk (x : Box K cap₁) : b x ∈ f.ker := by
    change Ideal.Quotient.mk E (boxRead β cap₀ (b x)) = 0
    rw [hb,Ideal.Quotient.eq_zero_iff_mem]
    exact (c.equivFun.symm (boxCoeffs cap₁ x)).property
  let k := b.codRestrict f.ker hbk
  have hk : Function.Bijective k := by
    constructor
    · intro x y hxy
      have u := congrArg (fun z : f.ker => boxRead β cap₀ z.val) hxy
      change boxRead β cap₀ (b x) = boxRead β cap₀ (b y) at u
      rw [hb,hb] at u
      apply boxCoeffs_injective cap₁
      apply c.equivFun.symm.injective
      exact Subtype.ext u
    · intro y
      let x : B := boxRead β cap₀ y.val
      have hx : x ∈ E := by
        have qz := y.property
        change Ideal.Quotient.mk E x = 0 at qz
        exact Ideal.Quotient.eq_zero_iff_mem.mp qz
      let a := c.equivFun ⟨x,hx⟩
      have ea : idealEval E c a = x := congrArg Subtype.val (c.equivFun.symm_apply_apply _)
      have ba : ∀ i, a i ∈ degreeLT K (cap₁ i) := by
        apply (weighted_combo_iff shift G hp L hP a).mp
        intro i
        rw [← idealEval_coord β E c G hC,ea]
        change β.equivFun (boxRead β cap₀ y.val) i ∈ _
        rw [boxRead_coord β cap₀]
        exact (y.val i).property
      let a' : Box K cap₁ := fun i => ⟨a i,ba i⟩
      refine ⟨a',Subtype.ext ?_⟩
      apply boxRead_injective β cap₀
      change boxRead β cap₀ (b a') = x
      rw [hb]
      exact ea
  have ek : Module.finrank K f.ker = ∑ i, cap₁ i :=
    (LinearEquiv.ofBijective k hk).finrank_eq.symm.trans (box_finrank _)
  have hc : Module.finrank K (B ⧸ E) + (∑ i, cap₁ i) = ∑ i, cap₀ i := by
    have H := f.ker.finrank_quotient_add_finrank
    rw [(f.quotKerEquivOfSurjective hf).finrank_eq,ek,box_finrank] at H
    exact H
  have hcancel : (∑ i, (G i i).natDegree) + (∑ i, cap₁ i) = ∑ i, cap₀ i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have H := hP i
    dsimp [cap₀,cap₁,shiftedPivotDegree] at H ⊢
    omega
  exact ⟨inferInstance,Nat.add_right_cancel (hc.trans hcancel.symm)⟩

end
noncomputable section

variable {F : K[X]} {n d u s a b l r : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "Q" => (n+1)
local notation "Ix" => Fin Q
local notation "Aff" => CoverAffineIntegral F Q
local notation "Ext" => CoverFunctionField F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum Aff
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "ι" => algebraMap Aff Ext
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "φ" => denseCertificatePolynomial
local instance refreshColengthDedekind : IsDedekindDomain Aff := integralClosure.isDedekindDomain A (RatFunc K) Ext

omit [FiniteDimensional (RatFunc K) Ext] [IsGalois (RatFunc K) Ext] in
/-- The diagonal degree read is from the actual physical pivot rows,
with exactly the same ordered ideal basis supplied by the run. -/
theorem pivot_colength (shift : Ix → ℕ) (E : Ideal Aff)
    (out : DensePivotRun.State K Q u) (hp : ∀ i, ShiftPivot shift (DensePivotIdeal.bankColumn out i) i)
    (c : Module.Basis Ix A ↥(affineIdealModule E)) (hc : ∀ i, (c i).val = dec (DenseRefreshPivot.rows out i))
    (M : A) (hM : M.Monic) (hME : algebraMap A Aff M ∈ E) :
    Module.Finite K (Aff ⧸ E) ∧ Module.finrank K (Aff ⧸ E) = DenseRefreshPivot.degreeSum out := by
  let G := DensePivotIdeal.bankColumn out
  let H := Finset.univ.sup (fun i => shiftedPivotDegree shift (G i) i)
  let L := H + (SignedOuterSeed.shiftBound shift + M.natDegree) + 1
  have hL (i : Ix) : M.natDegree + shift i < L := by
    have H₀ := SignedOuterSeed.le_shiftBound shift i
    dsimp only [L]
    omega
  have hP (i : Ix) : shiftedPivotDegree shift (G i) i < L := by
    have H₀ : shiftedPivotDegree shift (G i) i ≤ H :=
      Finset.le_sup (f := fun j : Ix => shiftedPivotDegree shift (G j) j) (Finset.mem_univ i)
    dsimp only [L]; omega
  have hb (i : Ix) : (β).equivFun (c i).val = G i := by
    rw [hc i,DenseRefreshMod.read,LinearEquiv.apply_symm_apply,DenseRefreshPivot.rows_read]
  obtain ⟨HF,HD⟩ := ordered_colength_box (β) E c G shift hp hb M hM hME L hL hP
  exact ⟨HF,HD.trans (Finset.sum_congr rfl fun i _ => (DenseRefreshPivot.pivotDegree_exact out i).symm)⟩

set_option maxHeartbeats 1500000 in
/-- One actual ordered run of the already emitted returned-wrap
generators provides both the physical basis and exact pre-padding
colength. The shared modulus is that retained by the same native run. -/
theorem returned_colength (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0)
    (I : Ideal Aff) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (d₀ : ℕ) (p : ℤ) (seed : Ix → DensePivotCancel.Rows K Q r) (maxShift : ℕ)
    (packets : Ix → Ix → DenseReducedGrades.Entry K Q) (stages : ℕ)
    (hbuild : DenseReducedGrades.build hn f g D.zeta d₀ p seed maxShift = some (packets,stages))
    (hRows : DenseReducedGrades.Semantics D hs W packets)
    (num : DensePivotCancel.Rows K Q a) (den : DensePivotCancel.Rows K Q b)
    (o : DenseN4Refresh.Output Aff Ext V) (ha : dec num = o.numerator) (hb : dec den = o.denominator)
    (hbr : o.denominator ≠ 0) (hcross : ι o.numerator = ι o.denominator * (o.unit : Ext))
    (k : DenseRefreshKernel.Output K n (s+(l+DenseRefreshMod.orbitWidth b s Q)))
    (hk : DenseRefreshKernel.run hn f g D.zeta num den packets = some k) (shift : Ix → ℕ) :
    let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit)))
    ∃ (out : DensePivotRun.State K Q (DenseRefreshPivot.width k shift)) (credit : ℕ),
      DenseRefreshPivot.run k shift = .done out credit ∧ out.loaded = DenseRefreshPivot.count k ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn out j) j) ∧
      Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows out j)) = E.restrictScalars A ∧
      Module.Finite K (Aff ⧸ E) ∧ Module.finrank K (Aff ⧸ E) = DenseRefreshPivot.degreeSum out := by
  let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit)))
  obtain ⟨out,credit,hout,hl,_,hp,hspan,c,hc⟩ := DenseRefreshPivot.returned_ordered_exact
    D hs hq hn f hf g hg I W hI hW hsplit hgDiv d₀ p seed maxShift packets stages hbuild hRows
    num den o ha hb hbr hcross k hk shift
  obtain ⟨native,_,hRaw⟩ := DenseRefreshKernel.run_parts hn f g D.zeta num den packets k hk
  have hm : k.modulusWord = DenseRefreshMatrix.literalModulus f g D.zeta den :=
    congrArg DenseRefreshKernel.Output.modulusWord hRaw
  obtain ⟨hH,_⟩ := DenseRefreshMod.modulus_mem D hs hq f hf g hg den (hb.symm ▸ hbr) W hW I hI hgDiv
  have hf' : φ f ≠ 0 := hf.symm ▸ D.monic.ne_zero
  have hM : (φ k.modulusWord).Monic := by
    rw [hm,DenseRefreshMatrix.literalModulus_exact f g D.zeta den hf' hH]
    exact monic_normalize (mul_ne_zero hf' hH)
  have he : algebraMap A Aff (φ k.modulusWord) ∈ E := by
    rw [hm]
    exact DenseRefreshMatrix.returned_contains_modulus D hs hq f hf g hg I W hI hW hgDiv
      num den o ha hb hbr hcross
  exact ⟨out,credit,hout,hl,hp,hspan,pivot_colength D hs hq shift E out hp c hc _ hM he⟩

/-- Literal nonnegative padding calculation from the numerical degree
sum. Authentication against the geometric padding still checks that
the pre-padding divisor has no contribution at infinity. -/
def paddingFromDegree (q d : ℕ) : ℕ :=
  (((q : ℤ)*postNormLiftPole (d : ℤ) q) - (d : ℤ)).toNat

theorem padding_from_colength (Z : V) (hZ : 0 ≤ Z) (hfinite : ∀ j : Ix, Z (.inr j) = 0)
    (out : DensePivotRun.State K Q u)
    (hDim : Module.Finite K (Aff ⧸ effectiveAffineIdeal (roundedOrbitExponents Z)))
    (hcol : Module.finrank K (Aff ⧸ effectiveAffineIdeal (roundedOrbitExponents Z)) =
      DenseRefreshPivot.degreeSum out) :
    paddingFromDegree Q (DenseRefreshPivot.degreeSum out) = DenseN4Refresh.padding Z := by
  let : Module.Finite K (Aff ⧸ effectiveAffineIdeal (roundedOrbitExponents Z)) := hDim
  have H := effectiveAffineIdeal_colength_eq_degree (K := K) Z hZ hfinite
  rw [hcol] at H
  unfold paddingFromDegree DenseN4Refresh.padding
  rw [H]

end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshColength
