import FactorizationAlgebra.ConductorRayNormalizedLift
import ConductorRayWorkingFinishKernelFixture
import ConductorRayCrossRowKernelFixture
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace ConductorRayNormalizedLiftKernelFixture

open PrimeFieldFactorization ConductorPrimaryProduct ConductorRayComplement
open ConductorRayNormalizedLift ExactMonic CyclotomicReferenceInput Polynomial
open ConductorRayCrossRowKernelFixture (packet authentic_packet)

set_option maxHeartbeats 220000
set_option Elab.async false
set_option maxRecDepth 8192

private instance retainedMapPrime17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩
private instance retainedMapIrred : Fact (Irreducible packet.modulus) :=
  ⟨authentic_packet.irreducible⟩

private structure Data where
  t : Fin 2 → ZMod 17
  seed : ConductorRayDenominator.DenominatorSeed 17 packet.degree 2
  R : RayInput 17 packet.degree 2
  B : Hilbert 17 packet.degree 2
  selected : ConductorRayDenominator.produceProjected packet t 3 1 1 seed = some (R,B)

private def d : Data := ⟨_,_,_,_,ConductorRayWorkingFinishKernelFixture.composed_selected_ray⟩
private def o := hilbertOps packet d.t
private def ok := cycloOps packet
private def jImage : Hilbert 17 packet.degree 2 :=
  fun i => if i=1 then ok.sub ok.zero ok.one else ok.zero
private def scale : Hilbert 17 packet.degree 2 := ![![13,0],![7,0]]
private def expectedCross : Hilbert 17 packet.degree 2 := ![![2,5],![16,6]]
private def base := evalAt ok (hilbertTail packet d.t) jImage
private def Ximg : Fin (d.R.degreePred+1) → Hilbert 17 packet.degree 2 :=
  fun i => if i = ⟨1,by decide⟩ then scale else o.zero

private def oR := tailOps o d.R.tail

/-- This is synthetic normalized-model arithmetic, not CM isogeny data.
    It yields j'=-J and the same 13+7J scale as the earlier accepted ray. -/
private def target : Target (Hilbert 17 packet.degree 2) :=
  ⟨![![14,0],![16,0]], ![![14,0],![8,0]], ![![2,0],![12,0]], ![![0,0],![5,0]]⟩
private def natW : Nat → Hilbert 17 packet.degree 2 := primeConstant (h := 1) packet

private def inputs : MapInput 17 packet.degree 2 :=
  ⟨d.seed,1,1,[o.zero,o.one],[o.one],oR.one⟩

private theorem targetJ_exact : targetJ o natW target = jImage := by
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem scale_exact : declaredScale o natW target = scale := by
  unfold declaredScale
  rw [targetJ_exact]
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem actual_normalization : normalized o natW target = some (jImage,scale) := by
  apply (normalized_exact o natW target jImage scale).mpr
  refine ⟨?_,targetJ_exact.symm,scale_exact.symm⟩
  unfold normalizeFlag
  dsimp only
  rw [targetJ_exact,scale_exact]
  decide +kernel

private theorem original_cross : ConductorRayCrossRow.crossRead o d.R.tail base d.seed.image Ximg d.R.unit 3 =
    some expectedCross := ConductorRayWorkingFinishKernelFixture.literal_cross_numerator

private theorem baseGuard : actionFlag ok (hilbertTail packet d.t) jImage = true := by
  decide +kernel

private theorem mapDen_accepts : mapDenFlag o d.R.tail inputs.denominator oR.one = true := by
  decide +kernel

private noncomputable def H := hilbertModel packet authentic_packet d.t
private noncomputable abbrev G := hilbertPoly packet authentic_packet d.t

private instance retainedMapHilbertNontrivial : Nontrivial (AdjoinRoot G) := by
  let C := cycloModel packet authentic_packet
  have hm : G.Monic := tailPoly_monic C (hilbertTail packet d.t)
  have hd : G.natDegree = 2 := tailPoly_degree C (hilbertTail packet d.t)
  apply AdjoinRoot.nontrivial
  rw [degree_eq_natDegree hm.ne_zero,hd]
  decide

private noncomputable abbrev Q := tailPoly H d.R.tail
private abbrev S := AdjoinRoot Q
private noncomputable def Y : S := AdjoinRoot.root Q
private noncomputable def RM : CoeffModel (R := S) oR :=
  tailModel H (Nat.succ_pos d.R.degreePred) d.R.tail

private theorem expected_word_poly : readVector H Ximg = Polynomial.C (H.read scale) * X := by
  ext j
  rw [coeff_readVector,coeff_C_mul,coeff_X]
  have hN : d.R.degreePred + 1 = 3 := rfl
  by_cases hj : j < d.R.degreePred+1
  · rw [dite_eq_left hj]
    by_cases he : j=1
    · simp [Ximg,he]
    · have hJ : (⟨j,hj⟩ : Fin (d.R.degreePred+1)) ≠ ⟨1,by decide⟩ :=
        fun h => he (congrArg Fin.val h)
      have h0 : H.read o.zero = 0 := H.zero_spec
      simp [Ximg,hJ,he,h0]
  · have hne : j ≠ 1 := by omega
    simp [hj,hne]

private theorem computed_X_exact :
    scaledImage o d.R.tail scale inputs.numerator oR.one = Ximg := by
  apply tailModel_injective H (Nat.succ_pos d.R.degreePred) d.R.tail
    (hilbertModel_injective packet authentic_packet d.t)
  change RM.read (scaledImage o d.R.tail scale inputs.numerator oR.one) = RM.read Ximg
  have hX : RM.read Ximg = AdjoinRoot.of Q (H.read scale)*Y := by
    change (tailModel H (Nat.succ_pos d.R.degreePred) d.R.tail).read Ximg = _
    rw [tailModel_read,expected_word_poly,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
    rfl
  have hN : RM.read (evalList o d.R.tail inputs.numerator) = Y := by
    change (tailModel H (Nat.succ_pos d.R.degreePred) d.R.tail).read
      (evalList o d.R.tail [o.zero,o.one]) = Y
    have hE : (tailModel H (Nat.succ_pos d.R.degreePred) d.R.tail).read
        (evalList o d.R.tail [o.zero,o.one]) =
        (listPoly H [o.zero,o.one]).eval₂ (AdjoinRoot.of Q) Y :=
      read_evalList H (by decide : 0 < d.R.degreePred) d.R.tail [o.zero,o.one]
    rw [hE]
    have h0 : H.read o.zero = 0 := H.zero_spec
    have h1 : H.read o.one = 1 := H.one_spec
    simp [listPoly,h0,h1]

  have hC : RM.read (constantVec o (d.R.degreePred+1) scale) =
      AdjoinRoot.of Q (H.read scale) := tailModel_constant H (Nat.succ_pos d.R.degreePred) d.R.tail scale
  change RM.read (oR.mul (constantVec o (d.R.degreePred+1) scale)
    (oR.mul (evalList o d.R.tail inputs.numerator) oR.one)) = RM.read Ximg
  rw [RM.mul_spec,RM.mul_spec,hC,hN,RM.one_spec,mul_one,hX]

private theorem acceptsPriorCross {A : Type*} (o : CoeffOps A) {n : Nat}
    (f delta x u Di : Fin (n+1) → A) (base : A → A)
    (z a : A) (N D : List A) (r : Nat) (hn : 0 < n)
    (hD : mapDenFlag o f D Di = true) (hX : x = scaledImage o f z N Di)
    (hC : ConductorRayCrossRow.crossRead o f base delta x u r = some a) :
    checkedImage o f base delta z N D Di = some x := by
  have hh : (actionFlag o f delta && ConductorRayCrossRow.liftFlag o f base x &&
     ConductorRayCrossRow.commuteFlag o f base delta x) = true := by
    by_cases h : (actionFlag o f delta && ConductorRayCrossRow.liftFlag o f base x &&
      ConductorRayCrossRow.commuteFlag o f base delta x) = true
    · exact h
    · unfold ConductorRayCrossRow.crossRead at hC
      rw [ite_eq_right h] at hC
      cases hC
  obtain ⟨hh,hC⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hd,hL⟩ := Bool.and_eq_true_iff.mp hh
  exact (checkedImage_exact o f base delta z N D Di x).mpr ⟨hn,hD,hd,hL,hC,hX⟩

theorem actual_checked_image :
    checkedImage o d.R.tail base d.seed.image scale inputs.numerator inputs.denominator oR.one =
      some Ximg :=
  acceptsPriorCross o d.R.tail d.seed.image Ximg d.R.unit oR.one base scale expectedCross
    inputs.numerator inputs.denominator 3 (by decide) mapDen_accepts computed_X_exact.symm original_cross

private def out : Receipt 17 packet.degree 2 := ⟨d.R,jImage,scale,Ximg,expectedCross,d.B⟩

/-- The actual new compiler's returned word is consumed by the
    old cross evaluator on the very earlier denominator-selected ray. -/
theorem actual_same_ray :
    ConductorRayNormalizedLift.run packet d.t 3 target inputs = some out := by
  apply (ConductorRayNormalizedLift.run_exact packet d.t 3 target inputs out).mpr
  refine ⟨(jImage,scale),(d.R,d.B),actual_normalization,d.selected,?_⟩
  apply (prepare_exact packet d.t 3 inputs jImage scale d.R d.B out).mpr
  exact ⟨baseGuard,rfl,Ximg,expectedCross,actual_checked_image,original_cross,rfl⟩

theorem actual_nonunit_denominator_rejected :
    checkedImage o d.R.tail base d.seed.image scale inputs.numerator [] oR.one = none := by
  have hf : mapDenFlag o d.R.tail [] oR.one = false := by decide +kernel
  unfold checkedImage
  dsimp only
  rw [hf]
  rfl

#check actual_normalization
#check actual_checked_image
#check actual_same_ray
#check actual_nonunit_denominator_rejected

end ConductorRayNormalizedLiftKernelFixture
