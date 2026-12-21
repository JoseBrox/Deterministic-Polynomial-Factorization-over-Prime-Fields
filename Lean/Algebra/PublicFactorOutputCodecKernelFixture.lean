import FactorizationAlgebra.PublicFactorOutputCodec

open PrimeFieldFactorization Polynomial PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape

namespace PublicFactorOutputCodecKernelFixture

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def splitter : NativeBerlekampCaller.BalancedSplitPort 7 Unit where
  ready := fun _ _ => False
  run := fun _ _ => none
  on_reached := by
    intro c F hc
    exact False.elim hc

private def prep : PublicDispatcher.LargePreparation 7 Unit splitter 1 where
  setup := fun _ => ()
  ready := by
    intro h hm hdeg hg
    have hl : 7 ≤ 1*(PublicDispatcher.sizeB 7 h.natDegree)^4 := by
      have hb : 2 ≤ PublicDispatcher.sizeB 7 h.natDegree := by
        unfold PublicDispatcher.sizeB
        omega
      have hh := Nat.pow_le_pow_left hb 4
      omega
    exact False.elim (Bool.noConfusion (hg.symm.trans ((PublicDispatcher.small_spec _ _ _).mpr hl)))

private def dispatch := PublicDispatcher.factor splitter 1 (by decide) prep
private def f : (ZMod 7)[X] := C 3 * X^2

private theorem dispatch_square :
    ∃ o, dispatch f = some o ∧ o.leading = 3 ∧ factorPublicRecords o = [(X,2)] := by
  have hf : f ≠ 0 := mul_ne_zero (C_ne_zero.mpr (by decide : (3:ZMod 7) ≠ 0)) (pow_ne_zero _ X_ne_zero)
  cases he : dispatch f with
  | none => exact False.elim (hf ((PublicDispatcher.factor_correct splitter 1 (by decide) prep f).1.mp he))
  | some o =>
    have he' : factorPublicComposed (PublicDispatcher.solveMonic splitter 1 (by decide) prep) f = some o := he
    obtain ⟨hu,hv,hprod⟩ := composed_records_checked _ he'
    have hv' : ValidFactorRecords ([(X,2)] : List ((ZMod 7)[X] × Nat)) := by
      refine ⟨by simp,?_⟩
      intro a ha
      rw [List.mem_singleton] at ha
      subst a
      exact ⟨monic_X, irreducible_X, by decide⟩
    have hprod' : C (3 : ZMod 7) * factorRecordProduct [(X,2)] = f := by
      simp [factorRecordProduct, f]
    obtain ⟨hlead,hperm⟩ := factorRecord_reconstruction_unique f o.leading 3
      (factorPublicRecords o) [(X,2)] hu (by decide) hv hv' hprod hprod'
    exact ⟨o,rfl,hlead,hperm.eq_singleton⟩

/-- Literal packed cells: nonzero tag, leading 3, one factor, multiplicity
2, two dense coefficients, then the three-bit scalar words 0 and 1. -/
private def squareWire : List PackedCell :=
  [.data true, .data true, .data true, .data false, .sep, .data true, .sep,
   .data false, .data true, .sep, .data false, .data true, .sep,
   .data false, .data false, .data false, .sep, .data true, .data false, .data false, .sep]

private theorem dense_X : dense (X : (ZMod 7)[X]) = [0,1] := by
  simp [dense, List.ofFn_succ, coeff_X]

/-- The actual public dispatcher output for 3X² has the literal cells
written above. Parsing returns its original factor and multiplicity. -/
theorem square_public_roundtrip :
    emitPublic (dispatch f) = squareWire ∧
      parse (p := 7) squareWire = some (some (3,[(X,2)])) := by
  obtain ⟨o,ho,hlead,hrec⟩ := dispatch_square
  have hp : payload (dispatch f) = some (3,[(X,2)]) := by simp [payload,ho,hlead,hrec]
  have hw : emitPublic (dispatch f) = squareWire := by
    rw [emitPublic, hp]
    simp only [emit, factorFrame, dense_X, List.length_cons, List.length_nil,
      List.flatMap_cons, List.flatMap_nil]
    decide
  refine ⟨hw,?_⟩
  have ht := parse_emit_composed (PublicDispatcher.solveMonic splitter 1 (by decide) prep) f
  change parse (emitPublic (dispatch f)) = some (payload (dispatch f)) at ht
  rwa [hw, hp] at ht

/-- Zero, a nonzero constant, and bad wire forms are distinguished. -/
theorem zero_constant_and_bad :
    parse (p := 7) (emitPublic (p := 7) (dispatch 0)) = some none ∧
    parse (p := 7) (emitPublic (p := 7) (dispatch (C (4 : ZMod 7)))) = some (some ((4 : ZMod 7),[])) ∧
    parse (p := 7) [.data false,.sep] = none ∧
    readScalar (p := 7) [.data true,.data true,.data true,.sep] = none := by
  have hzero := (PublicDispatcher.factor_correct splitter 1 (by decide) prep 0).1.mpr rfl
  have hc := PublicDispatcher.factor_constant splitter 1 (by decide) prep (4 : ZMod 7) (by decide)
  have hc' := parse_emit_composed (PublicDispatcher.solveMonic splitter 1 (by decide) prep) (C (4 : ZMod 7))
  change parse (emitPublic (dispatch (C (4 : ZMod 7)))) = some (payload (dispatch (C (4 : ZMod 7)))) at hc'
  refine ⟨?_,hc'.trans ?_,rfl,rfl⟩
  · rw [show dispatch 0 = none from hzero]
    rfl
  · rw [show dispatch (C (4 : ZMod 7)) = _ from hc]
    simp [payload, factorPublicRecords]

end

end PublicFactorOutputCodecKernelFixture
