import FactorizationAlgebra.PublicFactorInputCodec
import PublicFactorOutputCodecKernelFixture

open PrimeFieldFactorization Polynomial PublicFactorInputCodec
open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape

namespace PublicFactorInputCodecKernelFixture

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def squareRaw : List Bool :=
  [false,false,false, false,false,false, true,true,false]

private def paddedSquare : List PackedCell :=
  [.data false,.data false,.data false,.data false,.sep,
   .data false,.data false,.data false,.data false,.sep,
   .data true,.data true,.data false,.data false,.sep]

private def ruler7 : List Bool := [true,true,true,false]

private def f : (ZMod 7)[X] := C 3 * X^2

private theorem fDegree : f.natDegree = 2 := by
  simp [f, natDegree_C_mul (by decide : (3:ZMod 7) ≠ 0)]

private theorem square_encode : encodeRaw f = squareRaw := by
  have hd : PublicFactorOutputCodec.dense f = [0,0,3] := by
    apply List.ext_getElem
    · simp [PublicFactorOutputCodec.dense, fDegree]
    · intro i hi hj
      have hw : (PublicFactorOutputCodec.dense f)[i] = f.coeff i :=
        List.getElem_ofFn (f := fun j : Fin (f.natDegree+1) => f.coeff j) (i := i)
          (by simpa only [PublicFactorOutputCodec.dense] using hi)
      rw [hw]
      change i < 3 at hj
      have hn : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hn with rfl | rfl | rfl <;> simp [f, coeff_C_mul, coeff_X_pow]
  rw [encodeRaw,hd]
  decide

set_option maxRecDepth 8192 in
/-- This is the actual physical run of the existing framer from nine
raw bits and the mounted modulus ruler to the exact rewound cells. -/
theorem square_frames_in_47 :
    execute rawFramerTick 47 (rawFramerInput squareRaw ruler7) =
      (⟨.ready,⟨squareRaw.reverse,[]⟩,⟨[],ruler7⟩,⟨[],paddedSquare⟩⟩,[]) := rfl

/-- The parser receives the actual output of those same transitions. -/
theorem square_input_read :
    frameRaw 7 squareRaw = (⟨.ready,⟨squareRaw.reverse,[]⟩,⟨[],ruler7⟩,⟨[],paddedSquare⟩⟩,[]) ∧
      readRaw (p := 7) squareRaw = some (2,f) := by
  refine ⟨square_frames_in_47,?_⟩
  simpa only [square_encode,fDegree] using readRaw_encode f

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

/-- The already checked outgoing record theorem now consumes precisely
the same input after the actual framer plus reference readout. -/
theorem square_launch_record :
    ∃ o, launchRaw (PublicDispatcher.solveMonic splitter 1 (by decide) prep) squareRaw = some (2,o) ∧
      PublicFactorOutputCodec.parse (p := 7) (PublicFactorOutputCodec.emitPublic o) =
        some (some (3,[(X,2)])) := by
  have hl := launchRaw_encode (PublicDispatcher.solveMonic splitter 1 (by decide) prep) f
  rw [square_encode,fDegree] at hl
  refine ⟨_,hl,?_⟩
  have h := PublicFactorOutputCodecKernelFixture.square_public_roundtrip
  exact (congrArg (PublicFactorOutputCodec.parse (p := 7)) h.1).trans h.2

/-- Canonical zero and a constant are accepted. Empty, partial, above
the scalar range, and extra high zero packets are distinct failures. -/
theorem input_boundary_cases :
    readRaw (p := 7) [false,false,false] = some (0,0) ∧
    readRaw (p := 7) [false,false,true] = some (0,C (4 : ZMod 7)) ∧
    readRaw (p := 7) [] = none ∧
    readRaw (p := 7) [false,true] = none ∧
    readRaw (p := 7) [true,true,true] = none ∧
    readRaw (p := 7) [true,false,false,false,false,false] = none := by
  have h0 : encodeRaw (0 : (ZMod 7)[X]) = [false,false,false] := by
    have hd : PublicFactorOutputCodec.dense (0 : (ZMod 7)[X]) = [0] := by
      simp [PublicFactorOutputCodec.dense, List.ofFn_succ]
    rw [encodeRaw,hd]
    decide
  have h4 : encodeRaw (C (4 : ZMod 7)) = [false,false,true] := by
    have hd : PublicFactorOutputCodec.dense (C (4 : ZMod 7)) = [4] := by
      simp [PublicFactorOutputCodec.dense, List.ofFn_succ]
    rw [encodeRaw,hd]
    decide
  exact ⟨by simpa only [h0,natDegree_zero] using readRaw_encode (0 : (ZMod 7)[X]),
    by simpa only [h4,natDegree_C] using readRaw_encode (C (4 : ZMod 7)), rfl, rfl, rfl, rfl⟩

end

end PublicFactorInputCodecKernelFixture
