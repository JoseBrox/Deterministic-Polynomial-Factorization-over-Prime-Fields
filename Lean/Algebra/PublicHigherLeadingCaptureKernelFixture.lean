import FactorizationAlgebra.PublicHigherLeadingCapture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicHigherLeadingCapture hiding tick
open PrimeFieldFactorization Polynomial PublicFactorInputCodec

namespace PublicHigherLeadingCaptureKernelFixture

private def raw7 : List Bool := [true,false,false,false,true,false,true,true,false]
private def packed7 : List PackedCell :=
  packet [true,false,false,false]++packet [false,true,false,false]++packet [true,true,false,false]
private def ruler7 : List Bool := [true,true,true,false]

set_option maxRecDepth 8192 in
/-- The actual input is 1+2X+3X², with three distinct coefficient words.
At tick 156 the real source has reached its terminal blank and the
capture lane is still blank; at 184 the original source heads are
restored and the captured padded leading word is 3. -/
theorem capture7 :
    execute PublicHigherLeadingCapture.tick 156 (fromRaw 7 raw7) =
      (.capturing ⟨.seekEnd,⟨raw7.reverse,[]⟩,⟨packed7.reverse,[]⟩,
        ⟨[],ruler7⟩,⟨[],[true,true]⟩,⟨[],[]⟩,⟨[],[]⟩,PublicNonmonicPowerIngress.blank⟩,[]) ∧
    execute PublicHigherLeadingCapture.tick 184 (fromRaw 7 raw7) =
      (.capturing ⟨.ready,⟨raw7.reverse,[]⟩,⟨[],packed7⟩,
        ⟨[],ruler7⟩,⟨[],[true,true]⟩,⟨[],[]⟩,⟨[],[true,true,false,false]⟩,
        PublicNonmonicPowerIngress.blank⟩,[]) ∧
    represented id [true,true,false,false] = 3 := ⟨rfl,rfl,rfl⟩

set_option maxRecDepth 8192 in
/-- Previously completed raw zero and nonzero constant paths do not
enter this capture; the freshly premounted resident head stays blank. -/
theorem low_bypass7 :
    execute PublicHigherLeadingCapture.tick 68 (fromRaw 7 [false,false,false]) =
      (let r := execute PublicNonmonicLinearOutput.tick 68
        (PublicNonmonicLinearOutput.fromRaw 7 [false,false,false]);
        (State.prior r.1 ⟨[],[]⟩,r.2)) ∧
    execute PublicHigherLeadingCapture.tick 87 (fromRaw 7 [false,false,true]) =
      (let r := execute PublicNonmonicLinearOutput.tick 87
        (PublicNonmonicLinearOutput.fromRaw 7 [false,false,true]);
        (State.prior r.1 ⟨[],[]⟩,r.2)) := ⟨rfl,rfl⟩

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Independently verify the semantic input attached to the physically
observed distinct caller words. -/
theorem raw7_reference :
    readPadded (p := 7) packed7 = some (2, C 1+C 2*X+C 3*X^2) := by
  have H := readPadded_padded ([1,2,3] : List (ZMod 7)) (Or.inr ⟨by decide,by decide⟩)
  have he : PublicFactorOutputCodec.ofDense ([1,2,3] : List (ZMod 7)) = C 1+C 2*X+C 3*X^2 := by
    ext j
    change ([1,2,3] : List (ZMod 7))[j]?.getD 0 = (C 1+C 2*X+C 3*X^2 : (ZMod 7)[X]).coeff j
    rw [coeff_add,coeff_add,coeff_C_mul_X,coeff_C_mul_X_pow,coeff_C]
    cases j with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp
      | succ j =>
        cases j with
        | zero => simp
        | succ j => simp
  rw [he] at H
  exact H

end PublicHigherLeadingCaptureKernelFixture
