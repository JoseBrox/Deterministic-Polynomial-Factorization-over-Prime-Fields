import FactorizationAlgebra.PublicRemainderSecond

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderSecond

namespace PublicRemainderSecondKernelFixture

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def p7 : List Bool := [true,true,true,false]
private def raw7 : List Bool := [true,false,false,false,true,false,true,true,false]
private def rawX2 : List Bool := [false,false,false,false,false,false,true,false,false]
private def normalized7 : List PackedCell :=
  packet [true,false,true,false]++packet [true,true,false,false]++packet [true,false,false,false]
private def divisor7 : List PackedCell := packet [true,true,false,false]++packet [false,true,false,false]
private def result7 : List PackedCell := packet [false,false,true,false]++packet [false,false,false,false]
private def scaledG7 : List PackedCell := packet [false,true,false,false]++packet [false,true,true,false]

private def observe : State → Option (List (List PackedCell) × List (List Bool))
  | .ready r g z b w => some
      ([g.past,g.rest,z.past,z.rest,r.output.past,r.output.rest,w.target.past,w.target.rest,
        w.divisor.past,w.divisor.rest],
       [r.frame.modulus.past,r.frame.modulus.rest,b.past,b.rest,w.coefficient.past,w.coefficient.rest])
  | _ => none

private def zeroUntouched : State → Bool
  | .other (.zero _ _ _ _) ⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩ => true
  | _ => false

/-- Literally copy a replacement of different cells onto the old
lane, physically erase the auxiliary packet, and rewind the result. -/
theorem copyback7 :
    execute copyTick 8
      ⟨.write,⟨[],[.data false,.data true,.sep]⟩,⟨[],[.data true,.data false,.sep]⟩⟩ =
      (⟨.done,⟨[],[]⟩,⟨[],[.data false,.data true,.sep]⟩⟩,[]) := rfl

theorem actual7 :
    observe (execute PublicRemainderSecond.tick 6301 (fromRaw 7 raw7)).1 =
      some ([[],divisor7,[],result7,[],normalized7,[],[],[],scaledG7],
        [[],p7,[],[false,true,false,false],[],[true,true,false,false]]) := by
  decide +kernel

theorem output_poly7 :
    readCoeffsAt (p := 7) 4 2 result7=some ([4,0],[]) ∧
      ofDense ([4,0] : List (ZMod 7))=C 4 := by
  constructor
  · have H := readCoeffs_padded ([4,0] : List (ZMod 7)) []
    have E : paddedCoefficients ([4,0] : List (ZMod 7))=result7 := by decide
    have W : rawWidth 7+1=4 := by decide
    rw [W,E,show ([4,0] : List (ZMod 7)).length=2 from rfl] at H
    simpa only [List.append_nil] using H
  · ext i
    change ([4,0] : List (ZMod 7))[i]?.getD 0=(C (4 : ZMod 7)).coeff i
    cases i with
    | zero => simp
    | succ i =>
      cases i with
      | zero => simp
      | succ i => simp

theorem zero_stays7 :
    zeroUntouched (execute PublicRemainderSecond.tick 4878 (fromRaw 7 rawX2)).1=true := by decide +kernel

end PublicRemainderSecondKernelFixture
