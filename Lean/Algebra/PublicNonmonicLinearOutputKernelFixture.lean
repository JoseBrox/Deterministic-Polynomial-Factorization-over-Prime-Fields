import FactorizationAlgebra.PublicNonmonicLinearOutput
import FactorizationAlgebra.PublicSerialIngress

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicNonmonicLinearOutput hiding tick
open PrimeFieldFactorization Polynomial PublicFactorOutputCodec
open ConductorLiveAccumulation (Layout)

namespace PublicNonmonicLinearOutputKernelFixture

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def raw7 : List Bool := [true,true,false,false,true,false]
private def exponent7 : List Bool := [false,true,false,true]
private def result7 : List PackedCell :=
  [.data true,.data false,.data true,.data false,.sep,
    .data true,.sep,.data true,.sep,.data false,.data true,.sep,
    .data true,.data false,.data true,.sep,.data true,.data false,.data false,.sep]

private theorem five : ((3 : ZMod 7)*(2 : ZMod 7)⁻¹).val = 5 := by
  have hu : (2 : ZMod 7) ≠ 0 := by decide
  have hh : (2 : ZMod 7)*4 = 1 := by decide
  have h4 : (2 : ZMod 7)⁻¹ = 4 := by
    calc
      _ = (2 : ZMod 7)⁻¹*(2*4) := by rw [hh,mul_one]
      _ = _ := by rw [← mul_assoc,inv_mul_cancel₀ hu,one_mul]
  rw [h4]
  decide

private theorem fiveField : (3 : ZMod 7)*(2 : ZMod 7)⁻¹ = 5 := by
  have hv := congrArg (fun a : Nat => (a : ZMod 7)) five
  simpa only [ZMod.natCast_zmod_val,Nat.cast_ofNat] using hv

private theorem exactRecord :
    result7 = emit (p := 7) (some (2,[(X+C 5,1)])) := literalCells (5 : ZMod 7) 2 (by decide)

set_option maxRecDepth 8192 in
/-- Both the real leading and the synthetic monic coefficient use the
same occupied width. Both rewinds stop at the old historical prefix. -/
theorem history :
    execute pulseTick 10 ⟨.first,false,⟨[true,false],[false,true,false,false]⟩,⟨[],[]⟩,[.start]⟩ =
      (⟨.done,false,⟨[true,false],[false,true,false,false]⟩,
        ⟨[.sep,.data false,.data true,.data false],[]⟩,[.start]⟩,[]) ∧
    execute pulseTick 10 ⟨.first,true,⟨[true,false],[false,true,false,false]⟩,⟨[],[]⟩,[.start]⟩ =
      (⟨.done,true,⟨[true,false],[false,true,false,false]⟩,
        ⟨[.sep,.data false,.data false,.data true],[]⟩,[.start]⟩,[]) := ⟨rfl,rfl⟩

/-- Actual raw F7 2X+3, through inverse, same-bank multiplication and
serialization; then independently parse the emitted original codec. -/
theorem raw7_packet :
    ∃ t ≤ 2226, ∃ (l : Layout) (out : List Bool),
      execute PublicNonmonicLinearOutput.tick t (fromRaw 7 raw7) =
        (.formatting (finished (l.frame 4 7 5 []) ⟨[],[true,true,false,false]⟩
          (PublicNonmonicNormalizedLower.rawHold (3 : ZMod 7) (2 : ZMod 7) exponent7) result7),out) ∧
      parse (p := 7) result7 = some (some (2,[(X+C 5,1)])) := by
  obtain ⟨e,l,out,he,hL,t,ht,hRun⟩ := raw_nonmonic_packet
    (3 : ZMod 7) (2 : ZMod 7) (by decide) (by decide)
  have heBits : e.reverse = exponent7.reverse := by
    apply sameBits
    · rw [List.length_reverse,List.length_reverse,hL]
      decide
    · have h := PublicNonmonicPowerIngress.reverseExponent e.reverse 0
      rw [List.reverse_reverse,Nat.mul_zero,Nat.zero_add,he] at h
      rw [← h]
      rfl
  have heEq : e = exponent7 := by
    simpa only [List.reverse_reverse] using congrArg List.reverse heBits
  subst e
  have ht' : t ≤ 2226 := ht
  rw [five,fiveField,← exactRecord] at hRun
  refine ⟨t,ht',l,out,hRun,?_⟩
  have hpos : ∀ a ∈ [((X+C 5 : (ZMod 7)[X]),(1 : Nat))], 0 < a.2 := by
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact Nat.zero_lt_one
  have h := parsePrefix_emit_nonzero (p := 7) 2 [(X+C 5,1)] (by decide) hpos []
  rw [List.append_nil,← exactRecord] at h
  simp [parse,h]

set_option maxRecDepth 8192 in
/-- The prior characteristic-two monic output never enters this
nonmonic formatter, even if its controller keeps being ticked. -/
theorem bypass2 :
    execute PublicNonmonicLinearOutput.tick 150 (fromRaw 2 [true,true]) =
      (.before (.before (.input (.linear ⟨.ready,⟨[true,true],[]⟩,
        ⟨[],packet [true,false]++packet [true,false]⟩,⟨[],[false,true]⟩,⟨[],[true]⟩,
        ⟨[],[.data true,.data true,.data false,.sep,.data true,.sep,.data true,.sep,.data false,
          .data true,.sep,.data true,.data false,.sep,.data true,.data false,.sep]⟩⟩)
          PublicNonmonicPowerIngress.blank)),[]) := rfl


private def serialModulus7 : List Bool := [true,true,true,false]

set_option maxRecDepth 8192 in
/-- The actual serial 2X+3 source is parked at the original first cell;
the reached public packed output has its own restored first cell. -/
theorem serial_raw7_packet :
    ∃ t : Nat, t ≤ 2272 ∧ ∃ (q : PublicNonmonicLinearOutput.Format) (out : List Bool),
      execute PublicSerialIngress.nonmonicTick t
        (PublicSerialIngress.nonmonicStart (PublicSerialIngress.wire serialModulus7 raw7)) =
        (.running ⟨[],PublicSerialIngress.wire serialModulus7 raw7⟩ (.formatting q),out) ∧
      q.mode = .ready ∧ q.fixed.raw = ⟨raw7.reverse,[]⟩ ∧
      q.rest.modulus = ⟨[],serialModulus7⟩ ∧ q.output = ⟨[],result7⟩ ∧
      parse (p := 7) result7 = some (some (2,[(X+C 5,1)])) := by
  obtain ⟨t,ht,l,out,Run,Parse⟩ := raw7_packet
  let q := finished (l.frame 4 7 5 []) ⟨[],[true,true,false,false]⟩
    (PublicNonmonicNormalizedLower.rawHold (3 : ZMod 7) (2 : ZMod 7) exponent7) result7
  have Clock : PublicSerialIngress.launchBudget serialModulus7 raw7+1=46 := by decide
  have S := PublicSerialIngress.nonmonic_raw_run 7 raw7 t
  change execute PublicSerialIngress.nonmonicTick
      (PublicSerialIngress.launchBudget serialModulus7 raw7+1+t)
      (PublicSerialIngress.nonmonicStart (PublicSerialIngress.wire serialModulus7 raw7)) =
      (let z := execute PublicNonmonicLinearOutput.tick t
        (PublicNonmonicLinearOutput.fromRaw 7 raw7);
       (.running ⟨[],PublicSerialIngress.wire serialModulus7 raw7⟩ z.1,z.2)) at S
  refine ⟨PublicSerialIngress.launchBudget serialModulus7 raw7+1+t,?_,q,out,?_,rfl,rfl,?_,rfl,Parse⟩
  · rw [Clock]
    omega
  · simpa only [Run] using S
  · change (l.frame 4 7 5 []).modulus = ⟨[],serialModulus7⟩
    rw [PublicNonmonicNormalizedLower.liveModulus]; rfl

end PublicNonmonicLinearOutputKernelFixture
