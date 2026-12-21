import FactorizationAlgebra.PublicMonicLinearOutputTape

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.PublicMonicLinearOutputTape hiding tick
open PrimeFieldFactorization Polynomial PublicFactorOutputCodec

namespace PublicMonicLinearOutputTapeKernelFixture

private def p7 : List Bool := [true,true,true,false]
private def rawPlus3 : List Bool := [true,true,false,true,false,false]
private def rawTwicePlus3 : List Bool := [true,true,false,false,true,false]
private def result7 : List PackedCell :=
  [.data true,.data true,.data false,.data false,.sep,
    .data true,.sep,.data true,.sep,.data false,.data true,.sep,
    .data true,.data true,.data false,.sep,.data true,.data false,.data false,.sep]
private def result2 : List PackedCell :=
  [.data true,.data true,.data false,.sep,
    .data true,.sep,.data true,.sep,.data false,.data true,.sep,
    .data true,.data false,.sep,.data true,.data false,.sep]

set_option maxRecDepth 8192 in
/-- The actual raw X+3 passes the top bit test and emits precisely one
degree-one monic factor, including multiplicity and two dense scalars. -/
theorem monic7 :
    execute PublicMonicLinearOutputTape.tick 181 (fromRaw 7 rawPlus3) =
      (.linear ⟨.ready,⟨rawPlus3.reverse,[]⟩,
        ⟨[],packet [true,true,false,false]++packet [true,false,false,false]⟩,
        ⟨[],p7⟩,⟨[],[true]⟩,⟨[],result7⟩⟩,[]) := rfl

set_option maxRecDepth 8192 in
/-- The actual raw 2X+3 reaches an explicit unsupported continuation.
Its original heads are restored and the output is still blank. -/
theorem nonmonic7 :
    execute PublicMonicLinearOutputTape.tick 121 (fromRaw 7 rawTwicePlus3) =
      (.linear ⟨.nonmonic,⟨rawTwicePlus3.reverse,[]⟩,
        ⟨[],packet [true,true,false,false]++packet [false,true,false,false]⟩,
        ⟨[],p7⟩,⟨[],[true]⟩,⟨[],[]⟩⟩,[]) := rfl

set_option maxRecDepth 8192 in
/-- The same live ruler bit keeps the extra high zero in all three
scalar appearances for the actual raw X+1 over F2. -/
theorem monic2 :
    execute PublicMonicLinearOutputTape.tick 129 (fromRaw 2 [true,true]) =
      (.linear ⟨.ready,⟨[true,true],[]⟩,⟨[],packet [true,false]++packet [true,false]⟩,
        ⟨[],[false,true]⟩,⟨[],[true]⟩,⟨[],result2⟩⟩,[]) := rfl

set_option maxRecDepth 8192 in
/-- Earlier positive higher and completed zero/constant modes are
unchanged; no new serializer phase is entered for any of them. -/
theorem previous_modes7 :
    execute PublicMonicLinearOutputTape.tick 68 (fromRaw 7 [false,false,false]) =
      (.base (.sending ⟨.ready,⟨[false,false,false],[]⟩,
        ⟨[],packet [false,false,false,false]⟩,⟨[],p7⟩,⟨[],[]⟩,⟨[],[.data false]⟩⟩),[]) ∧
    execute PublicMonicLinearOutputTape.tick 87 (fromRaw 7 [false,false,true]) =
      (.base (.sending ⟨.ready,⟨[true,false,false],[]⟩,
        ⟨[],packet [false,false,true,false]⟩,⟨[],p7⟩,⟨[],[]⟩,
        ⟨[],[.data true,.data false,.data false,.data true,.sep,.data false,.sep]⟩⟩),[]) ∧
    execute PublicMonicLinearOutputTape.tick 140
      (fromRaw 7 [false,false,false,false,false,false,true,true,false]) =
      (.base (.sending ⟨.pass .higher,⟨[false,false,false,false,false,false,true,true,false].reverse,[]⟩,
        ⟨[],packet [false,false,false,false]++packet [false,false,false,false]++packet [true,true,false,false]⟩,
        ⟨[],p7⟩,⟨[],[true,true]⟩,⟨[],[]⟩⟩),[]) := ⟨rfl,rfl,rfl⟩

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

theorem packets_parse :
    parse (p := 7) result7 = some (some (1,[(X+C 3,1)])) ∧
    parse (p := 2) result2 = some (some (1,[(X+C 1,1)])) := by
  have a : result7 = emit (p := 7) (some (1,[(X+C 3,1)])) := literalCodec (3 : ZMod 7) false (by decide)
  have b : result2 = emit (p := 2) (some (1,[(X+C 1,1)])) := literalCodec (1 : ZMod 2) true (by decide)
  have hr {p : Nat} [Fact p.Prime] (c : ZMod p) :
      parse (p := p) (emit (some (1,[(X+C c,1)]))) = some (some (1,[(X+C c,1)])) := by
    have hpos : ∀ a ∈ [(X+C c,(1 : Nat))], 0 < a.2 := by
      intro q hq
      have h := List.mem_singleton.mp hq
      rw [h]
      exact Nat.zero_lt_one
    have h := parsePrefix_emit_nonzero (p := p) 1 [(X+C c,1)] one_ne_zero hpos []
    rw [List.append_nil] at h
    simp [parse,h]
  rw [a,b]
  exact ⟨hr 3,hr 1⟩

end PublicMonicLinearOutputTapeKernelFixture
