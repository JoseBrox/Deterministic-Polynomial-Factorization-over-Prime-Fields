import FactorizationAlgebra.PublicQuotientLoop

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientLoop (State fromRaw)
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel (Diff)
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderSecond (HoldDiff)
open PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientTerminal (Saved)

namespace PublicQuotientLoopKernelFixture

set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def raw : List Bool :=
  [true,false,true,true,false,true,true,true,false,true,false,false]
private def zero := packet [false,false,false,false]
private def bitsOne := [true,false,false,false]
private def bitsTwo := [false,true,false,false]
private def bitsThree := [true,true,false,false]
private def bitsFour := [false,false,true,false]
private def bitsFive := [true,false,true,false]
private def bitsSix := [false,true,true,false]
private def one := packet bitsOne
private def two := packet bitsTwo
private def three := packet bitsThree
private def four := packet bitsFour
private def five := packet bitsFive
private def six := packet bitsSix
private def f := five++five++three++one
private def g := six++one
private def r₂ := five++five++four
private def r₃ := five++two
private def quotient := two++four++one

private def packedEq (h : PackedHead) (past rest : List PackedCell) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def wordEq (h : WordHead) (past rest : List Bool) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def observedQ (h : PackedHead) (cells : List PackedCell) (residues : List Nat) : Bool :=
  packedEq h [] cells &&
    match readCoeffsAt (p := 7) 4 residues.length h.rest with
    | some (cs,[]) => decide (cs.map ZMod.val=residues)
    | _ => false

private def aligned (d : Diff) (h : HoldDiff) (past top scaled residue : List PackedCell)
    (coef : List Bool) : Bool :=
  match d.mode with
  | .forward false false =>
    packedEq d.target past top && packedEq d.divisor [] scaled &&
    packedEq h.residue [] residue && packedEq h.divisor [] g &&
    packedEq h.parked.input [] f && packedEq h.parked.output [] f &&
    wordEq d.modulus [] [true,true,true,false] && wordEq d.scratch bitsFive [] &&
    wordEq h.factor [] bitsOne && wordEq h.coefficient [] coef &&
    wordEq h.parked.fixed.raw raw.reverse []
  | _ => false

private def parked (s : Saved) : Bool :=
  packedEq s.row.input [] f && packedEq s.row.output [] f &&
  packedEq s.g [] g && packedEq s.x [] [] &&
  packedEq s.work.target [] [] && packedEq s.work.divisor [] [] && wordEq s.work.coefficient [] [] &&
  wordEq s.b [] bitsOne && wordEq s.row.frame.modulus [] [true,true,true,false] &&
  wordEq s.row.fixed.spentExponent bitsFive [] && wordEq s.row.fixed.raw raw.reverse []

/-- The test visits every tick, carrying the literal next state
through all writes, cleanup and in-place terminal trim. The counters
are part of this fixture only, not the quotient controller. -/
private def receive (s : State) (i stage : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let next := (PublicQuotientLoop.tick s).1
    match stage,s with
    | 0,.run (.first (.rejoined (.divide (.running (.prior (.difference (.difference d) h)))) q)) =>
      decide (i=16272) && observedQ q (zero++zero++one++zero) [0,0,1,0] &&
      aligned d h (five++five).reverse (three++one) g f bitsOne &&
      receive next (i+1) 1 n
    | 1,.run (.join1 ..) =>
      match next with
      | .run (.resume (.divide (.running (.prior (.difference (.difference d) h)))) q) =>
        decide (i+1=18218) && observedQ q (zero++four++one++zero) [0,4,1,0] &&
        aligned d h five.reverse (five++four) (three++four) r₂ bitsFour &&
        receive next (i+1) 2 n
      | _ => false
    | 2,.run (.join1 ..) =>
      match next with
      | .run (.resume (.divide (.running (.prior (.difference (.difference d) h)))) q) =>
        decide (i+1=19799) && observedQ q (quotient++zero) [2,4,1,0] &&
        aligned d h [] r₃ r₃ r₃ bitsTwo &&
        receive next (i+1) 3 n
      | _ => false
    | 3,.run (.settled (.zero r d x b w) q) =>
      decide (i=19979) && observedQ q (quotient++zero) [2,4,1,0] &&
      parked ⟨r,d,x,b,w⟩ && receive next (i+1) 4 n
    | 4,.emit (.ready o q) =>
      decide (i=20036) && observedQ q quotient [2,4,1] && parked o
    | _,_ => receive next (i+1) stage n

/-- Raw F7 (X−1)²(X−2), which previously stopped at the two-cut
scope guard. The original controller now makes shifts 2, 1, 0; one
resident tape retains them all. True zero settles and the original
lane is physically trimmed and rewound to (X²+4X+2). -/
theorem actual_three_writes7 : receive (fromRaw 7 raw) 0 0 20037=true := by
  decide +kernel

end PublicQuotientLoopKernelFixture
