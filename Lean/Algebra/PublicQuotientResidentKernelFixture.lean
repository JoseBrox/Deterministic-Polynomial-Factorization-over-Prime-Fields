import FactorizationAlgebra.PublicQuotientResident

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientResident (State fromRaw)
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel (Diff)
open PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderSecond (HoldDiff)

namespace PublicQuotientResidentKernelFixture

set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def rawGap : List Bool :=
  [true,false,false,false,true,true,false,false,false,false,true,true,true,false,false]

private def bitsOne := [true,false,false,false]
private def bitsSix := [false,true,true,false]
private def bitsSeven := [true,true,true,false]
private def zero := packet [false,false,false,false]
private def one := packet bitsOne
private def six := packet bitsSix
private def fGap := one++six++zero++six++one
private def cGap := six++one

private def packedEq (h : PackedHead) (past rest : List PackedCell) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def wordEq (h : WordHead) (past rest : List Bool) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def observedQ (h : PackedHead) (cells : List PackedCell) (residues : List Nat) : Bool :=
  packedEq h [] cells &&
    match readCoeffsAt (p := 7) 4 5 h.rest with
    | some (cs,[]) => decide (cs.map ZMod.val=residues)
    | _ => false

private def aligned (d : Diff) (h : HoldDiff) (past top scaled residue : List PackedCell)
    (coef : List Bool) : Bool :=
  match d.mode with
  | .forward false false =>
    packedEq d.target past top && packedEq d.divisor [] scaled &&
    packedEq h.residue [] residue && packedEq h.divisor [] cGap &&
    packedEq h.parked.input [] fGap && packedEq h.parked.output [] fGap &&
    wordEq d.modulus [] bitsSeven &&
    wordEq d.scratch [true,false,true,false] [] &&
    wordEq h.factor [] bitsOne && wordEq h.coefficient [] coef &&
    wordEq h.parked.fixed.raw rawGap.reverse []
  | _ => false

/-- The extra observation index lives only in this test. Each step
takes the literal next state on the same original recorder clock. -/
private def receive (s : State) (i stage : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let next := (PublicQuotientResident.tick s).1
    match stage,s with
    | 0,.first (.rejoined (.divide (.running (.prior (.difference (.difference d) h)))) q) =>
      decide (i=23426) && observedQ q (zero++zero++zero++one++zero) [0,0,0,1,0] &&
      aligned d h (one++six++zero).reverse (six++one) cGap fGap bitsOne &&
      receive next (i+1) 1 n
    | 1,.resume (.divide (.running (.prior (.difference (.difference d) h)))) q =>
      decide (i=25093) && observedQ q (six++zero++zero++one++zero) [6,0,0,1,0] &&
      aligned d h [] (one++six) (one++six) (one++six) bitsSix &&
      receive next (i+1) 2 n
    | 2,.settled (.zero r g x b w) q =>
      decide (i=25273) && observedQ q (six++zero++zero++one++zero) [6,0,0,1,0] &&
      packedEq g [] cGap && packedEq x [] [] &&
      packedEq r.input [] fGap && packedEq r.output [] fGap &&
      packedEq w.target [] [] && packedEq w.divisor [] [] && wordEq w.coefficient [] [] &&
      wordEq b [] bitsOne && wordEq r.frame.modulus [] bitsSeven &&
      wordEq r.fixed.spentExponent [true,false,true,false] [] && wordEq r.fixed.raw rawGap.reverse []
    | _,_ => receive next (i+1) stage n

/-- With f=(X−1)(X³−1) over F7, the real two writes are at shifts
3 and 0, not at consecutive positions. The same resident q tape
keeps both lower zero gaps and the prior high 1. The unchanged
monic c=X−1 and f survive the subsequent actual zero cleanup.
The high padded zero is deliberately still present. -/
theorem actual_resident_gap7 : receive (fromRaw 7 rawGap) 0 0 25274=true := by
  decide +kernel

end PublicQuotientResidentKernelFixture
