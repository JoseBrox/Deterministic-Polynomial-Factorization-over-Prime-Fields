import FactorizationAlgebra.PublicQuotientFresh

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientLoop (State fromRaw)
open PublicHigherNormalizeRows (Row)
open PublicRemainderSecond (HoldDiff Workspace)
open PublicRemainderCancel (Align Diff)

namespace PublicQuotientFreshKernelFixture
set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def word (n k : Nat) : List Bool := (List.range n).map k.testBit
private def rows (xs : List Nat) : List PackedCell := xs.flatMap (fun n => packet (word 4 n))
private def source : List Nat := [5,4,6,5,1]
private def raw : List Bool := source.flatMap (word 3)
private def g : List Nat := [6,1]
private def initialQ : List Nat := [0,0,0,1,0]

private def packedEq (h : PackedHead) (past : List PackedCell) (xs : List Nat) : Bool :=
  decide (h.past=past ∧ h.rest=rows xs) &&
    match readCoeffsAt (p := 7) 4 xs.length h.rest with
    | some (cs,[]) => decide (cs.map ZMod.val=xs)
    | _ => false

private def wordEq (h : WordHead) (past rest : List Bool) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def parked (r : Row) : Bool :=
  packedEq r.input [] source && packedEq r.output [] source &&
  wordEq r.frame.modulus [] (word 4 7) && wordEq r.fixed.raw raw.reverse [] &&
  wordEq r.fixed.spentExponent (word 4 5) []

private def clean (w : Workspace) : Bool :=
  packedEq w.target [] [] && packedEq w.divisor [] [] && wordEq w.coefficient [] []

private def cut (r k : WordHead) (h : HoldDiff) : Bool :=
  parked (PublicRemainderDecision.restore h.parked r) && packedEq h.residue [] source && packedEq h.divisor [] g &&
  wordEq h.factor [] (word 4 1) && wordEq h.coefficient [] (word 4 1) &&
  wordEq r [] (word 4 7) && wordEq k (word 4 5) []

private def firstCR (a : Align) (r k : WordHead) (h : HoldDiff) : Bool :=
  match a.mode with
  | .seekTarget => cut r k h && packedEq a.target [] source && packedEq a.divisor [] g
  | _ => false

private def written (d : Diff) (h : HoldDiff) : Bool :=
  match d.mode with
  | .forward false false =>
    cut d.modulus d.scratch h && packedEq d.target (rows [5,4,6]).reverse [5,1] &&
    packedEq d.divisor [] g
  | _ => false

/-- A new uninterrupted raw degree-four F7 run. It observes the
actual returned nonmonic and normalized gcd ports, actual leading
one capture at the first CR with q blank, the recorded first write,
and the next real looking mode before ordinary resident completion. -/
private def receive (s : State) (i stage : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let next := (PublicQuotientLoop.tick s).1
    match stage,s with
    | 0,.run (.first (.prior (.prior (.ready r)) q)) =>
      decide (i=18669) && parked r.row && packedEq r.g [] [4,3] && packedEq r.x [] [] &&
      wordEq r.b [] (word 4 3) && packedEq r.workspace.target [] g &&
      packedEq r.workspace.divisor [] [] && wordEq r.workspace.coefficient [] (word 4 5) &&
      packedEq q [] [] && receive next (i+1) 1 n
    | 1,.run (.first (.prior (.divide (.running (.prior (.difference (.aligning a r k) h)))) q)) =>
      decide (i=21093) && firstCR a r k h && packedEq q [] [] && receive next (i+1) 2 n
    | 2,.run (.first (.rejoined (.divide (.running (.prior (.difference (.difference d) h)))) q)) =>
      decide (i=21172) && written d h && packedEq q [] initialQ && receive next (i+1) 3 n
    | 3,.run (.looking (.divide (.upstream (.ready .again r d x b w))) q) =>
      decide (i=21468) && parked r && clean w && packedEq d [] g && packedEq x [] [5,4,6,6] &&
      wordEq b [] (word 4 1) && packedEq q [] initialQ && receive next (i+1) 4 n
    | 4,.emit (.ready o q) =>
      decide (i=27257) && parked o.row && clean o.work && packedEq o.g [] g && packedEq o.x [] [] &&
      wordEq o.b [] (word 4 1) && packedEq q [] [2,5,6,1]
    | _,_ => receive next (i+1) stage n

theorem actual_fresh_CR_and_resident7 : receive (fromRaw 7 raw) 0 0 27258=true := by
  decide +kernel

end PublicQuotientFreshKernelFixture
