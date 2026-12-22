import FactorizationAlgebra.PublicQuotientRaw

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientLoop (State fromRaw)
open PublicHigherNormalizeRows (Row)
open PublicRemainderSecond (Workspace blank)

namespace PublicQuotientFirstBypassKernelFixture
set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def word (n k : Nat) : List Bool := (List.range n).map k.testBit
private def rows (xs : List Nat) : List PackedCell := xs.flatMap (fun n => packet (word 4 n))
private def raw (f : List Nat) : List Bool := f.flatMap (word 3)
private def smallF : List Nat := [2,4,0,1]
private def zeroF : List Nat := [0,0,1]
private def unitF : List Nat := [1,0,0,1]

private def packedEq (h : PackedHead) (xs : List Nat) : Bool :=
  decide (h.past=[] ∧ h.rest=rows xs) &&
    match readCoeffsAt (p := 7) 4 xs.length h.rest with
    | some (cs,[]) => decide (cs.map ZMod.val=xs)
    | _ => false

private def wordEq (h : WordHead) (past rest : List Bool) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def parked (f : List Nat) (r : Row) : Bool :=
  packedEq r.input f && packedEq r.output f &&
  wordEq r.frame.modulus [] (word 4 7) && wordEq r.fixed.raw (raw f).reverse [] &&
  wordEq r.fixed.spentExponent (word 4 5) []

private def clean (w : Workspace) : Bool :=
  packedEq w.target [] && packedEq w.divisor [] && wordEq w.coefficient [] []

private def selected (s : PublicRemainderSettle.State) : Bool :=
  match PublicEuclidChain.afterRemainder (.done s) with
  | some (.done stop@(.otherRemainder _)) =>
    match PublicEuclidMonic.admit stop with
    | .unsupported _ => true
    | _ => false
  | _ => false

/-- At the actual zero boundary, challenge only the selector on
separate test values. These are not purported outer raw runs. -/
private def faults (r : Row) (g x : PackedHead) (b : WordHead) : Bool :=
  selected (.bypass (.zero r g x b) { blank with target := g }) &&
  selected (.bypass (.zero r g g b) blank) &&
  selected (.bypass (.malformed r g x b) blank) &&
  selected (.bypass (.ready .smaller r g g b) { blank with coefficient := b })

private def smallSeen (c : PublicEuclidChain.State) (q : PackedHead) (i stage : Nat) : Option Bool :=
  match stage,c with
  | 0,.remainder (.done (.bypass (.ready .smaller r g x b) w)) =>
    some (decide (i=6019) && parked smallF r && clean w && packedEq q [] &&
      packedEq g [4,0,3] && packedEq x [6,1] && wordEq b [] (word 4 3))
  | 1,.rotation (.started (.running (.prior (.prior (.ready .again r g x b) w)))) =>
    some (decide (i=6081) && parked smallF r && clean w && packedEq q [] &&
      packedEq g [6,1] && packedEq x [4,0,3] && wordEq b [] (word 4 1))
  | 2,.done (.divisor r g x b w) =>
    some (decide (i=9488) && parked smallF r && clean w && packedEq q [] &&
      packedEq g [6,1] && packedEq x [] && wordEq b [] (word 4 1))
  | _,_ => none

private def zeroSeen (c : PublicEuclidChain.State) (q : PackedHead) (i stage : Nat) : Option Bool :=
  match stage,c with
  | 0,.remainder (.done (.bypass (.zero r g x b) w)) =>
    some (decide (i=4880) && parked zeroF r && clean w && packedEq q [] &&
      packedEq g [0,2] && packedEq x [] && wordEq b [] (word 4 2) && faults r g x b)
  | 1,.done (.divisor r g x b w) =>
    some (decide (i=4881) && parked zeroF r && clean w && packedEq q [] &&
      packedEq g [0,2] && packedEq x [] && wordEq b [] (word 4 2))
  | _,_ => none

private def receive (test : PublicEuclidChain.State → PackedHead → Nat → Nat → Option Bool)
    (f c result : List Nat) (finished total : Nat) (s : State) (i stage : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let next := (PublicQuotientLoop.tick s).1
    match s with
    | .run (.first (.prior (.prior (.prior v)) q)) =>
      match test v q i stage with
      | some good => good && receive test f c result finished total next (i+1) (stage+1) n
      | none => receive test f c result finished total next (i+1) stage n
    | .emit (.ready r q) =>
      decide (stage=finished ∧ i=total) && parked f r.row && clean r.work &&
      packedEq r.g c && packedEq r.x [] && wordEq r.b [] (word 4 1) && packedEq q result
    | _ => receive test f c result finished total next (i+1) stage n

/-- (X-1)^2(X+2): the genuine first smaller residue rotates before
the actual nonunit divisor stops and yields the canonical quotient. -/
theorem first_smaller_raw7 :
    receive smallSeen smallF [6,1] [5,1,1] 3 17786 (fromRaw 7 (raw smallF)) 0 0 17787=true := by
  decide +kernel

/-- X²: the actual erased first zero goes directly to the divisor
stop, preserving the original derivative and not treating it as a
unit alias. Dirty/malformed selector challenges remain failures. -/
theorem first_zero_raw7 :
    receive zeroSeen zeroF [0,1] [0,1] 2 9341 (fromRaw 7 (raw zeroF)) 0 0 9342=true := by
  decide +kernel

private def unitReceive (s : State) (i : Nat) (hit : Bool) : Nat → Bool
  | 0 => false
  | n+1 =>
    let next := (PublicQuotientLoop.tick s).1
    match s with
    | .run (.first (.prior (.prior (.prior (.done (.unit r g x b w)))) q)) =>
      decide (i=6032) && !hit && packedEq q [] && parked unitF r && clean w &&
      packedEq g [0,0,3] && packedEq x [3] && wordEq b [] (word 4 3) &&
      unitReceive next (i+1) true n
    | .run (.first (.prior _ q)) => packedEq q [] && unitReceive next (i+1) hit n
    | .emit (.unit r q) =>
      decide (i=6157) && hit && packedEq q [] && parked unitF r.row && packedEq r.g [1] &&
      packedEq r.x unitF && clean r.work
    | _ => false

/-- X³+1: the returned singleton uses the existing unit alias.
The quotient lane stays blank at every literal tick of this run. -/
theorem first_smaller_unit_no_write7 :
    unitReceive (fromRaw 7 (raw unitF)) 0 false 6158=true := by
  decide +kernel

end PublicQuotientFirstBypassKernelFixture
