import FactorizationAlgebra.PublicQuotientUnit

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientLoop (State fromRaw)
open PublicHigherNormalizeRows (Row)
open PublicRemainderSecond (Workspace)

namespace PublicQuotientUnitKernelFixture
set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def word (n k : Nat) : List Bool := (List.range n).map k.testBit
private def rows (xs : List Nat) : List PackedCell := xs.flatMap (fun n => packet (word 4 n))
private def source : List Nat := [3,6,3,3]
private def raw : List Bool := source.flatMap (word 3)
private def normalized : List Nat := [1,2,1,1]
private def initialDerivative : List Nat := [2,2,3]
private def retired : List Nat := [0,3]

private def packedEq (h : PackedHead) (xs : List Nat) : Bool :=
  decide (h.past=[] ∧ h.rest=rows xs) &&
    match readCoeffsAt (p := 7) 4 xs.length h.rest with
    | some (cs,[]) => decide (cs.map ZMod.val=xs)
    | _ => false

private def wordEq (h : WordHead) (past rest : List Bool) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def unchanged (r : Row) : Bool :=
  packedEq r.input source && packedEq r.output normalized &&
  wordEq r.frame.modulus [] (word 4 7) && wordEq r.fixed.raw raw.reverse [] &&
  wordEq r.fixed.spentExponent (word 4 5) []

private def clean (w : Workspace) : Bool :=
  packedEq w.target [] && packedEq w.divisor [] && wordEq w.coefficient [] []

private def chainMark (c : PublicEuclidChain.State) (i stage : Nat) : Option Bool :=
  match stage,c with
  | 0,.remainder (.upstream (.prior (.prior (.ready .again r g x b) w))) =>
    some (decide (i=6019) && unchanged r && clean w && packedEq g initialDerivative &&
      packedEq x [3,4,1] && wordEq b [] (word 4 3))
  | 1,.rotation (.started (.running (.prior (.prior (.ready .again r g x b) w)))) =>
    some (decide (i=8331) && unchanged r && clean w && packedEq g retired &&
      packedEq x initialDerivative && wordEq b [] (word 4 3))
  | 2,.done (.unit r g x b w) =>
    some (decide (i=11762) && unchanged r && clean w && packedEq g retired &&
      packedEq x [4] && wordEq b [] (word 4 3))
  | _,_ => none

/-- A new nonmonic cubic takes the actual positive derivative,
rotates, and eventually reaches its nonzero singleton. Every prefix
checks that the real q lane is blank before the unit alias. -/
private def receive (s : State) (i stage : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let next := (PublicQuotientLoop.tick s).1
    match s with
    | .run (.first (.prior (.prior (.prior c)) q)) =>
      packedEq q [] &&
        match chainMark c i stage with
        | some good => good && receive next (i+1) (stage+1) n
        | none => receive next (i+1) stage n
    | .run (.first (.prior (.prior (.ready r)) q)) =>
      decide (stage=3 ∧ i=11776) && packedEq q [] && unchanged r.row &&
      packedEq r.g retired && packedEq r.x [4] && packedEq r.workspace.target [1] &&
      packedEq r.workspace.divisor [] && wordEq r.workspace.coefficient [] [] &&
      wordEq r.b [] (word 4 3) && receive next (i+1) 4 n
    | .run (.first (.prior (.singleton r x c b w) q)) =>
      decide (stage=4 ∧ i=11876) && packedEq q [] && unchanged r && clean w &&
      packedEq x normalized && packedEq c [1] && wordEq b [] (word 4 3) &&
      receive next (i+1) 5 n
    | .run (.first (.prior _ q)) => packedEq q [] && receive next (i+1) stage n
    | .emit (.unit r q) =>
      decide (stage=5 ∧ i=11877) && unchanged r.row && clean r.work &&
      packedEq r.g [1] && packedEq r.x normalized && wordEq r.b [] (word 4 3) && packedEq q []
    | _ => false

theorem actual_late_unit_nonmonic7 : receive (fromRaw 7 raw) 0 0 11878=true := by
  decide +kernel

end PublicQuotientUnitKernelFixture
