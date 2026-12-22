import FactorizationAlgebra.PublicQuotientRaw

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientLoop (State fromRaw)
open PublicHigherNormalizeRows (Row)
open PublicRemainderSecond (Workspace)

namespace PublicQuotientRawKernelFixture
set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def word (n k : Nat) : List Bool := (List.range n).map k.testBit
private def rows (xs : List Nat) : List PackedCell := xs.flatMap (fun n => packet (word 4 n))
private def source : List Nat := [3,3,6,2]
private def raw : List Bool := source.flatMap (word 3)
private def normalized : List Nat := [5,5,3,1]
private def deriv : List Nat := [5,6,3]
private def oldG : List Nat := [2,5]

private def packedEq (h : PackedHead) (xs : List Nat) : Bool :=
  decide (h.past=[] ∧ h.rest=rows xs) &&
    match readCoeffsAt (p := 7) 4 xs.length h.rest with
    | some (cs,[]) => decide (cs.map ZMod.val=xs)
    | _ => false

private def wordEq (h : WordHead) (past rest : List Bool) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def provenance (r : Row) : Bool :=
  packedEq r.input source && packedEq r.output normalized &&
  wordEq r.frame.modulus [] (word 4 7) && wordEq r.fixed.raw raw.reverse [] &&
  wordEq r.fixed.spentExponent (word 4 5) []

private def clean (w : Workspace) : Bool :=
  packedEq w.target [] && packedEq w.divisor [] && wordEq w.coefficient [] []

private def observe (s : PublicEuclidChain.State) (q : PackedHead) (i stage : Nat) : Option Bool :=
  match stage,s with
  | 0,.remainder (.upstream (.prior (.prior (.ready .again r g x b) w))) =>
    some (decide (i=6019) && provenance r && clean w && packedEq g deriv &&
      packedEq x [1,3,3] && wordEq b [] (word 4 3) && packedEq q [])
  | 1,.remainder (.upstream (.ready .smaller r g x b w)) =>
    some (decide (i=8268) && provenance r && clean w && packedEq g deriv &&
      packedEq x oldG && wordEq b [] (word 4 3) && packedEq q [])
  | 2,.rotation (.started (.running (.prior (.prior (.ready .again r g x b) w)))) =>
    some (decide (i=8331) && provenance r && clean w && packedEq g oldG &&
      packedEq x deriv && wordEq b [] (word 4 5) && packedEq q [])
  | 3,.remainder (.upstream (.ready .again r g x b w)) =>
    some (decide (i=10226) && provenance r && clean w && packedEq g oldG &&
      packedEq x [4,3] && wordEq b [] (word 4 5) && packedEq q [])
  | 4,.done (.divisor r g x b w) =>
    some (decide (i=11738) && provenance r && clean w && packedEq g oldG &&
      packedEq x [] && wordEq b [] (word 4 5) && packedEq q [])
  | _,_ => none

/-- Raw nonmonic input; the test follows the old live derivative,
actual fraction-free classification, rebind, nonunit stop and monic
gcd before checking the existing recorded quotient's output. -/
private def receive (s : State) (i stage : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let next := (PublicQuotientLoop.tick s).1
    match s with
    | .run (.first (.prior (.prior (.prior c)) q)) =>
      match observe c q i stage with
      | some good => good && receive next (i+1) (stage+1) n
      | none => receive next (i+1) stage n
    | .run (.first (.prior (.prior (.ready r)) q)) =>
      decide (stage=5 ∧ i=14113) && provenance r.row && packedEq r.g oldG && packedEq r.x [] &&
      packedEq r.workspace.target [6,1] && packedEq r.workspace.divisor [] &&
      wordEq r.workspace.coefficient [] (word 4 3) && packedEq q [] &&
      receive next (i+1) 6 n
    | .emit (.ready r q) =>
      decide (stage=6 ∧ i=20036) && provenance r.row && clean r.work &&
      packedEq r.g [6,1] && packedEq r.x [] && packedEq q [2,4,1]
    | _ => receive next (i+1) stage n

theorem actual_raw_nonmonic_squarefree7 : receive (fromRaw 7 raw) 0 0 20037=true := by
  decide +kernel

/-- The used physical run starts at raw coefficients, not an
already mounted divisor. The authenticated stop at 11738 and the
same emitted quotient at 20036 both fit their respective new caps. -/
theorem actual_raw_nonmonic_squarefree_cost7 :
    receive (fromRaw 7 raw) 0 0 20037=true ∧
    11738≤PublicQuotientRaw.rawStopBudget ([3,3,6] : List (ZMod 7)) 2 ∧
    20036≤PublicQuotientRaw.rawEmitBudget ([3,3,6] : List (ZMod 7)) 2 := by
  exact ⟨actual_raw_nonmonic_squarefree7,by decide +kernel,by decide +kernel⟩

end PublicQuotientRawKernelFixture
