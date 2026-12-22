import FactorizationAlgebra.PublicQuotientComplete

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientLoop (State fromRaw)
open PublicHigherNormalizeRows (Row)
open PublicRemainderSecond (Workspace)

namespace PublicQuotientCompleteKernelFixture
set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def word (n k : Nat) : List Bool := (List.range n).map k.testBit
private def rows (xs : List Nat) : List PackedCell := xs.flatMap (fun n => packet (word 4 n))
private def source : List Nat := [5,0,3,3,2,1]
private def raw : List Bool := source.flatMap (word 3)
private def g : List Nat := [6,1]

private def packedEq (h : PackedHead) (xs : List Nat) : Bool :=
  decide (h.past=[] ∧ h.rest=rows xs) &&
    match readCoeffsAt (p := 7) 4 xs.length h.rest with
    | some (cs,[]) => decide (cs.map ZMod.val=xs)
    | _ => false

private def wordEq (h : WordHead) (past rest : List Bool) : Bool :=
  decide (h.past=past ∧ h.rest=rest)

private def unchanged (r : Row) (d x : PackedHead) (b : WordHead) (w : Workspace)
    (rx : List Nat) : Bool :=
  packedEq r.input source && packedEq r.output source && packedEq d g && packedEq x rx &&
  wordEq b [] (word 4 1) && wordEq r.frame.modulus [] (word 4 7) &&
  packedEq w.target [] && packedEq w.divisor [] && wordEq w.coefficient [] [] &&
  wordEq r.fixed.raw raw.reverse [] && wordEq r.fixed.spentExponent (word 4 5) []

/-- A single actual raw run through a new degree-five polynomial.
Check three consecutive resident restarts, the true cleaned zero,
and the existing canonical terminal trim on that same q lane. -/
private def receive (s : State) (i stage : Nat) : Nat → Bool
  | 0 => false
  | n+1 =>
    let next := (PublicQuotientLoop.tick s).1
    match s with
    | .run (.resume (.divide (.upstream (.ready .again r d x b w))) q) =>
      let good :=
        match stage with
        | 0 => decide (i=31585) && unchanged r d x b w [5,0,3,6] && packedEq q [0,0,0,3,1,0]
        | 1 => decide (i=33865) && unchanged r d x b w [5,0,2] && packedEq q [0,0,6,3,1,0]
        | 2 => decide (i=35780) && unchanged r d x b w [5,2] && packedEq q [0,2,6,3,1,0]
        | _ => false
      good && receive next (i+1) (stage+1) n
    | .run (.resume (.divide (.done (.zero r d x b w))) q) =>
      decide (stage=3 ∧ i=37306) && unchanged r d x b w [] && packedEq q [2,2,6,3,1,0] &&
      receive next (i+1) 4 n
    | .emit (.ready o q) =>
      decide (stage=4 ∧ i=37385) && unchanged o.row o.g o.x o.b o.work [] && packedEq q [2,2,6,3,1]
    | _ => receive next (i+1) stage n

theorem actual_three_resident_cuts7 : receive (fromRaw 7 raw) 0 0 37386=true := by
  decide +kernel

/-- The already checked raw trace's three resident cuts (not its
earlier public ingress) and the emitted quotient's terminal suffix
fit the new common physical budgets. -/
theorem actual_three_resident_cut_budgets7 :
    receive (fromRaw 7 raw) 0 0 37386=true ∧
    let B := PublicRecordedCut.recordedPassBudget 7 6
    let T := PublicQuotientComplete.terminalBudget 7 6
    B=4704 ∧ T=174 ∧
    33865-31585≤B ∧ 35780-33865≤B ∧ 37306-35780≤B ∧ 37385-37306≤T ∧
    37385-31585≤3*B+T ∧ 3*B+T≤PublicQuotientComplete.controllerBudget 7 6 := by
  refine ⟨actual_three_resident_cuts7,?_⟩
  decide +kernel

end PublicQuotientCompleteKernelFixture
