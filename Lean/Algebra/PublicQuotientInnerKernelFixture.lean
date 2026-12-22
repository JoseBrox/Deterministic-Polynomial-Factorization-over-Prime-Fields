import FactorizationAlgebra.PublicQuotientInner

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientComplete (bank)
open PublicQuotientLoop (State fromRaw)

namespace PublicQuotientInnerKernelFixture

set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def word (n k : Nat) : List Bool := (List.range n).map k.testBit
private def source : List Nat := [3,3,6,2]
private def raw : List Bool := source.flatMap (word 3)
private def wWords : List (ZMod 7) := [2,4,1]
private def cWords : List (ZMod 7) := [6,1]
private def fWords : List (ZMod 7) := [5,5,3,1]

private def snapshot (s : State) : Option (List (List PackedCell)) :=
  match s with
  | .emit (.ready out q) => some [q.past,q.rest,out.g.past,out.g.rest,out.row.output.past,out.row.output.rest]
  | _ => none

private theorem dense_nil7 : ofDense ([] : List (ZMod 7))=0 := by
  ext i
  change (([] : List (ZMod 7))[i]?.getD 0)=(0 : (ZMod 7)[X]).coeff i
  simp

private theorem dense_cons7 (a : ZMod 7) (xs : List (ZMod 7)) :
    ofDense (a::xs)=C a+X*ofDense xs := by
  ext i
  change (a::xs)[i]?.getD 0=(C a+X*ofDense xs).coeff i
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_add,coeff_C_succ,coeff_X_mul,zero_add]
    rfl

private theorem reconstruct7 :
    ofDense wWords*ofDense cWords=ofDense fWords := by
  simp only [wWords,cWords,fWords,dense_cons7,dense_nil7,mul_zero,add_zero,map_one,mul_one]
  have E : (C (2 : ZMod 7)+X*(C 4+X))*(C 6+X)=
      C ((2 : ZMod 7)*6)+X*(C (2+4*6)+X*(C (4+6)+X)) := by
    simp only [map_add,map_mul]
    ring
  simpa only [show (2 : ZMod 7)*6=5 by decide,show (2 : ZMod 7)+4*6=5 by decide,
    show (4 : ZMod 7)+6=3 by decide] using E

private theorem bank_of_heads (q : PackedHead) (xs : List (ZMod 7))
    (h0 : q.past=[]) (h1 : q.rest=paddedCoefficients xs) : q=bank xs := by
  cases q
  exact congrArg₂ PackedHead.mk h0 h1

private theorem snapshot_decodes (s : State)
    (H : snapshot s = some [[],paddedCoefficients wWords,[],paddedCoefficients cWords,[],paddedCoefficients fWords]) :
    ∃ (out : PublicQuotientTerminal.Saved) (q : PackedHead),
      s=.emit (.ready out q) ∧
      q=bank wWords ∧ out.g=bank cWords ∧ out.row.output=bank fWords ∧
      readPadded q.rest=some (2,ofDense wWords) ∧
      readPadded out.g.rest=some (1,ofDense cWords) ∧
      ofDense wWords*ofDense cWords=ofDense fWords := by
  cases s with
  | run s => simp [snapshot] at H
  | emit s =>
    cases s
    case ready out q =>
      simp only [snapshot,Option.some.injEq,List.cons.injEq,and_true] at H
      obtain ⟨h0,h1,h2,h3,h4,h5⟩ := H
      have Q := bank_of_heads q wWords h0 h1
      have G := bank_of_heads out.g cWords h2 h3
      have F := bank_of_heads out.row.output fWords h4 h5
      have qC : CanonicalDense wWords :=
        PublicHigherDerivativeTrim.canonical_kept [2,4] (1 : ZMod 7) one_ne_zero
      have gC : CanonicalDense cWords :=
        PublicHigherDerivativeTrim.canonical_kept [6] (1 : ZMod 7) one_ne_zero
      exact ⟨out,q,rfl,Q,G,F,by rw [Q]; exact readPadded_padded _ qC,
        by rw [G]; exact readPadded_padded _ gC,reconstruct7⟩
    all_goals simp [snapshot] at H

/-- State-only replay of precisely the original ticks; event logs
are not needed by this fixture. -/
private def replay (s : State) : Nat → State
  | 0 => s
  | n+1 => replay (PublicQuotientLoop.tick s).1 n

private theorem replay_eq (s : State) (n : Nat) :
    replay s n=(execute PublicQuotientLoop.tick n s).1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [replay,ih]
    rfl

private theorem actual_snapshot :
    snapshot (execute PublicQuotientLoop.tick 20036 (fromRaw 7 raw)).1 =
      some [[],paddedCoefficients wWords,[],paddedCoefficients cWords,[],paddedCoefficients fWords] := by
  rw [← replay_eq]
  decide +kernel

/-- At the actual emitted ready state both rewound lanes parse
without a supplied row count and reconstruct the parked normalized
polynomial. This test does not simulate the semantic inner loop. -/
theorem actual_decoded_initializer7 :
    ∃ (out : PublicQuotientTerminal.Saved) (q : PackedHead),
      (execute PublicQuotientLoop.tick 20036 (fromRaw 7 raw)).1=.emit (.ready out q) ∧
      q=bank wWords ∧ out.g=bank cWords ∧ out.row.output=bank fWords ∧
      readPadded q.rest=some (2,ofDense wWords) ∧
      readPadded out.g.rest=some (1,ofDense cWords) ∧
      ofDense wWords*ofDense cWords=ofDense fWords :=
  snapshot_decodes _ actual_snapshot

end PublicQuotientInnerKernelFixture
