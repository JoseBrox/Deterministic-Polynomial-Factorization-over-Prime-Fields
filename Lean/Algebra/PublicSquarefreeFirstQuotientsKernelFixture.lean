import PublicSquarefreeFirstQuotientsIngressFixture

open PrimeFieldTapeLedger PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicSquarefreeFirstQuotientsIngressFixture (checkpoint checkpoint_owned7 ports layout pos)

namespace PublicSquarefreeFirstQuotientsKernelFixture

set_option maxRecDepth 900000
set_option maxHeartbeats 0

private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def word (n k : Nat) : List Bool := (List.range n).map k.testBit
private def lane (q : PackedHead) (xs : List (ZMod 7)) : Bool :=
  decide (q.past=[] ∧ q.rest=paddedCoefficients xs)

private def observed (r : PublicSquarefreeFirstQuotients.Result) : Bool :=
  lane r.out.row.output [0,0,6,3,4,1] &&
    lane r.out.g [0,6,1] && lane r.z [1] && lane r.nextC [6,1] &&
    decide (r.out.x.past=[] ∧ r.out.x.rest=[] ∧
      r.out.b.past=[] ∧ r.out.b.rest=word 4 1) &&
    PublicSquarefreeGcd.idleWork r.out.work

private def seek (s : PublicSquarefreeFirstQuotients.State) (j k : Nat) :
    Nat → Option (Nat × Nat)
  | 0 => none
  | fuel+1 =>
    let next := (PublicSquarefreeFirstQuotients.tick s).1
    match s with
    | .ready r => if observed r then some (j,k) else none
    | .last _ q =>
      if j=0 && !(lane q [6,1]) then none
      else seek next (if j=0 then k-1 else j) (k+1) fuel
    | _ => seek next j (k+1) fuel

/-- Exact kernel replay of the entire physical continuation from
the independently checked owned checkpoint, including first c/y
readout before its lane is parked, and the intact y and f at exit. -/
theorem actual_first_action7 :
    seek (.prior (.ready checkpoint)) 0 0 7403=some (5087,7402) := by
  decide +kernel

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

private theorem ratio7 :
    ofDense ([0,6,1] : List (ZMod 7))*ofDense [6,1]=ofDense [0,1,5,1] := by
  simp only [dense_cons7,dense_nil7,mul_zero,add_zero,map_one,mul_one,map_zero,zero_add]
  have E : (C (6 : ZMod 7)+X)*(C 6+X)=C ((6 : ZMod 7)*6)+X*(C (6+6)+X) := by
    simp only [map_add,map_mul]
    ring
  simpa only [show (6 : ZMod 7)*6=1 by decide,show (6 : ZMod 7)+6=5 by decide, mul_assoc,map_one] using
    congrArg (fun q => (X : (ZMod 7)[X])*q) E

/-- Exact ownership and literal divisibility link the short test
to the same typed production continuation, not a bespoke executor. -/
theorem typed_first_action7 :
    ∃ r n, ChargedSegment PublicSquarefreeFirstQuotients.tick (.prior (.ready checkpoint)) (.ready r) [] n ∧
      PublicSquarefreeFirstQuotients.Outcome ports
        (ofDense ([0,6,1] : List (ZMod 7))) (ofDense [0,6,1]) (ofDense [0,1,5,1]) r := by
  have I : ChargedSegment PublicSquarefreeFirstQuotients.tick (.prior (.ready checkpoint))
      (PublicSquarefreeFirstQuotients.start checkpoint) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  have hdvd : ofDense ([0,6,1] : List (ZMod 7)) ∣ ofDense [0,1,5,1] := ⟨ofDense [6,1],ratio7.symm⟩
  have spent : ports.fixed.spentExponent=⟨ports.fixed.spentExponent.past,[]⟩ := rfl
  obtain ⟨r,n,H,O⟩ := PublicSquarefreeFirstQuotients.both_from_owned (p := 7) ports layout pos
    [0,6] [0,1,5] [0,6] (by simp) _ spent checkpoint.answer.g.rest 1
    checkpoint.answer.workspace.coefficient.rest hdvd dvd_rfl
  rw [← checkpoint_owned7] at H
  exact ⟨r,1+n,I.join H,O⟩

end PublicSquarefreeFirstQuotientsKernelFixture
