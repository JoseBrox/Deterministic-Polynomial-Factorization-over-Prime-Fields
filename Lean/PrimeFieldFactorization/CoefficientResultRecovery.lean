import PrimeFieldFactorization.RawCoefficientFraming

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive RecoveryPhase where
  | resultBack | resultCopy | sourceXBack | sourceYBack | ready

structure CoefficientRecovery where
  phase : RecoveryPhase
  sourceX : WordHead
  sourceY : WordHead
  result : WordHead
  sink : PackedHead

/-- Rewind the actual returned field word, append its bits and a separator to
the shared sink, and rewind both original input tapes. The retired result
tape remains mounted. No blanking or arbitrary assignment to a head occurs. -/
def recoveryTick (s : CoefficientRecovery) : CoefficientRecovery × List Bool :=
  match s.phase with
  | .resultBack =>
    match s.result.past with
    | [] => ({s with phase := .resultCopy},[])
    | b::bs => ({s with result := ⟨bs,b::s.result.rest⟩},[])
  | .resultCopy =>
    match s.result.rest with
    | [] => ({s with phase := .sourceXBack,sink := ⟨.sep::s.sink.past,[]⟩},[])
    | b::bs => ({s with result := s.result.advance b bs,sink := ⟨.data b::s.sink.past,[]⟩},[])
  | .sourceXBack =>
    match s.sourceX.past with
    | [] => ({s with phase := .sourceYBack},[])
    | b::bs => ({s with sourceX := ⟨bs,b::s.sourceX.rest⟩},[])
  | .sourceYBack =>
    match s.sourceY.past with
    | [] => ({s with phase := .ready},[])
    | b::bs => ({s with sourceY := ⟨bs,b::s.sourceY.rest⟩},[])
  | .ready => (s,[])

private theorem resultBackRun (s : CoefficientRecovery) (xs rs : List Bool) :
    execute recoveryTick (xs.length+1) {s with phase := .resultBack,result := ⟨xs,rs⟩} =
      ({s with phase := .resultCopy,result := ⟨[],xs.reverse++rs⟩},[]) := by
  induction xs generalizing rs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [recoveryTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem resultCopyRun (s : CoefficientRecovery) (pre bits : List Bool) (out : List PackedCell) :
    execute recoveryTick (bits.length+1)
      {s with phase := .resultCopy,result := ⟨pre,bits⟩,sink := ⟨out,[]⟩} =
      ({s with phase := .sourceXBack,result := ⟨bits.reverse++pre,[]⟩,sink := ⟨(packet bits).reverse++out,[]⟩},[]) := by
  induction bits generalizing pre out with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [recoveryTick,WordHead.advance,ih,List.nil_append]
    simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc]

private theorem xBackRun (s : CoefficientRecovery) (xs rs : List Bool) :
    execute recoveryTick (xs.length+1) {s with phase := .sourceXBack,sourceX := ⟨xs,rs⟩} =
      ({s with phase := .sourceYBack,sourceX := ⟨[],xs.reverse++rs⟩},[]) := by
  induction xs generalizing rs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [recoveryTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

private theorem yBackRun (s : CoefficientRecovery) (xs rs : List Bool) :
    execute recoveryTick (xs.length+1) {s with phase := .sourceYBack,sourceY := ⟨xs,rs⟩} =
      ({s with phase := .ready,sourceY := ⟨[],xs.reverse++rs⟩},[]) := by
  induction xs generalizing rs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [recoveryTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

/-- Recover exactly one actual return word and restore both source heads.
The sink is append-only during recovery and can retain earlier coefficients. -/
theorem recoveryRun (x y bits : List Bool) (out : List PackedCell) :
    execute recoveryTick (2*bits.length+x.length+y.length+4)
      ⟨.resultBack,⟨x.reverse,[]⟩,⟨y.reverse,[]⟩,⟨bits.reverse,[]⟩,⟨out,[]⟩⟩ =
      (⟨.ready,⟨[],x⟩,⟨[],y⟩,⟨bits.reverse,[]⟩,⟨(packet bits).reverse++out,[]⟩⟩,[]) := by
  let s : CoefficientRecovery :=
    ⟨.resultBack,⟨x.reverse,[]⟩,⟨y.reverse,[]⟩,⟨bits.reverse,[]⟩,⟨out,[]⟩⟩
  let a := {s with phase := .resultCopy,result := (⟨[],bits⟩ : WordHead)}
  let b := {a with phase := .sourceXBack,result := (⟨bits.reverse,[]⟩ : WordHead),sink := (⟨(packet bits).reverse++out,[]⟩ : PackedHead)}
  let c := {b with phase := .sourceYBack,sourceX := (⟨[],x⟩ : WordHead)}
  have A : execute recoveryTick (bits.length+1) s = (a,[]) := by
    simpa only [s,a,List.length_reverse,List.reverse_reverse,List.append_nil] using resultBackRun s bits.reverse []
  have B : execute recoveryTick (bits.length+1) a = (b,[]) := by
    simpa only [s,a,b,List.append_nil] using resultCopyRun a [] bits out
  have C : execute recoveryTick (x.length+1) b = (c,[]) := by
    simpa only [s,a,b,c,List.length_reverse,List.reverse_reverse,List.append_nil] using xBackRun b x.reverse []
  have D := yBackRun c y.reverse []
  rw [show 2*bits.length+x.length+y.length+4 =
    (bits.length+1)+((bits.length+1)+((x.length+1)+(y.length+1))) by omega]
  change execute recoveryTick _ s = _
  rw [execute_add,A]
  dsimp only
  rw [execute_add,B]
  dsimp only
  rw [execute_add,C]
  dsimp only
  simpa only [c,b,a,s,List.length_reverse,List.reverse_reverse,List.append_nil,List.nil_append] using D

end PrimeFieldTapeLedger.ReducedAddTape
