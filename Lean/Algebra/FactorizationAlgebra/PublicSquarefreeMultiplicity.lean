import FactorizationAlgebra.PublicSquarefreeBlockCodec
import FactorizationAlgebra.MountedToomFlatBaseWipeBits
import FactorizationAlgebra.PublicSquarefreeLayerFrame

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeMultiplicity


inductive Phase where
  | carry
  | back (phase : FlatBaseWipeLanePhase)

structure State where
  phase : Phase
  word : BaseBitPair

/-- Succession on an owned physical pair; the arithmetic head is not
the writer's row counter. Only the low carry run is visited. -/
def tick (s : State) : State × List Bool :=
  let p := s.word
  ((match s.phase with
    | .carry =>
      if (p false).current && (p true).current then
        ⟨.carry,wordBitMove p (wordBitCode false) .right⟩
      else ⟨.back .rewindStart,wordBitMove p (wordBitCode true) .right⟩
    | .back q =>
      let a := (flatBaseWipeLaneTick ⟨q,p⟩).1
      ⟨.back a.phase,a.pair⟩),[])

def carryCost : List Bool → Nat
  | true::xs => carryCost xs+2
  | _ => 4

private theorem back_exact (a : FlatBaseWipeLane) (n : ℕ) :
    execute tick n ⟨.back a.phase,a.pair⟩ =
      let q := execute flatBaseWipeLaneTick n a
      (⟨.back q.1.phase,q.1.pair⟩,q.2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    let s := (flatBaseWipeLaneTick a).1
    have H : tick ⟨.back a.phase,a.pair⟩ = (⟨.back s.phase,s.pair⟩,[]) := by cases a; rfl
    have E : flatBaseWipeLaneTick a = (s,[]) := rfl
    simp only [execute.eq_2,H,E,ih,List.nil_append]

private theorem finish (p : BaseBitPair) (past rs : List Bool)
    (V : WordBitView p ⟨true::past,rs⟩) :
    ∃ t, execute tick (past.length+3) ⟨.back .rewindStart,p⟩=(⟨.back .ready,t⟩,[]) ∧
      WordBitView t ⟨[],past.reverse++true::rs⟩ := by
  let l := wordBitKeep p .left
  have E : flatBaseWipeLaneTick ⟨.rewindStart,p⟩=(⟨.rewind,l⟩,[]) := rfl
  obtain ⟨t,T,R⟩ := wipeRewindScan l past rs true (wordBitView_moveLeft _ _ _ _ V)
  refine ⟨t,?_,R⟩
  rw [back_exact ⟨.rewindStart,p⟩,show past.length+3=past.length+2+1 by omega,execute.eq_2,E]
  dsimp only
  rw [T]
  rfl

theorem increment_exact (p : BaseBitPair) (ps rs : List Bool) (V : WordBitView p ⟨ps,rs⟩) :
    ∃ q, execute tick (carryCost rs+ps.length) ⟨.carry,p⟩=(⟨.back .ready,q⟩,[]) ∧
      WordBitView q ⟨[],ps.reverse++PublicSquarefreeBlockCodec.Counter.succBits rs⟩ := by
  induction rs generalizing p ps with
  | nil =>
    let z := wordBitMove p (wordBitCode true) .right
    have H : tick ⟨.carry,p⟩=(⟨.back .rewindStart,z⟩,[]) := by
      simp [tick,V.current false,wordBitRead,z]
    obtain ⟨q,T,R⟩ := finish z ps [] (wordBitView_writeRight _ _ _ V)
    refine ⟨q,?_,R⟩
    rw [show carryCost []+ps.length=ps.length+3+1 by unfold carryCost; omega,execute.eq_2,H]
    simp only [T,List.nil_append]
  | cons b rs ih =>
    cases b with
    | false =>
      let z := wordBitMove p (wordBitCode true) .right
      have H : tick ⟨.carry,p⟩=(⟨.back .rewindStart,z⟩,[]) := by
        simp [tick,V.current true,wordBitRead,wordBitCode,z]
      obtain ⟨q,T,R⟩ := finish z ps rs (wordBitView_writeRight _ _ _ V)
      refine ⟨q,?_,R⟩
      rw [show carryCost (false::rs)+ps.length=ps.length+3+1 by unfold carryCost; omega,execute.eq_2,H]
      simp only [T,List.nil_append]
    | true =>
      let z := wordBitMove p (wordBitCode false) .right
      have H : tick ⟨.carry,p⟩=(⟨.carry,z⟩,[]) := by
        simp [tick,V.current false,V.current true,wordBitRead,wordBitCode,z]
      obtain ⟨q,T,R⟩ := ih z (false::ps) (wordBitView_writeRight _ _ _ V)
      refine ⟨q,?_,?_⟩
      rw [show carryCost (true::rs)+ps.length=carryCost rs+(false::ps).length+1 by
        simp only [carryCost,List.length_cons]; omega,execute.eq_2,H]
      · simp only [T,List.nil_append]
      · simpa only [PublicSquarefreeBlockCodec.Counter.succBits,List.reverse_cons,List.append_assoc,
          List.singleton_append] using R

inductive CopyPhase where
  | issue
  | backSource (phase : FlatBaseWipeLanePhase)
  | backPacket
  | ready
  | bad

structure Copy where
  phase : CopyPhase
  word : BaseBitPair
  dest : PackedHead

/-- Pack the actual live pair only when there is a block to emit.
The packed lane and the pair are both rewound before the old writer. -/
def copyTick (s : Copy) : Copy × List Bool :=
  match s.phase with
  | .issue =>
    match s.dest.rest with
    | _::_ => ({s with phase := .bad},[])
    | [] =>
      if (s.word false).current then
        (⟨.issue,wordBitKeep s.word .right,⟨.data (s.word true).current::s.dest.past,[]⟩⟩,[])
      else if s.dest.past.isEmpty then ({s with phase := .bad},[])
        else (⟨.backSource .rewindStart,s.word,⟨.sep::s.dest.past,[]⟩⟩,[])
  | .backSource .ready => ({s with phase := .backPacket},[])
  | .backSource phase =>
    let z := (flatBaseWipeLaneTick ⟨phase,s.word⟩).1
    (⟨.backSource z.phase,z.pair,s.dest⟩,[])
  | .backPacket =>
    match s.dest.past with
    | [] => ({s with phase := .ready},[])
    | a::as => ({s with dest := ⟨as,a::s.dest.rest⟩},[])
  | .ready | .bad => (s,[])

private theorem copy_forward (p : BaseBitPair) (past rs : List Bool) (out : List PackedCell)
    (V : WordBitView p ⟨past,rs⟩) :
    ∃ q, execute copyTick rs.length ⟨.issue,p,⟨out,[]⟩⟩ =
      (⟨.issue,q,⟨rs.reverse.map PackedCell.data++out,[]⟩⟩,[]) ∧
      WordBitView q ⟨rs.reverse++past,[]⟩ := by
  induction rs generalizing p past out with
  | nil => exact ⟨p,rfl,V⟩
  | cons a rs ih =>
    let q := wordBitKeep p .right
    have hc : (p false).current=true := V.current false
    have hb : (p true).current=a := V.current true
    have H : copyTick ⟨.issue,p,⟨out,[]⟩⟩=(⟨.issue,q,⟨.data a::out,[]⟩⟩,[]) := by
      simp [copyTick,hc,hb,q]
    obtain ⟨r,R,W⟩ := ih q (a::past) (.data a::out) (wordBitView_gather _ _ _ _ V)
    exact ⟨r,by simp only [List.length_cons,execute.eq_2,H,R,List.nil_append,List.reverse_cons,
      List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append],
      by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using W⟩

private def copyReady (a : FlatBaseWipeLane) : Bool :=
  match a.phase with | .ready => true | _ => false

private theorem restore_source (q : BaseBitPair) (ps : List Bool) (dest : PackedHead)
    (V : WordBitView q ⟨ps,[]⟩) :
    ∃ r, WordBitView r ⟨[],ps.reverse⟩ ∧
      ChargedSegment copyTick ⟨.backSource .rewindStart,q,dest⟩ ⟨.backPacket,r,dest⟩ [] (ps.length+2+1) := by
  obtain ⟨r,E,R⟩ := flatBaseWipeRewindRun q ps V
  refine ⟨r,R,?_⟩
  refine PublicSquarefreeLayerFrame.relayCharged flatBaseWipeLaneTick copyReady
    (fun s => Copy.mk (.backSource s.phase) s.pair dest) (fun s => ⟨.backPacket,s.pair,dest⟩)
    ?_ ?_ ?_ _ _ ⟨.ready,r⟩ [] E rfl
  all_goals
    rintro ⟨phase,p⟩ H
    cases phase <;> first | rfl | cases H

private theorem restore_packet (p : BaseBitPair) (ps rs : List PackedCell) :
    execute copyTick (ps.length+1) ⟨.backPacket,p,⟨ps,rs⟩⟩ =
      (⟨.ready,p,⟨[],ps.reverse++rs⟩⟩,[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons a ps ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute copyTick (ps.length+1) ⟨.backPacket,p,⟨ps,a::rs⟩⟩
      ; (e.1,[]++e.2)) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

def copyCost (n : ℕ) := n+1+(n+2+1)+(n+2)

theorem copy_exact (p : BaseBitPair) (bs : List Bool) (ne : bs≠[])
    (V : WordBitView p ⟨[],bs⟩) :
    ∃ q, WordBitView q ⟨[],bs⟩ ∧
      ChargedSegment copyTick ⟨.issue,p,⟨[],[]⟩⟩
        ⟨.ready,q,⟨[],packet bs⟩⟩ [] (copyCost bs.length) := by
  obtain ⟨q,E,W⟩ := copy_forward p [] bs [] V
  simp only [List.append_nil] at E W
  let ps := bs.reverse.map PackedCell.data
  have hp : ps.isEmpty=false := by simp [ps,ne]
  have hc : (q false).current=false := W.current false
  have sep : copyTick ⟨.issue,q,⟨ps,[]⟩⟩=(⟨.backSource .rewindStart,q,⟨.sep::ps,[]⟩⟩,[]) :=
    by simp [copyTick,hc,hp]
  have F : ChargedSegment copyTick ⟨.issue,p,⟨[],[]⟩⟩ ⟨.issue,q,⟨ps,[]⟩⟩ [] bs.length :=
    ⟨_,Nat.le_refl _,E⟩
  have S : ChargedSegment copyTick ⟨.issue,q,⟨ps,[]⟩⟩
      ⟨.backSource .rewindStart,q,⟨.sep::ps,[]⟩⟩ [] 1 :=
    ⟨1,by decide,by simp [execute,sep]⟩
  obtain ⟨r,R,B⟩ := restore_source q bs.reverse ⟨.sep::ps,[]⟩ W
  simp only [List.reverse_reverse,List.length_reverse] at R B
  have L : (.sep::ps : List PackedCell).length+1=bs.length+2 := by simp [ps]
  have T := restore_packet r (.sep::ps) []
  rw [L] at T
  have O : ChargedSegment copyTick ⟨.backPacket,r,⟨.sep::ps,[]⟩⟩
      ⟨.ready,r,⟨[],packet bs⟩⟩ [] (bs.length+2) := by
    refine ⟨_,Nat.le_refl _,?_⟩
    simpa [ps,packet,List.reverse_cons,List.map_reverse] using T
  exact ⟨r,R,by simpa only [copyCost,List.nil_append] using ((F.join S).join B).join O⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeMultiplicity
