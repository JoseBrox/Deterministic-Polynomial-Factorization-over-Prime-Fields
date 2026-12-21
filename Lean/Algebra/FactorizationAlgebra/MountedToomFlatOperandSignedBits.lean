import FactorizationAlgebra.MountedToomFlatOperandIngressBits
import PrimeFieldFactorization.SignedContributionBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Literal operand-delay side slot (not an interpolation row delay).
The scratch loan is the preceding side slot. -/
def flatOperandDelayRole {k : Nat} (a : ToomRoleLayout k) : ToomGlobalRole k :=
  a (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) (2 : Fin 9)))

/-- The selected left point varies with the real site counter. The
two existing operand scratch/delay coordinates do not move in layout. -/
def flatOperandSignedRoles {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    SignedBitPorts (ToomGlobalRole k) :=
  ⟨flatFanRole a (.left i),flatOperandDelayRole a,flatOperandRole a 2⟩

private theorem signedRoleAD {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    (flatOperandSignedRoles a i).accumulator ≠ (flatOperandSignedRoles a i).delay := by
  intro H
  have E := congrArg Fin.val (Sum.inr.inj (a.injective H))
  change i.val = toomStackSlots k+toomPointCount k+2 at E
  have := i.isLt
  omega

private theorem signedRoleAS {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    (flatOperandSignedRoles a i).accumulator ≠ (flatOperandSignedRoles a i).sample := by
  intro H
  have E := congrArg Fin.val (Sum.inr.inj (a.injective H))
  change i.val = toomStackSlots k+toomPointCount k+1 at E
  have := i.isLt
  omega

private theorem signedRoleDS {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    (flatOperandSignedRoles a i).delay ≠ (flatOperandSignedRoles a i).sample := by
  intro H
  have E := congrArg Fin.val (Sum.inr.inj (a.injective H))
  change toomStackSlots k+toomPointCount k+2 = toomStackSlots k+toomPointCount k+1 at E
  omega

structure FlatOperandSignedBody (k : Nat) where
  phase : SignedBitPhase 1
  site : Fin (toomPointCount k)
  layout : ToomRoleLayout k
  bank : ToomGlobalRole k → Bool → ContinuationBitTape
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

def flatOperandSignedRead {k : Nat} (s : FlatOperandSignedBody k) : SignedBitState 1 :=
  let r := flatOperandSignedRoles s.layout s.site
  ⟨s.phase,⟨s.bank r.accumulator,s.bank r.delay,s.bank r.sample⟩⟩

private def operandSignedWrite {k : Nat} (s : FlatOperandSignedBody k) (t : SignedBitState 1) :
    FlatOperandSignedBody k :=
  let r := flatOperandSignedRoles s.layout s.site
  {s with phase := t.phase,bank := fun j =>
    if j=r.accumulator then t.ports.accumulator
    else if j=r.delay then t.ports.delay
    else if j=r.sample then t.ports.sample else s.bank j}

private theorem signedReadWrite {k : Nat} (s : FlatOperandSignedBody k) (t : SignedBitState 1) :
    flatOperandSignedRead (operandSignedWrite s t) = t := by
  rcases t with ⟨p,⟨a,d,y⟩⟩
  simp only [flatOperandSignedRead,operandSignedWrite,ite_true,Ne.symm (signedRoleAD s.layout s.site),
    Ne.symm (signedRoleAS s.layout s.site),Ne.symm (signedRoleDS s.layout s.site),ite_false]

private theorem signedWriteRead {k : Nat} (s : FlatOperandSignedBody k) :
    operandSignedWrite s (flatOperandSignedRead s) = s := by
  let r := flatOperandSignedRoles s.layout s.site
  have V (j : ToomGlobalRole k) :
      (operandSignedWrite s (flatOperandSignedRead s)).bank j = s.bank j := by
    change (if j=r.accumulator then s.bank r.accumulator else if j=r.delay then s.bank r.delay
      else if j=r.sample then s.bank r.sample else s.bank j) = _
    split <;> try simp_all only
    split <;> try simp_all only
    split <;> simp_all only
  cases s
  simp only [operandSignedWrite,flatOperandSignedRead]
  congr 1
  exact funext V

/-- Exactly the existing scanned-bit signed step, applied to the three
selected physical pairs with one write authority for each pair. -/
def flatOperandSignedBodyTick {k : Nat} (s : FlatOperandSignedBody k) :
    FlatOperandSignedBody k × List Bool :=
  let t := signedBitTick (flatOperandSignedRead s)
  (operandSignedWrite s t.1,t.2)

private theorem flatSignedBodyProject {k : Nat} (s : FlatOperandSignedBody k) (n : Nat) :
    let t := execute flatOperandSignedBodyTick n s
    (flatOperandSignedRead t.1,t.2) = execute signedBitTick n (flatOperandSignedRead s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let u := (flatOperandSignedBodyTick s).1
    have H : flatOperandSignedRead u = (signedBitTick (flatOperandSignedRead s)).1 := signedReadWrite _ _
    have G := ih u
    rw [H] at G
    have X := congrArg Prod.fst G
    have Y := congrArg Prod.snd G
    dsimp only at X Y
    simp only [execute.eq_2]
    change (flatOperandSignedRead (execute flatOperandSignedBodyTick n u).1,_ ++
      (execute flatOperandSignedBodyTick n u).2) = _
    rw [X,Y]
    rfl

inductive FlatOperandSignedStage where
  | issue | work | next

structure FlatOperandSignedState (k : Nat) where
  stage : FlatOperandSignedStage
  body : FlatOperandSignedBody k

private def flatSignedDone {k : Nat} (s : FlatOperandSignedBody k) : Bool :=
  match s.phase with | .ready => true | _ => false

def flatOperandSignedTick {k : Nat} (s : FlatOperandSignedState k) :
    FlatOperandSignedState k × List Bool :=
  match s.stage with
  | .issue => (⟨.work,{s.body with phase := .scan (fixedCarryZero 1)}⟩,[])
  | .work =>
    if flatSignedDone s.body then (⟨.next,s.body⟩,[])
    else let t := flatOperandSignedBodyTick s.body; (⟨.work,t.1⟩,t.2)
  | .next => (s,[])

/-- Reinterpret the same physical bank at the verified operand-site
boundary. The paid issue step enters signed control; no new tape is mounted. -/
def flatOperandSignedEnter {k : Nat} (s : FlatOperandBitState k) (i : Fin (toomPointCount k)) :
    Option (FlatOperandSignedState k) :=
  match s.phase with
  | .site => some ⟨.issue,⟨.scan (fixedCarryZero 1),i,s.layout,s.bank,s.stack,s.depth⟩⟩
  | _ => none

structure FlatOperandSignedPreserved {k : Nat} (a b : FlatOperandSignedBody k) : Prop where
  site : b.site = a.site
  layout : b.layout = a.layout
  stack : b.stack = a.stack
  depth : b.depth = a.depth
  other : let r := flatOperandSignedRoles a.layout a.site
    ∀ j, j ≠ r.accumulator → j ≠ r.delay → j ≠ r.sample → b.bank j = a.bank j

private theorem signedBodyFrame {k : Nat} (s : FlatOperandSignedBody k) (t : SignedBitState 1) :
    FlatOperandSignedPreserved s (operandSignedWrite s t) := by
  refine ⟨rfl,rfl,rfl,rfl,fun j A D S => ?_⟩
  simp only [operandSignedWrite,ite_eq_right A,ite_eq_right D,ite_eq_right S]

private theorem flatSignedOneFrame {k : Nat} (s : FlatOperandSignedState k) :
    FlatOperandSignedPreserved s.body (flatOperandSignedTick s).1.body := by
  rcases s with ⟨p,b⟩
  cases p with
  | issue | next => exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
  | work =>
    cases E : flatSignedDone b with
    | false => simpa only [flatOperandSignedTick,E,Bool.false_eq_true,ite_false,flatOperandSignedBodyTick]
        using (signedBodyFrame b (signedBitTick (flatOperandSignedRead b)).1)
    | true => simp only [flatOperandSignedTick,E,ite_true]; exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩

theorem flatOperandSignedPreserved {k : Nat} (s : FlatOperandSignedState k) (n : Nat) :
    FlatOperandSignedPreserved s.body (execute flatOperandSignedTick n s).1.body := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    let u := (flatOperandSignedTick s).1
    have P := flatSignedOneFrame s
    have Q := ih u
    refine ⟨Q.site.trans P.site,Q.layout.trans P.layout,Q.stack.trans P.stack,Q.depth.trans P.depth,
      fun j A D Y => ?_⟩
    exact (Q.other j (by rw [P.layout,P.site]; exact A) (by rw [P.layout,P.site]; exact D)
      (by rw [P.layout,P.site]; exact Y)).trans (P.other j A D Y)

private theorem signedBodyIdle {k : Nat} (s : FlatOperandSignedBody k) (H : flatSignedDone s = true) :
    flatOperandSignedBodyTick s = (s,[]) := by
  have E : s.phase = .ready := by
    rcases s with ⟨p,_,_,_,_,_⟩
    cases p <;> first | rfl | contradiction
  have K : signedBitTick (flatOperandSignedRead s) = (flatOperandSignedRead s,[]) := by
    rcases s with ⟨p,_,_,_,_,_⟩
    change p = .ready at E
    subst p
    rfl
  simp only [flatOperandSignedBodyTick,K,signedWriteRead]

private theorem signedBodyRoute {k : Nat} (s t : FlatOperandSignedBody k) (n : Nat)
    (Run : execute flatOperandSignedBodyTick n s = (t,[])) (H : flatSignedDone t = true) :
    ChargedSegment flatOperandSignedTick ⟨.work,s⟩ ⟨.next,t⟩ [] (n+1) :=
  toomChargedRoute flatOperandSignedBodyTick flatOperandSignedTick flatSignedDone
    (fun s => ⟨.work,s⟩) (fun s => ⟨.next,s⟩) signedBodyIdle
    (fun a h => by simp only [flatOperandSignedTick,h,Bool.false_eq_true,ite_false])
    (fun a h => by simp only [flatOperandSignedTick,h,ite_true]) Run H


/-- The selected coordinate is replaced by the actual written word.
All other logical point words remain exactly the incoming ones. -/
def flatOperandSignedReplace {k : Nat} (points : ToomPoints k) (i : Fin (toomPointCount k))
    (word : WordHead) : ToomPoints k := fun j => if j=i then word else points j

private def operandSignedSite {k : Nat} (hk : 0 < k) (i : Fin (toomPointCount k+1))
    (p : ToomPoints k) (ports : ToomOperandPorts) (scratch delay : WordHead) : ToomOperandState k :=
  .site ⟨0,hk⟩ i p ports scratch delay

private def operandSignedAdd {k : Nat} (hk : 0 < k) (i : Fin (toomPointCount k))
    (p : ToomPoints k) (ports : ToomOperandPorts) (q : SignedContributionState 1) : ToomOperandState k :=
  -- At the actual first limb, the reference factor at site i is i^0=1,
  -- including site zero. The type checks against the original factor.
  .add ⟨0,hk⟩ i (fun j => p j.val) ports q

private def operandSignedNext {k : Nat} (hk : 0 < k) (i : Fin (toomPointCount k))
    (p : ToomPoints k) (ports : ToomOperandPorts) (q : SignedContributionState 1) : ToomOperandState k :=
  operandSignedSite hk ⟨i.val+1,by have := i.isLt; omega⟩
    (flatOperandSignedReplace p i q.accumulator) ports q.sample q.delay

private def operandSignedDone (q : SignedContributionState 1) : Bool :=
  match q.phase with | .ready => true | _ => false

private theorem refSignedIssue {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (i : Fin (toomPointCount k))
    (p : ToomPoints k) (ports : ToomOperandPorts) (delay sample : List Bool)
    (acc : List Bool) (A : p i = ⟨[],acc⟩) :
    toomFlatTick hk (flatFirstOperandRef a stack marks hold parking
      (operandSignedSite hk ⟨i.val,by have := i.isLt; omega⟩ p ports ⟨[],sample⟩ ⟨[],delay⟩)) =
      (flatFirstOperandRef a stack marks hold parking
        (operandSignedAdd hk i p ports (fixedContributionInput 1 acc delay sample)),[]) := by
  let view := flatFirstOperandRef a stack marks hold parking
  change (let t := toomOperandTick (operandSignedSite hk ⟨i.val,by have := i.isLt; omega⟩ p ports
    ⟨[],sample⟩ ⟨[],delay⟩); (view t.1,t.2)) = _
  simp only [operandSignedSite,toomOperandTick,dite_eq_left i.isLt,operandSignedAdd,fixedContributionInput,A,view]
  rfl

private theorem refSignedWork {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (i : Fin (toomPointCount k))
    (p : ToomPoints k) (ports : ToomOperandPorts) (q : SignedContributionState 1)
    (H : operandSignedDone q = false) :
    toomFlatTick hk (flatFirstOperandRef a stack marks hold parking (operandSignedAdd hk i p ports q)) =
      (flatFirstOperandRef a stack marks hold parking
        (operandSignedAdd hk i p ports (fixedContributionTick q).1),(fixedContributionTick q).2) := by
  rcases q with ⟨r,x,d,y⟩
  cases r
  · rfl
  · rfl
  · contradiction

private theorem refSignedDone {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (i : Fin (toomPointCount k))
    (p : ToomPoints k) (ports : ToomOperandPorts) (q : SignedContributionState 1)
    (H : operandSignedDone q = true) :
    toomFlatTick hk (flatFirstOperandRef a stack marks hold parking (operandSignedAdd hk i p ports q)) =
      (flatFirstOperandRef a stack marks hold parking (operandSignedNext hk i p ports q),[]) := by
  rcases q with ⟨r,x,d,y⟩
  cases r
  · contradiction
  · contradiction
  · rfl

private theorem signedRefIdle (q : SignedContributionState 1) (H : operandSignedDone q = true) :
    fixedContributionTick q = (q,[]) := by
  rcases q with ⟨r,x,d,y⟩
  cases r <;> first | rfl | contradiction

private theorem signedBitPhaseReady {t : SignedBitState 1} {x d y : WordHead}
    (V : SignedBitView t ⟨.ready,x,d,y⟩) : t.phase = .ready := V.phase

/-- A real first-limb site activation at the actual chosen left point.
The shared signed step acts on the mounted selected point, the existing
operand delay, and the same scratch returned by the operand copy. -/
theorem mountedToomFlatOperandSignedBits {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatOperandBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (i : Fin (toomPointCount k))
    (p : ToomPoints k) (ports : ToomOperandPorts) (acc delay sample : List Bool)
    (H : s.phase = .site) (A : p i = ⟨[],acc⟩)
    (X : WordBitView (s.bank (flatOperandSignedRoles s.layout i).accumulator) ⟨[],acc⟩)
    (D : WordBitView (s.bank (flatOperandSignedRoles s.layout i).delay) ⟨[],delay⟩)
    (Y : WordBitView (s.bank (flatOperandSignedRoles s.layout i).sample) ⟨[],sample⟩)
    (S : ContinuationBitView (toomContinuationCodec k) s.stack stack)
    (U : ContinuationBitView toomDepthBitCodec s.depth marks)
    (L : 0 < acc.length) (Space : delay.length+sample.length ≤ acc.length)
    (lo : -((2:Int)^(acc.length-1)) ≤ signedWordValue acc+1*(represented id sample : Int)*2^delay.length)
    (hi : signedWordValue acc+1*(represented id sample : Int)*2^delay.length <
      (2:Int)^(acc.length-1)) :
    ∃ start out result, flatOperandSignedEnter s i = some start ∧ start.body.bank = s.bank ∧
      ChargedSegment flatOperandSignedTick start out [] (4*acc.length+6) ∧ out.stage = .next ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstOperandRef s.layout stack marks hold parking
          (operandSignedSite hk ⟨i.val,by have := i.isLt; omega⟩ p ports ⟨[],sample⟩ ⟨[],delay⟩))
        (flatFirstOperandRef s.layout stack marks hold parking
          (operandSignedNext hk i p ports ⟨.ready,⟨[],result⟩,⟨[],delay⟩,⟨[],sample⟩⟩))
        [] (2*acc.length+4) ∧
      result.length = acc.length ∧
      signedWordValue result = signedWordValue acc+1*(represented id sample : Int)*2^delay.length ∧
      SignedBitView (flatOperandSignedRead out.body) ⟨.ready,⟨[],result⟩,⟨[],delay⟩,⟨[],sample⟩⟩ ∧
      FlatOperandSignedPreserved start.body out.body ∧
      ContinuationBitView (toomContinuationCodec k) out.body.stack stack ∧
      ContinuationBitView toomDepthBitCodec out.body.depth marks := by
  let body : FlatOperandSignedBody k := ⟨.scan (fixedCarryZero 1),i,s.layout,s.bank,s.stack,s.depth⟩
  let start : FlatOperandSignedState k := ⟨.issue,body⟩
  obtain ⟨result,Len,Val,Run⟩ := mountedSignedContribution 1 acc delay sample L Space lo hi
  let endWord : SignedContributionState 1 := ⟨.ready,⟨[],result⟩,⟨[],delay⟩,⟨[],sample⟩⟩
  have StartView : SignedBitView (flatOperandSignedRead body) (fixedContributionInput 1 acc delay sample) :=
    ⟨rfl,X,D,Y⟩
  obtain ⟨t,tape,Tariff,RunTape,V⟩ := signedBitExecute (2*acc.length+2) _ endWord _ StartView Run
  let ready := (execute flatOperandSignedBodyTick t body).1
  have Project := flatSignedBodyProject body t
  rw [RunTape] at Project
  have ReadyRead : flatOperandSignedRead ready = tape := congrArg Prod.fst Project
  have Silence : (execute flatOperandSignedBodyTick t body).2 = [] := congrArg Prod.snd Project
  have ReadyRun : execute flatOperandSignedBodyTick t body = (ready,[]) := Prod.ext rfl Silence
  rw [← ReadyRead] at V
  have Ready : flatSignedDone ready = true := by
    have Q : ready.phase = .ready := signedBitPhaseReady V
    simp only [flatSignedDone,Q]
  have Gate : ChargedSegment flatOperandSignedTick start ⟨.work,body⟩ [] 1 := ⟨1,by omega,rfl⟩
  have Whole := Gate.join (signedBodyRoute body ready t ReadyRun Ready)
  obtain ⟨time,Le,Tape⟩ := Whole
  have P := flatOperandSignedPreserved start time
  rw [Tape] at P
  let stay := fun q => flatFirstOperandRef s.layout stack marks hold parking (operandSignedAdd hk i p ports q)
  let exit := fun q => flatFirstOperandRef s.layout stack marks hold parking (operandSignedNext hk i p ports q)
  let refStart := flatFirstOperandRef s.layout stack marks hold parking
    (operandSignedSite hk ⟨i.val,by have := i.isLt; omega⟩ p ports ⟨[],sample⟩ ⟨[],delay⟩)
  have RefGate : ChargedSegment (toomFlatTick hk) refStart (stay (fixedContributionInput 1 acc delay sample)) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.nil_append,refStart,stay,
      refSignedIssue hk s.layout stack marks hold parking i p ports delay sample acc A]⟩
  have RefCore := toomChargedRoute fixedContributionTick (toomFlatTick hk) operandSignedDone stay exit
    signedRefIdle (refSignedWork hk s.layout stack marks hold parking i p ports)
    (refSignedDone hk s.layout stack marks hold parking i p ports) Run (rfl : operandSignedDone endWord = true)
  obtain ⟨r,RL,R⟩ := RefGate.join RefCore
  exact ⟨start,⟨.next,ready⟩,result,by simp only [flatOperandSignedEnter,H,start,body],rfl,⟨time,by omega,Tape⟩,
    rfl,⟨r,by omega,R⟩,Len,Val,V,P,by rw [P.stack]; exact S,by rw [P.depth]; exact U⟩


private def signedFirstHold {B : Type} {k : Nat} (right extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) : ToomLeftHold B k :=
  ⟨fixed.workspace,right,fun i => w.ports (.right i),fixed.products,
    ⟨fun i => w.ports (.delay i),w.ports .accumulator,extent,fixed.divScratch,fixed.output⟩⟩

def flatOperandFirstPoint {k : Nat} (hk : 0 < k) : Fin (toomPointCount k) :=
  ⟨0,by unfold toomPointCount; omega⟩

def flatOperandFirstSignedValue (w k : Nat) (sample : List Bool) : List Bool :=
  canonicalBits (toomPointWidth w k) (represented id sample)

private theorem flatFirstSignedValue_exact (q : Nat) (sample : List Bool)
    (H : represented id sample < 2^q) :
    represented id (canonicalBits q (represented id sample)) = represented id sample := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read q (represented id sample) 0 0 H (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

def flatOperandFirstSignedNextRef {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (z : ToomRoleStack k) (marks : List Unit)
    (src ruler : List Bool) (right extent : WordHead) (fixed : ToomRawFixed B k) : ToomFlatState B k :=
  let w := flatFanPreparedState (k := k) ruler
  let c := flatOperandPreparedWindow ruler src
  let bits := flatOperandFirstSignedValue ruler.length k c.chunk.rest
  flatFirstOperandRef a z marks (signedFirstHold right extent fixed w) fixed.parking
    (operandSignedNext hk (flatOperandFirstPoint hk) (fun i => w.ports (.left i))
      ⟨c.product,c.width⟩ ⟨.ready,⟨[],bits⟩,⟨[],[]⟩,c.chunk⟩)

/-- Complete paid first-window-to-first-signed-site bridge. The initial
point is the literal zero word made by the mounted fan, and the sample
is the actual first window. The sign-range proof is derived from their
real widths, not supplied by the caller. -/
theorem mountedToomFlatFirstOperandSignedBits {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatOperandBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (src ruler : List Bool) (right extent : WordHead) (fixed : ToomRawFixed B k)
    (H : s.phase = .site) (E : fixed.opDelay = ⟨[],[]⟩)
    (A : WordBitView (s.bank (flatFanRole s.layout (.left (flatOperandFirstPoint hk))))
      (⟨[],List.replicate (toomPointWidth ruler.length k) false⟩ : WordHead))
    (D : WordBitView (s.bank (flatOperandDelayRole s.layout)) fixed.opDelay)
    (Y : WordBitView (s.bank (flatOperandRole s.layout 2)) (flatOperandPreparedWindow ruler src).chunk)
    (S : ContinuationBitView (toomContinuationCodec k) s.stack stack)
    (U : ContinuationBitView toomDepthBitCodec s.depth marks) :
    let q := toomPointWidth ruler.length k
    let sample := (flatOperandPreparedWindow ruler src).chunk.rest
    let value := flatOperandFirstSignedValue ruler.length k sample
    ∃ start out, flatOperandSignedEnter s (flatOperandFirstPoint hk) = some start ∧
      start.body.bank = s.bank ∧
      ChargedSegment flatOperandSignedTick start out [] (4*q+6) ∧ out.stage = .next ∧
      ChargedSegment (toomFlatTick hk)
        (flatOperandFirstSiteRef hk s.layout stack marks src ruler right extent fixed)
        (flatOperandFirstSignedNextRef hk s.layout stack marks src ruler right extent fixed)
        [] (2*q+4) ∧
      SignedBitView (flatOperandSignedRead out.body) ⟨.ready,⟨[],value⟩,⟨[],[]⟩,⟨[],sample⟩⟩ ∧
      FlatOperandSignedPreserved start.body out.body ∧
      ContinuationBitView (toomContinuationCodec k) out.body.stack stack ∧
      ContinuationBitView toomDepthBitCodec out.body.depth marks := by
  intro q sample value
  let w := flatFanPreparedState (k := k) ruler
  let i := flatOperandFirstPoint hk
  let p (j : Fin (toomPointCount k)) := w.ports (.left j)
  let c := flatOperandPreparedWindow ruler src
  let args : ToomOperandPorts := ⟨c.product,c.width⟩
  let acc := List.replicate q false
  let hold := signedFirstHold right extent fixed w
  have P : p i = ⟨[],acc⟩ := (flatFanPreparedWidths ruler i).1
  have D' : WordBitView (s.bank (flatOperandSignedRoles s.layout i).delay) ⟨[],[]⟩ := E ▸ D
  have Pos : 0 < toomSlack k := by unfold toomSlack; exact Nat.mul_pos hk (by omega)
  have Le : ruler.length ≤ q-1 := by unfold q toomPointWidth; omega
  have Len : sample.length = ruler.length := paddedWindowLength _ _
  have W : 0 < acc.length := by simp only [acc,List.length_replicate,q,toomPointWidth]; omega
  have Space : ([] : List Bool).length + sample.length ≤ acc.length := by
    simp only [List.length_nil,Nat.zero_add,Len,acc,List.length_replicate]
    omega
  have Small : represented id sample < 2^(q-1) := by
    have B := represented_lt id sample
    rw [Len] at B
    exact B.trans_le (Nat.pow_le_pow_right (by decide) Le)
  have Small' : represented id sample < 2^q :=
    Small.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have Bound : signedWordValue acc+1*(represented id sample : Int)*2^(([] : List Bool).length) =
      (represented id sample : Int) := by
    simp only [acc,signedZeroBits,List.length_nil,pow_zero,Int.one_mul,Int.mul_one,Int.zero_add]
  have Lo : -((2:Int)^(acc.length-1)) ≤ signedWordValue acc+1*(represented id sample : Int)*
      2^(([] : List Bool).length) := by
    rw [Bound]
    have N : 0 ≤ (2:Int)^(acc.length-1) := by positivity
    exact (by omega : -((2:Int)^(acc.length-1)) ≤ 0).trans (Int.natCast_nonneg _)
  have Hi : signedWordValue acc+1*(represented id sample : Int)*2^(([] : List Bool).length) <
      (2:Int)^(acc.length-1) := by
    rw [Bound]
    simp only [acc,List.length_replicate]
    exact_mod_cast Small
  obtain ⟨start,out,result,I,Same,Run,Stage,Ref,RLen,V,VBits,Keep,Stack,Depth⟩ :=
    mountedToomFlatOperandSignedBits hk s stack marks hold fixed.parking i p args acc [] sample
      H P A D' Y S U W Space Lo Hi
  rw [Bound] at V
  have Nonneg : 0 ≤ signedWordValue result := V.ge.trans' (Int.natCast_nonneg _)
  have Eq : result = value := by
    apply sameBits
    · rw [RLen]
      simp only [value,flatOperandFirstSignedValue,canonicalBits_length,acc,List.length_replicate,q]
    · have R : represented id result = represented id sample := by
        exact_mod_cast (signedWordNonnegative result Nonneg).symm.trans V
      exact R.trans (flatFirstSignedValue_exact q sample Small').symm
  rw [Eq] at Ref VBits
  have Q : acc.length = q := List.length_replicate
  rw [Q] at Ref Run
  have ERef : ChargedSegment (toomFlatTick hk)
      (flatOperandFirstSiteRef hk s.layout stack marks src ruler right extent fixed)
      (flatOperandFirstSignedNextRef hk s.layout stack marks src ruler right extent fixed)
      [] (2*q+4) := by
    unfold flatOperandFirstSiteRef flatOperandFirstSignedNextRef
    change ChargedSegment (toomFlatTick hk)
      (flatFirstOperandRef s.layout stack marks hold fixed.parking
        (operandSignedSite hk ⟨i.val,by have := i.isLt; omega⟩ p args ⟨[],sample⟩ fixed.opDelay))
      (flatFirstOperandRef s.layout stack marks hold fixed.parking
        (operandSignedNext hk i p args ⟨.ready,⟨[],value⟩,⟨[],[]⟩,⟨[],sample⟩⟩))
      [] (2*q+4)
    rw [E]
    exact Ref
  exact ⟨start,out,I,Same,Run,Stage,ERef,VBits,Keep,Stack,Depth⟩


private def operandDelaySlot (k : Nat) : Fin (toomRoleLoanCount k) :=
  Fin.natAdd (toomStackSlots k+toomPointCount k) (2 : Fin 9)

/-- The loan view used by the actual width-prepare state supplies the
original physical operand-delay pair. This is not a blank remount. -/
theorem flatOperandDelayInstalled {B : Type} {k : Nat} (hk : 0 < k)
    (h : ToomCutoffHold B k) (marks : List Unit) (left : WordHead) :
    ∃ targets fixed,
      toomFlatTick hk (flatCutoffRef h marks ⟨.ready false,left⟩) =
        (flatRawLeftRef h.layout h.stack marks targets fixed (flatRawLeftInitialWord hk h left),[]) ∧
      fixed.opDelay = flatCutoffWords h left (flatOperandDelayRole h.layout) := by
  let raw (j : Fin 3) : WordHead :=
    match j.val with | 0 => left | 1 => h.right | _ => h.product
  let f : ToomPhysicalPorts k := Sum.elim raw h.bank.2
  let points := toomRolePointBank f
  let p := toomRolePending f
  let fixed : ToomRawFixed B k :=
    ⟨h.bank.1,points.product,p.rails.scratch,p.rails.delay,p.finish.scratch,h.product,toomRoleParking f,[]⟩
  let targets : ToomRawTarget k → WordHead :=
    fun | .left i => points.left i | .right i => points.right i
        | .delay i => p.finish.delays i | .accumulator => p.finish.accumulator
  refine ⟨targets,fixed,?_,?_⟩
  · rw [flatCutoffRef_gate hk h marks left false]; rfl
  · have L : routeToomLoans h.layout (flatCutoffWords h left) = h.bank.2 := by
      unfold flatCutoffWords
      rw [routeToomLoansPhysical]
    exact (congrFun L (operandDelaySlot k)).symm

theorem flatOperandDelayAwayWidth {k : Nat} (a : ToomRoleLayout k) (i : Fin 4) :
    flatOperandDelayRole a ≠ flatRawWidthSelect a i := by
  intro E
  have H := a.injective E
  fin_cases i
  · change (Sum.inr (operandDelaySlot k) : ToomGlobalRole k) = .inl 0 at H
    cases H
  · change (Sum.inr (operandDelaySlot k) : ToomGlobalRole k) = .inl 1 at H
    cases H
  · have D := congrArg Fin.val (Sum.inr.inj H)
    change toomStackSlots k+toomPointCount k+2 = toomStackSlots k+toomPointCount k+0 at D
    omega
  · have D := congrArg Fin.val (Sum.inr.inj H)
    change toomStackSlots k+toomPointCount k+2 = toomStackSlots k+toomPointCount k+4 at D
    omega

theorem flatOperandDelayPreservedByFan {k : Nat} {s out : FlatFanBitState k}
    (P : FlatFanBitPreserved s out) :
    out.bank (flatOperandDelayRole out.layout) = s.bank (flatOperandDelayRole s.layout) := by
  rw [P.layout]
  refine P.other _ (flatOperandDelayAwayWidth s.layout 2) ?_
  have S : (operandDelaySlot k).val = toomStackSlots k+toomPointCount k+2 := rfl
  have A : ¬ (operandDelaySlot k).val < toomPointCount k := by rw [S]; omega
  have B : ¬ (operandDelaySlot k).val < toomPointCount k+toomPointCount k := by
    rw [S,toomStackSlots]; omega
  have C : ¬ (toomStackSlots k ≤ (operandDelaySlot k).val ∧
      (operandDelaySlot k).val < toomStackSlots k+toomPointCount k) := by rw [S]; omega
  have D : (operandDelaySlot k).val ≠ toomStackSlots k+toomPointCount k+3 := by rw [S]; omega
  change flatFanRoleDecode (s.layout.symm (s.layout (.inr (operandDelaySlot k)))) = none
  simp only [Equiv.symm_apply_apply,flatFanRoleDecode,dite_eq_right A,dite_eq_right B,dite_eq_right C,
    ite_eq_right D]

theorem flatOperandDelayAwayWindow {k : Nat} (a : ToomRoleLayout k) (i : Fin 3) :
    flatOperandDelayRole a ≠ flatOperandRole a i := by
  intro E
  have H := a.injective E
  fin_cases i
  · change (Sum.inr (operandDelaySlot k) : ToomGlobalRole k) = .inl 0 at H
    cases H
  · have D := congrArg Fin.val (Sum.inr.inj H)
    change toomStackSlots k+toomPointCount k+2 = toomStackSlots k+toomPointCount k+0 at D
    omega
  · have D := congrArg Fin.val (Sum.inr.inj H)
    change toomStackSlots k+toomPointCount k+2 = toomStackSlots k+toomPointCount k+1 at D
    omega

end PrimeFieldTapeLedger.ReducedAddTape
