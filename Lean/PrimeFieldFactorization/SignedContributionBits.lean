import PrimeFieldFactorization.OccupiedWordBits

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive SignedBitPhase (c : Int) where
  | scan (r : FixedSignedCarry c)
  | back
  | probe
  | ready

private def signedPhaseCode {c : Int} : SignedBitPhase c → FixedSignedCarry c ⊕ Fin 3
  | .scan r => .inl r
  | .back => .inr 0
  | .probe => .inr 1
  | .ready => .inr 2

private def signedPhaseDecode {c : Int} : FixedSignedCarry c ⊕ Fin 3 → SignedBitPhase c
  | .inl r => .scan r
  | .inr i =>
    match i.val with
    | 0 => .back
    | 1 => .probe
    | _ => .ready

/-- An explicit finite encoding, with the six simultaneous input
bits on the other (also finite) coordinates of the control table. -/
theorem signedBitControl_finite (c : Int) :
    ∃ (code : SignedBitPhase c → FixedSignedCarry c ⊕ Fin 3)
      (decode : FixedSignedCarry c ⊕ Fin 3 → SignedBitPhase c),
      ∀ p : SignedBitPhase c, decode (code p) = p :=
  ⟨signedPhaseCode,signedPhaseDecode,fun p => by cases p <;> rfl⟩

structure SignedBitPorts (A : Type) where
  accumulator : A
  delay : A
  sample : A

private def SignedBitPorts.map {A B : Type} (f : A → B) (p : SignedBitPorts A) :
    SignedBitPorts B :=
  ⟨f p.accumulator,f p.delay,f p.sample⟩

inductive SignedBitMove where
  | keep
  | left
  | right
  | replaceRight (b : Bool)

private def signedPortStep (m : SignedBitMove) (p : Bool → ContinuationBitTape) :
    Bool → ContinuationBitTape :=
  match m with
  | .keep => p
  | .left => wordBitKeep p .left
  | .right => wordBitKeep p .right
  | .replaceRight b => wordBitMove p (wordBitCode b) .right

structure SignedBitPlan (c : Int) where
  phase : SignedBitPhase c
  moves : SignedBitPorts SignedBitMove

/-- One step reads a fixed six-bit tuple and a finite signed carry.
Delay occupancy has priority over the sample's actual data bit. -/
def signedBitControl {c : Int} (p : SignedBitPhase c)
    (a d y : Bool → Bool) : SignedBitPlan c :=
  match p with
  | .scan r =>
    if a false then
      if d false then
        let z := fixedSignedColumn r (a true) false
        ⟨.scan z.2,⟨.replaceRight z.1,.right,.keep⟩⟩
      else if y false then
        let z := fixedSignedColumn r (a true) (y true)
        ⟨.scan z.2,⟨.replaceRight z.1,.keep,.right⟩⟩
      else
        let z := fixedSignedColumn r (a true) false
        ⟨.scan z.2,⟨.replaceRight z.1,.keep,.keep⟩⟩
    else ⟨.back,⟨.keep,.keep,.keep⟩⟩
  | .back => ⟨.probe,⟨.left,.left,.left⟩⟩
  | .probe =>
    if a false then
      ⟨.back,⟨.keep,if d false then .keep else .right,if y false then .keep else .right⟩⟩
    else ⟨.ready,⟨.right,.right,.right⟩⟩
  | .ready => ⟨.ready,⟨.keep,.keep,.keep⟩⟩

structure SignedBitState (c : Int) where
  phase : SignedBitPhase c
  ports : SignedBitPorts (Bool → ContinuationBitTape)

private def signedBitPlanAt {c : Int} (ph : SignedBitPhase c)
    (p : SignedBitPorts (Bool → ContinuationBitTape)) :=
  signedBitControl ph (fun j => (p.accumulator j).current)
    (fun j => (p.delay j).current) (fun j => (p.sample j).current)

private def signedBitApply {c : Int} (p : SignedBitPlan c)
    (t : SignedBitPorts (Bool → ContinuationBitTape)) : SignedBitState c :=
  ⟨p.phase,⟨signedPortStep p.moves.accumulator t.accumulator,
      signedPortStep p.moves.delay t.delay,signedPortStep p.moves.sample t.sample⟩⟩

def signedBitTick {c : Int} (s : SignedBitState c) : SignedBitState c × List Bool :=
  (signedBitApply (signedBitPlanAt s.phase s.ports) s.ports,[])

private def signedRefPhase {c : Int} : SignedContributionPhase c → SignedBitPhase c
  | .scan r => .scan r
  | .back => .back
  | .ready => .ready

structure SignedBitView {c : Int} (s : SignedBitState c) (ref : SignedContributionState c) : Prop where
  phase : s.phase = signedRefPhase ref.phase
  accumulator : WordBitView s.ports.accumulator ref.accumulator
  delay : WordBitView s.ports.delay ref.delay
  sample : WordBitView s.ports.sample ref.sample

def signedBitMount {c : Int} (ref : SignedContributionState c) : SignedBitState c :=
  ⟨signedRefPhase ref.phase,⟨wordBitMount ref.accumulator,wordBitMount ref.delay,wordBitMount ref.sample⟩⟩

theorem signedBitMount_view {c : Int} (ref : SignedContributionState c) :
    SignedBitView (signedBitMount ref) ref :=
  ⟨rfl,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _⟩

private theorem signedProbeRead {t : Bool → ContinuationBitTape} {p q : List Bool}
    (H : WordBitView t ⟨p,q⟩) :
    (fun j => (signedPortStep .left t j).current) = wordBitRead p := by
  cases p with
  | nil => exact wordBitView_probeEmpty t q H
  | cons b bs => exact funext (wordBitView_moveLeft t bs q b H).current

private theorem signedRestore {t : Bool → ContinuationBitTape} {p q : List Bool}
    (H : WordBitView t ⟨p,q⟩) :
    WordBitView (signedPortStep .right (signedPortStep .left t)) ⟨p,q⟩ := by
  cases p with
  | nil => exact wordBitView_restoreEmpty _ _ H
  | cons b bs => exact wordBitView_gather _ _ _ _ (wordBitView_moveLeft _ _ _ _ H)

private def signedRefRewind (p q : List Bool) : WordHead :=
  match p with | [] => ⟨[],q⟩ | b::bs => ⟨bs,b::q⟩

private theorem signedProbeCommit {t : Bool → ContinuationBitTape} {p q : List Bool}
    (H : WordBitView t ⟨p,q⟩) :
    WordBitView
      (signedPortStep (if wordBitRead p false then .keep else .right) (signedPortStep .left t))
      (signedRefRewind p q) := by
  cases p with
  | nil => exact signedRestore H
  | cons b bs => exact wordBitView_moveLeft _ _ _ _ H

def SignedBitReceipt {c : Int} (s : SignedBitState c) (ref : SignedContributionState c)
    (cap : Nat) : Prop :=
  ∃ (m : Nat) (t : SignedBitState c), m ≤ cap ∧ execute signedBitTick m s = (t,[]) ∧
    SignedBitView t ref

private theorem signedPlanOne {c : Int} (p : SignedBitPhase c)
    (t : SignedBitPorts (Bool → ContinuationBitTape)) (plan : SignedBitPlan c)
    (E : signedBitPlanAt p t = plan) :
    execute signedBitTick 1 ⟨p,t⟩ = (signedBitApply plan t,[]) := by
  simp only [execute.eq_2,execute.eq_1,signedBitTick,E,List.nil_append]

private theorem signedReceiptOne {c : Int} (p : SignedBitPhase c)
    (t : SignedBitPorts (Bool → ContinuationBitTape)) (ref : SignedContributionState c)
    (plan : SignedBitPlan c) (E : signedBitPlanAt p t = plan)
    (V : SignedBitView (signedBitApply plan t) ref) :
    SignedBitReceipt ⟨p,t⟩ ref 2 :=
  ⟨1,_,by decide,signedPlanOne p t plan E,V⟩

private theorem signedReceiptTwo {c : Int} (p : SignedBitPhase c)
    (t : SignedBitPorts (Bool → ContinuationBitTape)) (ref : SignedContributionState c)
    (a b : SignedBitPlan c) (E : signedBitPlanAt p t = a)
    (F : signedBitPlanAt a.phase (signedBitApply a t).ports = b)
    (V : SignedBitView (signedBitApply b (signedBitApply a t).ports) ref) :
    SignedBitReceipt ⟨p,t⟩ ref 2 := by
  refine ⟨2,_,Nat.le_refl _,?_,V⟩
  rw [show (2 : Nat) = 1+1 by rfl,execute_add,signedPlanOne p t a E]
  have J := signedPlanOne a.phase (signedBitApply a t).ports b F
  change execute signedBitTick 1 (signedBitApply a t) = _ at J
  simp only [J,List.nil_append]

/-- Simulate the original physical contribution, including the case
where delay and sample reach different left boundaries. -/
theorem signedBitStep {c : Int} (s : SignedContributionState c)
    (t : SignedBitPorts (Bool → ContinuationBitTape))
    (H : SignedBitView ⟨signedRefPhase s.phase,t⟩ s) :
    SignedBitReceipt ⟨signedRefPhase s.phase,t⟩ (fixedContributionTick s).1 2 := by
  rcases s with ⟨ph,⟨ap,ar⟩,⟨dp,dr⟩,⟨yp,yr⟩⟩
  rcases t with ⟨ta,td,ty⟩
  rcases H with ⟨_,A,D,Y⟩
  change WordBitView ta ⟨ap,ar⟩ at A
  change WordBitView td ⟨dp,dr⟩ at D
  change WordBitView ty ⟨yp,yr⟩ at Y
  cases ph with
  | scan r =>
    cases ar with
    | nil =>
      refine signedReceiptOne (.scan r) _ _ ⟨.back,⟨.keep,.keep,.keep⟩⟩ ?_ ?_
      · simp [signedBitPlanAt,signedBitControl,A.current false,wordBitRead]
      · exact ⟨rfl,A,D,Y⟩
    | cons a ar =>
      cases dr with
      | cons d dr =>
        let z := fixedSignedColumn r a false
        refine signedReceiptOne (.scan r) _ _ ⟨.scan z.2,⟨.replaceRight z.1,.right,.keep⟩⟩ ?_ ?_
        · simp [signedBitPlanAt,signedBitControl,A.current false,A.current true,D.current false,wordBitRead,wordBitCode,z]
        · exact ⟨rfl,wordBitView_writeRight _ _ _ A,wordBitView_gather _ _ _ _ D,Y⟩
      | nil =>
        cases yr with
        | nil =>
          let z := fixedSignedColumn r a false
          refine signedReceiptOne (.scan r) _ _ ⟨.scan z.2,⟨.replaceRight z.1,.keep,.keep⟩⟩ ?_ ?_
          · simp [signedBitPlanAt,signedBitControl,A.current false,A.current true,D.current false,Y.current false,wordBitRead,wordBitCode,z]
          · exact ⟨rfl,wordBitView_writeRight _ _ _ A,D,Y⟩
        | cons b bs =>
          let z := fixedSignedColumn r a b
          refine signedReceiptOne (.scan r) _ _ ⟨.scan z.2,⟨.replaceRight z.1,.keep,.right⟩⟩ ?_ ?_
          · simp [signedBitPlanAt,signedBitControl,A.current false,A.current true,D.current false,Y.current false,Y.current true,wordBitRead,wordBitCode,z]
          · exact ⟨rfl,wordBitView_writeRight _ _ _ A,D,wordBitView_gather _ _ _ _ Y⟩
  | back =>
    let p : SignedBitPlan c := ⟨.probe,⟨.left,.left,.left⟩⟩
    cases ap with
    | nil =>
      refine signedReceiptTwo .back _ _ p ⟨.ready,⟨.right,.right,.right⟩⟩ rfl ?_ ?_
      · simp [p,signedBitPlanAt,signedBitApply,signedBitControl,congrFun (signedProbeRead A) false,wordBitRead]
      · exact ⟨rfl,signedRestore A,signedRestore D,signedRestore Y⟩
    | cons b bs =>
      let dm : SignedBitMove := if wordBitRead dp false then .keep else .right
      let ym : SignedBitMove := if wordBitRead yp false then .keep else .right
      refine signedReceiptTwo .back _ _ p ⟨.back,⟨.keep,dm,ym⟩⟩ rfl ?_ ?_
      · simp [p,signedBitPlanAt,signedBitApply,signedBitControl,congrFun (signedProbeRead A) false,
          congrFun (signedProbeRead D) false,congrFun (signedProbeRead Y) false,wordBitRead,wordBitCode,dm,ym]
      · have dOK := signedProbeCommit D
        have yOK := signedProbeCommit Y
        cases dp <;> cases yp <;>
          exact ⟨rfl,wordBitView_moveLeft _ _ _ _ A,dOK,yOK⟩
  | ready =>
    exact signedReceiptOne .ready _ _ ⟨.ready,⟨.keep,.keep,.keep⟩⟩ rfl ⟨rfl,A,D,Y⟩

theorem signedBitExecute {c : Int} (n : Nat) (s z : SignedContributionState c) (t : SignedBitState c)
    (V : SignedBitView t s) (E : execute fixedContributionTick n s = (z,[])) :
    SignedBitReceipt t z (2*n) := by
  induction n generalizing s t with
  | zero =>
    have H : s = z := congrArg Prod.fst E
    subst z
    exact ⟨0,t,Nat.zero_le _,rfl,V⟩
  | succ n ih =>
    have P := congrArg Prod.fst E
    have Q := congrArg Prod.snd E
    rw [execute.eq_2] at P Q
    change (execute fixedContributionTick n (fixedContributionTick s).1).1 = z at P
    change (fixedContributionTick s).2 ++ (execute fixedContributionTick n (fixedContributionTick s).1).2 = [] at Q
    have T : execute fixedContributionTick n (fixedContributionTick s).1 = (z,[]) :=
      Prod.ext P (List.append_eq_nil_iff.mp Q).2
    rcases t with ⟨ph,ports⟩
    have Ph : ph = signedRefPhase s.phase := V.phase
    subst ph
    obtain ⟨a,u,ha,A,U⟩ := signedBitStep s ports V
    obtain ⟨b,v,hb,B,W⟩ := ih _ u U T
    exact ⟨a+b,v,by omega,by simp only [execute_add,A,B,List.nil_append],W⟩

/-- An actual signed multiply-add from the three original mounted
words; the same signed value and length, restored delay/sample, and
at most two standard bit ticks per reference tick. -/
theorem mountedSignedContributionBits (c : Int) (acc delay sample : List Bool)
    (L : 0 < acc.length) (Space : delay.length+sample.length ≤ acc.length)
    (lo : -((2:Int)^(acc.length-1)) ≤
      signedWordValue acc+c*(represented id sample : Int)*2^delay.length)
    (hi : signedWordValue acc+c*(represented id sample : Int)*2^delay.length <
      (2:Int)^(acc.length-1)) :
    ∃ result : List Bool, result.length = acc.length ∧
      signedWordValue result = signedWordValue acc+c*(represented id sample : Int)*2^delay.length ∧
      SignedBitReceipt (signedBitMount (fixedContributionInput c acc delay sample))
        ⟨.ready,⟨[],result⟩,⟨[],delay⟩,⟨[],sample⟩⟩ (2*(2*acc.length+2)) := by
  obtain ⟨result,len,value,run⟩ := mountedSignedContribution c acc delay sample L Space lo hi
  exact ⟨result,len,value,signedBitExecute _ _ _ _ (signedBitMount_view _) run⟩

end PrimeFieldTapeLedger.ReducedAddTape
