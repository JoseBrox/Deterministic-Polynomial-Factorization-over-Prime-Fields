import FactorizationAlgebra.MountedToomFrameBits
import FactorizationAlgebra.MountedToomReadback

namespace PrimeFieldTapeLedger.ReducedAddTape

/-! Reconstructed after recovery and strictly replayed on the pinned sources.
The reconstructed transition table is unchanged; the refinement proofs use
pointwise scanned-bit identities against the common Core tape codec. -/

inductive NormalizeBitPhase (d : Nat) where
  | seek
  | divide (r : Fin d)
  | divideProbe (r : Fin d)
  | divideDone (r : Fin d)
  | divideBad
  | copy
  | back
  | backProbe
  | copyDone
  | gather
  | wipe
  | wipeProbe
  | wipeDone
  | ready
  | reject (r : Fin d)

private def normalizePhaseCode {d : Nat} : NormalizeBitPhase d → Fin 11 ⊕ (Fin 4 × Fin d)
  | .seek => .inl 0
  | .divideBad => .inl 1
  | .copy => .inl 2
  | .back => .inl 3
  | .backProbe => .inl 4
  | .copyDone => .inl 5
  | .gather => .inl 6
  | .wipe => .inl 7
  | .wipeProbe => .inl 8
  | .wipeDone => .inl 9
  | .ready => .inl 10
  | .divide r => .inr (0,r)
  | .divideProbe r => .inr (1,r)
  | .divideDone r => .inr (2,r)
  | .reject r => .inr (3,r)

private def normalizePhaseDecode {d : Nat} : Fin 11 ⊕ (Fin 4 × Fin d) → NormalizeBitPhase d
  | .inl i =>
    match i.val with
    | 0 => .seek | 1 => .divideBad | 2 => .copy | 3 => .back | 4 => .backProbe
    | 5 => .copyDone | 6 => .gather | 7 => .wipe | 8 => .wipeProbe | 9 => .wipeDone
    | _ => .ready
  | .inr (i,r) =>
    match i.val with
    | 0 => .divide r | 1 => .divideProbe r | 2 => .divideDone r | _ => .reject r

private instance {d : Nat} : Finite (NormalizeBitPhase d) :=
  Finite.of_injective normalizePhaseCode
    ((show Function.LeftInverse normalizePhaseDecode normalizePhaseCode from
      fun x => by cases x <;> rfl).injective)

structure NormalizePorts (A : Type) where
  numerator : A
  quotient : A
  ruler : A
  output : A

private def NormalizePorts.map {A B : Type} (f : A → B) (t : NormalizePorts A) : NormalizePorts B :=
  ⟨f t.numerator, f t.quotient, f t.ruler, f t.output⟩

private def NormalizePorts.zip {A B C : Type} (f : A → B → C)
    (t : NormalizePorts A) (u : NormalizePorts B) : NormalizePorts C :=
  ⟨f t.numerator u.numerator,f t.quotient u.quotient,f t.ruler u.ruler,f t.output u.output⟩

inductive NormalizeMove where
  | stay
  | left
  | right
  | putRight (b : Bool)
  | put (b : Bool)
  | clear

private def normalizeMove (m : NormalizeMove) (p : Bool → ContinuationBitTape) :
    Bool → ContinuationBitTape :=
  match m with
  | .stay => p
  | .left => wordBitKeep p .left
  | .right => wordBitKeep p .right
  | .putRight b => wordBitMove p (wordBitCode b) .right
  | .put b => wordBitMove p (wordBitCode b) .stay
  | .clear => wordBitMove p (fun _ => false) .stay

structure NormalizeBitPlan (d : Nat) where
  phase : NormalizeBitPhase d
  moves : NormalizePorts NormalizeMove := ⟨.stay,.stay,.stay,.stay⟩

/-- The divider, local copy and eraser consult only the current eight
bits. Each occupied/drop discrimination after a left probe consumes an
actual transition; a failed probe is backed out before returning. -/
def normalizeBitControl {d : Nat} (hd : 0 < d) (p : NormalizeBitPhase d)
    (n q w o : Bool → Bool) : NormalizeBitPlan d :=
  match p with
  | .seek =>
    if n false then ⟨.seek,⟨.right,.putRight false,.stay,.stay⟩⟩
    else ⟨.divide ⟨0,hd⟩,⟨.stay,.stay,.stay,.stay⟩⟩
  | .divide r => ⟨.divideProbe r,⟨.left,.left,.stay,.stay⟩⟩
  | .divideProbe r =>
    if n false && q false then
      let z := fixedDivisorColumn d r (n true)
      ⟨.divide z.1,⟨.clear,.put z.2,.stay,.stay⟩⟩
    else
      ⟨if n false || q false then .divideBad else .divideDone r,⟨.right,.right,.stay,.stay⟩⟩
  | .divideDone r =>
    if r.val = 0 then ⟨.copy,⟨.stay,.stay,.stay,.stay⟩⟩
    else ⟨.reject r,⟨.stay,.stay,.stay,.stay⟩⟩
  | .copy =>
    if w false then
      if q false then ⟨.copy,⟨.stay,.right,.right,.putRight (q true)⟩⟩
      else ⟨.copy,⟨.stay,.stay,.right,.putRight false⟩⟩
    else ⟨.back,⟨.stay,.stay,.stay,.stay⟩⟩
  | .back => ⟨.backProbe,⟨.stay,.stay,.left,.left⟩⟩
  | .backProbe =>
    if w false && o false then ⟨.back,⟨.stay,.stay,.stay,.stay⟩⟩
    else ⟨.copyDone,⟨.stay,.stay,.right,.right⟩⟩
  | .copyDone => ⟨.gather,⟨.stay,.stay,.stay,.stay⟩⟩
  | .gather =>
    if q false then ⟨.gather,⟨.stay,.right,.stay,.stay⟩⟩
    else ⟨.wipe,⟨.stay,.stay,.stay,.stay⟩⟩
  | .wipe => ⟨.wipeProbe,⟨.stay,.left,.stay,.stay⟩⟩
  | .wipeProbe =>
    if q false then ⟨.wipe,⟨.stay,.clear,.stay,.stay⟩⟩
    else ⟨.wipeDone,⟨.stay,.right,.stay,.stay⟩⟩
  | .wipeDone => ⟨.ready,⟨.stay,.stay,.stay,.stay⟩⟩
  | .divideBad | .ready | .reject _ => ⟨p,⟨.stay,.stay,.stay,.stay⟩⟩

theorem normalizeBitControl_finite (d : Nat) :
    Finite (NormalizeBitPhase d × (Fin 4 → Bool → Bool)) := inferInstance

structure NormalizeBitState (d : Nat) where
  phase : NormalizeBitPhase d
  ports : NormalizePorts (Bool → ContinuationBitTape)

private def normalizePlanAt {d : Nat} (hd : 0 < d) (p : NormalizeBitPhase d)
    (t : NormalizePorts (Bool → ContinuationBitTape)) :=
  normalizeBitControl hd p
    (fun j => (t.numerator j).current) (fun j => (t.quotient j).current)
    (fun j => (t.ruler j).current) (fun j => (t.output j).current)

private def normalizeApply {d : Nat} (p : NormalizeBitPlan d)
    (t : NormalizePorts (Bool → ContinuationBitTape)) : NormalizeBitState d :=
  ⟨p.phase,p.moves.zip normalizeMove t⟩

def normalizeBitTick {d : Nat} (hd : 0 < d) (s : NormalizeBitState d) :
    NormalizeBitState d × List Bool :=
  (normalizeApply (normalizePlanAt hd s.phase s.ports) s.ports,[])

private def normalizeRefPhase {d : Nat} : ExactDivideState d → NormalizeBitPhase d
  | .division s _ _ =>
    match s.phase with
    | .seek => .seek | .divide r => .divide r | .ready r => .divideDone r | .bad => .divideBad
  | .copy s _ =>
    match s.phase with
    | .copy => .copy | .back => .back | .ready => .copyDone
  | .erase s _ _ _ =>
    match s.phase with
    | .gather => .gather | .eraseLeft => .wipe | .ready => .wipeDone
  | .ready _ _ _ _ => .ready
  | .reject r _ _ _ _ => .reject r

private def normalizeRefPorts {d : Nat} : ExactDivideState d → NormalizePorts WordHead
  | .division s w o => ⟨s.numerator,s.quotient,w,o⟩
  | .copy s n => ⟨n,s.product,s.width,s.chunk⟩
  | .erase s n w o => ⟨n,⟨s.past,s.rest⟩,w,o⟩
  | .ready n q w o | .reject _ n q w o => ⟨n,q,w,o⟩

/-- The three phases which replace/erase at a blank frontier really
have no live material beyond that frontier. -/
private def normalizeGood {d : Nat} : ExactDivideState d → Prop
  | .division s _ o =>
    o.rest = [] ∧ (match s.phase with
    | .seek => s.quotient.rest = []
    | .divide _ => s.numerator.rest = []
    | _ => True)
  | .copy s _ =>
    match s.phase with
    | .copy => s.chunk.rest = []
    | _ => True
  | .erase s _ _ _ =>
    match s.phase with
    | .eraseLeft => s.rest = []
    | _ => True
  | _ => True

structure NormalizeBitView {d : Nat} (s : NormalizeBitState d) (ref : ExactDivideState d) : Prop where
  phase : s.phase = normalizeRefPhase ref
  numerator : WordBitView s.ports.numerator (normalizeRefPorts ref).numerator
  quotient : WordBitView s.ports.quotient (normalizeRefPorts ref).quotient
  ruler : WordBitView s.ports.ruler (normalizeRefPorts ref).ruler
  output : WordBitView s.ports.output (normalizeRefPorts ref).output
  frontier : normalizeGood ref

def normalizeBitMount {d : Nat} (s : ExactDivideState d) : NormalizeBitState d :=
  ⟨normalizeRefPhase s,(normalizeRefPorts s).map wordBitMount⟩

private theorem normalizeInputView {d : Nat} (numerator ruler : List Bool) :
    NormalizeBitView (normalizeBitMount (exactDivideInput d numerator ruler))
      (exactDivideInput d numerator ruler) :=
  ⟨rfl,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,wordBitMount_view _,⟨rfl,rfl⟩⟩

private theorem normWrite {p : Bool → ContinuationBitTape} {w : WordHead} (b : Bool)
    (H : WordBitView p w) :
    WordBitView (normalizeMove (.put b) p) ⟨w.past,b::w.rest.tail⟩ :=
  ⟨H.left,fun _ => rfl,H.right⟩

private theorem normRestore {p : Bool → ContinuationBitTape} {past rest : List Bool}
    (H : WordBitView p ⟨past,rest⟩) :
    WordBitView (normalizeMove .right (normalizeMove .left p)) ⟨past,rest⟩ := by
  cases past with
  | nil => exact wordBitView_restoreEmpty _ _ H
  | cons b bs =>
    exact wordBitView_gather _ _ _ _ (wordBitView_moveLeft _ _ _ _ H)

private theorem normRead {p : Bool → ContinuationBitTape} {past rest : List Bool}
    (H : WordBitView p ⟨past,rest⟩) (j : Bool) :
    (p j).current = wordBitRead rest j := H.current j

private theorem normLeftRead {p : Bool → ContinuationBitTape} {past rest : List Bool}
    (H : WordBitView p ⟨past,rest⟩) (j : Bool) :
    (normalizeMove .left p j).current = wordBitRead past j := by
  cases past with
  | nil => exact congrFun (wordBitView_probeEmpty p rest H) j
  | cons b bs => exact normRead (wordBitView_moveLeft p bs rest b H) j

private theorem normalizeOne {d : Nat} (hd : 0 < d) (p : NormalizeBitPhase d)
    (t : NormalizePorts (Bool → ContinuationBitTape)) (a : NormalizeBitPlan d)
    (E : normalizePlanAt hd p t = a) :
    execute (normalizeBitTick hd) 1 ⟨p,t⟩ = (normalizeApply a t,[]) := by
  simp only [execute.eq_2,execute.eq_1,normalizeBitTick,E,List.nil_append]

private theorem normalizeTwo {d : Nat} (hd : 0 < d) (p : NormalizeBitPhase d)
    (t : NormalizePorts (Bool → ContinuationBitTape)) (a b : NormalizeBitPlan d)
    (E : normalizePlanAt hd p t = a)
    (F : normalizePlanAt hd a.phase (normalizeApply a t).ports = b) :
    execute (normalizeBitTick hd) 2 ⟨p,t⟩ = (normalizeApply b (normalizeApply a t).ports,[]) := by
  rw [show (2 : Nat) = 1+1 by rfl,execute_add,normalizeOne hd p t a E]
  have U : execute (normalizeBitTick hd) 1 (normalizeApply a t) = (normalizeApply b (normalizeApply a t).ports,[]) :=
    normalizeOne hd a.phase (normalizeApply a t).ports b F
  change ((execute (normalizeBitTick hd) 1 (normalizeApply a t)).1,
    []++(execute (normalizeBitTick hd) 1 (normalizeApply a t)).2) = _
  rw [U]
  rfl

def NormalizeReceipt {d : Nat} (hd : 0 < d)
    (s : NormalizeBitState d) (ref : ExactDivideState d) (cap : Nat) : Prop :=
  ∃ (m : Nat) (u : NormalizeBitState d), m ≤ cap ∧
    execute (normalizeBitTick hd) m s = (u,[]) ∧ NormalizeBitView u ref

private theorem normalizeReceiptOne {d : Nat} (hd : 0 < d) (p : NormalizeBitPhase d)
    (t : NormalizePorts (Bool → ContinuationBitTape)) (ref : ExactDivideState d)
    (a : NormalizeBitPlan d) (E : normalizePlanAt hd p t = a)
    (V : NormalizeBitView (normalizeApply a t) ref) :
    NormalizeReceipt hd ⟨p,t⟩ ref 2 :=
  ⟨1,_,by decide,normalizeOne hd p t a E,V⟩

private theorem normalizeReceiptTwo {d : Nat} (hd : 0 < d) (p : NormalizeBitPhase d)
    (t : NormalizePorts (Bool → ContinuationBitTape)) (ref : ExactDivideState d)
    (a b : NormalizeBitPlan d) (E : normalizePlanAt hd p t = a)
    (F : normalizePlanAt hd a.phase (normalizeApply a t).ports = b)
    (V : NormalizeBitView (normalizeApply b (normalizeApply a t).ports) ref) :
    NormalizeReceipt hd ⟨p,t⟩ ref 2 :=
  ⟨2,_,Nat.le_refl _,normalizeTwo hd p t a b E F,V⟩

/-- At most two real frozen-width bit transitions per actual divider
step, keeping the cursor positions of all four paired word heads. -/
theorem normalizeBitStep {d : Nat} (hd : 0 < d)
    (s : ExactDivideState d) (t : NormalizePorts (Bool → ContinuationBitTape))
    (H : NormalizeBitView ⟨normalizeRefPhase s,t⟩ s) :
    NormalizeReceipt hd ⟨normalizeRefPhase s,t⟩ (exactDivideTick hd s).1 2 := by
  rcases t with ⟨tn,tq,tw,tout⟩
  rcases H with ⟨_,N,Q,W,O,G⟩
  cases s with
  | division a w o =>
    rcases a with ⟨p,⟨np,nr⟩,⟨qp,qr⟩⟩
    change WordBitView tn ⟨np,nr⟩ at N
    change WordBitView tq ⟨qp,qr⟩ at Q
    change WordBitView tw w at W
    change WordBitView tout o at O
    have Out : o.rest = [] := G.1
    cases p with
    | seek =>
      have Gq : qr = [] := G.2
      subst qr
      cases nr with
      | nil =>
        refine normalizeReceiptOne hd .seek _ _ ⟨.divide ⟨0,hd⟩,⟨.stay,.stay,.stay,.stay⟩⟩ ?_ ?_
        · simp [normalizePlanAt,normalizeBitControl,normRead N,wordBitRead]
        · exact ⟨rfl,N,Q,W,O,⟨Out,rfl⟩⟩
      | cons b bs =>
        refine normalizeReceiptOne hd .seek _ _ ⟨.seek,⟨.right,.putRight false,.stay,.stay⟩⟩ ?_ ?_
        · simp [normalizePlanAt,normalizeBitControl,normRead N,wordBitRead,wordBitCode]
        · exact ⟨rfl,wordBitView_gather _ _ _ _ N,wordBitView_writeRight _ _ _ Q,W,O,⟨Out,rfl⟩⟩
    | divide r =>
      have Gn : nr = [] := G.2
      subst nr
      let a : NormalizeBitPlan d := ⟨.divideProbe r,⟨.left,.left,.stay,.stay⟩⟩
      cases np with
      | nil =>
        cases qp with
        | nil =>
          refine normalizeReceiptTwo hd (.divide r) _ _ a
            ⟨.divideDone r,⟨.right,.right,.stay,.stay⟩⟩ rfl ?_ ?_
          · simp [a,normalizePlanAt,normalizeApply,NormalizePorts.zip,normalizeBitControl,
              normLeftRead N,normLeftRead Q,wordBitRead]
          · exact ⟨rfl,normRestore N,normRestore Q,W,O,⟨Out,trivial⟩⟩
        | cons b bs =>
          refine normalizeReceiptTwo hd (.divide r) _ _ a
            ⟨.divideBad,⟨.right,.right,.stay,.stay⟩⟩ rfl ?_ ?_
          · simp [a,normalizePlanAt,normalizeApply,NormalizePorts.zip,normalizeBitControl,
              normLeftRead N,normLeftRead Q,wordBitRead,wordBitCode]
          · exact ⟨rfl,normRestore N,normRestore Q,W,O,⟨Out,trivial⟩⟩
      | cons b bs =>
        cases qp with
        | nil =>
          refine normalizeReceiptTwo hd (.divide r) _ _ a
            ⟨.divideBad,⟨.right,.right,.stay,.stay⟩⟩ rfl ?_ ?_
          · simp [a,normalizePlanAt,normalizeApply,NormalizePorts.zip,normalizeBitControl,
              normLeftRead N,normLeftRead Q,wordBitRead,wordBitCode]
          · exact ⟨rfl,normRestore N,normRestore Q,W,O,⟨Out,trivial⟩⟩
        | cons c cs =>
          let z := fixedDivisorColumn d r b
          refine normalizeReceiptTwo hd (.divide r) _ _ a
            ⟨.divide z.1,⟨.clear,.put z.2,.stay,.stay⟩⟩ rfl ?_ ?_
          · simp [a,normalizePlanAt,normalizeApply,NormalizePorts.zip,normalizeBitControl,
              normLeftRead N,normLeftRead Q,wordBitRead,wordBitCode,z]
          · have L := wordBitView_moveLeft tn bs [] b N
            have R := wordBitView_moveLeft tq cs qr c Q
            exact ⟨rfl,wordBitView_eraseEnd _ _ _ L,normWrite z.2 R,W,O,⟨Out,rfl⟩⟩
    | ready r =>
      change NormalizeReceipt hd ⟨.divideDone r,⟨tn,tq,tw,tout⟩⟩
        (if r.val = 0 then .copy ⟨.copy,⟨qp,qr⟩,w,o⟩ ⟨np,nr⟩
         else .reject r ⟨np,nr⟩ ⟨qp,qr⟩ w o) 2
      -- This edge uses the physical output frontier inherited from division.
      -- See the invariant shared with the copy phase below.
      by_cases E : r.val = 0
      · rw [ite_eq_left E]
        refine normalizeReceiptOne hd (.divideDone r) _ _ ⟨.copy,⟨.stay,.stay,.stay,.stay⟩⟩ ?_ ?_
        · simp [normalizePlanAt,normalizeBitControl,E]
        · exact ⟨rfl,N,Q,W,O,Out⟩
      · rw [ite_eq_right E]
        refine normalizeReceiptOne hd (.divideDone r) _ _ ⟨.reject r,⟨.stay,.stay,.stay,.stay⟩⟩ ?_ ?_
        · simp [normalizePlanAt,normalizeBitControl,E]
        · exact ⟨rfl,N,Q,W,O,trivial⟩
    | bad =>
      exact normalizeReceiptOne hd .divideBad _ _ ⟨.divideBad,⟨.stay,.stay,.stay,.stay⟩⟩
        rfl ⟨rfl,N,Q,W,O,G⟩
  | copy a n =>
    rcases a with ⟨p,⟨qp,qr⟩,⟨wp,wr⟩,⟨op,orr⟩⟩
    change WordBitView tn n at N
    change WordBitView tq ⟨qp,qr⟩ at Q
    change WordBitView tw ⟨wp,wr⟩ at W
    change WordBitView tout ⟨op,orr⟩ at O
    cases p with
    | copy =>
      change orr = [] at G
      subst orr
      cases wr with
      | nil =>
        refine normalizeReceiptOne hd .copy _ _ ⟨.back,⟨.stay,.stay,.stay,.stay⟩⟩ ?_ ?_
        · simp [normalizePlanAt,normalizeBitControl,normRead W,wordBitRead]
        · exact ⟨rfl,N,Q,W,O,trivial⟩
      | cons b bs =>
        cases qr with
        | nil =>
          refine normalizeReceiptOne hd .copy _ _ ⟨.copy,⟨.stay,.stay,.right,.putRight false⟩⟩ ?_ ?_
          · simp [normalizePlanAt,normalizeBitControl,normRead W,normRead Q,wordBitRead,wordBitCode]
          · exact ⟨rfl,N,Q,wordBitView_gather _ _ _ _ W,wordBitView_writeRight _ _ _ O,rfl⟩
        | cons c cs =>
          refine normalizeReceiptOne hd .copy _ _ ⟨.copy,⟨.stay,.right,.right,.putRight c⟩⟩ ?_ ?_
          · simp [normalizePlanAt,normalizeBitControl,normRead W,normRead Q,wordBitRead,wordBitCode]
          · exact ⟨rfl,N,wordBitView_gather _ _ _ _ Q,wordBitView_gather _ _ _ _ W,
              wordBitView_writeRight _ _ _ O,rfl⟩
    | back =>
      let a : NormalizeBitPlan d := ⟨.backProbe,⟨.stay,.stay,.left,.left⟩⟩
      cases wp with
      | nil =>
        refine normalizeReceiptTwo hd .back _ _ a
          ⟨.copyDone,⟨.stay,.stay,.right,.right⟩⟩ rfl ?_ ?_
        · simp [a,normalizePlanAt,normalizeApply,NormalizePorts.zip,normalizeBitControl,
            normLeftRead W,wordBitRead]
        · cases op <;> exact ⟨rfl,N,Q,normRestore W,normRestore O,trivial⟩
      | cons b bs =>
        cases op with
        | nil =>
          refine normalizeReceiptTwo hd .back _ _ a
            ⟨.copyDone,⟨.stay,.stay,.right,.right⟩⟩ rfl ?_ ?_
          · simp [a,normalizePlanAt,normalizeApply,NormalizePorts.zip,normalizeBitControl,
              normLeftRead W,normLeftRead O,wordBitRead,wordBitCode]
          · exact ⟨rfl,N,Q,normRestore W,normRestore O,trivial⟩
        | cons c cs =>
          refine normalizeReceiptTwo hd .back _ _ a
            ⟨.back,⟨.stay,.stay,.stay,.stay⟩⟩ rfl ?_ ?_
          · simp [a,normalizePlanAt,normalizeApply,NormalizePorts.zip,normalizeBitControl,
              normLeftRead W,normLeftRead O,wordBitRead,wordBitCode]
          · exact ⟨rfl,N,Q,wordBitView_moveLeft _ _ _ _ W,wordBitView_moveLeft _ _ _ _ O,trivial⟩
    | ready =>
      exact normalizeReceiptOne hd .copyDone _ _ ⟨.gather,⟨.stay,.stay,.stay,.stay⟩⟩
        rfl ⟨rfl,N,Q,W,O,trivial⟩
  | erase a n w o =>
    rcases a with ⟨p,qp,qr⟩
    change WordBitView tn n at N
    change WordBitView tq ⟨qp,qr⟩ at Q
    change WordBitView tw w at W
    change WordBitView tout o at O
    cases p with
    | gather =>
      cases qr with
      | nil =>
        refine normalizeReceiptOne hd .gather _ _ ⟨.wipe,⟨.stay,.stay,.stay,.stay⟩⟩ ?_ ?_
        · simp [normalizePlanAt,normalizeBitControl,normRead Q,wordBitRead]
        · exact ⟨rfl,N,Q,W,O,rfl⟩
      | cons b bs =>
        refine normalizeReceiptOne hd .gather _ _ ⟨.gather,⟨.stay,.right,.stay,.stay⟩⟩ ?_ ?_
        · simp [normalizePlanAt,normalizeBitControl,normRead Q,wordBitRead,wordBitCode]
        · exact ⟨rfl,N,wordBitView_gather _ _ _ _ Q,W,O,trivial⟩
    | eraseLeft =>
      change qr = [] at G
      subst qr
      let a : NormalizeBitPlan d := ⟨.wipeProbe,⟨.stay,.left,.stay,.stay⟩⟩
      cases qp with
      | nil =>
        refine normalizeReceiptTwo hd .wipe _ _ a ⟨.wipeDone,⟨.stay,.right,.stay,.stay⟩⟩ rfl ?_ ?_
        · simp [a,normalizePlanAt,normalizeApply,NormalizePorts.zip,normalizeBitControl,
            normLeftRead Q,wordBitRead]
        · exact ⟨rfl,N,normRestore Q,W,O,trivial⟩
      | cons b bs =>
        refine normalizeReceiptTwo hd .wipe _ _ a ⟨.wipe,⟨.stay,.clear,.stay,.stay⟩⟩ rfl ?_ ?_
        · simp [a,normalizePlanAt,normalizeApply,NormalizePorts.zip,normalizeBitControl,
            normLeftRead Q,wordBitRead,wordBitCode]
        · exact ⟨rfl,N,wordBitView_eraseEnd _ _ _ (wordBitView_moveLeft _ _ _ _ Q),W,O,rfl⟩
    | ready =>
      exact normalizeReceiptOne hd .wipeDone _ _ ⟨.ready,⟨.stay,.stay,.stay,.stay⟩⟩
        rfl ⟨rfl,N,Q,W,O,trivial⟩
  | ready n q w o =>
    exact normalizeReceiptOne hd .ready _ _ ⟨.ready,⟨.stay,.stay,.stay,.stay⟩⟩
      rfl ⟨rfl,N,Q,W,O,trivial⟩
  | reject r n q w o =>
    exact normalizeReceiptOne hd (.reject r) _ _ ⟨.reject r,⟨.stay,.stay,.stay,.stay⟩⟩
      rfl ⟨rfl,N,Q,W,O,trivial⟩

theorem normalizeBitExecute {d : Nat} (hd : 0 < d)
    (n : Nat) (s z : ExactDivideState d) (t : NormalizeBitState d)
    (H : NormalizeBitView t s) (R : execute (exactDivideTick hd) n s = (z,[])) :
    NormalizeReceipt hd t z (2*n) := by
  induction n generalizing s t with
  | zero =>
    have E : s = z := congrArg Prod.fst R
    subst z
    exact ⟨0,t,Nat.zero_le _,rfl,H⟩
  | succ n ih =>
    have E := congrArg Prod.fst R
    have B := congrArg Prod.snd R
    rw [execute.eq_2] at E B
    change (execute (exactDivideTick hd) n (exactDivideTick hd s).1).1 = z at E
    change (exactDivideTick hd s).2 ++
      (execute (exactDivideTick hd) n (exactDivideTick hd s).1).2 = [] at B
    have T : execute (exactDivideTick hd) n (exactDivideTick hd s).1 = (z,[]) :=
      Prod.ext E (List.append_eq_nil_iff.mp B).2
    rcases t with ⟨p,ports⟩
    have P : p = normalizeRefPhase s := H.phase
    subst p
    obtain ⟨a,u,ha,A,U⟩ := normalizeBitStep hd s ports H
    obtain ⟨b,v,hb,J,V⟩ := ih _ u U T
    exact ⟨a+b,v,by omega,by simp only [execute_add,A,J,List.nil_append],V⟩

theorem normalizeBitReceipt_le {d : Nat} (hd : 0 < d)
    {s z : ExactDivideState d} {cap : Nat} {t : NormalizeBitState d}
    (H : NormalizeBitView t s) (R : ChargedSegment (exactDivideTick hd) s z [] cap) :
    NormalizeReceipt hd t z (2*cap) := by
  obtain ⟨n,hn,N⟩ := R
  obtain ⟨m,u,hm,U,V⟩ := normalizeBitExecute hd n s z t H N
  exact ⟨m,u,by omega,U,V⟩

/-- Compile a checked exact-divider stage from its actual mounted
input, including nonzero-remainder rejection if that is the endpoint. -/
theorem mountedExactNormalizeBits {d : Nat} (hd : 0 < d)
    (numerator ruler : List Bool) (z : ExactDivideState d) (cap : Nat)
    (H : ChargedSegment (exactDivideTick hd) (exactDivideInput d numerator ruler) z [] cap) :
    NormalizeReceipt hd (normalizeBitMount (exactDivideInput d numerator ruler)) z (2*cap) :=
  normalizeBitReceipt_le hd (normalizeInputView numerator ruler) H

private theorem normalizeReadbackRun {k : Nat} (steps : Nat)
    (s : ExactDivideState (toomFixedDivisor k)) (bank : ToomSampleBank (2*k-1)) :
    execute toomReadbackTick steps (.normalize s bank) =
      let u := execute (exactDivideTick (toomFixedDivisor_pos k)) steps s
      (.normalize u.1 bank,u.2) := by
  induction steps generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,toomReadbackTick,ih]

/-- Link the concrete standard-bit normalization trace to the actual
mounted Toom readback state; the sample bank stays mounted and motionless.
This theorem neither prepares the input numerator nor lowers interpolation. -/
theorem mountedToomNormalizeBits {k : Nat} (numerator ruler : List Bool)
    (bank : ToomSampleBank (2*k-1)) (z : ExactDivideState (toomFixedDivisor k)) (cap : Nat)
    (R : ChargedSegment (exactDivideTick (toomFixedDivisor_pos k))
      (exactDivideInput (toomFixedDivisor k) numerator ruler) z [] cap) :
    ChargedSegment toomReadbackTick
      (.normalize (exactDivideInput (toomFixedDivisor k) numerator ruler) bank)
      (.normalize z bank) [] cap ∧
    NormalizeReceipt (toomFixedDivisor_pos k)
      (normalizeBitMount (exactDivideInput (toomFixedDivisor k) numerator ruler)) z (2*cap) := by
  refine ⟨?_,mountedExactNormalizeBits _ _ _ _ _ R⟩
  obtain ⟨n,hn,N⟩ := R
  exact ⟨n,hn,by rw [normalizeReadbackRun,N]⟩

end PrimeFieldTapeLedger.ReducedAddTape
