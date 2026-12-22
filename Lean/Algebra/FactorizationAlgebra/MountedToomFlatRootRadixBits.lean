import FactorizationAlgebra.MountedToomFlatRootWidth19Bits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- A window uses three fixed wires in an existing board. The two
continuation carriers are present but never inspected or changed. -/
structure FlatAttachedRadixState (k : Nat) (Lane : Type) where
  phase : FlatOperandBitPhase
  bank : Lane → Bool → ContinuationBitTape
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

def flatAttachedRadixPorts {k : Nat} {Lane : Type} (b : Fin 3 ↪ Lane) (s : FlatAttachedRadixState k Lane) :=
  (s.phase, fun i => s.bank (b i))

private def attachedBank {Lane : Type} [DecidableEq Lane] (b : Fin 3 ↪ Lane)
    (changed : Fin 3 → Bool → ContinuationBitTape) (bank : Lane → Bool → ContinuationBitTape)
    (j : Lane) : Bool → ContinuationBitTape :=
  if j=b 0 then changed 0 else if j=b 1 then changed 1 else if j=b 2 then changed 2 else bank j

private theorem attachedBank_selected {Lane : Type} [DecidableEq Lane] (b : Fin 3 ↪ Lane)
    (p : Fin 3 → Bool → ContinuationBitTape) (bank : Lane → Bool → ContinuationBitTape) (i : Fin 3) :
    attachedBank b p bank (b i) = p i := by
  fin_cases i <;> simp [attachedBank,b.injective.eq_iff]

/-- Exactly the old copy/probe/back control, wired directly to the
given physical positions. No word extraction or rebuilding of a pair. -/
def flatAttachedRadixTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : FlatAttachedRadixState k Lane) : FlatAttachedRadixState k Lane × List Bool :=
  let p := flatOperandPortStep s.phase (fun i => s.bank (b i))
  ({s with phase := p.1, bank := attachedBank b p.2 s.bank},[])

theorem flatAttachedRadixTickPorts {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : FlatAttachedRadixState k Lane) :
    flatAttachedRadixPorts b (flatAttachedRadixTick b s).1 =
      flatOperandPortStep s.phase (fun i => s.bank (b i)) := by
  refine Prod.ext ?_ ?_
  · rfl
  · funext i
    exact attachedBank_selected b _ _ i

private theorem attachedRadixTransport {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (n : Nat) (s : FlatAttachedRadixState k Lane) (t : FlatOperandBitState k)
    (h : flatAttachedRadixPorts b s = (t.phase, fun i => t.bank (flatOperandRole t.layout i))) :
    flatAttachedRadixPorts b (execute (flatAttachedRadixTick b) n s).1 =
      ((execute flatOperandBitTick n t).1.phase,
        fun i => (execute flatOperandBitTick n t).1.bank (flatOperandRole (execute flatOperandBitTick n t).1.layout i)) := by
  induction n generalizing s t with
  | zero => exact h
  | succ n ih =>
    have step : flatAttachedRadixPorts b (flatAttachedRadixTick b s).1 =
        ((flatOperandBitTick t).1.phase, fun i => (flatOperandBitTick t).1.bank (flatOperandRole (flatOperandBitTick t).1.layout i)) := by
      rw [flatAttachedRadixTickPorts,flatOperandBitTickPorts]
      exact congrArg (fun q => flatOperandPortStep q.1 q.2) h
    exact ih _ _ step

private theorem attachedRadixKeep {k : Nat} {Lane : Type} [DecidableEq Lane] (b : Fin 3 ↪ Lane)
    (n : Nat) (s : FlatAttachedRadixState k Lane) :
    let t := execute (flatAttachedRadixTick b) n s
    t.2=[] ∧ t.1.stack=s.stack ∧ t.1.depth=s.depth ∧
      ∀ j, (∀ i, j≠b i) → t.1.bank j=s.bank j := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    let s' := (flatAttachedRadixTick b s).1
    have H := ih s'
    refine ⟨H.1,H.2.1,H.2.2.1,fun j N => (H.2.2.2 j N).trans ?_⟩
    change attachedBank b _ s.bank j = s.bank j
    simp only [attachedBank,N,ite_false]

structure FlatAttachedRadixReceipt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (ruler src : List Bool) (start out : FlatAttachedRadixState k Lane) : Prop where
  physical : execute (flatAttachedRadixTick b) (3*ruler.length+3) start = (out,[])
  reference : execute radixWindowTick (2*ruler.length+2) ⟨.copy,⟨[],src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩ =
    (flatOperandPreparedWindow ruler src,[])
  phase : out.phase = .windowReady
  product : WordBitView (out.bank (b 0)) ⟨(src.take ruler.length).reverse,src.drop ruler.length⟩
  rulerRestored : WordBitView (out.bank (b 1)) ⟨[],ruler⟩
  window : WordBitView (out.bank (b 2)) ⟨[],paddedWindow ruler.length src⟩
  width : (paddedWindow ruler.length src).length = ruler.length
  stack : out.stack=start.stack
  depth : out.depth=start.depth
  other : ∀ j, (∀ i, j≠b i) → out.bank j=start.bank j

/-- A full physical copy and rewind on an injective route, using the
same clock and port trace as the mounted operand reader. The three
tracks in the proof comparison are only a projection, never a run of
a second bank in the executable controller. -/
theorem flatAttachedRadixExecute {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : FlatAttachedRadixState k Lane) (ruler src : List Bool)
    (Q : s.phase = .copy)
    (X : WordBitView (s.bank (b 0)) ⟨[],src⟩)
    (W : WordBitView (s.bank (b 1)) ⟨[],ruler⟩)
    (C : WordBitView (s.bank (b 2)) ⟨[],[]⟩) :
    ∃ out, FlatAttachedRadixReceipt b ruler src s out := by
  let a : ToomRoleLayout k := Equiv.refl _
  let route := flatOperandRole a
  let localBank := attachedBank route (fun i => s.bank (b i)) (fun _ => s.bank (b 2))
  let t : FlatOperandBitState k := ⟨s.phase,a,localBank,s.stack,s.depth⟩
  have E (i : Fin 3) : t.bank (flatOperandRole t.layout i) = s.bank (b i) := by
    change localBank (route i)=s.bank (b i)
    exact attachedBank_selected route (fun i => s.bank (b i)) (fun _ => s.bank (b 2)) i
  have V : FlatOperandBitView t ⟨.copy,⟨[],src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩ := by
    refine ⟨Q,fun i => ?_⟩
    rw [E]
    fin_cases i
    · exact X
    · exact W
    · exact C
  obtain ⟨u,Run,View⟩ := flatOperandWindowExecute t ruler src V
  have P : flatAttachedRadixPorts b s=(t.phase,fun i => t.bank (flatOperandRole t.layout i)) :=
    Prod.ext rfl (funext fun i => (E i).symm)
  let n := 3*ruler.length+3
  let out := (execute (flatAttachedRadixTick b) n s).1
  have Match := attachedRadixTransport b n s t P
  change flatAttachedRadixPorts b out=((execute flatOperandBitTick n t).1.phase,_) at Match
  change execute flatOperandBitTick n t=(u,[]) at Run
  rw [Run] at Match
  have A : out.phase=u.phase := congrArg Prod.fst Match
  have B (i : Fin 3) : out.bank (b i)=u.bank (flatOperandRole u.layout i) :=
    congrArg (fun q => q.2 i) Match
  have K := attachedRadixKeep b n s
  refine ⟨out,⟨Prod.ext rfl K.1,?_,A.trans View.phase,?_,?_,?_,
    paddedWindowLength _ _,K.2.1,K.2.2.1,K.2.2.2⟩⟩
  · simpa only [flatOperandPreparedWindow,List.append_nil] using radixWindowRun ruler src []
  · rw [B 0]
    exact View.words 0
  · rw [B 1]
    exact View.words 1
  · rw [B 2]
    exact View.words 2

abbrev FlatRootRadixLane (k : Nat) := ToomGlobalRole k ⊕ Fin 2

private def rootRadixWire {k : Nat} (a : ToomRoleLayout k) (i : Fin 3) : FlatRootRadixLane k :=
  if i=0 then .inl (a (.inl 2)) else if i=1 then .inr 0 else .inr 1

/-- Original raw result, independent caller ruler, independent caller
scratch. The latter two pairs are caller rails, not reclaimed Toom loans. -/
def flatRootRadixRole {k : Nat} (a : ToomRoleLayout k) : Fin 3 ↪ FlatRootRadixLane k :=
  ⟨rootRadixWire a,by intro i j H; fin_cases i <;> fin_cases j <;> simp_all [rootRadixWire]⟩

/-- Enter at the caller's already admitted first copy phase. The entire
original bank is used verbatim and the empty-depth probe's actual
landing is threaded through. No read, write, or remount here. -/
def flatRootRadixEnter {k : Nat} (done : ToomBaseSixParentBoard k) (track : Unit → ContinuationBitTape)
    (caller : Fin 2 → Bool → ContinuationBitTape) : FlatAttachedRadixState k (FlatRootRadixLane k) :=
  ⟨.copy,Sum.elim done.bank caller,done.stack,track⟩

/-- Reuse the precise output of the real root return, on its original
physical lane. Enter after the two paid depth-probe steps and with the
caller's independent ruler and scratch already available. This is a
window receipt; it does not consume a decoder count mark or call a reducer. -/
theorem mountedToomFlatRootRadixWindow {B : Type} {k : Nat} {hk : 0<k} {bank : B}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {normalizedRuler src : List Bool} {cap : Nat}
    {before done : ToomBaseSixParentBoard k}
    (R : FlatActiveReclaimReceipt hk bank [] a p [] normalizedRuler src cap before done)
    (S : ContinuationBitView (toomContinuationCodec k) done.stack [])
    (D : ContinuationBitView toomDepthBitCodec done.depth [])
    (caller : Fin 2 → Bool → ContinuationBitTape) (ruler : List Bool)
    (W : WordBitView (caller 0) ⟨[],ruler⟩) (C : WordBitView (caller 1) ⟨[],[]⟩) :
    let packet : ToomFlatPacket B k :=
      (⟨(bank,toomRoleBlankLoans k),p (a (.inl 0)),p (a (.inl 1)),⟨[],src⟩⟩,a,[])
    ∃ track out, execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2
        ⟨.probe,done.depth⟩=(⟨.retained none,track⟩,[]) ∧
      (mountedToomFlatGlobal B k hk).leave (flatActiveReclaimReturnedRef bank [] a p [] src)=some packet ∧
      FlatAttachedRadixReceipt (flatRootRadixRole a) ruler src (flatRootRadixEnter done track caller) out ∧
      ContinuationBitView (toomContinuationCodec k) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] ∧
      ∀ j : ToomGlobalRole k, j≠a (.inl 2) → out.bank (.inl j)=done.bank j := by
  intro packet
  obtain ⟨track,Probe,Vd,Vs,X,Leave⟩ := mountedToomFlatRootEgress R S D
  obtain ⟨out,E⟩ := flatAttachedRadixExecute (flatRootRadixRole a) (flatRootRadixEnter done track caller)
    ruler src rfl X W C
  refine ⟨track,out,Probe,Leave,E,?_,?_,?_⟩
  · rw [E.stack]
    exact Vs
  · rw [E.depth]
    exact Vd
  · intro j H
    exact E.other (.inl j) (fun i => by
      fin_cases i
      · intro P
        exact H (Sum.inl.inj P)
      · intro P
        cases P
      · intro P
        cases P)

structure FlatAttachedRadixReceiptAt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (ruler src pre : List Bool) (start out : FlatAttachedRadixState k Lane) : Prop where
  physical : execute (flatAttachedRadixTick b) (3*ruler.length+3) start = (out,[])
  reference : execute radixWindowTick (2*ruler.length+2) ⟨.copy,⟨pre,src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩ =
    (flatOperandPreparedWindowAt ruler src pre,[])
  phase : out.phase = .windowReady
  product : WordBitView (out.bank (b 0)) ⟨(src.take ruler.length).reverse++pre,src.drop ruler.length⟩
  rulerRestored : WordBitView (out.bank (b 1)) ⟨[],ruler⟩
  window : WordBitView (out.bank (b 2)) ⟨[],paddedWindow ruler.length src⟩
  width : (paddedWindow ruler.length src).length = ruler.length
  stack : out.stack=start.stack
  depth : out.depth=start.depth
  other : ∀ j, (∀ i, j≠b i) → out.bank j=start.bank j

/-- A full physical copy and rewind on an injective route, using the
same clock and port trace as the mounted operand reader. The three
tracks in the proof comparison are only a projection, never a run of
a second bank in the executable controller. -/
theorem flatAttachedRadixExecuteAt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : FlatAttachedRadixState k Lane) (ruler src pre : List Bool)
    (Q : s.phase = .copy)
    (X : WordBitView (s.bank (b 0)) ⟨pre,src⟩)
    (W : WordBitView (s.bank (b 1)) ⟨[],ruler⟩)
    (C : WordBitView (s.bank (b 2)) ⟨[],[]⟩) :
    ∃ out, FlatAttachedRadixReceiptAt b ruler src pre s out := by
  let a : ToomRoleLayout k := Equiv.refl _
  let route := flatOperandRole a
  let localBank := attachedBank route (fun i => s.bank (b i)) (fun _ => s.bank (b 2))
  let t : FlatOperandBitState k := ⟨s.phase,a,localBank,s.stack,s.depth⟩
  have E (i : Fin 3) : t.bank (flatOperandRole t.layout i) = s.bank (b i) := by
    change localBank (route i)=s.bank (b i)
    exact attachedBank_selected route (fun i => s.bank (b i)) (fun _ => s.bank (b 2)) i
  have V : FlatOperandBitView t ⟨.copy,⟨pre,src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩ := by
    refine ⟨Q,fun i => ?_⟩
    rw [E]
    fin_cases i
    · exact X
    · exact W
    · exact C
  obtain ⟨u,Run,View⟩ := flatOperandWindowExecuteAt t ruler src pre V
  have P : flatAttachedRadixPorts b s=(t.phase,fun i => t.bank (flatOperandRole t.layout i)) :=
    Prod.ext rfl (funext fun i => (E i).symm)
  let n := 3*ruler.length+3
  let out := (execute (flatAttachedRadixTick b) n s).1
  have Match := attachedRadixTransport b n s t P
  change flatAttachedRadixPorts b out=((execute flatOperandBitTick n t).1.phase,_) at Match
  change execute flatOperandBitTick n t=(u,[]) at Run
  rw [Run] at Match
  have A : out.phase=u.phase := congrArg Prod.fst Match
  have B (i : Fin 3) : out.bank (b i)=u.bank (flatOperandRole u.layout i) :=
    congrArg (fun q => q.2 i) Match
  have K := attachedRadixKeep b n s
  refine ⟨out,⟨Prod.ext rfl K.1,?_,A.trans View.phase,?_,?_,?_,
    paddedWindowLength _ _,K.2.1,K.2.2.1,K.2.2.2⟩⟩
  · exact radixWindowRun ruler src pre
  · rw [B 0]
    exact View.words 0
  · rw [B 1]
    exact View.words 1
  · rw [B 2]
    exact View.words 2


theorem flatAttachedRadixSiteIdle {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : FlatAttachedRadixState k Lane) (Q : s.phase=.site) :
    flatAttachedRadixTick b s=(s,[]) := by
  have P : flatOperandPortStep s.phase (fun i => s.bank (b i))=(s.phase,fun i => s.bank (b i)) := by
    rw [Q]
    rfl
  have E : attachedBank b (fun i => s.bank (b i)) s.bank=s.bank := by
    funext j
    by_cases H : ∃ i, j=b i
    · obtain ⟨i,rfl⟩ := H
      exact attachedBank_selected b _ _ i
    · have N (i : Fin 3) : j≠b i := fun A => H ⟨i,A⟩
      simp only [attachedBank,N,ite_false]
  simp only [flatAttachedRadixTick,P,E]

end PrimeFieldTapeLedger.ReducedAddTape
