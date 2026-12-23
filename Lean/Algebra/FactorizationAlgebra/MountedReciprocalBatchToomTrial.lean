import FactorizationAlgebra.MountedReciprocalBatchTrial
import FactorizationAlgebra.MountedToomAmbientRootEntry

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The compact quotient, parked divisor, and trial output are the
literal original lanes. The larger multiplier's remaining loans
are parked outside the high-pass source/ruler/count. -/
structure ReciprocalBatchToomTrialWires {k : Nat} {Lane : Type}
    (b : Fin 3 ↪ Lane) (count : Lane) (a : ToomRoleLayout k) where
  old : ReciprocalBatchTrialWiring b count
  ambient : ToomAmbientWires k Lane
  quotient : ambient.wire (a (.inl 0))=old.wire 0
  divisor : ambient.wire (a (.inl 1))=old.wire 1
  trial : ambient.wire (a (.inl 2))=old.wire 2
  sourceApart : ∀ i, b 0≠ambient.wire i
  rulerApart : ∀ i, b 1≠ambient.wire i
  countApart : ∀ i, count≠ambient.wire i

inductive ReciprocalBatchToomTrialState (k : Nat) (Lane : Type) where
  | prepare (s : ReciprocalBatchTrialState k Lane)
  | product (s : ToomAmbientRootState k Lane)

/-- The real compact rewind is unchanged. At its actual ready fence
one stationary tick admits the shared physical product controller,
rather than entering the schoolbook multiplier. -/
def reciprocalBatchToomTrialTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomTrialWires b count a) :
    ReciprocalBatchToomTrialState k Lane → ReciprocalBatchToomTrialState k Lane × List Bool
  | .prepare (.rewind .ready s) => (.product ⟨.enter,a,s.bank,s.stack,s.depth⟩,[])
  | .prepare s =>
    let t := reciprocalBatchTrialPrefixTick w.old.wire s
    (.prepare t.1,t.2)
  | .product s =>
    let t := toomFullAmbientTick hk H w.ambient s
    (.product t.1,t.2)

private def batchToomTrialFence {k : Nat} {Lane : Type} : ReciprocalBatchTrialState k Lane → Bool
  | .rewind .ready _ => true
  | _ => false

private def batchToomTrialEnter {k : Nat} {Lane : Type} (a : ToomRoleLayout k) :
    ReciprocalBatchTrialState k Lane → ReciprocalBatchToomTrialState k Lane
  | .rewind .ready s => .product ⟨.enter,a,s.bank,s.stack,s.depth⟩
  | s => .prepare s

private theorem batchToomTrialPrefixRoute {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomTrialWires b count a)
    {s t : ReciprocalHighSlotBoard k Lane} {q : List Bool}
    (R : ReciprocalBatchTrialRewound w.old.wire s t q) :
    ChargedSegment (reciprocalBatchToomTrialTick hk H w) (.prepare (.highDone ⟨.done,s⟩))
      (.product ⟨.enter,a,t.bank,t.stack,t.depth⟩) [] (q.length+4) := by
  obtain ⟨n,C,E⟩ := R.steps
  have Run := toomChargedRoute (reciprocalBatchTrialPrefixTick w.old.wire) (reciprocalBatchToomTrialTick hk H w)
    batchToomTrialFence ReciprocalBatchToomTrialState.prepare (batchToomTrialEnter a)
    (by intro s P; cases s with
        | rewind p u => cases p <;> first | contradiction | rfl
        | _ => contradiction)
    (by intro s P; cases s with
        | rewind p u => cases p <;> first | contradiction | rfl
        | _ => rfl)
    (by intro s P; cases s with
        | rewind p u => cases p <;> first | contradiction | rfl
        | _ => contradiction)
    E rfl
  obtain ⟨m,M,F⟩ := Run
  exact ⟨m,by omega,F⟩

private theorem batchToomTrialProductLift {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomTrialWires b count a) (n : Nat) (s : ToomAmbientRootState k Lane) :
    execute (reciprocalBatchToomTrialTick hk H w) n (.product s)=
      let v := execute (toomFullAmbientTick hk H w.ambient) n s
      (.product v.1,v.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,reciprocalBatchToomTrialTick,ih]

/-- Receipt of the original compact rewind, one new stationary
entry tick, and a real common-controller multiplication on the
existing quotient, divisor and trial pairs. -/
structure ReciprocalBatchToomTrialReceipt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomTrialWires b count a) (s : ReciprocalHighSlotBoard k Lane)
    (inlet out : ToomAmbientRootState k Lane) (q p : List Bool) (productTicks : Nat) : Prop where
  admission : ToomAmbientRootInput w.ambient inlet q p
  layout : inlet.layout=a
  physical : ChargedSegment (reciprocalBatchToomTrialTick hk H w) (.prepare (.highDone ⟨.done,s⟩))
    (.product out) [] (q.length+4+productTicks)
  port : toomFullAmbientRootOutput w.ambient a out=some (out.bank (w.old.wire 2))
  phase : out.phase=if q.length≤toomRecursiveCutoff k then .baseDepth (.retained none)
    else .egress (.probe (.retained none))
  quotient : WordBitView (out.bank (b 2)) ⟨[],q⟩
  divisor : WordBitView (out.bank (w.old.wire 1)) ⟨[],p⟩
  trial : WordBitView (out.bank (w.old.wire 2)) ⟨[],flatBaseMixedProduct q p⟩
  loans : ∀ j, WordBitView (out.bank (w.ambient.wire (a (.inr j)))) ⟨[],[]⟩
  stack : ContinuationBitView (toomContinuationCodec k) out.stack []
  depth : ContinuationBitView toomDepthBitCodec out.depth []
  other : ∀ j, (∀ i, j≠w.ambient.wire i) → out.bank j=s.bank j
  source : out.bank (b 0)=s.bank (b 0)
  ruler : out.bank (b 1)=s.bank (b 1)
  count : out.bank count=s.bank count

set_option maxHeartbeats 1500000 in
/-- Attach the actual completed high pass to the shared ambient
multiplier. All added work rails and both empty root carriers are
authenticated at the start of the high pass, not mounted at the
handoff. The product clock is existential; only the rewind/entry
cap and correctness are asserted here. -/
theorem mountedReciprocalBatchToomTrial {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomTrialWires b count a)
    {m : Nat} {src ruler pre : List Bool} {start stop : ReciprocalHighSlotBoard k Lane}
    (F : ReciprocalHighPassReceipt b count m src ruler pre [] [] start stop) (p : List Bool)
    (P : WordBitView (start.bank (w.old.wire 1)) ⟨[],p⟩)
    (O : WordBitView (start.bank (w.old.wire 2)) ⟨[],[]⟩)
    (Loans : ∀ j, WordBitView (start.bank (w.ambient.wire (a (.inr j)))) ⟨[],[]⟩)
    (S : ContinuationBitView (toomContinuationCodec k) start.stack [])
    (D : ContinuationBitView toomDepthBitCodec start.depth [])
    (Fit : p.length≤(reciprocalHighBlocks ruler.length m src).length) :
    let q := reciprocalHighBlocks ruler.length m src
    ∃ inlet out productTicks, ReciprocalBatchToomTrialReceipt hk H w stop inlet out q p productTicks := by
  intro q
  have Q : WordBitView (stop.bank (w.old.wire 0)) ⟨q.reverse,[]⟩ := by
    rw [w.old.quotient]
    simpa only [List.append_nil] using F.compact
  obtain ⟨ready,R⟩ := mountedReciprocalBatchTrialRewound w.old.wire stop q Q
  let inlet : ToomAmbientRootState k Lane := ⟨.enter,a,ready.bank,ready.stack,ready.depth⟩
  have KeepNew (i : Fin 5) : ready.bank (w.old.wire i.succ)=start.bank (w.old.wire i.succ) :=
    (R.other _ (fun N => by
      have E := congrArg Fin.val (w.old.wire.injective N)
      simp only [Fin.val_succ,Fin.val_zero] at E
      omega)).trans
      (F.other _ (w.old.newPorts i).2 (w.old.newPorts i).1)
  have KeepLoan (j : Fin (toomRoleLoanCount k)) :
      ready.bank (w.ambient.wire (a (.inr j)))=start.bank (w.ambient.wire (a (.inr j))) := by
    let l := w.ambient.wire (a (.inr j))
    have NotQ : l≠w.old.wire 0 := by
      rw [← w.quotient]
      intro E
      cases a.injective (w.ambient.wire.injective E)
    refine (R.other l NotQ).trans (F.other l (Ne.symm (w.countApart _)) ?_)
    intro i
    fin_cases i
    · exact (w.sourceApart _).symm
    · exact (w.rulerApart _).symm
    · change l≠b 2
      rw [← w.old.quotient]
      exact NotQ
  have I : ToomAmbientRootInput w.ambient inlet q p := by
    refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
    · change WordBitView (ready.bank (w.ambient.wire (a (.inl 0)))) ⟨[],q⟩
      rw [w.quotient]
      exact R.quotient
    · change WordBitView (ready.bank (w.ambient.wire (a (.inl 1)))) ⟨[],p⟩
      rw [w.divisor,show (1:Fin 6)=(0:Fin 5).succ from rfl,KeepNew]
      exact P
    · change WordBitView (ready.bank (w.ambient.wire (a (.inl 2)))) ⟨[],[]⟩
      rw [w.trial,show (2:Fin 6)=(1:Fin 5).succ from rfl,KeepNew]
      exact O
    · intro j
      change WordBitView (ready.bank (w.ambient.wire (a (.inr j)))) ⟨[],[]⟩
      rw [KeepLoan]
      exact Loans j
    · change ContinuationBitView (toomContinuationCodec k) ready.stack []
      exact (R.stack.trans F.stack).symm ▸ S
    · change ContinuationBitView toomDepthBitCodec ready.depth []
      exact (R.depth.trans F.depth).symm ▸ D
  have Product : ∃ out n, ChargedSegment (toomFullAmbientTick hk H w.ambient) inlet out [] n ∧
      toomFullAmbientRootOutput w.ambient a out=some (out.bank (w.ambient.wire (a (.inl 2)))) ∧
      out.phase=(if q.length≤toomRecursiveCutoff k then .baseDepth (.retained none) else .egress (.probe (.retained none))) ∧
      WordBitView (out.bank (w.ambient.wire (a (.inl 0)))) ⟨[],q⟩ ∧
      WordBitView (out.bank (w.ambient.wire (a (.inl 1)))) ⟨[],p⟩ ∧
      WordBitView (out.bank (w.ambient.wire (a (.inl 2)))) ⟨[],flatBaseMixedProduct q p⟩ ∧
      (∀ j, WordBitView (out.bank (w.ambient.wire (a (.inr j)))) ⟨[],[]⟩) ∧
      ContinuationBitView (toomContinuationCodec k) out.stack [] ∧
      ContinuationBitView toomDepthBitCodec out.depth [] ∧
      (∀ j, (∀ i, j≠w.ambient.wire i) → out.bank j=inlet.bank j) := by
    by_cases Small : q.length≤toomRecursiveCutoff k
    · obtain ⟨out,B⟩ := mountedToomFullAmbientBaseRoot hk H I Small
      exact ⟨out,_,B.physical,B.port,by rw [ite_eq_left Small]; exact B.phase,B.left,B.right,B.product,B.loans,B.stack,B.depth,B.other⟩
    · obtain ⟨_,_,_,out,_,_,_,T⟩ := mountedToomFullAmbientNonleafRoot hk H I (Nat.lt_of_not_ge Small) Fit
      exact ⟨out,_,T.physical,T.finish.outputPort,by rw [ite_eq_right Small]; exact T.finish.phase,T.finish.left,T.finish.right,T.finish.product,
        T.finish.loans,T.finish.stack,T.finish.depth,T.other⟩
  obtain ⟨out,n,C,Port,Phase,Left,Right,Trial,Clean,Stack,Depth,K⟩ := Product
  have Prep := batchToomTrialPrefixRoute hk H w R
  have P₁ : ChargedSegment (reciprocalBatchToomTrialTick hk H w) (.product inlet) (.product out) [] n := by
    obtain ⟨j,J,E⟩ := C
    exact ⟨j,J,by rw [batchToomTrialProductLift,E]⟩
  have Keep (j : Lane) (N : ∀ i, j≠w.ambient.wire i) : out.bank j=stop.bank j :=
    (K j N).trans (R.other j (w.quotient ▸ N (a (.inl 0))))
  rw [w.trial] at Port Trial
  rw [w.divisor] at Right
  rw [w.quotient,w.old.quotient] at Left
  exact ⟨inlet,out,n,I,rfl,by simpa only [List.nil_append] using Prep.join P₁,
    Port,Phase,Left,Right,Trial,Clean,Stack,Depth,Keep,Keep _ w.sourceApart,Keep _ w.rulerApart,Keep _ w.countApart⟩

end PrimeFieldTapeLedger.ReducedAddTape
