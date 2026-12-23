import FactorizationAlgebra.MountedReciprocalBatchCorrectionLoop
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
handoff. The exact proved physical root budget is charged once,
after the compact rewind and one paid admission tick. -/
theorem mountedReciprocalBatchToomTrialMetered {k : Nat} {Lane : Type} [DecidableEq Lane]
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
    ∃ inlet out, ReciprocalBatchToomTrialReceipt hk H w stop inlet out q p
      (toomFullAmbientRootPhysicalBudget k q.length p.length) := by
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
  obtain ⟨out,M⟩ := mountedToomFullAmbientMeteredRoot hk H I Fit
  have Port := M.port
  have Left := M.left
  have Right := M.right
  have Trial := M.product
  change toomFullAmbientRootOutput w.ambient a out=some (out.bank (w.ambient.wire (a (.inl 2)))) at Port
  change WordBitView (out.bank (w.ambient.wire (a (.inl 0)))) ⟨[],q⟩ at Left
  change WordBitView (out.bank (w.ambient.wire (a (.inl 1)))) ⟨[],p⟩ at Right
  change WordBitView (out.bank (w.ambient.wire (a (.inl 2)))) ⟨[],flatBaseMixedProduct q p⟩ at Trial
  have Prep := batchToomTrialPrefixRoute hk H w R
  have P₁ : ChargedSegment (reciprocalBatchToomTrialTick hk H w) (.product inlet) (.product out) []
      (toomFullAmbientRootPhysicalBudget k q.length p.length) := by
    obtain ⟨j,J,E⟩ := M.physical
    exact ⟨j,J,by rw [batchToomTrialProductLift,E]⟩
  have Keep (j : Lane) (N : ∀ i, j≠w.ambient.wire i) : out.bank j=stop.bank j :=
    (M.other j N).trans (R.other j (w.quotient ▸ N (a (.inl 0))))
  rw [w.trial] at Port Trial
  rw [w.divisor] at Right
  rw [w.quotient,w.old.quotient] at Left
  exact ⟨inlet,out,I,rfl,by simpa only [List.nil_append] using Prep.join P₁,
    Port,M.phase,Left,Right,Trial,M.loans,M.stack,M.depth,Keep,Keep _ w.sourceApart,Keep _ w.rulerApart,Keep _ w.countApart⟩

/-- The unmetered statement follows from the same physical run. -/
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
  obtain ⟨inlet,out,T⟩ := mountedReciprocalBatchToomTrialMetered hk H w F p P O Loans S D Fit
  exact ⟨inlet,out,toomFullAmbientRootPhysicalBudget k q.length p.length,T⟩

/-- The rewind/admission charge adds a linear term to the shared
root's fixed-arity power envelope. This counts only the resident
trial call on this router, not the first product or a two-tape
simulation. -/
theorem reciprocalBatchToomTrialBudget_rpow {k X Y : Nat} (K : 2≤k) (Fit : Y≤X) :
    ((X+4+toomFullAmbientRootPhysicalBudget k X Y : ℕ) : ℝ) ≤
      ((X+4 : ℕ) : ℝ) +
        (((toomFullAmbientChildBodyBaseCap k+toomFullAmbientChildLevelCharge k : ℕ) : ℝ)*
          (toomPointCount k : ℝ)*(max 1 (X-toomRecursiveCutoff k) : ℕ)^(toomFullAmbientChildExponent k)+
          ((4*toomRecursiveCutoff k+8 : ℕ) : ℝ)) := by
  rw [Nat.cast_add]
  exact add_le_add (le_refl _) (toomFullAmbientRootPhysicalBudget_rpow K Fit)

/-- The first product's original output is exactly the source of the
marked high pass. Its parked ruler, compact destination and count
are outside all first-product roles, including the loans. -/
structure ReciprocalBatchToomFirstWires {k : Nat} {Lane : Type}
    (b : Fin 3 ↪ Lane) (count : Lane) (a : ToomRoleLayout k) where
  ambient : ToomAmbientWires k Lane
  source : ambient.wire (a (.inl 2))=b 0
  rulerApart : ∀ i, b 1≠ambient.wire i
  compactApart : ∀ i, b 2≠ambient.wire i
  countApart : ∀ i, count≠ambient.wire i
  countSeparate : ∀ i, b i≠count

inductive ReciprocalBatchToomFirstState (k : Nat) (Lane : Type) where
  | product (s : ToomAmbientRootState k Lane)
  | high (s : ReciprocalHighPassBoard k Lane)

/-- Rebind only the finite phase on actual root completion. The
first product's heads and both live continuation carriers are
literally the ones used by the high pass. -/
def reciprocalBatchToomFirstHighStart {k : Nat} {Lane : Type} (out : ToomAmbientRootState k Lane) :
    ReciprocalHighSlotBoard k Lane :=
  ⟨false,.skip,out.bank,out.stack,out.depth⟩

private def batchToomFirstDone {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (a : ToomRoleLayout k) (s : ToomAmbientRootState k Lane) : Bool :=
  (toomFullAmbientRootOutput b a s).isSome

/-- Dispatch the actual common multiplier to the unchanged marked
high-pass controller. Admission is one stationary tick, before
any count marker is inspected or consumed. -/
def reciprocalBatchToomFirstTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomFirstWires b count a) :
    ReciprocalBatchToomFirstState k Lane → ReciprocalBatchToomFirstState k Lane × List Bool
  | .product s =>
    if batchToomFirstDone w.ambient a s then (.high ⟨.choose,reciprocalBatchToomFirstHighStart s⟩,[])
    else let t := toomFullAmbientTick hk H w.ambient s; (.product t.1,t.2)
  | .high s =>
    let t := reciprocalHighPassTick b count s
    (.high t.1,t.2)

private theorem batchToomFirstRootIdle {k : Nat} {Lane : Type}
    (hk : 0<k) (H : 1<k) (b : ToomAmbientWires k Lane) (a : ToomRoleLayout k)
    (s : ToomAmbientRootState k Lane) (D : batchToomFirstDone b a s=true) :
    toomFullAmbientTick hk H b s=(s,[]) := by
  rcases s with ⟨p,layout,bank,stack,depth⟩
  have B : (fun j => match b.role j with | some i => bank (b.wire i) | none => bank j)=bank := by
    funext j
    split
    · rename_i i E
      rw [b.exactRole E]
    · rfl
  change (match p with
    | .baseDepth (.retained none) | .egress (.probe (.retained none)) =>
      some (bank (b.wire (a (.inl 2))))
    | _ => none).isSome=true at D
  split at D
  · change ((⟨.baseDepth (.retained none),layout,
      (fun j => match b.role j with | some i => bank (b.wire i) | none => bank j),stack,depth⟩ :
        ToomAmbientRootState k Lane),[])=_
    rw [B]
  · change ((⟨.egress (.probe (.retained none)),layout,
      (fun j => match b.role j with | some i => bank (b.wire i) | none => bank j),stack,depth⟩ :
        ToomAmbientRootState k Lane),[])=_
    rw [B]
  · contradiction

private theorem batchToomFirstHighLift {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomFirstWires b count a) (n : Nat) (s : ReciprocalHighPassBoard k Lane) :
    execute (reciprocalBatchToomFirstTick hk H w) n (.high s)=
      let v := execute (reciprocalHighPassTick b count) n s
      (.high v.1,v.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,reciprocalBatchToomFirstTick,ih]

structure ReciprocalBatchToomFirstReceipt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomFirstWires b count a) (m : Nat) (xs ys ruler outPre countPre : List Bool)
    (start out : ToomAmbientRootState k Lane) (done : ReciprocalHighSlotBoard k Lane) : Prop where
  root : ToomFullAmbientMeteredRoot hk H w.ambient xs ys start out
  port : toomFullAmbientRootOutput w.ambient a out=some (out.bank (b 0))
  admit : ChargedSegment (reciprocalBatchToomFirstTick hk H w) (.product start)
    (.high ⟨.choose,reciprocalBatchToomFirstHighStart out⟩) []
    (toomFullAmbientRootPhysicalBudget k xs.length ys.length+1)
  high : ReciprocalHighPassReceipt b count m (flatBaseMixedProduct xs ys) ruler [] outPre countPre
    (reciprocalBatchToomFirstHighStart out) done
  physical : ChargedSegment (reciprocalBatchToomFirstTick hk H w) (.product start) (.high ⟨.done,done⟩) []
    (toomFullAmbientRootPhysicalBudget k xs.length ys.length+1+(m*(6*ruler.length+9)+1))
  other : ∀ j, (∀ i, j≠w.ambient.wire i) → j≠count → (∀ i, j≠b i) → done.bank j=start.bank j

set_option maxHeartbeats 1300000 in
/-- The mounted first product is executed once by the metered
physical multiplier. Its original occupied result pair, parked
ruler/count and compact prefix are consumed by the paid existing
high pass, with no reset, remount or schoolbook substitute. -/
theorem mountedReciprocalBatchToomFirst {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomFirstWires b count a) (m : Nat)
    {start : ToomAmbientRootState k Lane} {xs ys ruler outPre countPre : List Bool}
    (I : ToomAmbientRootInput w.ambient start xs ys) (Layout : start.layout=a) (Fit : ys.length≤xs.length)
    (R : WordBitView (start.bank (b 1)) ⟨[],ruler⟩)
    (Q : WordBitView (start.bank (b 2)) ⟨outPre,[]⟩)
    (C : WordBitView (start.bank count) ⟨countPre,List.replicate m true⟩) :
    ∃ out done, ReciprocalBatchToomFirstReceipt hk H w m xs ys ruler outPre countPre start out done := by
  obtain ⟨out,M⟩ := mountedToomFullAmbientMeteredRoot hk H I Fit
  have Port := M.port
  rw [Layout,w.source] at Port
  have Product := M.product
  rw [Layout,w.source] at Product
  have End : batchToomFirstDone w.ambient a out=true := by
    simp only [batchToomFirstDone,Port,Option.isSome_some]
  obtain ⟨n,N,Exec⟩ := M.physical
  obtain ⟨j,J,Enter⟩ := toomChargedRoute (toomFullAmbientTick hk H w.ambient) (reciprocalBatchToomFirstTick hk H w)
    (batchToomFirstDone w.ambient a) ReciprocalBatchToomFirstState.product
    (fun s => .high ⟨.choose,reciprocalBatchToomFirstHighStart s⟩)
    (batchToomFirstRootIdle hk H w.ambient a)
    (by intro s E; simp only [reciprocalBatchToomFirstTick,E,Bool.false_eq_true,ite_false])
    (by intro s E; simp only [reciprocalBatchToomFirstTick,E,ite_true]) Exec End
  have Admit : ChargedSegment (reciprocalBatchToomFirstTick hk H w) (.product start)
      (.high ⟨.choose,reciprocalBatchToomFirstHighStart out⟩) []
      (toomFullAmbientRootPhysicalBudget k xs.length ys.length+1) :=
    ⟨j,by omega,Enter⟩
  have R' : WordBitView (out.bank (b 1)) ⟨[],ruler⟩ := (M.other _ w.rulerApart).symm ▸ R
  have Q' : WordBitView (out.bank (b 2)) ⟨outPre,[]⟩ := (M.other _ w.compactApart).symm ▸ Q
  have C' : WordBitView (out.bank count) ⟨countPre,List.replicate m true⟩ := (M.other _ w.countApart).symm ▸ C
  obtain ⟨done,F⟩ := mountedReciprocalHighPass b count w.countSeparate m
    (reciprocalBatchToomFirstHighStart out) (flatBaseMixedProduct xs ys) ruler [] outPre countPre Product
    R' Q' C'
  have Pass : ChargedSegment (reciprocalBatchToomFirstTick hk H w)
      (.high ⟨.choose,reciprocalBatchToomFirstHighStart out⟩) (.high ⟨.done,done⟩) [] (m*(6*ruler.length+9)+1) := by
    obtain ⟨l,L,E⟩ := F.physical
    exact ⟨l,L,by rw [batchToomFirstHighLift,E]⟩
  exact ⟨out,done,M,Port,Admit,F,by simpa only [List.nil_append] using Admit.join Pass,
    fun j A N B => (F.other j N B).trans (M.other j A)⟩

/-- Both calls share the real loan pairs. The divisor and trial
destination are parked during the first call; no first-call owner
may overwrite them. The real high-pass output is already the
second call's compact quotient by its existing wiring contract. -/
structure ReciprocalBatchToomProductWires {k : Nat} {Lane : Type}
    (b : Fin 3 ↪ Lane) (count : Lane) (a₁ a₂ : ToomRoleLayout k) where
  first : ReciprocalBatchToomFirstWires b count a₁
  trial : ReciprocalBatchToomTrialWires b count a₂
  divisorApart : ∀ i, trial.old.wire 1≠first.ambient.wire i
  trialApart : ∀ i, trial.old.wire 2≠first.ambient.wire i
  sharedLoans : ∀ j, ∃ i, trial.ambient.wire (a₂ (.inr j))=first.ambient.wire (a₁ (.inr i))

inductive ReciprocalBatchToomProductState (k : Nat) (Lane : Type) where
  | first (s : ReciprocalBatchToomFirstState k Lane)
  | trial (s : ReciprocalBatchToomTrialState k Lane)

/-- The marked high pass ends on its real blank-count gate. One
stationary tick hands that literal returned board to the existing
rewind/trial controller, without consuming another mark or
copying any tape or continuation. -/
def reciprocalBatchToomProductsTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomProductWires b count a₁ a₂) :
    ReciprocalBatchToomProductState k Lane → ReciprocalBatchToomProductState k Lane × List Bool
  | .first (.high ⟨.done,s⟩) => (.trial (.prepare (.highDone ⟨.done,s⟩)),[])
  | .first s =>
    let t := reciprocalBatchToomFirstTick hk H w.first s
    (.first t.1,t.2)
  | .trial s =>
    let t := reciprocalBatchToomTrialTick hk H w.trial s
    (.trial t.1,t.2)

private def batchToomProductsFirstDone {k : Nat} {Lane : Type} :
    ReciprocalBatchToomFirstState k Lane → Bool
  | .high ⟨.done,_⟩ => true
  | _ => false

private def batchToomProductsTrialEnter {k : Nat} {Lane : Type} :
    ReciprocalBatchToomFirstState k Lane → ReciprocalBatchToomProductState k Lane
  | .high ⟨.done,s⟩ => .trial (.prepare (.highDone ⟨.done,s⟩))
  | s => .first s

private theorem batchToomProductsTrialLift {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomProductWires b count a₁ a₂) (n : Nat) (s : ReciprocalBatchToomTrialState k Lane) :
    execute (reciprocalBatchToomProductsTick hk H w) n (.trial s)=
      let v := execute (reciprocalBatchToomTrialTick hk H w.trial) n s
      (.trial v.1,v.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,reciprocalBatchToomProductsTick,ih]

/-- The two original root calls, the marked pass and compact rewind,
and the two actual stationary transfers, each charged once. -/
def reciprocalBatchToomProductsBudget (k X Y m w q p : Nat) : Nat :=
  (toomFullAmbientRootPhysicalBudget k X Y+1+(m*(6*w+9)+1))+1+
    (q+4+toomFullAmbientRootPhysicalBudget k q p)

structure ReciprocalBatchToomProductsReceipt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomProductWires b count a₁ a₂) (m : Nat) (xs ys ruler divisor : List Bool)
    (start firstOut : ToomAmbientRootState k Lane) (highOut : ReciprocalHighSlotBoard k Lane)
    (trialIn out : ToomAmbientRootState k Lane) : Prop where
  first : ReciprocalBatchToomFirstReceipt hk H w.first m xs ys ruler [] [] start firstOut highOut
  trial : let q := reciprocalHighBlocks ruler.length m (flatBaseMixedProduct xs ys)
    ReciprocalBatchToomTrialReceipt hk H w.trial highOut trialIn out q divisor
      (toomFullAmbientRootPhysicalBudget k q.length divisor.length)
  physical : ChargedSegment (reciprocalBatchToomProductsTick hk H w) (.first (.product start)) (.trial (.product out)) []
    (reciprocalBatchToomProductsBudget k xs.length ys.length m ruler.length (m*ruler.length) divisor.length)
  firstFit : ys.length≤xs.length
  trialFit : divisor.length≤m*ruler.length
  other : ∀ j, (∀ i, j≠w.first.ambient.wire i) → (∀ i, j≠w.trial.ambient.wire i) →
    j≠count → (∀ i, j≠b i) → out.bank j=start.bank j

set_option maxHeartbeats 1500000 in
/-- Actual resident reciprocal products and compact high-half pass on
one original board. Both multiplication legs use the same common
physical Toom machine and its true terminal product observer. The
first call actually releases the shared loans used by the second;
the original raw high-source and already consumed count remain
at their cursors through the second call. -/
theorem mountedReciprocalBatchToomProducts {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomProductWires b count a₁ a₂) (m : Nat)
    {start : ToomAmbientRootState k Lane} {xs ys ruler divisor : List Bool}
    (I : ToomAmbientRootInput w.first.ambient start xs ys) (Layout : start.layout=a₁)
    (Fit : ys.length≤xs.length) (TrialFit : divisor.length≤m*ruler.length)
    (R : WordBitView (start.bank (b 1)) ⟨[],ruler⟩)
    (Q : WordBitView (start.bank (b 2)) ⟨[],[]⟩)
    (C : WordBitView (start.bank count) ⟨[],List.replicate m true⟩)
    (P : WordBitView (start.bank (w.trial.old.wire 1)) ⟨[],divisor⟩)
    (O : WordBitView (start.bank (w.trial.old.wire 2)) ⟨[],[]⟩) :
    ∃ firstOut highOut trialIn out, ReciprocalBatchToomProductsReceipt hk H w m xs ys ruler divisor
      start firstOut highOut trialIn out := by
  obtain ⟨firstOut,highOut,F⟩ := mountedReciprocalBatchToomFirst hk H w.first m I Layout Fit R Q C
  have P₁ : WordBitView (firstOut.bank (w.trial.old.wire 1)) ⟨[],divisor⟩ :=
    (F.root.other _ w.divisorApart).symm ▸ P
  have O₁ : WordBitView (firstOut.bank (w.trial.old.wire 2)) ⟨[],[]⟩ :=
    (F.root.other _ w.trialApart).symm ▸ O
  have Loans (j : Fin (toomRoleLoanCount k)) : WordBitView
      ((reciprocalBatchToomFirstHighStart firstOut).bank (w.trial.ambient.wire (a₂ (.inr j)))) ⟨[],[]⟩ := by
    obtain ⟨i,E⟩ := w.sharedLoans j
    change WordBitView (firstOut.bank (w.trial.ambient.wire (a₂ (.inr j)))) ⟨[],[]⟩
    have Clean := F.root.loans i
    rw [Layout] at Clean
    rw [E]
    exact Clean
  have QLength := reciprocalHighBlocks_length ruler.length m (flatBaseMixedProduct xs ys)
  obtain ⟨trialIn,out,T⟩ := mountedReciprocalBatchToomTrialMetered hk H w.trial F.high divisor P₁ O₁
    Loans F.root.stack F.root.depth (by rw [QLength]; exact TrialFit)
  obtain ⟨n,N,First⟩ := F.physical
  obtain ⟨j,J,Enter⟩ := toomChargedRoute (reciprocalBatchToomFirstTick hk H w.first)
    (reciprocalBatchToomProductsTick hk H w) batchToomProductsFirstDone
    ReciprocalBatchToomProductState.first batchToomProductsTrialEnter
    (by intro s E; cases s with
        | product _ => contradiction
        | high s => cases s with
          | mk phase board => cases phase <;> first | contradiction | rfl)
    (by intro s E; cases s with
        | product _ => rfl
        | high s => cases s with
          | mk phase board => cases phase <;> first | contradiction | rfl)
    (by intro s E; cases s with
        | product _ => contradiction
        | high s => cases s with
          | mk phase board => cases phase <;> first | contradiction | rfl)
    First rfl
  have Head : ChargedSegment (reciprocalBatchToomProductsTick hk H w) (.first (.product start))
      (.trial (.prepare (.highDone ⟨.done,highOut⟩))) []
      ((toomFullAmbientRootPhysicalBudget k xs.length ys.length+1+(m*(6*ruler.length+9)+1))+1) :=
    ⟨j,by omega,Enter⟩
  have Tail : ChargedSegment (reciprocalBatchToomProductsTick hk H w) (.trial (.prepare (.highDone ⟨.done,highOut⟩)))
      (.trial (.product out)) []
      ((reciprocalHighBlocks ruler.length m (flatBaseMixedProduct xs ys)).length+4+
        toomFullAmbientRootPhysicalBudget k (reciprocalHighBlocks ruler.length m (flatBaseMixedProduct xs ys)).length divisor.length) := by
    obtain ⟨l,L,E⟩ := T.physical
    exact ⟨l,L,by rw [batchToomProductsTrialLift,E]⟩
  have Whole : ChargedSegment (reciprocalBatchToomProductsTick hk H w) (.first (.product start)) (.trial (.product out)) []
      (reciprocalBatchToomProductsBudget k xs.length ys.length m ruler.length (m*ruler.length) divisor.length) := by
    rw [QLength] at Tail
    simpa only [reciprocalBatchToomProductsBudget,List.nil_append] using Head.join Tail
  exact ⟨firstOut,highOut,trialIn,out,F,T,Whole,Fit,TrialFit,fun j A B N C => (T.other j B).trans (F.other j A N C)⟩

/-- Original raw/trial/ruler/divisor pairs and the independently
parked correction rails. The spent high-pass count is re-used. -/
structure ReciprocalBatchToomCorrectionWires {k : Nat} {Lane : Type}
    (b : Fin 3 ↪ Lane) (count : Lane) (a₁ a₂ : ToomRoleLayout k) where
  products : ReciprocalBatchToomProductWires b count a₁ a₂
  corr : BatchCorrectionWires Lane
  trial : corr 1=products.trial.old.wire 2
  width : corr 2=b 1
  divisor : corr 4=products.trial.old.wire 1
  countApart : ∀ i, corr i≠count
  parked : ∀ i, i≠1 → i≠2 → i≠4 →
    (∀ j, corr i≠products.first.ambient.wire j) ∧ (∀ j, corr i≠products.trial.ambient.wire j) ∧
    ∀ j, corr i≠b j

def reciprocalBatchToomCorrectionStart {k : Nat} {Lane : Type} (out : ToomAmbientRootState k Lane) :
    FlatAttachedRadixState k Lane :=
  ⟨.copy,out.bank,out.stack,out.depth⟩

inductive ReciprocalBatchToomCorrectionState (k : Nat) (Lane : Type) where
  | products (s : ReciprocalBatchToomProductState k Lane)
  | correction (s : BatchCorrectionEgressState k Lane)

private def batchToomCorrectionDone {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (a : ToomRoleLayout k) : ReciprocalBatchToomProductState k Lane → Bool
  | .trial (.product s) => batchToomFirstDone b a s
  | _ => false

private def batchToomCorrectionEnter {k : Nat} {Lane : Type} :
    ReciprocalBatchToomProductState k Lane → ReciprocalBatchToomCorrectionState k Lane
  | .trial (.product out) => .correction (.loop (.rewindCount .rewindStart (reciprocalBatchToomCorrectionStart out)))
  | s => .products s

/-- Only the true second-root terminal can enter correction. A
stationary tick hands over the literal board, then the old counted
rewind, strips, emitter and final output rewind run unchanged. -/
def reciprocalBatchToomCorrectionTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) :
    ReciprocalBatchToomCorrectionState k Lane → ReciprocalBatchToomCorrectionState k Lane × List Bool
  | .products s =>
    if batchToomCorrectionDone w.products.trial.ambient a₂ s then (batchToomCorrectionEnter s,[])
    else let v := reciprocalBatchToomProductsTick hk H w.products s; (.products v.1,v.2)
  | .correction s =>
    let v := batchCorrectionEgressTick w.corr count s
    (.correction v.1,v.2)

private theorem batchToomCorrectionIdle {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ReciprocalBatchToomProductState k Lane)
    (D : batchToomCorrectionDone w.products.trial.ambient a₂ s=true) :
    reciprocalBatchToomProductsTick hk H w.products s=(s,[]) := by
  cases s with
  | first _ => contradiction
  | trial t =>
    cases t with
    | prepare _ => contradiction
    | product r =>
      change batchToomFirstDone w.products.trial.ambient a₂ r=true at D
      simp only [reciprocalBatchToomProductsTick,reciprocalBatchToomTrialTick,
        batchToomFirstRootIdle hk H w.products.trial.ambient a₂ r D]

private theorem batchToomCorrectionLift {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (n : Nat) (s : BatchCorrectionEgressState k Lane) :
    execute (reciprocalBatchToomCorrectionTick hk H w) n (.correction s)=
      let v := execute (batchCorrectionEgressTick w.corr count) n s
      (.correction v.1,v.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,reciprocalBatchToomCorrectionTick,ih]

private theorem batchToomMixedProductValue (a b : List Bool) :
    represented id (flatBaseMixedProduct a b)=represented id a*represented id b := by
  have P : represented id a*represented id b<2^(a.length+b.length) := by
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (represented_lt id a).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (represented_lt id b) (Nat.two_pow_pos _))
  unfold flatBaseMixedProduct canonicalBits
  rw [represented_map]
  exact (encode_read _ _ 0 0 P (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

def reciprocalBatchToomCorrectionBudget (k X Y m w p pre bits : Nat) : Nat :=
  (reciprocalBatchToomProductsBudget k X Y m w (m*w) p+1)+
    ((m+3)+(m*(16*w+26)+1)+pre+bits+4)

structure ReciprocalBatchToomCorrectionReceipt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂)
    (m : Nat) (wideIn recip div ruler ow raw past bits : List Bool)
    (start firstOut : ToomAmbientRootState k Lane) (highOut : ReciprocalHighSlotBoard k Lane)
    (trialIn arithmetic : ToomAmbientRootState k Lane) (ready stop out : FlatAttachedRadixState k Lane) : Prop where
  products : ReciprocalBatchToomProductsReceipt hk H w.products m wideIn recip ruler div
    start firstOut highOut trialIn arithmetic
  countRewind : BatchCorrectionCountRewind w.corr count m (reciprocalBatchToomCorrectionStart arithmetic) ready
  corrected : let first := flatBaseMixedProduct wideIn recip
    let trial := flatBaseMixedProduct (reciprocalHighBlocks ruler.length m first) div
    BatchCorrectionLoopReceipt w.corr count m ready stop raw trial [] [] div ruler ow past [] bits
  egress : BatchCorrectionOutputRewind w.corr count stop out past bits
  physical : ChargedSegment (reciprocalBatchToomCorrectionTick hk H w) (.products (.first (.product start)))
    (.correction (.ready out)) bits
    (reciprocalBatchToomCorrectionBudget k wideIn.length recip.length m ruler.length div.length
      past.length bits.length)
  correctionWidth : ow.length+1≤ruler.length
  emittedWidth : bits.length=m*ow.length
  other : ∀ j, j≠count → (∀ i, j≠w.corr i) → out.bank j=arithmetic.bank j

set_option maxHeartbeats 2200000 in
/-- The arithmetic guard is derived from the exact occupied returns
of the two genuine products. The original count rewinds and is
consumed once more by the unchanged correction pass; at egress
the output alone rewinds. No slots or products are recreated. -/
theorem mountedReciprocalBatchToomCorrection {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (xs : List Nat)
    {p : Nat} {recip div ruler ow raw past : List Bool}
    {start firstOut : ToomAmbientRootState k Lane} {highOut : ReciprocalHighSlotBoard k Lane}
    {trialIn arithmetic : ToomAmbientRootState k Lane}
    (T : ReciprocalBatchToomProductsReceipt hk H w.products xs.length (packFixedBlocks (2*ruler.length) xs)
      recip ruler div start firstOut highOut trialIn arithmetic)
    (Bound : ∀ n ∈ xs, n<2^ruler.length)
    (Raw : represented id raw=represented id (packFixedBlocks ruler.length xs))
    (Small : ow.length+1≤ruler.length) (P : 1<p) (O : p≤2^ow.length) (D : represented id div=p)
    (Cert : ReciprocalCertificate p ruler.length (represented id recip))
    (R : WordBitView (start.bank (w.corr 0)) ⟨[],raw⟩)
    (OW : WordBitView (start.bank (w.corr 3)) ⟨[],ow⟩)
    (Blank : ∀ i : Fin 10, 5 ≤ i.val → i.val ≤ 8 → WordBitView (start.bank (w.corr i)) ⟨[],[]⟩)
    (Out : WordBitView (start.bank (w.corr 9)) ⟨past,[]⟩) :
    ∃ ready stop out, ReciprocalBatchToomCorrectionReceipt hk H w xs.length (packFixedBlocks (2*ruler.length) xs)
      recip div ruler ow raw past (packFixedBlocks ow.length (xs.map (·%p))) start firstOut highOut trialIn arithmetic
      ready stop out := by
  let m := xs.length
  let wideIn := packFixedBlocks (2*ruler.length) xs
  let first := flatBaseMixedProduct wideIn recip
  let q := reciprocalHighBlocks ruler.length m first
  let trial := flatBaseMixedProduct q div
  let bits := packFixedBlocks ow.length (xs.map (·%p))
  let s := reciprocalBatchToomCorrectionStart arithmetic
  have Park (i : Fin 10) (A : i≠1) (B : i≠2) (C : i≠4) : s.bank (w.corr i)=start.bank (w.corr i) :=
    T.other _ (w.parked i A B C).1 (w.parked i A B C).2.1 (w.countApart i) (w.parked i A B C).2.2
  have Input : BatchCorrectionSlotInput w.corr s raw trial [] [] div ruler ow past := by
    refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [Park 0 (by decide) (by decide) (by decide)]; exact R
    · rw [w.trial]; exact T.trial.trial
    · change WordBitView (arithmetic.bank (w.corr 2)) _
      rw [w.width,T.trial.ruler]
      exact T.first.high.rulerRestored
    · rw [Park 3 (by decide) (by decide) (by decide)]; exact OW
    · rw [w.divisor]; exact T.trial.divisor
    · rw [Park 5 (by decide) (by decide) (by decide)]; exact Blank 5 (by decide) (by decide)
    · rw [Park 6 (by decide) (by decide) (by decide)]; exact Blank 6 (by decide) (by decide)
    · rw [Park 7 (by decide) (by decide) (by decide)]; exact Blank 7 (by decide) (by decide)
    · rw [Park 8 (by decide) (by decide) (by decide)]; exact Blank 8 (by decide) (by decide)
    · rw [Park 9 (by decide) (by decide) (by decide)]; exact Out
  have Mark : WordBitView (s.bank count) ⟨List.replicate m true,[]⟩ := by
    change WordBitView (arithmetic.bank count) _
    rw [T.trial.count]
    simpa only [List.append_nil] using T.first.high.countDone
  obtain ⟨ready,C⟩ := mountedReciprocalBatchCorrectionCountRewind w.corr count m s Mark
  have K (i : Fin 10) : ready.bank (w.corr i)=s.bank (w.corr i) := C.other _ (w.countApart i)
  have Fresh : BatchCorrectionSlotInput w.corr ready raw trial [] [] div ruler ow past :=
    ⟨C.phase.trans Input.phase,(K 0).symm ▸ Input.raw,(K 1).symm ▸ Input.trial,(K 2).symm ▸ Input.width,
      (K 3).symm ▸ Input.outWidth,(K 4).symm ▸ Input.divisor,(K 5).symm ▸ Input.blankX,
      (K 6).symm ▸ Input.blankV,(K 7).symm ▸ Input.diff0,(K 8).symm ▸ Input.diff1,(K 9).symm ▸ Input.output⟩
  have Valid : batchCorrectionTrials p (represented id recip) ruler.length m raw trial := by
    apply batchCorrectionTrials_ofProduct P Cert xs raw first trial Bound Raw (batchToomMixedProductValue wideIn recip)
    change represented id (flatBaseMixedProduct q div)=_
    dsimp only [q]
    rw [batchToomMixedProductValue,D,reciprocalHighBlocks_eqPack]
  obtain ⟨stop,L⟩ := mountedReciprocalBatchCorrectionLoop w.corr count w.countApart m ready raw trial [] []
    div ruler ow past [] Fresh C.countReady Small (by omega) O D Cert Valid
  rw [batchCorrectionResidueBits_ofProduct xs raw Bound Raw] at L
  have Loop : ChargedSegment (batchCorrectionLoopTick w.corr count) (.rewindCount .rewindStart s) (.done stop) bits
      ((m+3)+(m*(16*ruler.length+26)+1)) := by
    simpa only [List.nil_append] using C.physical.join L.physical
  obtain ⟨out,Egress,E⟩ := mountedReciprocalBatchCorrectionEgress w.corr count _ stop past bits _ Loop L.working.output
  have Done : batchToomCorrectionDone w.products.trial.ambient a₂ (.trial (.product arithmetic))=true := by
    simp only [batchToomCorrectionDone,batchToomFirstDone,T.trial.port,Option.isSome_some]
  obtain ⟨n,N,Exec⟩ := T.physical
  obtain ⟨j,J,Enter⟩ := toomChargedRoute (reciprocalBatchToomProductsTick hk H w.products)
    (reciprocalBatchToomCorrectionTick hk H w) (batchToomCorrectionDone w.products.trial.ambient a₂)
    ReciprocalBatchToomCorrectionState.products batchToomCorrectionEnter (batchToomCorrectionIdle hk H w)
    (by intro a F; simp only [reciprocalBatchToomCorrectionTick,F,Bool.false_eq_true,ite_false])
    (by intro a F; simp only [reciprocalBatchToomCorrectionTick,F,ite_true]) Exec Done
  have Head : ChargedSegment (reciprocalBatchToomCorrectionTick hk H w) (.products (.first (.product start)))
      (.correction (.loop (.rewindCount .rewindStart s))) []
      (reciprocalBatchToomProductsBudget k wideIn.length recip.length m ruler.length (m*ruler.length) div.length+1) :=
    ⟨j,J.trans (Nat.add_le_add_right N 1),Enter⟩
  have Tail : ChargedSegment (reciprocalBatchToomCorrectionTick hk H w) (.correction (.loop (.rewindCount .rewindStart s)))
      (.correction (.ready out)) bits ((m+3)+(m*(16*ruler.length+26)+1)+past.length+bits.length+4) := by
    obtain ⟨l,B,L⟩ := Egress
    exact ⟨l,B,by rw [batchToomCorrectionLift,L]⟩
  refine ⟨ready,stop,out,T,C,L,E,?_,Small,?_,?_⟩
  · simpa only [reciprocalBatchToomCorrectionBudget,List.nil_append] using Head.join Tail
  · simp only [packFixedBlocksLength,List.length_map,Nat.mul_comm]
  · intro j A B
    exact (E.other j (B 9)).trans ((L.other j A B).trans (C.other j A))

/-- Below the two measured root calls, all charge is linear in the
packed slot width and in the already parked output prefix. The
count width is at most the packed width whenever slots are positive. -/
theorem reciprocalBatchToomCorrectionBudget_le (k X Y m w p pre bits : Nat)
    (Width : 1≤w) (Bits : bits≤m*w) :
    reciprocalBatchToomCorrectionBudget k X Y m w p pre bits ≤
      toomFullAmbientRootPhysicalBudget k X Y+toomFullAmbientRootPhysicalBudget k (m*w) p+
        (60*(m*w)+pre+16) := by
  have Count : m≤m*w := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left m Width
  have H₆ : m*(6*w)=6*(m*w) := by ac_rfl
  have H₁₆ : m*(16*w)=16*(m*w) := by ac_rfl
  simp only [reciprocalBatchToomCorrectionBudget,reciprocalBatchToomProductsBudget,Nat.mul_add,H₆,H₁₆]
  omega

private theorem toomAmbientBatchExponent_ge_one {k : Nat} (K : 2≤k) :
    1≤toomFullAmbientChildExponent k := by
  have Kn : 1<k := by omega
  have Kr : (1:ℝ)<(k:ℝ) := by exact_mod_cast Kn
  have Jn : k≤toomPointCount k := by unfold toomPointCount; omega
  have Jr : (k:ℝ)≤(toomPointCount k:ℝ) := by exact_mod_cast Jn
  have Positive := Real.log_pos Kr
  have Log := (Real.log_le_log_iff (by linarith : 0<(k:ℝ)) (by linarith : 0<(toomPointCount k:ℝ))).2 Jr
  unfold toomFullAmbientChildExponent
  rw [le_div_iff₀ Positive,one_mul]
  exact Log

/-- Uniform in the batch length and slot width; only the fixed Toom
arity enters this prefactor. -/
def reciprocalBatchToomPowerCoefficient (k : Nat) : Nat :=
  2*((toomFullAmbientChildBodyBaseCap k+toomFullAmbientChildLevelCharge k)*toomPointCount k)+
    (8*toomRecursiveCutoff k+62)

set_option maxHeartbeats 1300000 in
/-- Fixed-arity power envelope for the mounted controller's actual
charge. Its first occupied left width is twice the packed slot
width, its second exactly one packed width; right-operand fits
come from the authenticated calls. The prefix is charged once in
the final physical output rewind. This is not a two-tape tariff. -/
theorem reciprocalBatchToomCorrectionBudget_rpow {k m w Y p pre bits : Nat}
    (K : 2≤k) (Width : 1≤w) (First : Y≤2*(m*w)) (Second : p≤m*w) (Bits : bits≤m*w) :
    (reciprocalBatchToomCorrectionBudget k (2*(m*w)) Y m w p pre bits : ℝ) ≤
      (reciprocalBatchToomPowerCoefficient k : ℝ)*
        (2*(m*w)+pre+1 : ℕ)^(toomFullAmbientChildExponent k) := by
  let N := m*w
  let W := 2*N+pre+1
  let e := toomFullAmbientChildExponent k
  let c : ℝ := ((toomFullAmbientChildBodyBaseCap k+toomFullAmbientChildLevelCharge k : ℕ) : ℝ)*
    (toomPointCount k : ℝ)
  let t := toomRecursiveCutoff k
  have E : 1≤e := toomAmbientBatchExponent_ge_one K
  have Wn : 1≤W := by dsimp only [W]; omega
  have Wr : (1:ℝ)≤(W:ℝ) := by exact_mod_cast Wn
  have Lift (x : Nat) (Fit : x≤2*N) :
      ((max 1 (x-t) : ℕ) : ℝ)^e≤(W : ℝ)^e := by
    have H : max 1 (x-t)≤W := max_le Wn (by dsimp only [W]; omega)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast H) (by linarith)
  have C : 0≤c := by dsimp only [c]; positivity
  have Root₁ : (toomFullAmbientRootPhysicalBudget k (2*N) Y : ℝ)≤
      c*(W : ℝ)^e+((4*t+8 : ℕ) : ℝ) :=
    (toomFullAmbientRootPhysicalBudget_rpow K First).trans
      (add_le_add (mul_le_mul_of_nonneg_left (Lift (2*N) le_rfl) C) (le_refl _))
  have Root₂ : (toomFullAmbientRootPhysicalBudget k N p : ℝ)≤
      c*(W : ℝ)^e+((4*t+8 : ℕ) : ℝ) :=
    (toomFullAmbientRootPhysicalBudget_rpow K Second).trans
      (add_le_add (mul_le_mul_of_nonneg_left (Lift N (by omega)) C) (le_refl _))
  have LowNat : 60*N+pre+16≤30*W+16 := by dsimp only [W]; omega
  have PiecesNat := reciprocalBatchToomCorrectionBudget_le k (2*N) Y m w p pre bits Width Bits
  have Pieces : (reciprocalBatchToomCorrectionBudget k (2*N) Y m w p pre bits : ℝ) ≤
      (toomFullAmbientRootPhysicalBudget k (2*N) Y : ℝ)+(toomFullAmbientRootPhysicalBudget k N p : ℝ)+
        (30*(W:ℝ)+16) := by
    have A : reciprocalBatchToomCorrectionBudget k (2*N) Y m w p pre bits ≤
        toomFullAmbientRootPhysicalBudget k (2*N) Y+toomFullAmbientRootPhysicalBudget k N p+(30*W+16) :=
      PiecesNat.trans (Nat.add_le_add_left LowNat _)
    exact_mod_cast A
  have Pow : (W:ℝ)≤(W : ℝ)^e := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le Wr E
  have One : (1:ℝ)≤(W : ℝ)^e := Wr.trans Pow
  have A : 30*(W:ℝ)≤(30:ℝ)*(W : ℝ)^e := mul_le_mul_of_nonneg_left Pow (by norm_num)
  have B : 8*(t:ℝ)+32≤(8*(t:ℝ)+32)*(W : ℝ)^e := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left One (by positivity : 0≤8*(t:ℝ)+32)
  change _ ≤ (reciprocalBatchToomPowerCoefficient k : ℝ)*(W : ℝ)^e
  have Bound : (reciprocalBatchToomCorrectionBudget k (2*N) Y m w p pre bits : ℝ) ≤
      (2*c+8*(t:ℝ)+62)*(W : ℝ)^e := by
    push_cast at Root₁ Root₂
    linarith only [Pieces,Root₁,Root₂,A,B]
  convert Bound using 1
  rw [reciprocalBatchToomPowerCoefficient]
  dsimp only [c,t]
  push_cast
  ring

/-- The power bound applies to the very same emitted charged
execution. The mounted input gives the literal first packed width
and count; neither raw-stream trailing padding nor preserved
trial tail is scanned by the correction beyond those slots. -/
theorem ReciprocalBatchToomCorrectionReceipt.physicalPower
    {k : Nat} {Lane : Type} [DecidableEq Lane] {hk : 0<k} {H : 1<k}
    {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    {w : ReciprocalBatchToomCorrectionWires b count a₁ a₂} {xs : List Nat}
    {recip div ruler ow raw past bits : List Bool}
    {start firstOut : ToomAmbientRootState k Lane} {highOut : ReciprocalHighSlotBoard k Lane}
    {trialIn arithmetic : ToomAmbientRootState k Lane} {ready stop out : FlatAttachedRadixState k Lane}
    (F : ReciprocalBatchToomCorrectionReceipt hk H w xs.length (packFixedBlocks (2*ruler.length) xs)
      recip div ruler ow raw past bits start firstOut highOut trialIn arithmetic ready stop out) :
    ∃ n : Nat, (n:ℝ) ≤ (reciprocalBatchToomPowerCoefficient k : ℝ)*
        (2*(xs.length*ruler.length)+past.length+1 : ℕ)^(toomFullAmbientChildExponent k) ∧
      execute (reciprocalBatchToomCorrectionTick hk H w) n (.products (.first (.product start)))=
        (.correction (.ready out),bits) := by
  have Width : (packFixedBlocks (2*ruler.length) xs).length=2*(xs.length*ruler.length) := by
    rw [packFixedBlocksLength]
    ac_rfl
  have First := F.products.firstFit
  rw [Width] at First
  have Narrow := F.correctionWidth
  have Bits : bits.length≤xs.length*ruler.length := by
    rw [F.emittedWidth]
    exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨n,N,Run⟩ := F.physical
  rw [Width] at N
  have N' : (n:ℝ) ≤ (reciprocalBatchToomCorrectionBudget k (2*(xs.length*ruler.length)) recip.length
      xs.length ruler.length div.length past.length bits.length : ℝ) := by exact_mod_cast N
  refine ⟨n,N'.trans ?_,Run⟩
  exact reciprocalBatchToomCorrectionBudget_rpow (by omega) (by omega) First F.products.trialFit Bits

/-- Actions for a pair of existing synchronized occupied/data bit
tracks. Keeping a bit while moving is a write of the scanned bit. -/
inductive ReciprocalHighHeadAction where
  | stay | keep (move : ContinuationBitMove) | append (digit : Bool) | put (digit : Bool) | erase | eraseLeft

/-- A single bit-track instruction, using only the two scanned bits
of this pair. No instruction reads a tail as part of the decision. -/
def reciprocalHighHeadInstruction (a : ReciprocalHighHeadAction) (read : Bool → Bool)
    (lane : Bool) : Option (Bool × ContinuationBitMove) :=
  match a with
  | .stay => none
  | .keep d => some (read lane,d)
  | .append q => some (wordBitCode q lane,.right)
  | .put q => some (wordBitCode q lane,.stay)
  | .erase => some (false,.stay)
  | .eraseLeft => some (false,.left)

def reciprocalHighHeadApply (a : ReciprocalHighHeadAction) (p : BaseBitPair) : BaseBitPair :=
  fun i => match reciprocalHighHeadInstruction a (fun j => (p j).current) i with
    | none => p i
    | some (write,move) => continuationBitStep (p i) write move

/-- 4 pass states, 2 halves and 4 slot states: the entire control
fits in 32 states independently of word width and mark count. -/
abbrev ReciprocalHighHeadControl := ReciprocalHighPassPhase × Bool × FlatReciprocalShiftBitPhase

def reciprocalHighHeadControlCode : ReciprocalHighHeadControl → Fin 4 × Bool × Fin 4
  | (pass,high,slot) =>
    ((match pass with | .choose => 0 | .slot => 1 | .done => 2 | .bad => 3),high,
      (match slot with | .skip => 0 | .back => 1 | .probe => 2 | .ready => 3))

theorem reciprocalHighHeadControlCode_injective : Function.Injective reciprocalHighHeadControlCode := by
  rintro ⟨p,h,s⟩ ⟨p',h',s'⟩ E
  have P := congrArg Prod.fst E
  have H := congrArg (fun x : Fin 4 × Bool × Fin 4 => x.2.1) E
  have S := congrArg (fun x : Fin 4 × Bool × Fin 4 => x.2.2) E
  change h=h' at H
  subst h'
  have A : p=p' := by
    cases p <;> cases p' <;> first | rfl | (exfalso; have V := congrArg Fin.val P; norm_num [reciprocalHighHeadControlCode] at V)
  have B : s=s' := by
    cases s <;> cases s' <;> first | rfl | (exfalso; have V := congrArg Fin.val S; norm_num [reciprocalHighHeadControlCode] at V)
  rw [A,B]

structure ReciprocalHighHeadPlan where
  next : ReciprocalHighHeadControl
  source : ReciprocalHighHeadAction := .stay
  ruler : ReciprocalHighHeadAction := .stay
  compact : ReciprocalHighHeadAction := .stay
  count : ReciprocalHighHeadAction := .stay

/-- Column order is original product, ruler, compact output, count.
The instruction table can inspect the eight scanned bits only.
In particular, occupied zero advances a source, while blank input
does not move and can still emit one occupied zero. -/
def reciprocalHighHeadPlan (read : Fin 4 → Bool → Bool) : ReciprocalHighHeadControl → ReciprocalHighHeadPlan
  | (.choose,h,p) =>
    if read 3 false then
      if read 3 true then {next:=(.slot,false,.skip),count:=.keep .right} else {next:=(.bad,h,p)}
    else {next:=(.done,h,p)}
  | (.slot,h,.skip) =>
    if read 1 false then
      {next:=(.slot,h,.skip),source:=if read 0 false then .keep .right else .stay,ruler:=.keep .right,
       compact:=if h then .append (read 0 false && read 0 true) else .stay}
    else {next:=(.slot,h,.back)}
  | (.slot,h,.back) => {next:=(.slot,h,.probe),ruler:=.keep .left}
  | (.slot,h,.probe) =>
    if read 1 false then {next:=(.slot,h,.back)}
    else {next:=(.slot,h,.ready),ruler:=.keep .right}
  | (.slot,h,.ready) =>
    if h then {next:=(.choose,h,.ready)} else {next:=(.slot,true,.skip)}
  | (.done,h,p) => {next:=(.done,h,p)}
  | (.bad,h,p) => {next:=(.bad,h,p)}

def reciprocalHighHeadLane {Lane : Type} (b : Fin 3 ↪ Lane) (count : Lane) : Fin 4 → Lane :=
  ![b 0,b 1,b 2,count]

/-- Tape semantics only: apply the selected finite column instruction
to each original pair, retaining all other rails literally. -/
private def highHeadApplyBank {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane) (g : ReciprocalHighHeadPlan) (bank : Lane → BaseBitPair) :
    Lane → BaseBitPair :=
  fun j => if j=b 0 then reciprocalHighHeadApply g.source (bank j)
    else if j=b 1 then reciprocalHighHeadApply g.ruler (bank j)
    else if j=b 2 then reciprocalHighHeadApply g.compact (bank j)
    else if j=count then reciprocalHighHeadApply g.count (bank j)
    else bank j

def reciprocalHighHeadTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane) (s : ReciprocalHighPassBoard k Lane) : ReciprocalHighPassBoard k Lane × List Bool :=
  let read := fun j i => (s.board.bank (reciprocalHighHeadLane b count j) i).current
  let g := reciprocalHighHeadPlan read (s.phase,s.board.high,s.board.phase)
  (⟨g.next.1,⟨g.next.2.1,g.next.2.2,highHeadApplyBank b count g s.board.bank,s.board.stack,s.board.depth⟩⟩,[])

@[local simp] private theorem highHeadApplyStay (p : BaseBitPair) :
    reciprocalHighHeadApply .stay p=p := rfl
@[local simp] private theorem highHeadApplyKeep (p : BaseBitPair) (d : ContinuationBitMove) :
    reciprocalHighHeadApply (.keep d) p=wordBitKeep p d := rfl
@[local simp] private theorem highHeadApplyAppend (p : BaseBitPair) (q : Bool) :
    reciprocalHighHeadApply (.append q) p=wordBitMove p (wordBitCode q) .right := rfl

private theorem highHeadBankIdle {Lane : Type} [DecidableEq Lane] (b : Fin 3 ↪ Lane) (count : Lane)
    (g : ReciprocalHighHeadControl) (bank : Lane → BaseBitPair) :
    highHeadApplyBank b count ⟨g,.stay,.stay,.stay,.stay⟩ bank=bank := by
  funext j
  simp only [highHeadApplyBank,highHeadApplyStay,ite_self]

private theorem highHeadBankMark {Lane : Type} [DecidableEq Lane] (b : Fin 3 ↪ Lane) (count : Lane)
    (Sep : ∀ i, b i≠count) (g : ReciprocalHighHeadControl) (bank : Lane → BaseBitPair) :
    highHeadApplyBank b count ⟨g,.stay,.stay,.stay,.keep .right⟩ bank=
      (fun j => if j=count then wordBitKeep (bank count) .right else bank j) := by
  funext j
  by_cases E : j=count
  · subst j
    simp only [highHeadApplyBank,ite_eq_right (Ne.symm (Sep 0)),ite_eq_right (Ne.symm (Sep 1)),
      ite_eq_right (Ne.symm (Sep 2)),ite_true,highHeadApplyKeep]
  · simp only [highHeadApplyBank,ite_eq_right E,highHeadApplyStay,ite_self]

private theorem highHeadBankSlot {Lane : Type} [DecidableEq Lane] (b : Fin 3 ↪ Lane) (count : Lane)
    (g : ReciprocalHighHeadControl) (x r q : ReciprocalHighHeadAction) (bank : Lane → BaseBitPair) :
    highHeadApplyBank b count ⟨g,x,r,q,.stay⟩ bank=(fun j =>
      if j=b 0 then reciprocalHighHeadApply x (bank (b 0))
      else if j=b 1 then reciprocalHighHeadApply r (bank (b 1))
      else if j=b 2 then reciprocalHighHeadApply q (bank (b 2))
      else bank j) := by
  funext j
  simp only [highHeadApplyBank,highHeadApplyStay,ite_self]
  split <;> rename_i A
  · rw [A]
  · split <;> rename_i B
    · rw [B]
    · split <;> rename_i C
      · rw [C]
      · rfl

private theorem highHeadSlotLow (p : FlatReciprocalShiftPair) (q : BaseBitPair) :
    reciprocalHighSlotLocalTick (.low p q)=
      (match p.phase with
      | .ready => (.high {p with phase:=.skip} q,[])
      | _ => let t := flatReciprocalShiftPairTick p; (.low t.1 q,t.2)) := rfl

private theorem highHeadSlotHigh (p : FlatReciprocalShiftPair) (q : BaseBitPair) :
    reciprocalHighSlotLocalTick (.high p q)=
      let t := flatReciprocalShiftPairTick p
      let q' := match p.phase with
        | .skip => if (p.ruler false).current then
            wordBitMove q (wordBitCode ((p.product false).current && (p.product true).current)) .right
          else q
        | _ => q
      (.high t.1 q',t.2) := rfl

private def highHeadInstallLocal {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane) (h : Bool)
    (p : FlatReciprocalShiftPair) (q : BaseBitPair) : ReciprocalHighSlotBoard k Lane :=
  {s with high:=h,phase:=p.phase,bank:=fun j =>
    if j=b 0 then p.product else if j=b 1 then p.ruler else if j=b 2 then q else s.bank j}

private theorem highHeadSlotExpand {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane) :
    reciprocalHighSlotTick b s=
      let v := reciprocalHighSlotLocalTick (reciprocalHighSlotRead b s)
      ((match v.1 with
        | .low p q => highHeadInstallLocal b s false p q
        | .high p q => highHeadInstallLocal b s true p q),v.2) := by
  unfold reciprocalHighSlotTick
  dsimp only
  generalize (reciprocalHighSlotLocalTick (reciprocalHighSlotRead b s))=v
  rcases v with ⟨v,out⟩
  cases v <;> rfl

private theorem highHeadPassChoose {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane) (s : ReciprocalHighSlotBoard k Lane) :
    reciprocalHighPassTick b count ⟨.choose,s⟩=
      (if (s.bank count false).current then
        if (s.bank count true).current then
          (⟨.slot,{s with high:=false,phase:=.skip,bank:=fun j =>
            if j=count then wordBitKeep (s.bank count) .right else s.bank j}⟩,[])
        else (⟨.bad,s⟩,[])
      else (⟨.done,s⟩,[])) := rfl

private theorem highHeadPassSlot {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane) (s : ReciprocalHighSlotBoard k Lane) :
    reciprocalHighPassTick b count ⟨.slot,s⟩=
      (if (if s.high then (match s.phase with | .ready => true | _ => false) else false) then (⟨.choose,s⟩,[])
       else let v := reciprocalHighSlotTick b s; (⟨.slot,v.1⟩,v.2)) := rfl

set_option maxHeartbeats 1600000 in
/-- Every step of the real marked high pass, including its
ruler-rewind probes and malformed-mark refusal, is one fixed
eight-head read/write/move transaction. All original inactive
pairs and continuation rails are identical. -/
theorem reciprocalHighHeadTick_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane) (Sep : ∀ i, b i≠count) (s : ReciprocalHighPassBoard k Lane) :
    reciprocalHighHeadTick b count s=reciprocalHighPassTick b count s := by
  rcases s with ⟨c,⟨h,p,bank,z,d⟩⟩
  cases c with
  | choose =>
    rw [highHeadPassChoose]
    cases O : (bank count false).current <;> cases V : (bank count true).current <;>
      simp [reciprocalHighHeadTick,reciprocalHighHeadPlan,reciprocalHighHeadLane,O,V,highHeadBankIdle,highHeadBankMark,Sep]
  | done =>
    simp [reciprocalHighHeadTick,reciprocalHighHeadPlan,reciprocalHighPassTick,highHeadBankIdle]
  | bad =>
    simp [reciprocalHighHeadTick,reciprocalHighHeadPlan,reciprocalHighPassTick,highHeadBankIdle]
  | slot =>
    rw [highHeadPassSlot,highHeadSlotExpand]
    cases h <;> cases p <;> cases R : (bank (b 1) false).current <;> cases X : (bank (b 0) false).current <;>
      simp [reciprocalHighHeadTick,reciprocalHighHeadPlan,reciprocalHighHeadLane,reciprocalHighSlotRead,
        highHeadSlotLow,highHeadSlotHigh,flatReciprocalShiftPairTick,R,X,highHeadBankSlot,
        highHeadInstallLocal]
    all_goals
      funext j
      repeat' first | (split; next E => rw [E]) | rfl

/-- The selected finite table is the actual high-pass case of the
unchanged full batch controller, not an external simulation oracle. -/
theorem reciprocalBatchToomCorrectionTick_highHeads {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ReciprocalHighPassBoard k Lane)
    (Live : s.phase≠.done) :
    reciprocalBatchToomCorrectionTick hk H w (.products (.first (.high s)))=
      let v := reciprocalHighHeadTick b count s
      (.products (.first (.high v.1)),v.2) := by
  rw [reciprocalHighHeadTick_eq b count w.products.first.countSeparate]
  cases s with
  | mk p s => cases p <;> first | contradiction | rfl

/-- The table refines the entire true high-pass trace at an identical
step count, not merely a read-only control projection. -/
theorem reciprocalHighHeadExecute_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane) (Sep : ∀ i, b i≠count) (n : Nat) (s : ReciprocalHighPassBoard k Lane) :
    execute (reciprocalHighHeadTick b count) n s=execute (reciprocalHighPassTick b count) n s := by
  rw [funext (reciprocalHighHeadTick_eq b count Sep)]

/-- Correction has fifteen control configurations: no carry,
borrow, counter or ruler extent grows with the word width. -/
def reciprocalCorrectionHeadCode : FlatCorrectionBitPhase → Fin 15
  | .main (.scan false false) => 0
  | .main (.scan false true) => 1
  | .main (.scan true false) => 2
  | .main (.scan true true) => 3
  | .main (.back false) => 4
  | .main (.back true) => 5
  | .main (.emit false) => 6
  | .main (.emit true) => 7
  | .main .skip => 8
  | .main .erase => 9
  | .main .ready => 10
  | .main .bad => 11
  | .checkBack false => 12
  | .checkBack true => 13
  | .checkErase => 14

private def reciprocalCorrectionHeadDecode (i : Fin 15) : FlatCorrectionBitPhase :=
  match i.val with
  | 0 => .main (.scan false false) | 1 => .main (.scan false true)
  | 2 => .main (.scan true false) | 3 => .main (.scan true true)
  | 4 => .main (.back false) | 5 => .main (.back true)
  | 6 => .main (.emit false) | 7 => .main (.emit true)
  | 8 => .main .skip | 9 => .main .erase | 10 => .main .ready | 11 => .main .bad
  | 12 => .checkBack false | 13 => .checkBack true | _ => .checkErase

theorem reciprocalCorrectionHeadCode_injective : Function.Injective reciprocalCorrectionHeadCode :=
  (show Function.LeftInverse reciprocalCorrectionHeadDecode reciprocalCorrectionHeadCode from by
    intro x
    cases x with
    | main p =>
      cases p with
      | scan a b => cases a <;> cases b <;> rfl
      | back a | emit a => cases a <;> rfl
      | skip | erase | ready | bad => rfl
    | checkBack a => cases a <;> rfl
    | checkErase => rfl).injective

structure ReciprocalCorrectionHeadPlan where
  next : FlatCorrectionBitPhase
  block : ReciprocalHighHeadAction := .stay
  trial : ReciprocalHighHeadAction := .stay
  divisor : ReciprocalHighHeadAction := .stay
  width : ReciprocalHighHeadAction := .stay
  outWidth : ReciprocalHighHeadAction := .stay
  diff0 : ReciprocalHighHeadAction := .stay
  diff1 : ReciprocalHighHeadAction := .stay
  output : ReciprocalHighHeadAction := .stay
  emit : Option Bool := none

private def corrHeadAdvance (occ : Bool) : ReciprocalHighHeadAction :=
  if occ then .keep .right else .stay

private def corrHeadTakeLeft (occ : Bool) : ReciprocalHighHeadAction :=
  if occ then .stay else .keep .right

private def corrHeadEraseLeft (occ : Bool) : ReciprocalHighHeadAction :=
  if occ then .erase else .keep .right

/-- A fixed table on the sixteen current bits and fifteen control
states. The two borrows and selected wire writes are computed
before any movement reads the next scanned cell. The optional
emission is marked by exactly the same written digit. -/
def reciprocalCorrectionHeadPlan (read : Fin 8 → Bool → Bool) : FlatCorrectionBitPhase → ReciprocalCorrectionHeadPlan
  | .main (.scan a b) =>
    if read 3 false then
      let c := reciprocalColumn (read 0 false && read 0 true) (read 1 false && read 1 true)
        (read 2 false && read 2 true) a b
      {next:=.main (.scan c.2.1 c.2.2),block:=corrHeadAdvance (read 0 false),
       trial:=corrHeadAdvance (read 1 false),divisor:=corrHeadAdvance (read 2 false),width:=.keep .right,
       diff0:=.append c.1.1,diff1:=.append c.1.2}
    else {next:=.main (if a then .bad else .back b)}
  | .main (.back b) =>
    {next:=.checkBack b,block:=.keep .left,trial:=.keep .left,divisor:=.keep .left,width:=.keep .left,
     diff0:=.keep .left,diff1:=.keep .left}
  | .checkBack b =>
    if read 5 false then
      {next:=.main (.back b),block:=corrHeadEraseLeft (read 0 false),trial:=corrHeadTakeLeft (read 1 false),
       divisor:=corrHeadTakeLeft (read 2 false),width:=corrHeadTakeLeft (read 3 false)}
    else
      {next:=.main (.emit b),block:=.keep .right,trial:=.keep .right,divisor:=.keep .right,width:=.keep .right,
       diff0:=.keep .right,diff1:=.keep .right}
  | .main (.emit b) =>
    if read 4 false then
      if read 5 false then
        let v := selectReciprocalColumn b (read 5 false && read 5 true,read 6 false && read 6 true)
        {next:=.main (.emit b),outWidth:=.keep .right,diff0:=.keep .right,diff1:=.keep .right,output:=.append v,emit:=some v}
      else {next:=.main .bad}
    else {next:=.main .skip}
  | .main .skip =>
    if read 5 false then {next:=.main .skip,diff0:=.keep .right,diff1:=.keep .right}
    else {next:=.main .erase}
  | .main .erase =>
    {next:=.checkErase,outWidth:=.keep .left,diff0:=.keep .left,diff1:=.keep .left}
  | .checkErase =>
    if read 5 false then
      {next:=.main .erase,outWidth:=corrHeadTakeLeft (read 4 false),diff0:=.erase,diff1:=.erase}
    else {next:=.main .ready,outWidth:=.keep .right,diff0:=.keep .right,diff1:=.keep .right}
  | .main .ready => {next:=.main .ready}
  | .main .bad => {next:=.main .bad}

def reciprocalCorrectionHeadReads (s : FlatCorrectionLocal) : Fin 8 → Bool → Bool :=
  fun i j => ((![s.block,s.trial,s.divisor,s.width,s.outWidth,s.diff0,s.diff1,s.output] : Fin 8 → BaseBitPair) i j).current

private def reciprocalCorrectionHeadApply (s : FlatCorrectionLocal) (g : ReciprocalCorrectionHeadPlan) :
    FlatCorrectionLocal × List Bool :=
  (⟨g.next,reciprocalHighHeadApply g.block s.block,reciprocalHighHeadApply g.trial s.trial,
    reciprocalHighHeadApply g.divisor s.divisor,reciprocalHighHeadApply g.width s.width,
    reciprocalHighHeadApply g.outWidth s.outWidth,reciprocalHighHeadApply g.diff0 s.diff0,
    reciprocalHighHeadApply g.diff1 s.diff1,reciprocalHighHeadApply g.output s.output⟩,g.emit.toList)

def reciprocalCorrectionHeadLocalTick (s : FlatCorrectionLocal) : FlatCorrectionLocal × List Bool :=
  reciprocalCorrectionHeadApply s (reciprocalCorrectionHeadPlan (reciprocalCorrectionHeadReads s) s.phase)

private theorem corrHeadApplyIf (s : FlatCorrectionLocal) (p : Prop) [Decidable p] (x y : ReciprocalCorrectionHeadPlan) :
    reciprocalCorrectionHeadApply s (if p then x else y)=
      if p then reciprocalCorrectionHeadApply s x else reciprocalCorrectionHeadApply s y := by
  split <;> rfl

private theorem corrHeadAdvance_apply (p : BaseBitPair) :
    reciprocalHighHeadApply (corrHeadAdvance (p false).current) p=
      if (p false).current then wordBitKeep p .right else p := by
  cases (p false).current <;> rfl

private theorem corrHeadTakeLeft_apply (p : BaseBitPair) :
    reciprocalHighHeadApply (corrHeadTakeLeft (p false).current) p=
      if (p false).current then p else wordBitKeep p .right := by
  cases (p false).current <;> rfl

private theorem corrHeadEraseLeft_apply (p : BaseBitPair) :
    reciprocalHighHeadApply (corrHeadEraseLeft (p false).current) p=
      if (p false).current then wordBitMove p (fun _ => false) .stay else wordBitKeep p .right := by
  cases (p false).current <;> rfl

/-- Every arithmetic-state tick of the original local evaluator is
exactly one application of the fixed head plan, including actual
emission, refusal, and the guarded rewind/erase actions. -/
theorem reciprocalCorrectionHeadLocalTick_eq (s : FlatCorrectionLocal) :
    reciprocalCorrectionHeadLocalTick s=flatCorrectionLocalTick s := by
  rcases s with ⟨p,x,y,d,w,o,a,b,q⟩
  cases p with
  | main p =>
    cases p <;> simp only [reciprocalCorrectionHeadLocalTick,reciprocalCorrectionHeadPlan,corrHeadApplyIf] <;>
      simp [reciprocalCorrectionHeadApply,reciprocalCorrectionHeadReads,corrHeadAdvance_apply,flatCorrectionLocalTick] <;>
      (repeat' first | rfl | constructor)
  | checkBack p =>
    simp only [reciprocalCorrectionHeadLocalTick,reciprocalCorrectionHeadPlan,corrHeadApplyIf]
    simp [reciprocalCorrectionHeadApply,reciprocalCorrectionHeadReads,
      corrHeadEraseLeft_apply,corrHeadTakeLeft_apply,flatCorrectionLocalTick]
    rfl
  | checkErase =>
    simp only [reciprocalCorrectionHeadLocalTick,reciprocalCorrectionHeadPlan,corrHeadApplyIf]
    simp [reciprocalCorrectionHeadApply,reciprocalCorrectionHeadReads,corrHeadTakeLeft_apply,flatCorrectionLocalTick]
    rfl

private def reciprocalCorrectionHeadWrite {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (s : BatchCorrectionBoard k Lane) (t : FlatCorrectionLocal) : BatchCorrectionBoard k Lane :=
  {s with phase:=t.phase,bank:=fun j =>
    if j=b 5 then t.block else if j=b 6 then t.trial else if j=b 4 then t.divisor else
    if j=b 2 then t.width else if j=b 3 then t.outWidth else if j=b 7 then t.diff0 else
    if j=b 8 then t.diff1 else if j=b 9 then t.output else s.bank j}

def reciprocalCorrectionHeadMountedTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (s : BatchCorrectionBoard k Lane) : BatchCorrectionBoard k Lane × List Bool :=
  let v := reciprocalCorrectionHeadLocalTick (batchCorrectionRead b s)
  (reciprocalCorrectionHeadWrite b s v.1,v.2)

theorem reciprocalCorrectionHeadMountedTick_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (s : BatchCorrectionBoard k Lane) :
    reciprocalCorrectionHeadMountedTick b s=batchCorrectionTick b s := by
  simp only [reciprocalCorrectionHeadMountedTick,reciprocalCorrectionHeadLocalTick_eq]
  rfl

/-- A single replacement dispatch, not a second evaluator: only
the live work case uses the finite table. In particular the
already-ready frame still goes to its actual clear gate. -/
def reciprocalBatchToomCorrectionHeadTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ReciprocalBatchToomCorrectionState k Lane) :
    ReciprocalBatchToomCorrectionState k Lane × List Bool :=
  match s with
  | .correction (.loop (.slot (.work u))) =>
    match u.phase with
    | .main .ready => (.correction (.loop (.clear (.start u))),[])
    | _ =>
      let v := reciprocalCorrectionHeadMountedTick w.corr u
      (.correction (.loop (.slot (.work v.1))),v.2)
  | _ => reciprocalBatchToomCorrectionTick hk H w s

/-- Step-for-step refinement of the actual dispatch, retaining the
outer gates, original resident rails, continuations and emission. -/
theorem reciprocalBatchToomCorrectionHeadTick_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ReciprocalBatchToomCorrectionState k Lane) :
    reciprocalBatchToomCorrectionHeadTick hk H w s=reciprocalBatchToomCorrectionTick hk H w s := by
  cases s with
  | products _ => rfl
  | correction a =>
    cases a with
    | rewind | ready => rfl
    | loop a =>
      cases a with
      | rewindCount | choose | clear | done | bad => rfl
      | slot a =>
        cases a with
        | copy => rfl
        | work a =>
          rcases a with ⟨p,bank,z,d⟩
          cases p with
          | main p =>
            cases p <;> simp only [reciprocalBatchToomCorrectionHeadTick,reciprocalCorrectionHeadMountedTick_eq] <;> rfl
          | checkBack | checkErase =>
            simp only [reciprocalBatchToomCorrectionHeadTick,reciprocalCorrectionHeadMountedTick_eq]
            rfl

theorem reciprocalBatchToomCorrectionHeadExecute_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (n : Nat) (s : ReciprocalBatchToomCorrectionState k Lane) :
    execute (reciprocalBatchToomCorrectionHeadTick hk H w) n s=
      execute (reciprocalBatchToomCorrectionTick hk H w) n s := by
  rw [funext (reciprocalBatchToomCorrectionHeadTick_eq hk H w)]

-- Both loantape clocks use the same erase/restore primitive. The
-- correction controller erases and moves left together; the loan
-- controller has already paid for its separate left probe.
private def wipeProbeHeadAction (occ eraseLeft : Bool) : ReciprocalHighHeadAction :=
  if occ then (if eraseLeft then .eraseLeft else .erase) else .keep .right

/-- The shared single-pair wipe or rewind table. Only the occupied
bit selects the row; the original scanned digit is retained on
moves except in the actual erase-left instruction. -/
def correctionWipeHeadPlan (occ : Bool) : FlatBaseWipeLanePhase → FlatBaseWipeLanePhase × ReciprocalHighHeadAction
  | .gather => if occ then (.gather,.keep .right) else (.erase,.keep .left)
  | .erase => (if occ then .erase else .ready,wipeProbeHeadAction occ true)
  | .rewindStart => (.rewind,.keep .left)
  | .rewind => if occ then (.rewind,.keep .left) else (.ready,.keep .right)
  | .ready => (.ready,.stay)

def correctionWipeHeadTick (s : FlatBaseWipeLane) : FlatBaseWipeLane × List Bool :=
  let g := correctionWipeHeadPlan (s.pair false).current s.phase
  (⟨g.1,reciprocalHighHeadApply g.2 s.pair⟩,[])

theorem correctionWipeHeadTick_eq (s : FlatBaseWipeLane) : correctionWipeHeadTick s=flatBaseWipeLaneTick s := by
  rcases s with ⟨p,b⟩
  cases p <;> cases O : (b false).current <;> simp [correctionWipeHeadTick,correctionWipeHeadPlan,wipeProbeHeadAction,flatBaseWipeLaneTick,O]
  rfl

private def correctionOffsetAction : FlatOperandBitMove → ReciprocalHighHeadAction
  | .keep => .stay
  | .left => .keep .left
  | .right => .keep .right
  | .write b => .append b

/-- Use the existing six-state three-pair copy/rewind dispatcher.
Only the action vocabulary is shared with the arithmetic and
wipe branches; this is not a second copy algorithm. -/
def correctionOffsetHeadPlan (p : FlatOperandBitPhase) (read : Fin 3 → Bool → Bool) :
    FlatOperandBitPhase × (Fin 3 → ReciprocalHighHeadAction) :=
  let g := flatOperandBitControl p (fun i => read i false) (read 0 true)
  (g.phase,fun i => correctionOffsetAction (g.moves i))

private def correctionOffsetHeadStep (p : FlatOperandBitPhase) (bank : Fin 3 → BaseBitPair) :
    FlatOperandBitPhase × (Fin 3 → BaseBitPair) :=
  let g := correctionOffsetHeadPlan p (fun i j => (bank i j).current)
  (g.1,fun i => reciprocalHighHeadApply (g.2 i) (bank i))

private theorem correctionOffsetHeadStep_eq (p : FlatOperandBitPhase) (bank : Fin 3 → BaseBitPair) :
    correctionOffsetHeadStep p bank=flatOperandPortStep p bank := by
  refine Prod.ext rfl (funext fun i => ?_)
  dsimp only [correctionOffsetHeadStep,correctionOffsetHeadPlan,flatOperandPortStep]
  generalize (flatOperandBitControl p (fun j => (bank j false).current) (bank 0 true).current).moves i=m
  cases m <;> rfl

def correctionOffsetHeadTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : FlatAttachedRadixState k Lane) : FlatAttachedRadixState k Lane × List Bool :=
  let v := correctionOffsetHeadStep s.phase (fun i => s.bank (b i))
  let bank := fun j => if j=b 0 then v.2 0 else if j=b 1 then v.2 1 else if j=b 2 then v.2 2 else s.bank j
  (⟨v.1,bank,s.stack,s.depth⟩,[])

theorem correctionOffsetHeadTick_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : FlatAttachedRadixState k Lane) :
    correctionOffsetHeadTick b s=flatAttachedRadixTick b s := by
  simp only [correctionOffsetHeadTick,correctionOffsetHeadStep_eq]
  rfl

private def correctionHeadRewire {k : Nat} {Lane : Type} [DecidableEq Lane]
    (j : Lane) (s : FlatAttachedRadixState k Lane) (v : BaseBitPair) : FlatAttachedRadixState k Lane :=
  {s with bank:=fun i => if i=j then v else s.bank i}

private def correctionHeadClearRewire {k : Nat} {Lane : Type} [DecidableEq Lane]
    (j : Lane) (s : BatchCorrectionBoard k Lane) (v : BaseBitPair) : BatchCorrectionBoard k Lane :=
  {s with bank:=fun i => if i=j then v else s.bank i}

/-- Full finite-control correction loop on fixed wiring. Count
choosing uses the physical occupied/data pair. Both offset copies
use the original common copy plan; local arithmetic, clearing and
the real paid adoption gates retain their original instruction clock. -/
def batchCorrectionLoopHeadTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) :
    BatchCorrectionLoopState k Lane → BatchCorrectionLoopState k Lane × List Bool
  | .rewindCount .ready s => (.choose s,[])
  | .rewindCount p s =>
    let t := correctionWipeHeadTick ⟨p,s.bank count⟩
    (.rewindCount t.1.phase (correctionHeadRewire count s t.1.pair),t.2)
  | .choose s =>
    if (s.bank count false).current then
      if (s.bank count true).current then
        (.slot (.copy false (correctionHeadRewire count s (reciprocalHighHeadApply (.keep .right) (s.bank count)))),[])
      else (.bad s,[])
    else (.done s,[])
  | .slot (.copy v s) =>
    match s.phase with
    | .site =>
      (if v then .slot (.work (batchCorrectionAdmit s)) else .slot (.copy true {s with phase:=.copy}),[])
    | _ =>
      let t := correctionOffsetHeadTick (if v then batchCorrectionTrialWire b else batchCorrectionRawWire b) s
      (.slot (.copy v t.1),t.2)
  | .slot (.work s) =>
    match s.phase with
    | .main .ready => (.clear (.start s),[])
    | _ =>
      let t := reciprocalCorrectionHeadMountedTick b s
      (.slot (.work t.1),t.2)
  | .clear (.start s) =>
    match s.phase with
    | .main .ready => (.clear (.erase .gather s),[])
    | _ => (.clear (.start s),[])
  | .clear (.erase .ready s) => (.choose (batchCorrectionLoopAgain s),[])
  | .clear (.erase p s) =>
    let t := correctionWipeHeadTick ⟨p,s.bank (b 6)⟩
    (.clear (.erase t.1.phase (correctionHeadClearRewire (b 6) s t.1.pair)),t.2)
  | s => (s,[])

/-- Correspondence for every actual loop tick, including malformed
occupied-false count, stop-on-blank, both copies and scratch clear. -/
theorem batchCorrectionLoopHeadTick_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (s : BatchCorrectionLoopState k Lane) :
    batchCorrectionLoopHeadTick b count s=batchCorrectionLoopTick b count s := by
  cases s with
  | rewindCount p s =>
    cases p <;> simp only [batchCorrectionLoopHeadTick,correctionWipeHeadTick_eq] <;> rfl
  | choose | done | bad => rfl
  | slot s =>
    cases s with
    | copy v s =>
      rcases s with ⟨p,bank,stack,depth⟩
      cases p <;> cases v <;> simp only [batchCorrectionLoopHeadTick,correctionOffsetHeadTick_eq] <;> rfl
    | work s =>
      rcases s with ⟨p,bank,stack,depth⟩
      cases p with
      | main p =>
        cases p <;> simp only [batchCorrectionLoopHeadTick,reciprocalCorrectionHeadMountedTick_eq] <;> rfl
      | checkBack | checkErase =>
        simp only [batchCorrectionLoopHeadTick,reciprocalCorrectionHeadMountedTick_eq]
        rfl
  | clear s =>
    cases s with
    | start s =>
      rcases s with ⟨p,bank,stack,depth⟩
      cases p with
      | main p => cases p <;> rfl
      | checkBack | checkErase => rfl
    | erase p s =>
      cases p <;> simp only [batchCorrectionLoopHeadTick,correctionWipeHeadTick_eq] <;> rfl

/-- The untouched deposited output word rewinds once using the
same five-state table as count and scratch. This is the entire
correction/egress branch, not either multiplier. -/
def batchCorrectionEgressHeadTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) :
    BatchCorrectionEgressState k Lane → BatchCorrectionEgressState k Lane × List Bool
  | .loop (.done s) => (.rewind .rewindStart s,[])
  | .loop s =>
    let v := batchCorrectionLoopHeadTick b count s
    (.loop v.1,v.2)
  | .rewind .ready s => (.ready s,[])
  | .rewind p s =>
    let t := correctionWipeHeadTick ⟨p,s.bank (b 9)⟩
    (.rewind t.1.phase (correctionHeadRewire (b 9) s t.1.pair),t.2)
  | s@(.ready _) => (s,[])

theorem batchCorrectionEgressHeadTick_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : BatchCorrectionWires Lane) (count : Lane) (s : BatchCorrectionEgressState k Lane) :
    batchCorrectionEgressHeadTick b count s=batchCorrectionEgressTick b count s := by
  cases s with
  | ready => rfl
  | rewind p s =>
    cases p <;> simp only [batchCorrectionEgressHeadTick,correctionWipeHeadTick_eq] <;> rfl
  | loop s =>
    cases s <;> simp only [batchCorrectionEgressHeadTick,batchCorrectionLoopHeadTick_eq] <;> rfl

/-- Install the verified head tables for the complete correction
branch of the actual batch controller. All product-side routing
is retained, not identified with a complete finite tape machine. -/
def reciprocalBatchToomEgressHeadTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ReciprocalBatchToomCorrectionState k Lane) :
    ReciprocalBatchToomCorrectionState k Lane × List Bool :=
  match s with
  | .correction u =>
    let v := batchCorrectionEgressHeadTick w.corr count u
    (.correction v.1,v.2)
  | _ => reciprocalBatchToomCorrectionTick hk H w s

theorem reciprocalBatchToomEgressHeadTick_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ReciprocalBatchToomCorrectionState k Lane) :
    reciprocalBatchToomEgressHeadTick hk H w s=reciprocalBatchToomCorrectionTick hk H w s := by
  cases s with
  | products _ => rfl
  | correction a => simp only [reciprocalBatchToomEgressHeadTick,batchCorrectionEgressHeadTick_eq,reciprocalBatchToomCorrectionTick]

theorem reciprocalBatchToomEgressHeadExecute_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (n : Nat) (s : ReciprocalBatchToomCorrectionState k Lane) :
    execute (reciprocalBatchToomEgressHeadTick hk H w) n s=
      execute (reciprocalBatchToomCorrectionTick hk H w) n s := by
  rw [funext (reciprocalBatchToomEgressHeadTick_eq hk H w)]

private def compactHeadInstall {k : Nat} {Lane : Type} [DecidableEq Lane]
    (q : Lane) (s : ReciprocalHighSlotBoard k Lane) (p : BaseBitPair) : ReciprocalHighSlotBoard k Lane :=
  {s with bank:=fun j => if j=q then p else s.bank j}

private theorem compactHeadSelected {k : Nat} {Lane : Type} [DecidableEq Lane]
    (q : Lane) (s : ReciprocalHighSlotBoard k Lane) (p : BaseBitPair) :
    (compactHeadInstall q s p).bank q=p := by simp only [compactHeadInstall,ite_true]

private theorem compactHeadParked {k : Nat} {Lane : Type} [DecidableEq Lane]
    (q : Lane) (s : ReciprocalHighSlotBoard k Lane) (p : BaseBitPair) (j : Lane) (N : j≠q) :
    (compactHeadInstall q s p).bank j=s.bank j := by simp only [compactHeadInstall,ite_eq_right N]

/-- At the actual consumed-mark boundary, rewind only the resident
compact pair. Its two head bits use the common five-state wipe
plan, and the original ready transition is one stationary
admission to the same physical second multiplier. -/
def reciprocalBatchToomTrialHeadTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomTrialWires b count a) :
    ReciprocalBatchToomTrialState k Lane → ReciprocalBatchToomTrialState k Lane × List Bool
  | .prepare (.highDone s) =>
    match s.phase with
    | .done => (.prepare (.rewind .rewindStart s.board),[])
    | _ => (.prepare (.highDone s),[])
  | .prepare (.rewind .ready s) => (.product ⟨.enter,a,s.bank,s.stack,s.depth⟩,[])
  | .prepare (.rewind p s) =>
    let q := w.old.wire 0
    let t := correctionWipeHeadTick ⟨p,s.bank q⟩
    (.prepare (.rewind t.1.phase (compactHeadInstall q s t.1.pair)),t.2)
  | .prepare (.multiply s) => (.prepare (.multiply s),[])
  | .product s =>
    let t := toomFullAmbientTick hk H w.ambient s
    (.product t.1,t.2)

theorem reciprocalBatchToomTrialHeadTick_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomTrialWires b count a) (s : ReciprocalBatchToomTrialState k Lane) :
    reciprocalBatchToomTrialHeadTick hk H w s=reciprocalBatchToomTrialTick hk H w s := by
  cases s with
  | product _ => rfl
  | prepare s =>
    cases s with
    | highDone s => cases s with | mk p _ => cases p <;> rfl
    | rewind p s => cases p <;> simp only [reciprocalBatchToomTrialHeadTick,correctionWipeHeadTick_eq] <;> rfl
    | multiply _ => rfl

private theorem compactHeadRewindStep {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomTrialWires b count a) (s : ReciprocalHighSlotBoard k Lane) (v : Bool)
    (Occ : (s.bank (w.old.wire 0) false).current=v) :
    reciprocalBatchToomTrialHeadTick hk H w (.prepare (.rewind .rewind s))=
      (.prepare (.rewind (if v then .rewind else .ready)
        (compactHeadInstall (w.old.wire 0) s (wordBitKeep (s.bank (w.old.wire 0)) (if v then .left else .right)))),[]) := by
  cases v <;> simp [reciprocalBatchToomTrialHeadTick,correctionWipeHeadTick,correctionWipeHeadPlan,Occ]

structure ReciprocalCompactHeadReturned {k : Nat} {Lane : Type}
    (q : Lane) (s t : ReciprocalHighSlotBoard k Lane) (bits : List Bool) : Prop where
  word : WordBitView (t.bank q) ⟨[],bits⟩
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ j, j≠q → t.bank j=s.bank j

private theorem ReciprocalCompactHeadReturned.transInstall {k : Nat} {Lane : Type} [DecidableEq Lane]
    {q : Lane} {s : ReciprocalHighSlotBoard k Lane} {p : BaseBitPair} {t : ReciprocalHighSlotBoard k Lane}
    {bits : List Bool} (T : ReciprocalCompactHeadReturned q (compactHeadInstall q s p) t bits) :
    ReciprocalCompactHeadReturned q s t bits :=
  ⟨T.word,T.stack,T.depth,fun j N => (T.other j N).trans (compactHeadParked q s p j N)⟩

private theorem compactHeadPrepend {A : Type} {step : A → A × List Bool} {n : Nat} {s u v : A}
    (Step : step s=(u,[])) (Run : execute step n u=(v,[])) :
    execute step (n+1) s=(v,[]) := by
  rw [execute.eq_2,Step]
  change ((execute step n u).1,[]++(execute step n u).2)=_
  rw [Run]
  rfl

private theorem compactHeadScan {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomTrialWires b count a) (s : ReciprocalHighSlotBoard k Lane)
    (past rest : List Bool) (x : Bool) (V : WordBitView (s.bank (w.old.wire 0)) ⟨past,x::rest⟩) :
    ∃ t, execute (reciprocalBatchToomTrialHeadTick hk H w) (past.length+3) (.prepare (.rewind .rewind s))=
        (.product ⟨.enter,a,t.bank,t.stack,t.depth⟩,[]) ∧
      ReciprocalCompactHeadReturned (w.old.wire 0) s t (past.reverse++x::rest) := by
  induction past generalizing s x rest with
  | nil =>
    let q := w.old.wire 0
    let l := compactHeadInstall q s (wordBitKeep (s.bank q) .left)
    let t := compactHeadInstall q l (wordBitKeep (l.bank q) .right)
    have E₁ : reciprocalBatchToomTrialHeadTick hk H w (.prepare (.rewind .rewind s))=
        (.prepare (.rewind .rewind l),[]) := compactHeadRewindStep hk H w s true (V.current false)
    have Blank : (l.bank q false).current=false := by
      rw [compactHeadSelected]
      exact congrFun (wordBitView_probeEmpty (s.bank q) (x::rest) V) false
    have E₂ : reciprocalBatchToomTrialHeadTick hk H w (.prepare (.rewind .rewind l))=
        (.prepare (.rewind .ready t),[]) := compactHeadRewindStep hk H w l false Blank
    have Q : WordBitView (t.bank q) ⟨[],x::rest⟩ := by
      change WordBitView ((compactHeadInstall q l (wordBitKeep (l.bank q) .right)).bank q) _
      rw [compactHeadSelected]
      change WordBitView (wordBitKeep ((compactHeadInstall q s (wordBitKeep (s.bank q) .left)).bank q) .right) _
      rw [compactHeadSelected]
      exact wordBitView_restoreEmpty _ _ V
    refine ⟨t,?_,Q,rfl,rfl,fun j J => ?_⟩
    · have Gate : reciprocalBatchToomTrialHeadTick hk H w (.prepare (.rewind .ready t))=
          (.product ⟨.enter,a,t.bank,t.stack,t.depth⟩,[]) := rfl
      exact compactHeadPrepend E₁ (compactHeadPrepend E₂ (compactHeadPrepend (n:=0) Gate rfl))
    · exact (compactHeadParked q l _ j J).trans (compactHeadParked q s _ j J)
  | cons y past ih =>
    let q := w.old.wire 0
    let l := compactHeadInstall q s (wordBitKeep (s.bank q) .left)
    have U : WordBitView (l.bank q) ⟨past,y::x::rest⟩ := by
      change WordBitView ((compactHeadInstall q s (wordBitKeep (s.bank q) .left)).bank q) _
      rw [compactHeadSelected]
      exact wordBitView_moveLeft _ _ _ _ V
    obtain ⟨t,E,T⟩ := ih l (x::rest) y U
    have Step : reciprocalBatchToomTrialHeadTick hk H w (.prepare (.rewind .rewind s))=
        (.prepare (.rewind .rewind l),[]) := compactHeadRewindStep hk H w s true (V.current false)
    refine ⟨t,?_,?_⟩
    · exact compactHeadPrepend Step E
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using T.transInstall

/-- Exact, non-padded trial admission clock: one paid high-pass
adoption, one left entry, one left step per occupied compact
cell, one return from the blank probe, and one ready-to-root
gate. Even the zero-width case pays both physical probe steps. -/
theorem mountedReciprocalBatchToomCompactHeadAdmission {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a : ToomRoleLayout k}
    (w : ReciprocalBatchToomTrialWires b count a) (s : ReciprocalHighSlotBoard k Lane) (bits : List Bool)
    (V : WordBitView (s.bank (b 2)) ⟨bits.reverse,[]⟩) :
    ∃ t, execute (reciprocalBatchToomTrialHeadTick hk H w) (bits.length+4) (.prepare (.highDone ⟨.done,s⟩))=
        (.product ⟨.enter,a,t.bank,t.stack,t.depth⟩,[]) ∧ ReciprocalCompactHeadReturned (b 2) s t bits := by
  let q := w.old.wire 0
  have V₀ : WordBitView (s.bank q) ⟨bits.reverse,[]⟩ := by simpa only [q,w.old.quotient] using V
  have General (past : List Bool) (P : WordBitView (s.bank q) ⟨past,[]⟩) :
      ∃ t, execute (reciprocalBatchToomTrialHeadTick hk H w) (past.length+4) (.prepare (.highDone ⟨.done,s⟩))=
        (.product ⟨.enter,a,t.bank,t.stack,t.depth⟩,[]) ∧ ReciprocalCompactHeadReturned q s t past.reverse := by
    let l := compactHeadInstall q s (wordBitKeep (s.bank q) .left)
    have G : reciprocalBatchToomTrialHeadTick hk H w (.prepare (.highDone ⟨.done,s⟩))=
        (.prepare (.rewind .rewindStart s),[]) := rfl
    have L : reciprocalBatchToomTrialHeadTick hk H w (.prepare (.rewind .rewindStart s))=
        (.prepare (.rewind .rewind l),[]) := rfl
    cases past with
    | nil =>
      let t := compactHeadInstall q l (wordBitKeep (l.bank q) .right)
      have Blank : (l.bank q false).current=false := by
        change ((compactHeadInstall q s (wordBitKeep (s.bank q) .left)).bank q false).current=false
        rw [compactHeadSelected]
        exact congrFun (wordBitView_probeEmpty (s.bank q) [] P) false
      have E : reciprocalBatchToomTrialHeadTick hk H w (.prepare (.rewind .rewind l))=
          (.prepare (.rewind .ready t),[]) := compactHeadRewindStep hk H w l false Blank
      have B : WordBitView (t.bank q) ⟨[],[]⟩ := by
        change WordBitView ((compactHeadInstall q l (wordBitKeep (l.bank q) .right)).bank q) _
        rw [compactHeadSelected]
        change WordBitView (wordBitKeep ((compactHeadInstall q s (wordBitKeep (s.bank q) .left)).bank q) .right) _
        rw [compactHeadSelected]
        exact wordBitView_restoreEmpty _ _ P
      refine ⟨t,?_,B,rfl,rfl,fun j J => ?_⟩
      · have Gate : reciprocalBatchToomTrialHeadTick hk H w (.prepare (.rewind .ready t))=
            (.product ⟨.enter,a,t.bank,t.stack,t.depth⟩,[]) := rfl
        exact compactHeadPrepend G (compactHeadPrepend L (compactHeadPrepend E (compactHeadPrepend (n:=0) Gate rfl)))
      · exact (compactHeadParked q l _ j J).trans (compactHeadParked q s _ j J)
    | cons x past =>
      have B : WordBitView (l.bank q) ⟨past,[x]⟩ := by
        change WordBitView ((compactHeadInstall q s (wordBitKeep (s.bank q) .left)).bank q) _
        rw [compactHeadSelected]
        exact wordBitView_moveLeft _ _ _ _ P
      obtain ⟨t,E,T⟩ := compactHeadScan hk H w l past [] x B
      refine ⟨t,?_,?_⟩
      · exact compactHeadPrepend G (compactHeadPrepend L E)
      · simpa only [List.reverse_cons] using T.transInstall
  obtain ⟨t,E,T⟩ := General bits.reverse V₀
  rw [List.length_reverse] at E
  refine ⟨t,E,?_⟩
  simpa only [List.reverse_reverse,q,w.old.quotient] using T

/-- All verified nonmultiplication stages use the head tables:
marked compaction, the true compact-q rewind/admission, and the
whole correction/egress branch. The two root arithmetic cases
still use the actual common multiplier, not a purported compiler. -/
def reciprocalBatchToomShellHeadTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ReciprocalBatchToomCorrectionState k Lane) :
    ReciprocalBatchToomCorrectionState k Lane × List Bool :=
  match s with
  | .products (.first (.high ⟨.done,u⟩)) =>
    (.products (.trial (.prepare (.highDone ⟨.done,u⟩))),[])
  | .products (.first (.high u)) =>
    let v := reciprocalHighHeadTick b count u
    (.products (.first (.high v.1)),v.2)
  | .products (.trial (.prepare u)) =>
    let v := reciprocalBatchToomTrialHeadTick hk H w.products.trial (.prepare u)
    (.products (.trial v.1),v.2)
  | .correction u =>
    let v := batchCorrectionEgressHeadTick w.corr count u
    (.correction v.1,v.2)
  | _ => reciprocalBatchToomCorrectionTick hk H w s

theorem reciprocalBatchToomShellHeadTick_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ReciprocalBatchToomCorrectionState k Lane) :
    reciprocalBatchToomShellHeadTick hk H w s=reciprocalBatchToomCorrectionTick hk H w s := by
  cases s with
  | correction u => simp only [reciprocalBatchToomShellHeadTick,batchCorrectionEgressHeadTick_eq,reciprocalBatchToomCorrectionTick]
  | products u =>
    cases u with
    | first u =>
      cases u with
      | product _ => rfl
      | high u =>
        cases u with
        | mk p s =>
          cases p <;> simp only [reciprocalBatchToomShellHeadTick,
            reciprocalHighHeadTick_eq b count w.products.first.countSeparate] <;> rfl
    | trial u =>
      cases u with
      | product _ => rfl
      | prepare u => simp only [reciprocalBatchToomShellHeadTick,reciprocalBatchToomTrialHeadTick_eq]; rfl

theorem reciprocalBatchToomShellHeadExecute_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (n : Nat) (s : ReciprocalBatchToomCorrectionState k Lane) :
    execute (reciprocalBatchToomShellHeadTick hk H w) n s=
      execute (reciprocalBatchToomCorrectionTick hk H w) n s := by
  rw [funext (reciprocalBatchToomShellHeadTick_eq hk H w)]

structure ToomBaseLeafHeadPlan where
  phase : ToomBaseSixPhase
  moves : Fin 6 → Option ReciprocalHighHeadAction := fun _ => none

private def baseLeafSignedAction : SignedBitMove → ReciprocalHighHeadAction
  | .keep => .stay
  | .left => .keep .left
  | .right => .keep .right
  | .replaceRight b => .append b

private def baseLeafPut (i : Fin 6) (a : ReciprocalHighHeadAction) : Fin 6 → Option ReciprocalHighHeadAction :=
  fun j => if j=i then some a else none

private def baseLeafCopyMoves (r d : ReciprocalHighHeadAction) (src : Option ReciprocalHighHeadAction)
    (j : Fin 6) : Option ReciprocalHighHeadAction :=
  match j.val with | 2 => some d | 3 => src | 4 => some r | _ => none

private def baseLeafWipeSlot (i : Fin 4) : Fin 6 :=
  match i.val with | 0 => 3 | 1 => 4 | 2 => 5 | _ => 1

private def baseLeafWipeStart (i : Fin 4) : FlatBaseWipeLanePhase :=
  if i=3 then .rewindStart else .gather

private def baseLeafWipeReady : FlatBaseWipeLanePhase → Bool
  | .ready => true
  | _ => false

private def baseLeafAllReady (p : Fin 4 → FlatBaseWipeLanePhase) : Bool :=
  baseLeafWipeReady (p 0) && baseLeafWipeReady (p 1) && baseLeafWipeReady (p 2) && baseLeafWipeReady (p 3)

private def baseSeedMoves (x y a r : ReciprocalHighHeadAction) (i : Fin 6)
    : Option ReciprocalHighHeadAction :=
  match i.val with | 0 => some x | 1 => some y | 3 => some a | 4 => some r | _ => none

private def baseSeedGuarded (occ : Bool) : ReciprocalHighHeadAction :=
  if occ then .stay else .keep .right

/-- On the selected seed roles, accumulate an occupied zero and
advance one ruler cell in the same tick as an occupied operand.
The backward probe uses the real accumulator's occupied anchor;
a saturated operand head goes right again without another scan. -/
def toomBaseSeedHeadPlan (occ : Fin 6 → Bool) : FlatBaseSeedPhase → ToomBaseLeafHeadPlan
  | .left =>
    if occ 0 then ⟨.seed .left,baseSeedMoves (.keep .right) .stay (.append false) (.append true)⟩
    else ⟨.seed .right,baseSeedMoves .stay .stay .stay .stay⟩
  | .right =>
    if occ 1 then ⟨.seed .right,baseSeedMoves .stay (.keep .right) (.append false) (.append true)⟩
    else ⟨.seed .back,baseSeedMoves .stay .stay (.append false) .stay⟩
  | .back => ⟨.seed .probe,baseSeedMoves (.keep .left) (.keep .left) (.keep .left) (.keep .left)⟩
  | .probe =>
    if occ 3 then
      ⟨.seed .back,baseSeedMoves (baseSeedGuarded (occ 0)) (baseSeedGuarded (occ 1))
        (baseSeedGuarded (occ 3)) (baseSeedGuarded (occ 4))⟩
    else ⟨.seed .ready,baseSeedMoves (.keep .right) (.keep .right) (.keep .right) (.keep .right)⟩
  | .ready => {phase:=.choose}

/-- The live base leaf, from the original accumulator seed through
the multiplier-bit chooser, signed accumulation, delay shift, physical output copy and
four simultaneous reclaim lanes. Only the twelve current head
bits reach the table. The signed carry depends on a single
bit rate; the four wipe controls are width-independent. -/
def toomBaseLeafHeadPlan (read : Fin 6 → Bool → Bool) : ToomBaseSixPhase → Option ToomBaseLeafHeadPlan
  | .seed p => some (toomBaseSeedHeadPlan (fun i => read i false) p)
  | .choose =>
    if read 1 false then
      let b := read 1 true
      some ⟨.add b (.scan (fixedCarryZero (flatBaseMixedRate b))),baseLeafPut 1 (.keep .right)⟩
    else some {phase:=.copy .copy}
  | .add _ .ready => some {phase:=.delay .seek}
  | .add b p =>
    let g := signedBitControl p (read 3) (read 5) (read 0)
    some ⟨.add b g.phase,fun j => match j.val with
      | 0 => some (baseLeafSignedAction g.moves.sample)
      | 3 => some (baseLeafSignedAction g.moves.accumulator)
      | 5 => some (baseLeafSignedAction g.moves.delay)
      | _ => none⟩
  | .delay .ready => some {phase:=.choose}
  | .delay .seek =>
    if read 5 false then some ⟨.delay .seek,baseLeafPut 5 (.keep .right)⟩
    else some ⟨.delay .back,baseLeafPut 5 (.append true)⟩
  | .delay .back => some ⟨.delay .probe,baseLeafPut 5 (.keep .left)⟩
  | .delay .probe =>
    if read 5 false then some {phase:= .delay .back}
    else some ⟨.delay .ready,baseLeafPut 5 (.keep .right)⟩
  | .copy .copy =>
    if read 4 false then
      let present := read 3 false
      some ⟨.copy .copy,baseLeafCopyMoves (.keep .right) (.append (present && read 3 true))
        (if present then some (.keep .right) else none)⟩
    else some {phase:=.copy .back}
  | .copy .back => some ⟨.copy .probe,baseLeafCopyMoves (.keep .left) (.keep .left) none⟩
  | .copy .probe =>
    if read 4 false then some {phase:=.copy .back}
    else some ⟨.copy .ready,baseLeafCopyMoves (.keep .right) (.keep .right) none⟩
  | .copy .ready => some {phase:=.copy .wipe}
  | .copy .wipe => some {phase:=.wipe .wipe baseLeafWipeStart}
  | .wipe .ready lanes => some {phase:=.wipe .ready lanes}
  | .wipe .wipe lanes =>
    if baseLeafAllReady lanes then some {phase:=.wipe .ready lanes}
    else
      let g (i : Fin 4) := correctionWipeHeadPlan (read (baseLeafWipeSlot i) false) (lanes i)
      some ⟨.wipe .wipe (fun i => (g i).1),fun j => match j.val with
        | 1 => some (g 3).2 | 3 => some (g 0).2 | 4 => some (g 1).2 | 5 => some (g 2).2 | _ => none⟩

private def toomBaseLeafHeadInstall {k : Nat} (s : ToomBaseSixState k) (p : ToomBaseSixPhase)
    (actions : Fin 6 → Option ReciprocalHighHeadAction) : ToomBaseSixState k :=
  {s with phase:=p,bank:=fun j =>
    ((toomBaseSixDecode k (s.layout.symm j)).bind fun i =>
      (actions i).map (fun a => reciprocalHighHeadApply a (toomBaseSixCell s i))).getD (s.bank j)}

def toomBaseLeafHeadTick {k : Nat} (s : ToomBaseSixState k) : ToomBaseSixState k × List Bool :=
  match toomBaseLeafHeadPlan (fun i j => (toomBaseSixCell s i j).current) s.phase with
  | none => toomBaseSixTick s
  | some p => (toomBaseLeafHeadInstall s p.phase p.moves,[])

-- Proof-only access to the exact upstream equations. The head
-- table itself neither calls nor reconstructs the old plan.
local syntax "leaf_unfold " ident ident : tactic
macro_rules
  | `(tactic| leaf_unfold $m:ident $n:ident) =>
    let name := (Lean.Name.num (`_private ++ m.getId) 0) ++ `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `(tactic| unfold $(Lean.mkIdent name):ident)

open Lean Elab Tactic in
local elab "leaf_unfold_base" : tactic => do
  evalTactic (← `(tactic| unfold toomBaseSixTick))
  let root := Name.num `_private.FactorizationAlgebra.MountedToomFlatBaseSixBits 0 ++
    `PrimeFieldTapeLedger.ReducedAddTape
  for n in [`sixPlan, `sixInstall, `sixIdle, `sixPut, `addWrites, `copyWrites, `sixWipeWrites, `seedWrites] do
    evalTactic (← `(tactic| try unfold $(mkIdent (root ++ n)):ident))

private theorem baseLeafActionSigned {c : Int} (s : SignedBitState c) :
    let g := signedBitControl s.phase (fun j => (s.ports.accumulator j).current)
      (fun j => (s.ports.delay j).current) (fun j => (s.ports.sample j).current)
    signedBitTick s=(⟨g.phase,
      ⟨reciprocalHighHeadApply (baseLeafSignedAction g.moves.accumulator) s.ports.accumulator,
       reciprocalHighHeadApply (baseLeafSignedAction g.moves.delay) s.ports.delay,
       reciprocalHighHeadApply (baseLeafSignedAction g.moves.sample) s.ports.sample⟩⟩,[]) := by
  unfold signedBitTick
  leaf_unfold PrimeFieldFactorization.SignedContributionBits signedBitPlanAt
  dsimp only
  generalize signedBitControl s.phase (fun j => (s.ports.accumulator j).current)
    (fun j => (s.ports.delay j).current) (fun j => (s.ports.sample j).current)=g
  rcases g with ⟨p,⟨a,d,y⟩⟩
  cases a <;> cases d <;> cases y <;> rfl

local syntax "leaf_base_private " ident : term
macro_rules
  | `(leaf_base_private $n:ident) =>
    let name := (Lean.Name.num `_private.FactorizationAlgebra.MountedToomFlatBaseSixBits 0) ++
      `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `($(Lean.mkIdent name):ident)

private theorem baseLeafAllReadyOld (lanes : Fin 4 → FlatBaseWipeLanePhase) :
    (leaf_base_private sixAllWipeReady) lanes=baseLeafAllReady lanes := by
  leaf_unfold FactorizationAlgebra.MountedToomFlatBaseSixBits sixAllWipeReady
  unfold baseLeafAllReady
  have E (p : FlatBaseWipeLanePhase) : (leaf_base_private sixWipeReady) p=baseLeafWipeReady p := by
    cases p <;> rfl
  simp only [E]

-- Only the old seed equations are unfolded in the proof. Runtime
-- receives the occupied observations and a fixed six-role write dictionary.
open Lean Elab Tactic in
local elab "leaf_unfold_seed" : tactic => do
  evalTactic (← `(tactic| unfold flatBaseSeedLocalTick))
  let root := Name.num `_private.FactorizationAlgebra.MountedToomFlatBaseSeedBits 0 ++
    `PrimeFieldTapeLedger.ReducedAddTape
  for n in [`seedWordsMap, `seedProbe, `seedCommit, `seedUnprobe, `seedOccupied, `seedWrite] do
    evalTactic (← `(tactic| try unfold $(mkIdent (root ++ n)):ident))

/-- The physical seed projection agrees with the original six-port
tick for every ambient bank, including malformed pairs and occupied
zeros. No stack segment is changed by a seed instruction. -/
theorem toomBaseSeedHeadPlan_eq {k : Nat} (a : ToomRoleLayout k)
    (bank : ToomGlobalRole k → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
    (d : Unit → ContinuationBitTape) (p : FlatBaseSeedPhase) :
    toomBaseLeafHeadTick ⟨.seed p,a,bank,z,d⟩=toomBaseSixTick ⟨.seed p,a,bank,z,d⟩ := by
  cases p with
  | ready => rfl
  | left =>
    leaf_unfold_base
    leaf_unfold_seed
    cases L : (bank (toomBaseSixRole a 0) false).current <;>
      simp only [toomBaseLeafHeadTick,toomBaseLeafHeadPlan,toomBaseSeedHeadPlan,toomBaseLeafHeadInstall,
        toomBaseSixCell,L,baseSeedMoves,Bool.false_eq_true,ite_true,ite_false]
    all_goals
      congr 2
      funext j
      cases toomBaseSixDecode k (a.symm j) with
      | none => rfl
      | some i => fin_cases i <;> rfl
  | right =>
    leaf_unfold_base
    leaf_unfold_seed
    cases R : (bank (toomBaseSixRole a 1) false).current <;>
      simp only [toomBaseLeafHeadTick,toomBaseLeafHeadPlan,toomBaseSeedHeadPlan,toomBaseLeafHeadInstall,
        toomBaseSixCell,R,baseSeedMoves,Bool.false_eq_true,ite_true,ite_false]
    all_goals
      congr 2
      funext j
      cases toomBaseSixDecode k (a.symm j) with
      | none => rfl
      | some i => fin_cases i <;> rfl
  | back =>
    leaf_unfold_base
    leaf_unfold_seed
    simp only [toomBaseLeafHeadTick,toomBaseLeafHeadPlan,toomBaseSeedHeadPlan,toomBaseLeafHeadInstall,baseSeedMoves]
    congr 2
    funext j
    cases toomBaseSixDecode k (a.symm j) with
    | none => rfl
    | some i => fin_cases i <;> rfl
  | probe =>
    leaf_unfold_base
    leaf_unfold_seed
    cases L : (bank (toomBaseSixRole a 0) false).current <;>
      cases R : (bank (toomBaseSixRole a 1) false).current <;>
      cases A : (bank (toomBaseSixRole a 3) false).current <;>
      cases G : (bank (toomBaseSixRole a 4) false).current <;>
      simp only [toomBaseLeafHeadTick,toomBaseLeafHeadPlan,toomBaseSeedHeadPlan,toomBaseLeafHeadInstall,
        toomBaseSixCell,L,R,A,G,baseSeedMoves,baseSeedGuarded,Bool.false_eq_true,ite_true,ite_false]
    all_goals
      congr 2
      funext j
      cases toomBaseSixDecode k (a.symm j) with
      | none => rfl
      | some i => fin_cases i <;> rfl

set_option maxHeartbeats 1300000 in
set_option linter.unusedSimpArgs false in
/-- Exact six-pair transition: the original placement function
is used and every nonselected ordinary or saved frame lane is
unchanged. The actual accumulator/ruler seed shares this table. -/
theorem toomBaseLeafHeadTick_eq {k : Nat} (s : ToomBaseSixState k) :
    toomBaseLeafHeadTick s=toomBaseSixTick s := by
  rcases s with ⟨p,a,bank,z,d⟩
  cases p with
  | seed p => exact toomBaseSeedHeadPlan_eq a bank z d p
  | choose =>
    leaf_unfold_base
    cases O : (bank (toomBaseSixRole a 1) false).current <;>
      simp only [toomBaseLeafHeadTick,toomBaseLeafHeadPlan,toomBaseLeafHeadInstall,toomBaseSixCell,O,
        baseLeafPut,Bool.false_eq_true,ite_true,ite_false]
    all_goals
      first | rfl | (congr 2; funext j; cases toomBaseSixDecode k (a.symm j) with
        | none => rfl
        | some i => fin_cases i <;> rfl)
  | add v p =>
    cases p <;> leaf_unfold_base <;>
      simp only [toomBaseLeafHeadTick,toomBaseLeafHeadPlan,toomBaseLeafHeadInstall,baseLeafActionSigned]
    all_goals
      first | rfl | (congr 2; funext j; cases toomBaseSixDecode k (a.symm j) with
        | none => rfl
        | some i => fin_cases i <;> rfl)
  | delay p =>
    cases p <;> leaf_unfold_base <;> cases O : (bank (toomBaseSixRole a 5) false).current <;>
      simp only [toomBaseLeafHeadTick,toomBaseLeafHeadPlan,toomBaseLeafHeadInstall,toomBaseSixCell,O,
        baseLeafPut,Bool.false_eq_true,ite_true,ite_false]
    all_goals
      first | rfl | (congr 2; funext j; cases toomBaseSixDecode k (a.symm j) with
        | none => rfl
        | some i => fin_cases i <;> rfl)
  | copy p =>
    cases p <;> leaf_unfold_base <;>
      cases O : (bank (toomBaseSixRole a 4) false).current <;> cases P : (bank (toomBaseSixRole a 3) false).current <;>
      simp only [toomBaseLeafHeadTick,toomBaseLeafHeadPlan,toomBaseLeafHeadInstall,toomBaseSixCell,O,P,
        baseLeafCopyMoves,Bool.false_eq_true,ite_true,ite_false]
    all_goals
      first | rfl | (congr 2; funext j; cases toomBaseSixDecode k (a.symm j) with
        | none => rfl
        | some i => fin_cases i <;> rfl)
  | wipe p lanes =>
    cases p with
    | ready => rfl
    | wipe =>
      leaf_unfold_base
      cases Q : baseLeafAllReady lanes <;>
        simp only [toomBaseLeafHeadTick,toomBaseLeafHeadPlan,toomBaseLeafHeadInstall,
          baseLeafAllReadyOld,Q,← correctionWipeHeadTick_eq,Bool.false_eq_true,ite_true,ite_false]
      all_goals
        try leaf_unfold FactorizationAlgebra.MountedToomFlatBaseSixBits sixWipeSlot
        try simp only [correctionWipeHeadTick]
        first | rfl | (congr 2; funext j; cases toomBaseSixDecode k (a.symm j) with
          | none => rfl
          | some i => fin_cases i <;> rfl)

private def toomLeafHeadWrite {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane)
    (t : ToomBaseSixState k) : ToomAmbientRootState k Lane :=
  ⟨.baseRun t.phase,t.layout,(fun j => match b.role j with | some i => t.bank i | none => s.bank j),t.stack,t.depth⟩

/-- The actual unary continuation gate needs only the current
depth bit. A present marker is erased in place; a blank probe
rewinds; only the popped-mark phase admits the real frame pop. -/
def toomBaseReturnHeadPlan {k : Nat} (read : Bool) :
    ContinuationBitPhase Unit → ToomAmbientRootPhase k × Option (Bool × ContinuationBitMove)
  | .write () => (.baseDepth .written,some (true,.right))
  | .probe => (.baseDepth .inspect,some (read,.left))
  | .inspect =>
    if read then (.baseDepth (.popped ()),some (false,.stay))
    else (.baseDepth (.retained none),some (false,.right))
  | .popped () => (.basePop (.main (.popChoose (Fin.last _))),none)
  | p => (.baseDepth p,some (read,.stay))

private def toomBaseReturnHeadTick {k : Nat} {Lane : Type} (s : ToomAmbientRootState k Lane)
    (p : ContinuationBitPhase Unit) : ToomAmbientRootState k Lane × List Bool :=
  let g := toomBaseReturnHeadPlan ((s.depth ()).current) p
  let d := match g.2 with
    | none => s.depth
    | some (write,motion) => fun i => continuationBitStep (s.depth i) write motion
  ({s with phase:=g.1,depth:=d},[])

private theorem toomBaseAmbientBankReadWrite {k : Nat} {Lane : Type}
    (b : ToomAmbientWires k Lane) (bank : Lane → BaseBitPair) :
    (fun j => match b.role j with | some i => bank (b.wire i) | none => bank j)=bank := by
  funext j
  split
  · rename_i i E
    rw [b.exactRole E]
  · rfl

set_option linter.unusedSimpArgs false in
/-- The unary marker and frame-pop admission are the original
clock and physical depth/head actions. The archived frame bank is
not read here; subsequent continuation-frame work is distinct. -/
theorem toomBaseReturnHeadTick_eq {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (a : ToomRoleLayout k) (bank : Lane → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (d : Unit → ContinuationBitTape)
    (p : ContinuationBitPhase Unit) :
    toomBaseReturnHeadTick ⟨.baseDepth p,a,bank,z,d⟩ p=
      toomFullAmbientTick hk H b ⟨.baseDepth p,a,bank,z,d⟩ := by
  cases p <;> (try cases ‹Unit›)
  all_goals
    change _=((⟨_,_,(fun j => match b.role j with | some i => bank (b.wire i) | none => bank j),_,_⟩ :
      ToomAmbientRootState k Lane),_)
    rw [toomBaseAmbientBankReadWrite]
    try rfl
  leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick
  simp only [toomAmbientRootRead,toomAmbientStage]
  leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry toomRootReturnControllerLocalTick
  leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry rootBaseReturnLocalTick
  leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry rootDepthState
  simp only [toomBaseReturnHeadTick,toomBaseReturnHeadPlan,continuationBitTick,continuationBitControl,toomDepthBitCodec]
  by_cases V : (d ()).current=true <;> simp only [V,ite_true,ite_false]
  rfl

/-- Mounted stack plans keep the original ordinary and frame
instructions in the router's common per-physical-tape vocabulary. -/
structure ToomAmbientFrameHeadPlan (k : Nat) where
  phase : ToomAmbientRootPhase k
  layout : ToomRoleLayout k
  ports : FlatResumePortPlan k

private def frameResumeLayout {k : Nat} : FlatResumeControl k → ToomRoleLayout k
  | .readTag _ => Equiv.refl _
  | .attach _ a | .choose _ a | .gates _ _ a | .saving _ a _ | .cutoff a _ | .readback a _ => a

private def frameHeadPorts {k : Nat} (a : ToomRoleLayout k) (p : WordFrameBitPlan (ToomRoleTag k) (toomRoleLoanCount k)) :
    FlatResumePortPlan k :=
  let sel := toomFrameBitSelect a
  ⟨.readTag p.phase,p.word.map (fun (i,w,d) => (sel i,w,d)),p.stack,false⟩

/-- At the real frame-pop scan, the only ordinary access is one
selected occupied/data pair; the frame action uses the current
fixed encoded column. The popped tag is the only next-layout and
sibling selector. No width-sized list or history is read. -/
def toomAmbientFrameHeadPlan {k : Nat} (a : ToomRoleLayout k) (rd : FlatResumeLane k → Bool) :
    WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k) → ToomAmbientFrameHeadPlan k
  | .main (.popped tag) =>
    ⟨.child (.readTag (.main (.popped tag))),Equiv.refl _,{next:=.readTag (.main (.popped tag))}⟩
  | p =>
    let g := wordFrameBitControl (toomContinuationCodec k) (toomFrameBitSelect a) p
      (fun j v => rd (.inl (j,v))) (fun j => rd (.inr (.inl j)))
    ⟨.basePop g.phase,a,frameHeadPorts a g⟩

private def toomAmbientFrameHeadRails {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) : FlatResumeRails k :=
  ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩

private def toomAmbientFrameHeadInstall {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (g : ToomAmbientFrameHeadPlan k) : ToomAmbientRootState k Lane :=
  let r := flatResumeApply (toomAmbientFrameHeadRails b s) g.ports
  ⟨g.phase,g.layout,fun j => match b.role j with | some i => r.ordinary i | none => s.bank j,r.frame,r.depth⟩

private def toomAmbientPopHeadTick {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (p : WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k)) :
    ToomAmbientRootState k Lane × List Bool :=
  (toomAmbientFrameHeadInstall b s (toomAmbientFrameHeadPlan s.layout (flatResumeRead (toomAmbientFrameHeadRails b s)) p),[])

def toomAmbientChildScheduleHeadTick {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (p : FlatResumeControl k) : ToomAmbientRootState k Lane × List Bool :=
  let g := flatResumePlan (flatResumeRead (toomAmbientFrameHeadRails b s)) p
  (toomAmbientFrameHeadInstall b s ⟨.child g.next,frameResumeLayout g.next,g⟩,[])

/-- Reuse the same literal bit-port dictionary as the push scheduler
for the actual pop scanner, which can load, rewind or erase one
cell of the restored ordinary lane and move the current frame column. -/
theorem toomFrameHeadPorts_eq {k : Nat} (a : ToomRoleLayout k)
    (d : Unit → ContinuationBitTape) (f : ToomBaseSixPopFrame k) :
    let r : FlatResumeRails k := ⟨f.bank,f.stack,d⟩
    let sel := toomFrameBitSelect a
    let g := wordFrameBitControl (toomContinuationCodec k) sel f.phase
      (fun j b => (f.bank j b).current) (fun j => (f.stack j).current)
    let t := (wordFrameBitTick (toomContinuationCodec k) sel f).1
    flatResumeApply r (frameHeadPorts a g)=⟨t.bank,t.stack,d⟩ := by
  intro r sel g t
  change FlatResumeRails.mk _ _ _ = _
  congr 1
  · funext j b
    dsimp only [t,wordFrameBitTick]
    change _ = (wordFrameBitTick (toomContinuationCodec k) sel f).1.bank j b
    unfold wordFrameBitTick
    have G : wordFrameBitControl (toomContinuationCodec k) sel f.phase
      (fun j b => (f.bank j b).current) (fun j => (f.stack j).current)=g := rfl
    rw [G]
    cases W : g.word with
    | none =>
      simp only [flatResumeApplyLane,flatResumePortInstruction,frameHeadPorts,W,Option.map_none]
      rfl
    | some op =>
      rcases op with ⟨i,w,m⟩
      simp only [flatResumeApplyLane,flatResumePortInstruction,frameHeadPorts,W,Option.map_some]
      let effect (w : FrameBitWordWrite) : Bool → ContinuationBitTape :=
        match w with
        | .keep => wordBitKeep (f.bank j) m
        | .blank => wordBitMove (f.bank j) (fun _ => false) m
        | .value x => wordBitMove (f.bank j) (wordBitCode x) m
      change _ = (if j=sel i then effect w else f.bank j) b
      by_cases E : j=toomFrameBitSelect a i
      · have E' : j=sel i := E
        simp only [ite_eq_left E,ite_eq_left E']
        cases w <;> rfl
      · have E' : j≠sel i := E
        simp only [ite_eq_right E,ite_eq_right E']
        rfl
  · funext i
    dsimp only [t]
    rw [wordFrameBitTick]
    have G : wordFrameBitControl (toomContinuationCodec k) sel f.phase
      (fun j b => (f.bank j b).current) (fun j => (f.stack j).current)=g := rfl
    rw [G]
    cases W : g.stack with
    | none => simp only [flatResumeApplyLane,flatResumePortInstruction,frameHeadPorts,W]; rfl
    | some op => cases op <;> simp only [flatResumeApplyLane,flatResumePortInstruction,
        frameHeadPorts,W] <;> rfl

private theorem toomPopHeadScanStep {k : Nat} {Lane : Type}
    (b : ToomAmbientWires k Lane) (a : ToomRoleLayout k) (bank : Lane → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (d : Unit → ContinuationBitTape)
    (p : WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k)) :
    let r : FlatResumeRails k := ⟨fun i => bank (b.wire i),z,d⟩
    let g := wordFrameBitControl (toomContinuationCodec k) (toomFrameBitSelect a) p
      (fun j v => flatResumeRead r (.inl (j,v))) (fun j => flatResumeRead r (.inr (.inl j)))
    let f := (wordFrameBitTick (toomContinuationCodec k) (toomFrameBitSelect a) ⟨p,r.ordinary,z⟩).1
    toomAmbientFrameHeadInstall b ⟨.basePop p,a,bank,z,d⟩ ⟨.basePop g.phase,a,frameHeadPorts a g⟩=
      ⟨.basePop f.phase,a,(fun j => match b.role j with | some i => f.bank i | none => bank j),f.stack,d⟩ := by
  intro r g f
  unfold toomAmbientFrameHeadInstall
  have P := toomFrameHeadPorts_eq a d ⟨p,r.ordinary,z⟩
  change flatResumeApply r (frameHeadPorts a g)=⟨f.bank,f.stack,d⟩ at P
  change (let t := flatResumeApply r (frameHeadPorts a g)
    (⟨.basePop g.phase,a,(fun j => match b.role j with | some i => t.ordinary i | none => bank j),t.frame,t.depth⟩ :
      ToomAmbientRootState k Lane)) = _
  rw [P]
  rfl

/-- Actual original frame-pop tick, including the popped-header
gate. Every unselected physical pair and every depth bit is unchanged. -/
theorem toomAmbientPopHeadTick_eq {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (a : ToomRoleLayout k) (bank : Lane → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (d : Unit → ContinuationBitTape)
    (p : WordFrameBitPhase (ToomRoleTag k) (toomRoleLoanCount k)) :
    toomAmbientPopHeadTick b ⟨.basePop p,a,bank,z,d⟩ p=
      toomFullAmbientTick hk H b ⟨.basePop p,a,bank,z,d⟩ := by
  have Q (p) := toomPopHeadScanStep b a bank z d p
  cases p with
  | main p =>
    cases p <;> first | exact congrArg (fun s => (s,[])) (Q (.main _)) | rfl
  | _ => exact congrArg (fun s => (s,[])) (Q _)

/-- The literal dispatch immediately after physical frame decoding
runs the same port table and obtains the caller/site from the
decoded tag rather than from an external parent parameter. -/
theorem toomAmbientRestoredTagHeadTick_eq {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (a : ToomRoleLayout k) (bank : Lane → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (d : Unit → ContinuationBitTape)
    (p : FlatResumeControl k) (V : (∃ f, p=.readTag f) ∨ (∃ i l, p=.attach i l)) :
    toomAmbientChildScheduleHeadTick b ⟨.child p,a,bank,z,d⟩ p=
      toomFullAmbientTick hk H b ⟨.child p,a,bank,z,d⟩ := by
  rcases V with (⟨f,rfl⟩|⟨i,l,rfl⟩)
  · cases f with
    | main q => cases q <;> rfl
    | _ => rfl
  · rfl

/-- A simultaneous ordinary-pair plan for the signed sweep and
fixed-divisor copy/erase pass. Carriers do not occur in its view. -/
structure ToomArithmeticHeadPlan (k : Nat) where
  phase : ToomAmbientBackendControl k
  move : ToomGlobalRole k → ReciprocalHighHeadAction := fun _ => .stay

-- Shared by the actual operand-site and interpolation pipelines;
-- only placement and the fixed rate differ.
private def placedSignedHeadPlan {k : Nat} {c : Int} (r : SignedBitPorts (ToomGlobalRole k))
    (rd : ToomGlobalRole k → Bool → Bool) (p : SignedBitPhase c) : SignedBitPlan c :=
  signedBitControl p (rd r.accumulator) (rd r.delay) (rd r.sample)

private def placedSignedHeadMoves {k : Nat} (r : SignedBitPorts (ToomGlobalRole k))
    (m : SignedBitPorts SignedBitMove) (j : ToomGlobalRole k) : ReciprocalHighHeadAction :=
  if j=r.accumulator then baseLeafSignedAction m.accumulator
  else if j=r.delay then baseLeafSignedAction m.delay
  else if j=r.sample then baseLeafSignedAction m.sample
  else .stay

private def arithmeticSignedRoles {k : Nat} (a : ToomRoleLayout k) (u : FlatSignedSweepIndex k) :
    SignedBitPorts (ToomGlobalRole k) :=
  ⟨flatSignedSweepAccumulator a,flatSignedSweepDelay a (toomScheduleRow u),
    flatSignedSweepSample a (toomScheduleSite u)⟩

private def arithmeticSignedMoves {k : Nat} (a : ToomRoleLayout k) (u : FlatSignedSweepIndex k) :=
  placedSignedHeadMoves (arithmeticSignedRoles a u)

private def arithmeticNormalizeAction : NormalizeMove → ReciprocalHighHeadAction
  | .stay => .stay
  | .left => .keep .left
  | .right => .keep .right
  | .putRight b => .append b
  | .put b => .put b
  | .clear => .erase

private def arithmeticNormalizeMoves {k : Nat} (a : ToomRoleLayout k)
    (m : NormalizePorts NormalizeMove) (j : ToomGlobalRole k) : ReciprocalHighHeadAction :=
  if j=flatSignedSweepAccumulator a then arithmeticNormalizeAction m.numerator
  else if j=flatFullReadbackScratch a then arithmeticNormalizeAction m.quotient
  else if j=flatFullReadbackRuler a then arithmeticNormalizeAction m.ruler
  else if j=flatFullReadbackOutput a then arithmeticNormalizeAction m.output
  else .stay

/-- One of the two genuine alternating loan waves. A left move is
already paid by the first wave and must not be repeated during an
erase; a blank probe is restored, not erased. -/
def toomLoanHeadPlan (second occ : Bool) (p : FlatLoanPhase) : FlatLoanPhase × ReciprocalHighHeadAction :=
  if second then
    match p with
    | .probe => if occ then (.wipe,wipeProbeHeadAction occ false) else (.ready,wipeProbeHeadAction occ false)
    | p => (p,.stay)
  else
    match p with
    | .gather => if occ then (.gather,(correctionWipeHeadPlan occ .gather).2) else (.wipe,.stay)
    | .wipe => (.probe,(correctionWipeHeadPlan occ .rewindStart).2)
    | p => (p,.stay)

theorem toomLoanHeadPlan_eq (second : Bool) (p : FlatLoanPhase) (w : BaseBitPair) :
    let g := toomLoanHeadPlan second (w false).current p
    (g.1,reciprocalHighHeadApply g.2 w)=
      (if second then flatLoanBitSecond p w else flatLoanBitFirst p w) := by
  cases second <;> cases p <;> cases O : (w false).current <;>
    simp only [toomLoanHeadPlan,wipeProbeHeadAction,correctionWipeHeadPlan,flatLoanBitFirst,flatLoanBitSecond,
      O,Bool.false_eq_true,ite_true,ite_false] <;> rfl

private def loanHeadReady : FlatLoanPhase → Bool
  | .ready => true
  | _ => false

private def loanHeadAllReady {k : Nat} (p : Fin (toomRoleLoanCount k) → FlatLoanPhase) : Bool :=
  (List.ofFn (fun j => loanHeadReady (p j))).all id

private def loanHeadWavePlan {k : Nat} (second : Bool) (a : ToomRoleLayout k)
    (rd : ToomGlobalRole k → Bool → Bool) (p : Fin (toomRoleLoanCount k) → FlatLoanPhase) :
    ToomArithmeticHeadPlan k :=
  let step (i : Fin (toomRoleLoanCount k)) := toomLoanHeadPlan second (rd (a (.inr i)) false) (p i)
  ⟨if second then .eraseFirst (fun i => (step i).1) else .eraseSecond (fun i => (step i).1),
    fun j => match a.symm j with | .inl _ => .stay | .inr i => (step i).2⟩

private def arithmeticSeekMoves {k : Nat} (a : ToomRoleLayout k) (j : ToomGlobalRole k) : ReciprocalHighHeadAction :=
  if j=flatSignedSweepAccumulator a then .keep .right
  else if j=flatFullReadbackScratch a then .append false
  else .stay

/-- The nonleaf arithmetic control sees only the actual selected
heads. Signed rates and divider remainders are bounded by the fixed
arity, not by the width of the numerator or child products. -/
def toomArithmeticHeadPlan {k : Nat} (a : ToomRoleLayout k) (rd : ToomGlobalRole k → Bool → Bool) :
    ToomAmbientBackendControl k → Option (ToomArithmeticHeadPlan k)
  | .entered .interpolate => some {phase:=.choose 0}
  | .entered p => some {phase:=.entered p}
  | .choose c =>
    if h : c.val<toomPointCount k*toomPointCount k then
      let u : FlatSignedSweepIndex k := ⟨c.val,h⟩
      some {phase:=.signed u (.scan (fixedCarryZero (flatSignedSweepRate u)))}
    else some {phase:=.signedReady}
  | .signed u .ready => some {phase:=.choose (flatSignedSweepNext u)}
  | .signed u p =>
    let g := placedSignedHeadPlan (arithmeticSignedRoles a u) rd p
    some ⟨.signed u g.phase,arithmeticSignedMoves a u g.moves⟩
  | .signedReady => some {phase:=.seek}
  | .seek =>
    if rd (flatSignedSweepAccumulator a) false then some ⟨.numeral,arithmeticSeekMoves a⟩
    else some {phase:=.empty}
  | .numeral => some {phase:=.normalize .seek}
  | .empty => some {phase:=.empty}
  | .normalize .ready => some {phase:=.reclaim}
  | .normalize p =>
    let g := normalizeBitControl (toomFixedDivisor_pos k) p (rd (flatSignedSweepAccumulator a))
      (rd (flatFullReadbackScratch a)) (rd (flatFullReadbackRuler a)) (rd (flatFullReadbackOutput a))
    some ⟨.normalize g.phase,arithmeticNormalizeMoves a g.moves⟩
  | .reclaim => some {phase:=.eraseFirst (fun _ => .gather)}
  | .eraseFirst p =>
    if loanHeadAllReady p then some {phase:=.returned}
    else some (loanHeadWavePlan false a rd p)
  | .eraseSecond p => some (loanHeadWavePlan true a rd p)
  | .returned => some {phase:=.probe .probe}
  | _ => none

private def toomArithmeticHeadInstall {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (g : ToomArithmeticHeadPlan k) : ToomAmbientRootState k Lane :=
  ⟨.egress g.phase,s.layout,fun j => match b.role j with
     | some i => reciprocalHighHeadApply (g.move i) (s.bank (b.wire i))
     | none => s.bank j,s.stack,s.depth⟩

/-- Physical instantiation on the original placed pairs. Unselected
tapes (including every stack/depth carrier) are not touched. -/
def toomArithmeticHeadTick {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k) (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (p : ToomAmbientBackendControl k) : ToomAmbientRootState k Lane × List Bool :=
  match toomArithmeticHeadPlan s.layout (fun i j => (s.bank (b.wire i) j).current) p with
  | some g => (toomArithmeticHeadInstall b s g,[])
  | none => toomFullAmbientTick hk H b s

private theorem toomArithmeticHeadBank {k : Nat} (bank : ToomGlobalRole k → BaseBitPair)
    (j : ToomGlobalRole k) (u₀ u₁ u₂ : ToomGlobalRole k) (m₀ m₁ m₂ : ReciprocalHighHeadAction) :
    reciprocalHighHeadApply (if j=u₀ then m₀ else if j=u₁ then m₁ else if j=u₂ then m₂ else .stay) (bank j)=
    (if j=u₀ then reciprocalHighHeadApply m₀ (bank u₀)
     else if j=u₁ then reciprocalHighHeadApply m₁ (bank u₁)
     else if j=u₂ then reciprocalHighHeadApply m₂ (bank u₂) else bank j) := by
  by_cases E : j=u₀
  · simp only [E,ite_true]
  · simp only [ite_eq_right E]
    by_cases F : j=u₁
    · simp only [F,ite_true]
    · simp only [ite_eq_right F]
      by_cases G : j=u₂
      · simp only [G,ite_true]
      · simp only [ite_eq_right G]; rfl

local syntax "norm_origin " ident : term
macro_rules
  | `(norm_origin $n:ident) =>
    let name := (Lean.Name.num `_private.FactorizationAlgebra.MountedToomNormalizeBits 0) ++
      `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `($(Lean.mkIdent name):ident)

private theorem arithmeticNormalizeAction_eq (m : NormalizeMove) (w : BaseBitPair) :
    (norm_origin normalizeMove) m w=reciprocalHighHeadApply (arithmeticNormalizeAction m) w := by
  cases m <;> rfl

private theorem toomHeadNormalizePorts {d : Nat} (hd : 0<d) (s : NormalizeBitState d) :
    let p := s.ports
    let g := normalizeBitControl hd s.phase (fun i => (p.numerator i).current)
      (fun i => (p.quotient i).current) (fun i => (p.ruler i).current) (fun i => (p.output i).current)
    normalizeBitTick hd s=
      (⟨g.phase,⟨reciprocalHighHeadApply (arithmeticNormalizeAction g.moves.numerator) p.numerator,
        reciprocalHighHeadApply (arithmeticNormalizeAction g.moves.quotient) p.quotient,
        reciprocalHighHeadApply (arithmeticNormalizeAction g.moves.ruler) p.ruler,
        reciprocalHighHeadApply (arithmeticNormalizeAction g.moves.output) p.output⟩⟩,[]) := by
  intro p g
  unfold normalizeBitTick
  leaf_unfold FactorizationAlgebra.MountedToomNormalizeBits normalizeApply
  leaf_unfold FactorizationAlgebra.MountedToomNormalizeBits normalizePlanAt
  leaf_unfold FactorizationAlgebra.MountedToomNormalizeBits NormalizePorts.zip
  simp only [arithmeticNormalizeAction_eq]
  rfl

/-- The arithmetic actions implement the actual mounted normalizer
on its original numerator, quotient scratch, ruler and output rails. -/
theorem toomHeadNormalizeTick_eq {k : Nat} (s : FlatMountedNormalizeState k) :
    let a := s.board.layout
    let bank := s.board.bank
    let rd := fun i j => (bank i j).current
    let g := normalizeBitControl (toomFixedDivisor_pos k) s.phase (rd (flatSignedSweepAccumulator a))
      (rd (flatFullReadbackScratch a)) (rd (flatFullReadbackRuler a)) (rd (flatFullReadbackOutput a))
    flatMountedNormalizeTick s=
      (⟨g.phase,{s.board with bank:=fun j => reciprocalHighHeadApply (arithmeticNormalizeMoves a g.moves j) (bank j)}⟩,[]) := by
  intro a bank rd g
  unfold flatMountedNormalizeTick
  rw [toomHeadNormalizePorts]
  leaf_unfold FactorizationAlgebra.MountedToomFlatNormalizeBits mountedFinishWrite
  have E : (fun j => if j=flatSignedSweepAccumulator a then reciprocalHighHeadApply (arithmeticNormalizeAction g.moves.numerator) (bank (flatSignedSweepAccumulator a))
    else if j=flatFullReadbackScratch a then reciprocalHighHeadApply (arithmeticNormalizeAction g.moves.quotient) (bank (flatFullReadbackScratch a))
    else if j=flatFullReadbackRuler a then reciprocalHighHeadApply (arithmeticNormalizeAction g.moves.ruler) (bank (flatFullReadbackRuler a))
    else if j=flatFullReadbackOutput a then reciprocalHighHeadApply (arithmeticNormalizeAction g.moves.output) (bank (flatFullReadbackOutput a))
    else bank j) = (fun j => reciprocalHighHeadApply (arithmeticNormalizeMoves a g.moves j) (bank j)) := by
    funext j
    unfold arithmeticNormalizeMoves
    by_cases A : j=flatSignedSweepAccumulator a
    · simp only [A,ite_true]
    · simp only [ite_eq_right A]
      by_cases Q : j=flatFullReadbackScratch a
      · simp only [ite_eq_left Q]; rw [Q]
      · simp only [ite_eq_right Q]
        by_cases R : j=flatFullReadbackRuler a
        · simp only [ite_eq_left R]; rw [R]
        · simp only [ite_eq_right R]
          by_cases O : j=flatFullReadbackOutput a
          · simp only [ite_eq_left O]; rw [O]
          · simp only [ite_eq_right O]; rfl
  change ((⟨g.phase,{s.board with bank:=_}⟩ : FlatMountedNormalizeState k),([] : List Bool)) =
    (⟨g.phase,{s.board with bank:=_}⟩,[])
  exact congrArg (fun w => ((⟨g.phase,{s.board with bank:=w}⟩ : FlatMountedNormalizeState k),([] : List Bool))) E

private theorem arithmeticSignedLocal {k : Nat} {u : FlatSignedSweepIndex k} (s : FlatSignedSweepLocal u) :
    let a := s.board.layout
    let bank := s.board.bank
    let rd := fun i j => (bank i j).current
    let g := signedBitControl s.phase (rd (flatSignedSweepAccumulator a))
      (rd (flatSignedSweepDelay a (toomScheduleRow u))) (rd (flatSignedSweepSample a (toomScheduleSite u)))
    flatSignedSweepLocalTick s=
      (⟨g.phase,{s.board with bank:=fun j => reciprocalHighHeadApply (arithmeticSignedMoves a u g.moves j) (bank j)}⟩,[]) := by
  intro a bank rd g
  unfold flatSignedSweepLocalTick
  rw [baseLeafActionSigned]
  leaf_unfold FactorizationAlgebra.MountedToomFlatSignedSweepBits signedSweepWrite
  change ((⟨g.phase,{s.board with bank:=_}⟩ : FlatSignedSweepLocal u),([] : List Bool)) =
    (⟨g.phase,{s.board with bank:=_}⟩,[])
  apply congrArg (fun w => ((⟨g.phase,{s.board with bank:=w}⟩ : FlatSignedSweepLocal u),([] : List Bool)))
  funext j
  exact (toomArithmeticHeadBank bank j _ _ _ _ _ _).symm

open Lean Elab Tactic in
local elab "leaf_unfold_egress" : tactic => do
  let names := [`toomAmbientContinue, `toomFullAmbientLocalTick, `toomRootReturnControllerLocalTick,
    `toomBackendInstall, `toomBackendBoard]
  let root := Name.num `_private.FactorizationAlgebra.MountedToomAmbientRootEntry 0 ++
    `PrimeFieldTapeLedger.ReducedAddTape
  evalTactic (← `(tactic| unfold toomFullAmbientTick))
  for n in names do
    evalTactic (← `(tactic| try unfold $(mkIdent (root ++ n)):ident))
    evalTactic (← `(tactic| try simp only [toomAmbientRootRead,toomAmbientStage]))

private theorem arithmeticSeekMove_eq {k : Nat} (s : ToomBaseSixParentBoard k) :
    flatFullReadbackFirstMove s={s with bank:=(fun j =>
      reciprocalHighHeadApply (arithmeticSeekMoves s.layout j) (s.bank j))} := by
  unfold flatFullReadbackFirstMove
  dsimp only
  congr 1
  funext j
  unfold arithmeticSeekMoves
  by_cases A : j=flatSignedSweepAccumulator s.layout
  · simp only [A,ite_true]; rfl
  · simp only [ite_eq_right A]
    by_cases Q : j=flatFullReadbackScratch s.layout
    · simp only [Q,ite_true]; rfl
    · simp only [ite_eq_right Q]; rfl

local syntax "loan_origin " ident : term
macro_rules
  | `(loan_origin $n:ident) =>
    let name := (Lean.Name.num `_private.FactorizationAlgebra.MountedToomFlatActiveReclaimBits 0) ++
      `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `($(Lean.mkIdent name):ident)

private theorem activeLoanReady_eq {k : Nat} (s : FlatActiveLoanSweep k) :
    (loan_origin activeLoanAllReady) s=loanHeadAllReady s.phases := by
  leaf_unfold FactorizationAlgebra.MountedToomFlatActiveReclaimBits activeLoanAllReady
  unfold loanHeadAllReady
  have E (p : FlatLoanPhase) : (loan_origin activeLoanPhaseReady) p=loanHeadReady p := by cases p <;> rfl
  simp only [E]

private theorem arithmeticLoanWave_eq {k : Nat} (second : Bool) (s : FlatActiveLoanSweep k) :
    let a := s.board.layout
    let bank := s.board.bank
    let rd := fun j i => (bank j i).current
    let step (i : Fin (toomRoleLoanCount k)) := toomLoanHeadPlan second (rd (a (.inr i)) false) (s.phases i)
    (loan_origin activeLoanWave) (if second then flatLoanBitSecond else flatLoanBitFirst) s=
      ⟨fun i => (step i).1,{s.board with bank:=(fun j =>
        reciprocalHighHeadApply ((loanHeadWavePlan second a rd s.phases).move j) (bank j))}⟩ := by
  intro a bank rd step
  leaf_unfold FactorizationAlgebra.MountedToomFlatActiveReclaimBits activeLoanWave
  have E (p : FlatLoanPhase) (w : BaseBitPair) :
      (if second then flatLoanBitSecond else flatLoanBitFirst) p w=
        let g := toomLoanHeadPlan second (w false).current p
        (g.1,reciprocalHighHeadApply g.2 w) := by
    cases second
    · exact (toomLoanHeadPlan_eq false p w).symm
    · exact (toomLoanHeadPlan_eq true p w).symm
  simp only [E,loanHeadWavePlan]
  congr 2
  funext j
  cases P : a.symm j with
  | inl i => rfl
  | inr i =>
    have J : a (.inr i)=j := by rw [← P,a.apply_symm_apply]
    change reciprocalHighHeadApply (step i).2 (bank (a (.inr i)))=
      reciprocalHighHeadApply (step i).2 (bank j)
    exact congrArg (reciprocalHighHeadApply (step i).2) (congrArg bank J)

set_option maxHeartbeats 1300000 in
set_option linter.unusedSimpArgs false in
/-- Pointwise literal equality for all backend controls. Inactive
unary continuation is handled by the shared probe table below. -/
theorem toomArithmeticHeadTick_eq {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (a : ToomRoleLayout k) (bank : Lane → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (d : Unit → ContinuationBitTape)
    (p : ToomAmbientBackendControl k) :
    toomArithmeticHeadTick hk H b ⟨.egress p,a,bank,z,d⟩ p=
      toomFullAmbientTick hk H b ⟨.egress p,a,bank,z,d⟩ := by
  cases p <;> try rfl
  case entered p => cases p <;> rfl
  case choose c =>
    leaf_unfold_egress
    by_cases C : c.val<toomPointCount k*toomPointCount k
    all_goals
      simp only [toomArithmeticHeadTick,toomArithmeticHeadPlan,C,dite_eq_left,dite_eq_right,
        toomArithmeticHeadInstall,flatPortRootBackendTick,flatFullReadbackTick,flatSignedSweepTick]
      rfl
  case seek =>
    leaf_unfold_egress
    by_cases C : (bank (b.wire (flatSignedSweepAccumulator a)) false).current=true
    all_goals
      simp only [flatPortRootBackendTick,flatFullReadbackTick,C,ite_true,ite_false,arithmeticSeekMove_eq,
        toomArithmeticHeadTick,toomArithmeticHeadPlan,toomArithmeticHeadInstall]
      rfl
  case eraseFirst p =>
    leaf_unfold_egress
    by_cases C : loanHeadAllReady p=true
    · simp only [flatPortRootBackendTick,flatActiveReclaimTick,activeLoanReady_eq,C,ite_true,
        toomArithmeticHeadTick,toomArithmeticHeadPlan,toomArithmeticHeadInstall]
      rfl
    · have W := arithmeticLoanWave_eq false ⟨p,⟨a,fun i => bank (b.wire i),z,d⟩⟩
      simp only [Bool.false_eq_true,ite_false] at W
      simp only [flatPortRootBackendTick,flatActiveReclaimTick,activeLoanReady_eq,C,Bool.false_eq_true,ite_false,
        toomArithmeticHeadTick,toomArithmeticHeadPlan,toomArithmeticHeadInstall,W]
      rfl
  case eraseSecond p =>
    leaf_unfold_egress
    have W := arithmeticLoanWave_eq true ⟨p,⟨a,fun i => bank (b.wire i),z,d⟩⟩
    simp only [ite_true] at W
    simp only [flatPortRootBackendTick,flatActiveReclaimTick,toomArithmeticHeadTick,toomArithmeticHeadPlan,
      toomArithmeticHeadInstall,W]
    rfl
  case signed u p =>
    cases p <;> try rfl
    all_goals
      leaf_unfold_egress
      simp only [flatPortRootBackendTick,flatFullReadbackTick,flatSignedSweepTick]
      leaf_unfold FactorizationAlgebra.MountedToomFlatSignedSweepBits signedSweepLocalReady
      simp only [Bool.false_eq_true,ite_false,arithmeticSignedLocal]
      rfl
  case normalize p =>
    cases p <;> try rfl
    all_goals
      leaf_unfold_egress
      simp only [flatPortRootBackendTick,toomHeadNormalizeTick_eq]
      rfl

private def nonleafDepthPhase {k : Nat} {Lane : Type}
    (t : ToomAmbientRootState k Lane × List Bool) : ToomAmbientRootState k Lane × List Bool :=
  match t.1.phase with
  | .baseDepth q => ({t.1 with phase:=.egress (.probe q)},t.2)
  | _ => t

private def toomNonleafDepthHeadTick {k : Nat} {Lane : Type}
    (s : ToomAmbientRootState k Lane) (p : ContinuationBitPhase Unit) : ToomAmbientRootState k Lane × List Bool :=
  nonleafDepthPhase (toomBaseReturnHeadTick s p)

/-- The original egress uses the same single depth head as a base
return. A true marker takes exactly the same pop-admission path;
blank is the actual root terminal. Neither gate scans the frame. -/
theorem toomNonleafDepthHeadTick_eq {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (a : ToomRoleLayout k) (bank : Lane → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (d : Unit → ContinuationBitTape)
    (p : ContinuationBitPhase Unit) :
    toomNonleafDepthHeadTick ⟨.egress (.probe p),a,bank,z,d⟩ p=
      toomFullAmbientTick hk H b ⟨.egress (.probe p),a,bank,z,d⟩ := by
  have E := congrArg nonleafDepthPhase (toomBaseReturnHeadTick_eq hk H b a bank z d p)
  cases p <;> (try cases ‹Unit›) <;> exact E

/-- One actual front-end step in the same bit-action vocabulary as
the mounted leaf and nonleaf backend. All addresses are placed roles. -/
structure ToomFrontHeadPlan (k : Nat) where
  phase : ToomAmbientRootPhase k
  move : ToomGlobalRole k → ReciprocalHighHeadAction := fun _ => .stay

private def frontBoolMove (go : Bool) (m : ReciprocalHighHeadAction) : ReciprocalHighHeadAction :=
  if go then m else .stay

private def frontCutoffActions {k : Nat} (a : ToomRoleLayout k) (m : Option ContinuationBitMove)
    (j : ToomGlobalRole k) : ReciprocalHighHeadAction :=
  match m with
  | none => .stay
  | some d => if j=flatCutoffSource a then .keep d else .stay

private def frontLeftActions {k : Nat} (a : ToomRoleLayout k) (p : FlatRawLeftPlan k)
    (j : ToomGlobalRole k) : ReciprocalHighHeadAction :=
  if j=flatCutoffSource a then frontBoolMove p.advanceSource (.keep .right)
  else if j=flatRawLimbRole a then frontBoolMove p.writeLimb (.append false)
  else if j=flatRawExtentRole a then frontBoolMove p.writeExtent (.append false)
  else .stay

private def frontTailAction : FlatRawTailMove → ReciprocalHighHeadAction
  | .keep => .stay
  | .left => .keep .left
  | .right => .keep .right
  | .writeZero => .append false

private def frontTailActions {k : Nat} (sel : Fin 4 ↪ ToomGlobalRole k) (p : FlatRawTailPlan)
    (j : ToomGlobalRole k) : ReciprocalHighHeadAction :=
  if j=sel 0 then frontTailAction (p.moves 0)
  else if j=sel 1 then frontTailAction (p.moves 1)
  else if j=sel 2 then frontTailAction (p.moves 2)
  else if j=sel 3 then frontTailAction (p.moves 3)
  else .stay

-- Reuse the pinned arity-only burst mask rather than replicate its
-- padding/rate arithmetic. It takes the write card and target, not a tape.
local syntax "fan_front_original " ident : term
macro_rules
  | `(fan_front_original $n:ident) =>
    let name := (Lean.Name.num `_private.FactorizationAlgebra.MountedToomFlatRawFanBits 0) ++
      `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `($(Lean.mkIdent name):ident)

private def frontFanBurstActions {k : Nat} (a : ToomRoleLayout k) (p : FlatFanBitPlan k)
    (j : ToomGlobalRole k) : ReciprocalHighHeadAction :=
  if j=flatRawLimbRole a then frontBoolMove p.masterRight (.keep .right)
  else match flatFanRoleDecode (a.symm j) with
    | none => .stay
    | some t => frontBoolMove ((fan_front_original flatFanBitWrite) p t) (.append false)

private def frontFanActive {k : Nat} (a : ToomRoleLayout k) (j : ToomGlobalRole k) : Bool :=
  if j=flatRawLimbRole a then true else (flatFanRoleDecode (a.symm j)).isSome

private def frontFanCommitActions {k : Nat} (a : ToomRoleLayout k) (rd : ToomGlobalRole k → Bool → Bool)
    (j : ToomGlobalRole k) : ReciprocalHighHeadAction :=
  frontBoolMove (frontFanActive a j && !(rd (flatFanRole a .accumulator) false && rd j false)) (.keep .right)

private def frontOperandActions {k : Nat} (sel : Fin 3 ↪ ToomGlobalRole k) (p : FlatOperandBitPlan)
    (j : ToomGlobalRole k) : ReciprocalHighHeadAction :=
  if j=sel 0 then correctionOffsetAction (p.moves 0)
  else if j=sel 1 then correctionOffsetAction (p.moves 1)
  else if j=sel 2 then correctionOffsetAction (p.moves 2)
  else .stay

/-- Raw width is carried by emitted ruler cells, not by the control.
Fan writes use the original fixed-arity mask and the real accumulator
anchor; operand ingress copies only the first mounted window. -/
def toomFrontHeadPlan {k : Nat} (hk : 0<k) (a : ToomRoleLayout k)
    (rd : ToomGlobalRole k → Bool → Bool) : ToomAmbientRootPhase k → Option (ToomFrontHeadPlan k)
  | .enter => some {phase:=.cutoff (.scan ⟨0,by omega⟩)}
  | .cutoff (.issued true) | .child (.cutoff _ (.issued true)) => some {phase:=.base}
  | .cutoff (.issued false) | .child (.cutoff _ (.issued false)) => some {phase:=.left (.left ⟨0,hk⟩)}
  | .cutoff p =>
    let g := flatCutoffBitControl true (rd (flatCutoffSource a) false) p
    some ⟨.cutoff g.1,frontCutoffActions a g.2⟩
  | .left .right => some {phase:=.tail .right}
  | .left p =>
    let g := flatRawLeftControl (rd (flatCutoffSource a) false) p
    some ⟨.left g.phase,frontLeftActions a g⟩
  | .tail .fan => some {phase:=.fan}
  | .tail p =>
    let sel := flatRawWidthSelect a
    let g := flatRawTailControl true p (fun i => rd (sel i) false)
    some ⟨.tail g.phase,frontTailActions sel g⟩
  | .fan => some {phase:=.fanRun .run .scan}
  | .fanRun .layer _ => some {phase:=.operand .limb}
  | .fanRun .rawReady p => some {phase:=.fanRun .layer p}
  | .fanRun .run .ready => some {phase:=.fanRun .rawReady .ready}
  | .fanRun .run .back =>
    some ⟨.fanRun .probe .back,fun j => frontBoolMove (frontFanActive a j) (.keep .left)⟩
  | .fanRun .probe _ =>
    let p : ToomFanPhase (toomRawBurst k) := if rd (flatFanRole a .accumulator) false then .back else .ready
    some ⟨.fanRun .run p,frontFanCommitActions a rd⟩
  | .fanRun .run p =>
    let g := flatFanBitControl p (rd (flatRawLimbRole a) false)
    some ⟨.fanRun .run g.phase,frontFanBurstActions a g⟩
  | .operand .site => some {phase:=.leftSites ⟨0,hk⟩ (.site 0) .site}
  | .operand p =>
    let sel := flatOperandRole a
    let g := flatOperandBitControl p (fun i => rd (sel i) false) (rd (sel 0) true)
    some ⟨.operand g.phase,frontOperandActions sel g⟩
  | _ => none

private def frontHeadInstall {k : Nat} (s : ToomRootEntryLocal k) (g : ToomFrontHeadPlan k) : ToomRootEntryLocal k :=
  {s with phase:=g.phase,bank:=fun j => reciprocalHighHeadApply (g.move j) (s.bank j)}

private def toomFrontHeadLocalTick {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k) : ToomRootEntryLocal k × List Bool :=
  match toomFrontHeadPlan hk s.layout (fun i j => (s.bank i j).current) s.phase with
  | none => toomRootEntryLocalTick hk s
  | some g => (frontHeadInstall s g,[])

private theorem frontLeftApply_eq {k : Nat} (a : ToomRoleLayout k) (bank : ToomGlobalRole k → BaseBitPair)
    (p : FlatRawLeftPlan k) (j : ToomGlobalRole k) :
    reciprocalHighHeadApply (frontLeftActions a p j) (bank j)=
    (if j=flatCutoffSource a then (if p.advanceSource then wordBitKeep (bank j) .right else bank j)
     else if j=flatRawLimbRole a then (if p.writeLimb then wordBitMove (bank j) (wordBitCode false) .right else bank j)
     else if j=flatRawExtentRole a then (if p.writeExtent then wordBitMove (bank j) (wordBitCode false) .right else bank j)
     else bank j) := by
  unfold frontLeftActions
  split
  · cases p.advanceSource <;> rfl
  · split
    · cases p.writeLimb <;> rfl
    · split
      · cases p.writeExtent <;> rfl
      · rfl

private theorem frontFanApply_eq {k : Nat} (a : ToomRoleLayout k) (bank : ToomGlobalRole k → BaseBitPair)
    (p : FlatFanBitPlan k) (j : ToomGlobalRole k) :
    reciprocalHighHeadApply (frontFanBurstActions a p j) (bank j)=(fan_front_original fanBitBank) a bank p j := by
  unfold frontFanBurstActions
  leaf_unfold FactorizationAlgebra.MountedToomFlatRawFanBits fanBitBank
  split
  · leaf_unfold FactorizationAlgebra.MountedToomFlatRawFanBits fanBitAdvance
    cases p.masterRight <;> rfl
  · cases O : flatFanRoleDecode (a.symm j)
    · rfl
    · rename_i t
      leaf_unfold FactorizationAlgebra.MountedToomFlatRawFanBits fanBitZero
      cases B : (fan_front_original flatFanBitWrite) p t <;>
        simp only [B,frontBoolMove,Bool.false_eq_true,ite_true,ite_false] <;> rfl

private theorem frontFanCommit_eq {k : Nat} (v : FlatFanBitState k) :
    let rd := fun i j => (v.bank i j).current
    let anchor := rd (flatFanRole v.layout .accumulator) false
    (fun j => reciprocalHighHeadApply (frontFanCommitActions v.layout rd j) (v.bank j))=
      (fun j => if frontFanActive v.layout j && !(anchor && rd j false)
        then wordBitKeep (v.bank j) .right else v.bank j) := by
  intro rd anchor
  funext j
  unfold frontFanCommitActions
  cases (frontFanActive v.layout j && !(anchor && rd j false)) <;> rfl

local syntax "front_origin " ident ident : term
macro_rules
  | `(front_origin $m:ident $n:ident) =>
    let name := (Lean.Name.num (`_private ++ m.getId) 0) ++ `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `($(Lean.mkIdent name):ident)

private theorem frontTailAction_eq (m : FlatRawTailMove) (w : BaseBitPair) :
    reciprocalHighHeadApply (frontTailAction m) w=
      (front_origin FactorizationAlgebra.MountedToomFlatRawTailBits rawTailMove) m w := by
  cases m <;> rfl

private theorem frontOperandAction_eq (m : FlatOperandBitMove) (w : BaseBitPair) :
    reciprocalHighHeadApply (correctionOffsetAction m) w=
      (front_origin FactorizationAlgebra.MountedToomFlatOperandIngressBits operandMove) m w := by
  cases m <;> rfl

private theorem frontOperandBank_eq {k : Nat} (s : FlatOperandBitState k) (p : FlatOperandBitPlan)
    (j : ToomGlobalRole k) :
    reciprocalHighHeadApply (frontOperandActions (flatOperandRole s.layout) p j) (s.bank j)=
      (front_origin FactorizationAlgebra.MountedToomFlatOperandIngressBits operandBank) s p j := by
  unfold frontOperandActions
  leaf_unfold FactorizationAlgebra.MountedToomFlatOperandIngressBits operandBank
  by_cases A : j=flatOperandRole s.layout 0
  · simp only [ite_eq_left A,frontOperandAction_eq]
  · simp only [ite_eq_right A]
    by_cases B : j=flatOperandRole s.layout 1
    · simp only [ite_eq_left B,frontOperandAction_eq]
    · simp only [ite_eq_right B]
      by_cases C : j=flatOperandRole s.layout 2
      · simp only [ite_eq_left C,frontOperandAction_eq]
      · simp only [ite_eq_right C]; rfl

set_option maxHeartbeats 1800000 in
set_option linter.unusedSimpArgs false in
/-- Each typed front plan agrees with the literal original physical
phase. Other stages are not modelled by a second front controller. -/
theorem toomFrontHeadLocalTick_eq {k : Nat} (hk : 0<k) (s : ToomRootEntryLocal k) :
    toomFrontHeadLocalTick hk s=toomRootEntryLocalTick hk s := by
  rcases s with ⟨p,a,bank,z,d⟩
  cases p <;> try rfl
  case child p =>
    cases p <;> try rfl
    case cutoff l p =>
      cases p <;> try rfl
      case issued v => cases v <;> rfl
  case cutoff p =>
    cases p
    case issued v => cases v <;> rfl
    all_goals
      simp only [toomFrontHeadLocalTick,toomFrontHeadPlan,frontHeadInstall,toomRootEntryLocalTick,toomRootEntryCutoff,
        flatCutoffBitTick]
      leaf_unfold FactorizationAlgebra.MountedToomFlatCutoffBits cutoffBitApply
      leaf_unfold FactorizationAlgebra.MountedToomFlatCutoffBits cutoffBitPlanAt
      dsimp only
      congr 2
    all_goals
      funext j
      leaf_unfold FactorizationAlgebra.MountedToomFlatCutoffBits cutoffBitBank
      unfold frontCutoffActions
      split <;> rename_i E
      · rw [E]
        rfl
      · rw [E]
        by_cases J : j=flatCutoffSource a <;> simp only [J,ite_true,ite_false] <;> rfl
  case left p =>
    cases p <;> try rfl
    simp only [toomFrontHeadLocalTick,toomFrontHeadPlan,frontHeadInstall,toomRootEntryLocalTick,toomRootEntryLeft,
        flatRawLeftBitTick]
    leaf_unfold FactorizationAlgebra.MountedToomFlatRawLeftBits rawLeftApply
    leaf_unfold FactorizationAlgebra.MountedToomFlatRawLeftBits rawLeftPlanAt
    leaf_unfold FactorizationAlgebra.MountedToomFlatRawLeftBits rawLeftBank
    leaf_unfold FactorizationAlgebra.MountedToomFlatRawLeftBits rawLeftPreserveDigit
    leaf_unfold FactorizationAlgebra.MountedToomFlatRawLeftBits rawLeftWriteZero
    dsimp only
    congr 2
    exact funext (frontLeftApply_eq a bank _)
  case tail p =>
    cases p <;> try rfl
    all_goals
      simp only [toomFrontHeadLocalTick,toomFrontHeadPlan,frontHeadInstall,toomRootEntryLocalTick,toomRootEntryTail,
        flatRawTailBitTick]
      leaf_unfold FactorizationAlgebra.MountedToomFlatRawTailBits rawTailApply
      leaf_unfold FactorizationAlgebra.MountedToomFlatRawTailBits rawTailPlanAt
      leaf_unfold FactorizationAlgebra.MountedToomFlatRawTailBits rawTailRead
      leaf_unfold FactorizationAlgebra.MountedToomFlatRawTailBits rawTailBank
      dsimp only
      congr 2
      funext j
      unfold frontTailActions
      by_cases A : j=flatRawWidthSelect a 0
      · simp only [ite_eq_left A,frontTailAction_eq]
      · simp only [ite_eq_right A]
        by_cases B : j=flatRawWidthSelect a 1
        · simp only [ite_eq_left B,frontTailAction_eq]
        · simp only [ite_eq_right B]
          by_cases C : j=flatRawWidthSelect a 2
          · simp only [ite_eq_left C,frontTailAction_eq]
          · simp only [ite_eq_right C]
            by_cases D : j=flatRawWidthSelect a 3
            · simp only [ite_eq_left D,frontTailAction_eq]
            · simp only [ite_eq_right D]; rfl
  case fanRun stage p =>
    cases stage <;> try rfl
    case run =>
      cases p <;> try rfl
      all_goals
        simp only [toomFrontHeadLocalTick,toomFrontHeadPlan,frontHeadInstall,toomRootEntryLocalTick,toomRootEntryFanRun,
          flatFanIngressBitTick,flatFanBitTick]
        try leaf_unfold FactorizationAlgebra.MountedToomFlatRawFanBits fanBitApply
        try leaf_unfold FactorizationAlgebra.MountedToomFlatRawFanBits fanBitPlanAt
        try leaf_unfold FactorizationAlgebra.MountedToomFlatFanIngressBits fanIngressProbe
        dsimp only
        congr 2
        first
        | exact funext (frontFanApply_eq a bank _)
        | funext j
          leaf_unfold FactorizationAlgebra.MountedToomFlatFanIngressBits fanIngressActive
          cases O : frontFanActive a j <;> simp only [frontFanActive] at O <;> simp only [O,Bool.false_eq_true,ite_true,ite_false, frontBoolMove,frontFanActive] <;> rfl
    case probe =>
      simp only [toomFrontHeadLocalTick,toomFrontHeadPlan,frontHeadInstall,toomRootEntryLocalTick,toomRootEntryFanRun,
        flatFanIngressBitTick]
      leaf_unfold FactorizationAlgebra.MountedToomFlatFanIngressBits fanIngressCommit
      leaf_unfold FactorizationAlgebra.MountedToomFlatFanIngressBits fanAnchorOccupied
      leaf_unfold FactorizationAlgebra.MountedToomFlatFanIngressBits fanIngressActive
      dsimp only
      congr 2
      exact frontFanCommit_eq ⟨p,a,bank,z,d⟩
  case operand p =>
    cases p <;> try rfl
    all_goals
      simp only [toomFrontHeadLocalTick,toomFrontHeadPlan,frontHeadInstall,toomRootEntryLocalTick,toomRootEntryOperand,
        flatOperandBitTick]
      leaf_unfold FactorizationAlgebra.MountedToomFlatOperandIngressBits operandApply
      leaf_unfold FactorizationAlgebra.MountedToomFlatOperandIngressBits operandPlanAt
      leaf_unfold FactorizationAlgebra.MountedToomFlatOperandIngressBits operandRead
      leaf_unfold FactorizationAlgebra.MountedToomFlatOperandIngressBits operandDigit
      dsimp only
      congr 2
      funext j
      exact frontOperandBank_eq ⟨_,a,bank,z,d⟩ _ j

private theorem frontHeadPlanStage {k : Nat} (hk : 0<k) (a : ToomRoleLayout k)
    (rd : ToomGlobalRole k → Bool → Bool) (p : ToomAmbientRootPhase k) (g : ToomFrontHeadPlan k)
    (E : toomFrontHeadPlan hk a rd p=some g) : toomAmbientStage p=.front := by
  cases p <;> try rfl
  case child p =>
    cases p <;> simp [toomFrontHeadPlan] at E
    case cutoff a p => cases p <;> first | rfl | simp at E
  all_goals simp [toomFrontHeadPlan] at E

private def toomFrontHeadTick {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k) (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) : ToomAmbientRootState k Lane × List Bool :=
  match toomFrontHeadPlan hk s.layout (fun i j => (s.bank (b.wire i) j).current) s.phase with
  | none => toomFullAmbientTick hk H b s
  | some g =>
    (⟨g.phase,s.layout,fun j => match b.role j with
      | some i => reciprocalHighHeadApply (g.move i) (s.bank (b.wire i)) | none => s.bank j,s.stack,s.depth⟩,[])

theorem toomFrontHeadTick_eq {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) :
    toomFrontHeadTick hk H b s=toomFullAmbientTick hk H b s := by
  let u := toomAmbientRootRead b s
  cases P : toomFrontHeadPlan hk u.layout (fun i j => (u.bank i j).current) u.phase with
  | none =>
    change toomFrontHeadPlan hk s.layout (fun i j => (s.bank (b.wire i) j).current) s.phase=none at P
    simp only [toomFrontHeadTick,P]
  | some g =>
    have G := frontHeadPlanStage hk u.layout (fun i j => (u.bank i j).current) u.phase g P
    have V := toomFrontHeadLocalTick_eq hk u
    unfold toomFrontHeadLocalTick at V
    rw [P] at V
    have P' : toomFrontHeadPlan hk s.layout (fun i j => (s.bank (b.wire i) j).current) s.phase=some g := P
    simp only [toomFrontHeadTick,P']
    unfold toomFullAmbientTick
    leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientContinue
    leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick
    change (_,[]) = (_, _)
    rw [show toomAmbientStage (toomAmbientRootRead b s).phase=.front from G]
    rw [← V]
    rfl

private def operandSiteHeadPlan {k : Nat} {j : Fin k} (a : ToomRoleLayout k)
    (rd : ToomGlobalRole k → Bool → Bool) (board : FlatOperandBitPhase) :
    FlatLaterSitesPhase j → FlatLaterSitesPhase j × (ToomGlobalRole k → ReciprocalHighHeadAction)
  | .site m =>
    if h : m.val<toomPointCount k then
      let i : Fin (toomPointCount k) := ⟨m.val,h⟩
      match board with
      | .site => (.pass i (.scan (fixedCarryZero (flatLaterOperandRate j i))),fun _ => .stay)
      | _ => (.site m,fun _ => .stay)
    else (.site m,fun _ => .stay)
  | .pass i .ready => (.site ⟨i.val+1,by omega⟩,fun _ => .stay)
  | .pass i p =>
    let r := flatOperandSignedRoles a i
    let g := placedSignedHeadPlan r rd p
    (.pass i g.phase,placedSignedHeadMoves r g.moves)

/-- All original left/right signed sites use the same three-pair
actions as nonleaf interpolation. The chosen point is placed by the
original layout/view, with the original scratch and delay heads. -/
def toomOperandSiteHeadTick {k : Nat} {j : Fin k} (s : FlatLaterSites k j) : FlatLaterSites k j × List Bool :=
  let v := s.board
  let g := operandSiteHeadPlan v.layout (fun i j => (v.bank i j).current) v.phase s.phase
  (⟨g.1,{v with bank:=fun i => reciprocalHighHeadApply (g.2 i) (v.bank i)}⟩,[])

private theorem operandSignedPortApply_eq {k : Nat} {j : Fin k} {i : Fin (toomPointCount k)}
    (s : FlatLaterOperandIssue k j i) :
    let b := s.board
    let r := flatOperandSignedRoles b.layout i
    let g := placedSignedHeadPlan r (fun x lane => (b.bank x lane).current) s.phase
    flatLaterOperandCoreTick s=({s with phase:=g.phase,board:={b with
      bank:=fun x => reciprocalHighHeadApply (placedSignedHeadMoves r g.moves x) (b.bank x)}},[]) := by
  intro b r g
  unfold flatLaterOperandCoreTick
  rw [baseLeafActionSigned]
  leaf_unfold FactorizationAlgebra.MountedToomFlatLaterSignedBits laterWrite
  change (({s with phase:=g.phase,board:={b with bank:=_}},[]) :
    FlatLaterOperandIssue k j i × List Bool)=(⟨s.active,g.phase,{b with bank:=_}⟩,[])
  apply congrArg (fun w => ((⟨s.active,g.phase,{b with bank:=w}⟩ : FlatLaterOperandIssue k j i),([] : List Bool)))
  funext x
  exact (toomArithmeticHeadBank b.bank x _ _ _ _ _ _).symm

set_option linter.unusedSimpArgs false in
theorem toomOperandSiteHeadTick_eq {k : Nat} {j : Fin k} (s : FlatLaterSites k j) :
    toomOperandSiteHeadTick s=flatLaterSitesTick s := by
  rcases s with ⟨p,⟨q,a,b,z,d⟩⟩
  cases p with
  | site m =>
    by_cases M : m.val<toomPointCount k
    · cases q <;> simp only [toomOperandSiteHeadTick,operandSiteHeadPlan,flatLaterSitesTick,
        M,dite_eq_left,flatLaterOperandIssueTick,flatLaterSitesEmbed,Bool.false_eq_true,ite_true,ite_false] <;> rfl
    · simp only [toomOperandSiteHeadTick,operandSiteHeadPlan,flatLaterSitesTick,M,dite_eq_right]
      rfl
  | pass i p =>
    cases p <;> try rfl
    all_goals
      simp only [flatLaterSitesTick,flatLaterOperandPassTick]
      leaf_unfold FactorizationAlgebra.MountedToomFlatLaterSignedBits laterBitReady
      simp only [Bool.false_eq_true,ite_false,operandSignedPortApply_eq,flatLaterSitesEmbed]
      rfl

private def toomOperandWindowHeadTick {k : Nat} (s : FlatOperandBitState k) : FlatOperandBitState k × List Bool :=
  let sel := flatOperandRole s.layout
  let g := flatOperandBitControl s.phase (fun i => (s.bank (sel i) false).current) (s.bank (sel 0) true).current
  ({s with phase:=g.phase,bank:=fun j => reciprocalHighHeadApply (frontOperandActions sel g j) (s.bank j)},[])

theorem toomOperandWindowHeadTick_eq {k : Nat} (s : FlatOperandBitState k) :
    toomOperandWindowHeadTick s=flatOperandBitTick s := by
  unfold toomOperandWindowHeadTick flatOperandBitTick
  leaf_unfold FactorizationAlgebra.MountedToomFlatOperandIngressBits operandApply
  leaf_unfold FactorizationAlgebra.MountedToomFlatOperandIngressBits operandPlanAt
  leaf_unfold FactorizationAlgebra.MountedToomFlatOperandIngressBits operandRead
  leaf_unfold FactorizationAlgebra.MountedToomFlatOperandIngressBits operandDigit
  dsimp only
  congr 2
  funext j
  exact frontOperandBank_eq s _ j

private def toomRightWindowHeadTick {k : Nat} (s : FlatOperandBitState k) : FlatOperandBitState k × List Bool :=
  let t := toomOperandWindowHeadTick {s with layout:=flatRightViewLayout s.layout}
  ({t.1 with layout:=s.layout},t.2)

private theorem toomRightWindowHeadTick_eq {k : Nat} (s : FlatOperandBitState k) :
    toomRightWindowHeadTick s=flatRightCopyTick s := by
  unfold toomRightWindowHeadTick
  rw [toomOperandWindowHeadTick_eq]
  rfl

private def toomRightSitesHeadTick {k : Nat} {j : Fin k} (s : FlatLaterSites k j) : FlatLaterSites k j × List Bool :=
  let t := toomOperandSiteHeadTick {s with board:={s.board with layout:=flatRightViewLayout s.board.layout}}
  ({t.1 with board:={t.1.board with layout:=s.board.layout}},t.2)

private theorem toomRightSitesHeadTick_eq {k : Nat} {j : Fin k} (s : FlatLaterSites k j) :
    toomRightSitesHeadTick s=flatRightSitesTick s := by
  unfold toomRightSitesHeadTick
  rw [toomOperandSiteHeadTick_eq]
  rfl

private def bilateralWindowDone : FlatOperandBitPhase → Bool
  | .site => true
  | _ => false

/-- The original limb cleanup keeps an erase-left probe as a distinct
paid transition. It shares the two occupied-bit wipe actions used by
the nonleaf backend, without absorbing the following retag. -/
private def toomOperandEraseHeadPlan (occ : Bool) :
    FlatLimbErasePhase → FlatLimbErasePhase × ReciprocalHighHeadAction
  | .gather => if occ then (.gather,(correctionWipeHeadPlan occ .gather).2) else (.eraseLeft,.stay)
  | .eraseLeft => (.probe,(correctionWipeHeadPlan occ .rewindStart).2)
  | .probe => (if occ then .eraseLeft else .cleared,wipeProbeHeadAction occ false)
  | .cleared => (.limb,.stay)
  | .limb => (.limb,.stay)

private def toomOperandPairHeadApply {k : Nat} (j : ToomGlobalRole k) (m : ReciprocalHighHeadAction)
    (bank : ToomGlobalRole k → BaseBitPair) : ToomGlobalRole k → BaseBitPair :=
  match m with
  | .stay => bank
  | _ => fun i => if i=j then reciprocalHighHeadApply m (bank j) else bank i

def toomOperandEraseHeadTick {k : Nat} (s : FlatLimbEraseBitState k) : FlatLimbEraseBitState k × List Bool :=
  let j := flatOperandRole s.layout 2
  let g := toomOperandEraseHeadPlan (s.bank j false).current s.phase
  ({s with phase:=g.1,bank:=toomOperandPairHeadApply j g.2 s.bank},[])

theorem toomOperandEraseHeadTick_eq {k : Nat} (s : FlatLimbEraseBitState k) :
    toomOperandEraseHeadTick s=flatLimbEraseBitTick s := by
  rcases s with ⟨p,a,b,z,d⟩
  unfold flatLimbEraseBitTick
  leaf_unfold FactorizationAlgebra.MountedToomFlatNextLimbBits eraseScratch
  leaf_unfold FactorizationAlgebra.MountedToomFlatNextLimbBits eraseScratchRole
  leaf_unfold FactorizationAlgebra.MountedToomFlatNextLimbBits eraseUpdate
  cases p <;> cases O : (b (flatOperandRole a 2) false).current <;>
    simp only [toomOperandEraseHeadTick,toomOperandEraseHeadPlan,correctionWipeHeadPlan,
      wipeProbeHeadAction,toomOperandPairHeadApply,O,ite_true,ite_false,Bool.false_eq_true] <;> rfl

/-- Left and right source restoration share the same two physical
probe rows; an occupied false digit is retained, and only blank
backs out into the ready gate. -/
private def toomOperandRestoreAction (probe occ : Bool) : ReciprocalHighHeadAction :=
  if probe then (if occ then .stay else .keep .right)
  else (correctionWipeHeadPlan occ .rewindStart).2

def toomOperandLeftExitHeadTick {k : Nat} (j : Fin k) (s : FlatLeftExitBits k) : FlatLeftExitBits k × List Bool :=
  let b := s.board
  let x := flatOperandRole b.layout 0
  let occ := (b.bank x false).current
  let move := fun m => {b with bank:=toomOperandPairHeadApply x m b.bank}
  match s.phase with
  | .erase .limb => flatLeftExitTick j s
  | .erase p =>
    let t := (toomOperandEraseHeadTick ⟨p,b.layout,b.bank,b.stack,b.depth⟩).1
    (⟨.erase t.phase,⟨b.phase,t.layout,t.bank,t.stack,t.depth⟩⟩,[])
  | .restore => (⟨.probe,move (toomOperandRestoreAction false occ)⟩,[])
  | .probe => (⟨if occ then .restore else .leftReady,move (toomOperandRestoreAction true occ)⟩,[])
  | _ => flatLeftExitTick j s

theorem toomOperandLeftExitHeadTick_eq {k : Nat} (j : Fin k) (s : FlatLeftExitBits k) :
    toomOperandLeftExitHeadTick j s=flatLeftExitTick j s := by
  rcases s with ⟨p,⟨q,a,b,z,d⟩⟩
  cases p <;> try rfl
  case erase p =>
    cases p <;> simp only [toomOperandLeftExitHeadTick,toomOperandEraseHeadTick_eq] <;> rfl
  case probe =>
    unfold toomOperandLeftExitHeadTick flatLeftExitTick
    leaf_unfold FactorizationAlgebra.MountedToomFlatLeftExitBits leftRestoreWrite
    cases O : (b (flatOperandRole a 0) false).current <;>
      simp only [toomOperandRestoreAction,toomOperandPairHeadApply,O,Bool.false_eq_true,
        ite_true,ite_false]; rfl

def toomOperandRightExitHeadTick {k : Nat} (j : Fin k) (s : FlatRightRestoreBits k) :
    FlatRightRestoreBits k × List Bool :=
  let b := s.board
  let x := flatRightOperandRole b.layout 0
  let occ := (b.bank x false).current
  let move := fun m => {b with bank:=toomOperandPairHeadApply x m b.bank}
  match s.phase with
  | .restore => (⟨.probe,move (toomOperandRestoreAction false occ)⟩,[])
  | .probe => (⟨if occ then .restore else .ready,move (toomOperandRestoreAction true occ)⟩,[])
  | _ => flatRightRestoreTick j s

theorem toomOperandRightExitHeadTick_eq {k : Nat} (j : Fin k) (s : FlatRightRestoreBits k) :
    toomOperandRightExitHeadTick j s=flatRightRestoreTick j s := by
  rcases s with ⟨p,⟨q,a,b,z,d⟩⟩
  cases p <;> try rfl
  case probe =>
    unfold toomOperandRightExitHeadTick flatRightRestoreTick
    leaf_unfold FactorizationAlgebra.MountedToomFlatRightSecondBits rsRestoreWrite
    cases O : (b (flatRightOperandRole a 0) false).current <;>
      simp only [toomOperandRestoreAction,toomOperandPairHeadApply,O,Bool.false_eq_true,
        ite_true,ite_false]; rfl

private def operandEraseDone : FlatLimbErasePhase → Bool
  | .limb => true
  | _ => false

private def toomBilateralHeadKernel {k : Nat} {hk : 0<k} (H : 1<k) :
    FlatNodeOperandsBits k hk → FlatNodeOperandsBits k hk × List Bool
  | c@(.left (.run (.sites j t))) =>
    if flatNodeLeftDone (.sites j t) then flatNodeOperandsTick H c
    else let v := toomOperandSiteHeadTick t; (.left (.run (.sites j v.1)),v.2)
  | c@(.right (.run (.sites j t))) =>
    if flatNodeRightDone (.sites j t) then flatNodeOperandsTick H c
    else let v := toomRightSitesHeadTick t; (.right (.run (.sites j v.1)),v.2)
  | c@(.first t) =>
    if flatNodeRightDone (.sites ⟨0,hk⟩ t) then flatNodeOperandsTick H c
    else let v := toomRightSitesHeadTick t; (.first v.1,v.2)
  | c@(.left (.run (.window j t))) =>
    if bilateralWindowDone t.phase then flatNodeOperandsTick H c
    else let v := toomOperandWindowHeadTick t; (.left (.run (.window j v.1)),v.2)
  | c@(.right (.run (.window j t))) =>
    if bilateralWindowDone t.phase then flatNodeOperandsTick H c
    else let v := toomRightWindowHeadTick t; (.right (.run (.window j v.1)),v.2)
  | c@(.copy t) =>
    if bilateralWindowDone t.phase then flatNodeOperandsTick H c
    else let v := toomRightWindowHeadTick t; (.copy v.1,v.2)
  | .left (.finish j t) =>
    match t.phase with
    | .rightCopy => flatNodeOperandsTick H (.left (.finish j t))
    | _ => let v := toomOperandLeftExitHeadTick j t; (.left (.finish j v.1),v.2)
  | c@(.left (.run (.erase j t))) =>
    if operandEraseDone t.phase then flatNodeOperandsTick H c
    else let v := toomOperandEraseHeadTick t; (.left (.run (.erase j v.1)),v.2)
  | c@(.right (.run (.erase j t))) =>
    if operandEraseDone t.phase then flatNodeOperandsTick H c
    else let v := toomOperandEraseHeadTick t; (.right (.run (.erase j v.1)),v.2)
  | c@(.right (.lastErase j p t)) =>
    if operandEraseDone t.phase then flatNodeOperandsTick H c
    else let v := toomOperandEraseHeadTick t; (.right (.lastErase j p v.1),v.2)
  | .right (.restore j t) =>
    let v := toomOperandRightExitHeadTick j t; (.right (.restore j v.1),v.2)
  | c => flatNodeOperandsTick H c

set_option maxHeartbeats 1300000 in
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
theorem toomBilateralHeadKernel_eq {k : Nat} {hk : 0<k} (H : 1<k) (c : FlatNodeOperandsBits k hk) :
    toomBilateralHeadKernel H c=flatNodeOperandsTick H c := by
  cases c with
  | left v =>
    cases v with
    | finish j t =>
      rcases t with ⟨p,b⟩
      cases p <;> simp only [toomBilateralHeadKernel,toomOperandLeftExitHeadTick_eq] <;> rfl
    | run v =>
      cases v <;> try rfl
      case erase j t =>
        rcases t with ⟨p,a,b,z,d⟩
        cases p <;> simp only [toomBilateralHeadKernel,operandEraseDone,toomOperandEraseHeadTick_eq,
          Bool.false_eq_true,ite_true,ite_false] <;> rfl
      case sites j t =>
        by_cases D : flatNodeLeftDone (.sites j t)=true
        · simp only [toomBilateralHeadKernel,D,ite_true]
        · simp only [toomBilateralHeadKernel,D,ite_false,toomOperandSiteHeadTick_eq,flatNodeOperandsTick]
          leaf_unfold FactorizationAlgebra.MountedToomFlatOperandLoopBits nodeBothLeftDone
          simp only [flatNodeLeftTick,D,Bool.false_eq_true,ite_false,flatNextLeftLimbTick]
      case window j t =>
        rcases t with ⟨p,a,b,z,d⟩
        cases p <;> try rfl
        all_goals simp only [toomBilateralHeadKernel,bilateralWindowDone,Bool.false_eq_true,ite_false,
          toomOperandWindowHeadTick_eq]; try rfl
  | right v =>
    cases v <;> try rfl
    case lastErase j p t =>
      rcases t with ⟨q,a,b,z,d⟩
      cases q <;> simp only [toomBilateralHeadKernel,operandEraseDone,toomOperandEraseHeadTick_eq,
        Bool.false_eq_true,ite_true,ite_false] <;> rfl
    case restore j t => simp only [toomBilateralHeadKernel,toomOperandRightExitHeadTick_eq]; rfl
    case run v =>
      cases v <;> try rfl
      case erase j t =>
        rcases t with ⟨p,a,b,z,d⟩
        cases p <;> simp only [toomBilateralHeadKernel,operandEraseDone,toomOperandEraseHeadTick_eq,
          Bool.false_eq_true,ite_true,ite_false] <;> rfl
      case sites j t =>
        by_cases D : flatNodeRightDone (.sites j t)=true <;>
          simp only [toomBilateralHeadKernel,D,ite_true,ite_false,toomRightSitesHeadTick_eq,
            flatNodeOperandsTick,flatNodeRightTick,flatNextRightLimbTick,Bool.false_eq_true]
      case window j t =>
        rcases t with ⟨p,a,b,z,d⟩
        cases p <;> try rfl
        all_goals simp only [toomBilateralHeadKernel,bilateralWindowDone,Bool.false_eq_true,ite_false,
          toomRightWindowHeadTick_eq]; try rfl; try rfl
  | copy t =>
    rcases t with ⟨p,a,b,z,d⟩
    cases p <;> try rfl
    all_goals simp only [toomBilateralHeadKernel,bilateralWindowDone,Bool.false_eq_true,ite_false,
      toomRightWindowHeadTick_eq]; try rfl
  | first t =>
    by_cases D : flatNodeRightDone (.sites ⟨0,hk⟩ t)=true
    · simp only [toomBilateralHeadKernel,D,ite_true]
    · simp only [toomBilateralHeadKernel,D,ite_false,toomRightSitesHeadTick_eq,flatNodeOperandsTick]
      leaf_unfold FactorizationAlgebra.MountedToomFlatOperandLoopBits nodeBothSitesDone
      simp only [D,Bool.false_eq_true,ite_false]

private def toomPostWindowHeadTick {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) : ToomAmbientRootState k Lane × List Bool :=
  let u := toomAmbientRootRead b s
  match s.phase with
  | .leftSites j p q =>
    if toomAmbientStage s.phase=.front then
      let t := toomOperandSiteHeadTick (j:=j) ⟨p,⟨q,u.layout,u.bank,u.stack,u.depth⟩⟩
      ((front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientRootWrite) b s (toomRootEntrySites t.1),t.2)
    else toomFrontHeadTick hk H b s
  | .bilateral _ p =>
    if toomAmbientStage s.phase=.bilateral then
      let t := toomBilateralHeadKernel H ((front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandJoin) u p)
      let v := (front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomRootOperandSplit) t.1
      ((front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientRootWrite) b s v,t.2)
    else toomFrontHeadTick hk H b s
  | _ => toomFrontHeadTick hk H b s

/-- The arithmetic/copy substitutions follow the exact measured
front/bilateral clock. In particular right-ready still enters the
old chooser controller rather than taking an extra idle tick. -/
theorem toomPostWindowHeadTick_eq {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) :
    toomPostWindowHeadTick hk H b s=toomFullAmbientTick hk H b s := by
  rcases s with ⟨p,a,bk,z,d⟩
  cases p
  case leftSites j p q =>
    by_cases G : toomAmbientStage (.leftSites j p q)=.front
    · simp only [toomPostWindowHeadTick,G,ite_true,toomOperandSiteHeadTick_eq]
      unfold toomFullAmbientTick
      leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientContinue
      leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick
      rw [show toomAmbientStage (toomAmbientRootRead b ⟨.leftSites j p q,a,bk,z,d⟩).phase=.front from G]
      rfl
    · simp only [toomPostWindowHeadTick,G,ite_false,toomFrontHeadTick_eq]
  case bilateral hk' p =>
    by_cases G : toomAmbientStage (.bilateral hk' p)=.bilateral
    · simp only [toomPostWindowHeadTick,G,ite_true,toomBilateralHeadKernel_eq]
      unfold toomFullAmbientTick
      leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientContinue
      leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick
      rw [show toomAmbientStage (toomAmbientRootRead b ⟨.bilateral hk' p,a,bk,z,d⟩).phase=.bilateral from G]
      rfl
    · simp only [toomPostWindowHeadTick,G,ite_false,toomFrontHeadTick_eq]

  all_goals simp only [toomPostWindowHeadTick,toomFrontHeadTick_eq]

/-- The scheduled admission, tagged save and occupied-width scan are
part of the genuine first- and later-child path. Issued cutoff and
terminal interpolation are not scheduler steps. -/
def toomAmbientChildScheduleActive {k : Nat} : FlatResumeControl k → Bool
  | .choose _ _ | .gates _ _ _ | .saving _ _ _ => true
  | .cutoff _ (.issued _) | .readback _ .interpolate => false
  | .cutoff _ _ | .readback _ _ => true
  | _ => false

private theorem toomAmbientChildSplitInstall {k : Nat} (r : FlatResumeRails k)
    (p : FlatResumeControl k) :
    (front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomRootChildSplit) (flatResumeInstall r p)=
      ⟨.child p,frameResumeLayout p,r.ordinary,r.frame,r.depth⟩ := by
  cases p <;> rfl

theorem toomAmbientChildScheduleHeadTick_eq {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (a : ToomRoleLayout k) (bank : Lane → BaseBitPair)
    (z : ToomContinuationLane k → ContinuationBitTape) (d : Unit → ContinuationBitTape)
    (p : FlatResumeControl k) (On : toomAmbientChildScheduleActive p=true) :
    toomAmbientChildScheduleHeadTick b ⟨.child p,a,bank,z,d⟩ p=
      toomFullAmbientTick hk H b ⟨.child p,a,bank,z,d⟩ := by
  let s : ToomRootEntryLocal k := ⟨.child p,a,(fun i => bank (b.wire i)),z,d⟩
  let r : FlatResumeRails k := ⟨s.bank,z,d⟩
  let g := flatResumePlan (flatResumeRead r) p
  have E : (front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick) hk H s =
      (front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomRootChildLocalTick) hk s := by
    cases p <;> try rfl
    case cutoff a p => cases p <;> first | rfl | contradiction
    case readback a p => cases p <;> first | rfl | contradiction
  have G : flatResumePortTick (flatResumeInstall r p)=(flatResumeInstall (flatResumeApply r g) g.next,[]) := by
    simp only [flatResumePortTick,flatResumeViewInstall,g]
  unfold toomFullAmbientTick
  leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientContinue
  change _=((front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientRootWrite)
      b ⟨.child p,a,bank,z,d⟩ ((front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick) hk H s).1,
    ((front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick) hk H s).2)
  rw [E]
  change _=((front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientRootWrite)
      b ⟨.child p,a,bank,z,d⟩
      ((front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomRootChildSplit)
        (flatResumePortTick (flatResumeInstall r p)).1),
    (flatResumePortTick (flatResumeInstall r p)).2)
  rw [G,toomAmbientChildSplitInstall]
  rfl

/-- Exact instruction effect on the enclosing ordinary pairs and on
every physical frame/depth bit. The outside lane is unchanged; the
selected and carrier lanes execute the same single dictionary row.
No cursor or stack history participates in the instruction selector. -/
theorem toomAmbientChildScheduleHeadActions {k : Nat} {Lane : Type} (b : ToomAmbientWires k Lane)
    (s : ToomAmbientRootState k Lane) (p : FlatResumeControl k) :
    let r := toomAmbientFrameHeadRails b s
    let g := flatResumePlan (flatResumeRead r) p
    let t := (toomAmbientChildScheduleHeadTick b s p).1
    t.phase=.child g.next ∧ t.layout=frameResumeLayout g.next ∧
      (∀ j v, t.bank (b.wire j) v=flatResumeApplyLane r g (.inl (j,v))) ∧
      (∀ j, b.role j=none → t.bank j=s.bank j) ∧
      (∀ j, t.stack j=flatResumeApplyLane r g (.inr (.inl j))) ∧
      (∀ j, t.depth j=flatResumeApplyLane r g (.inr (.inr j))) := by
  intro r g t
  refine ⟨rfl,rfl,?_,?_,fun _ => rfl,fun _ => rfl⟩
  · intro j v
    change (match b.role (b.wire j) with
      | some i => (flatResumeApply r g).ordinary i
      | none => s.bank (b.wire j)) v=_
    rw [b.selected j]
    rfl
  · intro j N
    change (match b.role j with
      | some i => (flatResumeApply r g).ordinary i
      | none => s.bank j)=_
    rw [N]

/-- At the actual base-run phase the mounted common multiplier
selects the same six literal roles, at the same clock, including
when a nonleaf has saved its live parent frame. The existing
ready depth-probe gate remains original. The next unary return
and the frame-pop/decoded-resume slice now share finite port plans. -/
def toomFullAmbientLeafHeadTick {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) : ToomAmbientRootState k Lane × List Bool :=
  match s.phase with
  | .baseRun (.wipe .ready _) => toomFullAmbientTick hk H b s
  | .baseRun p =>
    let v := toomBaseLeafHeadTick ⟨p,s.layout,fun i => s.bank (b.wire i),s.stack,s.depth⟩
    (toomLeafHeadWrite b s v.1,v.2)
  | .baseDepth p => toomBaseReturnHeadTick s p
  | .basePop p => toomAmbientPopHeadTick b s p
  | .child (.readTag p) => toomAmbientChildScheduleHeadTick b s (.readTag p)
  | .child (.attach i a) => toomAmbientChildScheduleHeadTick b s (.attach i a)
  | .egress (.probe p) => toomNonleafDepthHeadTick s p
  | .egress p => toomArithmeticHeadTick hk H b s p
  | .child (.readback _ .interpolate) => toomArithmeticHeadTick hk H b s (.entered .interpolate)
  | .child p =>
    if toomAmbientChildScheduleActive p then toomAmbientChildScheduleHeadTick b s p
    else toomPostWindowHeadTick hk H b s
  | _ => toomPostWindowHeadTick hk H b s

theorem toomFullAmbientLeafHeadTick_eq {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) :
    toomFullAmbientLeafHeadTick hk H b s=toomFullAmbientTick hk H b s := by
  rcases s with ⟨p,a,bank,z,d⟩
  cases p <;> try rfl
  case egress p =>
    cases p <;> try exact toomArithmeticHeadTick_eq hk H b a bank z d _
    case probe p => exact toomNonleafDepthHeadTick_eq hk H b a bank z d p
    case eraseSecond ps =>
      change toomArithmeticHeadTick hk H b ⟨.egress (.eraseSecond ps),a,bank,z,d⟩ (.eraseSecond ps)=_
      exact toomArithmeticHeadTick_eq hk H b a bank z d (.eraseSecond ps)
    case signedReady => exact toomArithmeticHeadTick_eq hk H b a bank z d .signedReady
    case numeral => exact toomArithmeticHeadTick_eq hk H b a bank z d .numeral
    case empty => exact toomArithmeticHeadTick_eq hk H b a bank z d .empty
    case reclaim => exact toomArithmeticHeadTick_eq hk H b a bank z d .reclaim
    case returned => exact toomArithmeticHeadTick_eq hk H b a bank z d .returned
  case baseDepth p => exact toomBaseReturnHeadTick_eq hk H b a bank z d p
  case basePop p => exact toomAmbientPopHeadTick_eq hk H b a bank z d p
  case child p =>
    cases p <;> try rfl
    case readTag p => exact toomAmbientRestoredTagHeadTick_eq hk H b a bank z d _ (Or.inl ⟨p,rfl⟩)
    case cutoff a p =>
      cases p with
      | issued v =>
        simp only [toomFullAmbientLeafHeadTick,toomAmbientChildScheduleActive,Bool.false_eq_true,ite_false,
          toomPostWindowHeadTick_eq]
      | _ => exact toomAmbientChildScheduleHeadTick_eq hk H b _ bank z d _ rfl
    case readback a p =>
      cases p <;> rfl
    all_goals exact toomAmbientChildScheduleHeadTick_eq hk H b _ bank z d _ rfl
  case baseRun p =>
    cases p <;> try (simp only [toomFullAmbientLeafHeadTick,toomBaseLeafHeadTick_eq];rfl)
    case wipe p lanes =>
      cases p with
      | ready => rfl
      | wipe => simp only [toomFullAmbientLeafHeadTick,toomBaseLeafHeadTick_eq]; rfl

  all_goals simp only [toomFullAmbientLeafHeadTick,toomPostWindowHeadTick_eq]

/-- The genuine right-ready exit enters the common child chooser
after exactly three original stationary ticks. This transfers all
original bank, stack and depth cursors, without inspecting them. -/
theorem toomBilateralHeadStationaryEntry {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    (b : ToomAmbientWires k Lane) (s : ToomAmbientRootState k Lane) (j : Fin k) (q : FlatOperandBitPhase)
    (V : s.phase=.bilateral hk (.rightRestore j .ready q)) :
    execute (toomFullAmbientLeafHeadTick hk H b) 3 s=
      ({s with phase:=.child (.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) s.layout)},[]) := by
  rcases s with ⟨phase,a,bank,z,d⟩
  cases V
  rw [funext (toomFullAmbientLeafHeadTick_eq hk H b)]
  let v : ToomAmbientRootPhase k := .child (.choose (flatRoutedChildCount (flatOperandFirstPoint hk)) a)
  have Keep (p q : ToomAmbientRootPhase k)
      (E : (front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick) hk H
        ⟨p,a,(fun i => bank (b.wire i)),z,d⟩=(⟨q,a,(fun i => bank (b.wire i)),z,d⟩,[])) :
      toomFullAmbientTick hk H b ⟨p,a,bank,z,d⟩=(⟨q,a,bank,z,d⟩,[]) := by
    unfold toomFullAmbientTick
    leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientContinue
    change ((front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomAmbientRootWrite)
      b ⟨p,a,bank,z,d⟩ ((front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick)
        hk H ⟨p,a,fun i => bank (b.wire i),z,d⟩).1,
      ((front_origin FactorizationAlgebra.MountedToomAmbientRootEntry toomFullAmbientLocalTick)
        hk H ⟨p,a,fun i => bank (b.wire i),z,d⟩).2)=_
    rw [E]
    change ((⟨q,a,(fun j => match b.role j with
      | some i => bank (b.wire i)
      | none => bank j),z,d⟩ : ToomAmbientRootState k Lane),[]) = _
    rw [toomBaseAmbientBankReadWrite]
  have A := Keep (.bilateral hk (.rightRestore j .ready q)) (.childGate .rightReady) rfl
  have B := Keep (.childGate .rightReady) (.childGate .childrenChoose) rfl
  have C := Keep (.childGate .childrenChoose) v rfl
  simp only [execute.eq_2,execute.eq_1,A,B,C,List.nil_append]
  rfl

/-- The measured original front receipt transfers to the common
head controller without padding the first arrival. -/
theorem toomFrontHeadPhysical {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {s out : ToomAmbientRootState k Lane} {cap : Nat}
    (Run : ChargedSegment (toomAmbientRootTick hk b) s out [] cap) :
    ChargedSegment (toomFullAmbientLeafHeadTick hk H b) s out [] cap := by
  have P := toomFullAmbientFrontPhysical hk H Run
  rw [← funext (toomFullAmbientLeafHeadTick_eq hk H b)] at P
  exact P

/-- The measured bilateral pair preparation reaches its real
right-ready point bank on the common head kernel. The charge is
the original first-arrival bound, not an idle trace past it. -/
theorem toomBilateralHeadPhysical {B : Type} {k : Nat} {Lane : Type} {hk : 0<k} {H : 1<k}
    {b : ToomAmbientWires k Lane} {before out : ToomAmbientRootState k Lane} {x y : List Bool} {w : Nat}
    {t : FlatOperandBitState k} {hold : ToomLeftHold B k} {z : ToomRoleStack k} {marks : List Unit}
    (P : ToomAmbientBilateralReadyFor hk H b before out x y w t hold z marks) :
    ChargedSegment (toomFullAmbientLeafHeadTick hk H b) before out [] (toomAmbientBilateralBudget k w x.length y.length) := by
  have E := P.fullPhysical
  rw [← funext (toomFullAmbientLeafHeadTick_eq hk H b)] at E
  exact E

-- Access only already checked, proof-side first-arrival lemmas.
-- The runtime plans above do not use these execution certificates.
local syntax "frame_origin " ident : term
macro_rules
  | `(frame_origin $n:ident) =>
    let name := (Lean.Name.num `_private.FactorizationAlgebra.MountedToomAmbientRootEntry 0) ++
      `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `($(Lean.mkIdent name):ident)

/-- Start on the literal post-leaf rails at the depth probe. The
actual head-port controller restores one saved frame and reaches
its parent's next chooser. The extra charged gate moves the popped
header to the existing tag decoder, without touching any tape. -/
theorem mountedToomAmbientLeafFrameResume {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {s : ToomAmbientRootState k Lane} {a : ToomRoleLayout k}
    {i : Fin (toomPointCount k)} {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {marks : List Unit}
    {done : ToomBaseSixState k} {raw : Fin 3 → WordHead} {d : Unit → ContinuationBitTape}
    {scan : ToomBaseSixPopFrame k} {parent : ToomBaseSixParentBoard k}
    (P : ToomBaseSixSavedParentReceipt a i p z marks done raw d scan parent)
    (I : toomAmbientRootRead b s=⟨.baseDepth .probe,done.layout,done.bank,done.stack,done.depth⟩) :
    ∃ out, ChargedSegment (toomFullAmbientLeafHeadTick hk H b) s out [] (toomBaseSixParentPhysicalBudget a i p+1) ∧
      ToomAmbientBaseChooser b out (nextStackSite i) parent ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=s.bank j) := by
  have Depth := (frame_origin rootDepthPopLift) hk done.layout done.bank done.stack done.depth d P.depthRun
  have G : (frame_origin rootPopDone) scan=true := by
    leaf_unfold FactorizationAlgebra.MountedToomAmbientRootEntry rootPopDone
    rw [P.tag]
  have F := (frame_origin rootFramePopLift) hk done.layout d P.scanRun G
  have E := (frame_origin rootBaseResumeLift) hk d scan (nextStackSite i) parent P.resume
  obtain ⟨n,C,R⟩ := (Depth.join F).join E
  let t : ToomRootEntryLocal k := ⟨.child (.choose (nextStackSite i) parent.layout),parent.layout,parent.bank,parent.stack,parent.depth⟩
  have S : execute ((frame_origin rootBaseReturnLocalTick) hk) n (toomAmbientRootRead b s)=(t,[]) := by
    rw [I]
    exact R
  have End : (frame_origin rootReturnExtra) t=false := rfl
  have Run : ChargedSegment ((frame_origin toomRootReturnControllerLocalTick) hk) (toomAmbientRootRead b s) t []
      (toomBaseSixParentPhysicalBudget a i p+1) := by
    have B := P.physicalBound
    exact ⟨n,by omega,(frame_origin rootReturnBaseExecute) hk n _ _ S End⟩
  obtain ⟨out,Phys,Exact,Other⟩ := (frame_origin toomAmbientContinueTransport)
    ((frame_origin toomRootReturnControllerLocalTick) hk) b Run
  have Q : ToomAmbientBaseChooser b out (nextStackSite i) parent :=
    ⟨congrArg (fun u : ToomRootEntryLocal k => u.phase) Exact,
      congrArg (fun u : ToomRootEntryLocal k => (⟨u.layout,u.bank,u.stack,u.depth⟩ : ToomBaseSixParentBoard k)) Exact⟩
  have F := toomFullAmbientReturnPhysical hk H Q Phys
  rw [← funext (toomFullAmbientLeafHeadTick_eq hk H b)] at F
  exact ⟨out,F,Q,Other⟩

local syntax "backend_origin " ident : term
macro_rules
  | `(backend_origin $n:ident) =>
    let name := (Lean.Name.num `_private.FactorizationAlgebra.MountedToomFlatPortRootReturn 0) ++
      `PrimeFieldTapeLedger.ReducedAddTape ++ n.getId
    `($(Lean.mkIdent name):ident)

/-- Keep the original charged arithmetic backend on the same board,
from the first signed chooser through mounted quotient readback.
Reclaim is admitted, not executed. The numerator admission stays
the original physical gate; both arithmetic passes use head plans. -/
theorem mountedToomHeadNormalizeRun {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {s : ToomAmbientRootState k Lane}
    {start first : ToomBaseSixParentBoard k} {norm : FlatMountedNormalizeState k} {c₁ c₂ : Nat}
    (Read : ChargedSegment flatFullReadbackTick (.interpolate (.choose 0 start)) (.first first) [] c₁)
    (Norm : ChargedSegment flatMountedNormalizeTick ⟨.seek,first⟩ norm [] c₂) (N : norm.phase=.ready)
    (I : toomAmbientRootRead b s=⟨.egress (.choose 0),start.layout,start.bank,start.stack,start.depth⟩) :
    ∃ out, ChargedSegment (toomFullAmbientLeafHeadTick hk H b) s out [] (c₁+c₂+2) ∧
      out.phase=.egress .reclaim ∧
      (⟨out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ : ToomBaseSixParentBoard k)=norm.board ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=s.bank j) := by
  have S := (backend_origin rootBackendSweepRun) Read
  have R := (backend_origin rootBackendNormalizeRun) Norm N
  obtain ⟨n,C,E⟩ := S.join R
  let t : ToomRootEntryLocal k := ⟨.egress .reclaim,norm.board.layout,norm.board.bank,norm.board.stack,norm.board.depth⟩
  have V := (frame_origin toomBackendSplitExecute) hk n _ _ E rfl
  have Run : ChargedSegment ((frame_origin toomRootReturnControllerLocalTick) hk) (toomAmbientRootRead b s) t []
      (c₁+c₂+2) := ⟨n,by omega,by rw [I]; exact V⟩
  obtain ⟨out,Phys,Exact,Other⟩ := (frame_origin toomAmbientContinueTransport)
    ((frame_origin toomRootReturnControllerLocalTick) hk) b Run
  have Phase : out.phase=.egress .reclaim := congrArg (fun u : ToomRootEntryLocal k => u.phase) Exact
  have Fence : (frame_origin toomFullReturnFence) out.phase=false := by rw [Phase]; rfl
  have F := (frame_origin toomFullAmbientReturnTo) hk H Fence Phys
  rw [← funext (toomFullAmbientLeafHeadTick_eq hk H b)] at F
  exact ⟨out,F,Phase,
    congrArg (fun u : ToomRootEntryLocal k => (⟨u.layout,u.bank,u.stack,u.depth⟩ : ToomBaseSixParentBoard k)) Exact,Other⟩

/-- The measured physical loan reclaim ends at the original depth
probe, on the same board. Exactly one gate follows the published
two-wave erase receipt. -/
theorem mountedToomHeadReclaimRun {k : Nat} {Lane : Type} (hk : 0<k) (H : 1<k)
    {b : ToomAmbientWires k Lane} {s : ToomAmbientRootState k Lane}
    {start done : ToomBaseSixParentBoard k} {cap : Nat}
    (Run : ChargedSegment flatActiveReclaimTick (.normalizeReady start) (.returned done) [] cap)
    (I : toomAmbientRootRead b s=⟨.egress .reclaim,start.layout,start.bank,start.stack,start.depth⟩) :
    ∃ out, ChargedSegment (toomFullAmbientLeafHeadTick hk H b) s out [] (cap+1) ∧
      out.phase=.egress (.probe .probe) ∧
      (⟨out.layout,(toomAmbientRootRead b out).bank,out.stack,out.depth⟩ : ToomBaseSixParentBoard k)=done ∧
      (∀ j, (∀ i, j≠b.wire i) → out.bank j=s.bank j) := by
  obtain ⟨n,C,E⟩ := (backend_origin rootBackendReclaimRun) Run
  let t : ToomRootEntryLocal k := ⟨.egress (.probe .probe),done.layout,done.bank,done.stack,done.depth⟩
  have V := (frame_origin toomBackendSplitExecute) hk n _ _ E rfl
  have R : ChargedSegment ((frame_origin toomRootReturnControllerLocalTick) hk) (toomAmbientRootRead b s) t []
      (cap+1) := ⟨n,C,by rw [I]; exact V⟩
  obtain ⟨out,Phys,Exact,Other⟩ := (frame_origin toomAmbientContinueTransport)
    ((frame_origin toomRootReturnControllerLocalTick) hk) b R
  have Phase : out.phase=.egress (.probe .probe) := congrArg (fun u : ToomRootEntryLocal k => u.phase) Exact
  have Fence : (frame_origin toomFullReturnFence) out.phase=false := by rw [Phase]; rfl
  have F := (frame_origin toomFullAmbientReturnTo) hk H Fence Phys
  rw [← funext (toomFullAmbientLeafHeadTick_eq hk H b)] at F
  exact ⟨out,F,Phase,
    congrArg (fun u : ToomRootEntryLocal k => (⟨u.layout,u.bank,u.stack,u.depth⟩ : ToomBaseSixParentBoard k)) Exact,Other⟩

private theorem toomNonleafHeadProbeStep {k : Nat} {Lane : Type}
    (hk : 0<k) (H : 1<k) (b : ToomAmbientWires k Lane)
    (a : ToomRoleLayout k) (bank : Lane → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
    (s : ContinuationBitState Unit Unit) (G : s.phase=.probe ∨ s.phase=.inspect) :
    let t := (continuationBitTick toomDepthBitCodec (fun _ => true) s).1
    toomFullAmbientLeafHeadTick hk H b ⟨.egress (.probe s.phase),a,bank,z,s.tracks⟩=
      (⟨.egress (.probe t.phase),a,bank,z,t.tracks⟩,[]) := by
  intro t
  rw [toomFullAmbientLeafHeadTick_eq]
  rcases s with ⟨p,d⟩
  rcases G with (rfl|rfl)
  all_goals
    change ((⟨.egress (.probe t.phase),a,(fun j => match b.role j with
      | some i => bank (b.wire i) | none => bank j),z,t.tracks⟩ : ToomAmbientRootState k Lane),[]) = _
    rw [toomBaseAmbientBankReadWrite]

/-- Lift the exact two physical unary ticks at a normalized nonleaf
exit. Both terminal-none and live-marker results are preserved,
with no assumptions about later frame layout or stack payload. -/
theorem toomNonleafHeadProbeRun {k : Nat} {Lane : Type}
    (hk : 0<k) (H : 1<k) (b : ToomAmbientWires k Lane)
    (a : ToomRoleLayout k) (bank : Lane → BaseBitPair) (z : ToomContinuationLane k → ContinuationBitTape)
    {d d' : Unit → ContinuationBitTape} {p : ContinuationBitPhase Unit}
    (R : execute (continuationBitTick toomDepthBitCodec (fun _ => true)) 2 ⟨.probe,d⟩=(⟨p,d'⟩,[])) :
    execute (toomFullAmbientLeafHeadTick hk H b) 2 ⟨.egress (.probe .probe),a,bank,z,d⟩=
      (⟨.egress (.probe p),a,bank,z,d'⟩,[]) := by
  let t := (continuationBitTick toomDepthBitCodec (fun _ => true) ⟨.probe,d⟩).1
  let u := (continuationBitTick toomDepthBitCodec (fun _ => true) t).1
  have U : u=⟨p,d'⟩ := congrArg Prod.fst R
  have A := toomNonleafHeadProbeStep hk H b a bank z ⟨.probe,d⟩ (Or.inl rfl)
  have B := toomNonleafHeadProbeStep hk H b a bank z t (Or.inr rfl)
  change toomFullAmbientLeafHeadTick hk H b ⟨.egress (.probe .probe),a,bank,z,d⟩=
    (⟨.egress (.probe t.phase),a,bank,z,t.tracks⟩,[]) at A
  change toomFullAmbientLeafHeadTick hk H b ⟨.egress (.probe t.phase),a,bank,z,t.tracks⟩=
    (⟨.egress (.probe u.phase),a,bank,z,u.tracks⟩,[]) at B
  rw [U] at B
  simp only [execute.eq_2,A,B,execute.eq_1,List.nil_append]

/-- Both genuine multiplications use the same head-local leaf
slice, including their recursive leaves. Nonmultiplication
steps go through the checked shell, without a second evaluator. -/
def reciprocalBatchToomLeafHeadTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ReciprocalBatchToomCorrectionState k Lane) :
    ReciprocalBatchToomCorrectionState k Lane × List Bool :=
  match s with
  | .products (.first (.product u)) =>
    if batchToomFirstDone w.products.first.ambient a₁ u then
      (.products (.first (.high ⟨.choose,reciprocalBatchToomFirstHighStart u⟩)),[])
    else
      let v := toomFullAmbientLeafHeadTick hk H w.products.first.ambient u
      (.products (.first (.product v.1)),v.2)
  | .products (.trial (.product u)) =>
    if batchToomFirstDone w.products.trial.ambient a₂ u then
      (.correction (.loop (.rewindCount .rewindStart (reciprocalBatchToomCorrectionStart u))),[])
    else
      let v := toomFullAmbientLeafHeadTick hk H w.products.trial.ambient u
      (.products (.trial (.product v.1)),v.2)
  | _ => reciprocalBatchToomShellHeadTick hk H w s

theorem reciprocalBatchToomLeafHeadTick_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (s : ReciprocalBatchToomCorrectionState k Lane) :
    reciprocalBatchToomLeafHeadTick hk H w s=reciprocalBatchToomCorrectionTick hk H w s := by
  cases s with
  | correction u =>
    simpa only [reciprocalBatchToomLeafHeadTick] using (reciprocalBatchToomShellHeadTick_eq hk H w (.correction u))
  | products s =>
    cases s with
    | first s =>
      cases s with
      | high _ => exact reciprocalBatchToomShellHeadTick_eq hk H w _
      | product u =>
        cases D : batchToomFirstDone w.products.first.ambient a₁ u <;>
          simp only [reciprocalBatchToomLeafHeadTick,toomFullAmbientLeafHeadTick_eq,reciprocalBatchToomCorrectionTick,
            batchToomCorrectionDone,reciprocalBatchToomProductsTick,reciprocalBatchToomFirstTick,D,
            Bool.false_eq_true,ite_true,ite_false]
    | trial s =>
      cases s with
      | prepare u =>
        simpa only [reciprocalBatchToomLeafHeadTick] using
          (reciprocalBatchToomShellHeadTick_eq hk H w (.products (.trial (.prepare u))))
      | product u =>
        cases D : batchToomFirstDone w.products.trial.ambient a₂ u <;>
          simp only [reciprocalBatchToomLeafHeadTick,toomFullAmbientLeafHeadTick_eq,reciprocalBatchToomCorrectionTick,
            batchToomCorrectionDone,batchToomCorrectionEnter,reciprocalBatchToomProductsTick,reciprocalBatchToomTrialTick,D,
            Bool.false_eq_true,ite_true,ite_false]

theorem reciprocalBatchToomLeafHeadExecute_eq {k : Nat} {Lane : Type} [DecidableEq Lane]
    (hk : 0<k) (H : 1<k) {b : Fin 3 ↪ Lane} {count : Lane} {a₁ a₂ : ToomRoleLayout k}
    (w : ReciprocalBatchToomCorrectionWires b count a₁ a₂) (n : Nat) (s : ReciprocalBatchToomCorrectionState k Lane) :
    execute (reciprocalBatchToomLeafHeadTick hk H w) n s=
      execute (reciprocalBatchToomCorrectionTick hk H w) n s := by
  rw [funext (reciprocalBatchToomLeafHeadTick_eq hk H w)]

end PrimeFieldTapeLedger.ReducedAddTape
