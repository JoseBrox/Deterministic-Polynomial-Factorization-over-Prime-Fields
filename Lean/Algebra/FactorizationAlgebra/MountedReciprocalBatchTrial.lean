import FactorizationAlgebra.MountedReciprocalBatchHighPass
import FactorizationAlgebra.MountedToomFlatBaseSixBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Only the compact quotient is shared between the high pass and
the second product. All other multiplier ports were parked already. -/
structure ReciprocalBatchTrialWiring {Lane : Type} (b : Fin 3 ↪ Lane) (count : Lane) where
  wire : Fin 6 ↪ Lane
  quotient : wire 0=b 2
  countApart : ∀ i, b i≠count
  newPorts : ∀ i : Fin 5, (∀ j, wire i.succ≠b j) ∧ wire i.succ≠count

inductive ReciprocalBatchTrialState (k : Nat) (Lane : Type) where
  | highDone (board : ReciprocalHighPassBoard k Lane)
  | rewind (phase : FlatBaseWipeLanePhase) (board : ReciprocalHighSlotBoard k Lane)
  | multiply (board : WiredSchoolbookState k Lane)

private def batchTrialRewindRead {k : Nat} {Lane : Type} (q : Lane)
    (s : FlatBaseWipeLanePhase × ReciprocalHighSlotBoard k Lane) : FlatBaseWipeLane :=
  ⟨s.1,s.2.bank q⟩

private def batchTrialRewindTick {k : Nat} {Lane : Type} [DecidableEq Lane] (q : Lane)
    (s : FlatBaseWipeLanePhase × ReciprocalHighSlotBoard k Lane) :
    (FlatBaseWipeLanePhase × ReciprocalHighSlotBoard k Lane) × List Bool :=
  let v := flatBaseWipeLaneTick (batchTrialRewindRead q s)
  ((v.1.phase,{s.2 with bank:=fun j => if j=q then v.1.pair else s.2.bank j}),v.2)

private def batchTrialRewindDone (p : FlatBaseWipeLanePhase) : Bool :=
  match p with | .ready => true | _ => false

/-- Two stationary gates surround one real rewind on the compact
pair. The other five multiplier pairs are reused at their parked
positions. The second product is the existing six-pair kernel. -/
def reciprocalBatchTrialTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 6 ↪ Lane) : ReciprocalBatchTrialState k Lane → ReciprocalBatchTrialState k Lane × List Bool
  | .highDone s =>
    match s.phase with
    | .done => (.rewind .rewindStart s.board,[])
    | _ => (.highDone s,[])
  | .rewind p s =>
    if batchTrialRewindDone p then
      (.multiply ⟨.seed .left,s.bank,s.stack,s.depth⟩,[])
    else
      let v := batchTrialRewindTick (wire 0) (p,s)
      (.rewind v.1.1 v.1.2,v.2)
  | .multiply s =>
    let v := wiredSchoolbookTick wire s
    (.multiply v.1,v.2)

private theorem batchTrialRewindReadTick {k : Nat} {Lane : Type} [DecidableEq Lane] (q : Lane)
    (s : FlatBaseWipeLanePhase × ReciprocalHighSlotBoard k Lane) :
    batchTrialRewindRead q (batchTrialRewindTick q s).1=(flatBaseWipeLaneTick (batchTrialRewindRead q s)).1 := by
  simp only [batchTrialRewindRead,batchTrialRewindTick,ite_true]

private theorem batchTrialRewindTrace {k : Nat} {Lane : Type} [DecidableEq Lane] (q : Lane)
    (n : Nat) (s : FlatBaseWipeLanePhase × ReciprocalHighSlotBoard k Lane) :
    let v := execute (batchTrialRewindTick q) n s
    (batchTrialRewindRead q v.1,v.2)=execute flatBaseWipeLaneTick n (batchTrialRewindRead q s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have E := ih (batchTrialRewindTick q s).1
    dsimp only at E
    rw [batchTrialRewindReadTick] at E
    simp only [execute.eq_2]
    have X := congrArg Prod.fst E
    have Y := congrArg Prod.snd E
    exact Prod.ext X (congrArg (List.append (batchTrialRewindTick q s).2) Y)

private theorem batchTrialRewindKeep {k : Nat} {Lane : Type} [DecidableEq Lane] (q : Lane)
    (n : Nat) (s : FlatBaseWipeLanePhase × ReciprocalHighSlotBoard k Lane) :
    let t := (execute (batchTrialRewindTick q) n s).1.2
    t.stack=s.2.stack ∧ t.depth=s.2.depth ∧ ∀ j, j≠q → t.bank j=s.2.bank j := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    have K := ih (batchTrialRewindTick q s).1
    exact ⟨K.1,K.2.1,fun j N => (K.2.2 j N).trans
      (by simp only [batchTrialRewindTick,ite_eq_right N])⟩

private theorem batchTrialRewindIdle {k : Nat} {Lane : Type} [DecidableEq Lane] (q : Lane)
    (s : FlatBaseWipeLanePhase × ReciprocalHighSlotBoard k Lane) (H : batchTrialRewindDone s.1=true) :
    batchTrialRewindTick q s=(s,[]) := by
  rcases s with ⟨p,s⟩
  cases p <;> try contradiction
  have B : (fun j => if j=q then s.bank q else s.bank j)=s.bank := by
    funext j
    split <;> rename_i E
    · rw [E]
    · rfl
  rcases s with ⟨hi,ph,bank,stack,depth⟩
  change ((FlatBaseWipeLanePhase.ready,(⟨hi,ph,(fun j => if j=q then bank q else bank j),stack,depth⟩ :
    ReciprocalHighSlotBoard k Lane)),[]) = ((.ready,⟨hi,ph,bank,stack,depth⟩),[])
  rw [B]

private theorem batchTrialRewindRoute {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 6 ↪ Lane)
    {s t : FlatBaseWipeLanePhase × ReciprocalHighSlotBoard k Lane} {n : Nat}
    (Run : execute (batchTrialRewindTick (wire 0)) n s=(t,[])) (H : t.1=.ready) :
    ChargedSegment (reciprocalBatchTrialTick wire) (.rewind s.1 s.2)
      (.multiply ⟨.seed .left,t.2.bank,t.2.stack,t.2.depth⟩) [] (n+1) := by
  refine toomChargedRoute (batchTrialRewindTick (wire 0)) (reciprocalBatchTrialTick wire)
    (fun p => batchTrialRewindDone p.1) (fun p => .rewind p.1 p.2)
    (fun p => .multiply ⟨.seed .left,p.2.bank,p.2.stack,p.2.depth⟩)
    (batchTrialRewindIdle _) ?_ ?_ Run ?_
  · rintro ⟨p,a⟩ H
    simp only [reciprocalBatchTrialTick,H,Bool.false_eq_true,ite_false]
  · rintro ⟨p,a⟩ H
    simp only [reciprocalBatchTrialTick,H,ite_true]
  · simp only [H,batchTrialRewindDone]

/-- Original high-done gate and compact rewind, stopped at the
actual ready fence. The old schoolbook entry is deliberately not
part of this prefix. -/
def reciprocalBatchTrialPrefixTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 6 ↪ Lane) (s : ReciprocalBatchTrialState k Lane) : ReciprocalBatchTrialState k Lane × List Bool :=
  match s with
  | .rewind .ready _ | .multiply _ => (s,[])
  | _ => reciprocalBatchTrialTick wire s

private theorem batchTrialPrefixRewind {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 6 ↪ Lane) (n : Nat) (s : FlatBaseWipeLanePhase × ReciprocalHighSlotBoard k Lane) :
    execute (reciprocalBatchTrialPrefixTick wire) n (.rewind s.1 s.2)=
      let v := execute (batchTrialRewindTick (wire 0)) n s
      (.rewind v.1.1 v.1.2,v.2) := by
  have One (s : FlatBaseWipeLanePhase × ReciprocalHighSlotBoard k Lane) :
      reciprocalBatchTrialPrefixTick wire (.rewind s.1 s.2)=
        let v := batchTrialRewindTick (wire 0) s
        (.rewind v.1.1 v.1.2,v.2) := by
    rcases s with ⟨phase,s⟩
    cases phase <;> try rfl
    rw [batchTrialRewindIdle _ _ rfl]
    rfl
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,One,ih]

/-- The actual rewound compact quotient, before any multiplier is
admitted. No other lane or either continuation carrier has moved. -/
structure ReciprocalBatchTrialRewound {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 6 ↪ Lane) (s t : ReciprocalHighSlotBoard k Lane) (q : List Bool) : Prop where
  steps : ChargedSegment (reciprocalBatchTrialPrefixTick wire) (.highDone ⟨.done,s⟩) (.rewind .ready t) [] (q.length+3)
  quotient : WordBitView (t.bank (wire 0)) ⟨[],q⟩
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ j, j≠wire 0 → t.bank j=s.bank j

private theorem batchTrialRewindOnce {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 6 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane) (q : List Bool)
    (Q : WordBitView (s.bank (wire 0)) ⟨q.reverse,[]⟩) :
    ∃ t,
      execute (batchTrialRewindTick (wire 0)) (q.length+2) (.rewindStart,s)=((.ready,t),[]) ∧
      WordBitView (t.bank (wire 0)) ⟨[],q⟩ ∧
      t.stack=s.stack ∧ t.depth=s.depth ∧ (∀ j, j≠wire 0 → t.bank j=s.bank j) := by
  let init : FlatBaseWipeLanePhase × ReciprocalHighSlotBoard k Lane := (.rewindStart,s)
  let n := q.length+2
  let run := execute (batchTrialRewindTick (wire 0)) n init
  obtain ⟨dest,E,V⟩ := flatBaseWipeRewindRun _ _ Q
  have R := batchTrialRewindTrace (wire 0) n init
  change (batchTrialRewindRead (wire 0) run.1,run.2)=
    execute flatBaseWipeLaneTick n ⟨.rewindStart,s.bank (wire 0)⟩ at R
  rw [List.length_reverse] at E
  rw [E] at R
  have K := batchTrialRewindKeep (wire 0) n init
  have Phase : run.1.1=.ready := congrArg (fun z : FlatBaseWipeLane × List Bool => z.1.phase) R
  have Pair : run.1.2.bank (wire 0)=dest := congrArg (fun z : FlatBaseWipeLane × List Bool => z.1.pair) R
  have Quiet : run.2=[] := congrArg Prod.snd R
  refine ⟨run.1.2,Prod.ext (Prod.ext Phase rfl) Quiet,?_,K.1,K.2.1,K.2.2⟩
  rw [Pair]
  simpa only [List.reverse_reverse] using V

theorem mountedReciprocalBatchTrialRewound {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 6 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane) (q : List Bool)
    (Q : WordBitView (s.bank (wire 0)) ⟨q.reverse,[]⟩) :
    ∃ t, ReciprocalBatchTrialRewound wire s t q := by
  obtain ⟨t,E,V,S,D,O⟩ := batchTrialRewindOnce wire s q Q
  refine ⟨t,⟨q.length+3,le_rfl,?_⟩,V,S,D,O⟩
  change execute (reciprocalBatchTrialPrefixTick wire) (q.length+2+1) (.highDone ⟨.done,s⟩)=_
  rw [execute.eq_2]
  change execute (reciprocalBatchTrialPrefixTick wire) (q.length+2) (.rewind .rewindStart s)=_
  rw [← show (FlatBaseWipeLanePhase.rewindStart, s).1=.rewindStart from rfl, batchTrialPrefixRewind,E]

private theorem batchTrialProductLift {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 6 ↪ Lane) (n : Nat) (s : WiredSchoolbookState k Lane) :
    execute (reciprocalBatchTrialTick wire) n (.multiply s)=
      let u := execute (wiredSchoolbookTick wire) n s
      (.multiply u.1,u.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,reciprocalBatchTrialTick,ih]

structure ReciprocalBatchTrialAdmission {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 6 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane) (inlet : WiredSchoolbookState k Lane)
    (q p : List Bool) : Prop where
  physical : ChargedSegment (reciprocalBatchTrialTick wire) (.highDone ⟨.done,s⟩)
    (.multiply inlet) [] (q.length+4)
  phase : inlet.phase=.seed .left
  quotient : WordBitView (inlet.bank (wire 0)) ⟨[],q⟩
  divisor : WordBitView (inlet.bank (wire 1)) ⟨[],p⟩
  blank : ∀ i : Fin 4, WordBitView (inlet.bank (wire (Fin.natAdd 2 i))) ⟨[],[]⟩
  stack : inlet.stack=s.stack
  depth : inlet.depth=s.depth
  other : ∀ j, j≠wire 0 → inlet.bank j=s.bank j

set_option maxHeartbeats 1300000 in
/-- The arithmetic input is the very compact pair already written by
the pass. Rewind it once; the second multiplier's other input and
blank ports never move before admission. -/
theorem mountedReciprocalBatchTrialAdmission {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 6 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane) (q p : List Bool)
    (Q : WordBitView (s.bank (wire 0)) ⟨q.reverse,[]⟩)
    (P : WordBitView (s.bank (wire 1)) ⟨[],p⟩)
    (B : ∀ i : Fin 4, WordBitView (s.bank (wire (Fin.natAdd 2 i))) ⟨[],[]⟩) :
    ∃ inlet, ReciprocalBatchTrialAdmission wire s inlet q p := by
  obtain ⟨t,E,V,S,D,O⟩ := batchTrialRewindOnce wire s q Q
  have A := batchTrialRewindRoute wire E rfl
  have G : ChargedSegment (reciprocalBatchTrialTick wire) (.highDone ⟨.done,s⟩)
      (.rewind .rewindStart s) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  obtain ⟨steps,Bound,Exec⟩ := G.join A
  refine ⟨⟨.seed .left,t.bank,t.stack,t.depth⟩,
    ⟨⟨steps,by omega,by simpa only [List.nil_append] using Exec⟩,rfl,V,?_,?_,S,D,O⟩⟩
  · change WordBitView (t.bank (wire 1)) ⟨[],p⟩
    rw [O _ (fun N => (by decide : (1:Fin 6)≠0) (wire.injective N))]
    exact P
  · intro j
    change WordBitView (t.bank (wire (Fin.natAdd 2 j))) ⟨[],[]⟩
    rw [O _ (fun N => by
      have E := congrArg Fin.val (wire.injective N)
      simp only [Fin.val_natAdd] at E
      omega)]
    exact B j

/-- The compact word consumed at the second multiplication is
exactly the layout used by the batched residue arithmetic proof. -/
theorem reciprocalHighBlocks_eqPack (w m : Nat) (src : List Bool) :
    reciprocalHighBlocks w m src=packFixedBlocks w (reciprocalBatchQuotients w m src) := by
  induction m generalizing src with
  | zero => rfl
  | succ m ih =>
    let head := (reciprocalBatchWindow (2*w) src 0).drop w
    have Hlen : head.length=w := by
      simp only [head,List.length_drop,reciprocalBatchWindowLength]
      omega
    have Hlt := represented_lt id head
    rw [Hlen] at Hlt
    have B : head=canonicalBits w (represented id head) := by
      apply sameBits
      · rw [Hlen,canonicalBits_length]
      · unfold canonicalBits
        rw [represented_map]
        exact ((encode_read w (represented id head) 0 0 Hlt (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1).symm
    have S : reciprocalBatchQuotients w (m+1) src =
        represented id head :: reciprocalBatchQuotients w m (src.drop (2*w)) := by
      unfold reciprocalBatchQuotients
      rw [List.ofFn_succ]
      congr 1
      apply congrArg List.ofFn
      funext i
      simp only [reciprocalBatchWindow,Fin.val_succ,List.drop_drop,Nat.mul_succ,Nat.add_comm]
    rw [S]
    change head++reciprocalHighBlocks w m (src.drop (2*w)) =
      canonicalBits w (represented id head)++packFixedBlocks w (reciprocalBatchQuotients w m (src.drop (2*w)))
    rw [ih]
    exact congrArg (fun word => word++packFixedBlocks w (reciprocalBatchQuotients w m (src.drop (2*w)))) B

structure ReciprocalBatchTrialReceipt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 6 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane)
    (inlet out : WiredSchoolbookState k Lane) (q p : List Bool) : Prop where
  admission : ReciprocalBatchTrialAdmission wire s inlet q p
  product : WiredSchoolbookReceipt wire inlet out q p
  physical : ChargedSegment (reciprocalBatchTrialTick wire) (.highDone ⟨.done,s⟩) (.multiply out) []
    (q.length+4+flatBaseMixedPhysicalBudget q.length p.length)
  stack : out.stack=s.stack
  depth : out.depth=s.depth
  other : ∀ j, (∀ i, j≠wire i) → out.bank j=s.bank j

private theorem batchTrialNewPortKeep {k : Nat} {Lane : Type} [DecidableEq Lane]
    {b : Fin 3 ↪ Lane} {count : Lane} (W : ReciprocalBatchTrialWiring b count)
    {m : Nat} {src ruler pre : List Bool} {start stop : ReciprocalHighSlotBoard k Lane}
    (F : ReciprocalHighPassReceipt b count m src ruler pre [] [] start stop) :
    ∀ i : Fin 5, stop.bank (W.wire i.succ)=start.bank (W.wire i.succ) :=
  fun i => F.other _ (W.newPorts i).2 (W.newPorts i).1

set_option maxHeartbeats 1400000 in
/-- Consume the actual completed high pass. Retain the first product
at its real cursor, including any still-occupied tail. The second
product uses the ordinary checked schoolbook tariff, not a fast bound. -/
theorem mountedReciprocalBatchTrial {k : Nat} {Lane : Type} [DecidableEq Lane]
    {b : Fin 3 ↪ Lane} {count : Lane} (W : ReciprocalBatchTrialWiring b count)
    {m : Nat} {src ruler pre : List Bool} {start stop : ReciprocalHighSlotBoard k Lane}
    (F : ReciprocalHighPassReceipt b count m src ruler pre [] [] start stop) (p : List Bool)
    (P : WordBitView (start.bank (W.wire 1)) ⟨[],p⟩)
    (B : ∀ i : Fin 4, WordBitView (start.bank (W.wire (Fin.natAdd 2 i))) ⟨[],[]⟩) :
    let q := reciprocalHighBlocks ruler.length m src
    ∃ inlet out, ReciprocalBatchTrialReceipt W.wire stop inlet out q p ∧
      out.bank (b 0)=stop.bank (b 0) ∧ out.bank (b 1)=stop.bank (b 1) ∧ out.bank count=stop.bank count := by
  intro q
  have Q : WordBitView (stop.bank (W.wire 0)) ⟨q.reverse,[]⟩ := by
    rw [W.quotient]
    simpa only [List.append_nil] using F.compact
  have K := batchTrialNewPortKeep W F
  have Pₛ : WordBitView (stop.bank (W.wire 1)) ⟨[],p⟩ := (K (0:Fin 5)).symm ▸ P
  have Bₛ (i : Fin 4) : WordBitView (stop.bank (W.wire (Fin.natAdd 2 i))) ⟨[],[]⟩ := by
    have I : (Fin.natAdd 1 i).succ=Fin.natAdd 2 i := by
      apply Fin.ext
      simp only [Fin.val_succ,Fin.val_natAdd]
      omega
    rw [← I,K]
    rw [I]
    exact B i
  obtain ⟨inlet,A⟩ := mountedReciprocalBatchTrialAdmission W.wire stop q p Q Pₛ Bₛ
  obtain ⟨out,S⟩ := mountedWiredSchoolbookProduct W.wire inlet q p A.phase A.quotient A.divisor A.blank
  have Run : ChargedSegment (reciprocalBatchTrialTick W.wire) (.multiply inlet) (.multiply out) []
      (flatBaseMixedPhysicalBudget q.length p.length) := by
    obtain ⟨n,C,E⟩ := S.steps
    exact ⟨n,C,by rw [batchTrialProductLift,E]⟩
  have Bnd := A.physical.join Run
  have Keep (j : Lane) (N : ∀ i, j≠W.wire i) := (S.other j N).trans (A.other j (N 0))
  have J (j : Fin 3) (N : j≠2) : ∀ i, b j≠W.wire i := by
    intro i
    refine Fin.cases ?_ (fun u => ((W.newPorts u).1 j).symm) i
    rw [W.quotient]
    exact fun E => N (b.injective E)
  have Ct : ∀ i, count≠W.wire i := by
    intro i
    refine Fin.cases ?_ (fun u => (W.newPorts u).2.symm) i
    rw [W.quotient]
    exact (W.countApart 2).symm
  exact ⟨inlet,out,⟨A,S,by simpa only [List.nil_append] using Bnd,
    S.stack.trans A.stack,S.depth.trans A.depth,Keep⟩,Keep _ (J 0 (by decide)),Keep _ (J 1 (by decide)),Keep _ Ct⟩

end PrimeFieldTapeLedger.ReducedAddTape
