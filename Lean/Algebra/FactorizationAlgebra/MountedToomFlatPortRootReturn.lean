import FactorizationAlgebra.MountedToomFlatPortShallowPrefix
import FactorizationAlgebra.MountedToomFlatRootWidth19Bits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The shared arithmetic backend begins at an already-entered
interpolation state. It carries the same board through readback,
fixed division, loan reclaim, and the empty-root depth probe. -/
inductive FlatPortRootBackend (k : Nat) where
  | entered (s : FlatBaseReadbackBits k)
  | sweep (s : FlatFullReadbackState k)
  | normalize (s : FlatMountedNormalizeState k)
  | reclaim (s : FlatActiveReclaimState k)
  | probe (p : ContinuationBitPhase Unit) (s : ToomBaseSixParentBoard k)

def flatPortRootBackendTick : FlatPortRootBackend k → FlatPortRootBackend k × List Bool
  | s@(.entered r) =>
    match r.phase with
    | .interpolate => (.sweep (.interpolate (.choose 0 r.board)),[])
    | _ => (s,[])
  | .sweep (.first s) => (.normalize ⟨.seek,s⟩,[])
  | .sweep s =>
    let t := flatFullReadbackTick s
    (.sweep t.1,t.2)
  | .normalize s =>
    match s.phase with
    | .ready => (.reclaim (.normalizeReady s.board),[])
    | _ =>
      let t := flatMountedNormalizeTick s
      (.normalize t.1,t.2)
  | .reclaim (.returned s) => (.probe .probe s,[])
  | .reclaim s =>
    let t := flatActiveReclaimTick s
    (.reclaim t.1,t.2)
  | .probe p s =>
    let t := continuationBitTick toomDepthBitCodec (fun _ => true) ⟨p,s.depth⟩
    (.probe t.1.phase {s with depth:=t.1.tracks},t.2)

private def rootBackendSweepDone : FlatFullReadbackState k → Bool
  | .first _ => true
  | _ => false

private def rootBackendSweepExit : FlatFullReadbackState k → FlatPortRootBackend k
  | .first s => .normalize ⟨.seek,s⟩
  | s => .sweep s

private theorem rootBackendSweepRun {k : Nat} {s : FlatFullReadbackState k}
    {out : ToomBaseSixParentBoard k} {cap : Nat}
    (R : ChargedSegment flatFullReadbackTick s (.first out) [] cap) :
    ChargedSegment flatPortRootBackendTick (.sweep s) (.normalize ⟨.seek,out⟩) [] (cap+1) := by
  obtain ⟨n,C,R⟩ := R
  obtain ⟨m,M,F⟩ := toomChargedRoute flatFullReadbackTick flatPortRootBackendTick rootBackendSweepDone
    FlatPortRootBackend.sweep rootBackendSweepExit
    (by intro s E;cases s <;> first | contradiction | rfl)
    (by intro s E;cases s <;> first | contradiction | rfl)
    (by intro s E;cases s <;> first | contradiction | rfl) R rfl
  exact ⟨m,by omega,F⟩

private def rootBackendNormDone (s : FlatMountedNormalizeState k) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem rootBackendNormIdle {k : Nat} (s : FlatMountedNormalizeState k) (Ready : s.phase=.ready) :
    flatMountedNormalizeTick s=(s,[]) := by
  rcases s with ⟨p,⟨a,b,z,d⟩⟩
  change p=.ready at Ready
  subst p
  let c := fun j => if j=flatSignedSweepAccumulator a then b (flatSignedSweepAccumulator a)
    else if j=flatFullReadbackScratch a then b (flatFullReadbackScratch a)
    else if j=flatFullReadbackRuler a then b (flatFullReadbackRuler a)
    else if j=flatFullReadbackOutput a then b (flatFullReadbackOutput a) else b j
  change ((⟨.ready,⟨a,c,z,d⟩⟩ : FlatMountedNormalizeState k),[])=(⟨.ready,⟨a,b,z,d⟩⟩,[])
  have E : c=b := by
    funext j
    dsimp only [c]
    split <;> try simp_all only []
    split <;> try simp_all only []
    split <;> try simp_all only []
    split <;> simp_all only []
  rw [E]

private theorem rootBackendNormDoneEq {k : Nat} (s : FlatMountedNormalizeState k) (E : rootBackendNormDone s=true) :
    s.phase=.ready := by
  unfold rootBackendNormDone at E
  split at E
  · assumption
  · contradiction

private theorem rootBackendNormalizeRun {k : Nat} {s out : FlatMountedNormalizeState k} {cap : Nat}
    (R : ChargedSegment flatMountedNormalizeTick s out [] cap) (F : out.phase=.ready) :
    ChargedSegment flatPortRootBackendTick (.normalize s) (.reclaim (.normalizeReady out.board)) [] (cap+1) := by
  obtain ⟨n,C,R⟩ := R
  obtain ⟨m,M,E⟩ := toomChargedRoute flatMountedNormalizeTick flatPortRootBackendTick rootBackendNormDone
    FlatPortRootBackend.normalize (fun u => .reclaim (.normalizeReady u.board))
    (fun s H => rootBackendNormIdle s (rootBackendNormDoneEq s H))
    (by intro s H; rw [flatPortRootBackendTick]; split
        · rename_i E; simp only [rootBackendNormDone,E] at H; contradiction
        · rfl)
    (by intro s H; rw [flatPortRootBackendTick,rootBackendNormDoneEq s H])
    R (by simp only [rootBackendNormDone,F])
  exact ⟨m,by omega,E⟩

private def rootBackendReclaimDone : FlatActiveReclaimState k → Bool
  | .returned _ => true
  | _ => false

private def rootBackendReclaimExit : FlatActiveReclaimState k → FlatPortRootBackend k
  | .returned s => .probe .probe s
  | s => .reclaim s

private theorem rootBackendReclaimRun {k : Nat} {s : FlatActiveReclaimState k}
    {out : ToomBaseSixParentBoard k} {cap : Nat}
    (R : ChargedSegment flatActiveReclaimTick s (.returned out) [] cap) :
    ChargedSegment flatPortRootBackendTick (.reclaim s) (.probe .probe out) [] (cap+1) := by
  obtain ⟨n,C,R⟩ := R
  obtain ⟨m,M,E⟩ := toomChargedRoute flatActiveReclaimTick flatPortRootBackendTick rootBackendReclaimDone
    FlatPortRootBackend.reclaim rootBackendReclaimExit
    (by intro s H;cases s <;> first | contradiction | rfl)
    (by intro s H;cases s <;> first | contradiction | rfl)
    (by intro s H;cases s <;> first | contradiction | rfl) R rfl
  exact ⟨m,by omega,E⟩

private theorem rootBackendDepthRun {k : Nat} (n : Nat) (s : ToomBaseSixParentBoard k)
    (p : ContinuationBitPhase Unit) :
    let t := execute (continuationBitTick toomDepthBitCodec (fun _ => true)) n ⟨p,s.depth⟩
    execute flatPortRootBackendTick n (.probe p s)=(.probe t.1.phase {s with depth:=t.1.tracks},t.2) := by
  induction n generalizing s p with
  | zero => rfl
  | succ n ih =>
    dsimp only
    simp only [execute.eq_2,flatPortRootBackendTick,ih]

/-- The arithmetic and loan reclamation are independent of whether
the continuation carries a saved frame. The budget stops before the
first physical depth probe. -/
def flatPortBackendPrefixBudget (k w width numerator ruler reclaim : Nat) : Nat :=
  1+(toomPointCount k*toomPointCount k*(4*toomAccumulatorWidth (toomPointCount k) w width+6)+3+1)+
    (8*numerator+4*ruler+16+1)+(2*reclaim+2+1)

def flatPortRootBackendBudget (k w width numerator ruler reclaim : Nat) : Nat :=
  flatPortBackendPrefixBudget k w width numerator ruler reclaim+2

structure FlatPortBackendPrefixReceipt {B : Type} {k : Nat} (hk : 0<k) (bank : B)
    (marks : List Unit) (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (z : ToomRoleStack k)
    (w width : Nat) (ruler : List Bool) (s seek first : ToomBaseSixParentBoard k)
    (bit : Bool) (tail : List Bool) (out : FlatMountedNormalizeState k)
    (done : ToomBaseSixParentBoard k) : Prop where
  sweep : FlatFullReadbackReceipt hk bank marks a p z w width s seek first bit tail
  normalize : ChargedSegment flatMountedNormalizeTick ⟨.seek,first⟩ out []
    (8*(bit::tail).length+4*ruler.length+16)
  quotient : FlatMountedNormalizeCompleted out a ruler (flatMountedNormalizeProduct a p)
  reclaim : FlatActiveReclaimReceipt hk bank marks a p z ruler
    (canonicalBits ruler.length (flatMountedNormalizeProduct a p))
    (flatActiveReclaimCap a p ruler) out.board done
  physical : ChargedSegment flatPortRootBackendTick (.entered ⟨.interpolate,s⟩)
    (.probe .probe done) []
    (flatPortBackendPrefixBudget k w width (bit::tail).length ruler.length (flatActiveReclaimCap a p ruler))
  reference : ChargedSegment (toomFlatTick hk) (flatBaseReadbackChooseRef bank marks a p z)
    (flatActiveReclaimReturnedRef bank marks a p z (canonicalBits ruler.length (flatMountedNormalizeProduct a p))) []
    ((toomPointCount k*toomPointCount k*(2*toomAccumulatorWidth (toomPointCount k) w width+4)+3)+
      (4*(bit::tail).length+2*ruler.length+8)+(flatActiveReclaimCap a p ruler+2))
  stack : ContinuationBitView (toomContinuationCodec k) done.stack z
  depth : ContinuationBitView toomDepthBitCodec done.depth marks
  stackEq : done.stack=s.stack
  depthEq : done.depth=s.depth

set_option maxHeartbeats 1300000 in
/-- Finish the original arithmetic on the already admitted physical
sample bank and clear its loans. Neither the saved frame nor the
unary depth is inspected, so the same run serves root and nonleaf. -/
theorem mountedToomFlatPortBackendPrefix {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {z : ToomRoleStack k} {s : ToomBaseSixParentBoard k}
    (Q : FlatBaseReadbackReceipt hk bank marks a p z s) (w width : Nat) (ruler : List Bool)
    (Fit : FlatSignedSweepFit a p w width) (C : FlatFullReadbackChildren a p w) (Clean : FlatFullReadbackClean a p)
    (Zero : p (flatSignedSweepAccumulator a)=⟨[],List.replicate (toomAccumulatorWidth (toomPointCount k) w width) false⟩)
    (X : (p (a (.inl 0))).rest.length≤k*w) (Y : (p (a (.inl 1))).rest.length≤k*w)
    (Ru : p (flatFullReadbackRuler a)=⟨[],ruler⟩)
    (Width : ruler.length=(p (a (.inl 0))).rest.length+(p (a (.inl 1))).rest.length) :
    ∃ seek first bit tail out done, FlatPortBackendPrefixReceipt hk bank marks a p z w width ruler s seek first bit tail out done := by
  obtain ⟨seek,first,bit,tail,E⟩ := mountedToomFlatFullReadback Q w width Fit Clean Zero
  obtain ⟨out,Run,Ref,Complete,Keep⟩ := mountedToomFlatNormalizeSameBoard E C Clean X Y ruler Ru Width
  obtain ⟨done,_Enter,Ret,Stack,Depth⟩ := mountedToomFlatActiveReturnFromNormalize Q E Complete Keep
  have Start : ChargedSegment flatPortRootBackendTick (.entered ⟨.interpolate,s⟩)
      (.sweep (.interpolate (.choose 0 s))) [] 1 := ⟨1,by omega,rfl⟩
  have P := ((Start.join (rootBackendSweepRun E.bitRun)).join
    (rootBackendNormalizeRun Run Complete.ready)).join (rootBackendReclaimRun Ret.bitRun)
  exact ⟨seek,first,bit,tail,out,done,⟨E,Run,Complete,Ret,P,(E.refRun.join Ref).join Ret.refRun,
    Stack,Depth,Ret.stack.trans (Keep.stack.trans (E.firstStack.trans E.keep.stack)),
    Ret.depth.trans (Keep.depth.trans (E.firstDepth.trans E.keep.depth))⟩⟩

structure FlatPortRootBackendReceipt {B : Type} {k : Nat} (hk : 0<k) (bank : B)
    (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (w width : Nat) (ruler : List Bool)
    (s seek first : ToomBaseSixParentBoard k) (bit : Bool) (tail : List Bool)
    (out : FlatMountedNormalizeState k) (done : ToomBaseSixParentBoard k)
    (track : Unit → ContinuationBitTape) : Prop where
  sweep : FlatFullReadbackReceipt hk bank [] a p [] w width s seek first bit tail
  normalize : ChargedSegment flatMountedNormalizeTick ⟨.seek,first⟩ out []
    (8*(bit::tail).length+4*ruler.length+16)
  quotient : FlatMountedNormalizeCompleted out a ruler (flatMountedNormalizeProduct a p)
  reclaim : FlatActiveReclaimReceipt hk bank [] a p [] ruler (canonicalBits ruler.length (flatMountedNormalizeProduct a p))
    (flatActiveReclaimCap a p ruler) out.board done
  physical : ChargedSegment flatPortRootBackendTick (.entered ⟨.interpolate,s⟩)
    (.probe (.retained none) {done with depth:=track}) []
    (flatPortRootBackendBudget k w width (bit::tail).length ruler.length (flatActiveReclaimCap a p ruler))
  reference : ChargedSegment (toomFlatTick hk) (flatBaseReadbackChooseRef bank [] a p [])
    (flatActiveReclaimReturnedRef bank [] a p [] (canonicalBits ruler.length (flatMountedNormalizeProduct a p))) []
    ((toomPointCount k*toomPointCount k*(2*toomAccumulatorWidth (toomPointCount k) w width+4)+3)+
      (4*(bit::tail).length+2*ruler.length+8)+(flatActiveReclaimCap a p ruler+2))
  depth : ContinuationBitView toomDepthBitCodec track []
  stack : ContinuationBitView (toomContinuationCodec k) done.stack []
  output : WordBitView (done.bank (a (.inl 2))) ⟨[],canonicalBits ruler.length (flatMountedNormalizeProduct a p)⟩
  leave : (mountedToomFlatGlobal B k hk).leave
    (flatActiveReclaimReturnedRef bank [] a p [] (canonicalBits ruler.length (flatMountedNormalizeProduct a p))) =
    some (⟨(bank,toomRoleBlankLoans k),p (a (.inl 0)),p (a (.inl 1)),
      ⟨[],canonicalBits ruler.length (flatMountedNormalizeProduct a p)⟩⟩,a,[])

set_option maxHeartbeats 1300000 in
/-- Finish any admitted root readback on its actual tape bank. It does
not accept a resume tag, rebuild a sample, or replay the earlier port
gate. The receipt prices exactly the real backend and its new switches. -/
theorem mountedToomFlatRootBackend {B : Type} {k : Nat} {hk : 0<k} {bank : B}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {s : ToomBaseSixParentBoard k}
    (Q : FlatBaseReadbackReceipt hk bank [] a p [] s) (w width : Nat) (ruler : List Bool)
    (Fit : FlatSignedSweepFit a p w width) (C : FlatFullReadbackChildren a p w) (Clean : FlatFullReadbackClean a p)
    (Zero : p (flatSignedSweepAccumulator a)=⟨[],List.replicate (toomAccumulatorWidth (toomPointCount k) w width) false⟩)
    (X : (p (a (.inl 0))).rest.length≤k*w) (Y : (p (a (.inl 1))).rest.length≤k*w)
    (Ru : p (flatFullReadbackRuler a)=⟨[],ruler⟩)
    (Width : ruler.length=(p (a (.inl 0))).rest.length+(p (a (.inl 1))).rest.length) :
    ∃ seek first bit tail out done track, FlatPortRootBackendReceipt hk bank a p w width ruler s seek first bit tail out done track := by
  obtain ⟨seek,first,bit,tail,out,done,P⟩ :=
    mountedToomFlatPortBackendPrefix Q w width ruler Fit C Clean Zero X Y Ru Width
  obtain ⟨track,Probe,Closed,Blank,Output,Leave⟩ := mountedToomFlatRootEgress P.reclaim P.stack P.depth
  have Stop : ChargedSegment flatPortRootBackendTick (.probe .probe done)
      (.probe (.retained none) {done with depth:=track}) [] 2 := by
    refine ⟨2,by omega,?_⟩
    have H := rootBackendDepthRun 2 done .probe
    dsimp only at H
    rw [Probe] at H
    exact H
  exact ⟨seek,first,bit,tail,out,done,track,⟨P.sweep,P.normalize,P.quotient,P.reclaim,
    P.physical.join Stop,P.reference,Closed,Blank,Output,Leave⟩⟩

/-- The actual completed port phase is the backend's original input.
No new board, head, ruler or sample is introduced by this embedding. -/
def flatPortRootAdmit : FlatResumeDispatch k → Option (FlatPortRootBackend k)
  | .readback s =>
    match s.phase with | .interpolate => some (.entered s) | _ => none
  | _ => none

structure FlatPortFreshRootResult {B : Type} {k : Nat} (hk : 0<k) (bank : B)
    (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (w : Nat) (xs ys : List Bool)
    (e : Unit → ContinuationBitTape) (g : ToomBaseSixPopFrame k)
    (s seek first : ToomBaseSixParentBoard k) (bit : Bool) (tail : List Bool)
    (out : FlatMountedNormalizeState k) (done : ToomBaseSixParentBoard k)
    (track : Unit → ContinuationBitTape) : Prop where
  terminal : execute flatResumePortTick 5 (.resume (.readTag e g))=(.readback ⟨.interpolate,s⟩,[])
  admit : flatPortRootAdmit (.readback ⟨.interpolate,s⟩)=some (.entered ⟨.interpolate,s⟩)
  backend : FlatPortRootBackendReceipt hk bank a p w (2*toomPointWidth w k)
    (flatFreshNestedExtent xs ys).rest s seek first bit tail out done track
  numeratorValue : represented id (bit::tail)=toomFixedDivisor k*(represented id xs*represented id ys)
  left : WordBitView (done.bank (a (.inl 0))) ⟨[],xs⟩
  right : WordBitView (done.bank (a (.inl 1))) ⟨[],ys⟩
  output : WordBitView (done.bank (a (.inl 2))) ⟨[],flatBaseMixedProduct xs ys⟩

set_option maxHeartbeats 1300000 in
/-- Finish any actual shallow-prefix root that reaches the terminal
chooser. Earlier occupied products and the new interval's products
are views of literal reached slots; this does not recompute or
remount either archive or the five-tick port fence. -/
theorem mountedToomFlatPortShallowRootReturn {B : Type} {k : Nat} {hk : 0<k} {H : 1<k}
    (h : ToomCutoffHold B k) (a : ToomRoleLayout k) (w : Nat) (xs ys : List Bool)
    {childWidth lo m : Nat} {Len : lo+m≤toomPointCount k} {p q : ToomPhysicalPorts k}
    {d e : Unit → ContinuationBitTape} {f g : ToomBaseSixPopFrame k}
    {s final : ToomBaseSixParentBoard k} {C : Nat}
    (F : FlatPortShallowPrefixResult hk H h.bank.1 [] a [] childWidth lo m Len p q d e f g s final C)
    (End : lo+m=toomPointCount k) (X : xs.length≤k*w) (Y : ys.length≤k*w)
    (Out : h.product=⟨[],[]⟩) :
    let fresh := flatNodeReadyPorts a h (List.replicate w false) xs ys (flatFreshNestedExtent xs ys)
    (∀ x, (∀ j : Fin (toomPointCount k), j.val<lo → x≠flatBasePrefixSlot a j 2) → p x=fresh x) →
    (∀ j : Fin (toomPointCount k), j.val<lo → p (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a fresh j) →
    ∃ seek first bit tail out done track,
      FlatPortFreshRootResult hk h.bank.1 a q w xs ys e g final seek first bit tail out done track := by
  intro fresh Keep Prior
  obtain ⟨Terminal,Q⟩ := F.terminal End
  have Same (x : ToomGlobalRole k) (N : ∀ j : Fin (toomPointCount k), x≠flatBasePrefixSlot a j 2) :
      q x=fresh x :=
    (F.stable x (fun j _ _ => N j)).trans (Keep x fun j _ => N j)
  have Products (j : Fin (toomPointCount k)) : q (flatBasePrefixSlot a j 2)=flatBasePrefixProduct a fresh j := by
    by_cases J : j.val<lo
    · have E := F.stable (flatBasePrefixSlot a j 2) (fun u L _ =>
        flatBasePrefixSlotApart a j u 2 2 (.inl (fun H => by rw [H] at J;omega)))
      exact E.trans (Prior j J)
    · have K : j.val<lo+m := End.symm ▸ j.isLt
      have E := F.products j (by omega) K
      rw [E]
      unfold flatBasePrefixProduct
      have S (r : Fin 3) (N : r≠2) : p (flatBasePrefixSlot a j r)=fresh (flatBasePrefixSlot a j r) :=
        Keep _ (fun u _ => flatBasePrefixSlotApart a j u r 2 (.inr N))
      rw [S 0 (by decide),S 1 (by decide)]
  have A := flatFreshReadbackArgs hk h a q w xs ys X Y Out Same Products
  obtain ⟨seek,first,bit,tail,out,done,track,R⟩ :=
    mountedToomFlatRootBackend Q w (2*toomPointWidth w k) (flatFreshNestedExtent xs ys).rest
      A.fit A.children A.clean A.zero A.leftFit A.rightFit A.ruler A.width
  have Num := (flatFullReadbackNumeratorValue hk a q w (bit::tail) A.children A.leftFit A.rightFit R.sweep.full).2
  rw [A.left,A.right] at Num
  exact ⟨seek,first,bit,tail,out,done,track,⟨Terminal,rfl,R,Num,
    A.left ▸ R.reclaim.left,A.right ▸ R.reclaim.right,A.product ▸ R.output⟩⟩

end PrimeFieldTapeLedger.ReducedAddTape
