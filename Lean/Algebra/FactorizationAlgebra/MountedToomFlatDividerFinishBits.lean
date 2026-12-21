import FactorizationAlgebra.MountedToomNormalizeBits
import FactorizationAlgebra.MountedToomFlatDividerAdmissionBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private theorem finishNA (a : ToomRoleLayout 2) : flatSweepAccumulator a≠flatDividerScratch a := by
  intro E
  exact (by decide : (Sum.inr ⟨15,by decide⟩ : ToomGlobalRole 2)≠.inr ⟨17,by decide⟩) (a.injective E)
private theorem finishNR (a : ToomRoleLayout 2) : flatSweepAccumulator a≠flatDividerRuler a := by
  intro E
  exact (by decide : (Sum.inr ⟨15,by decide⟩ : ToomGlobalRole 2)≠.inr ⟨16,by decide⟩) (a.injective E)
private theorem finishNO (a : ToomRoleLayout 2) : flatSweepAccumulator a≠flatDividerOutput a := by
  intro E
  exact (by decide : (Sum.inr ⟨15,by decide⟩ : ToomGlobalRole 2)≠.inl 2) (a.injective E)
private theorem finishAR (a : ToomRoleLayout 2) : flatDividerScratch a≠flatDividerRuler a := by
  intro E
  exact (by decide : (Sum.inr ⟨17,by decide⟩ : ToomGlobalRole 2)≠.inr ⟨16,by decide⟩) (a.injective E)
private theorem finishAO (a : ToomRoleLayout 2) : flatDividerScratch a≠flatDividerOutput a := by
  intro E
  exact (by decide : (Sum.inr ⟨17,by decide⟩ : ToomGlobalRole 2)≠.inl 2) (a.injective E)
private theorem finishRO (a : ToomRoleLayout 2) : flatDividerRuler a≠flatDividerOutput a := by
  intro E
  exact (by decide : (Sum.inr ⟨16,by decide⟩ : ToomGlobalRole 2)≠.inl 2) (a.injective E)

structure FlatNormalizeState where
  phase : NormalizeBitPhase (toomFixedDivisor 2)
  board : FlatBaseBitBank

/-- Read the live fields directly from their physical layout. -/
def flatNormalizeRead (s : FlatNormalizeState) : NormalizeBitState (toomFixedDivisor 2) :=
  let a := s.board.layout
  ⟨s.phase,⟨s.board.bank (flatSweepAccumulator a),s.board.bank (flatDividerScratch a),
    s.board.bank (flatDividerRuler a),s.board.bank (flatDividerOutput a)⟩⟩

private def finishWrite (s : FlatNormalizeState) (t : NormalizeBitState (toomFixedDivisor 2)) : FlatNormalizeState :=
  let a := s.board.layout
  ⟨t.phase,{s.board with bank := fun j =>
    if j=flatSweepAccumulator a then t.ports.numerator
    else if j=flatDividerScratch a then t.ports.quotient
    else if j=flatDividerRuler a then t.ports.ruler
    else if j=flatDividerOutput a then t.ports.output else s.board.bank j}⟩

private theorem finishReadWrite (s : FlatNormalizeState) (t : NormalizeBitState (toomFixedDivisor 2)) :
    flatNormalizeRead (finishWrite s t)=t := by
  cases t with | mk phase ports =>
  cases ports
  simp only [flatNormalizeRead,finishWrite,ite_true,ite_false,
    (finishNA s.board.layout).symm,(finishNR s.board.layout).symm,(finishNO s.board.layout).symm,
    (finishAR s.board.layout).symm,(finishAO s.board.layout).symm,(finishRO s.board.layout).symm]

def flatNormalizeTick (s : FlatNormalizeState) : FlatNormalizeState × List Bool :=
  let t := normalizeBitTick (toomFixedDivisor_pos 2) (flatNormalizeRead s)
  (finishWrite s t.1,t.2)

structure FlatNormalizeKeep (s t : FlatBaseBitBank) : Prop where
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ j, j≠flatSweepAccumulator s.layout → j≠flatDividerScratch s.layout →
    j≠flatDividerRuler s.layout → j≠flatDividerOutput s.layout → t.bank j=s.bank j

private theorem finishLift (n : Nat) (s : FlatNormalizeState) :
    let t := execute flatNormalizeTick n s
    (flatNormalizeRead t.1,t.2)=execute (normalizeBitTick (toomFixedDivisor_pos 2)) n (flatNormalizeRead s) ∧
      FlatNormalizeKeep s.board t.1.board := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    let q := (flatNormalizeTick s).1
    let k := normalizeBitTick (toomFixedDivisor_pos 2)
    have H : flatNormalizeRead q=(k (flatNormalizeRead s)).1 := finishReadWrite _ _
    obtain ⟨E,K⟩ := ih q
    refine ⟨?_,K.layout,K.stack,K.depth,?_⟩
    · simp only [execute.eq_2]
      change (_, (flatNormalizeTick s).2++(execute flatNormalizeTick n q).2) =
        ((execute k n (k (flatNormalizeRead s)).1).1,
          (k (flatNormalizeRead s)).2++(execute k n (k (flatNormalizeRead s)).1).2)
      have V := congrArg Prod.fst E
      have W := congrArg Prod.snd E
      dsimp only at V W
      rw [V,W,H]
      rfl
    · intro j A Q R O
      have K' := K.other j A Q R O
      exact K'.trans (by simp only [q,flatNormalizeTick,finishWrite,ite_eq_right A,ite_eq_right Q,ite_eq_right R,ite_eq_right O])

/-- The actual global reference wrapper; its ready endpoint is *before*
nonleaf reclamation schedules any other tape motion. -/
def flatNormalizeRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (s : ExactDivideState (toomFixedDivisor 2)) : ToomFlatState B 2 :=
  let f := fun j => p (a j)
  let h := toomRolePending f
  let g := toomRolePointBank f
  ⟨.toom (.layer (.live (.readback (.normalize s (flatSweepMantle a p))
    ⟨bank,h.rails,g.left,g.right⟩) (toomRoleParking f) a z)),marks⟩

private def flatNormDone {d : Nat} : ExactDivideState d → Bool
  | .ready _ _ _ _ => true
  | _ => false

private theorem finishRefStep {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (s : ExactDivideState (toomFixedDivisor 2))
    (H : flatNormDone s=false) :
    toomFlatTick (by decide : 0 < 2) (flatNormalizeRef bank marks a p z s) =
      let q := exactDivideTick (toomFixedDivisor_pos 2) s
      (flatNormalizeRef bank marks a p z q.1,q.2) := by
  cases s <;> first | rfl | contradiction

private theorem finishRefIdle (s : ExactDivideState (toomFixedDivisor 2)) (H : flatNormDone s=true) :
    exactDivideTick (toomFixedDivisor_pos 2) s=(s,[]) := by
  cases s <;> first | rfl | contradiction

private theorem finishRefLift {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout 2)
    (p : ToomPhysicalPorts 2) (z : ToomRoleStack 2) (n : Nat)
    {s t : ExactDivideState (toomFixedDivisor 2)} (E : execute (exactDivideTick (toomFixedDivisor_pos 2)) n s=(t,[])) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2))
      (flatNormalizeRef bank marks a p z s) (flatNormalizeRef bank marks a p z t) [] n := by
  induction n generalizing s with
  | zero =>
    have R : s=t := congrArg Prod.fst E
    subst t
    exact ⟨0,by omega,rfl⟩
  | succ n ih =>
    by_cases D : flatNormDone s=true
    · have R (m : Nat) : execute (exactDivideTick (toomFixedDivisor_pos 2)) m s=(s,[]) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,finishRefIdle s D,ih,List.nil_append]
      rw [R] at E
      have X : s=t := congrArg Prod.fst E
      subst t
      exact ⟨0,by omega,rfl⟩
    · have F : flatNormDone s=false := Bool.eq_false_iff.mpr D
      let q := exactDivideTick (toomFixedDivisor_pos 2) s
      have K : (execute (exactDivideTick (toomFixedDivisor_pos 2)) n q.1).1=t := congrArg Prod.fst E
      have W : q.2++(execute (exactDivideTick (toomFixedDivisor_pos 2)) n q.1).2=[] := congrArg Prod.snd E
      obtain ⟨W₁,W₂⟩ := List.append_eq_nil_iff.mp W
      obtain ⟨c,C,R⟩ := ih (Prod.ext K W₂)
      refine ⟨c+1,by omega,?_⟩
      rw [execute.eq_2,finishRefStep bank marks a p z s F]
      change (((execute (toomFlatTick (by decide : 0 < 2)) c (flatNormalizeRef bank marks a p z q.1)).1),
        q.2++(execute (toomFlatTick (by decide : 0 < 2)) c (flatNormalizeRef bank marks a p z q.1)).2)=_
      rw [R,W₁]
      rfl

private def finishReady (ruler : List Bool) (expected : Nat) : ExactDivideState (toomFixedDivisor 2) :=
  .ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],canonicalBits ruler.length expected⟩

private def finishAfterFirst (bit : Bool) (tail ruler : List Bool) : ExactDivideState (toomFixedDivisor 2) :=
  .division ⟨.seek,⟨[bit],tail⟩,⟨[false],[]⟩⟩ ⟨[],ruler⟩ ⟨[],[]⟩

private theorem finishSuffix (bit : Bool) (tail ruler : List Bool) (expected : Nat)
    (V : represented id (bit::tail)=toomFixedDivisor 2*expected) (F : expected<2^ruler.length) :
    ChargedSegment (exactDivideTick (toomFixedDivisor_pos 2)) (finishAfterFirst bit tail ruler)
      (finishReady ruler expected) [] (4*(bit::tail).length+2*ruler.length+8) := by
  obtain ⟨n,N,E⟩ := mountedExactFixedDivide (toomFixedDivisor_pos 2) (bit::tail) ruler V F
  cases n with
  | zero =>
    have Z := congrArg Prod.fst E
    contradiction
  | succ n =>
    have I : exactDivideTick (toomFixedDivisor_pos 2) (exactDivideInput (toomFixedDivisor 2) (bit::tail) ruler) =
        (finishAfterFirst bit tail ruler,[]) := rfl
    rw [execute.eq_2,I] at E
    refine ⟨n,by omega,?_⟩
    exact Prod.ext (congrArg Prod.fst E) (congrArg Prod.snd E)

structure FlatNormalizeCompleted (s : FlatNormalizeState) (a : ToomRoleLayout 2)
    (ruler : List Bool) (expected : Nat) : Prop where
  ready : s.phase=.ready
  numerator : WordBitView (s.board.bank (flatSweepAccumulator a)) ⟨[],[]⟩
  scratch : WordBitView (s.board.bank (flatDividerScratch a)) ⟨[],[]⟩
  rulerView : WordBitView (s.board.bank (flatDividerRuler a)) ⟨[],ruler⟩
  output : WordBitView (s.board.bank (flatDividerOutput a)) ⟨[],canonicalBits ruler.length expected⟩

/-- Continue with the concrete finite-bit normalization kernel on the
same four reached rails, at heads already moved by the first real seek.
No `normalizeBitMount`: seek, quotient, output copy and cleanup are
charged. The original controller stops in normalize-ready, not reclaim. -/
theorem mountedToomFlatFinishNormalization {B : Type} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout 2} {p : ToomPhysicalPorts 2} {z : ToomRoleStack 2} {first count : Nat}
    {H : first+count=9} {s : FlatBaseBitBank} {acc : List Bool} {ready : FlatBaseBitBank} {bit : Bool} {tail : List Bool}
    (D : FlatDividerAdmissionReceipt bank marks a p z first count H s acc ready bit tail)
    (ruler : List Bool) (W : p (flatDividerRuler a)=⟨[],ruler⟩) (O : p (flatDividerOutput a)=⟨[],[]⟩)
    (F : flatDividerOriginalValue a p<2^ruler.length) :
    ∃ (out : FlatNormalizeState),
      ChargedSegment flatNormalizeTick ⟨.seek,flatDividerFirstMove ready⟩ out [] (8*(bit::tail).length+4*ruler.length+16) ∧
      ChargedSegment (toomFlatTick (by decide : 0 < 2))
        (flatDividerRef bank marks a p z ⟨.seek,⟨[bit],tail⟩,⟨[false],[]⟩⟩)
        (flatNormalizeRef bank marks a p z (finishReady ruler (flatDividerOriginalValue a p)))
        [] (4*(bit::tail).length+2*ruler.length+8) ∧
      FlatNormalizeCompleted out a ruler (flatDividerOriginalValue a p) ∧ FlatNormalizeKeep (flatDividerFirstMove ready) out.board := by
  let entry : FlatNormalizeState := ⟨.seek,flatDividerFirstMove ready⟩
  let stop := finishReady ruler (flatDividerOriginalValue a p)
  have L : entry.board.layout=a := D.before.layout
  have V : NormalizeBitView (flatNormalizeRead entry) (finishAfterFirst bit tail ruler) := by
    have X := D.firstView.ruler
    rw [W] at X
    refine ⟨rfl,?_,?_,?_,?_,⟨rfl,rfl⟩⟩
    · change WordBitView (entry.board.bank (flatSweepAccumulator entry.board.layout)) ⟨[bit],tail⟩
      rw [L]; exact D.firstView.numerator
    · change WordBitView (entry.board.bank (flatDividerScratch entry.board.layout)) ⟨[false],[]⟩
      rw [L]; exact D.firstView.scratch
    · change WordBitView (entry.board.bank (flatDividerRuler entry.board.layout)) ⟨[],ruler⟩
      rw [L]; exact X
    · change WordBitView (entry.board.bank (flatDividerOutput entry.board.layout)) ⟨[],[]⟩
      rw [L]; exact D.firstView.output
  obtain ⟨n,C,E⟩ := finishSuffix bit tail ruler (flatDividerOriginalValue a p) D.unsigned F
  have Ref := finishRefLift bank marks a p z n E
  have RefIn : flatNormalizeRef bank marks a p z (finishAfterFirst bit tail ruler) =
      flatDividerRef bank marks a p z ⟨.seek,⟨[bit],tail⟩,⟨[false],[]⟩⟩ := by
    simp only [flatNormalizeRef,finishAfterFirst,flatDividerRef,W,O]
  rw [RefIn] at Ref
  obtain ⟨m,t,M,Run,Last⟩ := normalizeBitExecute (toomFixedDivisor_pos 2) n _ stop _ V E
  let out := execute flatNormalizeTick m entry
  have P := finishLift m entry
  rw [Run] at P
  have S : flatNormalizeRead out.1=t := congrArg Prod.fst P.1
  have Quiet : out.2=[] := congrArg Prod.snd P.1
  rw [← S] at Last
  have Layout := P.2.layout.trans L
  have N := Last.numerator
  have Q := Last.quotient
  have R := Last.ruler
  have B := Last.output
  change WordBitView (out.1.board.bank (flatSweepAccumulator out.1.board.layout)) ⟨[],[]⟩ at N
  change WordBitView (out.1.board.bank (flatDividerScratch out.1.board.layout)) ⟨[],[]⟩ at Q
  change WordBitView (out.1.board.bank (flatDividerRuler out.1.board.layout)) ⟨[],ruler⟩ at R
  change WordBitView (out.1.board.bank (flatDividerOutput out.1.board.layout))
    ⟨[],canonicalBits ruler.length (flatDividerOriginalValue a p)⟩ at B
  rw [Layout] at N Q R B
  obtain ⟨k,K,RR⟩ := Ref
  exact ⟨out.1,⟨m,by omega,Prod.ext rfl Quiet⟩,⟨k,by omega,RR⟩,
    ⟨Last.phase,N,Q,R,B⟩,P.2⟩

end PrimeFieldTapeLedger.ReducedAddTape
