import FactorizationAlgebra.MountedToomFlatFullReadbackBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private theorem mountedFinishCommon (a : ToomRoleLayout k) (i j : Fin 9) (H : i≠j) :
    a (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) i)) ≠
      a (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) j)) := by
  intro E
  have P := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change toomStackSlots k+toomPointCount k+i.val=toomStackSlots k+toomPointCount k+j.val at P
  exact H (Fin.ext (by omega))

private theorem mountedFinishCommonRaw (a : ToomRoleLayout k) (i : Fin 9) (r : Fin 3) :
    a (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) i)) ≠ a (.inl r) := by
  intro E
  have H := a.injective E
  cases H

private theorem mountedFinishNA (a : ToomRoleLayout k) : flatSignedSweepAccumulator a≠flatFullReadbackScratch a :=
  mountedFinishCommon a 3 5 (by decide)
private theorem mountedFinishNR (a : ToomRoleLayout k) : flatSignedSweepAccumulator a≠flatFullReadbackRuler a :=
  mountedFinishCommon a 3 4 (by decide)
private theorem mountedFinishNO (a : ToomRoleLayout k) : flatSignedSweepAccumulator a≠flatFullReadbackOutput a :=
  mountedFinishCommonRaw a 3 2
private theorem mountedFinishAR (a : ToomRoleLayout k) : flatFullReadbackScratch a≠flatFullReadbackRuler a :=
  mountedFinishCommon a 5 4 (by decide)
private theorem mountedFinishAO (a : ToomRoleLayout k) : flatFullReadbackScratch a≠flatFullReadbackOutput a :=
  mountedFinishCommonRaw a 5 2
private theorem mountedFinishRO (a : ToomRoleLayout k) : flatFullReadbackRuler a≠flatFullReadbackOutput a :=
  mountedFinishCommonRaw a 4 2

structure FlatMountedNormalizeState (k : Nat) where
  phase : NormalizeBitPhase (toomFixedDivisor k)
  board : ToomBaseSixParentBoard k

/-- Read the live fields directly from their physical layout. -/
def flatMountedNormalizeRead (s : FlatMountedNormalizeState k) : NormalizeBitState (toomFixedDivisor k) :=
  let a := s.board.layout
  ⟨s.phase,⟨s.board.bank (flatSignedSweepAccumulator a),s.board.bank (flatFullReadbackScratch a),
    s.board.bank (flatFullReadbackRuler a),s.board.bank (flatFullReadbackOutput a)⟩⟩

private def mountedFinishWrite (s : FlatMountedNormalizeState k) (t : NormalizeBitState (toomFixedDivisor k)) : FlatMountedNormalizeState k :=
  let a := s.board.layout
  ⟨t.phase,{s.board with bank := fun j =>
    if j=flatSignedSweepAccumulator a then t.ports.numerator
    else if j=flatFullReadbackScratch a then t.ports.quotient
    else if j=flatFullReadbackRuler a then t.ports.ruler
    else if j=flatFullReadbackOutput a then t.ports.output else s.board.bank j}⟩

private theorem mountedFinishReadWrite (s : FlatMountedNormalizeState k) (t : NormalizeBitState (toomFixedDivisor k)) :
    flatMountedNormalizeRead (mountedFinishWrite s t)=t := by
  cases t with | mk phase ports =>
  cases ports
  simp only [flatMountedNormalizeRead,mountedFinishWrite,ite_true,ite_false,
    (mountedFinishNA s.board.layout).symm,(mountedFinishNR s.board.layout).symm,(mountedFinishNO s.board.layout).symm,
    (mountedFinishAR s.board.layout).symm,(mountedFinishAO s.board.layout).symm,(mountedFinishRO s.board.layout).symm]

def flatMountedNormalizeTick (s : FlatMountedNormalizeState k) : FlatMountedNormalizeState k × List Bool :=
  let t := normalizeBitTick (toomFixedDivisor_pos k) (flatMountedNormalizeRead s)
  (mountedFinishWrite s t.1,t.2)

structure FlatMountedNormalizeKeep (s t : ToomBaseSixParentBoard k) : Prop where
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  other : ∀ j, j≠flatSignedSweepAccumulator s.layout → j≠flatFullReadbackScratch s.layout →
    j≠flatFullReadbackRuler s.layout → j≠flatFullReadbackOutput s.layout → t.bank j=s.bank j

private theorem mountedFinishLift (n : Nat) (s : FlatMountedNormalizeState k) :
    let t := execute flatMountedNormalizeTick n s
    (flatMountedNormalizeRead t.1,t.2)=execute (normalizeBitTick (toomFixedDivisor_pos k)) n (flatMountedNormalizeRead s) ∧
      FlatMountedNormalizeKeep s.board t.1.board := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    let q := (flatMountedNormalizeTick s).1
    let k := normalizeBitTick (toomFixedDivisor_pos k)
    have H : flatMountedNormalizeRead q=(k (flatMountedNormalizeRead s)).1 := mountedFinishReadWrite _ _
    obtain ⟨E,K⟩ := ih q
    refine ⟨?_,K.layout,K.stack,K.depth,?_⟩
    · simp only [execute.eq_2]
      change (_, (flatMountedNormalizeTick s).2++(execute flatMountedNormalizeTick n q).2) =
        ((execute k n (k (flatMountedNormalizeRead s)).1).1,
          (k (flatMountedNormalizeRead s)).2++(execute k n (k (flatMountedNormalizeRead s)).1).2)
      have V := congrArg Prod.fst E
      have W := congrArg Prod.snd E
      dsimp only at V W
      rw [V,W,H]
      rfl
    · intro j A Q R O
      have K' := K.other j A Q R O
      exact K'.trans (by simp only [q,flatMountedNormalizeTick,mountedFinishWrite,ite_eq_right A,ite_eq_right Q,ite_eq_right R,ite_eq_right O])

/-- The actual global reference wrapper; its ready endpoint is *before*
nonleaf reclamation schedules any other tape motion. -/
def flatMountedNormalizeRef {B : Type} (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (s : ExactDivideState (toomFixedDivisor k)) : ToomFlatState B k :=
  let f := fun j => p (a j)
  let h := toomRolePending f
  let g := toomRolePointBank f
  ⟨.toom (.layer (.live (.readback (.normalize s (flatSignedSweepMantle a p))
    ⟨bank,h.rails,g.left,g.right⟩) (toomRoleParking f) a z)),marks⟩

private def mountedNormDone {d : Nat} : ExactDivideState d → Bool
  | .ready _ _ _ _ => true
  | _ => false

private theorem mountedFinishRefStep {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (s : ExactDivideState (toomFixedDivisor k))
    (H : mountedNormDone s=false) :
    toomFlatTick hk (flatMountedNormalizeRef bank marks a p z s) =
      let q := exactDivideTick (toomFixedDivisor_pos k) s
      (flatMountedNormalizeRef bank marks a p z q.1,q.2) := by
  cases s <;> first | rfl | contradiction

private theorem mountedFinishRefIdle (s : ExactDivideState (toomFixedDivisor k)) (H : mountedNormDone s=true) :
    exactDivideTick (toomFixedDivisor_pos k) s=(s,[]) := by
  cases s <;> first | rfl | contradiction

private theorem mountedFinishRefLift {B : Type} (hk : 0<k) (bank : B) (marks : List Unit) (a : ToomRoleLayout k)
    (p : ToomPhysicalPorts k) (z : ToomRoleStack k) (n : Nat)
    {s t : ExactDivideState (toomFixedDivisor k)} (E : execute (exactDivideTick (toomFixedDivisor_pos k)) n s=(t,[])) :
    ChargedSegment (toomFlatTick hk)
      (flatMountedNormalizeRef bank marks a p z s) (flatMountedNormalizeRef bank marks a p z t) [] n := by
  induction n generalizing s with
  | zero =>
    have R : s=t := congrArg Prod.fst E
    subst t
    exact ⟨0,by omega,rfl⟩
  | succ n ih =>
    by_cases D : mountedNormDone s=true
    · have R (m : Nat) : execute (exactDivideTick (toomFixedDivisor_pos k)) m s=(s,[]) := by
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,mountedFinishRefIdle s D,ih,List.nil_append]
      rw [R] at E
      have X : s=t := congrArg Prod.fst E
      subst t
      exact ⟨0,by omega,rfl⟩
    · have F : mountedNormDone s=false := Bool.eq_false_iff.mpr D
      let q := exactDivideTick (toomFixedDivisor_pos k) s
      have K : (execute (exactDivideTick (toomFixedDivisor_pos k)) n q.1).1=t := congrArg Prod.fst E
      have W : q.2++(execute (exactDivideTick (toomFixedDivisor_pos k)) n q.1).2=[] := congrArg Prod.snd E
      obtain ⟨W₁,W₂⟩ := List.append_eq_nil_iff.mp W
      obtain ⟨c,C,R⟩ := ih (Prod.ext K W₂)
      refine ⟨c+1,by omega,?_⟩
      rw [execute.eq_2,mountedFinishRefStep hk bank marks a p z s F]
      change (((execute (toomFlatTick hk) c (flatMountedNormalizeRef bank marks a p z q.1)).1),
        q.2++(execute (toomFlatTick hk) c (flatMountedNormalizeRef bank marks a p z q.1)).2)=_
      rw [R,W₁]
      rfl

def mountedFinishReady (k : Nat) (ruler : List Bool) (expected : Nat) : ExactDivideState (toomFixedDivisor k) :=
  .ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],ruler⟩ ⟨[],canonicalBits ruler.length expected⟩

def mountedFinishAfterFirst (k : Nat) (bit : Bool) (tail ruler : List Bool) : ExactDivideState (toomFixedDivisor k) :=
  .division ⟨.seek,⟨[bit],tail⟩,⟨[false],[]⟩⟩ ⟨[],ruler⟩ ⟨[],[]⟩

theorem mountedFinishSuffix (k : Nat) (bit : Bool) (tail ruler : List Bool) (expected : Nat)
    (V : represented id (bit::tail)=toomFixedDivisor k*expected) (F : expected<2^ruler.length) :
    ChargedSegment (exactDivideTick (toomFixedDivisor_pos k)) (mountedFinishAfterFirst k bit tail ruler)
      (mountedFinishReady k ruler expected) [] (4*(bit::tail).length+2*ruler.length+8) := by
  obtain ⟨n,N,E⟩ := mountedExactFixedDivide (toomFixedDivisor_pos k) (bit::tail) ruler V F
  cases n with
  | zero =>
    have Z := congrArg Prod.fst E
    contradiction
  | succ n =>
    have I : exactDivideTick (toomFixedDivisor_pos k) (exactDivideInput (toomFixedDivisor k) (bit::tail) ruler) =
        (mountedFinishAfterFirst k bit tail ruler,[]) := rfl
    rw [execute.eq_2,I] at E
    refine ⟨n,by omega,?_⟩
    exact Prod.ext (congrArg Prod.fst E) (congrArg Prod.snd E)

structure FlatMountedNormalizeCompleted (s : FlatMountedNormalizeState k) (a : ToomRoleLayout k)
    (ruler : List Bool) (expected : Nat) : Prop where
  ready : s.phase=.ready
  numerator : WordBitView (s.board.bank (flatSignedSweepAccumulator a)) ⟨[],[]⟩
  scratch : WordBitView (s.board.bank (flatFullReadbackScratch a)) ⟨[],[]⟩
  rulerView : WordBitView (s.board.bank (flatFullReadbackRuler a)) ⟨[],ruler⟩
  output : WordBitView (s.board.bank (flatFullReadbackOutput a)) ⟨[],canonicalBits ruler.length expected⟩

def flatMountedNormalizeProduct (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) : Nat :=
  represented id (p (a (.inl 0))).rest * represented id (p (a (.inl 1))).rest

theorem flatMountedNormalizeFit (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (ruler : List Bool)
    (H : ruler.length=(p (a (.inl 0))).rest.length+(p (a (.inl 1))).rest.length) :
    flatMountedNormalizeProduct a p < 2^ruler.length := by
  unfold flatMountedNormalizeProduct
  rw [H,pow_add]
  exact (Nat.mul_le_mul_right _ (represented_lt id _).le).trans_lt
    (Nat.mul_lt_mul_of_pos_left (represented_lt id _) (Nat.two_pow_pos _))

/-- The arithmetic normalizer operates on the four current physical
pairs, including the already-moved numerator and quotient scratch.
Its own prescribed canonical-output write and scratch erase are timed.
There is no remount, extra result copy, or caller reclaim here. -/
theorem mountedToomFlatNormalizeSameBoard {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {w width : Nat} {s seek first : ToomBaseSixParentBoard k} {bit : Bool} {tail : List Bool}
    (D : FlatFullReadbackReceipt hk bank marks a p z w width s seek first bit tail)
    (C : FlatFullReadbackChildren a p w) (Clean : FlatFullReadbackClean a p)
    (leftWidth : (p (a (.inl 0))).rest.length≤k*w) (rightWidth : (p (a (.inl 1))).rest.length≤k*w)
    (ruler : List Bool) (Ruler : p (flatFullReadbackRuler a)=⟨[],ruler⟩)
    (Width : ruler.length=(p (a (.inl 0))).rest.length+(p (a (.inl 1))).rest.length) :
    ∃ (out : FlatMountedNormalizeState k),
      ChargedSegment flatMountedNormalizeTick ⟨.seek,first⟩ out [] (8*(bit::tail).length+4*ruler.length+16) ∧
      ChargedSegment (toomFlatTick hk)
        (flatFullReadbackRef bank marks a p z ⟨.seek,⟨[bit],tail⟩,⟨[false],[]⟩⟩)
        (flatMountedNormalizeRef bank marks a p z (mountedFinishReady k ruler (flatMountedNormalizeProduct a p)))
        [] (4*(bit::tail).length+2*ruler.length+8) ∧
      FlatMountedNormalizeCompleted out a ruler (flatMountedNormalizeProduct a p) ∧
      FlatMountedNormalizeKeep first out.board := by
  let entry : FlatMountedNormalizeState k := ⟨.seek,first⟩
  let want := flatMountedNormalizeProduct a p
  let stop := mountedFinishReady k ruler want
  have L : entry.board.layout=a := D.firstLayout.trans D.seekView.layout
  have V := D.normalize
  rw [Ruler] at V
  change NormalizeBitView (flatMountedNormalizeRead entry) (mountedFinishAfterFirst k bit tail ruler) at V
  have U : represented id (bit::tail)=toomFixedDivisor k*want :=
    (flatFullReadbackNumeratorValue hk a p w (bit::tail) C leftWidth rightWidth D.full).2
  obtain ⟨n,Cn,E⟩ := mountedFinishSuffix k bit tail ruler want U (flatMountedNormalizeFit a p ruler Width)
  have Ref := mountedFinishRefLift hk bank marks a p z n E
  have RefIn : flatMountedNormalizeRef bank marks a p z (mountedFinishAfterFirst k bit tail ruler) =
      flatFullReadbackRef bank marks a p z ⟨.seek,⟨[bit],tail⟩,⟨[false],[]⟩⟩ := by
    simp only [flatMountedNormalizeRef,mountedFinishAfterFirst,flatFullReadbackRef,Ruler,Clean.output]
  rw [RefIn] at Ref
  obtain ⟨m,t,M,Run,Last⟩ := normalizeBitExecute (toomFixedDivisor_pos k) n _ stop _ V E
  let out := execute flatMountedNormalizeTick m entry
  have P := mountedFinishLift m entry
  rw [Run] at P
  have S : flatMountedNormalizeRead out.1=t := congrArg Prod.fst P.1
  have Quiet : out.2=[] := congrArg Prod.snd P.1
  rw [← S] at Last
  have Layout := P.2.layout.trans L
  have N := Last.numerator
  have Q := Last.quotient
  have R := Last.ruler
  have B := Last.output
  change WordBitView (out.1.board.bank (flatSignedSweepAccumulator out.1.board.layout)) ⟨[],[]⟩ at N
  change WordBitView (out.1.board.bank (flatFullReadbackScratch out.1.board.layout)) ⟨[],[]⟩ at Q
  change WordBitView (out.1.board.bank (flatFullReadbackRuler out.1.board.layout)) ⟨[],ruler⟩ at R
  change WordBitView (out.1.board.bank (flatFullReadbackOutput out.1.board.layout))
    ⟨[],canonicalBits ruler.length want⟩ at B
  rw [Layout] at N Q R B
  obtain ⟨c,C,RR⟩ := Ref
  exact ⟨out.1,⟨m,by omega,Prod.ext rfl Quiet⟩,⟨c,by omega,RR⟩,⟨Last.phase,N,Q,R,B⟩,P.2⟩

private theorem mountedFinishArchiveCommon (a : ToomRoleLayout k) (j : Fin 9) :
    let common := a (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) j))
    (∀ i, flatSignedSweepSample a i≠common) ∧ (∀ r, flatSignedSweepDelay a r≠common) := by
  intro common
  constructor
  · intro i Eq
    have H := congrArg Fin.val (Sum.inr.inj (a.injective Eq))
    change i.val+2*toomPointCount k=toomStackSlots k+toomPointCount k+j.val at H
    have I := i.isLt
    unfold toomStackSlots at H
    omega
  · intro r Eq
    have H := congrArg Fin.val (Sum.inr.inj (a.injective Eq))
    change toomStackSlots k+r.val=toomStackSlots k+toomPointCount k+j.val at H
    have R := r.isLt
    omega

/-- Only the four working pairs are active in normalization. Compose
their complement's literal equality with the authentic archive receipt. -/
theorem flatMountedNormalizeArchives {B : Type} {k : Nat} {hk : 0<k} {bank : B} {marks : List Unit}
    {a : ToomRoleLayout k} {p : ToomPhysicalPorts k} {z : ToomRoleStack k}
    {w width : Nat} {s seek first out : ToomBaseSixParentBoard k} {bit : Bool} {tail : List Bool}
    (D : FlatFullReadbackReceipt hk bank marks a p z w width s seek first bit tail)
    (K : FlatMountedNormalizeKeep first out) :
    (∀ i, WordBitView (out.bank (flatSignedSweepSample out.layout i)) ((flatSignedSweepMantle a p).samples i)) ∧
    (∀ j, WordBitView (out.bank (flatSignedSweepDelay out.layout j)) ((flatSignedSweepMantle a p).delays j)) ∧
    (∀ r : Fin 2, out.bank (a (.inl (Fin.castAdd 1 r)))=s.bank (a (.inl (Fin.castAdd 1 r)))) := by
  have Layout := D.firstLayout.trans D.seekView.layout
  have L := K.layout.trans Layout
  have Other := K.other
  rw [Layout] at Other
  obtain ⟨S,T,U⟩ := flatFullReadbackArchives D
  refine ⟨?_,?_,?_⟩
  · intro i
    have N : flatSignedSweepSample a i≠flatSignedSweepAccumulator a := (mountedFinishArchiveCommon a 3).1 i
    have Q : flatSignedSweepSample a i≠flatFullReadbackScratch a := (mountedFinishArchiveCommon a 5).1 i
    have R : flatSignedSweepSample a i≠flatFullReadbackRuler a := (mountedFinishArchiveCommon a 4).1 i
    have O : flatSignedSweepSample a i≠flatFullReadbackOutput a := by
      intro Eq
      have H := a.injective Eq
      cases H
    have W := S i
    rw [Layout] at W
    rw [L,Other _ N Q R O]
    exact W
  · intro j
    have N : flatSignedSweepDelay a j≠flatSignedSweepAccumulator a := (mountedFinishArchiveCommon a 3).2 j
    have Q : flatSignedSweepDelay a j≠flatFullReadbackScratch a := (mountedFinishArchiveCommon a 5).2 j
    have R : flatSignedSweepDelay a j≠flatFullReadbackRuler a := (mountedFinishArchiveCommon a 4).2 j
    have O : flatSignedSweepDelay a j≠flatFullReadbackOutput a := by
      intro Eq
      have H := a.injective Eq
      cases H
    have W := T j
    rw [Layout] at W
    rw [L,Other _ N Q R O]
    exact W
  · intro r
    let x := a (.inl (Fin.castAdd 1 r))
    have N : x≠flatSignedSweepAccumulator a := (mountedFinishCommonRaw a 3 _).symm
    have Q : x≠flatFullReadbackScratch a := (mountedFinishCommonRaw a 5 _).symm
    have R : x≠flatFullReadbackRuler a := (mountedFinishCommonRaw a 4 _).symm
    have O : x≠flatFullReadbackOutput a := by
      intro Eq
      have H := congrArg Fin.val (Sum.inl.inj (a.injective Eq))
      change r.val=2 at H
      have K := r.isLt
      omega
    exact (Other x N Q R O).trans (U r)

end PrimeFieldTapeLedger.ReducedAddTape
