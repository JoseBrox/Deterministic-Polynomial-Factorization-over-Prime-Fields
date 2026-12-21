import FactorizationAlgebra.MountedToomFlatBaseSeedBits

namespace PrimeFieldTapeLedger.ReducedAddTape

structure FlatBaseAddOneBits where
  phase : SignedBitPhase 1
  board : FlatBaseBitBank

def flatBaseSeedChoose (s : FlatBaseSeedBits) : Option FlatBaseBitBank :=
  match s.phase with | .ready => some s.board | _ => none

/-- This receipt follows the real true-bit branch, not by substituting
a read bit supplied by its proof. The other branch is outside scope. -/
def flatBaseChooseOne (s : FlatBaseBitBank) : Option FlatBaseAddOneBits :=
  if (flatBaseCell s 1 false).current && (flatBaseCell s 1 true).current then
    some ⟨.scan (fixedCarryZero 1),flatBaseInstall s (fun j =>
      if j=1 then some (wordBitKeep (flatBaseCell s 1) .right) else none)⟩
  else none

def flatBaseAddOneRead (s : FlatBaseAddOneBits) : SignedBitState 1 :=
  ⟨s.phase,⟨flatBaseCell s.board 3,flatBaseCell s.board 5,flatBaseCell s.board 0⟩⟩

private def baseAddOneWrite (p : SignedBitPorts BaseBitPair) (i : Fin 6) : Option BaseBitPair :=
  match i.val with | 0 => some p.sample | 3 => some p.accumulator | 5 => some p.delay | _ => none

def flatBaseAddOneTick (s : FlatBaseAddOneBits) : FlatBaseAddOneBits × List Bool :=
  let v := signedBitTick (flatBaseAddOneRead s)
  (⟨v.1.phase,flatBaseInstall s.board (baseAddOneWrite v.1.ports)⟩,v.2)

private theorem flatBaseAddOneReadTick (s : FlatBaseAddOneBits) :
    flatBaseAddOneRead (flatBaseAddOneTick s).1=(signedBitTick (flatBaseAddOneRead s)).1 := by
  unfold flatBaseAddOneRead flatBaseAddOneTick
  simp only [flatBaseInstallCell,baseAddOneWrite]
  rfl

private theorem flatBaseAddOneLift (n : Nat) (s : FlatBaseAddOneBits) :
    let out := (execute flatBaseAddOneTick n s).1
    execute signedBitTick n (flatBaseAddOneRead s)=(flatBaseAddOneRead out,[]) ∧
    (execute flatBaseAddOneTick n s).2=[] ∧
    out.board.layout=s.board.layout ∧ out.board.stack=s.board.stack ∧ out.board.depth=s.board.depth ∧
    flatBaseCell out.board 1=flatBaseCell s.board 1 ∧ flatBaseCell out.board 2=flatBaseCell s.board 2 ∧
    flatBaseCell out.board 4=flatBaseCell s.board 4 ∧
    (∀ x, (∀ i, x ≠ flatBaseRole s.board.layout i) → out.board.bank x=s.board.bank x) := by
  induction n generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    intro out
    let u := (flatBaseAddOneTick s).1
    obtain ⟨T,E,L,S,D,P,Q,R,O⟩ := ih u
    have U : (flatBaseAddOneTick s).2=[] := rfl
    have V : (signedBitTick (flatBaseAddOneRead s)).2=[] := U
    have J : flatBaseAddOneTick s=(u,[]) := Prod.ext rfl U
    have H : signedBitTick (flatBaseAddOneRead s)=(flatBaseAddOneRead u,[]) :=
      Prod.ext (flatBaseAddOneReadTick s).symm V
    refine ⟨?_,?_,L,S,D,?_,?_,?_,?_⟩
    · rw [execute.eq_2,H]
      change ((execute signedBitTick n (flatBaseAddOneRead u)).1,
        []++(execute signedBitTick n (flatBaseAddOneRead u)).2) = _
      rw [T]
      rfl
    · rw [execute.eq_2,J]
      change []++(execute flatBaseAddOneTick n u).2 = []
      rw [E]
      rfl
    · change flatBaseCell (execute flatBaseAddOneTick n u).1.board 1 = _
      rw [P]
      exact flatBaseInstallCell s.board _ 1
    · change flatBaseCell (execute flatBaseAddOneTick n u).1.board 2 = _
      rw [Q]
      exact flatBaseInstallCell s.board _ 2
    · change flatBaseCell (execute flatBaseAddOneTick n u).1.board 4 = _
      rw [R]
      exact flatBaseInstallCell s.board _ 4
    · intro x H
      change (execute flatBaseAddOneTick n u).1.board.bank x=_
      exact (O x H).trans (flatBaseInstallOther s.board _ x H)

inductive FlatBaseDelayPhase where
  | seek | back | probe | ready

structure FlatBaseDelayBits where
  phase : FlatBaseDelayPhase
  board : FlatBaseBitBank

def flatBaseDelayEnter (s : FlatBaseAddOneBits) : Option FlatBaseDelayBits :=
  match s.phase with | .ready => some ⟨.seek,s.board⟩ | _ => none

def flatBaseDelayLeave (s : FlatBaseDelayBits) : Option FlatBaseBitBank :=
  match s.phase with | .ready => some s.board | _ => none

private def flatBaseDelayWrite (s : FlatBaseBitBank) (p : BaseBitPair) : FlatBaseBitBank :=
  flatBaseInstall s (fun i => if i=5 then some p else none)

private theorem flatBaseDelayCell (s : FlatBaseBitBank) (p : BaseBitPair) :
    flatBaseCell (flatBaseDelayWrite s p) 5=p := by
  rw [flatBaseDelayWrite,flatBaseInstallCell]
  rfl

def flatBaseDelayTick (s : FlatBaseDelayBits) : FlatBaseDelayBits × List Bool :=
  let p := flatBaseCell s.board 5
  ((match s.phase with
    | .seek => if (p false).current then
        ⟨.seek,flatBaseDelayWrite s.board (wordBitKeep p .right)⟩
      else ⟨.back,flatBaseDelayWrite s.board (wordBitMove p (wordBitCode true) .right)⟩
    | .back => ⟨.probe,flatBaseDelayWrite s.board (wordBitKeep p .left)⟩
    | .probe => if (p false).current then ⟨.back,s.board⟩
        else ⟨.ready,flatBaseDelayWrite s.board (wordBitKeep p .right)⟩
    | .ready => s),[])

private theorem flatBaseFirstDelayBits (s : FlatBaseBitBank)
    (H : WordBitView (flatBaseCell s 5) ⟨[],[]⟩) :
    ∃ t, execute flatBaseDelayTick 5 ⟨.seek,s⟩=(⟨.ready,t⟩,[]) ∧
      WordBitView (flatBaseCell t 5) ⟨[],[true]⟩ ∧
      t.layout=s.layout ∧ t.stack=s.stack ∧ t.depth=s.depth ∧
      (∀ j, j ≠ 5 → flatBaseCell t j=flatBaseCell s j) ∧
      (∀ x, (∀ i, x ≠ flatBaseRole s.layout i) → t.bank x=s.bank x) := by
  let p := flatBaseCell s 5
  let a := flatBaseDelayWrite s (wordBitMove p (wordBitCode true) .right)
  let b := flatBaseDelayWrite a (wordBitKeep (flatBaseCell a 5) .left)
  let c := flatBaseDelayWrite b (wordBitKeep (flatBaseCell b 5) .left)
  let d := flatBaseDelayWrite c (wordBitKeep (flatBaseCell c 5) .right)
  have A : WordBitView (flatBaseCell a 5) ⟨[true],[]⟩ := by
    rw [show flatBaseCell a 5=wordBitMove p (wordBitCode true) .right from flatBaseDelayCell _ _]
    exact wordBitView_writeRight _ _ _ H
  have B : WordBitView (flatBaseCell b 5) ⟨[],[true]⟩ := by
    rw [show flatBaseCell b 5=wordBitKeep (flatBaseCell a 5) .left from flatBaseDelayCell _ _]
    exact wordBitView_moveLeft _ _ _ _ A
  have C : (flatBaseCell c 5 false).current=false := by
    rw [show flatBaseCell c 5=wordBitKeep (flatBaseCell b 5) .left from flatBaseDelayCell _ _]
    exact congrFun (wordBitView_probeEmpty _ _ B) false
  have D : WordBitView (flatBaseCell d 5) ⟨[],[true]⟩ := by
    rw [show flatBaseCell d 5=wordBitKeep (flatBaseCell c 5) .right from flatBaseDelayCell _ _,
      show flatBaseCell c 5=wordBitKeep (flatBaseCell b 5) .left from flatBaseDelayCell _ _]
    exact wordBitView_restoreEmpty _ _ B
  have H0 : (flatBaseCell s 5 false).current=false := H.current false
  have H1 : (flatBaseCell b 5 false).current=true := B.current false
  have K₁ : flatBaseDelayTick ⟨.seek,s⟩=(⟨.back,a⟩,[]) := by simp only [flatBaseDelayTick,H0,Bool.false_eq_true,ite_false,p,a]
  have K₂ : flatBaseDelayTick ⟨.back,a⟩=(⟨.probe,b⟩,[]) := rfl
  have K₃ : flatBaseDelayTick ⟨.probe,b⟩=(⟨.back,b⟩,[]) := by simp only [flatBaseDelayTick,H1,ite_true]
  have K₄ : flatBaseDelayTick ⟨.back,b⟩=(⟨.probe,c⟩,[]) := rfl
  have K₅ : flatBaseDelayTick ⟨.probe,c⟩=(⟨.ready,d⟩,[]) := by simp only [flatBaseDelayTick,C,Bool.false_eq_true,ite_false,d]
  have Keep (u : FlatBaseBitBank) (v : BaseBitPair) (j : Fin 6) (J : j≠5) :
      flatBaseCell (flatBaseDelayWrite u v) j=flatBaseCell u j := by
    rw [flatBaseDelayWrite,flatBaseInstallCell,ite_eq_right J]
    rfl
  refine ⟨d,by simp only [execute.eq_2,execute.eq_1,K₁,K₂,K₃,K₄,K₅,List.nil_append],D,rfl,rfl,rfl,?_,?_⟩
  · intro j J
    exact (Keep c _ j J).trans ((Keep b _ j J).trans ((Keep a _ j J).trans (Keep s _ j J)))
  · intro x X
    exact (flatBaseInstallOther c _ x X).trans ((flatBaseInstallOther b _ x X).trans
      ((flatBaseInstallOther a _ x X).trans (flatBaseInstallOther s _ x X)))

def flatBaseEnterSeed (s : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) : Option FlatBaseSeedBits :=
  match s.phase with
  | .issued true => some ⟨.left,⟨s.layout,s.bank,s.stack,s.depth⟩⟩
  | _ => none

private theorem baseRowCanonZero (n : Nat) : canonicalBits n 0 = List.replicate n false := by
  have H (t : Nat) : represented id (List.replicate t false) = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [List.replicate_succ,represented,ih,bitN]
  apply sameBits
  · rw [canonicalBits_length,List.length_replicate]
  · unfold canonicalBits
    rw [represented_map,H]
    exact (encode_read n 0 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem baseRowCanonical (n x : Nat) (r : List Bool) (fit : x < 2^n)
    (L : r.length=n+1) (V : signedWordValue r=(x:Int)) :
    r=canonicalBits (n+1) x := by
  have P : 0 ≤ signedWordValue r := by rw [V]; exact Int.natCast_nonneg _
  have E : represented id r=x := by exact_mod_cast (signedWordNonnegative r P).symm.trans V
  have Small := fit.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega : n ≤ n+1))
  apply sameBits
  · rw [L,canonicalBits_length]
  · rw [E]
    unfold canonicalBits
    rw [represented_map]
    exact (encode_read (n+1) x 0 0 Small (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1.symm

def flatBaseFirstRowPhysicalBudget (X Y : Nat) : Nat :=
  let n := X+Y
  2*(2*n+4)+2+2*(2*(n+1)+2)+1+5+1

def flatBaseFirstRowReferenceBudget (X Y : Nat) : Nat := (2*(X+Y)+5)+(2*(X+Y)+10)

private def baseRef {B : Type} (h : ToomCutoffHold B 2) (left : WordHead) (marks : List Unit)
    (live : SchoolbookProductState) : ToomFlatState B 2 :=
  let s := (mountedToomRoleBase B 2).enter (flatCutoffPorts h left) h.layout h.stack
  ⟨.base {s with live := live},marks⟩

private def baseRefDone : SchoolbookProductState → Bool
  | .ready _ => true
  | _ => false

private theorem baseRefTick {B : Type} (h : ToomCutoffHold B 2) (left : WordHead) (marks : List Unit)
    (s : SchoolbookProductState) (N : baseRefDone s=false) :
    toomFlatTick (by decide : 0 < 2) (baseRef h left marks s) =
      let z := schoolbookProductTick s
      (baseRef h left marks z.1,z.2) := by
  cases s <;> first | rfl | contradiction

private theorem baseRefLift {B : Type} (h : ToomCutoffHold B 2) (left : WordHead) (marks : List Unit)
    (n : Nat) (s t : SchoolbookProductState) (E : execute schoolbookProductTick n s=(t,[]))
    (N : baseRefDone t=false) :
    execute (toomFlatTick (by decide : 0 < 2)) n (baseRef h left marks s)=(baseRef h left marks t,[]) := by
  induction n generalizing s with
  | zero =>
    have H : s=t := congrArg Prod.fst E
    subst t
    rfl
  | succ n ih =>
    have P : baseRefDone s=false := by
      cases s <;> try rfl
      rename_i p
      have K (m : Nat) : execute schoolbookProductTick m (.ready p) = (.ready p,[]) := by
        induction m with
        | zero => rfl
        | succ m hm => simp only [execute.eq_2,schoolbookProductTick,hm,List.nil_append]
      have J : SchoolbookProductState.ready p=t := congrArg Prod.fst ((K (n+1)).symm.trans E)
      rw [← J] at N
      contradiction
    have H := congrArg Prod.fst E
    have J := congrArg Prod.snd E
    rw [execute.eq_2] at H J
    have T : execute schoolbookProductTick n (schoolbookProductTick s).1=(t,[]) :=
      Prod.ext H (List.append_eq_nil_iff.mp J).2
    rw [execute.eq_2,baseRefTick h left marks s P]
    change ((execute (toomFlatTick (by decide : 0 < 2)) n (baseRef h left marks (schoolbookProductTick s).1)).1,
      (schoolbookProductTick s).2++
        (execute (toomFlatTick (by decide : 0 < 2)) n (baseRef h left marks (schoolbookProductTick s).1)).2) = _
    rw [ih _ T,(List.append_eq_nil_iff.mp J).1]
    rfl

def flatBaseFirstRowRef {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit) (xs ys : List Bool) :
    ToomFlatState B 2 :=
  let n := xs.length+(true::ys).length
  baseRef h ⟨[],xs⟩ marks (.choose ⟨[],xs⟩ ⟨[true],ys⟩ ⟨[],canonicalBits (n+1) (represented id xs)⟩
    ⟨[],List.replicate n true⟩ ⟨[],[true]⟩ ⟨[],[]⟩)

theorem flatBaseFirstRowReference {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit) (xs ys : List Bool)
    (Loan : h.bank.2=toomRoleBlankLoans 2) (Right : h.right=⟨[],true::ys⟩) (Out : h.product=⟨[],[]⟩) :
    ChargedSegment (toomFlatTick (by decide : 0 < 2))
      ⟨flatCutoffHeir (by decide) h ⟨[],xs⟩ true,marks⟩ (flatBaseFirstRowRef h marks xs ys)
      [] (flatBaseFirstRowReferenceBudget xs.length (true::ys).length) := by
  let n := xs.length+(true::ys).length
  let blank : WordHead := ⟨[],[]⟩
  let start := schoolbookProductEnter ⟨blankSchoolbookWork,⟨[],xs⟩,⟨[],true::ys⟩,blank⟩
  let middle := SchoolbookProductState.choose ⟨[],xs⟩ ⟨[],true::ys⟩ ⟨[],List.replicate (n+1) false⟩
    ⟨[],List.replicate n true⟩ blank blank
  let stop := SchoolbookProductState.choose ⟨[],xs⟩ ⟨[true],ys⟩ ⟨[],canonicalBits (n+1) (represented id xs)⟩
    ⟨[],List.replicate n true⟩ ⟨[],[true]⟩ blank
  let done (s : SchoolbookSeed) : Bool := match s.phase with | .ready => true | _ => false
  have A := toomChargedRoute schoolbookSeedTick schoolbookProductTick done
    (fun s => .seed s blank blank) (fun s => .choose s.left s.right s.acc s.ruler blank blank)
    (by intro s H; rcases s with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction)
    (by intro s H; rcases s with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction)
    (by intro s H; rcases s with ⟨p,_,_,_,_⟩; cases p <;> first | rfl | contradiction)
    (mountedSchoolbookSeed xs (true::ys)) rfl
  have A' : ChargedSegment schoolbookProductTick start middle [] (2*n+5) := A
  have R := mountedSchoolbookRow xs [] ys true (true::ys).length blank
    (by simp only [List.length_nil,Nat.zero_add])
  change ChargedSegment schoolbookProductTick
    (.choose ⟨[],xs⟩ ⟨[],true::ys⟩ ⟨[],canonicalBits (n+1) 0⟩ ⟨[],List.replicate n true⟩ blank blank)
    (.choose ⟨[],xs⟩ ⟨[true],ys⟩ ⟨[],canonicalBits (n+1) (represented id xs*1)⟩
      ⟨[],List.replicate n true⟩ ⟨[],[true]⟩ blank) [] (2*n+10) at R
  rw [baseRowCanonZero,Nat.mul_one] at R
  have R' : ChargedSegment schoolbookProductTick middle stop [] (2*n+10) := R
  obtain ⟨m,M,E⟩ := A'.join R'
  have Eq : baseRef h ⟨[],xs⟩ marks start = ⟨flatCutoffHeir (by decide) h ⟨[],xs⟩ true,marks⟩ := by
    unfold baseRef flatCutoffHeir flatCutoffPorts
    rw [ite_eq_left rfl]
    simp only [mountedToomRoleBase]
    rw [Loan,Right,Out]
    rfl
  have F := baseRefLift h ⟨[],xs⟩ marks m start stop E rfl
  rw [Eq] at F
  exact ⟨m,M,F⟩


private def baseBoardAt (s : FlatCutoffBitState 2 (toomRecursiveCutoff 2)) : FlatBaseBitBank :=
  ⟨s.layout,s.bank,s.stack,s.depth⟩

structure FlatBaseFirstRowTrace where
  seedIn : FlatBaseSeedBits
  seeded : FlatBaseSeedBits
  addIn : FlatBaseAddOneBits
  added : FlatBaseAddOneBits
  after : FlatBaseBitBank

structure FlatBaseFirstRowReceipt {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys : List Bool) (start : FlatCutoffBitState 2 (toomRecursiveCutoff 2))
    (t : FlatBaseFirstRowTrace) : Prop where
  enter : flatBaseEnterSeed start=some t.seedIn
  originalBank : t.seedIn.board=baseBoardAt start
  seedRun : ChargedSegment flatBaseSeedBitTick t.seedIn t.seeded [] (2*(2*(xs.length+(true::ys).length)+4))
  seedGate : flatBaseSeedChoose t.seeded=some t.seeded.board
  choose : flatBaseChooseOne t.seeded.board=some t.addIn
  consumed : WordBitView (flatBaseCell t.addIn.board 1) ⟨[true],ys⟩
  addRun : ChargedSegment flatBaseAddOneTick t.addIn t.added [] (2*(2*(xs.length+(true::ys).length+1)+2))
  delayGate : flatBaseDelayEnter t.added=some ⟨.seek,t.added.board⟩
  delayRun : execute flatBaseDelayTick 5 ⟨.seek,t.added.board⟩=(⟨.ready,t.after⟩,[])
  nextChoose : flatBaseDelayLeave ⟨.ready,t.after⟩=some t.after
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    ⟨flatCutoffHeir (by decide) h ⟨[],xs⟩ true,marks⟩ (flatBaseFirstRowRef h marks xs ys)
    [] (flatBaseFirstRowReferenceBudget xs.length (true::ys).length)
  keepLayout : t.after.layout=start.layout
  keepStack : t.after.stack=start.stack
  keepDepth : t.after.depth=start.depth
  other : ∀ x, (∀ j, x ≠ flatBaseRole start.layout j) → t.after.bank x=start.bank x
  leftView : WordBitView (flatBaseCell t.after 0) ⟨[],xs⟩
  rightView : WordBitView (flatBaseCell t.after 1) ⟨[true],ys⟩
  outputSame : flatBaseCell t.after 2=flatBaseCell (baseBoardAt start) 2
  outputView : WordBitView (flatBaseCell t.after 2) ⟨[],[]⟩
  accumulator : WordBitView (flatBaseCell t.after 3)
    ⟨[],canonicalBits (xs.length+(true::ys).length+1) (represented id xs)⟩
  rulerView : WordBitView (flatBaseCell t.after 4) ⟨[],List.replicate (xs.length+(true::ys).length) true⟩
  delayView : WordBitView (flatBaseCell t.after 5) ⟨[],[true]⟩

/-- Seed and finish the physically issued first true-bit row of the
actual base schoolbook multiplier. The result remains on the original
accumulator pair; the raw output has not yet been written. The next
choose has consumed exactly one real right bit and one shift marker. -/
theorem mountedToomFlatBaseFirstRowBits {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ys : List Bool) (s : FlatCutoffBitState 2 (toomRecursiveCutoff 2))
    (At : s.phase = .issued true) (Lay : s.layout=h.layout)
    (W : ∀ x, WordBitView (s.bank x) (flatCutoffWords h ⟨[],xs⟩ x))
    (Loan : h.bank.2=toomRoleBlankLoans 2) (Right : h.right=⟨[],true::ys⟩) (Out : h.product=⟨[],[]⟩) :
    ∃ t, FlatBaseFirstRowReceipt h marks xs ys s t := by
  let n := xs.length+(true::ys).length
  let seed : FlatBaseSeedBits := ⟨.left,baseBoardAt s⟩
  have E : flatBaseEnterSeed s=some seed := by unfold flatBaseEnterSeed; rw [At]; rfl
  have X : WordBitView (flatBaseCell seed.board 0) ⟨[],xs⟩ := by
    change WordBitView (s.bank (s.layout (.inl 0))) _
    rw [Lay]
    have V := W (h.layout (.inl 0))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    exact V
  have Y : WordBitView (flatBaseCell seed.board 1) ⟨[],true::ys⟩ := by
    change WordBitView (s.bank (s.layout (.inl 1))) _
    rw [Lay]
    have V := W (h.layout (.inl 1))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    change WordBitView _ h.right at V
    rw [Right] at V
    exact V
  have O : WordBitView (flatBaseCell seed.board 2) ⟨[],[]⟩ := by
    change WordBitView (s.bank (s.layout (.inl 2))) _
    rw [Lay]
    have V := W (h.layout (.inl 2))
    simp only [flatCutoffWords,routeToomPhysical,Equiv.symm_apply_apply,Sum.elim_inl] at V
    change WordBitView _ h.product at V
    rw [Out] at V
    exact V
  have Blank (j : Fin 3) : WordBitView (s.bank (s.layout (toomRolePark j))) ⟨[],[]⟩ := by
    rw [Lay]
    have V := W (h.layout (toomRolePark j))
    simp only [flatCutoffWords,routeToomPhysical,toomRolePark,Equiv.symm_apply_apply,Loan] at V
    exact V
  obtain ⟨seeded,Seed,SPhase,SX,SY,SA,SR,SL,SS,SD,SO,ST,SU⟩ :=
    mountedToomFlatBaseSeedBits seed xs (true::ys) rfl X Y (Blank 0) (Blank 1)
  have SeedGate : flatBaseSeedChoose seeded=some seeded.board := by unfold flatBaseSeedChoose; rw [SPhase]
  let assigned := fun j : Fin 6 => if j=1 then some (wordBitKeep (flatBaseCell seeded.board 1) .right) else none
  let add : FlatBaseAddOneBits := ⟨.scan (fixedCarryZero 1),flatBaseInstall seeded.board assigned⟩
  have Choose : flatBaseChooseOne seeded.board=some add := by
    have H₀ : (flatBaseCell seeded.board 1 false).current=true := SY.current false
    have H₁ : (flatBaseCell seeded.board 1 true).current=true := SY.current true
    unfold flatBaseChooseOne
    rw [H₀,H₁]
    rfl
  have C₁ : WordBitView (flatBaseCell add.board 1) ⟨[true],ys⟩ := by
    change WordBitView (flatBaseCell (flatBaseInstall seeded.board assigned) 1) _
    rw [flatBaseInstallCell]
    exact wordBitView_gather _ _ _ _ SY
  have C (j : Fin 6) (N : j≠1) : flatBaseCell add.board j = flatBaseCell seeded.board j := by
    change flatBaseCell (flatBaseInstall seeded.board assigned) j=_
    rw [flatBaseInstallCell,show assigned j=none from ite_eq_right N]
    rfl
  let acc := List.replicate (n+1) false
  let v := represented id xs
  have V : SignedBitView (flatBaseAddOneRead add) (fixedContributionInput 1 acc [] xs) := by
    refine ⟨rfl,?_,?_,?_⟩
    · change WordBitView (flatBaseCell add.board 3) _
      rw [C 3 (by decide)]
      exact SA
    · change WordBitView (flatBaseCell add.board 5) _
      rw [C 5 (by decide),ST]
      exact Blank 2
    · change WordBitView (flatBaseCell add.board 0) _
      rw [C 0 (by decide)]
      exact SX
  have Len : acc.length=n+1 := List.length_replicate
  have Fit : v < 2^n :=
    (represented_lt id xs).trans_le (Nat.pow_le_pow_right (by decide) (by change xs.length ≤ xs.length+(true::ys).length; omega))
  have Value : signedWordValue acc+1*(represented id xs:Int)*2^(([] : List Bool).length) = (v:Int) := by
    simp only [acc,signedZeroBits,List.length_nil,pow_zero,Int.one_mul,Int.mul_one,Int.zero_add,v]
  have Pos : 0 < acc.length := by rw [Len]; omega
  have Space : ([] : List Bool).length+xs.length ≤ acc.length := by rw [Len]; simp only [List.length_nil,Nat.zero_add,n]; omega
  have Low : -((2:Int)^(acc.length-1)) ≤ signedWordValue acc+1*(represented id xs:Int)*2^(([] : List Bool).length) := by
    rw [Value]
    have Z : 0 ≤ (2:Int)^(acc.length-1) := by positivity
    exact (by omega : -((2:Int)^(acc.length-1)) ≤ 0).trans (Int.natCast_nonneg _)
  have High : signedWordValue acc+1*(represented id xs:Int)*2^(([] : List Bool).length) <
      (2:Int)^(acc.length-1) := by
    rw [Value,Len,Nat.add_sub_cancel]
    exact_mod_cast Fit
  obtain ⟨res,ResL,ResV,Run⟩ := mountedSignedContribution 1 acc [] xs Pos Space Low High
  obtain ⟨m,z,M,Z,End⟩ := signedBitExecute _ _ _ _ V Run
  let added := (execute flatBaseAddOneTick m add).1
  obtain ⟨T,TE,TL,TS,TD,TR,TO,TW,TK⟩ := flatBaseAddOneLift m add
  rw [Z] at T
  have G : z=flatBaseAddOneRead added := congrArg Prod.fst T
  rw [G] at End
  rw [Len] at M ResL
  rw [Value] at ResV
  have Res : res=canonicalBits (n+1) v := baseRowCanonical n v res Fit ResL ResV
  have DelayGate : flatBaseDelayEnter added=some ⟨.seek,added.board⟩ := by
    have P : added.phase=.ready := End.phase
    unfold flatBaseDelayEnter
    rw [P]
  obtain ⟨after,Delay,DelayV,DL,DS,DD,DK,DO⟩ :=
    flatBaseFirstDelayBits added.board (by exact End.delay)
  have Layout : add.board.layout=seed.board.layout := SL
  have Stack : add.board.stack=seed.board.stack := SS
  have Depth : add.board.depth=seed.board.depth := SD
  have Keep (x : ToomGlobalRole 2) (H : ∀ j, x ≠ flatBaseRole s.layout j) : after.bank x=s.bank x := by
    have O₀ : add.board.bank x=seeded.board.bank x := flatBaseInstallOther seeded.board assigned x (by rw [SL]; exact H)
    have O₁ := TK x (by rw [Layout]; exact H)
    have O₂ := DO x (by rw [TL,Layout]; exact H)
    exact O₂.trans (O₁.trans (O₀.trans (SU x H)))
  have Left : WordBitView (flatBaseCell after 0) ⟨[],xs⟩ := by rw [DK 0 (by decide)]; exact End.sample
  have RightAfter : WordBitView (flatBaseCell after 1) ⟨[true],ys⟩ := by rw [DK 1 (by decide),TR]; exact C₁
  have OutSame : flatBaseCell after 2=flatBaseCell (baseBoardAt s) 2 := by rw [DK 2 (by decide),TO,C 2 (by decide),SO]
  have Acc : WordBitView (flatBaseCell after 3) ⟨[],canonicalBits (n+1) v⟩ := by
    rw [DK 3 (by decide),← Res]
    exact End.accumulator
  have Ruler : WordBitView (flatBaseCell after 4) ⟨[],List.replicate n true⟩ := by
    rw [DK 4 (by decide),TW,C 4 (by decide)]
    exact SR
  refine ⟨⟨seed,seeded,add,added,after⟩,⟨E,rfl,Seed,SeedGate,Choose,C₁,⟨m,M,Prod.ext rfl TE⟩,
    DelayGate,Delay,rfl,flatBaseFirstRowReference h marks xs ys Loan Right Out,
    DL.trans (TL.trans Layout),DS.trans (TS.trans Stack),DD.trans (TD.trans Depth),Keep,Left,RightAfter,OutSame,
    ?_,Acc,Ruler,DelayV⟩⟩
  rw [OutSame]
  exact O

end PrimeFieldTapeLedger.ReducedAddTape
