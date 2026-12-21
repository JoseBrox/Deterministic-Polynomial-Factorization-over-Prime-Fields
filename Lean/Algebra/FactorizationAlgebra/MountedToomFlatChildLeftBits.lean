import FactorizationAlgebra.MountedToomFlatChildPrepBits
import FactorizationAlgebra.MountedToomFlatLeftExitBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private theorem childLeftCanonicalZero (n : Nat) :
    canonicalBits n 0 = List.replicate n false := by
  have H (t : Nat) : represented id (List.replicate t false) = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [List.replicate_succ,represented,ih,bitN]
  apply sameBits
  · rw [canonicalBits_length,List.length_replicate]
  · unfold canonicalBits
    rw [represented_map,H]
    exact (encode_read n 0 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem childLeftPrefixZero (w k : Nat) (xs : List Bool) (i : Nat) :
    flatOperandPrefix w k xs 0 i = 0 := by
  simp [flatOperandPrefix]

private theorem childLeftPrefixOne (w k : Nat) (xs : List Bool) (hk : 0 < k) (i : Nat) :
    flatOperandPrefix w k xs 1 i = represented id (paddedWindow w xs) := by
  have H := flatOperandPrefixStep w k xs 0 i hk
  simpa only [childLeftPrefixZero, Nat.pow_zero, Nat.one_mul, Nat.zero_add,
    toomLimbWord,Nat.mul_zero,List.drop_zero] using H

private theorem childLeftZeroBank {k : Nat} (w : Nat) (xs : List Bool) :
    flatLaterPointBank w k xs 0 0 = fun _ => ⟨[],List.replicate (toomPointWidth w k) false⟩ := by
  funext i
  simp only [flatLaterPointBank,Nat.not_lt_zero,ite_false,childLeftPrefixZero,childLeftCanonicalZero]

private theorem childLeftFanBank {k : Nat} (xs ruler : List Bool) :
    flatLaterPointBank ruler.length k xs 0 0 = fun i => (flatFanPreparedState ruler).ports (.left i) := by
  rw [childLeftZeroBank]
  funext i
  exact ((flatFanPreparedWidths ruler i).1).symm

private theorem childLeftTerminalBank {k : Nat} (hk : 0 < k) (w : Nat) (xs : List Bool) :
    flatLaterPointBank w k xs 0 (toomPointCount k) =
      flatFirstLimbPointWord (toomPointCount k) (toomPointWidth w k)
        (canonicalBits (toomPointWidth w k) (represented id (paddedWindow w xs))) := by
  funext i
  simp only [flatLaterPointBank,flatFirstLimbPointWord,ite_eq_left i.isLt,Nat.zero_add,childLeftPrefixOne w k xs hk]

private theorem childLeftFirstIssueRef {B : Type} {k : Nat} (hk : 0 < k) (h : ToomCutoffHold B k)
    (marks : List Unit) (xs ruler : List Bool) (ext : WordHead) :
    let j : Fin k := ⟨0,hk⟩
    let i := flatOperandFirstPoint hk
    let c := flatOperandPreparedWindow ruler xs
    flatFirstOperandRef h.layout h.stack marks (flatFreshChildLeftHold h ruler ext) blankToomCallRails
      (flatLaterPrefixIssued ruler.length xs j i ⟨c.product,c.width⟩) =
      flatFreshChildFirstIssuedRef hk h marks xs ruler ext := by
  intro j i c
  have J : j.val = 0 := rfl
  have I : i.val = 0 := rfl
  unfold flatLaterPrefixIssued flatFreshChildFirstIssuedRef
  rw [J,I,childLeftFanBank,childLeftPrefixZero,childLeftCanonicalZero]
  rfl

private theorem childLeftFirstEraseRef {B : Type} {k : Nat} (hk : 0 < k) (h : ToomCutoffHold B k)
    (marks : List Unit) (xs ruler : List Bool) (ext : WordHead) :
    let j : Fin k := ⟨0,hk⟩
    let n : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩
    let c := flatOperandPreparedWindow ruler xs
    toomFlatTick hk (flatFirstOperandRef h.layout h.stack marks
      (flatFreshChildLeftHold h ruler ext) blankToomCallRails
      (flatLaterPrefixSite ruler.length xs j n ⟨c.product,c.width⟩)) =
      (flatFirstLimbEraseEntry hk h.layout h.stack marks xs ruler h.right ext (flatFreshChildFixed h),[]) := by
  intro j n c
  let view := flatFirstOperandRef h.layout h.stack marks (flatFreshChildLeftHold h ruler ext)
    blankToomCallRails
  let points := flatLaterPointBank ruler.length k xs 0 (toomPointCount k)
  change (let t := toomOperandTick (.site j n points ⟨c.product,c.width⟩ ⟨[],c.chunk.rest⟩ ⟨[],[]⟩)
          (view t.1,t.2)) = _
  have N : ¬ n.val < toomPointCount k := Nat.lt_irrefl _
  have P := childLeftTerminalBank hk ruler.length xs
  simp only [toomOperandTick,dite_eq_right N,view,points,P,flatFirstLimbEraseEntry,flatFirstLimbEraseRef]
  rfl

private def childLeftFirstLimb : Fin 2 := ⟨0,by decide⟩
private def childLeftFirstSite : Fin (toomPointCount 2) := flatOperandFirstPoint (by decide)
private def childLeftSecondLimb : Fin 2 := flatSecondLimbIndex (by decide)
private def childLeftLastSite : Fin (toomPointCount 2+1) := ⟨toomPointCount 2,by decide⟩

private def childLeftPreErase (s : FlatOperandBitState 2) : FlatFirstLimbBitState 2 :=
  ⟨.site childLeftLastSite,s.layout,s.bank,s.stack,s.depth⟩

/-- All the same-bank original left arithmetic through right-copy entry,
started exactly at the already-issued child .add, not at a reissued site. -/
structure FlatFreshChildLeftTrace where
  firstDone : FlatOperandBitState 2
  erase : FlatFirstLimbBitState 2
  eraseStart : FlatLimbEraseBitState 2
  clean : FlatLimbEraseBitState 2
  windowIn : FlatOperandBitState 2
  windowOut : FlatOperandBitState 2
  secondIssue : FlatLaterOperandIssue 2 childLeftSecondLimb childLeftFirstSite
  secondDone : FlatOperandBitState 2
  rightCopy : FlatOperandBitState 2

def flatFreshChildLeftSitesBitBudget (q : Nat) : Nat := 4*q+5+2*(4*q+6)
def flatFreshChildLeftSitesRefBudget (q : Nat) : Nat := 2*q+3+2*(2*q+4)
def flatFreshChildLeftPhysicalBudget (w x : Nat) : Nat :=
  2*flatFreshChildLeftSitesBitBudget (toomPointWidth w 2)+1+(3*w+4)+(3*w+5)+1+(3*w+2*x+10)
def flatFreshChildLeftReferenceBudget (w x : Nat) : Nat :=
  2*flatFreshChildLeftSitesRefBudget (toomPointWidth w 2)+1+(4*w+8)+(2*w+x+8)

def flatFreshChildRightEntryRef {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ruler : List Bool) (ext : WordHead) : ToomFlatState B 2 :=
  flatRightCopyEntryRef (by decide) h.layout h.stack marks (flatFreshChildLeftHold h ruler ext)
    blankToomCallRails (flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2))
    ⟨[],xs⟩ ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩

structure FlatFreshChildLeftReceipt {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ruler : List Bool) (ext : WordHead)
    (s : FlatLaterOperandIssue 2 childLeftFirstLimb childLeftFirstSite)
    (t : FlatFreshChildLeftTrace) : Prop where
  firstSites : ChargedSegment flatLaterSitesTick
    (⟨.pass childLeftFirstSite s.phase,s.board⟩ : FlatLaterSites 2 childLeftFirstLimb)
    ⟨.site childLeftLastSite,t.firstDone⟩ [] (flatFreshChildLeftSitesBitBudget (toomPointWidth ruler.length 2))
  eraseGate : execute flatFirstLimbBitTick 1 (childLeftPreErase t.firstDone) = (t.erase,[])
  eraseBank : t.erase.bank = t.firstDone.bank
  eraseEnter : flatLimbEraseEnter t.erase = some t.eraseStart
  eraseStartBank : t.eraseStart.bank = t.erase.bank
  eraseRun : execute flatLimbEraseBitTick (3*ruler.length+4) t.eraseStart = (t.clean,[])
  blank : WordBitView (t.clean.bank (flatOperandRole t.clean.layout 2)) ⟨[],[]⟩
  windowEnter : flatLimbWindowEnter t.clean = some t.windowIn
  windowBank : t.windowIn.bank = t.clean.bank
  windowRun : execute flatOperandBitTick (3*ruler.length+5) t.windowIn = (t.windowOut,[])
  secondGate : execute flatLaterOperandIssueTick 1 ⟨false,.ready,t.windowOut⟩ = (t.secondIssue,[])
  secondBoard : t.secondIssue.board = t.windowOut
  secondSites : ChargedSegment flatLaterSitesTick
    (⟨.pass childLeftFirstSite t.secondIssue.phase,t.secondIssue.board⟩ : FlatLaterSites 2 childLeftSecondLimb)
    ⟨.site childLeftLastSite,t.secondDone⟩ [] (flatFreshChildLeftSitesBitBudget (toomPointWidth ruler.length 2))
  exitEnter : flatLeftExitEnter
    (⟨.site childLeftLastSite,t.secondDone⟩ : FlatLaterSites 2 childLeftSecondLimb) =
      some ⟨.terminalSite,t.secondDone⟩
  exitRun : ChargedSegment (flatLeftExitTick childLeftSecondLimb) ⟨.terminalSite,t.secondDone⟩
    ⟨.rightCopy,t.rightCopy⟩ [] (3*ruler.length+2*xs.length+10)
  reference : ChargedSegment (toomFlatTick (by decide : 0 < 2))
    (flatFreshChildFirstIssuedRef (by decide) h marks xs ruler ext)
    (flatFreshChildRightEntryRef h marks xs ruler ext) []
    (flatFreshChildLeftReferenceBudget ruler.length xs.length)
  layout : t.rightCopy.layout = s.board.layout
  stack : t.rightCopy.stack = s.board.stack
  depth : t.rightCopy.depth = s.board.depth
  other : ∀ x, (∀ a, x ≠ flatOperandRole s.board.layout a) →
    (∀ i, x ≠ flatFanRole s.board.layout (.left i)) → x ≠ flatOperandDelayRole s.board.layout →
    t.rightCopy.bank x = s.board.bank x
  leftSource : WordBitView (t.rightCopy.bank (flatOperandRole t.rightCopy.layout 0)) ⟨[],xs⟩
  rulerView : WordBitView (t.rightCopy.bank (flatRightOperandRole t.rightCopy.layout 1)) ⟨[],ruler⟩
  scratch : WordBitView (t.rightCopy.bank (flatRightOperandRole t.rightCopy.layout 2)) ⟨[],[]⟩
  delay : WordBitView (t.rightCopy.bank (flatOperandDelayRole t.rightCopy.layout)) ⟨[],[]⟩
  points : ∀ i, WordBitView (t.rightCopy.bank (flatFanRole t.rightCopy.layout (.left i)))
    (flatLaterPointBank ruler.length 2 xs 1 (toomPointCount 2) i)

private theorem childLeftAwaySigned {k : Nat} (a : ToomRoleLayout k) (j : Fin 3)
    (J : j ≠ 2) :
    (∀ i, flatOperandRole a j ≠ flatFanRole a (.left i)) ∧
    flatOperandRole a j ≠ flatOperandDelayRole a ∧ flatOperandRole a j ≠ flatOperandRole a 2 :=
  ⟨fun i => (flatFirstLimbPointAwayWindow a i j).symm,
    (flatOperandDelayAwayWindow a j).symm,fun E => J ((flatOperandRole a).injective E)⟩

/-- On the live arity-two child, finish both actual left-limb site loops,
erase the same scratch, rewind the exact child left source, and enter
its own original right copy. The tagged parent frame, unary depth and all
unselected physical pairs are retained. The child right source is unread. -/
theorem mountedToomFlatFreshChildLeftBits {B : Type} (h : ToomCutoffHold B 2) (marks : List Unit)
    (xs ruler : List Bool) (ext : WordHead)
    (s : FlatLaterOperandIssue 2 childLeftFirstLimb childLeftFirstSite)
    (W : FlatFreshChildSignedReady s xs ruler) (Active : s.active = true)
    (L : s.board.layout = h.layout)
    (X : WordBitView (s.board.bank (flatOperandRole s.board.layout 0)) (flatOperandPreparedWindow ruler xs).product)
    (Y : WordBitView (s.board.bank (flatOperandRole s.board.layout 1)) ⟨[],ruler⟩)
    (Fits : xs.length ≤ 2*ruler.length) :
    ∃ t, FlatFreshChildLeftReceipt h marks xs ruler ext s t := by
  let hk : 0 < (2 : Nat) := by decide
  let hk₂ : 1 < (2 : Nat) := by decide
  let j := childLeftFirstLimb
  let i := childLeftFirstSite
  let n := childLeftLastSite
  let c := flatOperandPreparedWindow ruler xs
  let p : ToomOperandPorts := ⟨c.product,c.width⟩
  let hold := flatFreshChildLeftHold h ruler ext
  let f := flatFreshChildFixed h
  have V : FlatLaterPointView s.board ruler.length xs 0 0 := by
    refine ⟨W.stage,?_,W.delay,W.sample⟩
    rw [childLeftZeroBank]
    exact W.points
  obtain ⟨r,A,RA,VA,KA⟩ := flatLaterSitesIssuedReturn hk ruler.length xs j i s h.stack marks
    hold blankToomCallRails p V Active W.phase
  let next : Fin (toomPointCount 2+1) := ⟨1,by decide⟩
  obtain ⟨firstDone,BB,RB,VB,KB⟩ := mountedToomFlatLaterSitesSuffix hk ruler.length xs j r.board h.stack marks
    hold blankToomCallRails p next VA
  have K₀ : FlatLaterSitesPreserved s.board firstDone :=
    ⟨KB.layout.trans KA.layout,KB.stack.trans KA.stack,KB.depth.trans KA.depth,fun x NP ND NS =>
      (KB.other x (by rw [KA.layout]; exact NP) (by rw [KA.layout]; exact ND) (by rw [KA.layout]; exact NS)).trans
        (KA.other x (NP i) ND NS)⟩
  have FirstRun : ChargedSegment flatLaterSitesTick
      (⟨.pass i s.phase,s.board⟩ : FlatLaterSites 2 j) ⟨.site n,firstDone⟩ []
      (flatFreshChildLeftSitesBitBudget (toomPointWidth ruler.length 2)) := A.join BB
  rw [KA.layout,L] at RB
  rw [L] at RA
  rw [show (flatFirstOperandRef h.layout h.stack marks hold blankToomCallRails
      (flatLaterPrefixIssued ruler.length xs j i p)) = flatFreshChildFirstIssuedRef hk h marks xs ruler ext from
        childLeftFirstIssueRef hk h marks xs ruler ext] at RA
  let erase : FlatFirstLimbBitState 2 := ⟨.eraseGather,firstDone.layout,firstDone.bank,firstDone.stack,firstDone.depth⟩
  have Gate : execute flatFirstLimbBitTick 1 (childLeftPreErase firstDone) = (erase,[]) := rfl
  have RF : ChargedSegment (toomFlatTick hk)
      (flatFirstOperandRef h.layout h.stack marks hold blankToomCallRails (flatLaterPrefixSite ruler.length xs j n p))
      (flatFirstLimbEraseEntry hk h.layout h.stack marks xs ruler h.right ext f) [] 1 := by
    have H : toomFlatTick hk (flatFirstOperandRef h.layout h.stack marks hold blankToomCallRails
        (flatLaterPrefixSite ruler.length xs j n p)) =
        (flatFirstLimbEraseEntry hk h.layout h.stack marks xs ruler h.right ext f,[]) :=
      childLeftFirstEraseRef hk h marks xs ruler ext
    exact ⟨1,by decide,by simp only [execute.eq_2,execute.eq_1,H,List.nil_append]⟩
  have C₀ := childLeftAwaySigned s.board.layout 0 (by decide)
  have C₁ := childLeftAwaySigned s.board.layout 1 (by decide)
  have X₀ : WordBitView (erase.bank (flatOperandRole erase.layout 0)) c.product := by
    change WordBitView (firstDone.bank (flatOperandRole firstDone.layout 0)) _
    rw [K₀.layout,K₀.other _ C₀.1 C₀.2.1 C₀.2.2]
    exact X
  have Y₀ : WordBitView (erase.bank (flatOperandRole erase.layout 1)) ⟨[],ruler⟩ := by
    change WordBitView (firstDone.bank (flatOperandRole firstDone.layout 1)) _
    rw [K₀.layout,K₀.other _ C₁.1 C₁.2.1 C₁.2.2]
    exact Y
  have P₀ (a : Fin (toomPointCount 2)) : WordBitView (erase.bank (flatFanRole erase.layout (.left a)))
      ⟨[],canonicalBits (toomPointWidth ruler.length 2) (represented id c.chunk.rest)⟩ := by
    have E := VB.points a
    change WordBitView (firstDone.bank (flatFanRole firstDone.layout (.left a)))
      (flatLaterPointBank ruler.length 2 xs 0 (toomPointCount 2) a) at E
    rw [childLeftTerminalBank hk,flatFirstLimbPointWord,ite_eq_left a.isLt] at E
    exact E
  obtain ⟨eraseStart,clean,windowIn,windowOut,secondIssue,EI,EB,ET,EEmpty,WI,WB,WT,SI,SAct,SOut,SR,SV,SW,
    SL,SS,SD,SO⟩ := mountedToomFlatSecondLimbIssue hk₂ erase h.stack marks xs ruler h.right ext f rfl X₀ Y₀
      VB.sample VB.delay P₀
  have SWL : secondIssue.board.layout = s.board.layout := SL.trans K₀.layout
  have Stage := flatSecondPrefixIssueBoard hk₂ erase windowOut secondIssue xs ruler SI SAct SL SV P₀ SO
  obtain ⟨secondDone,B₂,R₂,V₂,K₂⟩ := mountedToomFlatSecondLimbSites hk₂ secondIssue h.stack marks xs ruler
    h.right ext f Stage SAct SV.phase
  have C₂₀ := childLeftAwaySigned secondIssue.board.layout 0 (by decide)
  have C₂₁ := childLeftAwaySigned secondIssue.board.layout 1 (by decide)
  have X₂ : WordBitView (secondDone.bank (flatOperandRole secondDone.layout 0)) ⟨xs.reverse,[]⟩ := by
    have E := SW 0
    change WordBitView _ (flatSecondSitesPorts ruler xs).source at E
    rw [flatSecondLeftSourceFull xs ruler Fits] at E
    rw [K₂.layout,K₂.other _ C₂₀.1 C₂₀.2.1 C₂₀.2.2]
    exact E
  have Y₂ : WordBitView (secondDone.bank (flatOperandRole secondDone.layout 1)) ⟨[],ruler⟩ := by
    rw [K₂.layout,K₂.other _ C₂₁.1 C₂₁.2.1 C₂₁.2.2]
    exact SW 1
  obtain ⟨out,OI,OB,OR,OK,OX,OY,OY₀,OD,OP⟩ :=
    mountedToomFlatSecondLeftExit secondDone xs ruler h.stack marks h.right ext f Fits V₂ X₂ Y₂
  let t : FlatFreshChildLeftTrace :=
    ⟨firstDone,erase,eraseStart,clean,windowIn,windowOut,secondIssue,secondDone,out⟩
  have EL : erase.layout = h.layout := K₀.layout.trans L
  rw [EL] at SR
  rw [SWL,L] at R₂
  rw [K₂.layout,SWL,L] at OR
  have R : ChargedSegment (toomFlatTick hk) (flatFreshChildFirstIssuedRef hk h marks xs ruler ext)
      (flatFreshChildRightEntryRef h marks xs ruler ext) [] (flatFreshChildLeftReferenceBudget ruler.length xs.length) := by
    obtain ⟨m,M,E⟩ := ((((RA.join RB).join RF).join SR).join R₂).join OR
    have C : m ≤ flatFreshChildLeftReferenceBudget ruler.length xs.length := by
      change m ≤ 2*flatFreshChildLeftSitesRefBudget (toomPointWidth ruler.length 2)+1+
        (4*ruler.length+8)+(2*ruler.length+xs.length+8)
      unfold flatFreshChildLeftSitesRefBudget
      change m ≤ (2*toomPointWidth ruler.length 2+3)+2*(2*toomPointWidth ruler.length 2+4)+1+
        (4*ruler.length+8)+((2*toomPointWidth ruler.length 2+3)+2*(2*toomPointWidth ruler.length 2+4))+
        (2*ruler.length+xs.length+8) at M
      omega
    exact ⟨m,C,E⟩
  refine ⟨t,⟨FirstRun,Gate,rfl,EI,EB,ET,EEmpty,WI,WB,WT,SI,SOut,B₂,OI,OB,R,
    OK.layout.trans (K₂.layout.trans SWL),OK.stack.trans (K₂.stack.trans (SS.trans K₀.stack)),
    OK.depth.trans (K₂.depth.trans (SD.trans K₀.depth)),?_,OX,OY,OY₀,OD,OP⟩⟩
  intro x A₀ P D
  have Lay : secondDone.layout = s.board.layout := K₂.layout.trans SWL
  have Last := OK.other x (by rw [Lay]; exact A₀ 0) (by rw [Lay]; exact A₀ 2)
  have Middle := K₂.other x (by rw [SWL]; exact P) (by rw [SWL]; exact D) (by rw [SWL]; exact A₀ 2)
  have Bridge := SO x (by change ∀ a, x ≠ flatOperandRole firstDone.layout a; rw [K₀.layout]; exact A₀)
  exact Last.trans (Middle.trans (Bridge.trans (K₀.other x P D (A₀ 2))))

end PrimeFieldTapeLedger.ReducedAddTape
