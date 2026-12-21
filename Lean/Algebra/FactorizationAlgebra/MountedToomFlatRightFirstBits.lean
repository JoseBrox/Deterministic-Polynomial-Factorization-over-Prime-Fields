import FactorizationAlgebra.MountedToomFlatLeftExitBits

namespace PrimeFieldTapeLedger.ReducedAddTape

private def flipRightLoan (k : Nat) (i : Fin (toomRoleLoanCount k)) : Fin (toomRoleLoanCount k) :=
  let n := toomPointCount k
  if h : i.val<n then ⟨n+i.val,by unfold toomRoleLoanCount toomStackSlots; dsimp only [n] at h ⊢; omega⟩
  else if h : i.val<n+n then ⟨i.val-n,by have := i.isLt; omega⟩
  else i

private theorem flipRightLoan_twice (k : Nat) (i : Fin (toomRoleLoanCount k)) :
    flipRightLoan k (flipRightLoan k i) = i := by
  by_cases A : i.val<toomPointCount k
  · have B : ¬ toomPointCount k+i.val<toomPointCount k := by omega
    have C : toomPointCount k+i.val<toomPointCount k+toomPointCount k := by omega
    apply Fin.ext
    simp only [flipRightLoan,dite_eq_left A,dite_eq_right B,dite_eq_left C]
    omega
  · by_cases B : i.val<toomPointCount k+toomPointCount k
    · have C : i.val-toomPointCount k<toomPointCount k := by omega
      apply Fin.ext
      simp only [flipRightLoan,dite_eq_right A,dite_eq_left B,dite_eq_left C]
      omega
    · simp only [flipRightLoan,dite_eq_right A,dite_eq_right B]

private def flipRightLoanPerm (k : Nat) : Equiv.Perm (Fin (toomRoleLoanCount k)) :=
  ⟨flipRightLoan k,flipRightLoan k,flipRightLoan_twice k,flipRightLoan_twice k⟩

/-- A coordinate view of the existing bank, not a physical permutation
of any head. Logical raw-left is routed to original raw-right, left
evaluation slot i to genuine right slot i, and shared side rails stay. -/
def flatRightViewLayout {k : Nat} (a : ToomRoleLayout k) : ToomRoleLayout k :=
  (Equiv.sumCongr (Equiv.swap (0 : Fin 3) 1) (flipRightLoanPerm k)).trans a

theorem flatRightViewSource {k : Nat} (a : ToomRoleLayout k) (v : Fin 3) :
    flatOperandRole (flatRightViewLayout a) v = flatRightOperandRole a v := by
  fin_cases v
  · rfl
  · change a (.inr (flipRightLoan k (flatRawLimbSlot k))) = a (.inr (flatRawLimbSlot k))
    have R : ¬ (flatRawLimbSlot k).val < toomPointCount k+toomPointCount k := by
      change ¬ toomStackSlots k+toomPointCount k+0 < _
      unfold toomStackSlots
      omega
    simp only [flipRightLoan,dite_eq_right R,dite_eq_right (show ¬ (flatRawLimbSlot k).val < toomPointCount k by omega)]
  · change a (.inr (flipRightLoan k (flatOperandScratchSlot k))) = a (.inr (flatOperandScratchSlot k))
    have R : ¬ (flatOperandScratchSlot k).val < toomPointCount k+toomPointCount k := by
      change ¬ toomStackSlots k+toomPointCount k+1 < _
      unfold toomStackSlots
      omega
    simp only [flipRightLoan,dite_eq_right R,
      dite_eq_right (show ¬ (flatOperandScratchSlot k).val < toomPointCount k by omega)]

theorem flatRightViewPoint {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    flatFanRole (flatRightViewLayout a) (.left i) = flatFanRole a (.right i) := by
  change a (.inr (flipRightLoan k (flatFanLoan (.left i)))) = a (.inr (flatFanLoan (.right i)))
  have H : (flatFanLoan (.left i)).val < toomPointCount k := i.isLt
  simp only [flipRightLoan,dite_eq_left H]
  rfl

theorem flatRightViewDelay {k : Nat} (a : ToomRoleLayout k) :
    flatOperandDelayRole (flatRightViewLayout a) = flatOperandDelayRole a := by
  let i : Fin (toomRoleLoanCount k) := Fin.natAdd (toomStackSlots k+toomPointCount k) (2 : Fin 9)
  change a (.inr (flipRightLoan k i)) = a (.inr i)
  have R : ¬ i.val < toomPointCount k+toomPointCount k := by
    change ¬ toomStackSlots k+toomPointCount k+2 < _
    unfold toomStackSlots
    omega
  simp only [flipRightLoan,dite_eq_right R,dite_eq_right (show ¬ i.val < toomPointCount k by omega)]

private def rightView {k : Nat} (s : FlatOperandBitState k) : FlatOperandBitState k :=
  {s with layout := flatRightViewLayout s.layout}

private def preserveLayout {k : Nat} (a : ToomRoleLayout k) (s : FlatOperandBitState k) :
    FlatOperandBitState k := {s with layout := a}

/-- Executable right copy clock. The scanned occupied/data tracks are
the actual right source, common ruler and common scratch; the stored
original layout and the continuation carriers are unchanged. -/
def flatRightCopyTick {k : Nat} (s : FlatOperandBitState k) : FlatOperandBitState k × List Bool :=
  let t := flatOperandBitTick (rightView s)
  (preserveLayout s.layout t.1,t.2)

private theorem flatCopyLayout {k : Nat} (s : FlatOperandBitState k) :
    (flatOperandBitTick s).1.layout = s.layout :=
  (flatOperandPreserved s 1).layout

private theorem flatRightCopyExecView {k : Nat} (n : Nat) (s : FlatOperandBitState k) :
    let t := execute flatRightCopyTick n s
    (rightView t.1,t.2) = execute flatOperandBitTick n (rightView s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let u := (flatRightCopyTick s).1
    have H : rightView u = (flatOperandBitTick (rightView s)).1 := by
      let v := (flatOperandBitTick (rightView s)).1
      have L : v.layout = flatRightViewLayout s.layout := flatCopyLayout _
      change {v with layout := flatRightViewLayout s.layout} = v
      rw [← L]
    have U := ih u
    rw [H] at U
    have P := congrArg Prod.fst U
    have Q := congrArg Prod.snd U
    dsimp only at P Q
    simp only [execute.eq_2]
    change (rightView (execute flatRightCopyTick n u).1,_ ++ (execute flatRightCopyTick n u).2) = _
    rw [P,Q]
    rfl

private theorem flatRightCopyExecLayout {k : Nat} (n : Nat) (s : FlatOperandBitState k) :
    (execute flatRightCopyTick n s).1.layout = s.layout := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih (flatRightCopyTick s).1).trans rfl

private theorem flatRightLimbToCopy {k : Nat} (s : FlatOperandBitState k) :
    flatOperandBitTick {s with phase := .limb} = ({s with phase := .copy},[]) := by
  rcases s with ⟨p,a,b,z,d⟩
  let bank := fun x => if x=flatOperandRole a 0 then b x else if x=flatOperandRole a 1
    then b x else if x=flatOperandRole a 2 then b x else b x
  have E : bank = b := by funext x; simp [bank]
  change ((⟨.copy,a,bank,z,d⟩ : FlatOperandBitState k),([] : List Bool)) = (⟨.copy,a,b,z,d⟩,[])
  rw [E]

structure FlatRightCopyPreserved {k : Nat} (s t : FlatOperandBitState k) : Prop where
  layout : t.layout = s.layout
  stack : t.stack = s.stack
  depth : t.depth = s.depth
  other : ∀ x, (∀ v, x ≠ flatRightOperandRole s.layout v) → t.bank x = s.bank x

theorem mountedToomFlatRightWindowBits {k : Nat} (hk : 0 < k) (s : FlatOperandBitState k)
    (ruler src : List Bool) (C : s.phase = .copy)
    (X : WordBitView (s.bank (flatRightOperandRole s.layout 0)) ⟨[],src⟩)
    (Y : WordBitView (s.bank (flatRightOperandRole s.layout 1)) ⟨[],ruler⟩)
    (Z : WordBitView (s.bank (flatRightOperandRole s.layout 2)) ⟨[],[]⟩) :
    ∃ (out : FlatOperandBitState k),
      execute flatRightCopyTick (3*ruler.length+4) s = (out,[]) ∧
      out.phase = .site ∧ FlatRightCopyPreserved s out ∧
      (∀ i, WordBitView (out.bank (flatRightOperandRole out.layout i))
        (flatOperandWord (flatOperandPreparedWindow ruler src) i)) := by
  let a := rightView s
  let start : FlatOperandBitState k := {a with phase := .limb}
  let empty : WordHead := ⟨[],[]⟩
  let dummy : ToomLeftHold Unit k := ⟨(),empty,fun _ => empty,fun _ => empty,
    ⟨fun _ => empty,empty,empty,empty,empty⟩⟩
  have IN (i : Fin 3) : flatOperandRole start.layout i = flatRightOperandRole s.layout i :=
    flatRightViewSource s.layout i
  have X' : WordBitView (start.bank (flatOperandRole start.layout 0)) ⟨[],src⟩ := by rw [IN]; exact X
  have Y' : WordBitView (start.bank (flatOperandRole start.layout 1)) ⟨[],ruler⟩ := by rw [IN]; exact Y
  have Z' : WordBitView (start.bank (flatOperandRole start.layout 2)) ⟨[],[]⟩ := by rw [IN]; exact Z
  obtain ⟨q,E,_,Stage,Words,K⟩ := mountedToomFlatLaterOperandWindow hk start [] [] dummy blankToomCallRails
    ⟨0,hk⟩ (fun _ => empty) empty ruler [] src rfl X' Y' Z'
  have Gate : execute flatOperandBitTick 1 start = (a,[]) := by
    have H := flatRightLimbToCopy a
    have A : {a with phase := .copy} = a := by cases s; cases C; rfl
    change execute flatOperandBitTick 1 {a with phase := .limb} = _
    simp only [execute.eq_2,execute.eq_1,H,A,List.nil_append]
  rw [show 3*ruler.length+5=1+(3*ruler.length+4) by omega,execute_add,Gate] at E
  have Shared : execute flatOperandBitTick (3*ruler.length+4) a = (q,[]) := by
    exact Prod.ext (congrArg Prod.fst E) (by simpa only [List.nil_append] using congrArg Prod.snd E)
  let m := 3*ruler.length+4
  let out := (execute flatRightCopyTick m s).1
  have P := flatRightCopyExecView m s
  rw [show execute flatOperandBitTick m (rightView s) = (q,[]) from Shared] at P
  have Mir : rightView out = q := congrArg Prod.fst P
  have Silent : (execute flatRightCopyTick m s).2 = [] := congrArg Prod.snd P
  have Lay : out.layout = s.layout := flatRightCopyExecLayout m s
  refine ⟨out,Prod.ext rfl Silent,congrArg FlatOperandBitState.phase Mir |>.trans Stage,⟨Lay,?_,?_,?_⟩,?_⟩
  · exact (congrArg FlatOperandBitState.stack Mir).trans K.stack
  · exact (congrArg FlatOperandBitState.depth Mir).trans K.depth
  · intro x N
    exact (congrArg (fun t => t.bank x) Mir).trans (K.other x (fun i => by rw [IN]; exact N i))
  · intro i
    have W := Words i
    rw [← Mir,show flatOperandRole (rightView out).layout i = flatRightOperandRole out.layout i from
        flatRightViewSource _ i] at W
    simpa only [flatNextOperandWindow,flatOperandPreparedWindow,List.append_nil,rightView] using W


private def rightSiteView {k : Nat} {j : Fin k} (s : FlatLaterSites k j) : FlatLaterSites k j :=
  {s with board := rightView s.board}

private theorem rightSiteLayout {k : Nat} {j : Fin k} (s : FlatLaterSites k j) :
    (flatLaterSitesTick s).1.board.layout = s.board.layout := by
  rcases s with ⟨stage,b⟩
  cases stage with
  | site i =>
    simp only [flatLaterSitesTick]
    split
    · split
      · cases b with
        | mk p _ _ _ _ => cases p <;> rfl
      · rfl
    · rfl
  | pass i p =>
    simp only [flatLaterSitesTick,flatLaterOperandPassTick,Bool.false_eq_true,ite_false]
    split <;> rfl

/-- Only the actual right point i and the shared delay/scratch can be
written during this finite i^j controller. The layout field carried by
the routine is the original, not the proof's coordinate view. -/
def flatRightSitesTick {k : Nat} {j : Fin k} (s : FlatLaterSites k j) : FlatLaterSites k j × List Bool :=
  let t := flatLaterSitesTick (rightSiteView s)
  ({t.1 with board := preserveLayout s.board.layout t.1.board},t.2)

private theorem flatRightSitesExecView {k : Nat} {j : Fin k} (n : Nat) (s : FlatLaterSites k j) :
    let t := execute flatRightSitesTick n s
    (rightSiteView t.1,t.2) = execute flatLaterSitesTick n (rightSiteView s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let u := (flatRightSitesTick s).1
    have H : rightSiteView u = (flatLaterSitesTick (rightSiteView s)).1 := by
      let v := (flatLaterSitesTick (rightSiteView s)).1
      have L : v.board.layout = flatRightViewLayout s.board.layout := rightSiteLayout _
      change {v with board := {v.board with layout := flatRightViewLayout s.board.layout}} = v
      rw [← L]
    have U := ih u
    rw [H] at U
    have P := congrArg Prod.fst U
    have Q := congrArg Prod.snd U
    dsimp only at P Q
    simp only [execute.eq_2]
    change (rightSiteView (execute flatRightSitesTick n u).1,_ ++ (execute flatRightSitesTick n u).2) = _
    rw [P,Q]
    rfl

private theorem rightSitesExecLayout {k : Nat} {j : Fin k} (n : Nat) (s : FlatLaterSites k j) :
    (execute flatRightSitesTick n s).1.board.layout = s.board.layout := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih (flatRightSitesTick s).1).trans rfl

private theorem rightCanonicalRead (q v : Nat) (F : v < 2^q) :
    represented id (canonicalBits q v) = v := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read q v 0 0 F (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem rightCanonicalZero (n : Nat) : canonicalBits n 0 = List.replicate n false := by
  have V (t : Nat) : represented id (List.replicate t false) = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [List.replicate_succ,represented,ih,bitN]
  apply sameBits
  · simp [canonicalBits_length]
  · rw [V,rightCanonicalRead _ _ (Nat.two_pow_pos _)]

theorem flatRightFirstPrefixOne (w k : Nat) (src : List Bool) (hk : 0 < k) (i : Nat) :
    flatOperandPrefix w k src 1 i = represented id (paddedWindow w src) := by
  cases k with
  | zero => omega
  | succ k => simp [flatOperandPrefix,toomLimbs,Nat.ofDigits_cons,Nat.ofDigits,paddedWindowValue]

private theorem rightPrefixPointWord (w k : Nat) (src : List Bool) (hk : 0 < k) (m : Nat) :
    flatLaterPointBank w k src 0 m =
    flatFirstLimbPointWord m (toomPointWidth w k)
      (canonicalBits (toomPointWidth w k) (represented id (paddedWindow w src))) := by
  funext i
  by_cases H : i.val<m
  · simp [flatLaterPointBank,flatFirstLimbPointWord,H,flatRightFirstPrefixOne w k src hk]
  · simp [flatLaterPointBank,flatFirstLimbPointWord,H,flatOperandPrefix,rightCanonicalZero]

structure FlatRightSitesPreserved {k : Nat} (s t : FlatOperandBitState k) : Prop where
  layout : t.layout = s.layout
  stack : t.stack = s.stack
  depth : t.depth = s.depth
  other : ∀ x, (∀ i, x ≠ flatFanRole s.layout (.right i)) → x ≠ flatOperandDelayRole s.layout →
    x ≠ flatRightOperandRole s.layout 2 → t.bank x = s.bank x

theorem mountedToomFlatRightFirstSitesBits {k : Nat} (hk : 0 < k) (s : FlatOperandBitState k)
    (w : Nat) (src : List Bool)
    (H : s.phase = .site)
    (P : ∀ i, WordBitView (s.bank (flatFanRole s.layout (.right i))) ⟨[],List.replicate (toomPointWidth w k) false⟩)
    (D : WordBitView (s.bank (flatOperandDelayRole s.layout)) ⟨[],[]⟩)
    (S : WordBitView (s.bank (flatRightOperandRole s.layout 2)) ⟨[],paddedWindow w src⟩) :
    let j : Fin k := ⟨0,hk⟩
    let n : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩
    ∃ (out : FlatOperandBitState k),
      ChargedSegment flatRightSitesTick (⟨.site ⟨0,by omega⟩,s⟩ : FlatLaterSites k j)
        ⟨.site n,out⟩ [] (toomPointCount k*(4*toomPointWidth w k+6)) ∧
      (∀ i, WordBitView (out.bank (flatFanRole out.layout (.right i)))
        ⟨[],canonicalBits (toomPointWidth w k) (represented id (paddedWindow w src))⟩) ∧
      WordBitView (out.bank (flatOperandDelayRole out.layout)) ⟨[],[]⟩ ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 2)) ⟨[],paddedWindow w src⟩ ∧
      FlatRightSitesPreserved s out := by
  intro j n
  let empty : WordHead := ⟨[],[]⟩
  let dummy : ToomLeftHold Unit k := ⟨(),empty,fun _ => empty,fun _ => empty,
    ⟨fun _ => empty,empty,empty,empty,empty⟩⟩
  let a := rightView s
  have W : FlatLaterPointView a w src j.val 0 := by
    refine ⟨H,fun i => ?_,?_,?_⟩
    · rw [show flatFanRole a.layout (.left i) = flatFanRole s.layout (.right i) from flatRightViewPoint _ i,
        show j.val=0 from rfl,rightPrefixPointWord w k src hk]
      simpa only [flatFirstLimbPointWord,Nat.not_lt_zero,ite_false,a,rightView] using P i
    · change WordBitView (s.bank (flatOperandDelayRole (flatRightViewLayout s.layout))) _
      rw [flatRightViewDelay]; exact D
    · change WordBitView (s.bank (flatOperandRole (flatRightViewLayout s.layout) 2)) _
      rw [flatRightViewSource]; exact S
  obtain ⟨u,⟨t,C,E⟩,_,V,K⟩ := mountedToomFlatLaterSitesSuffix hk w src j a [] [] dummy
    blankToomCallRails ⟨empty,empty⟩ ⟨0,by omega⟩ W
  let start : FlatLaterSites k j := ⟨.site ⟨0,by omega⟩,s⟩
  let ended := (execute flatRightSitesTick t start).1
  let out := ended.board
  have Q := flatRightSitesExecView t start
  rw [show execute flatLaterSitesTick t (rightSiteView start) = (⟨.site n,u⟩,[]) from E] at Q
  have EQ : rightSiteView ended = ⟨.site n,u⟩ := congrArg Prod.fst Q
  have Silence : (execute flatRightSitesTick t start).2 = [] := congrArg Prod.snd Q
  have Ph : ended.phase = .site n := congrArg FlatLaterSites.phase EQ
  have B : rightView out = u := congrArg FlatLaterSites.board EQ
  have L : out.layout = s.layout := rightSitesExecLayout t start
  have K' : FlatRightSitesPreserved s out := by
    refine ⟨L,(congrArg FlatOperandBitState.stack B).trans K.stack,
      (congrArg FlatOperandBitState.depth B).trans K.depth,fun x R D S => ?_⟩
    exact (congrArg (fun z => z.bank x) B).trans (K.other x
      (fun i => by change x ≠ flatFanRole (flatRightViewLayout s.layout) (.left i); rw [flatRightViewPoint]; exact R i)
      (by change x ≠ flatOperandDelayRole (flatRightViewLayout s.layout); rw [flatRightViewDelay]; exact D)
      (by change x ≠ flatOperandRole (flatRightViewLayout s.layout) 2; rw [flatRightViewSource]; exact S))
  have Run : execute flatRightSitesTick t start = (⟨.site n,out⟩,[]) := by
    apply Prod.ext _ Silence
    change ended = ⟨.site n,ended.board⟩
    rw [← Ph]
  refine ⟨out,⟨t,by simpa only [n,Nat.sub_zero] using C,Run⟩,fun i => ?_,?_,?_,K'⟩
  · have P := V.points i
    rw [← B,show flatFanRole (rightView out).layout (.left i) = flatFanRole out.layout (.right i) from
        flatRightViewPoint _ i,
      show j.val=0 from rfl,rightPrefixPointWord w k src hk] at P
    simpa only [flatFirstLimbPointWord,ite_eq_left i.isLt,rightView] using P
  · have P := V.delay
    rw [← B,show flatOperandDelayRole (rightView out).layout = flatOperandDelayRole out.layout from flatRightViewDelay _] at P
    exact P
  · have P := V.sample
    rw [← B,show flatOperandRole (rightView out).layout 2 = flatRightOperandRole out.layout 2 from
        flatRightViewSource _ 2] at P
    exact P


def flatRightOperandRef {B : Type} {k : Nat} (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (s : ToomOperandState k) : ToomFlatState B k :=
  ⟨.toom (.layer (.live (.right s hold) park a z)),marks⟩

private def rightFirstHold {B : Type} {k : Nat} (hold : ToomLeftHold B k) (left : WordHead)
    (p : ToomPoints k) : ToomRightHold B k :=
  ⟨hold.workspace,left,p,hold.products,hold.finish⟩

private def rightFirstValue (w k : Nat) (src : List Bool) : List Bool :=
  canonicalBits (toomPointWidth w k) (represented id (paddedWindow w src))

private def rightFirstPoint {k : Nat} (w m : Nat) (src : List Bool) : ToomPoints k :=
  flatFirstLimbPointWord m (toomPointWidth w k) (rightFirstValue w k src)

private def rightFirstSite {k : Nat} (hk : 0 < k) (i : Fin (toomPointCount k+1))
    (ruler src : List Bool) : ToomOperandState k :=
  let w := flatOperandPreparedWindow ruler src
  .site ⟨0,hk⟩ i (rightFirstPoint ruler.length i.val src) ⟨w.product,w.width⟩ w.chunk ⟨[],[]⟩

def flatRightFirstEraseRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomLeftHold B k) (park : ToomCallRails)
    (p : ToomPoints k) (left : WordHead) (ruler src : List Bool) : ToomFlatState B k :=
  let w := flatOperandPreparedWindow ruler src
  flatRightOperandRef a z marks (rightFirstHold hold left p) park
    (.erase ⟨0,hk⟩ ⟨.gather,[],w.chunk.rest⟩ (rightFirstPoint ruler.length (toomPointCount k) src)
      ⟨w.product,w.width⟩ ⟨[],[]⟩)

private def rightWindowReady (w : RadixWindow) : Bool :=
  match w.phase with | .ready => true | _ => false

private theorem rightWindowIdle (w : RadixWindow) (H : rightWindowReady w = true) :
    radixWindowTick w = (w,[]) := by
  rcases w with ⟨p,_,_,_⟩
  cases p <;> first | rfl | contradiction

theorem flatRightFirstCopyRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomLeftHold B k) (park : ToomCallRails)
    (p : ToomPoints k) (left : WordHead) (ruler src : List Bool)
    (X : hold.rightSource = ⟨[],src⟩)
    (Z : hold.rightZeros = rightFirstPoint ruler.length 0 src) :
    ChargedSegment (toomFlatTick hk)
      (flatRightCopyEntryRef hk a z marks hold park p left ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      (flatRightOperandRef a z marks (rightFirstHold hold left p) park
        (rightFirstSite hk ⟨0,by omega⟩ ruler src)) [] (2*ruler.length+3) := by
  let buf : RadixWindow := ⟨.copy,⟨[],src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩
  let out := flatOperandPreparedWindow ruler src
  let points := rightFirstPoint (k := k) ruler.length 0 src
  let ref := flatRightOperandRef a z marks (rightFirstHold hold left p) park
  let stay := fun w => ref (.copy ⟨0,hk⟩ w points ⟨[],[]⟩)
  let exit := fun (w : RadixWindow) => ref (.site ⟨0,hk⟩ ⟨0,by omega⟩ points ⟨w.product,w.width⟩ w.chunk ⟨[],[]⟩)
  have Win : execute radixWindowTick (2*ruler.length+2) buf = (out,[]) := by
    simpa only [buf,out,flatOperandPreparedWindow,List.append_nil] using radixWindowRun ruler src []
  have A : ChargedSegment (toomFlatTick hk) (stay buf) (exit out) [] (2*ruler.length+2+1) := by
    apply toomChargedRoute radixWindowTick (toomFlatTick hk) rightWindowReady stay exit rightWindowIdle _ _ Win rfl
    · intro w H
      rcases w with ⟨ph,_,_,_⟩
      cases ph <;> first | rfl | contradiction
    · intro w H
      rcases w with ⟨ph,_,_,_⟩
      cases ph <;> first | rfl | contradiction
  have E : stay buf = flatRightCopyEntryRef hk a z marks hold park p left ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩ := by
    simp only [flatRightCopyEntryRef,X,Z,stay,points,ref,flatRightOperandRef,rightFirstHold,buf]
  rw [E] at A
  exact A

private def rightSignedReady (s : SignedContributionState 1) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem rightSignedIdle (s : SignedContributionState 1) (H : rightSignedReady s = true) :
    fixedContributionTick s = (s,[]) := by
  rcases s with ⟨p,_,_,_⟩
  cases p <;> first | rfl | contradiction

private theorem rightPointAdvance {k : Nat} (i : Fin (toomPointCount k)) (w : Nat) (src : List Bool) :
    flatOperandSignedReplace (rightFirstPoint w i.val src) i ⟨[],rightFirstValue w k src⟩ =
      rightFirstPoint w (i.val+1) src := by
  funext t
  by_cases E : t=i
  · subst t
    simp [flatOperandSignedReplace,rightFirstPoint,flatFirstLimbPointWord]
  · have N : t.val ≠ i.val := fun H => E (Fin.ext H)
    have J : t.val < i.val+1 ↔ t.val < i.val := by omega
    simp [flatOperandSignedReplace,rightFirstPoint,flatFirstLimbPointWord,E,J]

private theorem rightFirstCanonical (w k : Nat) (hk : 0 < k) (src : List Bool) :
    ∃ (word : List Bool),
      word = rightFirstValue w k src ∧
      execute fixedContributionTick (2*toomPointWidth w k+2)
        (fixedContributionInput 1 (List.replicate (toomPointWidth w k) false) [] (paddedWindow w src)) =
        (⟨.ready,⟨[],word⟩,⟨[],[]⟩,⟨[],paddedWindow w src⟩⟩,[]) := by
  let q := toomPointWidth w k
  let acc := List.replicate q false
  let sample := paddedWindow w src
  have F : 0 < k*(2*k) := Nat.mul_pos hk (by omega)
  have G : w<q := by unfold q toomPointWidth toomSlack; omega
  have L : acc.length=q := List.length_replicate
  have Is : sample.length=w := paddedWindowLength _ _
  have E : signedWordValue acc+1*(represented id sample : Int)*2^(([] : List Bool).length) =
      (represented id sample : Int) := by
    simp only [acc,signedZeroBits,List.length_nil,pow_zero,Int.one_mul,Int.mul_one,Int.zero_add]
  have Small : represented id sample < 2^(q-1) := (represented_lt id sample).trans_le
    (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by omega))
  obtain ⟨word,Len,Val,Run⟩ := mountedSignedContribution 1 acc [] sample
    (by rw [L]; omega) (by rw [L,Is,List.length_nil,Nat.zero_add]; omega)
    (by rw [L,E]; have N : 0 < (2:Int)^(q-1) := Int.pow_pos (by decide); omega)
    (by rw [L,E]; exact_mod_cast Small)
  rw [L] at Run
  have V := Val.trans E
  have R : represented id word = represented id sample := by
    have N : 0 ≤ signedWordValue word := by rw [V]; exact Int.natCast_nonneg _
    exact_mod_cast (signedWordNonnegative word N).symm.trans V
  have U : word = rightFirstValue w k src := by
    apply sameBits
    · rw [Len,L,rightFirstValue,canonicalBits_length]
    · rw [R,rightFirstValue,rightCanonicalRead _ _
        (Small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))]
  exact ⟨word,U,Run⟩

theorem flatRightFirstSiteRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (i : Fin (toomPointCount k)) (ruler src : List Bool) :
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park (rightFirstSite hk ⟨i.val,by have := i.isLt; omega⟩ ruler src))
      (flatRightOperandRef a z marks hold park (rightFirstSite hk ⟨i.val+1,by have := i.isLt; omega⟩ ruler src))
      [] (2*toomPointWidth ruler.length k+4) := by
  let q := toomPointWidth ruler.length k
  let j : Fin k := ⟨0,hk⟩
  let w := flatOperandPreparedWindow ruler src
  let points := rightFirstPoint (k := k) ruler.length i.val src
  let ports : ToomOperandPorts := ⟨w.product,w.width⟩
  let ref := flatRightOperandRef a z marks hold park
  let stay := fun s : SignedContributionState 1 => ref (flatLaterSignedAdd j i points ports s)
  let exit := fun s : SignedContributionState 1 => ref (flatLaterSignedNext j i points ports s)
  let input := fixedContributionInput 1 (List.replicate q false) [] w.chunk.rest
  let start := ref (rightFirstSite hk ⟨i.val,by have := i.isLt; omega⟩ ruler src)
  have P : points i = ⟨[],List.replicate q false⟩ := by simp [points,rightFirstPoint,flatFirstLimbPointWord,q]
  have A : toomFlatTick hk start = (stay input,[]) := by
    change (let t := toomOperandTick (.site j ⟨i.val,by have := i.isLt; omega⟩ points ports w.chunk ⟨[],[]⟩);
      (ref t.1,t.2)) = _
    simp only [toomOperandTick,dite_eq_left i.isLt,P,stay,flatLaterSignedAdd,input,fixedContributionInput]
    rfl
  have Lead : ChargedSegment (toomFlatTick hk) start (stay input) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,A,List.nil_append]⟩
  obtain ⟨word,W,E⟩ := rightFirstCanonical ruler.length k hk src
  rw [W] at E
  let out : SignedContributionState 1 := ⟨.ready,⟨[],rightFirstValue ruler.length k src⟩,⟨[],[]⟩,w.chunk⟩
  have S : ChargedSegment (toomFlatTick hk) (stay input) (exit out) [] (2*q+2+1) := by
    apply toomChargedRoute fixedContributionTick (toomFlatTick hk) rightSignedReady stay exit rightSignedIdle _ _ E rfl
    · intro s H
      rcases s with ⟨b,_,_,_⟩
      cases b <;> first | rfl | contradiction
    · intro s H
      rcases s with ⟨b,_,_,_⟩
      cases b <;> first | rfl | contradiction
  have End : exit out = ref (rightFirstSite hk ⟨i.val+1,by have := i.isLt; omega⟩ ruler src) := by
    unfold exit flatLaterSignedNext out rightFirstSite
    change ref (.site j _ (flatOperandSignedReplace (rightFirstPoint ruler.length i.val src) i
        ⟨[],rightFirstValue ruler.length k src⟩) ports w.chunk ⟨[],[]⟩) = _
    rw [rightPointAdvance]
  rw [End] at S
  obtain ⟨t,C,R⟩ := Lead.join S
  exact ⟨t,by omega,R⟩

private theorem rightFirstLoopRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (m : Nat) (M : m ≤ toomPointCount k) (ruler src : List Bool) :
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park (rightFirstSite hk ⟨0,by omega⟩ ruler src))
      (flatRightOperandRef a z marks hold park (rightFirstSite hk ⟨m,by omega⟩ ruler src))
      [] (m*(2*toomPointWidth ruler.length k+4)) := by
  induction m with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ m ih =>
    let i : Fin (toomPointCount k) := ⟨m,by omega⟩
    have A := ih (by omega)
    have B := flatRightFirstSiteRef hk a z marks hold park i ruler src
    simpa only [Nat.succ_mul,i,List.nil_append] using A.join B

theorem flatRightFirstFullRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomLeftHold B k) (park : ToomCallRails)
    (p : ToomPoints k) (left : WordHead) (ruler src : List Bool)
    (X : hold.rightSource = ⟨[],src⟩)
    (Z : hold.rightZeros = rightFirstPoint ruler.length 0 src) :
    ChargedSegment (toomFlatTick hk)
      (flatRightCopyEntryRef hk a z marks hold park p left ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩)
      (flatRightFirstEraseRef hk a z marks hold park p left ruler src)
      [] (2*ruler.length+4+toomPointCount k*(2*toomPointWidth ruler.length k+4)) := by
  let hand := rightFirstHold hold left p
  let ref := flatRightOperandRef a z marks hand park
  let n : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩
  have A := flatRightFirstCopyRef hk a z marks hold park p left ruler src X Z
  have L := rightFirstLoopRef hk a z marks hand park (toomPointCount k) (Nat.le_refl _) ruler src
  have End : toomFlatTick hk (ref (rightFirstSite hk n ruler src)) =
      (flatRightFirstEraseRef hk a z marks hold park p left ruler src,[]) := by
    let w := flatOperandPreparedWindow ruler src
    change (let t := toomOperandTick (.site ⟨0,hk⟩ n (rightFirstPoint ruler.length n.val src)
      ⟨w.product,w.width⟩ w.chunk ⟨[],[]⟩); (ref t.1,t.2)) = _
    simp only [n,toomOperandTick,Nat.lt_irrefl,dite_false,flatRightFirstEraseRef,w]
    rfl
  have G : ChargedSegment (toomFlatTick hk) (ref (rightFirstSite hk n ruler src))
      (flatRightFirstEraseRef hk a z marks hold park p left ruler src) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,End,List.nil_append]⟩
  obtain ⟨t,C,E⟩ := (A.join L).join G
  exact ⟨t,by omega,E⟩


theorem flatRightPointNeLeft {k : Nat} (a : ToomRoleLayout k) (i t : Fin (toomPointCount k)) :
    flatFanRole a (.left i) ≠ flatFanRole a (.right t) := by
  intro E
  have H := congrArg flatFanRoleDecode (a.injective E)
  rw [flatFanRoleDecode_target,flatFanRoleDecode_target] at H
  cases H

theorem flatRightPointAwayWindow {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) (v : Fin 3) :
    flatFanRole a (.right i) ≠ flatOperandRole a v := by
  intro E
  fin_cases v
  · have H := a.injective E
    cases H
  · have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change toomPointCount k+i.val = toomStackSlots k+toomPointCount k+0 at H
    unfold toomStackSlots at H
    have := i.isLt
    omega
  · have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change toomPointCount k+i.val = toomStackSlots k+toomPointCount k+1 at H
    unfold toomStackSlots at H
    have := i.isLt
    omega

theorem flatRightPointAwayDelay {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    flatFanRole a (.right i) ≠ flatOperandDelayRole a := by
  intro E
  have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change toomPointCount k+i.val = toomStackSlots k+toomPointCount k+2 at H
  unfold toomStackSlots at H
  have := i.isLt
  omega

private theorem leftPointAwayRightWindow {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) (v : Fin 3) :
    flatFanRole a (.left i) ≠ flatRightOperandRole a v := by
  fin_cases v
  · intro E
    have H := a.injective E
    cases H
  · exact flatFirstLimbPointAwayWindow a i 1
  · exact flatFirstLimbPointAwayWindow a i 2

private theorem leftRawAwayRightWindow {k : Nat} (a : ToomRoleLayout k) (v : Fin 3) :
    flatOperandRole a 0 ≠ flatRightOperandRole a v := by
  fin_cases v
  · intro E
    have H := a.injective E
    change (Sum.inl (0 : Fin 3) : ToomGlobalRole k) = .inl 1 at H
    exact (by decide : (0 : Fin 3) ≠ 1) (Sum.inl.inj H)
  · exact fun E => (by decide : (0 : Fin 3) ≠ 1) ((flatOperandRole a).injective E)
  · exact fun E => (by decide : (0 : Fin 3) ≠ 2) ((flatOperandRole a).injective E)

private theorem rightRawAwayRightPoints {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    flatRightOperandRole a 0 ≠ flatFanRole a (.right i) := by
  intro H
  have E := a.injective H
  cases E

private theorem rightRulerAwayRightPoints {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    flatRightOperandRole a 1 ≠ flatFanRole a (.right i) := Ne.symm (flatRightPointAwayWindow a i 1)

/-- The already paid original right-copy entry is the only permitted
source of this route. The reification changes only the finite phase. -/
def flatRightFirstEnter {k : Nat} (entry : FlatLeftExitBits k) : Option (FlatOperandBitState k) :=
  match entry.phase with
  | .rightCopy => some {entry.board with phase := .copy}
  | _ => none

inductive FlatRightFirstFence (k : Nat) (j : Fin k) where
  | sites (s : FlatLaterSites k j)
  | eraseGather (s : FlatLimbEraseBitState k)

def flatRightFirstFenceTick {k : Nat} {j : Fin k} (s : FlatRightFirstFence k j) :
    FlatRightFirstFence k j × List Bool :=
  match s with
  | .sites t =>
    match t.phase with
    | .site m => if m.val=toomPointCount k then
        (.eraseGather ⟨.gather,t.board.layout,t.board.bank,t.board.stack,t.board.depth⟩,[])
      else (s,[])
    | .pass _ _ => (s,[])
  | .eraseGather _ => (s,[])

/-- The original right limb-zero stage, from the actual pending raw
copy through its entire arithmetic site sequence to the charged
right .erase .gather boundary. The original left physical landmark
and all of its completed point words are preserved exactly. -/
theorem mountedToomFlatRightFirstBitsWithFrame {B : Type} {k : Nat} (hk : 0 < k)
    (entry : FlatLeftExitBits k) (At : entry.phase = .rightCopy)
    (ruler src : List Bool) (z : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (park : ToomCallRails) (leftPoints : ToomPoints k) (left : WordHead)
    (RefRaw : hold.rightSource = ⟨[],src⟩)
    (RefZeros : ∀ i, hold.rightZeros i = ⟨[],List.replicate (toomPointWidth ruler.length k) false⟩)
    (Raw : WordBitView (entry.board.bank (flatRightOperandRole entry.board.layout 0)) ⟨[],src⟩)
    (Ruler : WordBitView (entry.board.bank (flatRightOperandRole entry.board.layout 1)) ⟨[],ruler⟩)
    (Blank : WordBitView (entry.board.bank (flatRightOperandRole entry.board.layout 2)) ⟨[],[]⟩)
    (Delay : WordBitView (entry.board.bank (flatOperandDelayRole entry.board.layout)) ⟨[],[]⟩)
    (Points : ∀ i, WordBitView (entry.board.bank (flatFanRole entry.board.layout (.right i)))
      ⟨[],List.replicate (toomPointWidth ruler.length k) false⟩) :
    let j : Fin k := ⟨0,hk⟩
    let n : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩
    let q := toomPointWidth ruler.length k
    let start : FlatOperandBitState k := {entry.board with phase := .copy}
    ∃ (staged out : FlatOperandBitState k) (erase : FlatLimbEraseBitState k),
      execute flatRightCopyTick (3*ruler.length+4) start = (staged,[]) ∧
      ChargedSegment flatRightSitesTick (⟨.site ⟨0,by omega⟩,staged⟩ : FlatLaterSites k j)
         ⟨.site n,out⟩ [] (toomPointCount k*(4*q+6)) ∧
      execute flatRightFirstFenceTick 1
        (.sites (⟨.site n,out⟩ : FlatLaterSites k j)) = (.eraseGather erase,[]) ∧
      ChargedSegment (toomFlatTick hk)
        (flatRightCopyEntryRef hk entry.board.layout z marks hold park leftPoints left ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩)
        (flatRightFirstEraseRef hk entry.board.layout z marks hold park leftPoints left ruler src)
        [] (2*ruler.length+4+toomPointCount k*(2*q+4)) ∧
      erase.layout = entry.board.layout ∧ erase.stack = entry.board.stack ∧ erase.depth = entry.board.depth ∧
      erase.bank (flatOperandRole erase.layout 0) = entry.board.bank (flatOperandRole entry.board.layout 0) ∧
      (∀ i, erase.bank (flatFanRole erase.layout (.left i)) = entry.board.bank (flatFanRole entry.board.layout (.left i))) ∧
      (∀ i, WordBitView (erase.bank (flatFanRole erase.layout (.right i)))
        ⟨[],canonicalBits q (represented id (paddedWindow ruler.length src))⟩) ∧
      WordBitView (erase.bank (flatRightOperandRole erase.layout 0)) (flatOperandPreparedWindow ruler src).product ∧
      WordBitView (erase.bank (flatRightOperandRole erase.layout 1)) ⟨[],ruler⟩ ∧
      WordBitView (erase.bank (flatRightOperandRole erase.layout 2)) ⟨[],paddedWindow ruler.length src⟩ ∧
      WordBitView (erase.bank (flatOperandDelayRole erase.layout)) ⟨[],[]⟩ ∧
      erase.phase = .gather ∧ flatRightFirstEnter entry = some start ∧
      (∀ x, (∀ v, x ≠ flatRightOperandRole entry.board.layout v) →
        (∀ i, x ≠ flatFanRole entry.board.layout (.right i)) →
        x ≠ flatOperandDelayRole entry.board.layout → erase.bank x = entry.board.bank x) := by
  intro j n q start
  obtain ⟨staged,Copy,Stage,F,W⟩ :=
    mountedToomFlatRightWindowBits hk start ruler src rfl Raw Ruler Blank
  have Fl : staged.layout = entry.board.layout := F.layout
  have DP : WordBitView (staged.bank (flatOperandDelayRole staged.layout)) ⟨[],[]⟩ := by
    have H (v : Fin 3) : flatOperandDelayRole entry.board.layout ≠ flatRightOperandRole entry.board.layout v := by
      fin_cases v
      · intro E
        have K := entry.board.layout.injective E
        cases K
      · exact flatOperandDelayAwayWindow entry.board.layout 1
      · exact flatOperandDelayAwayWindow entry.board.layout 2
    have K : staged.bank (flatOperandDelayRole entry.board.layout) = entry.board.bank (flatOperandDelayRole entry.board.layout) :=
      F.other _ H
    rw [Fl,K]
    exact Delay
  have PP (i : Fin (toomPointCount k)) :
      WordBitView (staged.bank (flatFanRole staged.layout (.right i))) ⟨[],List.replicate q false⟩ := by
    have H (v : Fin 3) : flatFanRole entry.board.layout (.right i) ≠ flatRightOperandRole entry.board.layout v := by
      fin_cases v
      · exact Ne.symm (rightRawAwayRightPoints _ _)
      · exact flatRightPointAwayWindow _ _ 1
      · exact flatRightPointAwayWindow _ _ 2
    have K : staged.bank (flatFanRole entry.board.layout (.right i)) =
        entry.board.bank (flatFanRole entry.board.layout (.right i)) := F.other _ H
    rw [Fl,K]
    exact Points i
  obtain ⟨out,Loop,Eval,Delay',Sample,K⟩ :=
    mountedToomFlatRightFirstSitesBits hk staged ruler.length src Stage PP DP (W 2)
  let erase : FlatLimbEraseBitState k := ⟨.gather,out.layout,out.bank,out.stack,out.depth⟩
  have Fence : execute flatRightFirstFenceTick 1 (.sites (⟨.site n,out⟩ : FlatLaterSites k j)) =
      (.eraseGather erase,[]) := by simp only [execute.eq_2,execute.eq_1,flatRightFirstFenceTick,n,ite_true,erase,List.nil_append]
  have LogicalZeros : hold.rightZeros = rightFirstPoint ruler.length 0 src := by
    funext i
    rw [RefZeros i]
    simp only [rightFirstPoint,flatFirstLimbPointWord,Nat.not_lt_zero,ite_false]
  have Ref := flatRightFirstFullRef hk entry.board.layout z marks hold park leftPoints left ruler src RefRaw LogicalZeros
  have L : out.layout = entry.board.layout := K.layout.trans Fl
  have Left (i : Fin (toomPointCount k)) :
      out.bank (flatFanRole out.layout (.left i)) = entry.board.bank (flatFanRole entry.board.layout (.left i)) := by
    rw [K.layout]
    -- Left delay disjointness is obtained from the finite loan addresses.
    have D' : flatFanRole staged.layout (.left i) ≠ flatOperandDelayRole staged.layout := by
      intro N
      have E := congrArg Fin.val (Sum.inr.inj (staged.layout.injective N))
      change i.val = toomStackSlots k+toomPointCount k+2 at E
      have := i.isLt
      omega
    rw [K.other _ (flatRightPointNeLeft staged.layout i) D' (leftPointAwayRightWindow staged.layout i 2),Fl]
    exact F.other _ (leftPointAwayRightWindow entry.board.layout i)
  have KeepLeft : out.bank (flatOperandRole out.layout 0) = entry.board.bank (flatOperandRole entry.board.layout 0) := by
    rw [K.layout]
    have P' (i : Fin (toomPointCount k)) : flatOperandRole staged.layout 0 ≠ flatFanRole staged.layout (.right i) := by
      intro E
      have T := staged.layout.injective E
      cases T
    rw [K.other _ P' (Ne.symm (flatOperandDelayAwayWindow staged.layout 0)) (leftRawAwayRightWindow staged.layout 2),Fl]
    exact F.other _ (leftRawAwayRightWindow entry.board.layout)
  have Right : WordBitView (out.bank (flatRightOperandRole out.layout 0)) (flatOperandPreparedWindow ruler src).product := by
    rw [K.layout,K.other _ (rightRawAwayRightPoints staged.layout)
      (by intro E; have H := staged.layout.injective E; cases H)
      (by intro E; have H := staged.layout.injective E; cases H)]
    exact W 0
  have Y : WordBitView (out.bank (flatRightOperandRole out.layout 1)) ⟨[],ruler⟩ := by
    rw [K.layout,K.other _ (rightRulerAwayRightPoints staged.layout)
      (Ne.symm (flatOperandDelayAwayWindow staged.layout 1))
      (show flatRightOperandRole staged.layout 1 ≠ flatRightOperandRole staged.layout 2 from
        fun E => (by decide : (1:Fin 3) ≠ 2) ((flatOperandRole staged.layout).injective E))]
    exact W 1
  refine ⟨staged,out,erase,Copy,Loop,Fence,Ref,L,K.stack.trans F.stack,K.depth.trans F.depth,
    KeepLeft,Left,Eval,Right,Y,Sample,Delay',rfl,by rw [flatRightFirstEnter,At],?_⟩
  intro x A B D
  have E := K.other x (by rw [Fl]; exact B) (by rw [Fl]; exact D) (by rw [Fl]; exact A 2)
  exact E.trans (F.other x A)

/-- The prior right-first result, with its exact original API. -/
theorem mountedToomFlatRightFirstBits {B : Type} {k : Nat} (hk : 0 < k)
    (entry : FlatLeftExitBits k) (At : entry.phase = .rightCopy)
    (ruler src : List Bool) (z : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (park : ToomCallRails) (leftPoints : ToomPoints k) (left : WordHead)
    (RefRaw : hold.rightSource = ⟨[],src⟩)
    (RefZeros : ∀ i, hold.rightZeros i = ⟨[],List.replicate (toomPointWidth ruler.length k) false⟩)
    (Raw : WordBitView (entry.board.bank (flatRightOperandRole entry.board.layout 0)) ⟨[],src⟩)
    (Ruler : WordBitView (entry.board.bank (flatRightOperandRole entry.board.layout 1)) ⟨[],ruler⟩)
    (Blank : WordBitView (entry.board.bank (flatRightOperandRole entry.board.layout 2)) ⟨[],[]⟩)
    (Delay : WordBitView (entry.board.bank (flatOperandDelayRole entry.board.layout)) ⟨[],[]⟩)
    (Points : ∀ i, WordBitView (entry.board.bank (flatFanRole entry.board.layout (.right i)))
      ⟨[],List.replicate (toomPointWidth ruler.length k) false⟩) :
    let j : Fin k := ⟨0,hk⟩
    let n : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩
    let q := toomPointWidth ruler.length k
    let start : FlatOperandBitState k := {entry.board with phase := .copy}
    ∃ (staged out : FlatOperandBitState k) (erase : FlatLimbEraseBitState k),
      execute flatRightCopyTick (3*ruler.length+4) start = (staged,[]) ∧
      ChargedSegment flatRightSitesTick (⟨.site ⟨0,by omega⟩,staged⟩ : FlatLaterSites k j)
         ⟨.site n,out⟩ [] (toomPointCount k*(4*q+6)) ∧
      execute flatRightFirstFenceTick 1
        (.sites (⟨.site n,out⟩ : FlatLaterSites k j)) = (.eraseGather erase,[]) ∧
      ChargedSegment (toomFlatTick hk)
        (flatRightCopyEntryRef hk entry.board.layout z marks hold park leftPoints left ⟨[],ruler⟩ ⟨[],[]⟩ ⟨[],[]⟩)
        (flatRightFirstEraseRef hk entry.board.layout z marks hold park leftPoints left ruler src)
        [] (2*ruler.length+4+toomPointCount k*(2*q+4)) ∧
      erase.layout = entry.board.layout ∧ erase.stack = entry.board.stack ∧ erase.depth = entry.board.depth ∧
      erase.bank (flatOperandRole erase.layout 0) = entry.board.bank (flatOperandRole entry.board.layout 0) ∧
      (∀ i, erase.bank (flatFanRole erase.layout (.left i)) = entry.board.bank (flatFanRole entry.board.layout (.left i))) ∧
      (∀ i, WordBitView (erase.bank (flatFanRole erase.layout (.right i)))
        ⟨[],canonicalBits q (represented id (paddedWindow ruler.length src))⟩) ∧
      WordBitView (erase.bank (flatRightOperandRole erase.layout 0)) (flatOperandPreparedWindow ruler src).product ∧
      WordBitView (erase.bank (flatRightOperandRole erase.layout 1)) ⟨[],ruler⟩ ∧
      WordBitView (erase.bank (flatRightOperandRole erase.layout 2)) ⟨[],paddedWindow ruler.length src⟩ ∧
      WordBitView (erase.bank (flatOperandDelayRole erase.layout)) ⟨[],[]⟩ ∧
      erase.phase = .gather ∧ flatRightFirstEnter entry = some start := by
  intro j n q start
  obtain ⟨staged,out,erase,C,S,G,R,L,Z,U,E,P,V,X,Y,Q,D,H,I,_⟩ :=
    mountedToomFlatRightFirstBitsWithFrame hk entry At ruler src z marks hold park leftPoints left
      RefRaw RefZeros Raw Ruler Blank Delay Points
  exact ⟨staged,out,erase,C,S,G,R,L,Z,U,E,P,V,X,Y,Q,D,H,I⟩

end PrimeFieldTapeLedger.ReducedAddTape
