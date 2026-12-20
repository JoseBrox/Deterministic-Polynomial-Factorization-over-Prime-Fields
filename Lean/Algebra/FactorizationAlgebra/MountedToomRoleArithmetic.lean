import FactorizationAlgebra.MountedToomGlobalRoles
import FactorizationAlgebra.MountedToomStackDescent
import FactorizationAlgebra.MountedToomLayer

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Global logical frame with no shadow parent state. The raw triple
and nine side slots are split as in the actual active Toom layer. -/
private def commonRoleHeads {k : Nat} (h : ToomPendingReadback k) (p : ToomCallRails)
    (j : Fin 9) : WordHead :=
  match j.val with
  | 0 => h.rails.ruler
  | 1 => h.rails.scratch
  | 2 => h.rails.delay
  | 3 => h.finish.accumulator
  | 4 => h.finish.ruler
  | 5 => h.finish.scratch
  | 6 => p.left
  | 7 => p.right
  | _ => p.product

private def rawRoleHeads {k : Nat} (h : ToomPendingReadback k) (j : Fin 3) : WordHead :=
  match j.val with
  | 0 => h.rails.leftSource
  | 1 => h.rails.rightSource
  | _ => h.finish.output

def toomRoleFrameHeads {k : Nat} (slots : ToomChildSlots k) (h : ToomPendingReadback k)
    (p : ToomCallRails) : ToomPhysicalPorts k :=
  Sum.elim (rawRoleHeads h)
    (Fin.append (Fin.append (toomChildStackSlots slots) h.finish.delays) (commonRoleHeads h p))

def toomRolePointBank {k : Nat} (p : ToomPhysicalPorts k) : ToomChildSlots k :=
  toomChildUnstackSlots (fun i => p (.inr (Fin.castAdd 9 (Fin.castAdd (toomPointCount k) i))))

def toomRolePending {k : Nat} (p : ToomPhysicalPorts k) : ToomPendingReadback k :=
  let n := toomPointCount k
  let c (j : Fin 9) := p (.inr (Fin.natAdd (toomStackSlots k+n) j))
  ⟨⟨p (.inl 0),p (.inl 1),c 0,c 1,c 2⟩,
    ⟨fun j => p (.inr (Fin.castAdd 9 (Fin.natAdd (toomStackSlots k) j))),
      c 3,c 4,c 5,p (.inl 2)⟩⟩

def toomRoleParking {k : Nat} (p : ToomPhysicalPorts k) : ToomCallRails :=
  ⟨p (toomRolePark 0),p (toomRolePark 1),p (toomRolePark 2)⟩

private theorem frameRoleRaw {k : Nat} (slots : ToomChildSlots k) (h : ToomPendingReadback k)
    (parking : ToomCallRails) (r : Fin 3) :
    toomRoleFrameHeads slots h parking (.inl r) = rawRoleHeads h r := rfl

private theorem frameRolePointIndex {k : Nat} (slots : ToomChildSlots k) (h : ToomPendingReadback k)
    (parking : ToomCallRails) (j : Fin (toomStackSlots k)) :
    toomRoleFrameHeads slots h parking (.inr (Fin.castAdd 9 (Fin.castAdd (toomPointCount k) j))) =
      toomChildStackSlots slots j := by
  change Fin.append (Fin.append (toomChildStackSlots slots) h.finish.delays) (commonRoleHeads h parking)
    (Fin.castAdd 9 (Fin.castAdd (toomPointCount k) j)) = _
  rw [Fin.append_left,Fin.append_left]

private theorem frameRoleDelay {k : Nat} (slots : ToomChildSlots k) (h : ToomPendingReadback k)
    (parking : ToomCallRails) (j : Fin (toomPointCount k)) :
    toomRoleFrameHeads slots h parking (.inr (Fin.castAdd 9 (Fin.natAdd (toomStackSlots k) j))) =
      h.finish.delays j := by
  change Fin.append (Fin.append (toomChildStackSlots slots) h.finish.delays) (commonRoleHeads h parking)
    (Fin.castAdd 9 (Fin.natAdd (toomStackSlots k) j)) = _
  rw [Fin.append_left,Fin.append_right]

private theorem frameRoleCommon {k : Nat} (slots : ToomChildSlots k) (h : ToomPendingReadback k)
    (parking : ToomCallRails) (j : Fin 9) :
    toomRoleFrameHeads slots h parking (.inr (Fin.natAdd (toomStackSlots k+toomPointCount k) j)) =
      commonRoleHeads h parking j := by
  change Fin.append (Fin.append (toomChildStackSlots slots) h.finish.delays) (commonRoleHeads h parking)
    (Fin.natAdd (toomStackSlots k+toomPointCount k) j) = _
  rw [Fin.append_right]

theorem toomRoleDecodeFrame {k : Nat} (slots : ToomChildSlots k) (h : ToomPendingReadback k)
    (p : ToomCallRails) :
    let f := toomRoleFrameHeads slots h p
    toomRolePointBank f = slots ∧ toomRolePending f = h ∧ toomRoleParking f = p := by
  constructor
  · simp only [toomRolePointBank,frameRolePointIndex,toomChildUnstackIdentity]
  · have A : toomRolePending (toomRoleFrameHeads slots h p) = h := by
      rcases h with ⟨⟨_,_,_,_,_⟩,⟨_,_,_,_,_⟩⟩
      simp only [toomRolePending,frameRoleCommon,frameRoleDelay,frameRoleRaw]
      rfl
    exact ⟨A,by
      cases p
      simp only [toomRoleParking,toomRolePark,frameRoleCommon]
      rfl⟩

/-- The arithmetic site route selects the actual left/right/result
heads of the mounted evaluation bank, not a separately encoded view. -/
theorem toomRoleFrameSite {k : Nat} (slots : ToomChildSlots k) (h : ToomPendingReadback k)
    (parking : ToomCallRails) (i : Fin (toomPointCount k)) :
    let f := toomRoleFrameHeads slots h parking
    f (toomRolePoint i 0) = slots.left i ∧ f (toomRolePoint i 1) = slots.right i ∧
      f (toomRolePoint i 2) = slots.product i := by
  let n := toomPointCount k
  let port (j : Fin (toomStackSlots k)) : ToomGlobalRole k :=
    .inr (Fin.castAdd 9 (Fin.castAdd n j))
  have A : toomRolePoint i 0 = port (Fin.castAdd n (Fin.castAdd n i)) := by
    apply congrArg Sum.inr
    apply Fin.ext
    change i.val+0*n=i.val
    simp
  have B : toomRolePoint i 1 = port (Fin.castAdd n (Fin.natAdd n i)) := by
    apply congrArg Sum.inr
    apply Fin.ext
    change i.val+1*n=n+i.val
    omega
  have C : toomRolePoint i 2 = port (Fin.natAdd (n+n) i) := by
    apply congrArg Sum.inr
    apply Fin.ext
    change i.val+2*n=n+n+i.val
    omega
  dsimp only
  rw [A,B,C]
  refine ⟨(frameRolePointIndex slots h parking (Fin.castAdd n (Fin.castAdd n i))).trans ?_,
    (frameRolePointIndex slots h parking (Fin.castAdd n (Fin.natAdd n i))).trans ?_,
    (frameRolePointIndex slots h parking (Fin.natAdd (n+n) i)).trans ?_⟩
  · dsimp only [n]
    rw [toomChildStackSlots,Fin.append_left,Fin.append_left]
  · dsimp only [n]
    rw [toomChildStackSlots,Fin.append_left,Fin.append_right]
  · dsimp only [n]
    rw [toomChildStackSlots,Fin.append_right]

/-- A child owns the unique global stack and layout until it returns.
Nothing in the arithmetic controller retains a shadow frame while the
child runs. Its ports are the newly blank physical loans, not a
depth-specific allocation. -/
abbrev ToomGlobalChildBank (B : Type) (k : Nat) := B × (Fin (toomRoleLoanCount k) → WordHead)

structure ToomGlobalChild (B S : Type) (k : Nat) where
  enter : ReusableProductPorts (ToomGlobalChildBank B k) → ToomRoleLayout k → ToomRoleStack k → S
  tick : S → S × List Bool
  leave : S → Option (ReusableProductPorts (ToomGlobalChildBank B k) × ToomRoleLayout k × ToomRoleStack k)

structure ToomGlobalChildBound {B S : Type} {k : Nat} (P : ToomGlobalChild B S k)
    (bank : B) (q C : Nat) : Prop where
  idle : ∀ s, (P.leave s).isSome = true → P.tick s = (s,[])
  run : ∀ (x y : List Bool), x.length = q → y.length = q → ∀ layout stack,
    ∃ t ≤ C, ∃ prod : List Bool,
      P.leave (execute P.tick t (P.enter ⟨(bank,toomRoleBlankLoans k),⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩ layout stack)).1 =
        some (⟨(bank,toomRoleBlankLoans k),⟨[],x⟩,⟨[],y⟩,⟨[],prod⟩⟩,layout,stack) ∧
      (execute P.tick t (P.enter ⟨(bank,toomRoleBlankLoans k),⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩ layout stack)).2 = [] ∧
      represented id prod = represented id x * represented id y ∧ prod.length ≤ 2*q

inductive ToomRoleArithmeticState (B S : Type) (k : Nat) where
  | choose (count : ToomStackTag k) (bank : B) (layout : ToomRoleLayout k)
      (p : ToomPhysicalPorts k) (stack : ToomRoleStack k)
  | saving (bank : B) (s : ToomRoleMachine k)
  | active (s : S)
  | restoring (bank : B) (s : ToomRoleMachine k)
  | ready (bank : B) (layout : ToomRoleLayout k) (p : ToomPhysicalPorts k) (stack : ToomRoleStack k)
  | bad

private def routedDone {k : Nat} : ToomRoleMachine k → Bool
  | .ready _ _ _ _ [] => true
  | _ => false

private theorem routedIdle {k : Nat} (s : ToomRoleMachine k) (h : routedDone s = true) :
    toomGlobalRoleTick s = (s,[]) := by
  cases s with
  | ready _ _ _ _ todo => cases todo <;> first | rfl | contradiction
  | push _ _ _ _ => contradiction
  | pop _ _ _ _ => contradiction

private def beginGlobalChild {B S : Type} {k : Nat} (P : ToomGlobalChild B S k)
    (bank : B) (s : ToomRoleMachine k) : ToomRoleArithmeticState B S k :=
  match s with
  | .ready a p stack _ [] =>
    let r := routeToomRaw a p
    .active (P.enter ⟨(bank,routeToomLoans a p),r 0,r 1,r 2⟩ a stack)
  | _ => .bad

private def endGlobalChild {B S : Type} {k : Nat} (P : ToomGlobalChild B S k)
    (s : S) : ToomRoleArithmeticState B S k :=
  match P.leave s with
  | some (p,a,stack) =>
    let r (i : Fin 3) := match i.val with | 0 => p.left | 1 => p.right | _ => p.product
    .restoring p.bank.1 (.ready a (routeToomPhysical a r p.bank.2) stack none [.returnFrame])
  | none => .active s

private def resumeFromGlobal {B S : Type} {k : Nat} (bank : B)
    (s : ToomRoleMachine k) : ToomRoleArithmeticState B S k :=
  match s with
  | .ready a p stack (some i) [] => .choose (nextStackSite i) bank a p stack
  | _ => .bad

/-- The arithmetic phase, not an external stream, decides which site
calls. Each routing stage consumes exactly one internally issued
call or return marker, then gives the real owned ports back. -/
def toomRoleArithmeticTick {B S : Type} {k : Nat} (P : ToomGlobalChild B S k) :
    ToomRoleArithmeticState B S k → ToomRoleArithmeticState B S k × List Bool
  | .choose count bank a p stack =>
    if h : count.val < toomPointCount k then (.saving bank (.ready a p stack none [.call ⟨count.val,h⟩]),[])
    else (.ready bank a p stack,[])
  | .saving bank s =>
    if routedDone s then (beginGlobalChild P bank s,[])
    else let v := toomGlobalRoleTick s; (.saving bank v.1,v.2)
  | .active s =>
    if (P.leave s).isSome then (endGlobalChild P s,[])
    else let v := P.tick s; (.active v.1,v.2)
  | .restoring bank s =>
    if routedDone s then (resumeFromGlobal bank s,[])
    else let v := toomGlobalRoleTick s; (.restoring bank v.1,v.2)
  | s@(.ready _ _ _ _) | s@.bad => (s,[])

/-- Runtime consumes the parent at its actual child boundary. The
global layout relates these nominal heads to fixed physical tape
identities; no tape word gets copied by the entry/exit. -/
def beginToomRoleArithmetic {B S : Type} {k : Nat} (a : ToomRoleLayout k)
    (s : MountedToomLayerState B Unit k) (parking : ToomCallRails) (stack : ToomRoleStack k) :
    Option (ToomRoleArithmeticState B S k) :=
  match s with
  | .children (.choose count bank slots) h =>
    let logical := toomRoleFrameHeads slots h parking
    some (.choose count bank a (fun j => logical (a.symm j)) stack)
  | _ => none

def leaveToomRoleArithmetic {B S : Type} {k : Nat} (s : ToomRoleArithmeticState B S k) :
    Option (MountedToomLayerState B Unit k × ToomCallRails × ToomRoleLayout k × ToomRoleStack k) :=
  match s with
  | .ready bank a p stack =>
    let f := fun j => p (a j)
    some (.children (.ready bank (toomRolePointBank f)) (toomRolePending f),toomRoleParking f,a,stack)
  | _ => none

def toomRoleArithmeticSiteBudget (k D C : Nat) : Nat :=
  toomRolePushBudget k D+toomRolePopBudget k D+C+4

/-- One complete actual site dispatch: the selected evaluation
operands are multiplied on the same global frame, every other
physical word is unchanged, and the exact older cursor is used to
resume the actual parent program counter. -/
theorem mountedToomRoleArithmeticSite {B S : Type} {k : Nat}
    (P : ToomGlobalChild B S k) (Mbank : B) (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) {q D C : Nat}
    (x y : List Bool) (X : x.length=q) (Y : y.length=q)
    (HX : p (a (toomRolePoint i 0)) = ⟨[],x⟩)
    (HY : p (a (toomRolePoint i 1)) = ⟨[],y⟩)
    (HZ : p (a (toomRolePoint i 2)) = ⟨[],[]⟩)
    (rewound : ∀ j, (p j).past=[]) (fit : ∀ j, (p j).rest.length ≤ D)
    (M : ToomGlobalChildBound P Mbank q C) :
    ∃ record,
      represented id record = represented id x*represented id y ∧ record.length ≤ 2*q ∧
      let out := fun j => if j = a (toomRolePoint i 2) then (⟨[],record⟩ : WordHead) else p j
      ChargedSegment (toomRoleArithmeticTick P)
        (.choose ⟨i.val,by have := i.isLt; omega⟩ Mbank a p older)
        (.choose (nextStackSite i) Mbank a out older) [] (toomRoleArithmeticSiteBudget k D C) := by
  let b := toomChildRoleLayout a i
  let image := toomRoleImage a i p older
  let inp := routeToomPhysical b (routeToomRaw b p) (toomRoleBlankLoans k)
  let call : ToomRoleMachine k := .ready a p older none [.call i]
  let saved : ToomRoleMachine k := .ready b inp image none []
  have A : ChargedSegment (toomRoleArithmeticTick P) (.choose ⟨i.val,by have := i.isLt; omega⟩ Mbank a p older)
      (.saving Mbank call) [] 1 := by
    exact ⟨1,Nat.le_refl _,by simp [execute,toomRoleArithmeticTick,call,i.isLt]⟩
  obtain ⟨t,ht,T⟩ := mountedToomRolePush a i p older none [] D rewound fit
  have B := toomChargedRoute toomGlobalRoleTick (toomRoleArithmeticTick P) routedDone
    (.saving Mbank) (beginGlobalChild P Mbank) routedIdle
    (fun s h => by simp [toomRoleArithmeticTick,h]) (fun s h => by simp [toomRoleArithmeticTick,h]) T rfl
  have E : beginGlobalChild P Mbank saved =
      .active (P.enter ⟨(Mbank,toomRoleBlankLoans k),⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩ b image) := by
    change ToomRoleArithmeticState.active
        (P.enter ⟨(Mbank,routeToomLoans b inp),routeToomRaw b inp 0,routeToomRaw b inp 1,routeToomRaw b inp 2⟩ b image) = _
    rw [show routeToomRaw b inp = routeToomRaw b p from routeToomRawPhysical _ _ _,
      show routeToomLoans b inp = toomRoleBlankLoans k from routeToomLoansPhysical _ _ _]
    simp only [b,routeToomActualSite,HX,HY,HZ]
  change ChargedSegment (toomRoleArithmeticTick P) (.saving Mbank call)
      (beginGlobalChild P Mbank saved) [] _ at B
  rw [E] at B
  let started := P.enter ⟨(Mbank,toomRoleBlankLoans k),⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩ b image
  obtain ⟨u,hu,record,U,Z,V,L⟩ := M.run x y X Y b image
  let stop := (execute P.tick u started).1
  change P.leave stop = some (⟨(Mbank,toomRoleBlankLoans k),⟨[],x⟩,⟨[],y⟩,⟨[],record⟩⟩,b,image) at U
  have U' : execute P.tick u started = (stop,[]) := Prod.ext rfl Z
  have C' := toomChargedRoute P.tick (toomRoleArithmeticTick P) (fun s => (P.leave s).isSome)
    (.active) (endGlobalChild P) M.idle
    (fun s h => by simp [toomRoleArithmeticTick,h]) (fun s h => by simp [toomRoleArithmeticTick,h]) U'
    (by rw [U]; rfl)
  let ret (r : Fin 3) : WordHead := match r.val with | 0 => ⟨[],x⟩ | 1 => ⟨[],y⟩ | _ => ⟨[],record⟩
  let returning := routeToomPhysical b ret (toomRoleBlankLoans k)
  have R : endGlobalChild P stop = .restoring Mbank (.ready b returning image none [.returnFrame]) := by
    simp only [endGlobalChild,U,returning,ret]
  rw [R] at C'
  obtain ⟨v,hv,Q⟩ := mountedToomRolePop a i p older ret none [] D rewound fit
  have F := toomChargedRoute toomGlobalRoleTick (toomRoleArithmeticTick P) routedDone
    (.restoring Mbank) (resumeFromGlobal Mbank) routedIdle
    (fun s h => by simp [toomRoleArithmeticTick,h]) (fun s h => by simp [toomRoleArithmeticTick,h]) Q rfl
  let out := fun j => if j = a (toomRolePoint i 2) then (⟨[],record⟩ : WordHead) else p j
  have Different (r s : Fin 3) (hne : r ≠ s) :
      a (toomRolePoint i r) ≠ a (toomRolePoint i s) := by
    intro E'
    apply hne
    have H := congrArg Fin.val (Sum.inr.inj (a.injective E'))
    change i.val+r.val*toomPointCount k=i.val+s.val*toomPointCount k at H
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt) (by omega))
  have W : routeToomPhysical b ret (routeToomLoans b p) = out := by
    funext j
    by_cases H : ∃ rail, j = a (toomRolePoint i rail)
    · obtain ⟨rail,rfl⟩ := H
      have K := toomRoleReattached a p i ret rail
      change routeToomPhysical b ret (routeToomLoans b p) (a (toomRolePoint i rail)) = ret rail at K
      rw [K]
      have N0 := Different 0 2 (by decide)
      have N1 := Different 1 2 (by decide)
      fin_cases rail
      · change (⟨[],x⟩ : WordHead) = if a (toomRolePoint i 0) = a (toomRolePoint i 2) then ⟨[],record⟩ else p (a (toomRolePoint i 0))
        rw [ite_eq_right N0,HX]
      · change (⟨[],y⟩ : WordHead) = if a (toomRolePoint i 1) = a (toomRolePoint i 2) then ⟨[],record⟩ else p (a (toomRolePoint i 1))
        rw [ite_eq_right N1,HY]
      · change (⟨[],record⟩ : WordHead) = if a (toomRolePoint i 2) = a (toomRolePoint i 2) then ⟨[],record⟩ else p (a (toomRolePoint i 2))
        rw [ite_eq_left rfl]
    · have I (r : Fin 3) : j ≠ a (toomRolePoint i r) := fun h => H ⟨r,h⟩
      simpa only [out,ite_eq_right (I 2)] using toomRoleInactiveUnchanged a i p ret j I
  change ChargedSegment (toomRoleArithmeticTick P)
    (.restoring Mbank (.ready b returning image none [.returnFrame]))
    (.choose (nextStackSite i) Mbank a (routeToomPhysical b ret (routeToomLoans b p)) older) [] _ at F
  rw [W] at F
  obtain ⟨cost,G,K⟩ := (((A.join B).join C').join F)
  refine ⟨record,V,L,cost,?_,K⟩
  unfold toomRoleArithmeticSiteBudget
  omega

inductive ToomCutoffPhase (T : Nat) where
  | probe (tested : Fin (T+1))
  | rewind (base : Bool)
  | ready (base : Bool)

structure ToomCutoffState (T : Nat) where
  phase : ToomCutoffPhase T
  source : WordHead

/-- Decide whether this actual mounted word has at most T cells. A
finite counter saturates at T; the next physical cell distinguishes
equality from overflow. The same head is rewound before dispatch. -/
def toomCutoffTick {T : Nat} (s : ToomCutoffState T) : ToomCutoffState T × List Bool :=
  match s.phase with
  | .probe c =>
    match s.source.rest with
    | [] => ({s with phase := .rewind true},[])
    | b::bs =>
      if h : c.val<T then
        (⟨.probe ⟨c.val+1,by omega⟩,s.source.advance b bs⟩,[])
      else ({s with phase := .rewind false},[])
  | .rewind base =>
    match s.source.past with
    | [] => ({s with phase := .ready base},[])
    | b::bs => (⟨.rewind base,⟨bs,b::s.source.rest⟩⟩,[])
  | .ready _ => (s,[])

private theorem cutoffScan (T : Nat) (pref more past : List Bool) (c : Fin (T+1))
    (h : c.val+pref.length ≤ T) :
    execute toomCutoffTick pref.length (⟨.probe c,⟨past,pref++more⟩⟩ : ToomCutoffState T) =
      (⟨.probe ⟨c.val+pref.length,by omega⟩,⟨pref.reverse++past,more⟩⟩,[]) := by
  induction pref generalizing c past with
  | nil => rfl
  | cons b pref ih =>
    let j : Fin (T+1) := ⟨c.val+1,by simp only [List.length_cons] at h; omega⟩
    have H : c.val<T := by simp only [List.length_cons] at h; omega
    have F := ih (b::past) j (by
      change c.val+1+pref.length ≤ T
      simp only [List.length_cons] at h
      omega)
    dsimp only [j] at F
    change execute toomCutoffTick (pref.length+1)
      (⟨.probe c,⟨past,(b::pref)++more⟩⟩ : ToomCutoffState T) =
      (⟨.probe ⟨c.val+(pref.length+1),by simpa only [List.length_cons] using Nat.lt_succ_of_le h⟩,
        ⟨(b::pref).reverse++past,more⟩⟩,[])
    rw [execute.eq_2]
    simp only [List.cons_append,toomCutoffTick,H,dite_true,WordHead.advance,F,List.nil_append,
      List.reverse_cons,List.append_assoc]
    have K : (⟨c.val+1+pref.length,by have := j.isLt; simp only [List.length_cons] at h; omega⟩ : Fin (T+1)) =
        ⟨c.val+(pref.length+1),by simp only [List.length_cons] at h; omega⟩ :=
      Fin.ext (by change c.val+1+pref.length=c.val+(pref.length+1); omega)
    rw [K]

private theorem cutoffRewind (T : Nat) (base : Bool) (past rest : List Bool) :
    execute toomCutoffTick (past.length+1) (⟨.rewind base,⟨past,rest⟩⟩ : ToomCutoffState T) =
        (⟨.ready base,⟨[],past.reverse++rest⟩⟩,[]) := by
  induction past generalizing rest with
  | nil => rfl
  | cons b past ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [toomCutoffTick,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem mountedToomCutoff (T : Nat) (xs : List Bool) :
    execute toomCutoffTick (2*min xs.length T+2)
      (⟨.probe ⟨0,by omega⟩,⟨[],xs⟩⟩ : ToomCutoffState T) =
      (⟨.ready (decide (xs.length ≤ T)),⟨[],xs⟩⟩,[]) := by
  let pre := xs.take T
  let post := xs.drop T
  let u := min xs.length T
  have E : pre++post = xs := List.take_append_drop T xs
  have L : pre.length = u := by simp [pre,u,Nat.min_comm]
  have h : u≤T := min_le_right _ _
  have K := cutoffScan T pre post [] ⟨0,by omega⟩ (by simp only [L]; omega)
  simp only [E,L,Nat.zero_add,List.append_nil] at K
  let middle : ToomCutoffState T := ⟨.probe ⟨u,by omega⟩,⟨pre.reverse,post⟩⟩
  let flag := decide (xs.length ≤ T)
  have J : toomCutoffTick middle = (⟨.rewind flag,⟨pre.reverse,post⟩⟩,[]) := by
    by_cases H : xs.length ≤ T
    · have R : post=[] := List.drop_eq_nil_of_le H
      simp [middle,toomCutoffTick,R,flag,H]
    · have N : ¬ post=[] := by
        intro Z
        apply H
        exact (List.drop_eq_nil_iff).mp Z
      cases Z : post with
      | nil => exact False.elim (N Z)
      | cons b bs =>
        have U : u=T := min_eq_right (Nat.lt_of_not_ge H).le
        simp [middle,toomCutoffTick,Z,flag,H,U]
  have B := cutoffRewind T flag pre.reverse post
  simp only [List.length_reverse,L,List.reverse_reverse,E] at B
  change execute toomCutoffTick (2*u+2) _ = _
  rw [show 2*u+2 = u+((u+1)+1) by omega,execute_add,K]
  change ((execute toomCutoffTick ((u+1)+1) middle).1,
    [] ++ (execute toomCutoffTick ((u+1)+1) middle).2) = _
  rw [execute.eq_2,J]
  simp only [B,List.nil_append]
  rfl

structure ToomCutoffHold (B : Type) (k : Nat) where
  bank : ToomGlobalChildBank B k
  right : WordHead
  product : WordHead
  layout : ToomRoleLayout k
  stack : ToomRoleStack k

inductive ToomWidthDispatchState (B L R : Type) (k T : Nat) where
  | probe (s : ToomCutoffState T) (h : ToomCutoffHold B k)
  | base (s : L)
  | toom (s : R)

private def cutoffDone {T : Nat} (s : ToomCutoffState T) : Bool :=
  match s.phase with | .ready _ => true | _ => false

private theorem cutoffIdle {T : Nat} (s : ToomCutoffState T) (h : cutoffDone s = true) :
    toomCutoffTick s = (s,[]) := by
  rcases s with ⟨a,_⟩
  cases a <;> first | rfl | contradiction

private def issueWidthCutoff {B L R : Type} {k T : Nat}
    (P : ToomGlobalChild B L k) (Q : ToomGlobalChild B R k) (h : ToomCutoffHold B k)
    (s : ToomCutoffState T) : ToomWidthDispatchState B L R k T :=
  let p : ReusableProductPorts (ToomGlobalChildBank B k) := ⟨h.bank,s.source,h.right,h.product⟩
  match s.phase with
  | .ready true => .base (P.enter p h.layout h.stack)
  | .ready false => .toom (Q.enter p h.layout h.stack)
  | _ => .probe s h

/-- Base-vs-nonleaf policy uses the actual operand width, not a
precomputed flag or host list length. Both executables get exactly
the returned physical head, bank, layout and one stack. -/
def toomWidthDispatchedChild {B L R : Type} {k : Nat} (T : Nat)
    (P : ToomGlobalChild B L k) (Q : ToomGlobalChild B R k) :
    ToomGlobalChild B (ToomWidthDispatchState B L R k T) k where
  enter p a stack := .probe ⟨.probe ⟨0,by omega⟩,p.left⟩ ⟨p.bank,p.right,p.product,a,stack⟩
  tick
    | .probe s h =>
      if cutoffDone s then (issueWidthCutoff P Q h s,[])
      else let v := toomCutoffTick s; (.probe v.1 h,v.2)
    | .base s => let v := P.tick s; (.base v.1,v.2)
    | .toom s => let v := Q.tick s; (.toom v.1,v.2)
  leave
    | .probe _ _ => none
    | .base s => P.leave s
    | .toom s => Q.leave s

private theorem widthBaseLift {B L R : Type} {k : Nat} (T : Nat)
    (P : ToomGlobalChild B L k) (Q : ToomGlobalChild B R k) (u : Nat) (s : L) :
    execute (toomWidthDispatchedChild T P Q).tick u (.base s) =
      let v := execute P.tick u s
      (.base v.1,v.2) := by
  induction u generalizing s with
  | zero => rfl
  | succ u ih =>
    simp only [execute.eq_2]
    have H := ih (P.tick s).1
    simp only [toomWidthDispatchedChild] at H ⊢
    rw [H]

private theorem widthToomLift {B L R : Type} {k : Nat} (T : Nat)
    (P : ToomGlobalChild B L k) (Q : ToomGlobalChild B R k) (u : Nat) (s : R) :
    execute (toomWidthDispatchedChild T P Q).tick u (.toom s) =
      let v := execute Q.tick u s
      (.toom v.1,v.2) := by
  induction u generalizing s with
  | zero => rfl
  | succ u ih =>
    simp only [execute.eq_2]
    have H := ih (Q.tick s).1
    simp only [toomWidthDispatchedChild] at H ⊢
    rw [H]

theorem mountedToomWidthDispatchBound {B L R : Type} {k : Nat} (T : Nat)
    (P : ToomGlobalChild B L k) (Q : ToomGlobalChild B R k) (bank : B) (q C : Nat)
    (Mp : ∀ _ : q≤T, ToomGlobalChildBound P bank q C)
    (Mq : ∀ _ : T<q, ToomGlobalChildBound Q bank q C)
    (Ip : ∀ s, (P.leave s).isSome = true → P.tick s = (s,[]))
    (Iq : ∀ s, (Q.leave s).isSome = true → Q.tick s = (s,[])) :
    ToomGlobalChildBound (toomWidthDispatchedChild T P Q) bank q (C+2*min q T+3) := by
  constructor
  · intro s h
    cases s with
    | probe s h => contradiction
    | base s => change ((ToomWidthDispatchState.base ((P.tick s).1)),(P.tick s).2) = _; rw [Ip s h]
    | toom s => change ((ToomWidthDispatchState.toom ((Q.tick s).1)),(Q.tick s).2) = _; rw [Iq s h]
  · intro x y X Y a stack
    let p : ReusableProductPorts (ToomGlobalChildBank B k) :=
      ⟨(bank,toomRoleBlankLoans k),⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩
    let h : ToomCutoffHold B k := ⟨p.bank,p.right,p.product,a,stack⟩
    let Rk := toomWidthDispatchedChild T P Q
    have U := mountedToomCutoff T x
    rw [X] at U
    have A := toomChargedRoute toomCutoffTick Rk.tick cutoffDone (fun s => .probe s h)
      (issueWidthCutoff P Q h) cutoffIdle
      (fun s w => by simp [Rk,toomWidthDispatchedChild,w])
      (fun s w => by simp [Rk,toomWidthDispatchedChild,w]) U rfl
    by_cases H : q≤T
    · let start := P.enter p a stack
      obtain ⟨u,hu,record,B,Z,V,W⟩ := (Mp H).run x y X Y a stack
      have E : issueWidthCutoff (T := T) P Q h ⟨.ready (decide (q≤T)),⟨[],x⟩⟩ = .base start := by
        simp [issueWidthCutoff,h,p,start,H]
      rw [E] at A
      let stop := (execute P.tick u start).1
      have F : ChargedSegment Rk.tick (.base start) (.base stop) [] u := by
        refine ⟨u,Nat.le_refl _,?_⟩
        change execute (toomWidthDispatchedChild T P Q).tick u (.base start) = _
        rw [widthBaseLift]
        exact Prod.ext rfl Z
      obtain ⟨cost,G,K⟩ := A.join F
      refine ⟨cost,by omega,record,?_,?_,V,W⟩
      · change Rk.leave (execute Rk.tick cost (Rk.enter p a stack)).1 = _
        rw [show (execute Rk.tick cost (Rk.enter p a stack)).1 = .base stop from congrArg Prod.fst K]
        exact B
      · exact congrArg Prod.snd K
    · let start := Q.enter p a stack
      obtain ⟨u,hu,record,B,Z,V,W⟩ := (Mq (Nat.lt_of_not_ge H)).run x y X Y a stack
      have E : issueWidthCutoff (T := T) P Q h ⟨.ready (decide (q≤T)),⟨[],x⟩⟩ = .toom start := by
        simp [issueWidthCutoff,h,p,start,H]
      rw [E] at A
      let stop := (execute Q.tick u start).1
      have F : ChargedSegment Rk.tick (.toom start) (.toom stop) [] u := by
        refine ⟨u,Nat.le_refl _,?_⟩
        change execute (toomWidthDispatchedChild T P Q).tick u (.toom start) = _
        rw [widthToomLift]
        exact Prod.ext rfl Z
      obtain ⟨cost,G,K⟩ := A.join F
      refine ⟨cost,by omega,record,?_,?_,V,W⟩
      · change Rk.leave (execute Rk.tick cost (Rk.enter p a stack)).1 = _
        rw [show (execute Rk.tick cost (Rk.enter p a stack)).1 = .toom stop from congrArg Prod.fst K]
        exact B
      · exact congrArg Prod.snd K

end PrimeFieldTapeLedger.ReducedAddTape
