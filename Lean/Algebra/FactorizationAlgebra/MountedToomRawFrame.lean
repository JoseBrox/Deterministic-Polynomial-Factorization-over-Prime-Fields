import FactorizationAlgebra.MountedToomStackLayer

namespace PrimeFieldTapeLedger.ReducedAddTape

private def frameBack (p : WordHead) : WordHead :=
  match p.past with
  | [] => p
  | b::bs => ⟨bs,b::p.rest⟩

private def frameWrite (p : WordHead) : WordHead := ⟨false::p.past,p.rest.tail⟩

private def frameBackView (u : Nat) (p : WordHead) : WordHead :=
  ⟨p.past.drop u,(p.past.take u).reverse++p.rest⟩

private theorem frameBackViewStep (u : Nat) (p : WordHead) :
    frameBackView u (frameBack p) = frameBackView (u+1) p := by
  obtain ⟨ps,rs⟩ := p
  cases ps <;> simp [frameBackView,frameBack,List.reverse_cons,List.append_assoc]

private theorem frameBackViewWhole (u : Nat) (xs : List Bool) (fit : xs.length ≤ u) :
    frameBackView u ⟨xs.reverse,[]⟩ = ⟨[],xs⟩ := by
  have K : xs.reverse.length ≤ u := by simpa using fit
  simp [frameBackView,List.take_of_length_le K,List.drop_eq_nil_of_le K]

private theorem replicateSnoc (a : Nat) (ps : List Bool) :
    List.replicate a false ++ false::ps = List.replicate (a+1) false++ps := by
  rw [← List.singleton_append,← List.append_assoc,← List.replicate_succ']

/-- The divider remainder is a fixed finite control state. The first
source supplies the width; the second supplies its own output extent.
Recursive operands are equal-width; on the raw external interface the
caller may select the wider input as first. -/
inductive ToomWidthPhase (k : Nat) where
  | left (remainder : Fin k)
  | right | back | ready

structure ToomWidthState (k : Nat) where
  phase : ToomWidthPhase k
  left : WordHead
  right : WordHead
  limb : WordHead
  extent : WordHead

def toomWidthTick {k : Nat} (s : ToomWidthState k) : ToomWidthState k × List Bool :=
  match s.phase with
  | .left r =>
    match s.left.rest with
    | [] => ({s with phase := .right,limb := if r.val=0 then s.limb else frameWrite s.limb},[])
    | b::bs =>
      if H : r.val+1=k then
        (⟨.left ⟨0,by have := r.isLt; omega⟩,s.left.advance b bs,s.right,frameWrite s.limb,frameWrite s.extent⟩,[])
      else
        (⟨.left ⟨r.val+1,by have := r.isLt; omega⟩,s.left.advance b bs,s.right,s.limb,frameWrite s.extent⟩,[])
  | .right =>
    match s.right.rest with
    | [] => ({s with phase := .back},[])
    | b::bs => ({s with right := s.right.advance b bs,extent := frameWrite s.extent},[])
  | .back =>
    match s.extent.past with
    | [] => ({s with phase := .ready},[])
    | _::_ => (⟨.back,frameBack s.left,frameBack s.right,frameBack s.limb,frameBack s.extent⟩,[])
  | .ready => (s,[])

private theorem scanWidthLeft {k : Nat} (xs xp lp ep : List Bool) (r : Fin k) (y : WordHead) :
    ∃ (d : Fin k) (a : Nat), r.val+xs.length = k*a+d.val ∧
      execute toomWidthTick xs.length ⟨.left r,⟨xp,xs⟩,y,⟨lp,[]⟩,⟨ep,[]⟩⟩ =
        (⟨.left d,⟨xs.reverse++xp,[]⟩,y,
          ⟨List.replicate a false++lp,[]⟩,⟨List.replicate xs.length false++ep,[]⟩⟩,[]) := by
  induction xs generalizing xp lp ep r with
  | nil => exact ⟨r,0,by simp,rfl⟩
  | cons b xs ih =>
    by_cases H : r.val+1=k
    · let r0 : Fin k := ⟨0,by have := r.isLt; omega⟩
      obtain ⟨d,a,E,V⟩ := ih (b::xp) (false::lp) (false::ep) r0
      refine ⟨d,a+1,?_,?_⟩
      · change 0+xs.length = k*a+d.val at E
        rw [List.length_cons,Nat.mul_succ]
        omega
      · dsimp only [r0] at V
        rw [List.length_cons,execute.eq_2]
        simp only [toomWidthTick,H,dite_true,WordHead.advance,frameWrite,List.tail_nil,V,List.nil_append,
          List.reverse_cons,List.append_assoc,List.singleton_append,replicateSnoc]
    · let r1 : Fin k := ⟨r.val+1,by have := r.isLt; omega⟩
      obtain ⟨d,a,E,V⟩ := ih (b::xp) lp (false::ep) r1
      refine ⟨d,a,?_,?_⟩
      · change r.val+1+xs.length = _ at E
        simp only [List.length_cons]; omega
      · dsimp only [r1] at V
        rw [List.length_cons,execute.eq_2]
        simp only [toomWidthTick,H,dite_false,WordHead.advance,frameWrite,List.tail_nil,V,List.nil_append,
          List.reverse_cons,List.append_assoc,List.singleton_append,replicateSnoc]

private theorem scanWidthRight {k : Nat} (ys yp ep : List Bool) (x l : WordHead) :
    execute (toomWidthTick (k := k)) (ys.length+1) ⟨.right,x,⟨yp,ys⟩,l,⟨ep,[]⟩⟩ =
      (⟨.back,x,⟨ys.reverse++yp,[]⟩,l,⟨List.replicate ys.length false++ep,[]⟩⟩,[]) := by
  induction ys generalizing yp ep with
  | nil => rfl
  | cons b ys ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [toomWidthTick,WordHead.advance,frameWrite,List.tail_nil,ih,List.nil_append,
      List.reverse_cons,List.append_assoc,List.singleton_append,replicateSnoc]

private theorem rewindWidth {k : Nat} (ep er : List Bool) (x y l : WordHead) :
    execute (toomWidthTick (k := k)) (ep.length+1) ⟨.back,x,y,l,⟨ep,er⟩⟩ =
      (⟨.ready,frameBackView ep.length x,frameBackView ep.length y,frameBackView ep.length l,
        ⟨[],ep.reverse++er⟩⟩,[]) := by
  induction ep generalizing er x y l with
  | nil => rfl
  | cons b ep ih =>
    rw [List.length_cons,execute.eq_2]
    have V : toomWidthTick (⟨.back,x,y,l,⟨b::ep,er⟩⟩ : ToomWidthState k) =
        (⟨.back,frameBack x,frameBack y,frameBack l,⟨ep,b::er⟩⟩,[]) := rfl
    simp only [V,ih,List.nil_append,frameBackViewStep,List.reverse_cons,List.append_assoc,List.singleton_append]

def toomWidthInput (k : Nat) (hk : 0 < k) (x y : WordHead) (limb extent : WordHead) :
    ToomWidthState k :=
  ⟨.left ⟨0,hk⟩,x,y,limb,extent⟩

/-- Two actual ruler tapes are prepared and rewound at linear cost.
The least sufficient limb width is derived from the source scan; no
division or width inspector occurs in a runtime tick. -/
theorem mountedToomWidth (k : Nat) (hk : 0 < k) (xs ys : List Bool) :
    ∃ w ≤ xs.length, xs.length ≤ k*w ∧ k*w < xs.length+k ∧
      execute toomWidthTick (2*(xs.length+ys.length)+3)
        (toomWidthInput k hk ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],[]⟩ ⟨[],[]⟩) =
        (⟨.ready,⟨[],xs⟩,⟨[],ys⟩,⟨[],List.replicate w false⟩,
          ⟨[],List.replicate (xs.length+ys.length) false⟩⟩,[]) := by
  obtain ⟨d,a,E,U⟩ := scanWidthLeft xs [] [] [] (⟨0,hk⟩ : Fin k) ⟨[],ys⟩
  let w := if d.val=0 then a else a+1
  have H := d.isLt
  have A : a ≤ k*a := by
    simpa using Nat.mul_le_mul_right a (show 1 ≤ k by omega)
  change 0+xs.length = k*a+d.val at E
  have Width : w ≤ xs.length ∧ xs.length ≤ k*w ∧ k*w < xs.length+k := by
    dsimp only [w]
    by_cases Z : d.val=0
    · rw [ite_eq_left Z]
      omega
    · rw [ite_eq_right Z,Nat.mul_succ]
      omega
  let L : WordHead := ⟨List.replicate w false,[]⟩
  let X : WordHead := ⟨xs.reverse,[]⟩
  have R : toomWidthTick (⟨.left d,X,⟨[],ys⟩,⟨List.replicate a false,[]⟩,
      ⟨List.replicate xs.length false,[]⟩⟩ : ToomWidthState k) =
        (⟨.right,X,⟨[],ys⟩,L,⟨List.replicate xs.length false,[]⟩⟩,[]) := by
    by_cases Z : d.val=0 <;> simp [toomWidthTick,L,X,w,Z,frameWrite,List.replicate_succ]
  let W := xs.length+ys.length
  have V := scanWidthRight (k := k) ys [] (List.replicate xs.length false) X L
  have Sum : List.replicate ys.length false++List.replicate xs.length false = List.replicate W false := by
    rw [← List.replicate_add,Nat.add_comm]
  simp only [List.append_nil,Sum] at V
  have B := rewindWidth (k := k) (List.replicate W false) [] X ⟨ys.reverse,[]⟩ L
  have G₁ : frameBackView W X = ⟨[],xs⟩ := frameBackViewWhole _ _ (by dsimp [W]; omega)
  have G₂ : frameBackView W ⟨ys.reverse,[]⟩ = ⟨[],ys⟩ := frameBackViewWhole _ _ (by dsimp [W]; omega)
  have G₃ : frameBackView W L = ⟨[],List.replicate w false⟩ := by
    have H := frameBackViewWhole W (List.replicate w false) (by simp [W]; omega)
    simpa only [List.reverse_replicate,L] using H
  simp only [List.length_replicate,List.reverse_replicate,List.append_nil,G₁,G₂,G₃] at B
  refine ⟨w,Width.1,Width.2.1,Width.2.2,?_⟩
  have Lft : execute toomWidthTick (xs.length+1)
      (toomWidthInput k hk ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],[]⟩ ⟨[],[]⟩) =
      (⟨.right,X,⟨[],ys⟩,L,⟨List.replicate xs.length false,[]⟩⟩,[]) := by
    rw [execute_add,toomWidthInput,U]
    simp only [List.append_nil,← show X = ⟨xs.reverse,[]⟩ from rfl,execute.eq_2,R,execute.eq_1]
  rw [show 2*(xs.length+ys.length)+3 = ((xs.length+1)+(ys.length+1))+(W+1) by dsimp [W]; omega,
    execute_add,execute_add,Lft]
  simp only [V,B,List.nil_append]
  rfl

inductive ToomFanPhase (M : Nat) where
  | scan
  | burst (finish : Bool) (remaining : Fin (M+1))
  | back | ready

structure ToomFanState (I : Type) (M : Nat) where
  phase : ToomFanPhase M
  master : WordHead
  ports : I → WordHead

/-- Each physical master cell triggers one fixed finite burst. The
constant per-port stencil specifies how many cells to write, never
the input width. A final constant burst handles the extra guards.
The longest target is the physical rewind clock. -/
def toomFanTick {I : Type} {M : Nat} (rates padding : I → Nat) (anchor : I)
    (s : ToomFanState I M) : ToomFanState I M × List Bool :=
  match s.phase with
  | .scan =>
    match s.master.rest with
    | [] => ({s with phase := .burst true ⟨M,by omega⟩},[])
    | b::bs => ({s with phase := .burst false ⟨M,by omega⟩,master := s.master.advance b bs},[])
  | .burst finish u =>
    if h : u.val=0 then ({s with phase := if finish then .back else .scan},[])
    else
      (⟨.burst finish ⟨u.val-1,by have := u.isLt; omega⟩,s.master,
        fun i => if u.val ≤ (if finish then padding i else rates i) then frameWrite (s.ports i) else s.ports i⟩,[])
  | .back =>
    match (s.ports anchor).past with
    | [] => ({s with phase := .ready},[])
    | _::_ => (⟨.back,frameBack s.master,fun i => frameBack (s.ports i)⟩,[])
  | .ready => (s,[])

private def fanPasts {I : Type} (p : I → List Bool) : I → WordHead := fun i => ⟨p i,[]⟩

private theorem fanBurst {I : Type} {M : Nat} (rates padding : I → Nat) (anchor : I) (b : Bool)
    (u : Nat) (fit : u ≤ M) (master : WordHead) (ps : I → List Bool) :
    execute (toomFanTick rates padding anchor) (u+1)
      (⟨.burst b ⟨u,by omega⟩,master,fanPasts ps⟩ : ToomFanState I M) =
      (⟨if b then .back else .scan,master,
        fanPasts (fun i => List.replicate (min u (if b then padding i else rates i)) false++ps i)⟩,[]) := by
  induction u generalizing ps with
  | zero => cases b <;> rfl
  | succ u ih =>
    let width (i : I) := if b then padding i else rates i
    let ps' (i : I) := if u+1 ≤ width i then false::ps i else ps i
    have H : (fun i => if u+1 ≤ width i then frameWrite (fanPasts ps i) else fanPasts ps i) = fanPasts ps' := by
      funext i
      by_cases W : u+1 ≤ width i
      · simp only [ite_eq_left W,fanPasts,ps',frameWrite,List.tail_nil]
      · simp only [ite_eq_right W,ps',fanPasts]
    have K (i : I) : List.replicate (min u (width i)) false++ps' i =
        List.replicate (min (u+1) (width i)) false++ps i := by
      by_cases W : u+1 ≤ width i
      · have W' : u ≤ width i := by omega
        simp only [ps',ite_eq_left W,min_eq_left W,min_eq_left W',replicateSnoc]
      · have W' : width i ≤ u := by omega
        simp only [ps',ite_eq_right W,min_eq_right W',min_eq_right (Nat.le_succ_of_le W')]
    have U := ih (by omega) ps'
    change execute (toomFanTick rates padding anchor) ((u+1)+1) _ = _
    rw [execute.eq_2]
    have V : toomFanTick rates padding anchor
        (⟨.burst b ⟨u+1,by omega⟩,master,fanPasts ps⟩ : ToomFanState I M) =
        (⟨.burst b ⟨u,by omega⟩,master,fanPasts ps'⟩,[]) := by
      simp only [toomFanTick,Nat.succ_ne_zero,dite_false]
      exact congrArg (fun x => ((⟨.burst b ⟨u,by omega⟩,master,x⟩ : ToomFanState I M),([] : List Bool))) H
    rw [V]
    simp only [U,List.nil_append]
    change ((⟨if b then .back else .scan,master,
      fanPasts (fun i => List.replicate (min u (width i)) false++ps' i)⟩ : ToomFanState I M),[]) = _
    simp only [K]
    rfl

private theorem fanScan {I : Type} {M : Nat} (rates padding : I → Nat) (anchor : I)
    (rateFit : ∀ i, rates i ≤ M) (xs past : List Bool) (ps : I → List Bool) :
    execute (toomFanTick rates padding anchor) ((M+2)*xs.length)
      (⟨.scan,⟨past,xs⟩,fanPasts ps⟩ : ToomFanState I M) =
      (⟨.scan,⟨xs.reverse++past,[]⟩,
        fanPasts (fun i => List.replicate (xs.length*rates i) false++ps i)⟩,[]) := by
  induction xs generalizing past ps with
  | nil => simp [execute]
  | cons b xs ih =>
    have H := fanBurst (M := M) rates padding anchor false M (Nat.le_refl _) ⟨b::past,xs⟩ ps
    simp only [Bool.false_eq_true,ite_false,min_eq_right (rateFit _)] at H
    have C : (M+2)*(b::xs).length = ((M+1)+(M+2)*xs.length)+1 := by
      rw [List.length_cons]; ring
    rw [C,execute.eq_2]
    simp only [toomFanTick,WordHead.advance,execute_add,H,List.nil_append]
    have V := ih (b::past) (fun i => List.replicate (rates i) false++ps i)
    simp only [V,List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 2
    funext i
    simp only [fanPasts,← List.append_assoc,← List.replicate_add,List.length_cons,Nat.succ_mul]

private theorem fanRewind {I : Type} {M : Nat} (rates padding : I → Nat) (anchor : I)
    (u : Nat) (master : WordHead) (ports : I → WordHead) (H : (ports anchor).past.length = u) :
    execute (toomFanTick rates padding anchor) (u+1)
      (⟨.back,master,ports⟩ : ToomFanState I M) =
      (⟨.ready,frameBackView u master,fun i => frameBackView u (ports i)⟩,[]) := by
  induction u generalizing master ports with
  | zero =>
    have E : (ports anchor).past = [] := List.length_eq_zero_iff.mp H
    have K (p : WordHead) : frameBackView 0 p = p := by cases p; rfl
    simp only [execute.eq_2,toomFanTick,E,execute.eq_1,List.nil_append,K]
  | succ u ih =>
    cases E : (ports anchor).past with
    | nil => simp [E] at H
    | cons b bs =>
      have F : (frameBack (ports anchor)).past.length = u := by
        have J : (frameBack (ports anchor)).past = bs := by
          unfold frameBack
          rw [E]
        rw [J]
        simpa [E] using H
      have G := ih (frameBack master) (fun i => frameBack (ports i)) F
      rw [execute.eq_2]
      simp only [toomFanTick,E,G,List.nil_append,frameBackViewStep]

/-- Comparison words only. The physical run reads the supplied ruler,
neither computing its length nor copying any list in a tick. -/
def toomFanWordLength {I : Type} (rates padding : I → Nat) (w : Nat) (i : I) : Nat :=
  w*rates i+padding i

theorem mountedToomFan {I : Type} (M : Nat) (rates padding : I → Nat) (anchor : I)
    (ruler : List Bool) (rateFit : ∀ i, rates i ≤ M) (padFit : ∀ i, padding i ≤ M)
    (anchorFit : ∀ i, toomFanWordLength rates padding ruler.length i ≤
      toomFanWordLength rates padding ruler.length anchor)
    (masterFit : ruler.length ≤ toomFanWordLength rates padding ruler.length anchor) :
    execute (toomFanTick rates padding anchor)
      ((M+2)*(ruler.length+1)+toomFanWordLength rates padding ruler.length anchor+1)
      (⟨.scan,⟨[],ruler⟩,fun _ => ⟨[],[]⟩⟩ : ToomFanState I M) =
      (⟨.ready,⟨[],ruler⟩,fun i => ⟨[],List.replicate (toomFanWordLength rates padding ruler.length i) false⟩⟩,[]) := by
  let ps (i : I) := List.replicate (ruler.length*rates i) false
  let out (i : I) := List.replicate (toomFanWordLength rates padding ruler.length i) false
  let u := toomFanWordLength rates padding ruler.length anchor
  let master : WordHead := ⟨ruler.reverse,[]⟩
  have C : (M+2)*(ruler.length+1)+u+1 = ((M+2)*ruler.length+(M+2))+(u+1) := by
    rw [Nat.mul_succ]; omega
  have H := fanScan (M := M) rates padding anchor rateFit ruler [] (fun _ => [])
  have HH : execute (toomFanTick rates padding anchor) ((M+2)*ruler.length)
      (⟨.scan,⟨[],ruler⟩,fun _ => ⟨[],[]⟩⟩ : ToomFanState I M) =
        (⟨.scan,master,fanPasts ps⟩,[]) := by
    change execute (toomFanTick rates padding anchor) ((M+2)*ruler.length)
      (⟨.scan,⟨[],ruler⟩,fanPasts (fun _ => [])⟩ : ToomFanState I M) = _
    simpa only [List.append_nil,master,ps] using H
  have K := fanBurst (M := M) rates padding anchor true M (Nat.le_refl _) master ps
  have E : (fun i => List.replicate (min M (if true then padding i else rates i)) false++ps i) = out := by
    funext i
    simp only [ite_eq_left trivial,min_eq_right (padFit i),ps,out,toomFanWordLength]
    rw [← List.replicate_add,Nat.add_comm]
  rw [E] at K
  have V := fanRewind (M := M) rates padding anchor u master (fanPasts out)
    (by simp [fanPasts,out,u])
  have RewindMaster : frameBackView u master = ⟨[],ruler⟩ := frameBackViewWhole _ _ masterFit
  have RewindPorts (i : I) : frameBackView u (fanPasts out i) = ⟨[],out i⟩ := by
    have F := frameBackViewWhole u (out i) (by simpa [out,u] using anchorFit i)
    simpa [out,fanPasts] using F
  have Next : execute (toomFanTick rates padding anchor) (M+2)
      (⟨.scan,master,fanPasts ps⟩ : ToomFanState I M) =
        (⟨.back,master,fanPasts out⟩,[]) := by
    have Step : toomFanTick rates padding anchor (⟨.scan,master,fanPasts ps⟩ : ToomFanState I M) =
      (⟨.burst true ⟨M,by omega⟩,master,fanPasts ps⟩,[]) := rfl
    rw [show M+2 = (M+1)+1 by omega,execute.eq_2,Step]
    exact K
  rw [C,execute_add,execute_add,HH]
  simp only [Next,V,List.nil_append,RewindMaster,RewindPorts]
  rfl

inductive ToomRawTarget (k : Nat) where
  | left (i : Fin (toomPointCount k))
  | right (i : Fin (toomPointCount k))
  | delay (i : Fin (toomPointCount k))
  | accumulator

def toomRawPadAcc (k : Nat) : Nat := 2*toomSlack k+toomStencilBits (toomPointCount k)+1

def toomRawBurst (k : Nat) : Nat := max (toomPointCount k+1) (toomRawPadAcc k)

private def rawRate {k : Nat} : ToomRawTarget k → Nat
  | .left _ | .right _ => 1
  | .delay i => i.val
  | .accumulator => (toomPointCount k-1)+2

private def rawPad {k : Nat} : ToomRawTarget k → Nat
  | .left _ | .right _ => toomSlack k
  | .delay _ => 0
  | .accumulator => toomRawPadAcc k

private theorem rawAccLength (w k : Nat) :
    toomFanWordLength rawRate rawPad w (.accumulator : ToomRawTarget k) =
      toomAccumulatorWidth (toomPointCount k) w (2*toomPointWidth w k) := by
  unfold toomFanWordLength rawRate rawPad toomRawPadAcc toomAccumulatorWidth toomPointWidth
  ring

/-- Fixed physical heads outside the two producer scans. None is
changed or manufactured by preparation. In particular the product
point bank, original parking heads and existing stack are retained. -/
structure ToomRawFixed (B : Type) (k : Nat) where
  workspace : B
  products : ToomPoints k
  opScratch : WordHead
  opDelay : WordHead
  divScratch : WordHead
  output : WordHead
  parking : ToomCallRails
  older : List (WordFrameCell (ToomStackTag k))

inductive ToomRawPrepareState (B S : Type) (k : Nat) where
  | width (s : ToomWidthState k) (targets : ToomRawTarget k → WordHead) (fixed : ToomRawFixed B k)
  | fan (s : ToomFanState (ToomRawTarget k) (toomRawBurst k))
      (left right extent : WordHead) (fixed : ToomRawFixed B k)
  | ready (s : ToomStackLayerState B S k)

private def rawWidthDone {k : Nat} (s : ToomWidthState k) : Bool :=
  match s.phase with | .ready => true | _ => false

private def rawFanDone {I : Type} {M : Nat} (s : ToomFanState I M) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem widthIdle {k : Nat} (s : ToomWidthState k) (H : rawWidthDone s = true) :
    toomWidthTick s = (s,[]) := by
  rcases s with ⟨p,_,_,_,_⟩
  cases p <;> first | rfl | contradiction

private theorem fanIdle {I : Type} {M : Nat} (rates padding : I → Nat) (anchor : I)
    (s : ToomFanState I M) (H : rawFanDone s = true) :
    toomFanTick rates padding anchor s = (s,[]) := by
  rcases s with ⟨p,_,_⟩
  cases p <;> first | rfl | contradiction

private def beginRawFan {B S : Type} {k : Nat} (targets : ToomRawTarget k → WordHead)
    (fixed : ToomRawFixed B k) (s : ToomWidthState k) : ToomRawPrepareState B S k :=
  .fan ⟨.scan,s.limb,targets⟩ s.left s.right s.extent fixed

private def finishRawFan {B S : Type} {k : Nat} (left right extent : WordHead)
    (fixed : ToomRawFixed B k) (s : ToomFanState (ToomRawTarget k) (toomRawBurst k)) :
    ToomRawPrepareState B S k :=
  .ready (.live
    (.left (.limb ⟨0,by omega⟩ (fun i => s.ports (.left i)) ⟨left,s.master⟩ fixed.opScratch fixed.opDelay)
      ⟨fixed.workspace,right,fun i => s.ports (.right i),fixed.products,
        ⟨fun i => s.ports (.delay i),s.ports .accumulator,extent,fixed.divScratch,fixed.output⟩⟩)
    fixed.parking fixed.older)

def toomRawPrepareTick {B S : Type} {k : Nat} :
    ToomRawPrepareState B S k → ToomRawPrepareState B S k × List Bool
  | .width s targets fixed =>
    if rawWidthDone s then (beginRawFan targets fixed s,[])
    else let v := toomWidthTick s; (.width v.1 targets fixed,v.2)
  | .fan s left right extent fixed =>
    if rawFanDone s then (finishRawFan left right extent fixed s,[])
    else let v := toomFanTick rawRate rawPad .accumulator s; (.fan v.1 left right extent fixed,v.2)
  | s@(.ready _) => (s,[])

/-- The given raw heads are mounted at their origins. Every other
frame head starts physically blank; the existing stack is untouched. -/
def mountedToomRawInput {B S : Type} (bank : B) (k : Nat) (hk : 0 < k) (xs ys : List Bool)
    (older : List (WordFrameCell (ToomStackTag k))) : ToomRawPrepareState B S k :=
  .width (toomWidthInput k hk ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],[]⟩ ⟨[],[]⟩)
    (fun _ => ⟨[],[]⟩)
    ⟨bank,fun _ => ⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,blankToomCallRails,older⟩

def mountedToomRawBudget (k w rawWidth : Nat) : Nat :=
  2*rawWidth+(toomRawBurst k+2)*(w+1)+
    toomAccumulatorWidth (toomPointCount k) w (2*toomPointWidth w k)+6

private theorem rawCanonZero (n : Nat) : canonicalBits n 0 = List.replicate n false := by
  have H (t : Nat) : represented id (List.replicate t false) = 0 := by
    induction t with
    | zero => rfl
    | succ t ih => simp [List.replicate_succ,represented,ih,bitN]
  apply sameBits
  · simp [canonicalBits_length]
  · rw [H]
    unfold canonicalBits
    rw [represented_map]
    exact (encode_read _ _ 0 0 (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- The complete mounted Toom input frame is created from genuinely
blank heads, not supplied rulers. Both original operands are rewound;
the actual limb and output-width rulers, both point banks, every
interpolation delay and the signed accumulator feed the existing
stack layer directly. The first operand is the longer one at a
recursive call (equal-width point products satisfy this automatically). -/
theorem mountedToomRawPrepare {B S : Type} (bank : B) (k : Nat) (hk : 0 < k)
    (xs ys : List Bool) (older : List (WordFrameCell (ToomStackTag k))) :
    ∃ w ≤ xs.length, xs.length ≤ k*w ∧ k*w < xs.length+k ∧
      ChargedSegment toomRawPrepareTick (mountedToomRawInput (S := S) bank k hk xs ys older)
        (.ready (mountedToomStackLayerInput bank w k xs ys (List.replicate w false)
          (List.replicate (xs.length+ys.length) false) (fun i => List.replicate (w*i.val) false) older))
        [] (mountedToomRawBudget k w (xs.length+ys.length)) := by
  obtain ⟨w,W₁,W₂,W₃,U⟩ := mountedToomWidth k hk xs ys
  let n := toomPointCount k
  let L := toomAccumulatorWidth n w (2*toomPointWidth w k)
  let W := xs.length+ys.length
  let limb := List.replicate w false
  let extent := List.replicate W false
  let vacant : ToomRawTarget k → WordHead := fun _ => ⟨[],[]⟩
  let f : ToomRawFixed B k := ⟨bank,fun _ => ⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,
    blankToomCallRails,older⟩
  let start : ToomFanState (ToomRawTarget k) (toomRawBurst k) := ⟨.scan,⟨[],limb⟩,vacant⟩
  let result : ToomFanState (ToomRawTarget k) (toomRawBurst k) := ⟨.ready,⟨[],limb⟩,
    fun i => ⟨[],List.replicate (toomFanWordLength rawRate rawPad w i) false⟩⟩
  have N : 0 < n := by unfold n toomPointCount; omega
  have RF (i : ToomRawTarget k) : rawRate i ≤ n+1 := by
    cases i <;> simp only [rawRate] <;> omega
  have PF (i : ToomRawTarget k) : rawPad i ≤ toomRawPadAcc k := by
    unfold toomRawPadAcc
    cases i <;> simp only [rawPad,toomRawPadAcc] <;> omega
  have AR : rawRate (.accumulator : ToomRawTarget k) = n+1 := by
    change n-1+2=n+1
    omega
  have AL : toomFanWordLength rawRate rawPad w (.accumulator : ToomRawTarget k) = L := rawAccLength w k
  have AF (i : ToomRawTarget k) : toomFanWordLength rawRate rawPad w i ≤ L := by
    rw [← AL]
    exact Nat.add_le_add (Nat.mul_le_mul_left w ((RF i).trans_eq AR.symm)) (PF i)
  have MF : w ≤ L := by
    rw [← AL]
    change w ≤ w*rawRate (.accumulator : ToomRawTarget k)+toomRawPadAcc k
    rw [AR]
    have H := Nat.mul_le_mul_left w (show 1 ≤ n+1 by omega)
    simp only [Nat.mul_one] at H
    omega
  have V : execute (toomFanTick rawRate rawPad .accumulator) ((toomRawBurst k+2)*(w+1)+L+1)
      start = (result,[]) := by
    have G := mountedToomFan (toomRawBurst k) rawRate rawPad (.accumulator : ToomRawTarget k) limb
      (fun i => (RF i).trans (le_max_left _ _)) (fun i => (PF i).trans (le_max_right _ _))
      (fun i => by simpa only [limb,List.length_replicate,rawAccLength] using AF i)
      (by simpa only [limb,List.length_replicate,rawAccLength] using MF)
    simpa only [limb,List.length_replicate,rawAccLength] using G
  have A := toomChargedRoute toomWidthTick (@toomRawPrepareTick B S k) rawWidthDone
    (fun s => .width s vacant f) (beginRawFan vacant f) widthIdle
    (fun s h => by simp [toomRawPrepareTick,h]) (fun s h => by simp [toomRawPrepareTick,h]) U rfl
  change ChargedSegment toomRawPrepareTick (mountedToomRawInput (S := S) bank k hk xs ys older)
    (.fan start ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],extent⟩ f) [] _ at A
  have B' := toomChargedRoute (toomFanTick rawRate rawPad .accumulator) (@toomRawPrepareTick B S k)
    rawFanDone (fun s => .fan s ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],extent⟩ f)
    (finishRawFan ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],extent⟩ f) (fanIdle rawRate rawPad .accumulator)
    (fun s h => by simp [toomRawPrepareTick,h]) (fun s h => by simp [toomRawPrepareTick,h]) V rfl
  have E : finishRawFan (S := S) ⟨[],xs⟩ ⟨[],ys⟩ ⟨[],extent⟩ f result =
      .ready (mountedToomStackLayerInput bank w k xs ys limb extent (fun i => List.replicate (w*i.val) false) older) := by
    let point : ToomPoints k := fun _ => ⟨[],canonicalBits (toomPointWidth w k) 0⟩
    have X : (fun i => result.ports (.left i)) = point := by
      funext i
      simp [result,toomFanWordLength,rawRate,rawPad,toomPointWidth,point,rawCanonZero]
    have Y : (fun i => result.ports (.right i)) = point := X
    have D : (fun i => result.ports (.delay i)) = fun i : Fin n => ⟨[],List.replicate (w*i.val) false⟩ := by
      funext i
      simp [result,toomFanWordLength,rawRate,rawPad]
    have Q : result.ports .accumulator = ⟨[],List.replicate L false⟩ := by
      simp only [result,AL]
    unfold finishRawFan
    rw [X,Y,D,Q]
    rfl
  rw [E] at B'
  obtain ⟨cost,HC,Z⟩ := A.join B'
  refine ⟨w,W₁,W₂,W₃,cost,?_,Z⟩
  change cost ≤ 2*W+(toomRawBurst k+2)*(w+1)+L+6
  omega

inductive ToomRawProductState (B S : Type) (k : Nat) where
  | prepare (s : ToomRawPrepareState B S k)
  | layer (s : ToomStackLayerState B S k)

private def preparedRawDone {B S : Type} {k : Nat} (s : ToomRawPrepareState B S k) : Bool :=
  match s with | .ready _ => true | _ => false

private def preparedRawExit {B S : Type} {k : Nat} (s : ToomRawPrepareState B S k) :
    ToomRawProductState B S k :=
  match s with | .ready x => .layer x | _ => .prepare s

private theorem preparedRawIdle {B S : Type} {k : Nat} (s : ToomRawPrepareState B S k)
    (H : preparedRawDone s = true) : toomRawPrepareTick s = (s,[]) := by
  cases s <;> first | rfl | contradiction

/-- Preparation and exact arithmetic execute under one controller.
The runtime handoff routes physical heads at their existing cursor;
there is no numerical width parameter in this tick. -/
def toomRawProductTick {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (ToomDescentBank (B × ToomTailPorts k) k) S) :
    ToomRawProductState B S k → ToomRawProductState B S k × List Bool
  | .prepare s =>
    if preparedRawDone s then (preparedRawExit s,[])
    else let v := toomRawPrepareTick s; (.prepare v.1,v.2)
  | .layer s => let v := toomStackLayerTick P s; (.layer v.1,v.2)

private theorem rawProductLift {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (ToomDescentBank (B × ToomTailPorts k) k) S)
    (u : Nat) (s : ToomStackLayerState B S k) :
    execute (toomRawProductTick P) u (.layer s) =
      let v := execute (toomStackLayerTick P) u s
      (.layer v.1,v.2) := by
  induction u generalizing s with
  | zero => rfl
  | succ u ih => simp only [execute.eq_2,toomRawProductTick,ih]

/-- End-to-end exact mounted layer started from raw operand bits and
blank frame ports, with the supplied child bound at the derived padded
width. This closes free preparation and the layer handoff, not
arbitrary-depth recursion or the asymptotic multiplier theorem. -/
theorem mountedToomRawProduct {B S : Type} {k : Nat}
    (P : ReusableMountedProduct (ToomDescentBank (B × ToomTailPorts k) k) S)
    (bank : B) (hk : 0 < k) (xs ys : List Bool) (sizeOrder : ys.length ≤ xs.length)
    (older : List (WordFrameCell (ToomStackTag k))) (C : Nat → Nat)
    (M : ∀ w ≤ xs.length, xs.length ≤ k*w → k*w < xs.length+k → ReusableMountedProductBound P ((bank,toomTailBlank k),toomBankBlank k)
      (toomPointWidth w k) (toomPointWidth w k) (C w)) :
    ∃ (w : Nat) (zs : Fin (toomPointCount k) → List Bool), xs.length ≤ k*w ∧ k*w < xs.length+k ∧
      let outRuler := List.replicate (xs.length+ys.length) false
      let delays (i : Fin (toomPointCount k)) := List.replicate (w*i.val) false
      ChargedSegment (toomRawProductTick P)
        (.prepare (mountedToomRawInput bank k hk xs ys older))
        (.layer (.live (.readback
          (.normalize (.ready ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],outRuler⟩
            ⟨[],canonicalBits (xs.length+ys.length) (represented id xs * represented id ys)⟩)
            (preparedToomSampleBank zs delays))
          ⟨bank,⟨⟨[],xs⟩,⟨[],ys⟩,⟨[],List.replicate w false⟩,⟨[],[]⟩,⟨[],[]⟩⟩,
            fun i => ⟨[],toomNodeWord w k i.val xs⟩,fun i => ⟨[],toomNodeWord w k i.val ys⟩⟩)
          blankToomCallRails older))
        [] (mountedToomRawBudget k w (xs.length+ys.length)+1+
          mountedToomStackLayerBudget w k (C w) xs.length ys.length (xs.length+ys.length)) := by
  obtain ⟨w,W₁,W₂,W₃,t,ht,T⟩ := mountedToomRawPrepare (S := S) bank k hk xs ys older
  let limb := List.replicate w false
  let extent := List.replicate (xs.length+ys.length) false
  let delays (i : Fin (toomPointCount k)) := List.replicate (w*i.val) false
  have A := toomChargedRoute toomRawPrepareTick (toomRawProductTick P) preparedRawDone
    (.prepare) preparedRawExit preparedRawIdle
    (fun s h => by simp [toomRawProductTick,h]) (fun s h => by simp [toomRawProductTick,h]) T rfl
  change ChargedSegment (toomRawProductTick P) (.prepare (mountedToomRawInput bank k hk xs ys older))
    (.layer (mountedToomStackLayerInput bank w k xs ys limb extent delays older)) [] _ at A
  obtain ⟨zs,_,u,hu,U⟩ := mountedToomStackLayer P bank w xs ys limb extent delays older hk W₂
    (sizeOrder.trans W₂) (List.length_replicate ..) (List.length_replicate ..)
    (fun _ => List.length_replicate ..) (M w W₁ W₂ W₃)
  let stop := (execute (toomStackLayerTick P) u
    (mountedToomStackLayerInput bank w k xs ys limb extent delays older)).1
  have Follow : ChargedSegment (toomRawProductTick P)
      (.layer (mountedToomStackLayerInput bank w k xs ys limb extent delays older))
      (.layer stop) [] u := by
    refine ⟨u,Nat.le_refl _,?_⟩
    rw [rawProductLift]
    simp only [stop,U]
  obtain ⟨cost,h,R⟩ := A.join Follow
  refine ⟨w,zs,W₂,W₃,cost,?_,?_⟩
  · have E : extent.length = xs.length+ys.length := List.length_replicate ..
    rw [E] at hu
    omega
  · simpa only [stop,U,limb,extent,delays,List.nil_append] using R

end PrimeFieldTapeLedger.ReducedAddTape
