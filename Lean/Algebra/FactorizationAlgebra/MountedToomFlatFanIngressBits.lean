import FactorizationAlgebra.MountedToomFlatRawFanBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The extra microstate records a real left probe. It does not contain
any word, depth, width, or set of occupied ports. -/
inductive FlatFanIngressPhase where
  | run | probe | rawReady | layer
  deriving DecidableEq

structure FlatFanIngressBitState (k : Nat) where
  stage : FlatFanIngressPhase
  fan : FlatFanBitState k

private def fanIngressActive {k : Nat} (a : ToomRoleLayout k) (j : ToomGlobalRole k) : Bool :=
  if j = flatRawLimbRole a then true else (flatFanRoleDecode (a.symm j)).isSome

private theorem fanIngressActive_master {k : Nat} (a : ToomRoleLayout k) :
    fanIngressActive a (flatRawLimbRole a) = true := by simp [fanIngressActive]

private theorem fanIngressActive_target {k : Nat} (a : ToomRoleLayout k) (t : ToomRawTarget k) :
    fanIngressActive a (flatFanRole a t) = true := by
  simp [fanIngressActive,flatFanRole,flatFanRoleDecode_target]

private def fanAnchorOccupied {k : Nat} (s : FlatFanBitState k) : Bool :=
  (s.bank (flatFanRole s.layout .accumulator) false).current

private def fanIngressProbe {k : Nat} (s : FlatFanBitState k) : FlatFanBitState k :=
  {s with bank := fun j => if fanIngressActive s.layout j then wordBitKeep (s.bank j) .left
    else s.bank j}

private def fanIngressCommit {k : Nat} (s : FlatFanBitState k) : FlatFanBitState k :=
  let anchor := fanAnchorOccupied s
  {s with
    phase := if anchor then .back else .ready
    bank := fun j => if fanIngressActive s.layout j && !(anchor && (s.bank j false).current)
      then wordBitKeep (s.bank j) .right else s.bank j}

/-- The original one-tick burst is reused. Two simultaneous standard
bit transitions implement each rewind step, including the final blank
probe. The two real controller gates move no head on any tape. -/
def flatFanIngressBitTick {k : Nat} (s : FlatFanIngressBitState k) :
    FlatFanIngressBitState k × List Bool :=
  match s.stage with
  | .run =>
    match s.fan.phase with
    | .back => (⟨.probe,fanIngressProbe s.fan⟩,[])
    | .ready => (⟨.rawReady,s.fan⟩,[])
    | _ => let t := flatFanBitTick s.fan; (⟨.run,t.1⟩,t.2)
  | .probe => (⟨.run,fanIngressCommit s.fan⟩,[])
  | .rawReady => (⟨.layer,s.fan⟩,[])
  | .layer => (s,[])

set_option linter.style.haveILetI false in
theorem flatFanIngressControl_finite (k : Nat) :
    Finite (ToomRoleLayout k × ToomFanPhase (toomRawBurst k) × FlatFanIngressPhase ×
      (ToomGlobalRole k → Bool)) := by
  letI : Finite (ToomRoleLayout k × ToomFanPhase (toomRawBurst k) × Bool) :=
    flatFanBitControl_finite k
  let code : FlatFanIngressPhase → Fin 4 := fun p => match p with
    | .run => 0 | .probe => 1 | .rawReady => 2 | .layer => 3
  have I : Function.Injective code := by
    intro a b E
    have J := congrArg Fin.val E
    cases a <;> cases b <;> first | rfl | simp [code] at J
  let f : (ToomRoleLayout k × ToomFanPhase (toomRawBurst k) × FlatFanIngressPhase ×
      (ToomGlobalRole k → Bool)) →
      ((ToomRoleLayout k × ToomFanPhase (toomRawBurst k) × Bool) × Fin 4 ×
        (ToomGlobalRole k → Bool)) := fun p => ((p.1,p.2.1,false),code p.2.2.1,p.2.2.2)
  apply Finite.of_injective f
  intro a b E
  have A := congrArg (fun q : _ × Fin 4 × _ => q.1.1) E
  have B := congrArg (fun q : _ × Fin 4 × _ => q.1.2.1) E
  have C := congrArg (fun q : _ × Fin 4 × _ => q.2.1) E
  have D := congrArg (fun q : _ × Fin 4 × _ => q.2.2) E
  exact Prod.ext A (Prod.ext B (Prod.ext (I C) D))

private def fanIngressWordBack (w : WordHead) : WordHead :=
  match w.past with | [] => w | b::bs => ⟨bs,b::w.rest⟩

private theorem fanProbeRead {t : Bool → ContinuationBitTape} {w : WordHead}
    (H : WordBitView t w) : (wordBitKeep t .left false).current = wordBitRead w.past false := by
  rcases w with ⟨p,q⟩
  cases p with
  | nil => exact congrFun (wordBitView_probeEmpty _ _ H) false
  | cons b bs => exact (wordBitView_moveLeft _ _ _ _ H).current false

private theorem fanCommitView {t : Bool → ContinuationBitTape} {w : WordHead} (go : Bool)
    (H : WordBitView t w) :
    WordBitView
      (if go && (wordBitKeep t .left false).current then wordBitKeep t .left
        else wordBitKeep (wordBitKeep t .left) .right)
      (if go then fanIngressWordBack w else w) := by
  rw [fanProbeRead H]
  rcases w with ⟨p,q⟩
  cases p with
  | nil => cases go <;> exact wordBitView_restoreEmpty _ _ H
  | cons b bs =>
    cases go
    · exact wordBitView_gather _ _ _ _ (wordBitView_moveLeft _ _ _ _ H)
    · exact wordBitView_moveLeft _ _ _ _ H

private theorem fanRewindProjection {k : Nat} {s : FlatFanBitState k}
    {w : ToomFanState (ToomRawTarget k) (toomRawBurst k)} (V : FlatFanBitView s w) :
    fanAnchorOccupied (fanIngressProbe s) = wordBitRead (w.ports .accumulator).past false := by
  have E := fanIngressActive_target s.layout .accumulator
  unfold fanAnchorOccupied fanIngressProbe
  simp only [E,ite_true]
  exact fanProbeRead (V.targets .accumulator)

private theorem fanRewindPair {k : Nat} {s : FlatFanBitState k}
    (j : ToomGlobalRole k) (J : fanIngressActive s.layout j = true)
    (w : WordHead) (W : WordBitView (s.bank j) w) :
    WordBitView ((fanIngressCommit (fanIngressProbe s)).bank j)
      (if fanAnchorOccupied (fanIngressProbe s) then fanIngressWordBack w else w) := by
  let t := s.bank j
  let go := fanAnchorOccupied (fanIngressProbe s)
  change WordBitView (if fanIngressActive s.layout j &&
      !(go && ((fanIngressProbe s).bank j false).current) then
      wordBitKeep ((fanIngressProbe s).bank j) .right else (fanIngressProbe s).bank j) _
  simp only [J,Bool.true_and]
  have E : (fanIngressProbe s).bank j = wordBitKeep t .left := by simp [fanIngressProbe,J,t]
  rw [E]
  have Q := fanCommitView go W
  by_cases B : (go && (wordBitKeep t .left false).current) = true <;> simp [B,t] at Q ⊢ <;> exact Q

theorem flatFanIngressRewindStep {k : Nat} (s : FlatFanBitState k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k))
    (V : FlatFanBitView s w) (H : w.phase = .back) :
    ∃ r, execute flatFanIngressBitTick 2 ⟨.run,s⟩ = (⟨.run,r⟩,[]) ∧
      FlatFanBitView r (flatFanWordTick w).1 := by
  let r := fanIngressCommit (fanIngressProbe s)
  have S : s.phase = .back := V.phase.trans H
  have G := fanRewindProjection V
  refine ⟨r,by simp [flatFanIngressBitTick,S,execute,r],?_⟩
  have M := fanRewindPair (s := s) _ (fanIngressActive_master s.layout) _ V.master
  have T (i : ToomRawTarget k) := fanRewindPair (s := s) _ (fanIngressActive_target s.layout i) _ (V.targets i)
  cases E : (w.ports .accumulator).past with
  | nil =>
    rw [E] at G
    have Q : fanAnchorOccupied (fanIngressProbe s) = false := G
    simp only [Q,Bool.false_eq_true,ite_false] at M T
    exact ⟨by simp [r,fanIngressCommit,Q,flatFanWordTick,toomFanTick,H,E],by
      change WordBitView (r.bank (flatRawLimbRole s.layout)) _
      simpa only [flatFanWordTick,toomFanTick,H,E] using M,fun i => by
      change WordBitView (r.bank (flatFanRole s.layout i)) _
      simpa only [flatFanWordTick,toomFanTick,H,E] using T i⟩
  | cons b bs =>
    rw [E] at G
    have Q : fanAnchorOccupied (fanIngressProbe s) = true := G
    simp only [Q,ite_true] at M T
    refine ⟨by simp [r,fanIngressCommit,Q,flatFanWordTick,toomFanTick,H,E],?_,fun i => ?_⟩
    · simp only [flatFanWordTick,toomFanTick,H,E]
      change WordBitView (r.bank (flatRawLimbRole s.layout)) (fanIngressWordBack w.master)
      exact M
    · simp only [flatFanWordTick,toomFanTick,H,E]
      change WordBitView (r.bank (flatFanRole s.layout i)) (fanIngressWordBack (w.ports i))
      exact T i


private theorem fanIngressOnePreserved {k : Nat} (s : FlatFanIngressBitState k) :
    FlatFanBitPreserved s.fan (flatFanIngressBitTick s).1.fan := by
  rcases s with ⟨stage,fan⟩
  have I : FlatFanBitPreserved fan fan := ⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩
  cases stage with
  | run =>
    have F := flatFanBitPreserved fan 1
    cases E : fan.phase
    · simpa only [flatFanIngressBitTick,E,execute.eq_2,execute.eq_1] using F
    · simpa only [flatFanIngressBitTick,E,execute.eq_2,execute.eq_1] using F
    · simp only [flatFanIngressBitTick,E]
      refine ⟨rfl,rfl,rfl,fun j M N => ?_⟩
      simp [fanIngressProbe,fanIngressActive,M,N]
    · simpa only [flatFanIngressBitTick,E] using I
  | probe =>
    refine ⟨rfl,rfl,rfl,fun j M N => ?_⟩
    simp [flatFanIngressBitTick,fanIngressCommit,fanIngressActive,M,N]
  | rawReady => exact I
  | layer => exact I

theorem flatFanIngressPreserved {k : Nat} (s : FlatFanIngressBitState k) (t : Nat) :
    FlatFanBitPreserved s.fan (execute flatFanIngressBitTick t s).1.fan := by
  induction t generalizing s with
  | zero => exact ⟨rfl,rfl,rfl,fun _ _ _ => rfl⟩
  | succ t ih =>
    let u := (flatFanIngressBitTick s).1
    have H := fanIngressOnePreserved s
    have G := ih u
    exact ⟨G.layout.trans H.layout,G.stack.trans H.stack,G.depth.trans H.depth,fun j M N =>
      (G.other j (by rw [H.layout]; exact M) (by rw [H.layout]; exact N)).trans (H.other j M N)⟩

private theorem fanRefBackStep {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (x y extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) (H : w.phase = .back) :
    toomFlatTick hk (flatFanRef a stack marks x y extent fixed w) =
      (flatFanRef a stack marks x y extent fixed (flatFanWordTick w).1,[]) := by
  rcases w with ⟨p,m,ports⟩
  change p = .back at H
  subst p
  let wrap := flatFanRef a stack marks x y extent fixed
  let z : ToomFanState (ToomRawTarget k) (toomRawBurst k) × List Bool :=
    match (ports .accumulator).past with
     | [] => (⟨.ready,m,ports⟩,[])
     | _::_ => (⟨.back,fanIngressWordBack m,fun i => fanIngressWordBack (ports i)⟩,[])
  change (wrap z.1,z.2) = (wrap (flatFanWordTick ⟨.back,m,ports⟩).1,[])
  cases E : (ports .accumulator).past with
  | nil => simp only [z,flatFanWordTick,toomFanTick,E]
  | cons _ _ => simp only [z,flatFanWordTick,toomFanTick,E]; rfl

/-- Proof-only view after a number of shared successful rewind probes:
each port stops at its own origin before the longest port. -/
def flatFanRewoundWord (r : Nat) (w : WordHead) : WordHead :=
  ⟨w.past.drop r,(w.past.take r).reverse ++ w.rest⟩

private theorem rewindWordZero (w : WordHead) : flatFanRewoundWord 0 w = w := by cases w; rfl

private theorem rewindWordStep (r : Nat) (w : WordHead) :
    flatFanRewoundWord r (fanIngressWordBack w) = flatFanRewoundWord (r+1) w := by
  rcases w with ⟨p,rs⟩
  cases p <;> simp [fanIngressWordBack,flatFanRewoundWord,List.reverse_cons,List.append_assoc]

def flatFanRewoundState {k : Nat} (r : Nat)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) :
    ToomFanState (ToomRawTarget k) (toomRawBurst k) :=
  ⟨.ready,flatFanRewoundWord r w.master,fun i => flatFanRewoundWord r (w.ports i)⟩

/-- Common rewind receipt, with no supplied per-port table and no
head reset: the actual mounted accumulator drives all selected pairs. -/
theorem flatFanIngressRewind {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatFanBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (x y extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) (r : Nat)
    (V : FlatFanBitView s w) (H : w.phase = .back) (L : (w.ports .accumulator).past.length = r) :
    ∃ out, execute flatFanIngressBitTick (2*(r+1)) ⟨.run,s⟩ = (⟨.run,out⟩,[]) ∧
      execute (toomFlatTick hk) (r+1) (flatFanRef s.layout stack marks x y extent fixed w) =
        (flatFanRef s.layout stack marks x y extent fixed (flatFanRewoundState r w),[]) ∧
      FlatFanBitView out (flatFanRewoundState r w) := by
  induction r generalizing s w with
  | zero =>
    have E := List.length_eq_zero_iff.mp L
    obtain ⟨u,F,U⟩ := flatFanIngressRewindStep s w V H
    have G : (flatFanWordTick w).1 = flatFanRewoundState 0 w := by
      rcases w with ⟨p,m,ports⟩
      change p = .back at H
      subst p
      change (ports .accumulator).past = [] at E
      simp [flatFanWordTick,toomFanTick,E,flatFanRewoundState,rewindWordZero]
    rw [G] at U
    exact ⟨u,F,by simp only [execute.eq_2,execute.eq_1,fanRefBackStep hk s.layout stack marks x y
      extent fixed w H,G,List.nil_append],U⟩
  | succ r ih =>
    cases E : (w.ports .accumulator).past with
    | nil => simp [E] at L
    | cons b bs =>
      let v := (flatFanWordTick w).1
      have W : v = ⟨.back,fanIngressWordBack w.master,fun i => fanIngressWordBack (w.ports i)⟩ := by
        simp only [v,flatFanWordTick,toomFanTick,H,E]
        rfl
      have J : v.phase = .back := congrArg ToomFanState.phase W
      have K : (v.ports .accumulator).past.length = r := by
        simp only [W,fanIngressWordBack,E]
        simp only [E,List.length_cons,Nat.succ.injEq] at L
        exact L
      have End : flatFanRewoundState r v = flatFanRewoundState (r+1) w := by
        rw [W]
        simp only [flatFanRewoundState,rewindWordStep]
      obtain ⟨mid,A,VA⟩ := flatFanIngressRewindStep s w V H
      have Eq : mid.layout = s.layout := by
        have P := flatFanIngressPreserved (⟨.run,s⟩ : FlatFanIngressBitState k) 2
        rw [A] at P
        exact P.layout
      obtain ⟨out,B,C,VB⟩ := ih mid v VA J K
      rw [Eq,End] at C
      rw [End] at VB
      refine ⟨out,?_,?_,VB⟩
      · rw [show 2*(r+1+1) = 2+2*(r+1) by omega,execute_add,A]
        simp only [B,List.nil_append]
      · have First : execute (toomFlatTick hk) 1
            (flatFanRef s.layout stack marks x y extent fixed w) =
            (flatFanRef s.layout stack marks x y extent fixed v,[]) := by
          simp only [execute.eq_2,execute.eq_1,fanRefBackStep hk s.layout stack marks x y extent fixed w H,
            List.nil_append,v]
        rw [show r+1+1 = 1+(r+1) by omega,execute_add,First]
        simp only [C,List.nil_append]

/-- Exact ordinary global-layer ingress record; every field is the
already-mounted role. The legacy empty stack in raw preparation is not
active, and the original tagged stack is passed on unchanged. -/
def flatFanGlobalEntry {B : Type} {k : Nat} (a : ToomRoleLayout k) (stack : ToomRoleStack k)
    (marks : List Unit) (left right extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) : ToomFlatState B k :=
  ⟨.toom (.layer (.live
    (.left (.limb ⟨0,by omega⟩ (fun i => w.ports (.left i)) ⟨left,w.master⟩ fixed.opScratch fixed.opDelay)
      ⟨fixed.workspace,right,fun i => w.ports (.right i),fixed.products,
        ⟨fun i => w.ports (.delay i),w.ports .accumulator,extent,fixed.divScratch,fixed.output⟩⟩)
    fixed.parking a stack)),marks⟩

theorem flatFanIngressTwoGates {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatFanBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (left right extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k))
    (V : FlatFanBitView s w) (H : w.phase = .ready) :
    execute flatFanIngressBitTick 2 ⟨.run,s⟩ = (⟨.layer,s⟩,[]) ∧
    execute (toomFlatTick hk) 2 (flatFanRef s.layout stack marks left right extent fixed w) =
      (flatFanGlobalEntry s.layout stack marks left right extent fixed w,[]) := by
  have E := V.phase.trans H
  refine ⟨by simp [flatFanIngressBitTick,E,execute],?_⟩
  rcases w with ⟨p,m,ports⟩
  change p = .ready at H
  subst p
  rfl


private def ingressRate {k : Nat} : ToomRawTarget k → Nat
  | .left _ | .right _ => 1
  | .delay i => i.val
  | .accumulator => (toomPointCount k-1)+2

private def ingressPad {k : Nat} : ToomRawTarget k → Nat
  | .left _ | .right _ => toomSlack k
  | .delay _ => 0
  | .accumulator => toomRawPadAcc k

private def ingressCells {k : Nat} (last : Bool) (i : ToomRawTarget k) : Nat :=
  if last then ingressPad i else ingressRate i

private theorem ingressRateFit {k : Nat} (hk : 0 < k) (i : ToomRawTarget k) :
    ingressRate i ≤ toomRawBurst k := by
  have P : 0 < toomPointCount k := by unfold toomPointCount; omega
  refine (show ingressRate i ≤ toomPointCount k+1 from ?_).trans (le_max_left _ _)
  cases i with
  | left _ | right _ | accumulator => simp only [ingressRate]; omega
  | delay i => have := i.isLt; simp only [ingressRate]; omega

private theorem ingressPadFit {k : Nat} (i : ToomRawTarget k) : ingressPad i ≤ toomRawBurst k := by
  apply le_trans _ (le_max_right _ _)
  cases i <;> simp only [ingressPad,toomRawPadAcc] <;> omega

private def fanWritten {k : Nat} (p : ToomRawTarget k → List Bool) : ToomRawTarget k → WordHead :=
  fun i => ⟨p i,[]⟩

private theorem fanIngressBurst {k : Nat} (last : Bool) (u : Nat) (fit : u ≤ toomRawBurst k)
    (master : WordHead) (p : ToomRawTarget k → List Bool) :
    execute flatFanWordTick (u+1) ⟨.burst last ⟨u,by omega⟩,master,fanWritten p⟩ =
      (⟨if last then .back else .scan,master,
        fanWritten (fun i => List.replicate (min u (ingressCells last i)) false ++ p i)⟩,[]) := by
  induction u generalizing p with
  | zero => cases last <;> rfl
  | succ u ih =>
    let p' (i : ToomRawTarget k) := if u+1 ≤ ingressCells last i then false::p i else p i
    have X : flatFanWordTick ⟨.burst last ⟨u+1,by omega⟩,master,fanWritten p⟩ =
        (⟨.burst last ⟨u,by omega⟩,master,fanWritten p'⟩,[]) := by
      change toomFanTick ingressRate ingressPad .accumulator _ = _
      simp only [toomFanTick,Nat.succ_ne_zero,dite_false]
      congr 2
      funext i
      by_cases W : u+1 ≤ ingressCells last i
      · have W' : u+1 ≤ (if last then ingressPad i else ingressRate i) := W
        rw [ite_eq_left W']
        have E : p' i = false::p i := ite_eq_left W
        change (⟨false::p i,[]⟩ : WordHead) = ⟨p' i,[]⟩
        rw [E]
      · have W' : ¬u+1 ≤ (if last then ingressPad i else ingressRate i) := W
        rw [ite_eq_right W']
        have E : p' i = p i := ite_eq_right W
        change (⟨p i,[]⟩ : WordHead) = ⟨p' i,[]⟩
        rw [E]
    have J (i : ToomRawTarget k) : List.replicate (min u (ingressCells last i)) false ++ p' i =
        List.replicate (min (u+1) (ingressCells last i)) false ++ p i := by
      by_cases W : u+1 ≤ ingressCells last i
      · have W' : u ≤ ingressCells last i := by omega
        simp only [p',ite_eq_left W,min_eq_left W,min_eq_left W']
        change List.replicate u false ++ ([false] ++ p i) = _
        rw [← List.append_assoc,← show List.replicate 1 false = [false] from rfl,
          ← List.replicate_add]
      · have W' : ingressCells last i ≤ u := by omega
        simp only [p',ite_eq_right W,min_eq_right W',min_eq_right (Nat.le_succ_of_le W')]
    rw [show (u+1)+1 = 1+(u+1) by omega,execute_add]
    have X' : execute flatFanWordTick 1 ⟨.burst last ⟨u+1,by omega⟩,master,fanWritten p⟩ =
      (⟨.burst last ⟨u,by omega⟩,master,fanWritten p'⟩,[]) := by
      simp only [execute.eq_2,execute.eq_1,X,List.nil_append]
    rw [X']
    simp only [ih (by omega) p',J,List.nil_append]

private theorem fanIngressForwardAdd {k : Nat} (m n : Nat)
    (s : ToomFanState (ToomRawTarget k) (toomRawBurst k))
    (M : flatFanForwardTicks m s) (N : flatFanForwardTicks n (execute flatFanWordTick m s).1) :
    flatFanForwardTicks (m+n) s := by
  induction m generalizing s with
  | zero => simpa only [Nat.zero_add,execute.eq_1] using N
  | succ m ih =>
    rw [show m+1+n = (m+n)+1 by omega]
    exact ⟨M.1,ih _ M.2 N⟩

private theorem fanIngressOneBlock {k : Nat} (hk : 0 < k) (q : List Bool) (p : ToomRawTarget k → List Bool)
    (past : List Bool) :
    execute flatFanWordTick (toomRawBurst k+2) ⟨.scan,⟨past,q⟩,fanWritten p⟩ =
      (⟨if q.isEmpty then .back else .scan,
        (match q with | [] => ⟨past,[]⟩ | b::bs => ⟨b::past,bs⟩),
        fanWritten (fun i => List.replicate (ingressCells q.isEmpty i) false ++ p i)⟩,[]) := by
  cases q with
  | nil =>
    have H := fanIngressBurst (k := k) true (toomRawBurst k) (Nat.le_refl _) ⟨past,[]⟩ p
    have E : (fun i : ToomRawTarget k => min (toomRawBurst k) (ingressCells true i)) =
        fun i => ingressCells true i := by
      funext i
      exact min_eq_right (ingressPadFit i)
    simp only [List.isEmpty_nil,ite_true]
    rw [show toomRawBurst k+2 = (toomRawBurst k+1)+1 by omega,execute.eq_2]
    change ((execute flatFanWordTick (toomRawBurst k+1) ⟨.burst true ⟨toomRawBurst k,by omega⟩,
      ⟨past,[]⟩,fanWritten p⟩).1,[]++(execute flatFanWordTick (toomRawBurst k+1)
      ⟨.burst true ⟨toomRawBurst k,by omega⟩,⟨past,[]⟩,fanWritten p⟩).2) = _
    simp only [H,List.nil_append,ite_true]
    congr 2
    funext i
    simp only [fanWritten,congrFun E i]
  | cons b bs =>
    have H := fanIngressBurst (k := k) false (toomRawBurst k) (Nat.le_refl _) ⟨b::past,bs⟩ p
    have E : (fun i : ToomRawTarget k => min (toomRawBurst k) (ingressCells false i)) =
        fun i => ingressCells false i := by
      funext i
      exact min_eq_right (ingressRateFit hk i)
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
    rw [show toomRawBurst k+2 = (toomRawBurst k+1)+1 by omega,execute.eq_2]
    change ((execute flatFanWordTick (toomRawBurst k+1) ⟨.burst false ⟨toomRawBurst k,by omega⟩,
      ⟨b::past,bs⟩,fanWritten p⟩).1,[]++(execute flatFanWordTick (toomRawBurst k+1)
      ⟨.burst false ⟨toomRawBurst k,by omega⟩,⟨b::past,bs⟩,fanWritten p⟩).2) = _
    simp only [H,List.nil_append,Bool.false_eq_true,ite_false]
    congr 2
    funext i
    simp only [fanWritten,congrFun E i]

def flatFanIngressForwardBudget (k w : Nat) : Nat := (toomRawBurst k+2)*(w+1)

private def ingressWordWidth {k : Nat} (w : Nat) (i : ToomRawTarget k) : Nat :=
  ingressPad i+w*ingressRate i

/-- One invariant on the suffix of the mounted master drives the whole
forward run. A terminal padding block is included once, after all live
cells; every written target is still at its right edge. -/
theorem flatFanIngressForwardWords {k : Nat} (hk : 0 < k) (rest past : List Bool)
    (p : ToomRawTarget k → List Bool) :
    let start : ToomFanState (ToomRawTarget k) (toomRawBurst k) := ⟨.scan,⟨past,rest⟩,fanWritten p⟩
    let back : ToomFanState (ToomRawTarget k) (toomRawBurst k) := ⟨.back,⟨rest.reverse++past,[]⟩,
      fanWritten (fun i => List.replicate (ingressWordWidth rest.length i) false ++ p i)⟩
    flatFanForwardTicks (flatFanIngressForwardBudget k rest.length) start ∧
    execute flatFanWordTick (flatFanIngressForwardBudget k rest.length) start = (back,[]) := by
  intro start back
  induction rest generalizing past p with
  | nil =>
    refine ⟨?_,?_⟩
    · simpa only [flatFanIngressForwardBudget,List.length_nil,Nat.zero_add,Nat.mul_one] using
        (flatFanFirstBurstForward start rfl)
    · simpa [start,back,flatFanIngressForwardBudget,ingressWordWidth,ingressCells] using
        (fanIngressOneBlock hk ([] : List Bool) p past)
  | cons b rest ih =>
    let u : ToomFanState (ToomRawTarget k) (toomRawBurst k) :=
      ⟨.scan,⟨b::past,rest⟩,fanWritten (fun i => List.replicate (ingressRate i) false ++ p i)⟩
    have Step : execute flatFanWordTick (toomRawBurst k+2) start = (u,[]) := by
      simpa only [start,u,List.isEmpty_cons,Bool.false_eq_true,ite_false,ingressCells] using
        (fanIngressOneBlock hk (b::rest) p past)
    have Cut : flatFanIngressForwardBudget k (b::rest).length =
        (toomRawBurst k+2)+flatFanIngressForwardBudget k rest.length := by
      simp only [flatFanIngressForwardBudget,List.length_cons,Nat.mul_succ]
      omega
    have V := ih (b::past) (fun i => List.replicate (ingressRate i) false ++ p i)
    have Tail : flatFanForwardTicks (flatFanIngressForwardBudget k rest.length) u := V.1
    rw [Cut]
    refine ⟨fanIngressForwardAdd _ _ start (flatFanFirstBurstForward start rfl) (by rw [Step]; exact Tail),?_⟩
    rw [execute_add,Step]
    change (let t := execute flatFanWordTick (flatFanIngressForwardBudget k rest.length) u
      (t.1,[]++t.2)) = (back,[])
    simp only [u,V.2,List.nil_append,back,List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 2
    funext i
    simp only [fanWritten,ingressWordWidth,List.length_cons,Nat.succ_mul,← List.append_assoc,
      ← List.replicate_add]
    ring_nf

private theorem fanIngressForwardEmbed {k : Nat} (n : Nat)
    (s : FlatFanBitState k) (w : ToomFanState (ToomRawTarget k) (toomRawBurst k))
    (V : FlatFanBitView s w) (H : flatFanForwardTicks n w) :
    execute flatFanIngressBitTick n ⟨.run,s⟩ =
      let t := execute flatFanBitTick n s
      (⟨.run,t.1⟩,t.2) := by
  induction n generalizing s w with
  | zero => rfl
  | succ n ih =>
    obtain ⟨mid,A,W⟩ := flatFanBitStep w s V H.1
    have E : flatFanBitTick s = (mid,[]) := by
      simpa only [execute.eq_2,execute.eq_1,List.append_nil] using A
    have J : flatFanIngressBitTick (⟨.run,s⟩ : FlatFanIngressBitState k) = (⟨.run,mid⟩,[]) := by
      have P := V.phase
      have Busy := H.1
      cases X : w.phase
      · simp only [flatFanIngressBitTick,P.trans X,E]
      · simp only [flatFanIngressBitTick,P.trans X,E]
      · rw [X] at Busy; exact False.elim Busy
      · rw [X] at Busy; exact False.elim Busy
    simp only [execute.eq_2,J,E,ih mid (flatFanWordTick w).1 W H.2,List.nil_append]


def flatFanIngressAnchor (k w : Nat) : Nat :=
  toomAccumulatorWidth (toomPointCount k) w (2*toomPointWidth w k)

private theorem flatFanAnchorWidth {k : Nat} (w : Nat) :
    ingressWordWidth w (.accumulator : ToomRawTarget k) = flatFanIngressAnchor k w := by
  unfold ingressWordWidth ingressPad ingressRate flatFanIngressAnchor toomRawPadAcc
    toomAccumulatorWidth toomPointWidth
  ring

private theorem fanIngressTargetFits {k : Nat} (w : Nat) (i : ToomRawTarget k) :
    ingressWordWidth w i ≤ flatFanIngressAnchor k w := by
  rw [← flatFanAnchorWidth (k := k) w]
  apply Nat.add_le_add _ (Nat.mul_le_mul_left w _)
  · cases i <;> simp only [ingressPad,toomRawPadAcc] <;> omega
  · cases i with
    | left _ | right _ | accumulator => simp only [ingressRate]; omega
    | delay i => have := i.isLt; simp only [ingressRate]; omega

private theorem fanIngressMasterFits (k w : Nat) : w ≤ flatFanIngressAnchor k w := by
  rw [← flatFanAnchorWidth (k := k) w]
  have A : 1 ≤ (toomPointCount k-1)+2 := by omega
  have B := Nat.mul_le_mul_left w A
  simp only [Nat.mul_one] at B
  exact B.trans (Nat.le_add_left _ _)

def flatFanPreparedState {k : Nat} (ruler : List Bool) :
    ToomFanState (ToomRawTarget k) (toomRawBurst k) :=
  ⟨.ready,⟨[],ruler⟩,fun i => ⟨[],List.replicate (ingressWordWidth ruler.length i) false⟩⟩

theorem flatFanPreparedWidths {k : Nat} (ruler : List Bool) (i : Fin (toomPointCount k)) :
    let w := ruler.length
    let out := flatFanPreparedState (k := k) ruler
    out.ports (.left i) = ⟨[],List.replicate (toomPointWidth w k) false⟩ ∧
    out.ports (.right i) = ⟨[],List.replicate (toomPointWidth w k) false⟩ ∧
    out.ports (.delay i) = ⟨[],List.replicate (w*i.val) false⟩ ∧
    out.ports .accumulator = ⟨[],List.replicate (flatFanIngressAnchor k w) false⟩ := by
  simp [flatFanPreparedState,ingressWordWidth,ingressRate,ingressPad,
    toomPointWidth,Nat.add_comm,← flatFanAnchorWidth]

private theorem fanIngressFullRewind (xs : List Bool) (n : Nat) (H : xs.length ≤ n) :
    flatFanRewoundWord n ⟨xs.reverse,[]⟩ = ⟨[],xs⟩ := by
  have J : xs.reverse.length ≤ n := by simpa using H
  simp [flatFanRewoundWord,List.drop_eq_nil_of_le J,List.take_of_length_le J]

def flatFanIngressBitBudget (k w : Nat) : Nat :=
  flatFanIngressForwardBudget k w+2*(flatFanIngressAnchor k w+1)+2

def flatFanIngressReferenceBudget (k w : Nat) : Nat :=
  flatFanIngressForwardBudget k w+flatFanIngressAnchor k w+3

/-- All live bursts, terminal padding, the common physical rewind, and
both original global ingress fences on the one mounted role bank.
There is no arithmetic after the first left operand limb is selected. -/
theorem mountedToomFlatFanIngressBits {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatFanBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (x y extent : WordHead) (fixed : ToomRawFixed B k) (ruler : List Bool)
    (V : FlatFanBitView s ⟨.scan,⟨[],ruler⟩,fun _ => ⟨[],[]⟩⟩)
    (C : ContinuationBitView (toomContinuationCodec k) s.stack stack)
    (D : ContinuationBitView toomDepthBitCodec s.depth marks) :
    let start : ToomFanState (ToomRawTarget k) (toomRawBurst k) := ⟨.scan,⟨[],ruler⟩,fun _ => ⟨[],[]⟩⟩
    let outWord := flatFanPreparedState (k := k) ruler
    ∃ out, execute flatFanIngressBitTick (flatFanIngressBitBudget k ruler.length) ⟨.run,s⟩ =
        (⟨.layer,out⟩,[]) ∧
      execute (toomFlatTick hk) (flatFanIngressReferenceBudget k ruler.length)
        (flatFanRef s.layout stack marks x y extent fixed start) =
        (flatFanGlobalEntry s.layout stack marks x y extent fixed outWord,[]) ∧
      FlatFanBitView out outWord ∧ FlatFanBitPreserved s out ∧
      ContinuationBitView (toomContinuationCodec k) out.stack stack ∧
      ContinuationBitView toomDepthBitCodec out.depth marks := by
  intro start outWord
  let F := flatFanIngressForwardBudget k ruler.length
  let L := flatFanIngressAnchor k ruler.length
  let back : ToomFanState (ToomRawTarget k) (toomRawBurst k) :=
    ⟨.back,⟨ruler.reverse,[]⟩,fun i => ⟨List.replicate (ingressWordWidth ruler.length i) false,[]⟩⟩
  have H := flatFanIngressForwardWords (k := k) hk ruler [] (fun _ => [])
  have A : flatFanForwardTicks F start := H.1
  have G : execute flatFanWordTick F start = (back,[]) := by
    have J := H.2
    simp only [List.append_nil] at J
    exact J
  obtain ⟨mid,B,Ref,W,_⟩ := flatFanForwardExecute hk F s stack marks x y extent fixed start V A
  have U := fanIngressForwardEmbed F s start V A
  rw [B] at U
  rw [G] at Ref W
  have K : (back.ports .accumulator).past.length = L := by
    simp only [back,List.length_replicate,flatFanAnchorWidth,L]
  obtain ⟨out,Phys,Ref',W'⟩ := flatFanIngressRewind hk mid stack marks x y extent fixed back L W rfl K
  have Pmid : mid.layout = s.layout := by
    have Q := flatFanIngressPreserved (⟨.run,s⟩ : FlatFanIngressBitState k) F
    rw [U] at Q
    exact Q.layout
  have End : flatFanRewoundState L back = outWord := by
    have M := fanIngressFullRewind ruler L (fanIngressMasterFits k ruler.length)
    have T (i : ToomRawTarget k) := fanIngressFullRewind
      (List.replicate (ingressWordWidth ruler.length i) false) L
      (by simpa only [List.length_replicate] using fanIngressTargetFits ruler.length i)
    simp only [List.reverse_replicate] at T
    simp only [flatFanRewoundState,back,outWord,flatFanPreparedState,M,T]
  rw [End] at W' Ref'
  rw [Pmid] at Ref'
  have Pout : out.layout = s.layout := by
    have Q := flatFanIngressPreserved (⟨.run,mid⟩ : FlatFanIngressBitState k) (2*(L+1))
    rw [Phys] at Q
    exact Q.layout.trans Pmid
  obtain ⟨Gate,GateRef⟩ := flatFanIngressTwoGates hk out stack marks x y extent fixed outWord W' rfl
  rw [Pout] at GateRef
  have Exec : execute flatFanIngressBitTick (flatFanIngressBitBudget k ruler.length) ⟨.run,s⟩ =
      (⟨.layer,out⟩,[]) := by
    change execute flatFanIngressBitTick ((F+2*(L+1))+2) ⟨.run,s⟩ = _
    rw [execute_add,execute_add,U]
    simp only [Phys,Gate,List.nil_append]
  have RefRun :
      execute (toomFlatTick hk) (flatFanIngressReferenceBudget k ruler.length)
        (flatFanRef s.layout stack marks x y extent fixed start) =
        (flatFanGlobalEntry s.layout stack marks x y extent fixed outWord,[]) := by
    change execute (toomFlatTick hk) (F+L+3) _ = _
    rw [show F+L+3 = (F+(L+1))+2 by omega,execute_add,execute_add,Ref]
    simp only [Ref',GateRef,List.nil_append]
  have P := flatFanIngressPreserved (⟨.run,s⟩ : FlatFanIngressBitState k)
    (flatFanIngressBitBudget k ruler.length)
  rw [Exec] at P
  exact ⟨out,Exec,RefRun,W',P,by rw [P.stack]; exact C,by rw [P.depth]; exact D⟩

/-- Raw inputs and the pre-existing output ruler are outside all writes
and all rewind probes, under the original (possibly nonidentity) layout. -/
theorem flatFanIngressRawViews {k : Nat} {s out : FlatFanBitState k}
    (P : FlatFanBitPreserved s out) (left right extent : WordHead)
    (X : WordBitView (s.bank (s.layout (.inl 0))) left)
    (Y : WordBitView (s.bank (s.layout (.inl 1))) right)
    (E : WordBitView (s.bank (flatRawExtentRole s.layout)) extent) :
    WordBitView (out.bank (out.layout (.inl 0))) left ∧
    WordBitView (out.bank (out.layout (.inl 1))) right ∧
    WordBitView (out.bank (flatRawExtentRole out.layout)) extent := by
  have Raw (j : Fin 3) : out.bank (s.layout (.inl j)) = s.bank (s.layout (.inl j)) := by
    apply P.other
    · intro K
      have F := s.layout.injective K
      cases F
    · simp [flatFanRoleDecode]
  have F : out.bank (flatRawExtentRole s.layout) = s.bank (flatRawExtentRole s.layout) := by
    apply P.other
    · intro K
      have H := congrArg Fin.val (Sum.inr.inj (s.layout.injective K))
      change toomStackSlots k+toomPointCount k+4 = toomStackSlots k+toomPointCount k+0 at H
      omega
    · have S : (flatRawExtentSlot k).val = toomStackSlots k+toomPointCount k+4 := rfl
      have A : ¬ (flatRawExtentSlot k).val < toomPointCount k := by rw [S]; omega
      have B : ¬ (flatRawExtentSlot k).val < toomPointCount k+toomPointCount k := by
        rw [S,toomStackSlots]; omega
      have C : ¬ (toomStackSlots k ≤ (flatRawExtentSlot k).val ∧
          (flatRawExtentSlot k).val < toomStackSlots k+toomPointCount k) := by rw [S]; omega
      have D : (flatRawExtentSlot k).val ≠ toomStackSlots k+toomPointCount k+3 := by rw [S]; omega
      simp only [flatRawExtentRole,Equiv.symm_apply_apply,flatFanRoleDecode,dite_eq_right A,
        dite_eq_right B,dite_eq_right C,ite_eq_right D]
  rw [P.layout,Raw 0,Raw 1,F]
  exact ⟨X,Y,E⟩

end PrimeFieldTapeLedger.ReducedAddTape
