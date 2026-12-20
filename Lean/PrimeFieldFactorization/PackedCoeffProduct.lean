import PrimeFieldFactorization.ClosedScalarIO
namespace PrimeFieldTapeLedger.ReducedAddTape

inductive PackedCell where | data (b : Bool) | sep
  deriving DecidableEq

def packet (bits : List Bool) : List PackedCell := bits.map .data ++ [.sep]
def packNat (n : Nat) (xs : List Nat) : List PackedCell :=
  xs.flatMap (fun x => packet (canonicalBits n x))

structure PackedHead where
  past : List PackedCell
  rest : List PackedCell

inductive PairMode where | choose | walk (keep : Bool) | ready | bad
  deriving DecidableEq

structure PairLoader where
  mode : PairMode
  selector : WordHead
  streamX : PackedHead
  streamY : PackedHead
  xPast : List Bool
  yPast : List Bool
  rulerLeft : List Cell
  rulerHere : List Cell

/-- All access is at the current heads; in particular a skip follows the
actual separators, not an address calculation. One directive cell is read
per traversed or selected packet. -/
def pairLoadTick (s : PairLoader) : PairLoader × List Bool :=
  match s.mode with
  | .choose =>
    match s.selector.rest with
    | [] => ({s with mode := .bad},[])
    | true::rs => ({s with mode := .walk false,selector := s.selector.advance true rs},[])
    | false::rs =>
      (⟨.walk true,s.selector.advance false rs,s.streamX,s.streamY,s.xPast,s.yPast,
          .start::s.rulerLeft,s.rulerHere⟩,[])
  | .walk keep =>
    match s.streamX.rest,s.streamY.rest with
    | .data x::xs,.data y::ys =>
      (⟨.walk keep,s.selector,⟨.data x::s.streamX.past,xs⟩,⟨.data y::s.streamY.past,ys⟩,
        (if keep then x::s.xPast else s.xPast),(if keep then y::s.yPast else s.yPast),
        (if keep then .done (zeroCell false)::s.rulerLeft else s.rulerLeft),s.rulerHere⟩,[])
    | .sep::xs,.sep::ys =>
      (⟨if keep then .ready else .choose,s.selector,⟨.sep::s.streamX.past,xs⟩,
        ⟨.sep::s.streamY.past,ys⟩,s.xPast,s.yPast,s.rulerLeft,
        if keep then [.stop] else s.rulerHere⟩,[])
    | _,_ => ({s with mode := .bad},[])
  | .ready | .bad => (s,[])

/-- Compute exact endpoints for one real walk. Guarded pairing only requires
equal lengths here; native layout will instantiate both with width n. -/
theorem walkPacket (keep : Bool) (x y : List Bool) (same : x.length = y.length)
    (addr : WordHead) (lx ly rx ry : List PackedCell) (px py : List Bool)
    (l h : List Cell) :
    execute pairLoadTick (x.length+1)
      ⟨.walk keep,addr,⟨lx,packet x++rx⟩,⟨ly,packet y++ry⟩,px,py,l,h⟩ =
      (⟨if keep then .ready else .choose,addr,⟨(packet x).reverse++lx,rx⟩,
        ⟨(packet y).reverse++ly,ry⟩,if keep then x.reverse++px else px,
        if keep then y.reverse++py else py,
        if keep then List.replicate x.length (.done (zeroCell false))++l else l,
        if keep then [.stop] else h⟩,[]) := by
  induction x generalizing y lx ly px py l with
  | nil =>
    cases y with
    | nil => cases keep <;> rfl
    | cons b bs => simp at same
  | cons a as ih =>
    cases y with
    | nil => simp at same
    | cons b bs =>
      have E : as.length = bs.length := Nat.succ.inj same
      cases keep
      · have S : pairLoadTick ⟨.walk false,addr,⟨lx,packet (a::as)++rx⟩,
              ⟨ly,packet (b::bs)++ry⟩,px,py,l,h⟩ =
            (⟨.walk false,addr,⟨.data a::lx,packet as++rx⟩,⟨.data b::ly,packet bs++ry⟩,
              px,py,l,h⟩,[]) := rfl
        rw [List.length_cons,execute.eq_2,S]
        simp only [List.nil_append]
        rw [ih bs E]
        simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc]
      · have S : pairLoadTick ⟨.walk true,addr,⟨lx,packet (a::as)++rx⟩,
              ⟨ly,packet (b::bs)++ry⟩,px,py,l,h⟩ =
            (⟨.walk true,addr,⟨.data a::lx,packet as++rx⟩,⟨.data b::ly,packet bs++ry⟩,
              a::px,b::py,.done (zeroCell false)::l,h⟩,[]) := rfl
        rw [List.length_cons,execute.eq_2,S]
        simp only [List.nil_append]
        rw [ih bs E]
        simp [packet,List.reverse_cons,List.reverse_append,List.append_assoc,
          List.replicate_succ']

theorem canonicalBits_length (n x : Nat) : (canonicalBits n x).length = n :=
  (List.length_map _).trans (encode_length _ _ _ _)

def pairedPrefixX (n : Nat) (ps : List (Nat × Nat)) : List PackedCell := packNat n (ps.map Prod.fst)
def pairedPrefixY (n : Nat) (ps : List (Nat × Nat)) : List PackedCell := packNat n (ps.map Prod.snd)


theorem skipPackets (n : Nat) (ps : List (Nat × Nat)) (rest : List Bool)
    (lx ly rx ry : List PackedCell) (past px py : List Bool) :
    execute pairLoadTick ((n+2)*ps.length)
      ⟨.choose,⟨past,List.replicate ps.length true++rest⟩,
        ⟨lx,pairedPrefixX n ps++rx⟩,⟨ly,pairedPrefixY n ps++ry⟩,px,py,[],[]⟩ =
      (⟨.choose,⟨List.replicate ps.length true++past,rest⟩,
        ⟨(pairedPrefixX n ps).reverse++lx,rx⟩,⟨(pairedPrefixY n ps).reverse++ly,ry⟩,px,py,[],[]⟩,[]) := by
  induction ps generalizing past lx ly with
  | nil => rfl
  | cons p tail ih =>
    let x := canonicalBits n p.1
    let y := canonicalBits n p.2
    have X : pairedPrefixX n (p::tail) = packet x++pairedPrefixX n tail := by
      simp only [pairedPrefixX,packNat,List.map_cons,List.flatMap_cons,x]
    have Y : pairedPrefixY n (p::tail) = packet y++pairedPrefixY n tail := by
      simp only [pairedPrefixY,packNat,List.map_cons,List.flatMap_cons,y]
    have xl : x.length = n := canonicalBits_length _ _
    have yl : y.length = n := canonicalBits_length _ _
    have W := walkPacket false x y (xl.trans yl.symm)
      ⟨true::past,List.replicate tail.length true++rest⟩ lx ly
      (pairedPrefixX n tail++rx) (pairedPrefixY n tail++ry) px py [] []
    rw [xl] at W
    rw [List.length_cons,show (n+2)*(tail.length+1) = ((n+1)+1)+(n+2)*tail.length by
      rw [Nat.mul_succ]; omega,execute_add,execute.eq_2,X,Y]
    simp only [List.replicate_succ,List.cons_append,List.append_assoc,pairLoadTick,WordHead.advance]
    rw [W]
    have H := ih ((packet x).reverse++lx) ((packet y).reverse++ly) (true::past)
    let t : PairLoader := ⟨.choose,⟨true::past,List.replicate tail.length true++rest⟩,
        ⟨(packet x).reverse++lx,pairedPrefixX n tail++rx⟩,
        ⟨(packet y).reverse++ly,pairedPrefixY n tail++ry⟩,px,py,[],[]⟩
    change (let z := execute pairLoadTick ((n+2)*tail.length) t; (z.1,z.2)) = _
    change execute pairLoadTick ((n+2)*tail.length) t = _ at H
    rw [H]
    have key : List.replicate tail.length true ++ true::past =
        true::(List.replicate tail.length true++past) := by
      calc
        _ = (List.replicate tail.length true++[true])++past := by rw [List.append_assoc]; rfl
        _ = List.replicate (tail.length+1) true++past := by rw [List.replicate_succ']
        _ = _ := rfl
    simp [List.reverse_append,List.append_assoc,key]

def pairLoadAt (n : Nat) (ps : List (Nat × Nat)) (x y : Nat)
    (sx sy : List Nat) (selectorPast tail px py : List Bool)
    (lx ly : List PackedCell) : PairLoader :=
  ⟨.choose,⟨selectorPast,List.replicate ps.length true++false::tail⟩,
    ⟨lx,pairedPrefixX n ps++packet (canonicalBits n x)++packNat n sx⟩,
    ⟨ly,pairedPrefixY n ps++packet (canonicalBits n y)++packNat n sy⟩,px,py,[],[]⟩

theorem pairLoadRun (n : Nat) (ps : List (Nat × Nat)) (x y : Nat) (sx sy : List Nat)
    (selectorPast tail px py : List Bool) (lx ly : List PackedCell) :
    execute pairLoadTick ((n+2)*ps.length+(n+2))
      (pairLoadAt n ps x y sx sy selectorPast tail px py lx ly) =
    (⟨.ready,⟨false::(List.replicate ps.length true++selectorPast),tail⟩,
      ⟨(packet (canonicalBits n x)).reverse++(pairedPrefixX n ps).reverse++lx,packNat n sx⟩,
      ⟨(packet (canonicalBits n y)).reverse++(pairedPrefixY n ps).reverse++ly,packNat n sy⟩,
      (canonicalBits n x).reverse++px,(canonicalBits n y).reverse++py,
      List.replicate n (.done (zeroCell false))++[.start],[.stop]⟩,[]) := by
  let xx := canonicalBits n x
  let yy := canonicalBits n y
  have xl : xx.length = n := canonicalBits_length _ _
  have yl : yy.length = n := canonicalBits_length _ _
  have S := skipPackets n ps (false::tail) lx ly (packet xx++packNat n sx)
     (packet yy++packNat n sy) selectorPast px py
  have W := walkPacket true xx yy (xl.trans yl.symm)
    ⟨false::(List.replicate ps.length true++selectorPast),tail⟩
    ((pairedPrefixX n ps).reverse++lx) ((pairedPrefixY n ps).reverse++ly) (packNat n sx) (packNat n sy)
    px py [.start] []
  rw [xl] at W
  rw [execute_add,show pairLoadAt n ps x y sx sy selectorPast tail px py lx ly =
    ⟨.choose,⟨selectorPast,List.replicate ps.length true++false::tail⟩,
     ⟨lx,pairedPrefixX n ps++(packet xx++packNat n sx)⟩,
     ⟨ly,pairedPrefixY n ps++(packet yy++packNat n sy)⟩,px,py,[],[]⟩ by
       simp only [pairLoadAt,xx,yy,List.append_assoc],S]
  change execute pairLoadTick (n+2) ⟨.choose,
    ⟨List.replicate ps.length true++selectorPast,false::tail⟩,
    ⟨(pairedPrefixX n ps).reverse++lx,packet xx++packNat n sx⟩,
    ⟨(pairedPrefixY n ps).reverse++ly,packet yy++packNat n sy⟩,px,py,[],[]⟩ = _
  rw [execute.eq_2]
  simp only [pairLoadTick,WordHead.advance,List.nil_append]
  rw [W]
  simp only [ite_true,List.append_assoc]
  rfl


def pairRemount (s : PairLoader) : DoubleRoute :=
  ⟨.start,s.rulerLeft,s.rulerHere,⟨s.xPast,[]⟩,⟨s.yPast,[]⟩⟩

theorem pairRemountRun (n : Nat) (bs cs px py : List Bool)
    (hb : bs.length = n) (hc : cs.length = n) :
    execute doubleRouteTick (n+2) ⟨.start,List.replicate n (.done (zeroCell false))++[.start],
        [.stop],⟨bs.reverse++px,[]⟩,⟨cs.reverse++py,[]⟩⟩ =
      (⟨.ready,[.start],[],⟨px,bs⟩,⟨py,cs⟩⟩,[]) := by
  let m := List.replicate n (zeroCell false)
  let d : DoubleRoute := ⟨.start,List.replicate n (.done (zeroCell false))++[.start],
      [.stop],⟨bs.reverse++px,[]⟩,⟨cs.reverse++py,[]⟩⟩
  have E : routeGhost d = handoffStart m
      ⟨bs.reverse++px,[]⟩ ⟨cs.reverse++py,[]⟩ ⟨cs.reverse++py,[]⟩ := by
    simp [routeGhost,d,handoffStart,m]
  have F := handoffRun m bs cs cs px py py (by simpa [m] using hb)
    (by simpa [m] using hc) (by simpa [m] using hc)
  rw [show m.length = n by simp [m]] at F
  have G := doubleRouteRun_commutes (n+2) d
  rw [E,F] at G
  exact (congrArg (fun z : Handoff × List Bool =>
    ((⟨z.1.mode,z.1.left,z.1.here,z.1.acc,z.1.modWord⟩ : DoubleRoute),z.2)) G).symm

/-- Fixed modulus, zero append, arithmetic append, and return rails.
The two selected staging rails and the loader scratch are reused. -/
structure PackedPorts where
  modulus : WordHead
  zeroPast : List Bool
  arithmeticPast : List Bool
  resultPast : List Bool

structure PackedFrame where
  selector : WordHead
  streamX : PackedHead
  streamY : PackedHead

def packedFrame (s : PairLoader) : PackedFrame := ⟨s.selector,s.streamX,s.streamY⟩

inductive DenseScalarState where
  | loading (s : PairLoader) (p : PackedPorts)
  | rewind (s : DoubleRoute) (inactive : PackedFrame) (p : PackedPorts)
  | clear (s : DoubleRoute) (inactive : PackedFrame) (p : PackedPorts)
  | scalar (s : ScalarIOState) (inactive : PackedFrame)
  | bad

def startStagedScalar (s : DoubleRoute) (p : PackedPorts) : ScalarIOState :=
  .mount ⟨.boot,p.modulus,p.zeroPast,[],[]⟩
    ⟨s.power,s.modulus,p.arithmeticPast,p.resultPast⟩

/-- Zero-width synchronization is not a host operation. The rewind-ready
tick steps left onto the last scratch start; clear overwrites this cell
with blank and launches the scalar on that same work head. -/
def denseScalarTick : DenseScalarState → DenseScalarState × List Bool
  | .loading s p =>
    if s.mode = .ready then (.rewind (pairRemount s) (packedFrame s) p,[]) else
      let r := pairLoadTick s
      (.loading r.1 p,r.2)
  | .rewind s f p =>
    if s.mode = .ready then
      match s.left with
      | c::cs => (.clear {s with left := cs,here := c::s.here} f p,[])
      | [] => (.bad,[])
    else
      let r := doubleRouteTick s
      (.rewind r.1 f p,r.2)
  | .clear s f p =>
    match s.here with
    | .start::_ => (.scalar (startStagedScalar s p) f,[])
    | _ => (.bad,[])
  | .scalar s f =>
    let r := scalarIOTick s
    (.scalar r.1 f,r.2)
  | .bad => (.bad,[])

theorem scalarFrameRun (k : Nat) (s : ScalarIOState) (f : PackedFrame) :
    execute denseScalarTick k (.scalar s f) =
      let r := execute scalarIOTick k s
      (.scalar r.1 f,r.2) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [denseScalarTick,ih]

private theorem untilSwitch {X S : Type} (f : X → X × List Bool)
    (tickS : S → S × List Bool) (start finish : X → S) (done : X → Bool)
    (idle : ∀ x, done x = true → f x = (x,[]))
    (active : ∀ x, done x = false → tickS (start x) = (start (f x).1,(f x).2))
    (finishStep : ∀ x, done x = true → tickS (start x) = (finish x,[]))
    (n : Nat) (x : X) (h : done (execute f n x).1 = true) :
    ∃ k ≤ n+1, execute tickS k (start x) = (finish (execute f n x).1,(execute f n x).2) := by
  induction n generalizing x with
  | zero =>
    exact ⟨1,Nat.le_refl _,by simp [execute,finishStep x h]⟩
  | succ n ih =>
    cases E : done x with
    | true =>
      have F (j : Nat) : execute f j x = (x,[]) := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [execute.eq_2,idle x E,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [F (n+1)]
      simp only [execute.eq_2,finishStep x E,execute.eq_1,List.nil_append]
    | false =>
      have P : done (execute f n (f x).1).1 = true := by
        rw [execute.eq_2] at h
        exact h
      obtain ⟨k,leK,K⟩ := ih (f x).1 P
      exact ⟨k+1,by omega,by simp only [execute.eq_2,active x E,K]⟩



private theorem pairIdle (s : PairLoader) (h : decide (s.mode = PairMode.ready) = true) :
    pairLoadTick s = (s,[]) := by simp [pairLoadTick,of_decide_eq_true h]

private theorem routeIdle (s : DoubleRoute) (h : decide (s.mode = HandoffMode.ready) = true) :
    doubleRouteTick s = (s,[]) := by simp [doubleRouteTick,of_decide_eq_true h]

def packedScalarInput (n p : Nat) (ps : List (Nat × Nat)) (x y : Nat) (sx sy : List Nat)
    (selectorPast tail px py z pre out pm : List Bool) (lx ly : List PackedCell) : DenseScalarState :=
  .loading (pairLoadAt n ps x y sx sy selectorPast tail px py lx ly)
    ⟨⟨pm,(encode n 0 x p).map Digit.p⟩,z,pre,out⟩

private theorem canonicalPower (n x p : Nat) :
    canonicalBits n x = (encode n 0 x p).map Digit.y := by
  unfold canonicalBits
  rw [← encoded_left n x x p,diagonalEncode]
  induction n generalizing x p with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (low x)) (ih (x/2) (p/2))

theorem packedScalarRun (n p : Nat) (ps : List (Nat × Nat)) (x y : Nat) (sx sy : List Nat)
    (selectorPast tail px py z pre out pm : List Bool) (lx ly : List PackedCell)
    (hp : p < 2^n) (hx : x < p) (hy : y < p) :
    ∃ (k : Nat) (r : CycleFrame) (bits written : List Bool),
      k ≤ (n+2)*ps.length+(12*n+20)*n+5*n+16 ∧
      execute denseScalarTick k
        (packedScalarInput n p ps x y sx sy selectorPast tail px py z pre out pm lx ly) =
        (.scalar (.finished r (bits.reverse++out))
          ⟨⟨false::(List.replicate ps.length true++selectorPast),tail⟩,
            ⟨(packet (canonicalBits n x)).reverse++(pairedPrefixX n ps).reverse++lx,packNat n sx⟩,
            ⟨(packet (canonicalBits n y)).reverse++(pairedPrefixY n ps).reverse++ly,packNat n sy⟩⟩,written) ∧
      bits.length = n ∧ represented id bits = residueFold p (canonicalBits n y) 0 x := by
  let input := pairLoadAt n ps x y sx sy selectorPast tail px py lx ly
  let xx := canonicalBits n x
  let yy := canonicalBits n y
  let ports : PackedPorts := ⟨⟨pm,(encode n 0 x p).map Digit.p⟩,z,pre,out⟩
  let fr : PackedFrame := ⟨⟨false::(List.replicate ps.length true++selectorPast),tail⟩,
    ⟨(packet xx).reverse++(pairedPrefixX n ps).reverse++lx,packNat n sx⟩,
    ⟨(packet yy).reverse++(pairedPrefixY n ps).reverse++ly,packNat n sy⟩⟩
  let ldr : PairLoader := ⟨.ready,fr.selector,fr.streamX,fr.streamY,xx.reverse++px,
    yy.reverse++py,List.replicate n (.done (zeroCell false))++[.start],[.stop]⟩
  let rr : DoubleRoute := ⟨.ready,[.start],[],⟨px,xx⟩,⟨py,yy⟩⟩
  have L : execute pairLoadTick ((n+2)*ps.length+(n+2)) input = (ldr,[]) :=
    pairLoadRun n ps x y sx sy selectorPast tail px py lx ly
  have R : execute doubleRouteTick (n+2) (pairRemount ldr) = (rr,[]) :=
    pairRemountRun n xx yy px py (canonicalBits_length _ _) (canonicalBits_length _ _)
  have Ldone : decide ((execute pairLoadTick ((n+2)*ps.length+(n+2)) input).1.mode = PairMode.ready) = true := by
    rw [L]; rfl
  obtain ⟨i,hi,E₁⟩ := untilSwitch pairLoadTick denseScalarTick
    (fun s => .loading s ports) (fun s => .rewind (pairRemount s) (packedFrame s) ports)
    (fun s => decide (s.mode = .ready)) pairIdle (by intro s h; simp [denseScalarTick,of_decide_eq_false h])
    (by intro s h; simp [denseScalarTick,of_decide_eq_true h]) _ input Ldone
  rw [L] at E₁
  have Rdone : decide ((execute doubleRouteTick (n+2) (pairRemount ldr)).1.mode = HandoffMode.ready) = true := by
    rw [R]; rfl
  obtain ⟨j,hj,E₂⟩ := untilSwitch doubleRouteTick denseScalarTick
    (fun s => .rewind s fr ports)
    (fun s => match s.left with
      | c::cs => .clear {s with left := cs,here := c::s.here} fr ports
      | [] => .bad)
    (fun s => decide (s.mode = .ready)) routeIdle (by intro s h; simp [denseScalarTick,of_decide_eq_false h])
    (by intro s h; simp only [denseScalarTick,of_decide_eq_true h,ite_true]; cases s.left <;> rfl)
    _ (pairRemount ldr) Rdone
  rw [R] at E₂
  let rr' := {rr with left := [],here := [.start]}
  change execute denseScalarTick j (.rewind (pairRemount ldr) fr ports) = (.clear rr' fr ports,[]) at E₂
  have X : xx = (encode n 0 x p).map Digit.y := canonicalPower n x p
  have J : startStagedScalar rr' ports = scalarIOInput n x y p z px pre pm py out := by
    -- Here the staged Y head's past is the multiplier history.
    simp only [startStagedScalar,rr',rr,ports,scalarIOInput,zeroInput,X,yy]
  have EC : execute denseScalarTick 1 (.clear rr' fr ports) =
      (.scalar (scalarIOInput n x y p z px pre pm py out) fr,[]) := by
    change (DenseScalarState.scalar (startStagedScalar rr' ports) fr,[]) = _
    rw [J]
  obtain ⟨k,hk,v,E,Lw,V⟩ := scalarIORun n x y p z px pre pm py out hp hx hy
  have T := scalarFrameRun k (scalarIOInput n x y p z px pre pm py out) fr
  rw [E] at T
  have B : packedFrame ldr = fr := rfl
  rw [B] at E₁
  let rrFinal := runFramed n yy.length (cycleFrameAt .abc n 0 x p z px pre pm py yy)
  let h := (selectRoles rrFinal.roles rrFinal.tapes).t0
  refine ⟨i+(j+(1+k)),issueAcc rrFinal ⟨h.rest.reverse++h.past,[]⟩,h.rest,v,by omega,?_,Lw,V⟩
  change execute denseScalarTick (i+(j+(1+k))) (.loading input ports) = _
  simp only [execute_add,E₁,E₂,EC,T,List.nil_append]
  rfl


set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example :
    (match (execute denseScalarTick 118
      (packedScalarInput 2 2 [(1,1)] 0 1 [1] [0] [] [true] [true] [false] [] [] [true] [] [] [])).1 with
    | .scalar (.finished _ out) f => decide (out = [false,false,true] ∧
        f.selector.past = [false,true] ∧ f.selector.rest = [true] ∧
        f.streamX.rest = packNat 2 [1] ∧ f.streamY.rest = packNat 2 [0])
    | _ => false) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example :
    (match (execute denseScalarTick 204
      (packedScalarInput 3 7 [(0,2)] 6 4 [1,0] [0] [false] [] [false] [] [] [] [true] [] [] [])).1 with
    | .scalar (.finished _ out) f => decide (out = [false,true,true,true] ∧
        f.selector.past = [false,true,false] ∧ f.streamX.rest = packNat 3 [1,0] ∧
        f.streamY.rest = packNat 3 [0])
    | _ => false) = true := by decide

-- Misaligned separators do not silently select a coefficient.
example :
    let a : PairLoader := ⟨.choose,⟨[],[false]⟩,⟨[],packet [true,false]⟩,
      ⟨[],packet [true]⟩,[],[],[],[]⟩
    (execute pairLoadTick 3 a).1.mode = .bad := by decide

end PrimeFieldTapeLedger.ReducedAddTape
