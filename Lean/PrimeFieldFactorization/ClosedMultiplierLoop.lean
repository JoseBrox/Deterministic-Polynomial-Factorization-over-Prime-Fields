import PrimeFieldFactorization.ThreeTapeRecurrence
namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Finite controller variants for the same six physical heads. The three
data-head identities are retained by the finite role selector. Inactive
heads are framed verbatim. -/
inductive MultiplierState where
  | boundary (s : CycleFrame)
  | accumulate (q : TapeRoles) (s : BitBlock)
  | accBack (q : TapeRoles) (s : Handoff) (oldAcc bit : WordHead)
  | double (q : TapeRoles) (s : DoubleMount) (acc bit : WordHead)
  | powerBack (q : TapeRoles) (s : DoubleRoute) (oldPower acc bit : WordHead)
  | halted (s : CycleFrame)

def doubleDone (s : DoubleMount) : Bool :=
  match s.phase,s.work.mode with
  | .add,.halt => true
  | _,_ => false

def commitCycle (q : TapeRoles) (s : DoubleRoute) (oldPower acc bit : WordHead) : CycleFrame :=
  ⟨q.next,issuePhysical q ⟨s.power,oldPower,acc⟩,s.modulus,bit,s.left,s.here⟩

/-- No runtime width or fuel. Five role/phase changes per successful cycle
are ordinary stationary local transitions, as is the terminal blank check. -/
def multiplierTick : MultiplierState → MultiplierState × List Bool
  | .boundary s =>
    match s.multiplier.rest with
    | [] => (.halted s,[])
    | _::_ => (.accumulate s.roles (framedBitView s),[])
  | .accumulate q s =>
    if bitDone s then (.accBack q (handoffFrom s) s.adder.x s.reader,[]) else
      let r := bitTick s
      (.accumulate q r.1,r.2)
  | .accBack q s oldAcc bit =>
    if s.mode = .ready then (.double q (handoffDouble s oldAcc) s.acc bit,[]) else
      let r := handoffTick s
      (.accBack q r.1 oldAcc bit,r.2)
  | .double q s acc bit =>
    if doubleDone s then (.powerBack q (routeDouble s) s.source acc bit,[]) else
      let r := doubleTick s
      (.double q r.1 acc bit,r.2)
  | .powerBack q s oldPower acc bit =>
    if s.mode = .ready then (.boundary (commitCycle q s oldPower acc bit),[]) else
      let r := doubleRouteTick s
      (.powerBack q r.1 oldPower acc bit,r.2)
  | .halted s => (.halted s,[])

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

private theorem bitIdle (s : BitBlock) (h : bitDone s = true) : bitTick s = (s,[]) := by
  rcases s with ⟨l,r,⟨ph,x,y,p,⟨m,wl,wr,o⟩⟩⟩
  cases l <;> cases ph <;> cases m <;> simp_all [bitDone,bitTick,gatedTick,mountedTick,tick]

private theorem doubleIdle (s : DoubleMount) (h : doubleDone s = true) :
    doubleTick s = (s,[]) := by
  rcases s with ⟨ph,x,p,⟨m,l,r,o⟩⟩
  cases ph <;> cases m <;> simp_all [doubleDone,doubleTick,tick]

private theorem backIdle (s : Handoff) (h : decide (s.mode = HandoffMode.ready) = true) :
    handoffTick s = (s,[]) := by
  have E := of_decide_eq_true h
  simp [handoffTick,E]

private theorem powerIdle (s : DoubleRoute) (h : decide (s.mode = HandoffMode.ready) = true) :
    doubleRouteTick s = (s,[]) := by
  have E := of_decide_eq_true h
  simp [doubleRouteTick,E]

private theorem fixedY (n a c x p : Nat) :
    (encode n a x p).map Digit.y = (encode n c x p).map Digit.y := by
  induction n generalizing a c x p with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (low x)) (ih (a/2) (c/2) (x/2) (p/2))

private theorem fixedP (n a c x y p : Nat) :
    (encode n a x p).map Digit.p = (encode n c y p).map Digit.p := by
  induction n generalizing a c x y p with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (low p)) (ih (a/2) (c/2) (x/2) (y/2) (p/2))


theorem stagedCompletion (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen : List Bool) (b : Bool) (tail : List Bool) :
    let (a,ar,d,dr) := framedCycleStages n (cycleFrameAt q n a x p pa py po pm seen (b::tail))
    bitDone a.1 = true ∧ ar.1.mode = .ready ∧ doubleDone d.1 = true ∧ dr.1.mode = .ready := by
  let ds := encode n a x p
  let da := encode n a (bitN b*x) p
  let dd := encode n x x p
  let sa := scanColumns da false false
  let sd := scanColumns dd false false
  let ua := chooseDiff sa.carry sa.borrow
  let ud := chooseDiff sd.carry sd.borrow
  let ar := sa.cells.map (selected ua)
  let dr := sd.cells.map (selected ud)
  let ap := (ds.map Digit.x).reverse++pa
  let yp := (ds.map Digit.y).reverse++py
  have dn : ds.length = n := encode_length _ _ _ _
  have ddn : dd.length = n := encode_length _ _ _ _
  have sl : sa.cells.length = n :=
    (scanColumns_length da false false).trans (encode_length _ _ _ _)
  have tl : sd.cells.length = n := (scanColumns_length dd false false).trans ddn
  have wa : execute bitTick (5*n+6) (framedBitView (cycleFrameAt q n a x p pa py po pm seen (b::tail))) =
      (⟨some b,⟨b::seen,tail⟩,⟨.add,⟨ap,[]⟩,⟨yp,[]⟩,
        ⟨(ds.map Digit.p).reverse++pm,[]⟩,finalState sa.cells ua [] po⟩⟩,ar) := by
    rw [show 5*n+6 = (5*n+5)+1 from by omega,execute.eq_2]
    simp only [framedBitView,cycleFrameAt,select_issue,bitTick,WordHead.advance,List.nil_append]
    rw [latchedRun]
    change (let t := execute (gatedTick b) (5*n+5) (copyFrom ds pa py pm [.start] po);
      ((⟨some b,⟨b::seen,tail⟩,t.1⟩ : BitBlock),t.2)) = _
    rw [framedGatedTerminal]
  have A := handoffRun sa.cells ar (ds.map Digit.y) (ds.map Digit.p) po py pm
    (List.length_map _) ((List.length_map _).trans (dn.trans sl.symm))
    ((List.length_map _).trans (dn.trans sl.symm))
  rw [sl] at A
  let ha : Handoff := ⟨.ready,[.start],[],⟨po,ar⟩,⟨py,ds.map Digit.y⟩,⟨pm,ds.map Digit.p⟩⟩
  have ppOld : (ds.map Digit.p) = dd.map Digit.p := fixedP n a x x x p
  have yOld : (ds.map Digit.y) = dd.map Digit.y := fixedY n a x x p
  have wm : handoffDouble ha ⟨ap,[]⟩ = framedDouble n x p py pm ap := by
    simp only [handoffDouble,ha,framedDouble,ppOld,yOld]
    rfl
  have D := framedDoubleTerminal n x p py pm ap
  have Z := handoffRun sd.cells dr (dd.map Digit.p) (dd.map Digit.p) ap pm pm
    (List.length_map _) ((List.length_map _).trans (ddn.trans tl.symm))
    ((List.length_map _).trans (ddn.trans tl.symm))
  rw [tl] at Z
  let m : DoubleMount := ⟨.add,⟨(dd.map Digit.y).reverse++py,[]⟩,
    ⟨(dd.map Digit.p).reverse++pm,[]⟩,finalState sd.cells ud [] ap⟩
  have H := doubleRouteRun_commutes (n+2) (routeDouble m)
  have RR : routeGhost (routeDouble m) = handoffStart sd.cells
       ⟨dr.reverse++ap,[]⟩ ⟨(dd.map Digit.p).reverse++pm,[]⟩
       ⟨(dd.map Digit.p).reverse++pm,[]⟩ := rfl
  rw [RR,Z] at H
  have Z' : execute doubleRouteTick (n+2) (routeDouble m) =
      (⟨.ready,[.start],[],⟨ap,dr⟩,⟨pm,dd.map Digit.p⟩⟩,[]) :=
    (congrArg (fun r : Handoff × List Bool =>
      ((⟨r.1.mode,r.1.left,r.1.here,r.1.acc,r.1.modWord⟩ : DoubleRoute),r.2)) H).symm
  unfold framedCycleStages
  rw [wa]
  let hs := handoffStart sa.cells ⟨ar.reverse++po,[]⟩ ⟨(ds.map Digit.y).reverse++py,[]⟩
      ⟨(ds.map Digit.p).reverse++pm,[]⟩
  let good := fun (arun : Handoff) =>
    let d := execute doubleTick (5*n+5) (handoffDouble arun ⟨ap,[]⟩)
    let rr := execute doubleRouteTick (n+2) (routeDouble d.1)
    arun.mode = .ready ∧ doubleDone d.1 = true ∧ rr.1.mode = .ready
  change (true = true) ∧ good (execute handoffTick (n+2) hs).1
  rw [show execute handoffTick (n+2) hs = (ha,[]) from A]
  change (true = true) ∧ good ha
  unfold good
  rw [wm,D]
  change (true = true) ∧ ha.mode = .ready ∧ doubleDone m = true ∧
    (execute doubleRouteTick (n+2) (routeDouble m)).1.mode = .ready
  rw [Z']
  exact ⟨rfl,rfl,rfl,rfl⟩


/-- Closed simulation of one full framed cycle, including every (stationary)
controller transition. The bound is an upper bound, not an asserted exact
first-return time. -/
theorem closedCycle (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen : List Bool) (b : Bool) (tail : List Bool) :
    let s := cycleFrameAt q n a x p pa py po pm seen (b::tail)
    ∃ k ≤ 12*n+20, ∃ out, execute multiplierTick k (.boundary s) = (.boundary (nextCycle n s),out) := by
  let s := cycleFrameAt q n a x p pa py po pm seen (b::tail)
  let aa := execute bitTick (5*n+6) (framedBitView s)
  let ar := execute handoffTick (n+2) (handoffFrom aa.1)
  let d := execute doubleTick (5*n+5) (handoffDouble ar.1 aa.1.adder.x)
  let dr := execute doubleRouteTick (n+2) (routeDouble d.1)
  have ⟨ba,bar,bd,bdr⟩ : bitDone aa.1 = true ∧ ar.1.mode = .ready ∧
      doubleDone d.1 = true ∧ dr.1.mode = .ready :=
    stagedCompletion q n a x p pa py po pm seen b tail
  have E₀ : execute multiplierTick 1 (.boundary s) = (.accumulate q (framedBitView s),[]) := rfl
  obtain ⟨i,hi,E₁⟩ := untilSwitch bitTick multiplierTick (.accumulate q)
    (fun u => .accBack q (handoffFrom u) u.adder.x u.reader) bitDone bitIdle
    (by intro u h; simp [multiplierTick,h]) (by intro u h; simp [multiplierTick,h])
    (5*n+6) (framedBitView s) ba
  obtain ⟨j,hj,E₂⟩ := untilSwitch handoffTick multiplierTick
    (fun u => .accBack q u aa.1.adder.x aa.1.reader)
    (fun u => .double q (handoffDouble u aa.1.adder.x) u.acc aa.1.reader)
    (fun u => decide (u.mode = .ready)) backIdle
    (by intro u h; simp [multiplierTick,of_decide_eq_false h])
    (by intro u h; simp [multiplierTick,of_decide_eq_true h])
    (n+2) (handoffFrom aa.1) (by exact decide_eq_true bar)
  obtain ⟨k,hk,E₃⟩ := untilSwitch doubleTick multiplierTick
    (fun u => .double q u ar.1.acc aa.1.reader)
    (fun u => .powerBack q (routeDouble u) u.source ar.1.acc aa.1.reader)
    doubleDone doubleIdle
    (by intro u h; simp [multiplierTick,h]) (by intro u h; simp [multiplierTick,h])
    (5*n+5) (handoffDouble ar.1 aa.1.adder.x) bd
  obtain ⟨l,hl,E₄⟩ := untilSwitch doubleRouteTick multiplierTick
    (fun u => .powerBack q u d.1.source ar.1.acc aa.1.reader)
    (fun u => .boundary (commitCycle q u d.1.source ar.1.acc aa.1.reader))
    (fun u => decide (u.mode = .ready)) powerIdle
    (by intro u h; simp [multiplierTick,of_decide_eq_false h])
    (by intro u h; simp [multiplierTick,of_decide_eq_true h])
    (n+2) (routeDouble d.1) (by exact decide_eq_true bdr)
  change execute multiplierTick i (.accumulate q (framedBitView s)) =
    (.accBack q (handoffFrom aa.1) aa.1.adder.x aa.1.reader,aa.2) at E₁
  change execute multiplierTick j (.accBack q (handoffFrom aa.1) aa.1.adder.x aa.1.reader) =
    (.double q (handoffDouble ar.1 aa.1.adder.x) ar.1.acc aa.1.reader,ar.2) at E₂
  change execute multiplierTick k (.double q (handoffDouble ar.1 aa.1.adder.x) ar.1.acc aa.1.reader) =
    (.powerBack q (routeDouble d.1) d.1.source ar.1.acc aa.1.reader,d.2) at E₃
  change execute multiplierTick l (.powerBack q (routeDouble d.1) d.1.source ar.1.acc aa.1.reader) =
    (.boundary (nextCycle n s),dr.2) at E₄
  refine ⟨1+(i+(j+(k+l))),by omega,aa.2++(ar.2++(d.2++dr.2)),?_⟩
  change execute multiplierTick (1+(i+(j+(k+l)))) (.boundary s) =
    (.boundary (nextCycle n s),aa.2++(ar.2++(d.2++dr.2)))
  simp only [execute_add,E₀,E₁,E₂,E₃,E₄,List.nil_append]

/-- End-of-tape drives termination. Every iteration is one recurrent closed
run; bit-list length is proof data only. -/
theorem closedMultiplier (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen bits : List Bool) (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    let s := cycleFrameAt q n a x p pa py po pm seen bits
    ∃ k ≤ (12*n+20)*bits.length+1, ∃ out,
      execute multiplierTick k (.boundary s) = (.halted (runFramed n bits.length s),out) := by
  induction bits generalizing q a x pa py po seen with
  | nil => exact ⟨1,by simp,[],rfl⟩
  | cons b tail ih =>
    let s := cycleFrameAt q n a x p pa py po pm seen (b::tail)
    let d := (a+bitN b*x)%p
    let y := (x+x)%p
    have dd : d < p := Nat.mod_lt _ (by omega)
    have yy : y < p := Nat.mod_lt _ (by omega)
    let t := cycleFrameAt q.next n d y p po ((canonicalBits n a).reverse++pa)
      ((canonicalBits n x).reverse++py) pm (b::seen) tail
    have N : nextCycle n s = t := framedCycleNext q n a x p pa py po pm seen b tail hp ha hx
    obtain ⟨k,hk,z,E⟩ := closedCycle q n a x p pa py po pm seen b tail
    change execute multiplierTick k (.boundary s) = (.boundary (nextCycle n s),z) at E
    obtain ⟨l,hl,w,W⟩ := ih q.next d y po ((canonicalBits n a).reverse++pa)
      ((canonicalBits n x).reverse++py) (b::seen) dd yy
    change execute multiplierTick l (.boundary t) = (.halted (runFramed n tail.length t),w) at W
    have F : runFramed n (b::tail).length s = runFramed n tail.length t := by
      change runFramed n tail.length (nextCycle n s) = _
      rw [N]
    refine ⟨k+l,?_,z++w,?_⟩
    · simp only [List.length_cons,Nat.mul_succ]
      omega
    · change execute multiplierTick (k+l) (.boundary s) = (.halted (runFramed n (b::tail).length s),z++w)
      simp only [execute_add,E,N,W,F]

theorem closedMultiplierValue (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen bits : List Bool) (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    ∃ (k : Nat) (r : CycleFrame) (out : List Bool),
      k ≤ (12*n+20)*bits.length+1 ∧
      execute multiplierTick k (.boundary (cycleFrameAt q n a x p pa py po pm seen bits)) =
        (.halted r,out) ∧
      represented id (selectRoles r.roles r.tapes).t0.rest = residueFold p bits a x ∧
      r.multiplier.rest = [] ∧ r.multiplier.past = bits.reverse++seen ∧
      prefixFootprint r = pa.length+py.length+po.length+2*n*bits.length := by
  obtain ⟨k,hk,o,E⟩ := closedMultiplier q n a x p pa py po pm seen bits hp ha hx
  obtain ⟨V,Y,Z,_,_,F⟩ := runFramed_exact q n a x p pa py po pm seen bits hp ha hx
  exact ⟨k,_,o,hk,E,V,Z,Y,F⟩



theorem haltedStutter (r : CycleFrame) (k : Nat) :
    execute multiplierTick k (.halted r) = (.halted r,[]) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,multiplierTick,ih,List.nil_append]

/-- At the certified cap the result is still the exact same halted frame.
This is stutter padding, not a theorem asserting first halt equals the cap. -/
theorem closedMultiplierAtCap (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen bits : List Bool) (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    let s := cycleFrameAt q n a x p pa py po pm seen bits
    ∃ out, execute multiplierTick ((12*n+20)*bits.length+1) (.boundary s) =
      (.halted (runFramed n bits.length s),out) := by
  let s := cycleFrameAt q n a x p pa py po pm seen bits
  let top := (12*n+20)*bits.length+1
  obtain ⟨k,h,z,E⟩ := closedMultiplier q n a x p pa py po pm seen bits hp ha hx
  change execute multiplierTick k (.boundary s) = (.halted (runFramed n bits.length s),z) at E
  refine ⟨z,?_⟩
  change execute multiplierTick top (.boundary s) = _
  rw [show top = k+(top-k) by unfold top; omega]
  simp only [execute_add,E,haltedStutter,List.append_nil]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example :
    let s := cycleFrameAt .abc 3 3 6 7 [true] [false,true] [false,true] [false] [true] [true,true]
    (match (execute multiplierTick 113 (.boundary s)).1 with
    | .halted r => decide (r.tapes.t0.past = [true,false,true,false,true,true,true] ∧
        r.tapes.t0.rest = [] ∧ r.tapes.t1.past = [true,true,false,false,true] ∧
        r.tapes.t1.rest = [false,false,false] ∧ r.tapes.t2.rest = [true,true,false] ∧
        r.multiplier.past = [true,true,true] ∧ r.multiplier.rest = [] ∧ prefixFootprint r = 17)
    | _ => false) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example :
    let s := cycleFrameAt .bca 2 0 1 2 [true] [false] [true,false] [true] [] [true,true]
    (match (execute multiplierTick 89 (.boundary s)).1 with
    | .halted r => decide ((selectRoles r.roles r.tapes).t0.rest = [true,false] ∧
        (selectRoles r.roles r.tapes).t1.rest = [false,false] ∧
        r.multiplier.past = [true,true] ∧ r.multiplier.rest = [] ∧ prefixFootprint r = 12)
    | _ => false) = true := by decide

end PrimeFieldTapeLedger.ReducedAddTape
