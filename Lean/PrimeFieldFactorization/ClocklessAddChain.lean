import PrimeFieldFactorization.ClosedAddChain
namespace PrimeFieldTapeLedger.ReducedAddTape
/-- Fixed physical ports. midRight is the right side of the first output
tape; its left side is first.work.outPast. The second input X has no
separate tape: the second kernel uses that very intermediate head. -/
structure LocalChain where
  tag : ChainTag
  first : Mounted
  midRight : List Bool
  routing : RemountMode
  secondMode : LoadMode
  secondY : WordHead
  secondP : WordHead
  secondWork : Heads

def LocalChain.routeView (s : LocalChain) : Remount :=
  ⟨s.routing,s.first.work.left,s.first.work.here,⟨s.first.work.outPast,s.midRight⟩⟩

def LocalChain.routePut (s : LocalChain) (r : Remount) : LocalChain :=
  let w := {s.first.work with left := r.rulerLeft, here := r.rulerHere, outPast := r.source.past}
  let f := {s.first with work := w}
  {s with routing := r.mode, midRight := r.source.rest, first := f}

def LocalChain.secondView (s : LocalChain) : Mounted :=
  ⟨s.secondMode,⟨s.first.work.outPast,s.midRight⟩,s.secondY,s.secondP,s.secondWork⟩

def LocalChain.secondPut (s : LocalChain) (m : Mounted) : LocalChain :=
  let w := {s.first.work with outPast := m.x.past}
  let f := {s.first with work := w}
  {s with secondMode := m.phase, secondY := m.y, secondP := m.p, secondWork := m.work,
          midRight := m.x.rest, first := f}


def addDone (m : Mounted) : Bool :=
  match m.phase,m.work.mode with
  | .add,.halt => true
  | _,_ => false

def routeDone (r : Remount) : Bool :=
  match r.mode with | .ready => true | _ => false

/-- All decisions are on finite control tags or symbols at the inherited
fixed heads. No separate clock tape or runtime access to a length. -/
def localTick (s : LocalChain) : LocalChain × List Bool :=
  match s.tag with
  | .first =>
    if addDone s.first then ({s with tag := .route},[]) else
      let a := mountedTick s.first
      ({s with first := a.1},a.2)
  | .route =>
    if routeDone s.routeView then ({s with tag := .second},[]) else
      let a := remountTick s.routeView
      (s.routePut a.1,a.2)
  | .second =>
    if addDone s.secondView then ({s with tag := .halted},[]) else
      let a := mountedTick s.secondView
      (s.secondPut a.1,a.2)
  | .halted => (s,[])

theorem LocalChain.routeView_put (s : LocalChain) (r : Remount) : (s.routePut r).routeView = r := by
  cases r with
  | mk mode l h src => cases src; rfl

theorem LocalChain.routePut_put (s : LocalChain) (r v : Remount) :
    (s.routePut r).routePut v = s.routePut v := rfl

theorem LocalChain.secondView_put (s : LocalChain) (m : Mounted) : (s.secondPut m).secondView = m := by
  cases m with
  | mk phase x y p work => cases x; rfl

theorem LocalChain.secondPut_put (s : LocalChain) (u v : Mounted) :
    (s.secondPut u).secondPut v = s.secondPut v := rfl


theorem addDone_idle (m : Mounted) (h : addDone m = true) : mountedTick m = (m,[]) := by
  rcases m with ⟨q,x,y,p,w⟩
  rcases w with ⟨k,l,r,o⟩
  cases q <;> cases k <;> simp_all [addDone,mountedTick,tick]

theorem routeDone_idle (r : Remount) (h : routeDone r = true) : remountTick r = (r,[]) := by
  rcases r with ⟨q,l,s,w⟩
  cases q <;> simp_all [routeDone,remountTick]

private theorem idle_run {S : Type} (f : S → S × List Bool) (x : S)
    (h : f x = (x,[])) (n : Nat) : execute f n x = (x,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [execute.eq_2,h,ih]

private theorem before_cut {S : Type} (f : S → S × List Bool) (done : S → Bool)
    (idle : ∀ x, done x = true → f x = (x,[]))
    (x : S) (n i : Nat) (hi : i ≤ n)
    (h : done (execute f n x).1 = false) : done (execute f i x).1 = false := by
  cases E : done (execute f i x).1 with
  | false => rfl
  | true =>
    have I := idle_run f (execute f i x).1 (idle _ E) (n-i)
    rw [show n = i+(n-i) by omega,execute_add] at h
    change done (execute f (n-i) (execute f i x).1).1 = false at h
    rw [I] at h
    simp [E] at h

private theorem emitBefore (cs : List PairBit) (u : Bool) (l tail : List Cell) (out : List Bool) :
    (execute tick cs.length ⟨.emit u,l,cs.map .done ++ .stop :: tail,out⟩).1.mode = .emit u := by
  induction cs generalizing l out with
  | nil => rfl
  | cons d ds ih => simpa [execute.eq_2,tick] using ih (.done d::l) (selected u d::out)

private theorem addBefore (ds : List Digit) (xp yp pp out : List Bool) :
    addDone (execute mountedTick (5*ds.length+4) (copyFrom ds xp yp pp [.start] out)).1 = false := by
  let x : WordHead := ⟨(ds.map Digit.x).reverse ++ xp,[]⟩
  let y : WordHead := ⟨(ds.map Digit.y).reverse ++ yp,[]⟩
  let p : WordHead := ⟨(ds.map Digit.p).reverse ++ pp,[]⟩
  have H := copyRun ds xp yp pp [.start] out
  have next : mountedTick ⟨.copy,x,y,p,⟨.scan false false,ds.reverse.map .raw ++ [.start],[],out⟩⟩ =
      (loadingBack ds.reverse [.stop] x y p out,[]) := by cases ds.reverse <;> rfl
  have B := copyBackRun ds.reverse [.stop] x y p out
  simp only [List.length_reverse,List.reverse_reverse] at B
  have load : execute mountedTick (2*ds.length+2) (copyFrom ds xp yp pp [.start] out) =
      (⟨.add,x,y,p,initial ds [] out⟩,[]) := by
    rw [show 2*ds.length+2 = ds.length+((ds.length+1)+1) from by omega,execute_add,H]
    simp only [List.nil_append]
    change execute mountedTick ((ds.length+1)+1)
      ⟨.copy,x,y,p,⟨.scan false false,ds.reverse.map .raw ++ [.start],[],out⟩⟩ = _
    rw [execute.eq_2,next]
    change let b := execute mountedTick (ds.length+1) (loadingBack ds.reverse [.stop] x y p out); (b.1,b.2) = _
    rw [B]
    rfl
  let sc := scanColumns ds false false
  let u := chooseDiff sc.carry sc.borrow
  have len : sc.cells.length = ds.length := scanColumns_length ds false false
  have S := runScan ds false false [.start] [.stop] out
  have nxt : tick ⟨.scan sc.carry sc.borrow,sc.cells.reverse.map .done ++ [.start],[.stop],out⟩ =
      (rewindAt sc.cells.reverse u [.stop] out,[]) := by cases sc.cells.reverse <;> rfl
  have W := runRewind sc.cells.reverse u [.stop] out
  simp only [List.length_reverse,List.reverse_reverse,len] at W
  rw [show 5*ds.length+4 = (2*ds.length+2)+(ds.length+(1+((ds.length+1)+ds.length))) from by omega,
    execute_add,load]
  simp only [mountedAddRun]
  rw [execute_add,initial,S]
  change addDone ⟨.add,x,y,p,
    (execute tick (1+((ds.length+1)+ds.length))
      ⟨.scan sc.carry sc.borrow,sc.cells.reverse.map .done++[.start],[.stop],out⟩).1⟩ = false
  rw [show 1+((ds.length+1)+ds.length) = ((ds.length+1)+ds.length)+1 from by omega,
    execute.eq_2,nxt]
  change addDone ⟨.add,x,y,p,(execute tick ((ds.length+1)+ds.length)
    (rewindAt sc.cells.reverse u [.stop] out)).1⟩ = false
  rw [execute_add,W]
  change addDone ⟨.add,x,y,p,(execute tick ds.length
    ⟨.emit u,[.start],sc.cells.map .done ++ [.stop],out⟩).1⟩ = false
  rw [← len]
  have E := emitBefore sc.cells u [.start] [] out
  unfold addDone
  rw [E]

private theorem backBefore (cs : List PairBit) (bs : List Bool) (hl : cs.length = bs.length)
    (rt : List Cell) (pad : Bool) (pref st : List Bool) :
    (execute remountTick cs.length (routeFrame cs bs rt pad pref st)).1.mode = .backwards := by
  induction cs generalizing bs rt st with
  | nil => cases bs <;> simp_all [routeFrame,execute]
  | cons c ds ih =>
    cases bs with
    | nil => simp at hl
    | cons v vs =>
      have he : ds.length = vs.length := Nat.succ.inj hl
      have step : remountTick (routeFrame (c::ds) (v::vs) rt pad pref st) =
          (routeFrame ds vs (.done c::rt) pad pref (v::st),[]) := by
        cases ds <;> cases vs <;> simp_all [routeFrame,remountTick]
      rw [List.length_cons,execute.eq_2,step]
      exact ih vs he _ _

private theorem routeBefore (cs : List PairBit) (bits : List Bool) (pad : Bool) (pref : List Bool)
    (hl : cs.length = bits.length) :
    routeDone (execute remountTick (cs.length+1) (routeStart cs bits (pad::pref))).1 = false := by
  have H := backBefore cs.reverse bits.reverse (by simpa using hl) [.stop] pad pref []
  have step : remountTick (routeStart cs bits (pad::pref)) =
      (routeFrame cs.reverse bits.reverse [.stop] pad pref [],[]) := by
    unfold routeStart
    generalize h : cs.reverse = r
    generalize k : bits.reverse = s
    have e : r.length = s.length := by simpa [← h, ← k]
    cases r <;> cases s <;> simp_all [routeFrame,remountTick]
  rw [execute.eq_2,step,← List.length_reverse (as := cs)]
  unfold routeDone
  rw [show (execute remountTick cs.reverse.length
    (routeFrame cs.reverse bits.reverse [.stop] pad pref [])).1.mode = .backwards from H]

private theorem localFirst (n : Nat) (s : LocalChain) (ht : s.tag = .first)
    (h : ∀ i, i < n → addDone (execute mountedTick i s.first).1 = false) :
    execute localTick n s =
      let a := execute mountedTick n s.first
      ({s with first := a.1},a.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have E := h 0 (by omega)
    rw [execute.eq_2,execute.eq_2]
    simp only [localTick,ht]
    change addDone s.first = false at E
    simp only [E,Bool.false_eq_true,ite_false]
    let w := (mountedTick s.first).1
    let t := {s with first := w}
    have K (i : Nat) (hi : i < n) :
        addDone (execute mountedTick i t.first).1 = false := by
      have H := h (i+1) (by omega)
      rw [execute.eq_2] at H
      exact H
    have I := ih t ht K
    simp only [t,w,ht] at I
    rw [I]

private theorem localRoute (n : Nat) (s : LocalChain) (ht : s.tag = .route)
    (h : ∀ i, i < n → routeDone (execute remountTick i s.routeView).1 = false) :
    execute localTick n s =
      let a := execute remountTick n s.routeView
      (s.routePut a.1,a.2) := by
  induction n generalizing s with
  | zero => cases s; rfl
  | succ n ih =>
    have E := h 0 (by omega)
    rw [execute.eq_2,execute.eq_2]
    simp only [localTick,ht]
    change routeDone s.routeView = false at E
    simp only [E,Bool.false_eq_true,ite_false]
    let w := (remountTick s.routeView).1
    let t := s.routePut w
    have K (i : Nat) (hi : i < n) :
        routeDone (execute remountTick i t.routeView).1 = false := by
      have H := h (i+1) (by omega)
      rw [execute.eq_2] at H
      simpa only [t,LocalChain.routeView_put] using H
    have I := ih t ht K
    simp only [t,LocalChain.routeView_put,LocalChain.routePut_put] at I
    rw [I]

private theorem localSecond (n : Nat) (s : LocalChain) (ht : s.tag = .second)
    (h : ∀ i, i < n → addDone (execute mountedTick i s.secondView).1 = false) :
    execute localTick n s =
      let a := execute mountedTick n s.secondView
      (s.secondPut a.1,a.2) := by
  induction n generalizing s with
  | zero => cases s; rfl
  | succ n ih =>
    have E := h 0 (by omega)
    rw [execute.eq_2,execute.eq_2]
    simp only [localTick,ht]
    change addDone s.secondView = false at E
    simp only [E,Bool.false_eq_true,ite_false]
    let w := (mountedTick s.secondView).1
    let t := s.secondPut w
    have K (i : Nat) (hi : i < n) :
        addDone (execute mountedTick i t.secondView).1 = false := by
      have H := h (i+1) (by omega)
      rw [execute.eq_2] at H
      simpa only [t,LocalChain.secondView_put] using H
    have I := ih t ht K
    simp only [t,LocalChain.secondView_put,LocalChain.secondPut_put] at I
    rw [I]


def localInput (n x y z p : Nat) (pad : Bool) (pre post : List Bool) : LocalChain :=
  let f := mountedInitial n x y p (pad::pre)
  let g := mountedInitial n 0 z p post
  ⟨.first,f,[],.enter,g.phase,g.y,g.p,g.work⟩

def chainHalted (s : LocalChain) : Bool :=
  match s.tag with | .halted => true | _ => false

private theorem chainHalted_idle (s : LocalChain) (h : chainHalted s = true) :
    localTick s = (s,[]) := by
  cases ht : s.tag <;> simp_all [chainHalted,localTick]

theorem localMachine_exact (n x y z p : Nat) (pad : Bool) (pre post : List Bool)
    (hp : p < 2^n) (hx : x < p) (hy : y < p) (hz : z < p) :
    let out := execute localTick (11*n+15) (localInput n x y z p pad pre post)
    out.1.tag = .halted ∧
      (∀ k < 11*n+15, chainHalted (execute localTick k (localInput n x y z p pad pre post)).1 = false) ∧
      out.2.length = 2*n ∧
      represented id (out.2.take n) = (x+y)%p ∧
      represented id (out.2.drop n) = (((x+y)%p)+z)%p ∧
      out.1.first.work.outPast = (out.2.take n).reverse ++ (pad::pre) ∧
      out.1.secondWork.mode = .halt ∧
      out.1.secondWork.outPast = (out.2.drop n).reverse ++ post := by
  let s := localInput n x y z p pad pre post
  let i := 5*n+5
  let j := n+2
  let aa := execute mountedTick i s.first
  let s₁ := {s with first := aa.1}
  let rr := execute remountTick j s₁.routeView
  let s₂ := s₁.routePut rr.1
  let bb := execute mountedTick i s₂.secondView
  let s₃ := s₂.secondPut bb.1
  let d := encode n x y p
  let sc := scanColumns d false false
  let u := chooseDiff sc.carry sc.borrow
  let bits := sc.cells.map (selected u)
  have dn : d.length = n := encode_length _ _ _ _
  have sn : sc.cells.length = n := (scanColumns_length d false false).trans dn
  have bn : bits.length = n := (List.length_map _).trans sn
  have A : aa.1.phase = .add ∧ aa.1.work = finalState sc.cells u [] (pad::pre) ∧ aa.2 = bits := by
    have H := mountedLoadRun d (pad::pre)
    rw [dn] at H
    have K := runMachine d [] (pad::pre)
    rw [dn] at K
    have E : aa = execute mountedTick (5*n+5) (mountedInitial n x y p (pad::pre)) := rfl
    rw [E,show 5*n+5 = (2*n+2)+(3*n+3) from by omega,execute_add,mountedInitial,H]
    simp only [mountedAddRun,K,List.nil_append]
    exact ⟨True.intro,rfl,rfl⟩
  have RR : rr = (routeEnd sc.cells bits (pad::pre),[]) := by
    have H := routeRun sc.cells bits pad pre (sn.trans bn.symm)
    rw [sn] at H
    have E : s₁.routeView = routeStart sc.cells bits (pad::pre) := by
      change remountFrom aa.1 = _
      rw [remountFrom,A.2.1]
      rfl
    unfold rr j
    rw [E,H]
  let a := (x+y)%p
  have ha : a < p := Nat.mod_lt _ (by omega)
  have T := twoMounted_exact n x y z p hp hx hy hz pad pre post
  have T' : bb.1.x.past = aa.2.reverse ++ (pad::pre) ∧ bb.1.work.mode = .halt ∧
      bb.1.work.outPast = bb.2.reverse ++ post ∧ aa.2.length = n ∧ bb.2.length = n ∧
      represented id aa.2 = a ∧ represented id bb.2 = (a+z)%p := T.2.2
  have bitval : represented id bits = a := A.2.2 ▸ T'.2.2.2.2.2.1
  let dd := encode n a z p
  have dlen : dd.length = n := encode_length _ _ _ _
  have dval : represented id (dd.map Digit.x) = a := by
    rw [represented_map]
    exact (encode_read n a z p (Nat.lt_trans ha hp) (Nat.lt_trans hz hp) hp).1
  have deq : bits = dd.map Digit.x :=
    sameBits (bn.trans ((List.length_map _).trans dlen).symm) (bitval.trans dval.symm)
  have SV : s₂.secondView = copyFrom dd (pad::pre) [] [] [.start] post := by
    change {mountedInitial n 0 z p post with x := rr.1.source} = _
    rw [RR]
    have J := replaceLeft n a z p post bits deq
    change prefixX (pad::pre) {mountedInitial n 0 z p post with x := ⟨[],bits⟩} = _
    rw [J]
    rfl
  have F0 : addDone (execute mountedTick (i-1) s.first).1 = false := by
    change addDone (execute mountedTick (5*n+5-1) (copyFrom d [] [] [] [.start] (pad::pre))).1 = false
    rw [show 5*n+5-1 = 5*d.length+4 from by rw [dn]; omega]
    exact addBefore _ _ _ _ _
  have R0 : routeDone (execute remountTick (j-1) s₁.routeView).1 = false := by
    have E : s₁.routeView = routeStart sc.cells bits (pad::pre) := by
      change remountFrom aa.1 = _
      rw [remountFrom,A.2.1]
      rfl
    rw [E,show j-1 = sc.cells.length+1 by rw [sn]; unfold j; omega]
    exact routeBefore _ _ _ _ (sn.trans bn.symm)
  have B0 : addDone (execute mountedTick (i-1) s₂.secondView).1 = false := by
    rw [SV,show i-1 = 5*dd.length+4 by rw [dlen]; unfold i; omega]
    exact addBefore _ _ _ _ _
  have F₁ : execute localTick i s = (s₁,aa.2) :=
    localFirst i s rfl (fun k hk => before_cut mountedTick addDone addDone_idle _ _ _ (by omega) F0)
  have F₂ : execute localTick j {s₁ with tag := .route} =
      ({s₂ with tag := .route},rr.2) :=
    localRoute j {s₁ with tag := .route} rfl
      (fun k hk => before_cut remountTick routeDone routeDone_idle _ _ _ (by omega) R0)
  have F₃ : execute localTick i {s₂ with tag := .second} =
      ({s₃ with tag := .second},bb.2) :=
    localSecond i {s₂ with tag := .second} rfl
      (fun k hk => before_cut mountedTick addDone addDone_idle _ _ _ (by omega) B0)
  have G₁ : execute localTick 1 s₁ = ({s₁ with tag := .route},[]) := by
    have h : addDone aa.1 = true := by simp [addDone,A.1,A.2.1,finalState]
    simp [execute,localTick,s₁,s,localInput,h]
  have G₂ : execute localTick 1 {s₂ with tag := .route} = ({s₂ with tag := .second},[]) := by
    have h : routeDone ({s₂ with tag := .route} : LocalChain).routeView = true := by
      change routeDone (s₁.routePut rr.1).routeView = true
      rw [LocalChain.routeView_put,RR]
      rfl
    simp [execute,localTick,h]
  have G₃ : execute localTick 1 {s₃ with tag := .second} = ({s₃ with tag := .halted},[]) := by
    have phase : bb.1.phase = .add := by
      have H := mountedLoadRun dd post
      rw [dlen] at H
      have K := runMachine dd [] post
      rw [dlen] at K
      change (execute mountedTick i s₂.secondView).1.phase = .add
      rw [SV,show i = (2*n+2)+(3*n+3) from by unfold i; omega]
      change (execute mountedTick ((2*n+2)+(3*n+3))
        (prefixX (pad::pre) (copyFrom dd [] [] [] [.start] post))).1.phase = .add
      rw [prefixX_run,execute_add,H]
      simp only [mountedAddRun,K]
      rfl
    have h : addDone ({s₃ with tag := .second} : LocalChain).secondView = true := by
      change addDone (s₂.secondPut bb.1).secondView = true
      rw [LocalChain.secondView_put]
      simp [addDone,phase,T'.2.1]
    simp [execute,localTick,h]
  have Run : execute localTick (11*n+15) s = ({s₃ with tag := .halted},aa.2++bb.2) := by
    have nil : rr.2 = [] := by rw [RR]
    rw [show 11*n+15 = i+(1+(j+(1+(i+1)))) by unfold i j; omega]
    simp only [execute_add,F₁,F₂,F₃,G₁,G₂,G₃,nil,List.nil_append,List.append_nil]
  have Before : chainHalted (execute localTick (11*n+14) s).1 = false := by
    rw [show 11*n+14 = i+(1+(j+(1+i))) by unfold i j; omega]
    simp only [execute_add,F₁,F₂,F₃,G₁,G₂]
    rfl
  have Early (k : Nat) (hk : k < 11*n+15) :
      chainHalted (execute localTick k s).1 = false :=
    before_cut localTick chainHalted chainHalted_idle s _ k (by omega) Before
  change (execute localTick (11*n+15) s).1.tag = .halted ∧ _
  rw [Run]
  obtain ⟨keep,halt,append,l₁,l₂,v₁,v₂⟩ := T'
  change ChainTag.halted = .halted ∧ (∀ k < 11*n+15, chainHalted (execute localTick k s).1 = false) ∧ (aa.2++bb.2).length = 2*n ∧
    represented id ((aa.2++bb.2).take n) = _ ∧ represented id ((aa.2++bb.2).drop n) = _ ∧
    bb.1.x.past = ((aa.2++bb.2).take n).reverse ++ (pad::pre) ∧ bb.1.work.mode = .halt ∧
    bb.1.work.outPast = ((aa.2++bb.2).drop n).reverse ++ post
  have tk : (aa.2++bb.2).take n = aa.2 := by rw [← l₁,List.take_left]
  have dp : (aa.2++bb.2).drop n = bb.2 := by rw [← l₁,List.drop_left]
  rw [tk,dp]
  exact ⟨rfl,Early,by rw [List.length_append,l₂]; omega,v₁,v₂,keep,halt,append⟩

example :
    let r := execute localTick 37 (localInput 2 1 1 1 2 false [true] [false])
    r.2 = [false,false,true,false] ∧ r.1.first.work.outPast = [false,false,false,true] ∧
    r.1.secondWork.outPast = [false,true,false] := by decide


-- p=7 at width 3: exercise an overflowing first and second sum.
example :
    let r := execute localTick 48 (localInput 3 6 6 6 7 true [false,true] [true,false])
    r.2 = [true,false,true,false,false,true] ∧
    r.1.first.work.outPast = [true,false,true,true,false,true] ∧
    r.1.secondWork.outPast = [true,false,false,true,false] ∧
    chainHalted (execute localTick 47 (localInput 3 6 6 6 7 true [false,true] [true,false])).1 = false := by decide

end PrimeFieldTapeLedger.ReducedAddTape
