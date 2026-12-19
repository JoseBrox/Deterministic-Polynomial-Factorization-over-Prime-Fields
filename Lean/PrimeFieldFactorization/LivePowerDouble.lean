import PrimeFieldFactorization.MultiplierBitHandoff
namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Only one physical input power head. The power bit fans out inside the
finite-control work-cell write, not to another source tape. -/
structure DoubleMount where
  phase : LoadMode
  source : WordHead
  modulus : WordHead
  work : Heads

def doubleTick (s : DoubleMount) : DoubleMount × List Bool :=
  match s.phase with
  | .copy =>
    match s.source.rest,s.modulus.rest,s.work.here with
    | x::xs,p::ps,[] =>
      (⟨.copy,s.source.advance x xs,s.modulus.advance p ps,
        {s.work with left := .raw ⟨x,x,p⟩ :: s.work.left}⟩,[])
    | [],[],[] =>
      let w := leftOf {s.work with here := [.stop]} (.scan false false)
      ({s with phase := .back,work := w},[])
    | _,_,_ => ({s with phase := .bad},[])
  | .back =>
    match s.work.here with
    | .raw _ :: _ => ({s with work := leftOf s.work (.scan false false)},[])
    | .start :: tail =>
      ({s with phase := .add,work := ⟨.scan false false,.start :: s.work.left,tail,s.work.outPast⟩},[])
    | _ => ({s with phase := .bad},[])
  | .add =>
    let w := tick s.work
    ({s with work := w.1},w.2)
  | .bad => (s,[])

/-- Proof-only view. This is not used by any physical transition. -/
def doubleGhost (s : DoubleMount) : Mounted := ⟨s.phase,s.source,s.source,s.modulus,s.work⟩

theorem doubleTick_commutes (s : DoubleMount) :
    mountedTick (doubleGhost s) = (doubleGhost (doubleTick s).1,(doubleTick s).2) := by
  rcases s with ⟨ph,⟨sp,sr⟩,⟨mp,mr⟩,w⟩
  cases ph with
  | copy =>
    rcases w with ⟨wm,wl,wr,wo⟩
    cases sr <;> cases mr <;> cases wr <;> rfl
  | back =>
    cases h : w.here with
    | nil => simp [doubleGhost,doubleTick,mountedTick,h]
    | cons hd tl => cases hd <;> simp [doubleGhost,doubleTick,mountedTick,h]
  | add => rfl
  | bad => rfl

theorem doubleRun_commutes (n : Nat) (s : DoubleMount) :
    execute mountedTick n (doubleGhost s) =
      let r := execute doubleTick n s
      (doubleGhost r.1,r.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2,doubleTick_commutes]
    simp only [ih]

def handoffDouble (h : Handoff) (formerAccumulator : WordHead) : DoubleMount :=
  ⟨.copy,h.power,h.modWord,⟨.scan false false,h.left,h.here,formerAccumulator.past⟩⟩

theorem diagonalEncode (n x p : Nat) :
    (encode n x x p).map Digit.x = (encode n x x p).map Digit.y := by
  induction n generalizing x p with
  | zero => rfl
  | succ n ih => simp only [encode,List.map_cons,ih]

private theorem rawY (n a c x p : Nat) :
    (encode n a x p).map Digit.y = (encode n c x p).map Digit.y := by
  induction n generalizing a c x p with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (low x)) (ih (a/2) (c/2) (x/2) (p/2))

private theorem rawP (n a c x y p : Nat) :
    (encode n a x p).map Digit.p = (encode n c y p).map Digit.p := by
  induction n generalizing a c x y p with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (low p)) (ih (a/2) (c/2) (x/2) (y/2) (p/2))

private theorem wordExt {a b : WordHead} (h : a.past = b.past) (e : a.rest = b.rest) : a = b := by
  cases a; cases b; cases h; cases e; rfl

/-- Closed-layout certificate immediately after actual routedBitTick. The
dormant former accumulator is still at its existing appendable blank. -/
theorem liveDoubleLayout (n a x p : Nat) (pre seen : List Bool) (b : Bool) (tail : List Bool)
    (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    let r := execute routedBitTick (6*n+8) (.apply (bitInput n a x p pre seen (b::tail)))
    match r.1 with
    | .apply _ => False
    | .route h old bit =>
      old.rest = [] ∧ old.past = ((encode n a x p).map Digit.x).reverse ∧
      bit.past = b::seen ∧ bit.rest = tail ∧ h.acc.past = pre ∧
      represented id h.acc.rest = (a+bitN b*x)%p ∧ h.acc.rest.length = n ∧
      doubleGhost (handoffDouble h old) = mountedInitial n x x p old.past := by
  rw [routedBitRun]
  let r := execute bitTick (5*n+6) (bitInput n a x p pre seen (b::tail))
  let hd := (execute handoffTick (n+2) (handoffFrom r.1)).1
  change r.1.adder.x.rest = [] ∧ r.1.adder.x.past = ((encode n a x p).map Digit.x).reverse ∧
    r.1.reader.past = b::seen ∧ r.1.reader.rest = tail ∧ hd.acc.past = pre ∧
    represented id hd.acc.rest = (a+bitN b*x)%p ∧ hd.acc.rest.length = n ∧
    doubleGhost (handoffDouble hd r.1.adder.x) = mountedInitial n x x p r.1.adder.x.past
  have K := paid_bitHandoff n a x p pre seen b tail hp ha hx
  obtain ⟨_,_,_,L,R,AP,AR,YP,YR,MP,MR,BP,BR,AL,V⟩ := K
  let ds := encode n a x p
  have dn : ds.length = n := encode_length _ _ _ _
  have E : r.1.adder.x = ⟨(ds.map Digit.x).reverse,[]⟩ := by
    have H := gatedLoadRun b ds pre
    rw [dn] at H
    change (execute bitTick (5*n+6) (bitInput n a x p pre seen (b::tail))).1.adder.x = _
    rw [show 5*n+6 = (5*n+5)+1 from by omega,execute.eq_2]
    change (execute bitTick (5*n+5) ⟨some b,⟨b::seen,tail⟩,mountedInitial n a x p pre⟩).1.adder.x = _
    rw [latchedRun,show 5*n+5 = (2*n+2)+(3*n+3) from by omega,execute_add,mountedInitial,H]
    simp only [gatedAddRun]
  change hd.left = [.start] at L
  change hd.here = [] at R
  change hd.power.past = [] at YP
  change hd.power.rest = (ds.map Digit.y) at YR
  change hd.modWord.past = [] at MP
  change hd.modWord.rest = (ds.map Digit.p) at MR
  have WY : hd.power = ⟨[],(encode n x x p).map Digit.y⟩ := wordExt YP (YR.trans (rawY n a x x p))
  have WP : hd.modWord = ⟨[],(encode n x x p).map Digit.p⟩ := wordExt MP (MR.trans (rawP n a x x x p))
  refine ⟨congrArg WordHead.rest E,congrArg WordHead.past E,BP,BR,AP,V,by rw [AR,AL],?_⟩
  simp only [doubleGhost,handoffDouble,L,R,WY,WP,mountedInitial,copyFrom,diagonalEncode]

/-- Rotate to the former input accumulator's existing output port, perform
the double, then restore both doubled power and modulus as real readers.
The unchanged live accumulator and multiplier are outside this sweep. -/
structure DoubleRoute where
  mode : HandoffMode
  left : List Cell
  here : List Cell
  power : WordHead
  modulus : WordHead

def doubleRouteTick (s : DoubleRoute) : DoubleRoute × List Bool :=
  match s.mode,s.here with
  | .start,.stop::_ =>
      match s.left with
      | c::cs => ({s with mode := .sweep,left := cs,here := [c]},[])
      | [] => ({s with mode := .bad},[])
  | .sweep,.done _::_ =>
      match s.left,s.power.past,s.modulus.past with
      | c::cs,w::ws,p::ps =>
        (⟨.sweep,cs,[c],⟨ws,w::s.power.rest⟩,⟨ps,p::s.modulus.rest⟩⟩,[])
      | _,_,_ => ({s with mode := .bad},[])
  | .sweep,.start::_ => ({s with mode := .ready,left := .start::s.left,here := []},[])
  | .ready,_ | .bad,_ => (s,[])
  | _,_ => ({s with mode := .bad},[])

/-- Proof-only duplicated modulus view for the earlier sweep theorem. -/
def routeGhost (s : DoubleRoute) : Handoff :=
  ⟨s.mode,s.left,s.here,s.power,s.modulus,s.modulus⟩

theorem doubleRoute_commutes (s : DoubleRoute) :
    handoffTick (routeGhost s) = (routeGhost (doubleRouteTick s).1,(doubleRouteTick s).2) := by
  rcases s with ⟨q,l,r,⟨wp,wr⟩,⟨pp,pr⟩⟩
  cases q <;> cases r with
  | nil => rfl
  | cons c cs => cases c <;> cases l <;> cases wp <;> cases pp <;> rfl

theorem doubleRouteRun_commutes (n : Nat) (s : DoubleRoute) :
    execute handoffTick n (routeGhost s) =
      let r := execute doubleRouteTick n s
      (routeGhost r.1,r.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2,doubleRoute_commutes]
    simp only [ih]

def routeDouble (s : DoubleMount) : DoubleRoute :=
  ⟨.start,s.work.left,s.work.here,⟨s.work.outPast,[]⟩,s.modulus⟩

def readyDouble (r : RoutedBit) (n : Nat) : Option (DoubleMount × DoubleRoute × List Bool) :=
  match r with
  | .apply _ => none
  | .route h old _ =>
    let a := execute doubleTick (5*n+5) (handoffDouble h old)
    let o := execute doubleRouteTick (n+2) (routeDouble a.1)
    some (a.1,o.1,a.2++o.2)

/-- The controller-facing connector pays two local segments on the same
layout. It does not claim that the outer switch controller is compiled. -/
theorem paid_liveDouble (n a x p : Nat) (pre seen : List Bool) (b : Bool) (tail : List Bool)
    (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    let r := execute routedBitTick (6*n+8) (.apply (bitInput n a x p pre seen (b::tail)))
    match r.1 with
    | .apply _ => False
    | .route h old bit =>
      ∃ (s : DoubleMount) (o : DoubleRoute) (bs : List Bool),
        ChargedSegment doubleTick (handoffDouble h old) s bs (5*n+5) ∧
        ChargedSegment doubleRouteTick (routeDouble s) o [] (n+2) ∧
        readyDouble r.1 n = some (s,o,bs) ∧
        s.source.past = ((encode n a x p).map Digit.y).reverse ∧ s.source.rest = [] ∧
        o.mode = .ready ∧ o.left = [.start] ∧ o.here = [] ∧
        o.power.past = old.past ∧ o.power.rest = bs ∧
        o.modulus.past = [] ∧ o.modulus.rest = (encode n a x p).map Digit.p ∧
        bs.length = n ∧ represented id bs = (x+x)%p ∧
        h.acc.past = pre ∧ represented id h.acc.rest = (a+bitN b*x)%p ∧ bit.rest = tail := by
  have L := liveDoubleLayout n a x p pre seen b tail hp ha hx
  cases E : (execute routedBitTick (6*n+8) (.apply (bitInput n a x p pre seen (b::tail)))).1 with
  | apply _ => simp [E] at L
  | route h old bit =>
    simp only [E] at L ⊢
    obtain ⟨_,_,_,BR,AP,AV,_,G⟩ := L
    let d := handoffDouble h old
    let R := execute doubleTick (5*n+5) d
    let ds := encode n x x p
    let sc := scanColumns ds false false
    let u := chooseDiff sc.carry sc.borrow
    let bs := sc.cells.map (selected u)
    have dn : ds.length = n := encode_length _ _ _ _
    have sn : sc.cells.length = n := (scanColumns_length ds false false).trans dn
    have bn : bs.length = n := (List.length_map _).trans sn
    have H := mountedLoadRun ds old.past
    rw [dn] at H
    have T := runMachine ds [] old.past
    rw [dn] at T
    have C := doubleRun_commutes (5*n+5) d
    have I : execute mountedTick (5*n+5) (doubleGhost d) =
        (⟨.add,⟨(ds.map Digit.x).reverse,[]⟩,⟨(ds.map Digit.y).reverse,[]⟩,
          ⟨(ds.map Digit.p).reverse,[]⟩,finalState sc.cells u [] old.past⟩,bs) := by
      rw [show doubleGhost d = mountedInitial n x x p old.past from G,
        show 5*n+5 = (2*n+2)+(3*n+3) from by omega,execute_add,mountedInitial,H]
      simp only [mountedAddRun,T,List.nil_append]
      rfl
    rw [I] at C
    have Q : (⟨LoadMode.add,⟨(ds.map Digit.x).reverse,[]⟩,⟨(ds.map Digit.y).reverse,[]⟩,
      ⟨(ds.map Digit.p).reverse,[]⟩,finalState sc.cells u [] old.past⟩,bs) =
        (doubleGhost R.1,R.2) := C
    have W : R.1.work = finalState sc.cells u [] old.past :=
      (congrArg (fun z : Mounted × List Bool => z.1.work) Q).symm
    have P : R.1.modulus = ⟨(ds.map Digit.p).reverse,[]⟩ :=
      (congrArg (fun z : Mounted × List Bool => z.1.p) Q).symm
    have S : R.1.source = ⟨(ds.map Digit.y).reverse,[]⟩ :=
      (congrArg (fun z : Mounted × List Bool => z.1.y) Q).symm
    have B : R.2 = bs := (congrArg Prod.snd Q).symm
    have Z := handoffRun sc.cells bs (ds.map Digit.p) (ds.map Digit.p) old.past [] []
      (bn.trans sn.symm)
      ((List.length_map _).trans (dn.trans sn.symm))
      ((List.length_map _).trans (dn.trans sn.symm))
    rw [sn] at Z
    simp only [List.append_nil] at Z
    let U := execute doubleRouteTick (n+2) (routeDouble R.1)
    have N := doubleRouteRun_commutes (n+2) (routeDouble R.1)
    rw [show routeGhost (routeDouble R.1) = handoffStart sc.cells
      ⟨bs.reverse++old.past,[]⟩ ⟨(ds.map Digit.p).reverse,[]⟩ ⟨(ds.map Digit.p).reverse,[]⟩ by
      unfold routeGhost routeDouble
      rw [W,P]
      rfl,Z] at N
    have N' : (⟨HandoffMode.ready,[.start],[],⟨old.past,bs⟩,⟨[],ds.map Digit.p⟩,⟨[],ds.map Digit.p⟩⟩,[]) =
        (routeGhost U.1,U.2) := N
    have O : U = (⟨.ready,[.start],[],⟨old.past,bs⟩,⟨[],ds.map Digit.p⟩⟩,[]) :=
      (congrArg (fun z : Handoff × List Bool =>
        ((⟨z.1.mode,z.1.left,z.1.here,z.1.acc,z.1.modWord⟩ : DoubleRoute),z.2)) N').symm
    obtain ⟨w,vs,Nval,_,_,_,_,_,_,_,val⟩ := paid_mounted_add n x x p hp hx hx old.past
    have TV : execute mountedTick (5*n+5) (mountedInitial n x x p old.past) =
        (doubleGhost R.1,R.2) := by rw [← G]; exact doubleRun_commutes (5*n+5) d
    have bv : represented id bs = (x+x)%p := by
      rw [TV] at Nval
      rw [← B,congrArg Prod.snd Nval,val]
    have CR : execute doubleTick (5*n+5) d = (R.1,bs) := by
      change R = _
      rw [← B]
    have CP : execute doubleRouteTick (n+2) (routeDouble R.1) = (U.1,[]) := by
      change U = _
      rw [O]
    refine ⟨R.1,U.1,bs,⟨5*n+5,Nat.le_refl _,CR⟩,⟨n+2,Nat.le_refl _,CP⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,bn,bv,AP,AV,BR⟩
    · change (some (R.1,U.1,R.2++U.2)) = _
      rw [B,O]
      simp only [List.append_nil]
    · rw [S,rawY n x a x p]
    · rw [S]
    · rw [O]
    · rw [O]
    · rw [O]
    · rw [O]
    · rw [O]
    · rw [O]
    · rw [O,rawP n x a x x p]



/-- Planned fixed-head view of the next bit. The old used power source is
the available append port (already at blank); no reset of that head is done.
This is a layout theorem, not another charged execution. -/
def nextBitView (h : Handoff) (s : DoubleMount) (o : DoubleRoute) (bit : WordHead) : BitBlock :=
  ⟨none,bit,⟨.copy,h.acc,o.power,o.modulus,
    ⟨.scan false false,o.left,o.here,s.source.past⟩⟩⟩

theorem doubledNextLayout (n a x p : Nat) (pre seen : List Bool) (b : Bool) (tail : List Bool)
    (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    let r := execute routedBitTick (6*n+8) (.apply (bitInput n a x p pre seen (b::tail)))
    match r.1 with
    | .apply _ => False
    | .route h old bit =>
      ∃ (s : DoubleMount) (o : DoubleRoute) (bs : List Bool),
        readyDouble r.1 n = some (s,o,bs) ∧ s.source.rest = [] ∧
        nextBitView h s o bit =
          ⟨none,⟨b::seen,tail⟩,
            copyFrom (encode n ((a+bitN b*x)%p) ((x+x)%p) p)
              pre old.past [] [.start] s.source.past⟩ := by
  have P := paid_liveDouble n a x p pre seen b tail hp ha hx
  have L := liveDoubleLayout n a x p pre seen b tail hp ha hx
  cases E : (execute routedBitTick (6*n+8) (.apply (bitInput n a x p pre seen (b::tail)))).1 with
  | apply _ => simp [E] at P
  | route h old bit =>
    simp only [E] at P L ⊢
    obtain ⟨s,o,bs,_,_,V,_,blank,_,rl,rh,op,orr,mp,mr,len,bv,ap,av,br⟩ := P
    obtain ⟨_,_,bp,_,_,_,al,_⟩ := L
    let a' := (a+bitN b*x)%p
    let x' := (x+x)%p
    let d := encode n a' x' p
    have dn : d.length = n := encode_length _ _ _ _
    have ha' : a' < p := Nat.mod_lt _ (by omega)
    have hx' : x' < p := Nat.mod_lt _ (by omega)
    have D := encode_read n a' x' p (Nat.lt_trans ha' hp) (Nat.lt_trans hx' hp) hp
    have dx : represented id (d.map Digit.x) = a' := (represented_map _ _ _).trans D.1
    have dy : represented id (d.map Digit.y) = x' := (represented_map _ _ _).trans D.2.1
    have AX : h.acc = ⟨pre,d.map Digit.x⟩ := wordExt ap
      (sameBits (al.trans ((List.length_map _).trans dn).symm) (av.trans dx.symm))
    have PX : o.power = ⟨old.past,d.map Digit.y⟩ := wordExt op
      (orr.trans (sameBits (len.trans ((List.length_map _).trans dn).symm) (bv.trans dy.symm)))
    have MX : o.modulus = ⟨[],d.map Digit.p⟩ := wordExt mp (mr.trans (rawP n a a' x x' p))
    have BX : bit = ⟨b::seen,tail⟩ := wordExt bp br
    refine ⟨s,o,bs,V,blank,?_⟩
    simp only [nextBitView,copyFrom,AX,PX,MX,BX,rl,rh]
    rfl

-- Width 2: accumulator 1, but doubled old power is 0 mod 2.
example :
    let r := execute routedBitTick 20 (.apply (bitInput 2 0 1 2 [true,false] [] [true,false]))
    (match readyDouble r.1 2 with
    | none => false
    | some (s,o,bs) => decide (bs = [false,false] ∧ s.work.outPast = [false,false,false,false] ∧
        o.power.past = [false,false] ∧ o.power.rest = [false,false] ∧
        o.modulus.rest = [false,true] ∧ s.source.rest = [] ∧ o.mode = .ready)) = true := by decide

-- Overflow: actual power 6 doubles to 5 modulo 7; old input a=3 supplies
-- prefix [false,true,true], not the live accumulator, which has value 2.
example :
    let r := execute routedBitTick 26 (.apply (bitInput 3 3 6 7 [false,true] [true] [true,false]))
    (match r.1, readyDouble r.1 3 with
    | .route h _ bit, some (s,o,bs) => decide (bs = [true,false,true] ∧
        h.acc.past = [false,true] ∧ h.acc.rest = [false,true,false] ∧ bit.rest = [false] ∧
        o.power.past = [false,true,true] ∧ o.power.rest = [true,false,true] ∧
        s.work.outPast = [true,false,true,false,true,true] ∧
        o.left = [.start] ∧ o.here = [] ∧ s.source.rest = [])
    | _,_ => false) = true := by decide

end PrimeFieldTapeLedger.ReducedAddTape
