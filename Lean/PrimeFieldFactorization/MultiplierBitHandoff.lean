import PrimeFieldFactorization.MountedMultiplierBit
import PrimeFieldFactorization.ReducedAddRemount
namespace PrimeFieldTapeLedger.ReducedAddTape

inductive HandoffMode where
  | start | sweep | ready | bad
  deriving DecidableEq

/-- Fixed physical view: a work head and three read/move heads. The accumulator
head is the previous output head. No operand is copied to a new tape. -/
structure Handoff where
  mode : HandoffMode
  left : List Cell
  here : List Cell
  acc : WordHead
  power : WordHead
  modWord : WordHead

/-- One write (erase) and one work-head shift per sweep step, with at most
one left shift on each data tape. On a certified layout the work cells to
the right have already been cleared, so this is not bulk erasure. -/
def handoffTick (s : Handoff) : Handoff × List Bool :=
  match s.mode,s.here with
  | .start,.stop::_ =>
      match s.left with
      | c::cs => ({s with mode := .sweep,left := cs,here := [c]},[])
      | [] => ({s with mode := .bad},[])
  | .sweep,.done _::_ =>
      match s.left,s.acc.past,s.power.past,s.modWord.past with
      | c::cs,a::as,b::bs,m::ms =>
        (⟨.sweep,cs,[c],⟨as,a::s.acc.rest⟩,⟨bs,b::s.power.rest⟩,⟨ms,m::s.modWord.rest⟩⟩,[])
      | _,_,_,_ => ({s with mode := .bad},[])
  | .sweep,.start::_ => ({s with mode := .ready,left := .start::s.left,here := []},[])
  | .ready,_ | .bad,_ => (s,[])
  | _,_ => ({s with mode := .bad},[])

def backFrame (cs : List PairBit) (acc pow mods : WordHead) : Handoff :=
  match cs with
  | [] => ⟨.sweep,[],[.start],acc,pow,mods⟩
  | c::ds => ⟨.sweep,ds.map .done ++ [.start],[.done c],acc,pow,mods⟩

theorem handoffSweep (cs : List PairBit) (as bs ms : List Bool)
    (pa pb pm ra rb rm : List Bool)
    (ha : as.length = cs.length) (hb : bs.length = cs.length) (hm : ms.length = cs.length) :
    execute handoffTick (cs.length+1)
      (backFrame cs ⟨as++pa,ra⟩ ⟨bs++pb,rb⟩ ⟨ms++pm,rm⟩) =
      (⟨.ready,[.start],[],⟨pa,as.reverse++ra⟩,⟨pb,bs.reverse++rb⟩,⟨pm,ms.reverse++rm⟩⟩,[]) := by
  induction cs generalizing as bs ms ra rb rm with
  | nil =>
    cases as <;> cases bs <;> cases ms <;> simp_all [backFrame,handoffTick,execute]
  | cons c ds ih =>
    cases as with
    | nil => simp at ha
    | cons a ats =>
      cases bs with
      | nil => simp at hb
      | cons b bts =>
        cases ms with
        | nil => simp at hm
        | cons m mts =>
          have e₁ : ats.length = ds.length := Nat.succ.inj ha
          have e₂ : bts.length = ds.length := Nat.succ.inj hb
          have e₃ : mts.length = ds.length := Nat.succ.inj hm
          have S : handoffTick (backFrame (c::ds) ⟨(a::ats)++pa,ra⟩
              ⟨(b::bts)++pb,rb⟩ ⟨(m::mts)++pm,rm⟩) =
              (backFrame ds ⟨ats++pa,a::ra⟩ ⟨bts++pb,b::rb⟩ ⟨mts++pm,m::rm⟩,[]) := by
            cases ds <;> rfl
          rw [List.length_cons,execute.eq_2,S]
          simp only [List.nil_append]
          rw [ih ats bts mts _ _ _ e₁ e₂ e₃]
          simp [List.reverse_cons,List.append_assoc]

def handoffStart (cs : List PairBit) (acc pow mods : WordHead) : Handoff :=
  ⟨.start,cs.reverse.map .done ++ [.start],[.stop],acc,pow,mods⟩

theorem handoffRun (cs : List PairBit) (as bs ms pa pb pm : List Bool)
    (ha : as.length = cs.length) (hb : bs.length = cs.length) (hm : ms.length = cs.length) :
    execute handoffTick (cs.length+2)
      (handoffStart cs ⟨as.reverse++pa,[]⟩ ⟨bs.reverse++pb,[]⟩ ⟨ms.reverse++pm,[]⟩) =
      (⟨.ready,[.start],[],⟨pa,as⟩,⟨pb,bs⟩,⟨pm,ms⟩⟩,[]) := by
  have H := handoffSweep cs.reverse as.reverse bs.reverse ms.reverse pa pb pm [] [] []
      (by simpa using ha) (by simpa using hb) (by simpa using hm)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at H
  have S : handoffTick (handoffStart cs ⟨as.reverse++pa,[]⟩ ⟨bs.reverse++pb,[]⟩ ⟨ms.reverse++pm,[]⟩) =
      (backFrame cs.reverse ⟨as.reverse++pa,[]⟩ ⟨bs.reverse++pb,[]⟩ ⟨ms.reverse++pm,[]⟩,[]) := by
    unfold handoffStart
    cases cs.reverse <;> rfl
  rw [execute.eq_2,S]
  exact H

/-- View the actual terminal bit-block state: accumulator output head has
a blank right side by the mounted append-only invariant. -/
def handoffFrom (s : BitBlock) : Handoff :=
  ⟨.start,s.adder.work.left,s.adder.work.here,⟨s.adder.work.outPast,[]⟩,s.adder.y,s.adder.p⟩

private theorem terminalView (n a pow p : Nat) (pre seen : List Bool)
    (b : Bool) (tail : List Bool) :
    let ds := encode n a pow p
    let gd := ds.map (gateDigit b)
    let sc := scanColumns gd false false
    let u := chooseDiff sc.carry sc.borrow
    let r := execute bitTick (5*n+6) (bitInput n a pow p pre seen (b::tail))
    r = (⟨some b,⟨b::seen,tail⟩,
      ⟨.add,⟨(ds.map Digit.x).reverse,[]⟩,⟨(ds.map Digit.y).reverse,[]⟩,
        ⟨(ds.map Digit.p).reverse,[]⟩,finalState sc.cells u [] pre⟩⟩,
      sc.cells.map (selected u)) := by
  let ds := encode n a pow p
  let gd := ds.map (gateDigit b)
  have dn : ds.length = n := encode_length _ _ _ _
  have H := gatedLoadRun b ds pre
  rw [dn] at H
  have gdlen : gd.length = n := (List.length_map _).trans dn
  have T := runMachine gd [] pre
  rw [gdlen] at T
  rw [show 5*n+6 = (5*n+5)+1 from by omega,execute.eq_2]
  change (let r := execute bitTick (5*n+5) ⟨some b,⟨b::seen,tail⟩,mountedInitial n a pow p pre⟩;
    (r.1,r.2)) = _
  rw [latchedRun,show 5*n+5 = (2*n+2)+(3*n+3) from by omega,execute_add,mountedInitial,H]
  simp only [gatedAddRun,List.nil_append]
  rw [T]

/-- Paid access to all three actual next-reader heads and a reset work strip.
Initialization of a different output tape, and modular doubling of the
still-authentic old power, are not performed by this sweep. -/
theorem paid_bitHandoff (n a pow p : Nat) (pre seen : List Bool) (b : Bool) (tail : List Bool)
    (hp : p < 2^n) (ha : a < p) (hw : pow < p) :
    let r := execute bitTick (5*n+6) (bitInput n a pow p pre seen (b::tail))
    let dst := execute handoffTick (n+2) (handoffFrom r.1)
    ChargedSegment handoffTick (handoffFrom r.1) dst.1 dst.2 (n+2) ∧
      dst.2 = [] ∧ dst.1.mode = .ready ∧ dst.1.left = [.start] ∧ dst.1.here = [] ∧
      dst.1.acc.past = pre ∧ dst.1.acc.rest = r.2 ∧
      dst.1.power.past = [] ∧ dst.1.power.rest = (encode n a pow p).map Digit.y ∧
      dst.1.modWord.past = [] ∧ dst.1.modWord.rest = (encode n a pow p).map Digit.p ∧
      r.1.reader.past = b::seen ∧ r.1.reader.rest = tail ∧
      r.2.length = n ∧ represented id dst.1.acc.rest = (a+bitN b*pow)%p := by
  let r := execute bitTick (5*n+6) (bitInput n a pow p pre seen (b::tail))
  let ds := encode n a pow p
  let gd := ds.map (gateDigit b)
  let sc := scanColumns gd false false
  let u := chooseDiff sc.carry sc.borrow
  let v := sc.cells.map (selected u)
  have V := terminalView n a pow p pre seen b tail
  have dn : ds.length = n := encode_length _ _ _ _
  have sn : sc.cells.length = n :=
    (scanColumns_length gd false false).trans ((List.length_map _).trans dn)
  have av : v.length = sc.cells.length := List.length_map _
  have yv : (ds.map Digit.y).length = sc.cells.length := (List.length_map _).trans (dn.trans sn.symm)
  have pv : (ds.map Digit.p).length = sc.cells.length := (List.length_map _).trans (dn.trans sn.symm)
  have F : handoffFrom r.1 =
      handoffStart sc.cells ⟨v.reverse++pre,[]⟩
        ⟨(ds.map Digit.y).reverse,[]⟩ ⟨(ds.map Digit.p).reverse,[]⟩ := by
    change handoffFrom (execute bitTick (5*n+6) (bitInput n a pow p pre seen (b::tail))).1 = _
    rw [V]
    rfl
  have H := handoffRun sc.cells v (ds.map Digit.y) (ds.map Digit.p) pre [] [] av yv pv
  rw [sn] at H
  simp only [List.append_nil] at H
  have E : execute handoffTick (n+2) (handoffFrom r.1) =
      (⟨.ready,[.start],[],⟨pre,v⟩,⟨[],ds.map Digit.y⟩,⟨[],ds.map Digit.p⟩⟩,[]) :=
    F ▸ H
  have K := paid_multiplierBit n a pow p pre seen b tail hp ha hw
  change ChargedSegment handoffTick (handoffFrom r.1)
    (execute handoffTick (n+2) (handoffFrom r.1)).1
    (execute handoffTick (n+2) (handoffFrom r.1)).2 (n+2) ∧ _
  rw [E]
  have EV : r.2 = v := congrArg Prod.snd V
  have Y : r.1.reader.past = b::seen := K.2.2.1
  have M : r.1.reader.rest = tail := K.2.2.2.1
  refine ⟨⟨n+2,Nat.le_refl _,E⟩,rfl,rfl,rfl,rfl,rfl,EV.symm,rfl,rfl,rfl,rfl,Y,M,?_,?_⟩
  · rw [EV,av,sn]
  · rw [← EV]
    exact K.2.2.2.2.2.2.2.2.2.2

-- Real gate, actual terminal handoff, including nonempty prefix.
example :
    let r := execute bitTick 16 (bitInput 2 1 1 2 [true,false] [true] [true,false])
    let h := execute handoffTick 4 (handoffFrom r.1)
    h.1.acc.past = [true,false] ∧ h.1.acc.rest = [false,false] ∧
    h.1.power.rest = [true,false] ∧ h.1.modWord.rest = [false,true] ∧
    h.1.left = [.start] ∧ h.1.here = [] ∧ r.1.reader.rest = [false] := by decide

example :
    let r := execute bitTick 21 (bitInput 3 6 6 7 [false,true] [] [true,false])
    let h := execute handoffTick 5 (handoffFrom r.1)
    h.1.acc.past = [false,true] ∧ h.1.acc.rest = [true,false,true] ∧
    h.1.power.rest = [false,true,true] ∧ h.1.modWord.rest = [true,true,true] ∧
    h.1.left = [.start] ∧ h.1.here = [] := by decide


/-- The two phases share fixed physical heads. The second constructor stores
the three moved heads, the reset work head and the two dormant heads. -/
inductive RoutedBit where
  | apply (s : BitBlock)
  | route (s : Handoff) (oldAccumulator multiplier : WordHead)

def bitDone (s : BitBlock) : Bool :=
  match s.latched,s.adder.phase,s.adder.work.mode with
  | some _,.add,.halt => true
  | _,_,_ => false

def routedBitTick : RoutedBit → RoutedBit × List Bool
  | .apply s =>
    if bitDone s then
      let r := handoffTick (handoffFrom s)
      (.route r.1 s.adder.x s.reader,r.2)
    else
      let r := bitTick s
      (.apply r.1,r.2)
  | .route s a b =>
      let r := handoffTick s
      (.route r.1 a b,r.2)

private theorem doneIdle (s : BitBlock) (h : bitDone s = true) : bitTick s = (s,[]) := by
  rcases s with ⟨l,r,⟨ph,x,y,p,⟨m,wl,wr,o⟩⟩⟩
  cases l <;> cases ph <;> cases m <;> simp_all [bitDone,bitTick,gatedTick,mountedTick,tick]

private theorem noEarlyBit (s : BitBlock) (n k : Nat) (hk : k ≤ n)
    (h : bitDone (execute bitTick n s).1 = false) :
    bitDone (execute bitTick k s).1 = false := by
  cases E : bitDone (execute bitTick k s).1 with
  | false => rfl
  | true =>
    let t := (execute bitTick k s).1
    have H (j : Nat) : execute bitTick j t = (t,[]) := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [execute.eq_2,doneIdle t E,ih,List.nil_append]
    rw [show n = k+(n-k) by omega,execute_add] at h
    change bitDone (execute bitTick (n-k) t).1 = false at h
    rw [H,E] at h
    cases h

private theorem emitBefore (cs : List PairBit) (u : Bool) (l : List Cell) (out : List Bool) :
    (execute tick cs.length ⟨.emit u,l,cs.map .done ++ [.stop],out⟩).1.mode = .emit u := by
  induction cs generalizing l out with
  | nil => rfl
  | cons d ds ih => simpa [execute.eq_2,tick] using ih (.done d::l) (selected u d::out)

private theorem arithBefore (ds : List Digit) (out : List Bool) :
    (execute tick (3*ds.length+2) (initial ds [] out)).1.mode =
      .emit (chooseDiff (scanColumns ds false false).carry (scanColumns ds false false).borrow) := by
  let sc := scanColumns ds false false
  let u := chooseDiff sc.carry sc.borrow
  have len : sc.cells.length = ds.length := scanColumns_length ds false false
  have S := runScan ds false false [.start] [.stop] out
  have nxt : tick ⟨.scan sc.carry sc.borrow,sc.cells.reverse.map .done ++ [.start],[.stop],out⟩ =
      (rewindAt sc.cells.reverse u [.stop] out,[]) := by cases sc.cells.reverse <;> rfl
  have W := runRewind sc.cells.reverse u [.stop] out
  simp only [List.length_reverse,List.reverse_reverse,len] at W
  rw [show 3*ds.length+2 = ds.length+(((ds.length+1)+ds.length)+1) from by omega,execute_add,initial,S]
  change (execute tick (((ds.length+1)+ds.length)+1)
    ⟨.scan sc.carry sc.borrow,sc.cells.reverse.map .done ++ [.start],[.stop],out⟩).1.mode = _
  rw [execute.eq_2,nxt]
  change (execute tick ((ds.length+1)+ds.length) (rewindAt sc.cells.reverse u [.stop] out)).1.mode = _
  rw [execute_add,W]
  change (execute tick ds.length ⟨.emit u,[.start],sc.cells.map .done ++ [.stop],out⟩).1.mode = _
  rw [← len,emitBefore]

private theorem bitBefore (n a pow p : Nat) (pre seen : List Bool) (b : Bool) (tail : List Bool) :
    bitDone (execute bitTick (5*n+5) (bitInput n a pow p pre seen (b::tail))).1 = false := by
  let ds := encode n a pow p
  let gd := ds.map (gateDigit b)
  have dn : ds.length = n := encode_length _ _ _ _
  have gdn : gd.length = n := (List.length_map _).trans dn
  have H := gatedLoadRun b ds pre
  rw [dn] at H
  have W := arithBefore gd pre
  rw [gdn] at W
  rw [show 5*n+5 = (5*n+4)+1 from by omega,execute.eq_2]
  change bitDone (execute bitTick (5*n+4) ⟨some b,⟨b::seen,tail⟩,
    mountedInitial n a pow p pre⟩).1 = false
  rw [latchedRun,show 5*n+4 = (2*n+2)+(3*n+2) from by omega,execute_add,mountedInitial,H]
  simp only [gatedAddRun,bitDone]
  change ((match some b,LoadMode.add,(execute tick (3*n+2) (initial gd [] pre)).1.mode with
    | some _,.add,.halt => true | _,_,_ => false) = false)
  rw [W]

private theorem runApplying (n : Nat) (s : BitBlock)
    (h : ∀ i < n, bitDone (execute bitTick i s).1 = false) :
    execute routedBitTick n (.apply s) =
      let r := execute bitTick n s
      (.apply r.1,r.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have E : bitDone s = false := h 0 (by omega)
    rw [execute.eq_2,execute.eq_2]
    simp only [routedBitTick,E,Bool.false_eq_true,ite_false]
    rw [ih (bitTick s).1]
    intro i hi
    have K := h (i+1) (by omega)
    rw [execute.eq_2] at K
    exact K

private theorem runRouting (n : Nat) (s : Handoff) (a b : WordHead) :
    execute routedBitTick n (.route s a b) =
      let r := execute handoffTick n s
      (.route r.1 a b,r.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [routedBitTick,ih]

/-- One actual local run, without an externally supplied phase boundary.
The first handoff step includes the phase change and stop erasure. -/
theorem routedBitRun (n a pow p : Nat) (pre seen : List Bool) (b : Bool) (tail : List Bool) :
    let start := bitInput n a pow p pre seen (b::tail)
    let r := execute bitTick (5*n+6) start
    let h := execute handoffTick (n+2) (handoffFrom r.1)
    execute routedBitTick (6*n+8) (.apply start) =
      (.route h.1 r.1.adder.x r.1.reader,r.2++h.2) := by
  let s := bitInput n a pow p pre seen (b::tail)
  let r := execute bitTick (5*n+6) s
  have B : bitDone (execute bitTick (5*n+5) s).1 = false := bitBefore n a pow p pre seen b tail
  have A := runApplying (5*n+6) s (fun k hk => noEarlyBit s _ k (by omega) B)
  have R : bitDone r.1 = true := by
    change bitDone (execute bitTick (5*n+6) (bitInput n a pow p pre seen (b::tail))).1 = true
    rw [terminalView]
    rfl
  change execute routedBitTick (6*n+8) (.apply s) = _
  rw [show 6*n+8 = (5*n+6)+(n+2) from by omega,execute_add,A]
  change (let t := execute routedBitTick (n+2) (.apply r.1); (t.1,r.2++t.2)) = _
  rw [execute.eq_2,execute.eq_2]
  simp only [routedBitTick,R,ite_true,runRouting]
  rfl

example :
    (match (execute routedBitTick 26 (.apply (bitInput 3 6 6 7 [false,true] [] [true,false]))).1 with
    | .apply _ => false
    | .route s old bit => decide (s.mode = .ready ∧ s.acc.rest = [true,false,true] ∧
        old.past = [true,true,false] ∧ bit.past = [true] ∧ bit.rest = [false])) = true := by decide


/-- Logical view of the three physically positioned input heads and reset
work head. The output port is a distinct, already mounted append port. -/
def nextCopyView (s : Handoff) (outputPast : List Bool) : Mounted :=
  ⟨.copy,s.acc,s.power,s.modWord,⟨.scan false false,s.left,s.here,outputPast⟩⟩

private theorem nonAccColumns (n x y pow p : Nat) :
    (encode n x pow p).map Digit.y = (encode n y pow p).map Digit.y ∧
    (encode n x pow p).map Digit.p = (encode n y pow p).map Digit.p := by
  induction n generalizing x y pow p with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have A := ih (x/2) (y/2) (pow/2) (p/2)
    exact ⟨congrArg (List.cons (low pow)) A.1,congrArg (List.cons (low p)) A.2⟩

private theorem wordExt {a b : WordHead} (h : a.past = b.past) (e : a.rest = b.rest) : a = b := by
  cases a; cases b; cases h; cases e; rfl

theorem samePowerNextCopy (n a pow p : Nat) (pre seen : List Bool) (b : Bool)
    (tail outputPast : List Bool) (hp : p < 2^n) (ha : a < p) (hw : pow < p) :
    let r := execute bitTick (5*n+6) (bitInput n a pow p pre seen (b::tail))
    let dst := execute handoffTick (n+2) (handoffFrom r.1)
    let d := (a+bitN b*pow)%p
    nextCopyView dst.1 outputPast = copyFrom (encode n d pow p) pre [] [] [.start] outputPast := by
  let d := (a+bitN b*pow)%p
  have P := paid_bitHandoff n a pow p pre seen b tail hp ha hw
  obtain ⟨_,_,_,l,h,j,k,wp,wr,mp,mr,_,_,len,val⟩ := P
  have hd : d < p := Nat.mod_lt _ (by omega)
  have dn : ((encode n d pow p).map Digit.x).length = n :=
    (List.length_map _).trans (encode_length _ _ _ _)
  have dv : represented id ((encode n d pow p).map Digit.x) = d := by
    rw [represented_map]
    exact (encode_read n d pow p (Nat.lt_trans hd hp) (Nat.lt_trans hw hp) hp).1
  have EQ := sameBits (by rw [k,len,dn]) (val.trans dv.symm)
  have W₁ : _ = (⟨pre,(encode n d pow p).map Digit.x⟩ : WordHead) := wordExt j EQ
  have W₂ : _ = (⟨[],(encode n d pow p).map Digit.y⟩ : WordHead) :=
    wordExt wp (wr.trans (nonAccColumns n a d pow p).1)
  have W₃ : _ = (⟨[],(encode n d pow p).map Digit.p⟩ : WordHead) :=
    wordExt mp (mr.trans (nonAccColumns n a d pow p).2)
  simp only [nextCopyView,copyFrom,l,h,W₁,W₂,W₃]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape
