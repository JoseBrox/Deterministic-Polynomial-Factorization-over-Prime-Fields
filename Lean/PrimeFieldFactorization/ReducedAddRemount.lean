import PrimeFieldFactorization.ReducedAddTape
namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Prefix framing: the input head's current and future symbols are unchanged. -/
def prefixX (p : List Bool) (s : Mounted) : Mounted :=
  {s with x := {s.x with past := s.x.past ++ p}}

theorem prefixX_tick (p : List Bool) (s : Mounted) :
    mountedTick (prefixX p s) =
      let a := mountedTick s
      (prefixX p a.1,a.2) := by
  rcases s with ⟨phase,x,y,q,w⟩
  rcases x with ⟨xp,xr⟩
  cases phase with
  | copy =>
    cases xr <;> cases hy : y.rest <;> cases hq : q.rest <;> cases hw : w.here <;>
      simp [mountedTick,prefixX,hy,hq,hw,WordHead.advance]
  | back =>
    cases hh : w.here with
    | nil => simp [mountedTick,prefixX,hh]
    | cons h t => cases h <;> simp [mountedTick,prefixX,hh]
  | add => rfl
  | bad => rfl

theorem prefixX_run (p : List Bool) (n : Nat) (s : Mounted) :
    execute mountedTick n (prefixX p s) =
      let a := execute mountedTick n s
      (prefixX p a.1,a.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,prefixX_tick,ih]

theorem sameBits {a b : List Bool} (hl : a.length = b.length)
    (hv : represented id a = represented id b) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      have hh : xs.length = ys.length := Nat.succ.inj hl
      cases x <;> cases y <;> simp [represented,bitN] at hv <;> first
      | exact congrArg (List.cons _) (ih hh (by omega))
      | omega

inductive RemountMode where
  | enter | backwards | ready | bad

structure Remount where
  mode : RemountMode
  rulerLeft : List Cell
  rulerHere : List Cell
  source : WordHead

/-- A fixed two-head routing transition. Enter at the ruler's stop and
the append head just after output. Stop moving left on the ruler's start,
not by testing or reading the preceding output prefix. -/
def remountTick (s : Remount) : Remount × List Bool :=
  let move := fun () =>
    match s.rulerLeft,s.source.past with
    | a::ls,v::vs => (⟨.backwards,ls,a::s.rulerHere,⟨vs,v::s.source.rest⟩⟩,[])
    | _,_ => ({s with mode := .bad},[])
  match s.mode,s.rulerHere with
  | .enter,.stop::_ => move ()
  | .backwards,.done _::_ => move ()
  | .backwards,.start::rs =>
    match s.source.rest with
    | v::vs => (⟨.ready,.start::s.rulerLeft,rs,⟨v::s.source.past,vs⟩⟩,[])
    | [] => ({s with mode := .bad},[])
  | .ready,_ | .bad,_ => (s,[])
  | _,_ => ({s with mode := .bad},[])


def routeStart (cs : List PairBit) (bits pref : List Bool) : Remount :=
  ⟨.enter,cs.reverse.map .done ++ [.start],[.stop],⟨bits.reverse++pref,[]⟩⟩

def routeEnd (cs : List PairBit) (bits pref : List Bool) : Remount :=
  ⟨.ready,[.start],cs.map .done ++ [.stop],⟨pref,bits⟩⟩

/-- The nonempty old prefix has one cell available to the left of the word.
A reserved pad suffices. That cell is transferred back, not overwritten. -/
def routeFrame (cs : List PairBit) (bs : List Bool) (rt : List Cell)
    (pad : Bool) (pref st : List Bool) : Remount :=
  match cs,bs with
  | c::ds,v::vs => ⟨.backwards,ds.map .done ++ [.start],.done c::rt,⟨vs++pad::pref,v::st⟩⟩
  | _,_ => ⟨.backwards,[],.start::rt,⟨pref,pad::st⟩⟩

theorem routeBack (cs : List PairBit) (bs : List Bool) (hl : cs.length = bs.length)
    (rt : List Cell) (pad : Bool) (pref st : List Bool) :
    execute remountTick (cs.length+1) (routeFrame cs bs rt pad pref st) =
      (⟨.ready,[.start],cs.reverse.map .done ++ rt,⟨pad::pref,bs.reverse++st⟩⟩,[]) := by
  induction cs generalizing bs rt st with
  | nil => cases bs <;> simp_all [routeFrame,remountTick,execute]
  | cons c ds ih =>
    cases bs with
    | nil => simp at hl
    | cons v vs =>
      have he : ds.length = vs.length := Nat.succ.inj hl
      have step : remountTick (routeFrame (c::ds) (v::vs) rt pad pref st) =
          (routeFrame ds vs (.done c::rt) pad pref (v::st),[]) := by
        cases ds <;> cases vs <;> simp_all [routeFrame,remountTick]
      rw [List.length_cons,execute.eq_2,step]
      simp only [List.nil_append]
      rw [ih vs he]
      simp [List.reverse_cons,List.map_append,List.append_assoc]

theorem routeRun (cs : List PairBit) (bits : List Bool) (pad : Bool) (pref : List Bool)
    (hl : cs.length = bits.length) :
    execute remountTick (cs.length+2) (routeStart cs bits (pad::pref)) =
      (routeEnd cs bits (pad::pref),[]) := by
  have H := routeBack cs.reverse bits.reverse (by simpa using hl) [.stop] pad pref []
  have step : remountTick (routeStart cs bits (pad::pref)) =
      (routeFrame cs.reverse bits.reverse [.stop] pad pref [],[]) := by
    unfold routeStart
    generalize h : cs.reverse = r
    generalize k : bits.reverse = s
    have e : r.length = s.length := by rw [← h,← k,List.length_reverse,List.length_reverse,hl]
    cases r <;> cases s <;> simp_all [routeFrame,remountTick]
  rw [show cs.length+2 = (cs.length+1)+1 from rfl,execute.eq_2,step]
  simp only [List.nil_append]
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at H
  exact H

def remountFrom (s : Mounted) : Remount :=
  ⟨.enter,s.work.left,s.work.here,⟨s.work.outPast,[]⟩⟩

/-- Bounded fixed-port schedule: the second packet's Y, p, work and output
are already mounted. Only its X head is fed by the old output tape. This
host schedule does not claim a compiled phase controller. -/
def twoMounted (n x y z p : Nat) (pad : Bool) (pref finalOut : List Bool) :=
  let first := execute mountedTick (5*n+5) (mountedInitial n x y p (pad::pref))
  let routed := execute remountTick (n+2) (remountFrom first.1)
  let second := mountedInitial n 0 z p finalOut
  let final := execute mountedTick (5*n+5) {second with x := routed.1.source}
  (first.1,routed.1,final.1,first.2,final.2)

theorem encoded_left (n x y p : Nat) :
    (encode n x y p).map Digit.x = (encode n x 0 0).map Digit.x := by
  induction n generalizing x y p with
  | zero => rfl
  | succ n ih => simp only [encode,List.map_cons,ih]

theorem replaceLeft (n a z p : Nat) (old : List Bool) (new : List Bool)
    (H : new = (encode n a z p).map Digit.x) :
    {mountedInitial n 0 z p old with x := ⟨[],new⟩} = mountedInitial n a z p old := by
  subst new
  have E (u v : Nat) : (encode n u z p).map Digit.y = (encode n v z p).map Digit.y ∧
      (encode n u z p).map Digit.p = (encode n v z p).map Digit.p := by
    induction n generalizing u v z p with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      have K := ih (z/2) (p/2) (u/2) (v/2)
      exact ⟨congrArg (List.cons (low z)) K.1,congrArg (List.cons (low p)) K.2⟩
  simp only [mountedInitial,copyFrom,(E 0 a).1,(E 0 a).2]

theorem twoMounted_exact (n x y z p : Nat) (hp : p < 2^n)
    (hx : x < p) (hy : y < p) (hz : z < p)
    (pad : Bool) (pref finalOut : List Bool) :
    let a := (x+y)%p
    let r := twoMounted n x y z p pad pref finalOut
    r.2.1.source.past = pad::pref ∧ r.2.1.source.rest = r.2.2.2.1 ∧
    r.2.2.1.x.past = r.2.2.2.1.reverse ++ (pad::pref) ∧
    r.2.2.1.work.mode = .halt ∧
    r.2.2.1.work.outPast = r.2.2.2.2.reverse ++ finalOut ∧
    r.2.2.2.1.length = n ∧ r.2.2.2.2.length = n ∧
    represented id r.2.2.2.1 = a ∧ represented id r.2.2.2.2 = (a+z)%p := by
  let d := encode n x y p
  let sc := scanColumns d false false
  let u := chooseDiff sc.carry sc.borrow
  let bs := sc.cells.map (selected u)
  have dn : d.length = n := encode_length n x y p
  have sn : sc.cells.length = n := (scanColumns_length d false false).trans dn
  have bn : bs.length = n := (List.length_map _).trans sn
  have F : (execute mountedTick (5*n+5) (mountedInitial n x y p (pad::pref))).1.work =
      finalState sc.cells u [] (pad::pref) ∧
      (execute mountedTick (5*n+5) (mountedInitial n x y p (pad::pref))).2 = bs := by
    have H := mountedLoadRun d (pad::pref)
    rw [dn] at H
    rw [show 5*n+5 = (2*n+2)+(3*n+3) from by omega,execute_add,mountedInitial,H]
    simp only [List.nil_append,mountedAddRun]
    have K := runMachine d [] (pad::pref)
    rw [dn] at K
    rw [K]
    exact ⟨rfl,rfl⟩
  have T : remountFrom (execute mountedTick (5*n+5) (mountedInitial n x y p (pad::pref))).1 =
      routeStart sc.cells bs (pad::pref) := by
    unfold remountFrom
    rw [F.1]
    simp only [finalState,routeStart,bs]
  have E := routeRun sc.cells bs pad pref (sn.trans bn.symm)
  rw [sn] at E
  let a := (x+y)%p
  have ha : a < p := Nat.mod_lt _ (by omega)
  obtain ⟨_,v,hv,_,_,_,_,_,_,_,vv⟩ := paid_mounted_add n x y p hp hx hy (pad::pref)
  have eqv : v = bs := (congrArg Prod.snd hv).symm.trans F.2
  have bv : represented id bs = a := eqv ▸ vv
  let dst := encode n a z p
  have dstlen : (dst.map Digit.x).length = n := (List.length_map _).trans (encode_length _ _ _ _)
  have dstval : represented id (dst.map Digit.x) = a := by
    rw [represented_map]
    exact (encode_read n a z p (Nat.lt_trans ha hp) (Nat.lt_trans hz hp) hp).1
  have eqx : bs = dst.map Digit.x := sameBits (bn.trans dstlen.symm) (bv.trans dstval.symm)
  obtain ⟨w,cs,hw,_,wh,wo,wx,_,_,wn,wv⟩ := paid_mounted_add n a z p hp ha hz finalOut
  have N : {mountedInitial n 0 z p finalOut with x := (routeEnd sc.cells bs (pad::pref)).source} =
      prefixX (pad::pref) (mountedInitial n a z p finalOut) := by
    change {mountedInitial n 0 z p finalOut with x := ⟨pad::pref,bs⟩} = _
    have J := replaceLeft n a z p finalOut bs eqx
    rw [← J]
    rfl
  simp only [twoMounted,T,E,F.2]
  rw [N,prefixX_run,hw]
  have xpast : w.x.past = bs.reverse := by
    have H := congrArg List.reverse wx
    rw [List.reverse_reverse] at H
    exact H.trans (congrArg List.reverse eqx).symm
  exact ⟨rfl,rfl,by change w.x.past ++ pad::pref = _; rw [xpast],wh,wo,bn,wn,bv,wv⟩

def scheduledTransitions (n : Nat) : Nat := (5*n+5)+(n+2)+(5*n+5)

theorem scheduledTransitions_eq (n : Nat) : scheduledTransitions n = 11*n+12 := by
  unfold scheduledTransitions
  omega

example :
    let r := twoMounted 2 1 1 1 2 false [true,false] [true]
    r.2.2.2.1 = [false,false] ∧ r.2.2.2.2 = [true,false] ∧
    r.2.2.1.x.past = [false,false,false,true,false] ∧
    r.2.2.1.work.outPast = [false,true,true] := by decide

end PrimeFieldTapeLedger.ReducedAddTape

