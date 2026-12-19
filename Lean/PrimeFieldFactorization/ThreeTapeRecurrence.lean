import PrimeFieldFactorization.LivePowerDouble
namespace PrimeFieldTapeLedger.ReducedAddTape

theorem framedGatedLoad (b : Bool) (ds : List Digit)
    (pa py pm out : List Bool) :
    execute (gatedTick b) (2*ds.length+2) (copyFrom ds pa py pm [.start] out) =
      (⟨.add,⟨(ds.map Digit.x).reverse++pa,[]⟩,⟨(ds.map Digit.y).reverse++py,[]⟩,
        ⟨(ds.map Digit.p).reverse++pm,[]⟩,initial (ds.map (gateDigit b)) [] out⟩,[]) := by
  let x : WordHead := ⟨(ds.map Digit.x).reverse++pa,[]⟩
  let y : WordHead := ⟨(ds.map Digit.y).reverse++py,[]⟩
  let p : WordHead := ⟨(ds.map Digit.p).reverse++pm,[]⟩
  have H := gatedCopyRun b ds pa py pm [.start] out
  have next : gatedTick b ⟨.copy,x,y,p,⟨.scan false false,
      ds.reverse.map (Cell.raw ∘ gateDigit b) ++ [.start],[],out⟩⟩ =
      (loadingBack (ds.reverse.map (gateDigit b)) [.stop] x y p out,[]) := by
    rw [← List.map_map]
    cases ds.reverse.map (gateDigit b) <;> rfl
  rw [show 2*ds.length+2 = ds.length+((ds.length+1)+1) from by omega,execute_add,H]
  simp only [List.nil_append]
  change execute (gatedTick b) ((ds.length+1)+1)
    ⟨.copy,x,y,p,⟨.scan false false,ds.reverse.map (Cell.raw ∘ gateDigit b) ++ [.start],[],out⟩⟩ = _
  rw [execute.eq_2,next]
  simp only [List.nil_append]
  have B := gatedBackRun b (ds.reverse.map (gateDigit b)) [.stop] x y p out
  simp only [List.length_map,List.length_reverse,← List.map_reverse,List.reverse_reverse] at B
  exact B

theorem framedGatedTerminal (b : Bool) (n a x p : Nat) (pa py pm out : List Bool) :
    let ds := encode n a x p
    let sc := scanColumns (encode n a (bitN b*x) p) false false
    let u := chooseDiff sc.carry sc.borrow
    execute (gatedTick b) (5*n+5) (copyFrom ds pa py pm [.start] out) =
      (⟨.add,⟨(ds.map Digit.x).reverse++pa,[]⟩,⟨(ds.map Digit.y).reverse++py,[]⟩,
        ⟨(ds.map Digit.p).reverse++pm,[]⟩,finalState sc.cells u [] out⟩,
        sc.cells.map (selected u)) := by
  let ds := encode n a x p
  let gd := encode n a (bitN b*x) p
  have L := framedGatedLoad b ds pa py pm out
  rw [show ds.length = n from encode_length _ _ _ _,gateDigits_encode] at L
  have K := runMachine gd [] out
  rw [show gd.length = n from encode_length _ _ _ _] at K
  change execute (gatedTick b) (5*n+5) (copyFrom ds pa py pm [.start] out) = _
  rw [show 5*n+5 = (2*n+2)+(3*n+3) from by omega,execute_add,L]
  simp only [gatedAddRun,List.nil_append]
  rw [K]

private theorem trueGated : gatedTick true = mountedTick := by
  funext s
  rcases s with ⟨q,⟨ap,ar⟩,⟨yp,yr⟩,⟨mp,mr⟩,⟨w,l,z,o⟩⟩
  cases q <;> cases ar <;> cases yr <;> cases mr <;> cases z <;> rfl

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

def framedDouble (n x p : Nat) (py pm out : List Bool) : DoubleMount :=
  let ds := encode n x x p
  ⟨.copy,⟨py,ds.map Digit.y⟩,⟨pm,ds.map Digit.p⟩,⟨.scan false false,[.start],[],out⟩⟩

theorem framedDoubleTerminal (n x p : Nat) (py pm out : List Bool) :
    let ds := encode n x x p
    let sc := scanColumns ds false false
    let u := chooseDiff sc.carry sc.borrow
    execute doubleTick (5*n+5) (framedDouble n x p py pm out) =
      (⟨.add,⟨(ds.map Digit.y).reverse++py,[]⟩,
        ⟨(ds.map Digit.p).reverse++pm,[]⟩,finalState sc.cells u [] out⟩,
        sc.cells.map (selected u)) := by
  let ds := encode n x x p
  have G : doubleGhost (framedDouble n x p py pm out) = copyFrom ds py py pm [.start] out := by
    simp only [doubleGhost,framedDouble,copyFrom,ds,diagonalEncode]
  have C := doubleRun_commutes (5*n+5) (framedDouble n x p py pm out)
  rw [G] at C
  have K := framedGatedTerminal true n x x p py py pm out
  simp only [trueGated,bitN,ite_true,Nat.one_mul] at K
  rw [K] at C
  exact (congrArg (fun z : Mounted × List Bool =>
    ((⟨z.1.phase,z.1.y,z.1.p,z.1.work⟩ : DoubleMount),z.2)) C).symm

/-- Stable names for three physical read/write heads, and a finite selector
for the accumulator, power and append rôles. -/
structure ThreeTapes where
  t0 : WordHead
  t1 : WordHead
  t2 : WordHead

inductive TapeRoles where
  | abc | cab | bca
  deriving DecidableEq

def TapeRoles.next : TapeRoles → TapeRoles
  | .abc => .cab | .cab => .bca | .bca => .abc

def selectRoles (q : TapeRoles) (t : ThreeTapes) : ThreeTapes :=
  match q with
  | .abc => t
  | .cab => ⟨t.t2,t.t0,t.t1⟩
  | .bca => ⟨t.t1,t.t2,t.t0⟩

def issuePhysical (q : TapeRoles) (r : ThreeTapes) : ThreeTapes :=
  match q with
  | .abc => r
  | .cab => ⟨r.t1,r.t2,r.t0⟩
  | .bca => ⟨r.t2,r.t0,r.t1⟩

theorem select_issue (q : TapeRoles) (r : ThreeTapes) :
    selectRoles q (issuePhysical q r) = r := by
  cases q <;> cases r <;> rfl

theorem rotate_issue (q : TapeRoles) (r : ThreeTapes) :
    issuePhysical q.next ⟨r.t2,r.t0,r.t1⟩ = issuePhysical q r := by
  cases q <;> cases r <;> rfl

structure CycleFrame where
  roles : TapeRoles
  tapes : ThreeTapes
  modulus : WordHead
  multiplier : WordHead
  left : List Cell
  here : List Cell

/-- Pre-layout at a certified boundary; preparatory placement is not a
runtime tape operation. All five prefixes may be nonempty. -/
def cycleFrameAt (q : TapeRoles) (n a x p : Nat) (pa py po pm seen tail : List Bool) : CycleFrame :=
  let ds := encode n a x p
  ⟨q,issuePhysical q ⟨⟨pa,ds.map Digit.x⟩,⟨py,ds.map Digit.y⟩,⟨po,[]⟩⟩,
    ⟨pm,ds.map Digit.p⟩,⟨seen,tail⟩,[.start],[]⟩

def framedBitView (s : CycleFrame) : BitBlock :=
  let r := selectRoles s.roles s.tapes
  ⟨none,s.multiplier,⟨.copy,r.t0,r.t1,s.modulus,⟨.scan false false,s.left,s.here,r.t2.past⟩⟩⟩

def framedCycleStages (n : Nat) (s : CycleFrame) :=
  let a := execute bitTick (5*n+6) (framedBitView s)
  let ar := execute handoffTick (n+2) (handoffFrom a.1)
  let d := execute doubleTick (5*n+5) (handoffDouble ar.1 a.1.adder.x)
  let dr := execute doubleRouteTick (n+2) (routeDouble d.1)
  (a,ar,d,dr)

def nextCycle (n : Nat) (s : CycleFrame) : CycleFrame :=
  let (a,ar,d,dr) := framedCycleStages n s
  ⟨s.roles.next,issuePhysical s.roles ⟨dr.1.power,d.1.source,ar.1.acc⟩,
    dr.1.modulus,a.1.reader,dr.1.left,dr.1.here⟩


def canonicalBits (n x : Nat) : List Bool := (encode n x 0 0).map Digit.x

private theorem calcExact (n a x p : Nat) (out : List Bool)
    (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    let ds := encode n a x p
    let sc := scanColumns ds false false
    sc.cells.map (selected (chooseDiff sc.carry sc.borrow)) = canonicalBits n ((a+x)%p) := by
  let d := (a+x)%p
  have hd : d < p := Nat.mod_lt _ (by omega)
  let ds := encode n a x p
  let sc := scanColumns ds false false
  let v := sc.cells.map (selected (chooseDiff sc.carry sc.borrow))
  have dn : ds.length = n := encode_length _ _ _ _
  have vn : v.length = n := (List.length_map _).trans ((scanColumns_length ds false false).trans dn)
  have L : (canonicalBits n d).length = n := (List.length_map _).trans (encode_length _ _ _ _)
  have H := runMachine ds [] out
  rw [dn] at H
  obtain ⟨w,vs,V,_,_,_,_,_,VV⟩ := paid_add n a x p hp ha hx [] out
  have eqv : vs = v := congrArg Prod.snd (V.symm.trans H)
  have D : represented id (canonicalBits n d) = d := by
    unfold canonicalBits
    rw [represented_map]
    exact (encode_read n d 0 0 (Nat.lt_trans hd hp) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  exact sameBits (vn.trans L.symm) ((eqv ▸ VV).trans D.symm)

private theorem canonicalY (n a x p : Nat) :
    canonicalBits n x = (encode n a x p).map Digit.y := by
  unfold canonicalBits
  rw [← encoded_left n x x p,diagonalEncode,fixedY n x a x p]

theorem framedCycleNext (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen : List Bool) (b : Bool) (tail : List Bool)
    (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    nextCycle n (cycleFrameAt q n a x p pa py po pm seen (b::tail)) =
      cycleFrameAt q.next n ((a+bitN b*x)%p) ((x+x)%p) p
        po ((canonicalBits n a).reverse++pa) ((canonicalBits n x).reverse++py) pm (b::seen) tail := by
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
  have P : bitN b*x < p := by
    cases b with
    | false => simpa [bitN] using (show 0 < p by omega)
    | true => simpa [bitN] using hx
  have av : ar = canonicalBits n ((a+bitN b*x)%p) := calcExact n a (bitN b*x) p po hp ha P
  have dv : dr = canonicalBits n ((x+x)%p) := calcExact n x x p ap hp hx hx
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
  unfold nextCycle framedCycleStages
  rw [wa]
  let hs := handoffStart sa.cells ⟨ar.reverse++po,[]⟩ ⟨(ds.map Digit.y).reverse++py,[]⟩
      ⟨(ds.map Digit.p).reverse++pm,[]⟩
  let build := fun (arun : Handoff) =>
    let d := execute doubleTick (5*n+5) (handoffDouble arun ⟨ap,[]⟩)
    let rr := execute doubleRouteTick (n+2) (routeDouble d.1)
    CycleFrame.mk q.next (issuePhysical q ⟨rr.1.power,d.1.source,arun.acc⟩)
      rr.1.modulus ⟨b::seen,tail⟩ rr.1.left rr.1.here
  change build (execute handoffTick (n+2) hs).1 = _
  rw [show execute handoffTick (n+2) hs = (ha,[]) from A]
  change build ha = _
  unfold build
  rw [wm,D]
  change CycleFrame.mk q.next (issuePhysical q
     ⟨(execute doubleRouteTick (n+2) (routeDouble m)).1.power,m.source,ha.acc⟩)
     (execute doubleRouteTick (n+2) (routeDouble m)).1.modulus ⟨b::seen,tail⟩
     (execute doubleRouteTick (n+2) (routeDouble m)).1.left
     (execute doubleRouteTick (n+2) (routeDouble m)).1.here = _
  rw [Z',← rotate_issue q ⟨⟨ap,dr⟩,m.source,ha.acc⟩]
  let a' := (a+bitN b*x)%p
  let x' := (x+x)%p
  have P' : dd.map Digit.p = (encode n a' x' p).map Digit.p := fixedP n x a' x x' p
  have YA : dd.map Digit.y = canonicalBits n x := (canonicalY n x x p).symm
  have AA : ds.map Digit.x = canonicalBits n a := encoded_left n a x p
  have A' : ar = (encode n a' x' p).map Digit.x := av.trans (encoded_left n a' x' p).symm
  have Y' : dr = (encode n a' x' p).map Digit.y := dv.trans (canonicalY n a' x' p)
  unfold cycleFrameAt
  change CycleFrame.mk q.next (issuePhysical q.next
    ⟨⟨po,ar⟩,⟨ap,dr⟩,⟨(dd.map Digit.y).reverse++py,[]⟩⟩)
    ⟨pm,dd.map Digit.p⟩ ⟨b::seen,tail⟩ [.start] [] = _
  rw [A',Y',P',YA]
  unfold ap
  rw [AA]


/-- Repeated reference schedule over the same physical frame. The actual
current multiplier overflow/blank position selects whether a stage runs.
The outer staged interpreter is not itself a compiled local transition. -/
def runFramed (n : Nat) : Nat → CycleFrame → CycleFrame
  | 0,s => s
  | k+1,s => match s.multiplier.rest with
      | [] => s
      | _::_ => runFramed n k (nextCycle n s)

def residueFold (p : Nat) : List Bool → Nat → Nat → Nat
  | [],a,_ => a
  | b::tail,a,x => residueFold p tail ((a+bitN b*x)%p) ((x+x)%p)

def prefixFootprint (s : CycleFrame) : Nat :=
  s.tapes.t0.past.length+s.tapes.t1.past.length+s.tapes.t2.past.length

theorem framePrefix (q : TapeRoles) (n a x p : Nat) (pa py po pm seen bits : List Bool) :
    prefixFootprint (cycleFrameAt q n a x p pa py po pm seen bits) =
      pa.length+py.length+po.length := by
  cases q <;> simp only [prefixFootprint,cycleFrameAt,issuePhysical] <;> omega

/-- All (2n) writes per processed bit append new positions on the three
physical data tapes. No prefix is truncated or recycled by this scheme. -/
theorem runFramed_exact (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen bits : List Bool) (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    let r := runFramed n bits.length (cycleFrameAt q n a x p pa py po pm seen bits)
    represented id (selectRoles r.roles r.tapes).t0.rest = residueFold p bits a x ∧
    r.multiplier.past = bits.reverse++seen ∧ r.multiplier.rest = [] ∧
    r.left = [.start] ∧ r.here = [] ∧
    prefixFootprint r = pa.length+py.length+po.length+2*n*bits.length := by
  induction bits generalizing q a x pa py po seen with
  | nil =>
    simp only [List.length_nil,runFramed,cycleFrameAt,select_issue,residueFold,
      represented_map,List.reverse_nil,List.nil_append,Nat.mul_zero,Nat.add_zero]
    have V := (encode_read n a x p (Nat.lt_trans ha hp) (Nat.lt_trans hx hp) hp).1
    have P := framePrefix q n a x p pa py po pm seen []
    exact ⟨V,True.intro,True.intro,True.intro,True.intro,P⟩
  | cons b tail ih =>
    let d := (a+bitN b*x)%p
    let y := (x+x)%p
    have dp : d < p := Nat.mod_lt _ (by omega)
    have yp : y < p := Nat.mod_lt _ (by omega)
    have X := framedCycleNext q n a x p pa py po pm seen b tail hp ha hx
    have C := ih q.next d y po ((canonicalBits n a).reverse++pa)
      ((canonicalBits n x).reverse++py) (b::seen) dp yp
    have Run : runFramed n (b::tail).length (cycleFrameAt q n a x p pa py po pm seen (b::tail)) =
        runFramed n tail.length (nextCycle n (cycleFrameAt q n a x p pa py po pm seen (b::tail))) := rfl
    rw [Run,X]
    obtain ⟨val,past,rest,l,r,foot⟩ := C
    refine ⟨val,?_,rest,l,r,?_⟩
    · rw [past]
      simp [List.reverse_cons,List.append_assoc]
    · rw [foot,List.length_cons,Nat.mul_succ]
      simp only [List.length_append,List.length_reverse,canonicalBits,List.length_map,encode_length]
      omega


/-- The four real local subtraces are charged individually on their actual
start and terminal states. No stationary phase tick is credited here. -/
theorem framedStageReceipts (n : Nat) (s : CycleFrame) :
    let (a,ar,d,dr) := framedCycleStages n s
    ChargedSegment bitTick (framedBitView s) a.1 a.2 (5*n+6) ∧
    ChargedSegment handoffTick (handoffFrom a.1) ar.1 ar.2 (n+2) ∧
    ChargedSegment doubleTick (handoffDouble ar.1 a.1.adder.x) d.1 d.2 (5*n+5) ∧
    ChargedSegment doubleRouteTick (routeDouble d.1) dr.1 dr.2 (n+2) := by
  exact ⟨⟨_,Nat.le_refl _,rfl⟩,⟨_,Nat.le_refl _,rfl⟩,⟨_,Nat.le_refl _,rfl⟩,⟨_,Nat.le_refl _,rfl⟩⟩

/-- The arithmetic/rewind local subtraces alone. This is not a compiled
interphase control, data layout preparation, or output extraction charge. -/
theorem framed_local_debit (n : Nat) :
    (5*n+6)+(n+2)+(5*n+5)+(n+2) = 12*n+15 := by omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example :
    let s := cycleFrameAt .abc 3 3 6 7 [true] [false,true] [false,true] [false] [true] [true,true]
    let r := runFramed 3 2 s
    r.tapes.t0.past = [true,false,true,false,true,true,true] ∧ r.tapes.t0.rest = [] ∧
    r.tapes.t1.past = [true,true,false,false,true] ∧ r.tapes.t1.rest = [false,false,false] ∧
    r.tapes.t2.past = [false,true,false,false,true] ∧ r.tapes.t2.rest = [true,true,false] ∧
    r.multiplier.past = [true,true,true] ∧ r.multiplier.rest = [] ∧
    r.modulus.past = [false] ∧ r.modulus.rest = [true,true,true] ∧
    prefixFootprint r = 17 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example :
    let s := cycleFrameAt .bca 2 0 1 2 [true] [false] [true,false] [true] [] [true,true]
    let r := runFramed 2 2 s
    (selectRoles r.roles r.tapes).t0.rest = [true,false] ∧
    (selectRoles r.roles r.tapes).t1.rest = [false,false] ∧
    r.multiplier.past = [true,true] ∧ prefixFootprint r = 12 := by decide

end PrimeFieldTapeLedger.ReducedAddTape
