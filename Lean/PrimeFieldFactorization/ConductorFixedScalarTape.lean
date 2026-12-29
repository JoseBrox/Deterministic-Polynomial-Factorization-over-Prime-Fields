import PrimeFieldFactorization.ConductorScalarSymbolTape

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorFixedScalarTape
open ResultReissue (PowerState powerTick exponentFold powerBudget)
open ConductorScalarSymbolTape (Mount Snap)

structure Lane where
  role : TapeRoles
  (accPast rootPast outPast modPast coeffPast : List Bool)
  power : Mount

structure Pending where
  frame : CycleFrame
  exponent : WordHead

structure PairPending where
  left : Pending
  right : Pending

structure Saved where
  left : CycleFrame
  right : CycleFrame

def affineSlot (r : CycleFrame) : WordHead := (selectRoles r.roles r.tapes).t0

def putRoot (r : CycleFrame) (h : WordHead) : CycleFrame :=
  {r with tapes := issuePhysical r.roles {selectRoles r.roles r.tapes with t1 := h}}

/-- Move the sole live result head; preserve all inactive tapes and
their cursors in the unselected portion of its old physical frame. -/
def clearAffine (r : CycleFrame) : CycleFrame :=
  {r with tapes := issuePhysical r.roles {selectRoles r.roles r.tapes with t0 := ⟨[],[]⟩}}

def Pending.arm (s : Pending) (value : WordHead) : PowerState :=
  .scan s.frame value s.exponent

inductive State where
  | entry (negative : Bool) (rootL rootR : WordHead) (l r : CycleFrame) (p : PairPending)
  | affineL (l : MultiplierState) (r : CycleFrame) (p : PairPending)
  | affineR (l : CycleFrame) (r : MultiplierState) (p : PairPending)
  | powerL (save : Saved) (l r : PowerState)
  | powerR (save : Saved) (l : Snap) (r : PowerState)
  | done (save : Saved) (l r : Snap)

/-- The literal mounted sign selects the two genuine root cursors.
The affine calls compute a+b*root via the closed multiplier, not a
precomputed scalar. Their finished accumulator heads go directly into
the modular powers; no re-encoding or copied live result is retained. -/
def tick : State → State × List Bool
  | .entry neg u v l r p =>
    let lh := if neg then v else u
    let rh := if neg then u else v
    (.affineL (.boundary (putRoot l lh)) (putRoot r rh) p,[])
  | .affineL (.halted l) r p => (.affineR l (.boundary r) p,[])
  | .affineL l r p => (.affineL (multiplierTick l).1 r p,[])
  | .affineR l (.halted r) p =>
    (.powerL ⟨clearAffine l,clearAffine r⟩ (p.left.arm (affineSlot l)) (p.right.arm (affineSlot r)),[])
  | .affineR l r p => (.affineR l (multiplierTick r).1 p,[])
  | .powerL save (.done r b e) p => (.powerR save ⟨r,b,e⟩ p,[])
  | .powerL save l r => (.powerL save (powerTick l).1 r,[])
  | .powerR save l (.done r b e) => (.done save l ⟨r,b,e⟩,[])
  | .powerR save l r => (.powerR save l (powerTick r).1,[])
  | s@(.done _ _ _) => (s,[])

private def laneFrame (l : Lane) (n q a b : Nat) : CycleFrame :=
  putRoot (cycleFrameAt l.role n a 0 q l.accPast [] l.outPast l.modPast l.coeffPast (canonicalBits n b)) ⟨[],[]⟩

private def pending (u : Mount) (n q : Nat) (bs : List Bool) : Pending :=
  ⟨cycleFrameAt u.role n 1 0 q u.pa u.py u.po u.pm u.seen [],⟨u.ep,bs⟩⟩

/-- Site roots, reduced input coefficients, sign, and the unsigned
exponent bits are literal mounted input; affine values are not inputs. -/
def mounted (l r : Lane) (n q a b x y : Nat) (neg : Bool) (bs : List Bool) : State :=
  .entry neg ⟨l.rootPast,canonicalBits n x⟩ ⟨r.rootPast,canonicalBits n y⟩
    (laneFrame l n q a b) (laneFrame r n q a b) ⟨pending l.power n q bs,pending r.power n q bs⟩

private theorem eqY (n a x p : Nat) : canonicalBits n x = (encode n a x p).map Digit.y := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih =>
    simp only [canonicalBits,encode,List.map_cons,List.cons.injEq,true_and]
    exact ih _ _ _

private theorem eqX (n a x p : Nat) : canonicalBits n a = (encode n a x p).map Digit.x := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih =>
    simp only [canonicalBits,encode,List.map_cons,List.cons.injEq,true_and]
    exact ih _ _ _

private theorem eqP (n a x y p : Nat) : (encode n a x p).map Digit.p = (encode n a y p).map Digit.p := by
  induction n generalizing a x y p with
  | zero => rfl
  | succ n ih =>
    simp only [encode,List.map_cons,List.cons.injEq,true_and]
    exact ih _ _ _ _

private theorem root_mount (l : Lane) (n q a b x : Nat) (xp : List Bool) :
    putRoot (laneFrame l n q a b) ⟨xp,canonicalBits n x⟩ =
      cycleFrameAt l.role n a x q l.accPast xp l.outPast l.modPast l.coeffPast (canonicalBits n b) := by
  simp only [laneFrame,putRoot,cycleFrameAt,select_issue,← eqX,← eqY,eqP n a 0 x q]

private theorem canonical_val (n a : Nat) (fit : a<2^n) :
    represented id (canonicalBits n a)=a := by
  simpa only [canonicalBits,represented_map,id_eq] using
    (encode_read n a 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem acc_width (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen bits : List Bool) (hp : p<2^n) (ha : a<p) (hx : x<p) :
    let r := runFramed n bits.length (cycleFrameAt q n a x p pa py po pm seen bits)
    (affineSlot r).rest.length=n := by
  induction bits generalizing q a x pa py po seen with
  | nil => simp [affineSlot,runFramed,cycleFrameAt,select_issue,encode_length]
  | cons b bs ih =>
    change (affineSlot (runFramed n bs.length (nextCycle n
      (cycleFrameAt q n a x p pa py po pm seen (b::bs))))).rest.length=n
    rw [framedCycleNext q n a x p pa py po pm seen b bs hp ha hx]
    exact ih _ _ _ _ _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

private theorem affine_value (p a x : Nat) (bs : List Bool) (ha : a<p) :
    residueFold p bs a x=(a+x*represented id bs)%p := by
  induction bs generalizing a x with
  | nil => simp [residueFold,represented,Nat.mod_eq_of_lt ha]
  | cons b bs ih =>
    let v := represented id bs
    have hl : (a+bitN b*x)%p<p := Nat.mod_lt _ (by omega)
    rw [residueFold,ih _ _ hl,Nat.mod_add_mod]
    change (a+bitN b*x + ((x+x)%p)*v)%p = (a+x*(bitN b+2*v))%p
    rw [Nat.add_mod_eq_add_mod_left (a+bitN b*x) (Nat.mod_mul_mod (x+x) v p)]
    have E : x*(bitN b+2*v)=bitN b*x+(x+x)*v := by
      rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_two,Nat.mul_comm x (bitN b)]
    rw [E,Nat.add_assoc]

def affineCost (n : Nat) := (12*n+20)*n+1

/-- Actual halted affine workspace, prior to lending its live result
head to powering. The modulus, multiplier archive and finite roles are
those left by the existing multiplier, not new mount parameters. -/
def HaltedAffine (r : CycleFrame) (n q : Nat) : Prop :=
  ∃ (roles : TapeRoles) (a x : Nat) (pa py po pm seen : List Bool), a<q ∧ x<q ∧
    r=cycleFrameAt roles n a x q pa py po pm seen []

def AffineHeld (r : CycleFrame) (base : WordHead) (n q : Nat) : Prop :=
  ∃ s : CycleFrame, HaltedAffine s n q ∧ r=clearAffine s ∧ base=affineSlot s

private theorem finished_affine (r : TapeRoles) (n q a x : Nat)
    (pa py po pm seen bits : List Bool) (hq : q<2^n) (ha : a<q) (hx : x<q) :
    HaltedAffine (runFramed n bits.length (cycleFrameAt r n a x q pa py po pm seen bits)) n q := by
  induction bits generalizing r a x pa py po seen with
  | nil => exact ⟨r,a,x,pa,py,po,pm,seen,ha,hx,rfl⟩
  | cons b bs ih =>
    have hp : 0<q := by omega
    change HaltedAffine (runFramed n bs.length (nextCycle n
      (cycleFrameAt r n a x q pa py po pm seen (b::bs)))) n q
    rw [framedCycleNext r n a x q pa py po pm seen b bs hq ha hx]
    exact ih r.next _ _ po ((canonicalBits n a).reverse++pa)
      ((canonicalBits n x).reverse++py) (b::seen) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)

/-- The actual closed affine multiplier from arbitrary live words and
past prefixes, preserving its exact halted-bank interface. -/
theorem mounted_affine_ready (role : TapeRoles) (n q a b x : Nat)
    (pa px po pm seen : List Bool) (hq : q<2^n) (ha : a<q) (hb : b<q) (hx : x<q) :
    ∃ r : CycleFrame, (affineSlot r).rest=canonicalBits n ((a+x*b)%q) ∧ HaltedAffine r n q ∧
      ∃ (k : Nat), k ≤ affineCost n ∧ ∃ out,
        execute multiplierTick k (.boundary (cycleFrameAt role n a x q pa px po pm seen (canonicalBits n b))) =
          (.halted r,out) := by
  let bs := canonicalBits n b
  let init := cycleFrameAt role n a x q pa px po pm seen bs
  let r := runFramed n bs.length init
  have Bl : bs.length=n := by simp [bs,canonicalBits,encode_length]
  have Bv : represented id bs=b := canonical_val n b (Nat.lt_trans hb hq)
  obtain ⟨k,hk,out,E⟩ := closedMultiplier role n a x q pa px po pm seen bs hq ha hx
  have R := (runFramed_exact role n a x q pa px po pm seen bs hq ha hx).1
  change represented id (affineSlot r).rest=residueFold q bs a x at R
  rw [affine_value q a x bs ha,Bv] at R
  have W := acc_width role n a x q pa px po pm seen bs hq ha hx
  have Y : (affineSlot r).rest=canonicalBits n ((a+x*b)%q) := by
    apply sameBits
    · simpa only [canonicalBits,List.length_map,encode_length] using W
    · exact R.trans (canonical_val _ _ (Nat.lt_trans (Nat.mod_lt _ (by omega)) hq)).symm
  have cost : k≤affineCost n := by simpa only [affineCost,Bl] using hk
  exact ⟨r,Y,finished_affine role n q a x pa px po pm seen bs hq ha hx,k,cost,out,E⟩

private theorem affine_run (l : Lane) (n q a b x : Nat) (xp : List Bool)
    (hq : q<2^n) (ha : a<q) (hb : b<q) (hx : x<q) :
    ∃ r : CycleFrame, (affineSlot r).rest=canonicalBits n ((a+x*b)%q) ∧ HaltedAffine r n q ∧
      ∃ (k : Nat), k ≤ affineCost n ∧ ∃ out,
        execute multiplierTick k (.boundary (putRoot (laneFrame l n q a b) ⟨xp,canonicalBits n x⟩)) =
          (.halted r,out) := by
  rw [root_mount]
  exact mounted_affine_ready l.role n q a b x l.accPast xp l.outPast l.modPast l.coeffPast hq ha hb hx

private theorem phase {A : Type} (f : A → A × List Bool) (wrap next : A → State)
    (done : A → Bool)
    (idle : ∀ a, done a=true → f a=(a,[]))
    (go : ∀ a, done a=false → tick (wrap a)=(wrap (f a).1,[]))
    (stop : ∀ a, done a=true → tick (wrap a)=(next a,[]))
    (a z : A) (n : Nat) (H : (execute f n a).1=z) (Z : done z=true) :
    ChargedSegment tick (wrap a) (next z) [] (n+1) := by
  induction n generalizing a with
  | zero =>
    change a=z at H
    subst a
    exact ⟨1,Nat.le_refl _,by simp [execute,stop z Z]⟩
  | succ n ih =>
    cases K : done a with
    | true =>
      have P (j : Nat) : execute f j a=(a,[]) := by
        induction j with
        | zero => rfl
        | succ j ih' => simp only [execute.eq_2,idle a K,ih',List.nil_append]
      rw [P] at H
      change a=z at H
      subst a
      exact ⟨1,by omega,by simp [execute,stop z Z]⟩
    | false =>
      rw [execute.eq_2] at H
      have N : (execute f n (f a).1).1=z := H
      obtain ⟨j,hj,E⟩ := ih _ N
      exact ⟨j+1,by omega,by simp only [execute.eq_2,go a K,E,List.nil_append]⟩

private def endedMul : MultiplierState → Bool
  | .halted _ => true
  | _ => false

private def endedPow : PowerState → Bool
  | .done _ _ _ => true
  | _ => false

private def nextAffineL (r : CycleFrame) (p : PairPending) : MultiplierState → State
  | .halted l => .affineR l (.boundary r) p
  | l => .affineL l r p

private def nextAffineR (l : CycleFrame) (p : PairPending) : MultiplierState → State
  | .halted r =>
    .powerL ⟨clearAffine l,clearAffine r⟩ (p.left.arm (affineSlot l)) (p.right.arm (affineSlot r))
  | r => .affineR l r p

private def nextPowerL (save : Saved) (s : PowerState) : PowerState → State
  | .done r b e => .powerR save ⟨r,b,e⟩ s
  | l => .powerL save l s

private def nextPowerR (save : Saved) (l : Snap) : PowerState → State
  | .done r b e => .done save l ⟨r,b,e⟩
  | r => .powerR save l r

private theorem more {a b : State} {n m : Nat} (H : ChargedSegment tick a b [] n) (N : n≤m) :
    ChargedSegment tick a b [] m := by
  obtain ⟨k,hk,E⟩ := H
  exact ⟨k,Nat.le_trans hk N,E⟩

def cost (n : Nat) (bs : List Bool) :=
  1+(affineCost n+1)+(affineCost n+1)+(powerBudget n bs+1)+(powerBudget n bs+1)

/-- Actual halted powering layout. Its companion need not be zero;
all three physical roles, the live modulus and scratch anchor remain. -/
def ReadyPower (s : Snap) (n q : Nat) : Prop :=
  ∃ (r : TapeRoles) (a x : Nat) (pa py po pm seen : List Bool), a<q ∧ x<q ∧
    s.frame=cycleFrameAt r n a x q pa py po pm seen [] ∧ s.exponent.rest=[]

/-- The arithmetic accepts an arbitrary reduced companion; a fresh
zero companion is therefore not a precondition for reusing a bank. -/
theorem mounted_power_ready (r : TapeRoles) (n q x y : Nat)
    (pa py po pm seen ep bs : List Bool) (base : WordHead) (B : base.rest=canonicalBits n y)
    (hq : q<2^n) (qbig : 1<q) (hx : x<q) (hy : y<q) :
    ∃ (s : Snap) (out : List Bool), ReadyPower s n q ∧
      s.word.rest=canonicalBits n (y^(exponentFold bs 0)%q) ∧ s.base=base ∧ s.exponent=⟨bs.reverse++ep,[]⟩ ∧
      ChargedSegment powerTick (.scan (cycleFrameAt r n 1 x q pa py po pm seen []) base ⟨ep,bs⟩)
        (.done s.frame s.base s.exponent) out (powerBudget n bs) := by
  have W : base=⟨base.past,canonicalBits n y⟩ := by cases base; simp_all
  obtain ⟨z,u,p₀,p₁,p₂,se,o,hu,E⟩ := ResultReissue.mounted_power r n 1 x q y
    pa py po pm seen base.past ep bs hq qbig hx hy
  have V : ResultReissue.valueFold q y bs 1=y^(exponentFold bs 0)%q := by
    have H : y^0%q=1 := by rw [Nat.pow_zero,Nat.mod_eq_of_lt qbig]
    rw [← H,ResultReissue.valueFold_pow]
  rw [V,← W] at E
  let a := y^(exponentFold bs 0)%q
  let s : Snap := ⟨cycleFrameAt z n a u q p₀ p₁ p₂ pm se [],base,⟨bs.reverse++ep,[]⟩⟩
  have R : ReadyPower s n q := ⟨z,a,u,p₀,p₁,p₂,pm,se,Nat.mod_lt _ (by omega),hu,rfl,rfl⟩
  refine ⟨s,o,R,?_,rfl,rfl,E⟩
  simp only [s,a,ConductorScalarSymbolTape.Snap.word,cycleFrameAt,select_issue,← eqX]

/-- Complete exact fixed-packet kernel. The sign physically selects
orientation, both affine values are genuine live outputs, and both
powers use those heads as their bases. The terminal heads themselves
are canonical words, with arbitrary unchanged physical left prefixes. -/
theorem signed_packet_workspaces (l r : Lane) (n q a b x y : Nat) (neg : Bool) (bs : List Bool)
    (hq : q<2^n) (qbig : 1<q) (ha : a<q) (hb : b<q) (hx : x<q) (hy : y<q) :
    let x' := if neg then y else x
    let y' := if neg then x else y
    let X := ((a+x'*b)%q)^(exponentFold bs 0)%q
    let Y := ((a+y'*b)%q)^(exponentFold bs 0)%q
    ∃ save L R, L.word.rest=canonicalBits n X ∧ R.word.rest=canonicalBits n Y ∧
      ReadyPower L n q ∧ ReadyPower R n q ∧
      AffineHeld save.left L.base n q ∧ AffineHeld save.right R.base n q ∧
      ChargedSegment tick (mounted l r n q a b x y neg bs) (.done save L R) [] (cost n bs) := by
  let lx := if neg then y else x
  let rx := if neg then x else y
  let lp := if neg then r.rootPast else l.rootPast
  let rp := if neg then l.rootPast else r.rootPast
  have hlo : lx<q := by cases neg <;> assumption
  have hro : rx<q := by cases neg <;> assumption
  let lf := putRoot (laneFrame l n q a b) ⟨lp,canonicalBits n lx⟩
  let rf := putRoot (laneFrame r n q a b) ⟨rp,canonicalBits n rx⟩
  let p : PairPending := ⟨pending l.power n q bs,pending r.power n q bs⟩
  have C : ChargedSegment tick (mounted l r n q a b x y neg bs) (.affineL (.boundary lf) rf p) [] 1 :=
    ⟨1,Nat.le_refl _,by cases neg <;> rfl⟩
  obtain ⟨al,alHead,alReady,i,hi,_,I⟩ := affine_run l n q a b lx lp hq ha hb hlo
  obtain ⟨ar,arHead,arReady,j,hj,_,J⟩ := affine_run r n q a b rx rp hq ha hb hro
  have L := phase multiplierTick (.affineL · rf p) (nextAffineL rf p) endedMul
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (.boundary lf) (.halted al) i (congrArg Prod.fst I) rfl
  have R := phase multiplierTick (.affineR al · p) (nextAffineR al p) endedMul
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (.boundary rf) (.halted ar) j (congrArg Prod.fst J) rfl
  let sav : Saved := ⟨clearAffine al,clearAffine ar⟩
  let pl := p.left.arm (affineSlot al)
  let pr := p.right.arm (affineSlot ar)
  have L' : ChargedSegment tick (.affineL (.boundary lf) rf p) (.affineR al (.boundary rf) p) [] (affineCost n+1) :=
    more L (by omega)
  have R' : ChargedSegment tick (.affineR al (.boundary rf) p) (.powerL sav pl pr) [] (affineCost n+1) :=
    more R (by omega)
  let A := (a+lx*b)%q
  let B := (a+rx*b)%q
  let pu := l.power
  let pv := r.power
  obtain ⟨sl,_,slReady,wl,slBase,_,HL⟩ := mounted_power_ready pu.role n q 0 A pu.pa pu.py pu.po pu.pm pu.seen
    pu.ep bs (affineSlot al) alHead hq qbig (by omega) (Nat.mod_lt _ (by omega))
  obtain ⟨sr,_,srReady,wr,srBase,_,HR⟩ := mounted_power_ready pv.role n q 0 B pv.pa pv.py pv.po pv.pm pv.seen
    pv.ep bs (affineSlot ar) arHead hq qbig (by omega) (Nat.mod_lt _ (by omega))
  obtain ⟨i',hi',F⟩ := HL
  obtain ⟨j',hj',G⟩ := HR
  have U := phase powerTick (.powerL sav · pr) (nextPowerL sav pr) endedPow
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    pl (.done sl.frame sl.base sl.exponent) i' (congrArg Prod.fst F) rfl
  have V := phase powerTick (.powerR sav sl ·) (nextPowerR sav sl) endedPow
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    pr (.done sr.frame sr.base sr.exponent) j' (congrArg Prod.fst G) rfl
  have U' : ChargedSegment tick (.powerL sav pl pr) (.powerR sav sl pr) [] (powerBudget n bs+1) :=
    more U (by omega)
  have V' : ChargedSegment tick (.powerR sav sl pr) (.done sav sl sr) [] (powerBudget n bs+1) :=
    more V (by omega)
  exact ⟨sav,sl,sr,wl,wr,slReady,srReady,⟨al,alReady,rfl,slBase⟩,⟨ar,arReady,rfl,srBase⟩,
    ((((C.join L').join R').join U').join V')⟩

theorem signed_packet_ready (l r : Lane) (n q a b x y : Nat) (neg : Bool) (bs : List Bool)
    (hq : q<2^n) (qbig : 1<q) (ha : a<q) (hb : b<q) (hx : x<q) (hy : y<q) :
    let x' := if neg then y else x
    let y' := if neg then x else y
    let X := ((a+x'*b)%q)^(exponentFold bs 0)%q
    let Y := ((a+y'*b)%q)^(exponentFold bs 0)%q
    ∃ save L R, L.word.rest=canonicalBits n X ∧ R.word.rest=canonicalBits n Y ∧
      ReadyPower L n q ∧ ReadyPower R n q ∧
      ChargedSegment tick (mounted l r n q a b x y neg bs) (.done save L R) [] (cost n bs) := by
  obtain ⟨s,u,v,U,V,UL,VR,_,_,E⟩ := signed_packet_workspaces l r n q a b x y neg bs hq qbig ha hb hx hy
  exact ⟨s,u,v,U,V,UL,VR,E⟩

theorem signed_packet (l r : Lane) (n q a b x y : Nat) (neg : Bool) (bs : List Bool)
    (hq : q<2^n) (qbig : 1<q) (ha : a<q) (hb : b<q) (hx : x<q) (hy : y<q) :
    let x' := if neg then y else x
    let y' := if neg then x else y
    let X := ((a+x'*b)%q)^(exponentFold bs 0)%q
    let Y := ((a+y'*b)%q)^(exponentFold bs 0)%q
    ∃ save L R, L.word.rest=canonicalBits n X ∧ R.word.rest=canonicalBits n Y ∧
      ChargedSegment tick (mounted l r n q a b x y neg bs) (.done save L R) [] (cost n bs) := by
  obtain ⟨s,u,v,U,V,_,_,E⟩ := signed_packet_ready l r n q a b x y neg bs hq qbig ha hb hx hy
  exact ⟨s,u,v,U,V,E⟩

/-- The selected product bank comes with a real zero accumulator and
modulus. Its two other operand ports begin blank; no operand tape is
discarded when the controller selects ownership of the live inputs. -/
def productShell (l : Lane) (n q : Nat) : CycleFrame :=
  {laneFrame l n q 0 0 with multiplier := ⟨[],[]⟩}

def issueProduct (s : CycleFrame) (acc factor : WordHead) : CycleFrame :=
  {putRoot s factor with multiplier := acc}

private theorem product_eq (l : Lane) (n q x y : Nat) (acc factor : WordHead)
    (X : acc.rest=canonicalBits n x) (Y : factor.rest=canonicalBits n y) :
    issueProduct (productShell l n q) acc factor =
      cycleFrameAt l.role n 0 y q l.accPast factor.past l.outPast l.modPast acc.past (canonicalBits n x) := by
  cases acc
  cases factor
  simp_all [issueProduct,productShell,laneFrame,putRoot,cycleFrameAt,select_issue,← eqX,← eqY,eqP n 0 0 y q]

/-- The mounted product, retaining the already-proved returned ruler fence. -/
theorem attached_product_with_ruler (l : Lane) (n q x y : Nat) (acc factor : WordHead)
    (qfit : q<2^n) (hx : x<q) (hy : y<q)
    (X : acc.rest=canonicalBits n x) (Y : factor.rest=canonicalBits n y) :
    ∃ r : CycleFrame, (affineSlot r).rest=canonicalBits n ((x*y)%q) ∧
      r.multiplier.past=acc.rest.reverse++acc.past ∧ r.multiplier.rest=[] ∧
      ∃ (k : Nat), k≤affineCost n ∧ ∃ out,
        execute multiplierTick k (.boundary (issueProduct (productShell l n q) acc factor)) =
          (.halted r,out) ∧ r.left = [.start] ∧ r.here = [] := by
  let bs := canonicalBits n x
  let s := cycleFrameAt l.role n 0 y q l.accPast factor.past l.outPast l.modPast acc.past bs
  let r := runFramed n bs.length s
  have Bl : bs.length=n := by simp [bs,canonicalBits,encode_length]
  have Bv : represented id bs=x := canonical_val _ _ (Nat.lt_trans hx qfit)
  have qpos : 0<q := by omega
  obtain ⟨k,hk,out,E⟩ :=
    closedMultiplier l.role n 0 y q l.accPast factor.past l.outPast l.modPast acc.past bs qfit qpos hy
  obtain ⟨V,HP,HR,RL,RR,_⟩ :=
    runFramed_exact l.role n 0 y q l.accPast factor.past l.outPast l.modPast acc.past bs qfit qpos hy
  change represented id (affineSlot r).rest=residueFold q bs 0 y at V
  rw [affine_value q 0 y bs qpos,Bv,Nat.zero_add,Nat.mul_comm y x] at V
  have W := acc_width l.role n 0 y q l.accPast factor.past l.outPast l.modPast acc.past bs qfit qpos hy
  have M : (affineSlot r).rest=canonicalBits n ((x*y)%q) := by
    apply sameBits
    · simpa only [canonicalBits,List.length_map,encode_length] using W
    · exact V.trans (canonical_val _ _ (Nat.lt_trans (Nat.mod_lt _ qpos) qfit)).symm
  have cost : k≤affineCost n := by simpa only [affineCost,Bl] using hk
  have E' : execute multiplierTick k (.boundary (issueProduct (productShell l n q) acc factor)) =
      (.halted r,out) := by
    rw [product_eq l n q x y acc factor X Y]
    exact E
  exact ⟨r,M,by simpa only [X] using HP,HR,k,cost,out,E',RL,RR⟩

/-- Multiplication of the actual two incoming mounted heads, using the
closed modular multiplier and a real zero bank. The old accumulator's
read cursor is retained as the consumed multiplier word; its old prefix
is not reset. No encoded product appears on input. -/
theorem attached_product (l : Lane) (n q x y : Nat) (acc factor : WordHead)
    (qfit : q<2^n) (hx : x<q) (hy : y<q)
    (X : acc.rest=canonicalBits n x) (Y : factor.rest=canonicalBits n y) :
    ∃ r : CycleFrame, (affineSlot r).rest=canonicalBits n ((x*y)%q) ∧
      r.multiplier.past=acc.rest.reverse++acc.past ∧ r.multiplier.rest=[] ∧
      ∃ (k : Nat), k≤affineCost n ∧ ∃ out,
        execute multiplierTick k (.boundary (issueProduct (productShell l n q) acc factor)) =
          (.halted r,out) := by
  obtain ⟨r,V,HP,HR,k,hk,out,E,_,_⟩ :=
    attached_product_with_ruler l n q x y acc factor qfit hx hy X Y
  exact ⟨r,V,HP,HR,k,hk,out,E⟩

/-- Dormant affine workspace with its two coefficient ports empty.
Roots have their own distinct heads, pending the actual sign selection. -/
structure CoefficientPorts where
  negative : Bool
  rootL : WordHead
  rootR : WordHead
  l : CycleFrame
  r : CycleFrame
  powers : PairPending

private def emptyCoefficients (l : Lane) (n q : Nat) : CycleFrame :=
  {clearAffine (laneFrame l n q 0 0) with multiplier := ⟨[],[]⟩}

def coefficientPorts (l r : Lane) (n q x y : Nat) (neg : Bool) (bs : List Bool) : CoefficientPorts :=
  ⟨neg,⟨l.rootPast,canonicalBits n x⟩,⟨r.rootPast,canonicalBits n y⟩,
    emptyCoefficients l n q,emptyCoefficients r n q,⟨pending l.power n q bs,pending r.power n q bs⟩⟩

private def insertCoefficients (s : CycleFrame) (a b : WordHead) : CycleFrame :=
  {s with tapes := issuePhysical s.roles {selectRoles s.roles s.tapes with t0 := a},multiplier := b}

def CoefficientPorts.attach (p : CoefficientPorts) (aL aR bL bR : WordHead) : State :=
  .entry p.negative p.rootL p.rootR (insertCoefficients p.l aL bL) (insertCoefficients p.r aR bR) p.powers

/-- View the four physically delivered coefficient heads as the
existing evaluator's canonical starting layout. This is a control
handoff, not an encoding or displacement of their tape cells. -/
theorem attach_is_mounted (l r : Lane) (n q a b x y : Nat) (neg : Bool) (bs : List Bool) :
    (coefficientPorts l r n q x y neg bs).attach ⟨l.accPast,canonicalBits n a⟩
      ⟨r.accPast,canonicalBits n a⟩ ⟨l.coeffPast,canonicalBits n b⟩ ⟨r.coeffPast,canonicalBits n b⟩ =
      mounted l r n q a b x y neg bs := by
  simp only [coefficientPorts,CoefficientPorts.attach,emptyCoefficients,insertCoefficients,clearAffine,laneFrame,
    putRoot,mounted,cycleFrameAt,select_issue,← eqX,← eqY]
  have H (a : Nat) : (encode n 0 0 q).map Digit.p = (encode n a 0 q).map Digit.p := by
    induction n generalizing a q with
    | zero => rfl
    | succ n ih =>
      simp only [encode,List.map_cons,List.cons.injEq,true_and,Nat.zero_div]
      exact ih _ _
  rw [← H a]

end PrimeFieldTapeLedger.ReducedAddTape.ConductorFixedScalarTape
