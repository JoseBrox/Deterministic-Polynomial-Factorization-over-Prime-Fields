import PrimeFieldFactorization.ClosedMultiplierLoop
namespace PrimeFieldTapeLedger.ReducedAddTape

inductive ZeroMode where | boot | scan | done
  deriving DecidableEq

structure ZeroBuild where
  mode : ZeroMode
  modWord : WordHead
  zeroPast : List Bool
  left : List Cell
  here : List Cell

/-- Only the current guard/blank is inspected. At the scan frontier the
scratch suffix and zero append suffix are blank. Each populated modulus
cell causes one concrete zero write and one scratch ruler write. -/
def zeroTick (s : ZeroBuild) : ZeroBuild × List Bool :=
  match s.mode with
  | .boot => ({s with mode := .scan,left := .start::s.left},[])
  | .done => (s,[])
  | .scan =>
    match s.modWord.rest with
    | [] => ({s with mode := .done,here := [.stop]},[])
    | p::ps =>
      (⟨.scan,s.modWord.advance p ps,false::s.zeroPast,
          .done ⟨⟨false,false,p⟩,false,false⟩ :: s.left,s.here⟩,[])

def zeroCell (p : Bool) : PairBit := ⟨⟨false,false,p⟩,false,false⟩

theorem zeroScan (ps mp zp : List Bool) (l : List Cell) :
    execute zeroTick (ps.length+1) ⟨.scan,⟨mp,ps⟩,zp,l,[]⟩ =
      (⟨.done,⟨ps.reverse++mp,[]⟩,List.replicate ps.length false++zp,
         ps.reverse.map (Cell.done ∘ zeroCell)++l,[.stop]⟩,[]) := by
  induction ps generalizing mp zp l with
  | nil => rfl
  | cons p ps ih =>
    rw [List.length_cons,execute.eq_2]
    let z : ZeroBuild := ⟨.scan,⟨p::mp,ps⟩,false::zp,.done (zeroCell p)::l,[]⟩
    change (let t := execute zeroTick (ps.length+1) z; (t.1,t.2)) = _
    have T := ih (p::mp) (false::zp) (.done (zeroCell p)::l)
    change execute zeroTick (ps.length+1) z = _ at T
    rw [T]
    simp [List.reverse_cons,List.map_append,List.append_assoc,List.replicate_succ']

def zeroInput (ps mp zp : List Bool) : ZeroBuild := ⟨.boot,⟨mp,ps⟩,zp,[],[]⟩

theorem zeroBuildRun (ps mp zp : List Bool) :
    execute zeroTick (ps.length+2) (zeroInput ps mp zp) =
      (⟨.done,⟨ps.reverse++mp,[]⟩,List.replicate ps.length false++zp,
         ps.reverse.map (Cell.done ∘ zeroCell)++[.start],[.stop]⟩,[]) := by
  rw [execute.eq_2]
  exact zeroScan ps mp zp [.start]

def zeroRoute (s : ZeroBuild) : DoubleRoute :=
  ⟨.start,s.left,s.here,⟨s.zeroPast,[]⟩,s.modWord⟩

theorem zeroRouteRun (ps mp zp : List Bool) :
    let a := execute zeroTick (ps.length+2) (zeroInput ps mp zp)
    execute doubleRouteTick (ps.length+2) (zeroRoute a.1) =
      (⟨.ready,[.start],[],⟨zp,List.replicate ps.length false⟩,⟨mp,ps⟩⟩,[]) := by
  rw [zeroBuildRun]
  let s := zeroRoute ⟨.done,⟨ps.reverse++mp,[]⟩,List.replicate ps.length false++zp,
      ps.reverse.map (Cell.done ∘ zeroCell)++[.start],[.stop]⟩
  let cs := ps.map zeroCell
  have H := handoffRun cs (List.replicate ps.length false) ps ps zp mp mp
    (by simp [cs]) (by simp [cs]) (by simp [cs])
  rw [show cs.length = ps.length from List.length_map _] at H
  simp only [List.reverse_replicate] at H
  have K := doubleRouteRun_commutes (ps.length+2) s
  have E : routeGhost s = handoffStart cs
    ⟨List.replicate ps.length false++zp,[]⟩ ⟨ps.reverse++mp,[]⟩ ⟨ps.reverse++mp,[]⟩ := by
    simp only [routeGhost,s,zeroRoute,handoffStart,cs,← List.map_reverse,List.map_map]
  rw [E,H] at K
  exact (congrArg (fun z : Handoff × List Bool =>
    ((⟨z.1.mode,z.1.left,z.1.here,z.1.acc,z.1.modWord⟩ : DoubleRoute),z.2)) K).symm

/-- Four inactive physical ports during zero mounting: existing x and
multiplier-word heads, blank append head, fixed result append head. -/
structure InactiveIO where
  power : WordHead
  multiplier : WordHead
  appendPast : List Bool
  resultPast : List Bool

def mountedFieldIO (u : InactiveIO) (r : DoubleRoute) : CycleFrame :=
  ⟨.abc,⟨r.power,u.power,⟨u.appendPast,[]⟩⟩,r.modulus,u.multiplier,r.left,r.here⟩

def issueAcc (r : CycleFrame) (h : WordHead) : CycleFrame :=
  let v := selectRoles r.roles r.tapes
  {r with tapes := issuePhysical r.roles ⟨h,v.t1,v.t2⟩}

@[simp] theorem issueAcc_roles (r : CycleFrame) (h : WordHead) :
    (issueAcc r h).roles = r.roles := rfl

theorem issueAcc_select (r : CycleFrame) (h : WordHead) :
    selectRoles r.roles (issueAcc r h).tapes =
      ⟨h,(selectRoles r.roles r.tapes).t1,(selectRoles r.roles r.tapes).t2⟩ :=
  select_issue _ _

theorem issueAcc_issue (r : CycleFrame) (h h' : WordHead) :
    issueAcc (issueAcc r h) h' = issueAcc r h' := by
  unfold issueAcc
  simp only [select_issue]

inductive ScalarIOState where
  | mount (z : ZeroBuild) (u : InactiveIO)
  | rewind (z : DoubleRoute) (u : InactiveIO)
  | product (s : MultiplierState) (outPast : List Bool)
  | extract (r : CycleFrame) (outPast : List Bool)
  | finished (r : CycleFrame) (outPast : List Bool)

def productDone : MultiplierState → Bool
  | .halted _ => true
  | _ => false

def productReturn (s : MultiplierState) (out : List Bool) : ScalarIOState :=
  match s with
  | .halted r => .extract r out
  | _ => .product s out

/-- One local transition on the multiplier's six heads and an additional
fixed return append head. At most one read and one append for extraction. -/
def scalarIOTick : ScalarIOState → ScalarIOState × List Bool
  | .mount z u =>
    if z.mode = .done then (.rewind (zeroRoute z) u,[]) else
      let r := zeroTick z
      (.mount r.1 u,r.2)
  | .rewind z u =>
    if z.mode = .ready then (.product (.boundary (mountedFieldIO u z)) u.resultPast,[]) else
      let r := doubleRouteTick z
      (.rewind r.1 u,r.2)
  | .product s out =>
    if productDone s then (productReturn s out,[]) else
      let r := multiplierTick s
      (.product r.1 out,r.2)
  | .extract r out =>
    let h := (selectRoles r.roles r.tapes).t0
    match h.rest with
    | [] => (.finished r out,[])
    | b::tail => (.extract (issueAcc r (h.advance b tail)) (b::out),[b])
  | .finished r out => (.finished r out,[])

theorem extractionRun (r : CycleFrame) (pre bits out : List Bool) :
    execute scalarIOTick (bits.length+1) (.extract (issueAcc r ⟨pre,bits⟩) out) =
      (.finished (issueAcc r ⟨bits.reverse++pre,[]⟩) (bits.reverse++out),bits) := by
  induction bits generalizing pre out with
  | nil => simp [execute,scalarIOTick,issueAcc_select]
  | cons b tail ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [scalarIOTick,issueAcc_roles,issueAcc_select,WordHead.advance,issueAcc_issue,ih]
    simp [List.reverse_cons,List.append_assoc]

theorem physicalIssueSelect (r : CycleFrame) :
    issueAcc r (selectRoles r.roles r.tapes).t0 = r := by
  rcases r with ⟨q,⟨a,y,o⟩,m,b,l,h⟩
  cases q <;> rfl

theorem extractActual (r : CycleFrame) (out : List Bool) :
    let h := (selectRoles r.roles r.tapes).t0
    execute scalarIOTick (h.rest.length+1) (.extract r out) =
      (.finished (issueAcc r ⟨h.rest.reverse++h.past,[]⟩) (h.rest.reverse++out),h.rest) := by
  let h := (selectRoles r.roles r.tapes).t0
  have E : (⟨h.past,h.rest⟩ : WordHead) = h := by cases h; rfl
  have T := extractionRun r h.past h.rest out
  rw [E,physicalIssueSelect] at T
  exact T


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


private theorem zeroIdle (s : ZeroBuild) (h : decide (s.mode = ZeroMode.done) = true) :
    zeroTick s = (s,[]) := by simp [zeroTick,of_decide_eq_true h]

private theorem routeIdle (s : DoubleRoute) (h : decide (s.mode = HandoffMode.ready) = true) :
    doubleRouteTick s = (s,[]) := by simp [doubleRouteTick,of_decide_eq_true h]

private theorem productIdle (s : MultiplierState) (h : productDone s = true) :
    multiplierTick s = (s,[]) := by cases s <;> simp_all [productDone,multiplierTick]

private theorem zerosCanonical (n x p : Nat) :
    (encode n 0 x p).map Digit.x = List.replicate n false := by
  induction n generalizing x p with
  | zero => rfl
  | succ n ih =>
    simp only [encode,List.map_cons,List.replicate_succ]
    rw [show 0/2 = 0 by decide,ih]
    rfl

theorem finalFrameWidth (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen bits : List Bool) (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    let r := runFramed n bits.length (cycleFrameAt q n a x p pa py po pm seen bits)
    (selectRoles r.roles r.tapes).t0.rest.length = n := by
  induction bits generalizing q a x pa py po seen with
  | nil =>
    simp only [List.length_nil,runFramed,cycleFrameAt,select_issue,List.length_map,encode_length]
  | cons b tail ih =>
    let d := (a+bitN b*x)%p
    let y := (x+x)%p
    have dp : d < p := Nat.mod_lt _ (by omega)
    have yp : y < p := Nat.mod_lt _ (by omega)
    let s := cycleFrameAt q n a x p pa py po pm seen (b::tail)
    let t := cycleFrameAt q.next n d y p po ((canonicalBits n a).reverse++pa)
      ((canonicalBits n x).reverse++py) pm (b::seen) tail
    have X : nextCycle n s = t := framedCycleNext q n a x p pa py po pm seen b tail hp ha hx
    let r := runFramed n tail.length (nextCycle n s)
    change (selectRoles r.roles r.tapes).t0.rest.length = n
    unfold r
    rw [X]
    exact ih q.next d y po ((canonicalBits n a).reverse++pa)
      ((canonicalBits n x).reverse++py) (b::seen) dp yp

def scalarIOInput (n x y p : Nat) (pa py po pm seen out : List Bool) : ScalarIOState :=
  let d := encode n 0 x p
  .mount (zeroInput (d.map Digit.p) pm pa)
    ⟨⟨py,d.map Digit.y⟩,⟨seen,canonicalBits n y⟩,po,out⟩

/-- All input words already encoded, contiguous, and positioned. The zero
word and guide delimiters are NOT pre-mounted. All controller stages,
mount writes/rewind, product, and physical result extraction run here. -/
theorem scalarIORun (n x y p : Nat) (pa py po pm seen out : List Bool)
    (hp : p < 2^n) (hx : x < p) (_hy : y < p) :
    let bits := canonicalBits n y
    let r := runFramed n bits.length (cycleFrameAt .abc n 0 x p pa py po pm seen bits)
    let h := (selectRoles r.roles r.tapes).t0
    ∃ k ≤ (12*n+20)*n+3*n+9, ∃ written,
      execute scalarIOTick k (scalarIOInput n x y p pa py po pm seen out) =
        (.finished (issueAcc r ⟨h.rest.reverse++h.past,[]⟩) (h.rest.reverse++out),written) ∧
        h.rest.length = n ∧ represented id h.rest = residueFold p bits 0 x := by
  let d := encode n 0 x p
  let ps := d.map Digit.p
  let bits := canonicalBits n y
  let u : InactiveIO := ⟨⟨py,d.map Digit.y⟩,⟨seen,bits⟩,po,out⟩
  let z := execute zeroTick (n+2) (zeroInput ps pm pa)
  let zr := execute doubleRouteTick (n+2) (zeroRoute z.1)
  have dn : d.length = n := encode_length _ _ _ _
  have pl : ps.length = n := (List.length_map _).trans dn
  have bl : bits.length = n := (List.length_map _).trans (encode_length _ _ _ _)
  have za : z.1.mode = .done := by
    have T := zeroBuildRun ps pm pa
    rw [pl] at T
    exact congrArg (fun r : ZeroBuild × List Bool => r.1.mode) T
  have ZR := zeroRouteRun ps pm pa
  rw [pl] at ZR
  change zr = (⟨.ready,[.start],[],⟨pa,List.replicate n false⟩,⟨pm,ps⟩⟩,[]) at ZR
  have zb : zr.1.mode = .ready := congrArg (fun r : DoubleRoute × List Bool => r.1.mode) ZR
  let start := cycleFrameAt .abc n 0 x p pa py po pm seen bits
  have S : mountedFieldIO u zr.1 = start := by
    rw [ZR]
    simp only [mountedFieldIO,start,cycleFrameAt,issuePhysical,zerosCanonical]
    rfl
  obtain ⟨i,hi,E₁⟩ := untilSwitch zeroTick scalarIOTick
    (fun z => .mount z u) (fun z => .rewind (zeroRoute z) u)
    (fun z => decide (z.mode = .done)) zeroIdle
    (by intro s h; simp [scalarIOTick,of_decide_eq_false h])
    (by intro s h; simp [scalarIOTick,of_decide_eq_true h])
    (n+2) (zeroInput ps pm pa) (by exact decide_eq_true za)
  obtain ⟨j,hj,E₂⟩ := untilSwitch doubleRouteTick scalarIOTick
    (fun z => .rewind z u) (fun z => .product (.boundary (mountedFieldIO u z)) out)
    (fun z => decide (z.mode = .ready)) routeIdle
    (by intro s h; simp [scalarIOTick,of_decide_eq_false h])
    (by intro s h; simp [scalarIOTick,of_decide_eq_true h,u])
    (n+2) (zeroRoute z.1) (by exact decide_eq_true zb)
  change execute scalarIOTick i (scalarIOInput n x y p pa py po pm seen out) =
    (.rewind (zeroRoute z.1) u,z.2) at E₁
  change execute scalarIOTick j (.rewind (zeroRoute z.1) u) =
    (.product (.boundary (mountedFieldIO u zr.1)) out,zr.2) at E₂
  rw [S] at E₂
  let r := runFramed n bits.length start
  let h := (selectRoles r.roles r.tapes).t0
  have ha : 0 < p := by omega
  obtain ⟨k,hk,v,E⟩ := closedMultiplier .abc n 0 x p pa py po pm seen bits hp ha hx
  change execute multiplierTick k (.boundary start) = (.halted r,v) at E
  obtain ⟨l,hl,E₃⟩ := untilSwitch multiplierTick scalarIOTick
    (fun s => .product s out) (fun s => productReturn s out)
    productDone productIdle
    (by intro s h; simp [scalarIOTick,h])
    (by intro s h; simp [scalarIOTick,h])
    k (.boundary start) (by rw [E]; rfl)
  rw [E] at E₃
  have Len : h.rest.length = n := finalFrameWidth .abc n 0 x p pa py po pm seen bits hp ha hx
  have W := extractActual r out
  change execute scalarIOTick (h.rest.length+1) (.extract r out) =
      (.finished (issueAcc r ⟨h.rest.reverse++h.past,[]⟩) (h.rest.reverse++out),h.rest) at W
  rw [Len] at W
  refine ⟨i+(j+(l+(n+1))),?_,z.2++(zr.2++(v++h.rest)),?_,Len,?_⟩
  · rw [bl] at hk
    omega
  · change execute scalarIOTick (i+(j+(l+(n+1)))) (scalarIOInput n x y p pa py po pm seen out) =
      (.finished (issueAcc r ⟨h.rest.reverse++h.past,[]⟩) (h.rest.reverse++out),
        z.2++(zr.2++(v++h.rest)))
    simp only [execute_add,E₁,E₂,E₃,productReturn,W]
  · exact (runFramed_exact .abc n 0 x p pa py po pm seen bits hp ha hx).1


set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example :
    (match (execute scalarIOTick 103 (scalarIOInput 2 1 1 2 [true] [false] [true] [false] [true] [true,false])).1 with
    | .finished r out => decide (out = [false,true,true,false] ∧ r.multiplier.past = [false,true,true] ∧
        r.multiplier.rest = [] ∧ r.modulus.past = [false] ∧ r.here = [])
    | _ => false) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example :
    (match (execute scalarIOTick 186 (scalarIOInput 3 6 4 7 [false,true] [true] [false,true]
      [true,false] [true] [false,true])).1 with
    | .finished r out => decide (out = [false,true,true,false,true] ∧
        r.multiplier.past = [true,false,false,true] ∧ r.multiplier.rest = [] ∧
        r.modulus.past = [true,false] ∧ r.modulus.rest = [true,true,true] ∧
        (selectRoles r.roles r.tapes).t0.rest = [] ∧ r.left = [.start] ∧ r.here = [])
    | _ => false) = true := by decide

end PrimeFieldTapeLedger.ReducedAddTape
