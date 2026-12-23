import CSLibReciprocalSeedTransfer

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing

local macro "mac_origin " m:ident i:ident : term =>
  pure ⟨Lean.mkIdent ((Lean.Name.num (`_private ++ m.getId) 0) ++ i.getId)⟩

inductive DenseMACPhase where
  | scan (carry borrow : Bool)
  | back (useDiff : Bool)
  | emit (useDiff : Bool)
  | rewind | ready
  deriving DecidableEq, Fintype

private def macNumber : Fin 12 ≃ Fin 6 × Bool :=
  (finProdFinEquiv (m:=6) (n:=2)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

private def macPort (i : Fin 6) (b : Bool) : Fin 12 := macNumber.symm (i,b)

private def macRead (h : Fin 12 → Bool) (i : Fin 6) : Bool × Bool :=
  (h (macPort i false),h (macPort i true))

private def macRow (h : Fin 12 → Bool)
    (action : Fin 6 → Option (Option Bool × Dir)) : Fin 12 → Bool × Option Dir := fun j =>
  let (i,b) := macNumber j
  match action i with
  | none => (h j,none)
  | some (none,d) => (h j,some d)
  | some (some x,d) => (wordBitCode x b,some d)

private def macMoveFive (d : Dir) (i : Fin 6) : Option (Option Bool × Dir) :=
  if i=5 then none else some (none,d)

private def macScan (c : PairBit) (i : Fin 6) : Option (Option Bool × Dir) :=
  if i=3 then some (some c.sum,.right)
  else if i=4 then some (some c.diff,.right)
  else macMoveFive .right i

private def macEmit (b : Bool) (i : Fin 6) : Option (Option Bool × Dir) :=
  if i=5 then some (some b,.right)
  else if i=3 ∨ i=4 then some (none,.right) else none

private def macResultMove (d : Dir) (i : Fin 6) : Option (Option Bool × Dir) :=
  if i=5 then some (none,d) else none

/-- One coefficient of the existing reduced addition, on the mounted product
cursor, old addend and exact-width modulus. The original addColumn and
chooseDiff write/select sum and difference strips. At the modulus fence the
three original cursors return to their starting cells before output. -/
def denseMACCoefficient : FixedBitMultitape DenseMACPhase 12 where
  controlFinite := inferInstance
  transition q h :=
    let rd := macRead h
    let row := macRow h
    match q with
    | .scan carry borrow =>
      if (rd 2).1 then
        if (rd 0).1 && (rd 1).1 then
          let z := addColumn ⟨(rd 0).2,(rd 1).2,(rd 2).2⟩ carry borrow
          some (.scan z.2.1 z.2.2,row (macScan z.1))
        else none
      else some (.back (chooseDiff carry borrow),row (macMoveFive .left))
    | .back diff =>
      if (rd 2).1 then some (.back diff,row (macMoveFive .left))
      else some (.emit diff,row (macMoveFive .right))
    | .emit diff =>
      if (rd 3).1 then
        some (.emit diff,row (macEmit (selected diff ⟨⟨false,false,false⟩,(rd 3).2,(rd 4).2⟩)))
      else some (.rewind,row (macResultMove .left))
    | .rewind =>
      if (rd 5).1 then some (.rewind,row (macResultMove .left))
      else some (.ready,row (macResultMove .right))
    | .ready => none

private def macBank (x y d a b o : WordHead) : Fin 12 → Tape Bool := fun j =>
  let (i,v) := macNumber j
  seedPlace ((![x,y,d,a,b,o] : Fin 6 → WordHead) i) v

private theorem macBankAt (x y d a b o : WordHead) (i : Fin 6) (v : Bool) :
    macBank x y d a b o (macPort i v) = seedPlace ((![x,y,d,a,b,o] : Fin 6 → WordHead) i) v := by
  simp only [macBank,macPort,Equiv.apply_symm_apply]

private def macBlank : WordHead := ⟨[],[]⟩

private abbrev MacConfig := FixedBitMultitape.Config DenseMACPhase 12

private def macHead (w : WordHead) : Bool × Bool :=
  match w.rest with | [] => (false,false) | b::_ => (true,b)

private theorem macReadOfBank (x y d a b o : WordHead) (i : Fin 6) :
    macRead (fun j => (macBank x y d a b o j).head) i =
      macHead ((![x,y,d,a,b,o] : Fin 6 → WordHead) i) := by
  simp only [macRead,macBankAt]
  generalize (![x,y,d,a,b,o] : Fin 6 → WordHead) i=w
  rcases w with ⟨l,r⟩
  cases r <;> rfl

private def macApply (t : Tape Bool) (v : Bool × Option Dir) : Tape Bool :=
  match v.2 with | none => t.write v.1 | some d => (t.write v.1).move d

private theorem macDrive {q q' : DenseMACPhase} {t : Fin 12 → Tape Bool}
    (a : Fin 6 → Option (Option Bool × Dir))
    (H : denseMACCoefficient.transition q (fun j => (t j).head)=
      some (q',macRow (fun j => (t j).head) a)) :
    denseMACCoefficient.advance (q,t)=
      (q',fun j => macApply (t j) (macRow (fun j => (t j).head) a j)) := by
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,H,Option.map_some,Option.getD_some]
  rfl

private theorem macApplyAt (t : Fin 12 → Tape Bool)
    (a : Fin 6 → Option (Option Bool × Dir)) (i : Fin 6) (v : Bool) :
    macApply (t (macPort i v)) (macRow (fun j => (t j).head) a (macPort i v)) =
      match a i with
      | none => t (macPort i v)
      | some (none,d) => (t (macPort i v)).move d
      | some (some b,d) => ((t (macPort i v)).write (wordBitCode b v)).move d := by
  simp only [macRow,macPort,Equiv.apply_symm_apply]
  cases a i with
  | none => exact Tape.write_self _
  | some z =>
    rcases z with ⟨b,d⟩
    cases b
    · simp [macApply,Tape.write_self]
    · rfl

private theorem macSeedRight (l r : List Bool) (x v : Bool) :
    (seedPlace ⟨l,x::r⟩ v).move .right = seedPlace ⟨x::l,r⟩ v :=
  (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedRight) l r x v

private theorem macSeedLeft (l r : List Bool) (x v : Bool) :
    (seedPlace ⟨x::l,r⟩ v).move .left = seedPlace ⟨l,x::r⟩ v :=
  (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedLeft) l r x v

private theorem macRunOne {s t : MacConfig} {n : Nat}
    (H : denseMACCoefficient.advance s=t) :
    denseMACCoefficient.run (n+1) s=denseMACCoefficient.run n t := by
  rw [FixedBitMultitape.run,H]

private theorem macExt {A : Type} {f g : Fin 12 → A}
    (H : ∀ i v, f (macPort i v)=g (macPort i v)) : f=g := by
  funext j
  rw [←macNumber.symm_apply_apply j]
  exact H (macNumber j).1 (macNumber j).2

private theorem macScanOne (x y p : WordHead) (a b : List Bool) (o : WordHead)
    (z : Digit) (c e : Bool) :
    let r := addColumn z c e
    denseMACCoefficient.advance
      (.scan c e,macBank ⟨x.past,z.x::x.rest⟩ ⟨y.past,z.y::y.rest⟩
        ⟨p.past,z.p::p.rest⟩ ⟨a,[]⟩ ⟨b,[]⟩ o) =
      (.scan r.2.1 r.2.2,macBank ⟨z.x::x.past,x.rest⟩ ⟨z.y::y.past,y.rest⟩
        ⟨z.p::p.past,p.rest⟩ ⟨r.1.sum::a,[]⟩ ⟨r.1.diff::b,[]⟩ o) := by
  intro r
  rw [macDrive (macScan r.1) (by simp only [denseMACCoefficient,macReadOfBank]; rfl)]
  refine Prod.ext rfl (macExt fun i v => ?_)
  dsimp only
  rw [macApplyAt]
  simp only [macBankAt]
  fin_cases i <;> first | apply macSeedRight | rfl

private theorem macScanRun (ds : List Digit) (xp yp pp sp dp xt yt : List Bool)
    (o : WordHead) (c b : Bool) :
    let r := scanColumns ds c b
    denseMACCoefficient.run ds.length
      (.scan c b,macBank ⟨xp,ds.map Digit.x++xt⟩ ⟨yp,ds.map Digit.y++yt⟩
        ⟨pp,ds.map Digit.p⟩ ⟨sp,[]⟩ ⟨dp,[]⟩ o) =
    (.scan r.carry r.borrow,macBank ⟨(ds.map Digit.x).reverse++xp,xt⟩
      ⟨(ds.map Digit.y).reverse++yp,yt⟩ ⟨(ds.map Digit.p).reverse++pp,[]⟩
      ⟨(r.cells.map PairBit.sum).reverse++sp,[]⟩ ⟨(r.cells.map PairBit.diff).reverse++dp,[]⟩ o) := by
  induction ds generalizing xp yp pp sp dp c b with
  | nil => rfl
  | cons z ds IH =>
    let r := addColumn z c b
    have H := macRunOne (n:=ds.length) (macScanOne ⟨xp,ds.map Digit.x++xt⟩ ⟨yp,ds.map Digit.y++yt⟩
      ⟨pp,ds.map Digit.p⟩ sp dp o z c b)
    have I := IH (z.x::xp) (z.y::yp) (z.p::pp) (r.1.sum::sp) (r.1.diff::dp) r.2.1 r.2.2
    simpa only [scanColumns,List.length_cons,List.map_cons,List.cons_append,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.nil_append] using H.trans I

private def macMoving (keepOutput : Bool) (d : Dir) (t : Fin 12 → Tape Bool) (j : Fin 12) :=
  if decide ((macNumber j).1=5) = keepOutput then t j else (t j).move d

private theorem macMovingAt (k : Bool) (d : Dir) (t : Fin 12 → Tape Bool) (i : Fin 6) (v : Bool) :
    macMoving k d t (macPort i v)=
      if decide (i=5)=k then t (macPort i v) else (t (macPort i v)).move d := by
  simp only [macMoving,macPort,Equiv.apply_symm_apply]

private theorem macDriveMove {q q' : DenseMACPhase} {t : Fin 12 → Tape Bool} (k : Bool) (d : Dir)
    (H : denseMACCoefficient.transition q (fun j => (t j).head)=
      some (q',macRow (fun j => (t j).head) (if k then macMoveFive d else macResultMove d))) :
    denseMACCoefficient.advance (q,t)=(q',macMoving k d t) := by
  rw [macDrive _ H]
  refine Prod.ext rfl (macExt fun i v => ?_)
  dsimp only
  rw [macApplyAt,macMovingAt]
  cases k <;> fin_cases i <;> rfl

private theorem macMoveInvert (k : Bool) (T : Fin 12 → Tape Bool) :
    macMoving k .right (macMoving k .left T)=T := by
  funext j
  by_cases H : decide ((macNumber j).1=5)=k
  · simp only [macMoving,H,ite_true]
  · simp only [macMoving,H,ite_false,Tape.move_left_right]

private abbrev macX (d : PairBit) := d.original.x
private abbrev macY (d : PairBit) := d.original.y
private abbrev macP (d : PairBit) := d.original.p

private def macPull (l r : List PairBit) (xt yt : List Bool) (o : WordHead) (xp yp : List Bool := []) : Fin 12 → Tape Bool :=
  macBank ⟨l.map macX++xp,r.map macX++xt⟩ ⟨l.map macY++yp,r.map macY++yt⟩
    ⟨l.map macP,r.map macP⟩ ⟨l.map PairBit.sum,r.map PairBit.sum⟩
    ⟨l.map PairBit.diff,r.map PairBit.diff⟩ o

private theorem macMovePull (a : PairBit) (l r : List PairBit) (xt yt : List Bool) (o : WordHead) (xp yp : List Bool := []) :
    macMoving true .left (macPull (a::l) r xt yt o xp yp)=macPull l (a::r) xt yt o xp yp := by
  apply macExt
  intro i v
  rw [macMovingAt]
  simp only [macPull,macBankAt]
  fin_cases i <;> first | apply macSeedLeft | rfl

private theorem macProbe (w : List Bool) (v : Bool) :
    ((seedPlace ⟨[],w⟩ v).move .left).head=false := by
  cases w <;> rfl

private theorem macBackRun (l r : List PairBit) (xt yt : List Bool) (o : WordHead) (b : Bool) (xp yp : List Bool := []) :
    denseMACCoefficient.run (l.length+1) (.back b,macMoving true .left (macPull l r xt yt o xp yp)) =
      (.emit b,macPull [] (l.reverse++r) xt yt o xp yp) := by
  induction l generalizing r with
  | nil =>
    let t := macPull [] r xt yt o xp yp
    have B : (macRead (fun j => (macMoving true .left t j).head) 2).1=false := by
      change ((macMoving true .left t (macPort 2 false))).head=false
      rw [macMovingAt]
      change ((t (macPort 2 false)).move .left).head=false
      dsimp only [t,macPull]
      rw [macBankAt]
      exact macProbe _ _
    have H := macDriveMove (q:=.back b) (q':=.emit b) true .right
      (t:=macMoving true .left t) (by simp only [denseMACCoefficient,B,Bool.false_eq_true,ite_false,ite_true])
    simpa only [FixedBitMultitape.run,List.length_nil,List.reverse_nil,List.nil_append,macMoveInvert] using macRunOne (n:=0) H
  | cons a l IH =>
    have H := macDriveMove (q:=.back b) (q':=.back b) true .left
      (t:=macPull l (a::r) xt yt o xp yp) (by simp only [denseMACCoefficient,macPull,macReadOfBank]; rfl)
    rw [macMovePull a l r xt yt o xp yp,List.length_cons,macRunOne H,IH]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem macScanOrigin (ds : List Digit) (c b : Bool) :
    (scanColumns ds c b).cells.map PairBit.original=ds := by
  induction ds generalizing c b with
  | nil => rfl
  | cons d ds IH =>
    exact congrArg (List.cons d) (IH (addColumn d c b).2.1 (addColumn d c b).2.2)

private theorem macPulledInputs (ds : List Digit) (c b : Bool) :
    let cs := (scanColumns ds c b).cells
    cs.map macX=ds.map Digit.x ∧ cs.map macY=ds.map Digit.y ∧ cs.map macP=ds.map Digit.p := by
  intro cs
  have H := macScanOrigin ds c b
  exact ⟨by simpa only [List.map_map,Function.comp_def,cs,macX] using congrArg (List.map Digit.x) H,
    by simpa only [List.map_map,Function.comp_def,cs,macY] using congrArg (List.map Digit.y) H,
    by simpa only [List.map_map,Function.comp_def,cs,macP] using congrArg (List.map Digit.p) H⟩

private theorem macEmitOne (x y p : WordHead) (sp dp ss dd op : List Bool) (a : PairBit) (b : Bool) :
    denseMACCoefficient.advance
      (.emit b,macBank x y p ⟨sp,a.sum::ss⟩ ⟨dp,a.diff::dd⟩ ⟨op,[]⟩) =
      (.emit b,macBank x y p ⟨a.sum::sp,ss⟩ ⟨a.diff::dp,dd⟩ ⟨selected b a::op,[]⟩) := by
  rw [macDrive (macEmit (selected b a)) (by simp only [denseMACCoefficient,macReadOfBank]; rfl)]
  refine Prod.ext rfl (macExt fun i v => ?_)
  dsimp only
  rw [macApplyAt]
  simp only [macBankAt]
  fin_cases i <;> first | apply macSeedRight | rfl

private theorem macEmitRun (cs : List PairBit) (x y p : WordHead) (sp dp op : List Bool) (b : Bool) :
    denseMACCoefficient.run cs.length
      (.emit b,macBank x y p ⟨sp,cs.map PairBit.sum⟩ ⟨dp,cs.map PairBit.diff⟩ ⟨op,[]⟩) =
      (.emit b,macBank x y p ⟨(cs.map PairBit.sum).reverse++sp,[]⟩
        ⟨(cs.map PairBit.diff).reverse++dp,[]⟩ ⟨(cs.map (selected b)).reverse++op,[]⟩) := by
  induction cs generalizing sp dp op with
  | nil => rfl
  | cons a cs IH =>
    have H := macRunOne (n:=cs.length) (macEmitOne x y p sp dp
      (cs.map PairBit.sum) (cs.map PairBit.diff) op a b)
    have I := IH (a.sum::sp) (a.diff::dp) (selected b a::op)
    simpa only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append] using H.trans I

private theorem macOutLeft (x y p a b : WordHead) (r l : List Bool) (v : Bool) :
    macMoving false .left (macBank x y p a b ⟨v::l,r⟩)=macBank x y p a b ⟨l,v::r⟩ := by
  apply macExt
  intro i j
  rw [macMovingAt]
  simp only [macBankAt]
  fin_cases i <;> first | apply macSeedLeft | rfl

private theorem macOutputRun (l r : List Bool) (x y p a b : WordHead) :
    denseMACCoefficient.run (l.length+1) (.rewind,macMoving false .left (macBank x y p a b ⟨l,r⟩)) =
      (.ready,macBank x y p a b ⟨[],l.reverse++r⟩) := by
  induction l generalizing r with
  | nil =>
    let t := macBank x y p a b ⟨[],r⟩
    have B : (macRead (fun j => (macMoving false .left t j).head) 5).1=false := by
      change ((macMoving false .left t (macPort 5 false))).head=false
      rw [macMovingAt]
      change ((t (macPort 5 false)).move .left).head=false
      dsimp only [t]
      rw [macBankAt]
      exact macProbe _ _
    have H := macDriveMove (q:=.rewind) (q':=.ready) false .right
      (t:=macMoving false .left t) (by simp only [denseMACCoefficient,B,Bool.false_eq_true,ite_false])
    simpa only [FixedBitMultitape.run,List.length_nil,List.reverse_nil,List.nil_append,macMoveInvert] using macRunOne (n:=0) H
  | cons v l IH =>
    have H := macDriveMove (q:=.rewind) (q':=.rewind) false .left
      (t:=macBank x y p a b ⟨l,v::r⟩) (by simp only [denseMACCoefficient,macReadOfBank]; rfl)
    rw [macOutLeft,List.length_cons,macRunOne H,IH]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private def macInput (ds : List Digit) (xt yt : List Bool) : Fin 12 → Tape Bool :=
  macBank ⟨[],ds.map Digit.x++xt⟩ ⟨[],ds.map Digit.y++yt⟩ ⟨[],ds.map Digit.p⟩
    macBlank macBlank macBlank

private def macOutput (ds : List Digit) (xt yt : List Bool) : Fin 12 → Tape Bool :=
  let r := scanColumns ds false false
  let bits := r.cells.map (selected (chooseDiff r.carry r.borrow))
  macBank ⟨[],ds.map Digit.x++xt⟩ ⟨[],ds.map Digit.y++yt⟩ ⟨[],ds.map Digit.p⟩
    ⟨(r.cells.map PairBit.sum).reverse,[]⟩ ⟨(r.cells.map PairBit.diff).reverse,[]⟩ ⟨[],bits⟩

private def macScanDone (ds : List Digit) (xp yp xt yt op : List Bool) : MacConfig :=
  let r := scanColumns ds false false
  (.scan r.carry r.borrow,macPull r.cells.reverse [] xt yt ⟨op,[]⟩ xp yp)

private def macFinishImage (ds : List Digit) (xp yp xt yt : List Bool) (out : WordHead) :
    Fin 12 → Tape Bool :=
  let r := scanColumns ds false false
  macBank ⟨xp,ds.map Digit.x++xt⟩ ⟨yp,ds.map Digit.y++yt⟩ ⟨[],ds.map Digit.p⟩
    ⟨(r.cells.map PairBit.sum).reverse,[]⟩ ⟨(r.cells.map PairBit.diff).reverse,[]⟩ out

private def macSelectedBits (ds : List Digit) : List Bool :=
  let r := scanColumns ds false false
  r.cells.map (selected (chooseDiff r.carry r.borrow))

private def macAppendDone (ds : List Digit) (xp yp xt yt op : List Bool) : MacConfig :=
  let r := scanColumns ds false false
  (.emit (chooseDiff r.carry r.borrow),
    macFinishImage ds xp yp xt yt ⟨(macSelectedBits ds).reverse++op,[]⟩)

private def macRewoundDone (ds : List Digit) (xp yp xt yt op : List Bool) : MacConfig :=
  (.ready,macFinishImage ds xp yp xt yt ⟨[],op.reverse++macSelectedBits ds⟩)

private theorem macSelectedLength (ds : List Digit) : (macSelectedBits ds).length=ds.length :=
  (List.length_map _).trans (scanColumns_length ds false false)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
private theorem macFinishAppend (ds : List Digit) (xp yp xt yt op : List Bool) :
    denseMACCoefficient.run (2*ds.length+2) (macScanDone ds xp yp xt yt op)=
      macAppendDone ds xp yp xt yt op := by
  let r := scanColumns ds false false
  let u := chooseDiff r.carry r.borrow
  let cs := r.cells
  have C : cs.length=ds.length := scanColumns_length ds false false
  obtain ⟨X,Y,P⟩ := macPulledInputs ds false false
  change cs.map macX=ds.map Digit.x at X
  change cs.map macY=ds.map Digit.y at Y
  change cs.map macP=ds.map Digit.p at P
  let o : WordHead := ⟨op,[]⟩
  let t := macPull cs.reverse [] xt yt o xp yp
  let xr : WordHead := ⟨xp,ds.map Digit.x++xt⟩
  let yr : WordHead := ⟨yp,ds.map Digit.y++yt⟩
  let pr : WordHead := ⟨[],ds.map Digit.p⟩
  have B := macDriveMove (q:=.scan r.carry r.borrow) (q':=.back u) true .left (t:=t)
    (by simp only [denseMACCoefficient,t,macPull,macReadOfBank]; rfl)
  have Back : denseMACCoefficient.run (ds.length+2) (.scan r.carry r.borrow,t)=
      (.emit u,macBank xr yr pr ⟨[],cs.map PairBit.sum⟩ ⟨[],cs.map PairBit.diff⟩ o) := by
    have H := macBackRun cs.reverse [] xt yt o u xp yp
    rw [List.length_reverse,C,List.reverse_reverse,List.append_nil] at H
    simpa only [xr,yr,pr,macPull,List.map_nil,List.nil_append,X,Y,P] using
      (macRunOne (n:=ds.length+1) B).trans H
  have Emit : denseMACCoefficient.run ds.length
      (.emit u,macBank xr yr pr ⟨[],cs.map PairBit.sum⟩ ⟨[],cs.map PairBit.diff⟩ o) =
      macAppendDone ds xp yp xt yt op := by
    have I := macEmitRun cs xr yr pr [] [] op u
    rw [C] at I
    simpa only [o,macAppendDone,macFinishImage,macSelectedBits,xr,yr,pr,cs,r,u,List.append_nil] using I
  change denseMACCoefficient.run (2*ds.length+2) (.scan r.carry r.borrow,t)=_
  rw [show 2*ds.length+2=(ds.length+2)+ds.length by omega,FixedBitMultitape.run_add,Back]
  exact Emit

private theorem macFinishRewind (ds : List Digit) (xp yp xt yt op : List Bool) :
    denseMACCoefficient.run (ds.length+op.length+2) (macAppendDone ds xp yp xt yt op)=
      macRewoundDone ds xp yp xt yt op := by
  let r := scanColumns ds false false
  let u := chooseDiff r.carry r.borrow
  let xr : WordHead := ⟨xp,ds.map Digit.x++xt⟩
  let yr : WordHead := ⟨yp,ds.map Digit.y++yt⟩
  let pr : WordHead := ⟨[],ds.map Digit.p⟩
  let a : WordHead := ⟨(r.cells.map PairBit.sum).reverse,[]⟩
  let b : WordHead := ⟨(r.cells.map PairBit.diff).reverse,[]⟩
  let bits := macSelectedBits ds
  have Len : bits.length=ds.length := macSelectedLength ds
  let t := macBank xr yr pr a b ⟨bits.reverse++op,[]⟩
  have R := macDriveMove (q:=.emit u) (q':=.rewind) false .left (t:=t)
    (by simp only [denseMACCoefficient,t,macReadOfBank,a]; rfl)
  have H := macOutputRun (bits.reverse++op) [] xr yr pr a b
  rw [List.length_append,List.length_reverse,Len,List.reverse_append,
    List.reverse_reverse,List.append_nil] at H
  exact (macRunOne (n:=ds.length+op.length+1) R).trans H

/-- Finish the original adder from its actual right-hand scan boundary.
The two inputs may have old occupied histories and unread suffixes.
Only the parked modulus's occupied rail controls their physical return.
The selected new output is appended without rewinding any old output;
an optional one-time whole-output rewind has its own measured charge. -/
theorem mountedDenseMACFinishAt {n : Nat} (E : ResidentTapeLanes 12 n)
    (t : Fin n → Tape Bool) (ds : List Digit) (xp yp xt yt op : List Bool)
    (H : residentTapeView E ((macScanDone ds xp yp xt yt op).1,t)=macScanDone ds xp yp xt yt op)
    (X : represented Digit.x ds < represented Digit.p ds)
    (Y : represented Digit.y ds < represented Digit.p ds) :
    let M := residentTapeMachine E denseMACCoefficient
    let emitted := M.run (2*ds.length+2) ((macScanDone ds xp yp xt yt op).1,t)
    let out := M.run (ds.length+op.length+2) emitted
    residentTapeView E emitted=macAppendDone ds xp yp xt yt op ∧
    residentTapeView E out=macRewoundDone ds xp yp xt yt op ∧
    (∀ i, E.select i=none → emitted.2 i=t i ∧ out.2 i=t i) ∧
    (macSelectedBits ds).length=ds.length ∧
    represented id (macSelectedBits ds)=(represented Digit.x ds+represented Digit.y ds)%represented Digit.p ds := by
  let M := residentTapeMachine E denseMACCoefficient
  let s := ((macScanDone ds xp yp xt yt op).1,t)
  let emitted := M.run (2*ds.length+2) s
  obtain ⟨V,K⟩ := residentTapeRun E denseMACCoefficient s (2*ds.length+2)
  have P := V.trans ((congrArg (denseMACCoefficient.run _) H).trans (macFinishAppend ds xp yp xt yt op))
  obtain ⟨V₂,K₂⟩ := residentTapeRun E denseMACCoefficient emitted (ds.length+op.length+2)
  exact ⟨P,V₂.trans ((congrArg (denseMACCoefficient.run _) P).trans (macFinishRewind ds xp yp xt yt op)),
    fun i I => ⟨K i I,(K₂ i I).trans (K i I)⟩,macSelectedLength ds,reduced_value ds X Y⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 600000 in
private theorem macRuns (ds : List Digit) (xt yt : List Bool) :
    denseMACCoefficient.run (4*ds.length+4) (.scan false false,macInput ds xt yt)=
      (.ready,macOutput ds xt yt) := by
  let cs := (scanColumns ds false false).cells
  obtain ⟨X,Y,P⟩ := macPulledInputs ds false false
  change cs.map macX=ds.map Digit.x at X
  change cs.map macY=ds.map Digit.y at Y
  change cs.map macP=ds.map Digit.p at P
  have Scan : denseMACCoefficient.run ds.length (.scan false false,macInput ds xt yt)=
      macScanDone ds [] [] xt yt [] := by
    simpa only [macInput,macScanDone,macBlank,macPull,←show cs=(scanColumns ds false false).cells from rfl,
      List.map_reverse,X,Y,P,List.map_nil,List.nil_append,List.append_nil]
      using macScanRun ds [] [] [] [] [] xt yt macBlank false false
  rw [show 4*ds.length+4=ds.length+((2*ds.length+2)+(ds.length+0+2)) by omega,
    FixedBitMultitape.run_add,Scan,FixedBitMultitape.run_add,macFinishAppend]
  exact macFinishRewind ds [] [] xt yt []

/-- A generic physically occupied coefficient window of the existing
adder. The input-image equality is proof-side on already mounted tapes.
The product/addend suffixes and all three source cursors are restored;
the exact output pair is rewound. Both measured strips remain occupied
at their right ends, so repeated use would separately need a paid cleanup. -/
theorem mountedDenseMACCoefficient {n : Nat} (E : ResidentTapeLanes 12 n)
    (t : Fin n → Tape Bool) (ds : List Digit) (xt yt : List Bool)
    (H : residentTapeView E (DenseMACPhase.scan false false,t)=(.scan false false,macInput ds xt yt))
    (X : represented Digit.x ds < represented Digit.p ds)
    (Y : represented Digit.y ds < represented Digit.p ds) :
    let r := scanColumns ds false false
    let bits := r.cells.map (selected (chooseDiff r.carry r.borrow))
    let out := (residentTapeMachine E denseMACCoefficient).run (4*ds.length+4) (.scan false false,t)
    residentTapeView E out=(.ready,macOutput ds xt yt) ∧
    (∀ i, E.select i=none → out.2 i=t i) ∧
    bits.length=ds.length ∧
    represented id bits=(represented Digit.x ds+represented Digit.y ds)%represented Digit.p ds := by
  obtain ⟨V,K⟩ := residentTapeRun E denseMACCoefficient (.scan false false,t) (4*ds.length+4)
  exact ⟨V.trans ((congrArg (denseMACCoefficient.run _) H).trans (macRuns ds xt yt)),
    K,(List.length_map _).trans (scanColumns_length ds false false),reduced_value ds X Y⟩

inductive DenseMACJoinPhase where
  | probe | erase | ready
  deriving DecidableEq, Fintype

private def macJoinScratch (i : Fin 6) : Bool := i == 3 || i == 4

private def macJoinAction (p : FlatBaseWipeLanePhase) (occupied : Bool) (i : Fin 6) :
    ReciprocalHighHeadAction :=
  if macJoinScratch i then (correctionWipeHeadPlan occupied p).2
  else if occupied && i≠2 then .keep .right else .stay

private def macJoinRow (h : Fin 12 → Bool)
    (a : Fin 6 → ReciprocalHighHeadAction) : Fin 12 → Bool × Option Dir := fun j =>
  let (i,v) := macNumber j
  (mac_origin FactorizationAlgebra.MountedToomFixedSchedule
    PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction)
    (h j) (reciprocalHighHeadInstruction (a i) (fun b => h (macPort i b)) v)

/-- Reuse the two dirty, equally occupied scalar-add strips as an
actual width ruler. Their erase-left rows advance all three existing
data cursors simultaneously. The modulus stays parked. -/
def denseMACJoin : FixedBitMultitape DenseMACJoinPhase 12 where
  controlFinite := inferInstance
  transition q h :=
    let occ i := (macRead h i).1
    let row p b := macJoinRow h (macJoinAction p b)
    match q with
    | .probe =>
      if !occ 3 && !occ 4 then some (.erase,row .gather false) else none
    | .erase =>
      if occ 3 && occ 4 then
        if occ 0 && occ 1 && occ 5 then some (.erase,row .erase true) else none
      else if !occ 3 && !occ 4 then some (.ready,row .erase false) else none
    | .ready => none

/-- One measured position of the continuation. The two strip bits
are listed in physical left-reading order, the other three in
right-reading order. These data certify a bank; the machine reads
its current heads, not a list of columns. -/
structure DenseMACJoinCell where
  product : Bool
  addend : Bool
  output : Bool
  sum : Bool
  diff : Bool

private abbrev MACJoinInput := Fin 12 → Tape Bool

private def macJoinImage (cs : List DenseMACJoinCell) (x y o : WordHead) (p : WordHead) :
    MACJoinInput :=
  macBank ⟨x.past,cs.map (·.product)++x.rest⟩ ⟨y.past,cs.map (·.addend)++y.rest⟩ p
    ⟨cs.map (·.sum),[]⟩ ⟨cs.map (·.diff),[]⟩ ⟨o.past,cs.map (·.output)++o.rest⟩

private def macJoinEnd (cs : List DenseMACJoinCell) (x y o : WordHead) (p : WordHead) :
    MACJoinInput :=
  macBank ⟨(cs.map (·.product)).reverse++x.past,x.rest⟩
    ⟨(cs.map (·.addend)).reverse++y.past,y.rest⟩ p
    macBlank macBlank ⟨(cs.map (·.output)).reverse++o.past,o.rest⟩

private def macJoinLeft (t : MACJoinInput) (j : Fin 12) : Tape Bool :=
  if macJoinScratch (macNumber j).1 then (t j).move .left else t j

private theorem macJoinLeftAt (t : MACJoinInput) (i : Fin 6) (v : Bool) :
    macJoinLeft t (macPort i v)=if macJoinScratch i then (t (macPort i v)).move .left else t (macPort i v) := by
  simp only [macJoinLeft,macPort,Equiv.apply_symm_apply]

private theorem macJoinDrive {q q' : DenseMACJoinPhase} {t : MACJoinInput}
    (a : Fin 6 → ReciprocalHighHeadAction)
    (H : denseMACJoin.transition q (fun j => (t j).head)=
      some (q',macJoinRow (fun j => (t j).head) a)) :
    denseMACJoin.advance (q,t)=
      (q',fun j => macApply (t j) (macJoinRow (fun j => (t j).head) a j)) := by
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,H,Option.map_some,Option.getD_some]
  rfl

private theorem macJoinActAt (t : MACJoinInput) (a : Fin 6 → ReciprocalHighHeadAction)
    (i : Fin 6) (v : Bool) :
    macApply (t (macPort i v)) (macJoinRow (fun j => (t j).head) a (macPort i v)) =
      (mac_origin FactorizationAlgebra.MountedToomFixedSchedule
        PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleApply)
        (t (macPort i v))
        (reciprocalHighHeadInstruction (a i) (fun b => (t (macPort i b)).head) v) := by
  simp only [macJoinRow,macPort,Equiv.apply_symm_apply]
  exact (mac_origin FactorizationAlgebra.MountedToomFixedSchedule
    PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction_eq) _ _

private theorem macJoinProbeStep (cs : List DenseMACJoinCell) (x y o p : WordHead) :
    denseMACJoin.advance (.probe,macJoinImage cs x y o p)=
      (.erase,macJoinLeft (macJoinImage cs x y o p)) := by
  rw [macJoinDrive (macJoinAction .gather false)
    (by simp only [denseMACJoin,macJoinImage,macReadOfBank]; rfl)]
  refine Prod.ext rfl (macExt fun i v => ?_)
  dsimp only
  rw [macJoinActAt,macJoinLeftAt]
  fin_cases i <;> rfl

private theorem macJoinKeepRight (t u : Tape Bool) (H : t=u) :
    (mac_origin FactorizationAlgebra.MountedToomFixedSchedule
      PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleApply) t (some (u.head,.right)) =
      u.move .right := by
  subst u
  change (t.write t.head).move .right=t.move .right
  rw [Tape.write_self]

private theorem macJoinClearLeft (l : List Bool) (b v : Bool) :
    ((seedPlace ⟨l,[b]⟩ v).write false).move .left=(seedPlace ⟨l,[]⟩ v).move .left := by
  rfl

private theorem macJoinAdvance (c : DenseMACJoinCell) (cs : List DenseMACJoinCell) (x y o p : WordHead) :
    denseMACJoin.advance (.erase,macJoinLeft (macJoinImage (c::cs) x y o p))=
      (.erase,macJoinLeft (macJoinImage cs ⟨c.product::x.past,x.rest⟩
        ⟨c.addend::y.past,y.rest⟩ ⟨c.output::o.past,o.rest⟩ p)) := by
  let t := macJoinLeft (macJoinImage (c::cs) x y o p)
  have read (i : Fin 6) (v : Bool) :
      t (macPort i v) =
        seedPlace ((![⟨x.past,c.product::(cs.map (·.product)++x.rest)⟩,
          ⟨y.past,c.addend::(cs.map (·.addend)++y.rest)⟩,p,
          ⟨cs.map (·.sum),[c.sum]⟩,⟨cs.map (·.diff),[c.diff]⟩,
          ⟨o.past,c.output::(cs.map (·.output)++o.rest)⟩] : Fin 6 → WordHead) i) v := by
    simp only [t,macJoinLeftAt,macJoinImage,macBankAt]
    fin_cases i <;> first | apply macSeedLeft | rfl
  have H : denseMACJoin.transition .erase (fun j => (t j).head)=
      some (.erase,macJoinRow (fun j => (t j).head) (macJoinAction .erase true)) := by
    simp only [denseMACJoin,macRead,read]
    rfl
  change denseMACJoin.advance (.erase,t)=_
  rw [macJoinDrive _ H]
  refine Prod.ext rfl (macExt fun i v => ?_)
  dsimp only
  rw [macJoinActAt,macJoinLeftAt,read]
  simp only [macJoinImage,macBankAt]
  fin_cases i
  · refine (macJoinKeepRight _ _ (read 0 v).symm).trans ?_
    rw [read 0 v]
    exact macSeedRight _ _ _ _
  · refine (macJoinKeepRight _ _ (read 1 v).symm).trans ?_
    rw [read 1 v]
    exact macSeedRight _ _ _ _
  · rfl
  · exact macJoinClearLeft _ _ _
  · exact macJoinClearLeft _ _ _
  · refine (macJoinKeepRight _ _ (read 5 v).symm).trans ?_
    rw [read 5 v]
    exact macSeedRight _ _ _ _

private theorem macJoinDone (x y o p : WordHead) :
    denseMACJoin.advance (.erase,macJoinLeft (macBank x y p macBlank macBlank o))=
      (.ready,macBank x y p macBlank macBlank o) := by
  let t := macBank x y p macBlank macBlank o
  have R3 : (macRead (fun j => (macJoinLeft t j).head) 3).1=false := by
    change (macJoinLeft t (macPort 3 false)).head=false
    rw [macJoinLeftAt]
    exact macProbe [] false
  have R4 : (macRead (fun j => (macJoinLeft t j).head) 4).1=false := by
    change (macJoinLeft t (macPort 4 false)).head=false
    rw [macJoinLeftAt]
    exact macProbe [] false
  change denseMACJoin.advance (.erase,macJoinLeft t)=(.ready,t)
  rw [macJoinDrive (macJoinAction .erase false) (by simp only [denseMACJoin,R3,R4]; rfl)]
  refine Prod.ext rfl (macExt fun i v => ?_)
  dsimp only
  rw [macJoinActAt,macJoinLeftAt]
  fin_cases i
  · rfl
  · rfl
  · rfl
  · refine (macJoinKeepRight _ (macJoinLeft t (macPort 3 v)) (by rw [macJoinLeftAt]; rfl)).trans ?_
    have M : macJoinLeft t (macPort 3 v)=(t (macPort 3 v)).move .left := by
      rw [macJoinLeftAt]
      rfl
    exact (congrArg (fun tb : Tape Bool => tb.move .right) M).trans
      (Tape.move_left_right (t (macPort 3 v)))
  · refine (macJoinKeepRight _ (macJoinLeft t (macPort 4 v)) (by rw [macJoinLeftAt]; rfl)).trans ?_
    have M : macJoinLeft t (macPort 4 v)=(t (macPort 4 v)).move .left := by
      rw [macJoinLeftAt]
      rfl
    exact (congrArg (fun tb : Tape Bool => tb.move .right) M).trans
      (Tape.move_left_right (t (macPort 4 v)))
  · rfl

private theorem macJoinNext {s t : FixedBitMultitape.Config DenseMACJoinPhase 12} {n : Nat}
    (H : denseMACJoin.advance s=t) :
    denseMACJoin.run (n+1) s=denseMACJoin.run n t := by
  rw [FixedBitMultitape.run,H]

private theorem macJoinEraseRun (cs : List DenseMACJoinCell) (x y o p : WordHead) :
    denseMACJoin.run (cs.length+1) (.erase,macJoinLeft (macJoinImage cs x y o p))=
      (.ready,macJoinEnd cs x y o p) := by
  induction cs generalizing x y o with
  | nil =>
    rcases x with ⟨xp,xr⟩
    rcases y with ⟨yp,yr⟩
    rcases o with ⟨op,orr⟩
    exact macJoinNext (n:=0) (macJoinDone _ _ _ p)
  | cons c cs IH =>
    have H := macJoinNext (n:=cs.length+1) (macJoinAdvance c cs x y o p)
    have I := IH ⟨c.product::x.past,x.rest⟩ ⟨c.addend::y.past,y.rest⟩ ⟨c.output::o.past,o.rest⟩
    simpa only [macJoinEnd,List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append] using H.trans I

/-- From two dirty n-bit strips at their right blanks, at most n+2
actual rows clear and recenter both, advance product/addend/output by
n without alteration, leave every unread suffix and the old physical
history, and preserve the modulus and all non-selected tapes. The
occupancy synchrony is a theorem on a specified reached layout. -/
theorem mountedDenseMACJoin {N : Nat} (E : ResidentTapeLanes 12 N)
    (bank : Fin N → Tape Bool) (cs : List DenseMACJoinCell) (x y o p : WordHead)
    (H : residentTapeView E (DenseMACJoinPhase.probe,bank)=(.probe,macJoinImage cs x y o p)) :
    let out := (residentTapeMachine E denseMACJoin).run (cs.length+2) (.probe,bank)
    residentTapeView E out=(.ready,macJoinEnd cs x y o p) ∧
    ∀ j, E.select j=none → out.2 j=bank j := by
  obtain ⟨V,K⟩ := residentTapeRun E denseMACJoin (.probe,bank) (cs.length+2)
  exact ⟨V.trans ((congrArg (denseMACJoin.run _) H).trans
    ((macJoinNext (n:=cs.length+1) (macJoinProbeStep cs x y o p)).trans (macJoinEraseRun cs x y o p))),K⟩

private def macF7Bits : List Bool :=
  mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBits

private def macF7AddendAt (tail : List Bool) : WordHead := ⟨[],[false,true,true]++tail⟩
private def macF7Divisor : WordHead := ⟨[],[true,true,true]⟩

private def macF7LocalStartAt (tail : List Bool) : FixedBitMultitape.Config DenseMACPhase 12 :=
  (.scan false false,macBank ⟨[],macF7Bits⟩ (macF7AddendAt tail) macF7Divisor
    macBlank macBlank macBlank)

private abbrev macF7LocalStart := macF7LocalStartAt []

private def macF7Columns : List Digit :=
  [⟨true,false,true⟩,⟨false,true,true⟩,⟨false,true,true⟩]

private def macF7DenseNumber :=
  mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseNumber

private def macF7Product (v : Bool) : Fin 668 :=
  macF7DenseNumber.symm (.inl (.inl 14,v))

private theorem macF7ProductNe : macF7Product false ≠ macF7Product true := by
  intro E
  have C := macF7DenseNumber.symm.injective E
  cases C

private abbrev MacF7Bank := Fin 678 → Tape Bool
private def macF7Number : Fin 678 ≃ Fin 668 ⊕ Fin 10 := (finSumFinEquiv (m:=668) (n:=10)).symm
private def macOld (i : Fin 668) : Fin 678 := macF7Number.symm (.inl i)
private def macExtra (i : Fin 10) : Fin 678 := macF7Number.symm (.inr i)

private def macAddTwo (i : Fin 10) : Fin 12 := ⟨i.val+2,by omega⟩

private def macF7Lanes : ResidentTapeLanes 12 678 where
  address i :=
    if h : i.val≥2 then macExtra ⟨i.val-2,by omega⟩
    else if i=0 then macOld (macF7Product false) else macOld (macF7Product true)
  select j :=
    match macF7Number j with
    | .inl i =>
      if i=macF7Product false then some 0
      else if i=macF7Product true then some 1 else none
    | .inr i => some (macAddTwo i)
  selected := by
    intro i
    by_cases H : i.val≥2
    · simp [H,macExtra,macAddTwo]
    · have C : i=0 ∨ i=1 := by
        have K : i.val=0 ∨ i.val=1 := by omega
        rcases K with K|K <;> first | exact Or.inl (Fin.ext K) | exact Or.inr (Fin.ext K)
      rcases C with rfl|rfl
      · simp [macOld]
      · simp [macOld,Ne.symm macF7ProductNe]
  exactSelect := by
    intro j i E
    rw [←macF7Number.symm_apply_apply j]
    cases C : macF7Number j with
    | inl z =>
      simp only [C] at E
      split at E
      · rename_i F
        simp only [Option.some.injEq] at E
        subst i z
        rfl
      · split at E
        · rename_i F
          simp only [Option.some.injEq] at E
          subst i z
          rfl
        · contradiction
    | inr z =>
      simp only [C,Option.some.injEq] at E
      subst i
      have K : (macAddTwo z).val≥2 := by simp [macAddTwo]
      simp only [K,dite_true]
      congr 2

private def macOldLanes : ResidentTapeLanes 668 678 where
  address := macOld
  select j := match macF7Number j with | .inl i => some i | .inr _ => none
  selected i := by simp [macOld]
  exactSelect j i E := by
    rw [←macF7Number.symm_apply_apply j]
    cases h : macF7Number j <;> simp only [h,reduceCtorEq,Option.some.injEq] at E
    subst i
    rfl

private theorem macLanesProduct (v : Bool) :
    macF7Lanes.address (macPort 0 v)=macOld (macF7Product v) := by
  cases v <;> rfl

private def macDenseCore : FixedBitMultitape (DenseInvokePhase (ResidentControl 2 (by decide))) 668 :=
  (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseCore)
    2 (by decide) (by decide)

private abbrev MacCore := DenseInvokePhase (ResidentControl 2 (by decide))

private def macGate : MacCore → Option DenseMACPhase
  | .compute (.inr (.inr (.correction (.ready _)))) => some (.scan false false)
  | _ => none

private def macF7Extra (tail : List Bool) (i : Fin 10) : Tape Bool :=
  macBank macBlank (macF7AddendAt tail) macF7Divisor macBlank macBlank macBlank (macAddTwo i)

private theorem macF7Extra_eq (tail : List Bool) (i : Fin 10) :
    macF7Extra tail i=(macF7LocalStartAt tail).2 (macAddTwo i) := by
  fin_cases i <;> rfl

private def macMountF7 (tail : List Bool) (bank : Fin 668 → Tape Bool) : MacF7Bank := fun j =>
  match macF7Number j with
  | .inl i => bank i
  | .inr i => macF7Extra tail i

/-- The optional source-side composition. The original controller runs
as-is; its actual residue-ready stop issues a single stationary gate.
The old bank injects at startup. The old addend and exact scalar modulus,
and three blank pairs, are allocated with it; no computed product is
loaded or passed as an argument to the runtime. -/
def f7DenseMACPrefix :=
  (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseFixed)
    (residentTapeMachine macOldLanes macDenseCore)
    (residentTapeMachine macF7Lanes denseMACCoefficient) macGate

private def macF7InitialAt (tail : List Bool) : FixedBitMultitape.Config (MacCore ⊕ DenseMACPhase) 678 :=
  (.inl (.pack (.left .choose)),
    macMountF7 tail (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseBank))

private abbrev macF7Initial := macF7InitialAt []

private theorem macGateOnOutput {hk : 0<2} {s : FixedBitMultitape.Config (ResidentControl 2 hk) 668}
    {old : ToomFixedBatchState 2 660 hk}
    (P : s.1=(residentConfig (.reciprocal old)).1)
    (V : (toomFixedBatchOutput
      (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldCorrection)
      (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldNumber)
      old).isSome=true) :
    macGate (.compute s.1)=some (.scan false false) := by
  rw [P]
  rcases old with ⟨q,t⟩
  cases q with
  | correction p => cases p <;> first | contradiction | rfl
  | _ => contradiction

private theorem macF7Attach (tail : List Bool) (s : FixedBitMultitape.Config MacCore 668) (u : MacF7Bank)
    (Q : residentTapeView macOldLanes (.scan false false,u)=
      (DenseMACPhase.scan false false,s.2))
    (Pair : ∀ v, s.2 (macF7Product v)=seedPlace ⟨[],macF7Bits⟩ v)
    (Extra : ∀ i, u (macExtra i)=(macF7LocalStartAt tail).2 (macAddTwo i)) :
    residentTapeView macF7Lanes (.scan false false,u)=(macF7LocalStartAt tail) := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases H : i.val≥2
  · let j : Fin 10 := ⟨i.val-2,by omega⟩
    change u ((macF7Lanes).address i)=(macF7LocalStartAt tail).2 i
    rw [show macF7Lanes.address i=macExtra j from dite_eq_left H,Extra j]
    have U : macAddTwo j=i := Fin.ext (by change i.val-2+2=i.val; omega)
    rw [U]
  · have C : i=macPort 0 false ∨ i=macPort 0 true := by
      have K : i.val=0 ∨ i.val=1 := by omega
      rcases K with K|K <;> first | exact Or.inl (Fin.ext K) | exact Or.inr (Fin.ext K)
    have one (v : Bool) : u (macF7Lanes.address (macPort 0 v))=(macF7LocalStartAt tail).2 (macPort 0 v) := by
      rw [macLanesProduct]
      rw [show u (macOld (macF7Product v))=s.2 (macF7Product v) from congrFun (congrArg Prod.snd Q) _,
        Pair v]
      change _=macBank _ _ _ _ _ _ (macPort 0 v)
      rw [macBankAt]
      rfl
    rcases C with rfl|rfl
    · exact one false
    · exact one true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
private theorem actualF7DenseMACReadyAt (tail : List Bool) :
    ∃ (j : Nat) (u out : MacF7Bank),
      j≤120+(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget) ∧
      f7DenseMACPrefix.run (j+1) (macF7InitialAt tail)=(.inr (.scan false false),u) ∧
      f7DenseMACPrefix.run (j+17) (macF7InitialAt tail)=(.inr .ready,out) ∧
      residentTapeView macF7Lanes (DenseMACPhase.ready,out)=
        (.ready,macOutput macF7Columns (macF7Bits.drop 3) tail) ∧
      (∀ i, macF7Lanes.select i=none → out i=u i) :=
 by
  obtain ⟨s,old,word,_,Runs,_,_,View,_,Pair,Word,Output,_⟩ := actual_f7_dense_resident_correction
  obtain ⟨ticks,Bound,Run⟩ := Runs
  let z : FixedBitMultitape.Config MacCore 668 := (.compute s.1,s.2)
  let start : FixedBitMultitape.Config MacCore 668 :=
    (.pack (.left .choose),
      mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseBank)
  have Reach : macDenseCore.run ticks start=z := by
    have T := denseInvokeMultitape_run macF7DenseNumber
      (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseLeft)
      (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseRight)
      ((mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseResidentMachine)
        (by decide) (by decide))
      ((mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldEntry) (by decide)).1
      start ticks
    exact T.trans (congrArg Prod.fst Run)
  have Seen := congrArg Option.isSome Output
  have Stop : macDenseCore.step z=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseCoreReady)
      2 (by decide) (by decide) s old View Seen
  let M := residentTapeMachine macOldLanes macDenseCore
  let N := residentTapeMachine macF7Lanes denseMACCoefficient
  let a : FixedBitMultitape.Config MacCore 678 := (start.1,macMountF7 tail start.2)
  let t := M.run ticks a
  have Init : residentTapeView macOldLanes a=start := by
    refine Prod.ext rfl (funext fun i => ?_)
    change macMountF7 tail start.2 (macOld i)=_
    simp [macMountF7,macOld]
  obtain ⟨Old,Keep⟩ := residentTapeRun macOldLanes macDenseCore a ticks
  change residentTapeView macOldLanes t=macDenseCore.run ticks (residentTapeView macOldLanes a) at Old
  rw [Init,Reach] at Old
  have TS : M.step t=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      macOldLanes macDenseCore t (Old.symm ▸ Stop)
  obtain ⟨j,J,H⟩ := M.runToHalt_of_run a ticks TS
  have Exact : M.runToHalt j a=some (j,t) :=
    (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M a t ticks j H
  have Gate : macGate t.1=some (.scan false false) := by
    rw [show t.1=z.1 from congrArg Prod.fst Old]
    exact macGateOnOutput (congrArg Prod.fst View) Seen
  have Prefix : f7DenseMACPrefix.run (j+1) (macF7InitialAt tail)=(.inr (.scan false false),t.2) :=
    (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFusePrefix)
      M N macGate a t (.scan false false) j Exact Gate
  have P (v : Bool) : z.2 (macF7Product v)=seedPlace ⟨[],macF7Bits⟩ v := by
    exact (Pair v).trans (toomStandardWordTape_eq Word v)
  have E (i : Fin 10) : t.2 (macExtra i)=(macF7LocalStartAt tail).2 (macAddTwo i) := by
    rw [Keep (macExtra i) (by simp [macOldLanes,macExtra])]
    change macMountF7 tail start.2 (macExtra i)=_
    simpa [macMountF7,macExtra] using macF7Extra_eq tail i
  have Attach := macF7Attach tail z t.2 (by
    exact Prod.ext rfl (congrArg (fun q : FixedBitMultitape.Config MacCore 668 => q.2) Old)) P E
  let b : FixedBitMultitape.Config DenseMACPhase 678 := (.scan false false,t.2)
  let out := N.run 16 b
  obtain ⟨Projected,Preserved,_,_⟩ := mountedDenseMACCoefficient macF7Lanes t.2
    macF7Columns (macF7Bits.drop 3) tail Attach (by decide) (by decide)
  have Whole : f7DenseMACPrefix.run (j+17) (macF7InitialAt tail)=(.inr out.1,out.2) := by
    rw [show j+17=j+1+16 by omega,FixedBitMultitape.run_add,Prefix]
    exact (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      M N macGate b 16
  have AtReady : out.1=.ready := congrArg Prod.fst Projected
  refine ⟨j,t.2,out.2,J.trans Bound,Prefix,?_,?_,Preserved⟩
  · rw [Whole,AtReady]
  · have H := congrArg Prod.snd Projected
    exact Prod.ext rfl H

/-- Actual source-side F7 continuation before serialization. The only
additional 17 rows are a stationary handoff plus 16 exact add/rewind
rows on the literal old residue pair, reading its first coefficient.
The old product and addend cursors are restored; the separate result
is three occupied zero digits (1+6 mod 7). The two scratch strips are
not claimed cleared. There is no full MAC register or remainder ABI. -/
theorem actual_f7_dense_mac_prefix :
    ∃ (j : Nat) (u out : MacF7Bank),
      j≤120+(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget) ∧
      f7DenseMACPrefix.run (j+1) macF7Initial=(.inr (.scan false false),u) ∧
      f7DenseMACPrefix.run (j+17) macF7Initial=(.inr .ready,out) ∧
      (∀ v, out (macOld (macF7Product v))=seedPlace ⟨[],macF7Bits⟩ v) ∧
      (∀ v, out (macF7Lanes.address (macPort 1 v))=seedPlace ⟨[],[false,true,true]⟩ v) ∧
      (∀ v, out (macF7Lanes.address (macPort 5 v))=seedPlace ⟨[],[false,false,false]⟩ v) ∧
      (∀ v, out (macF7Lanes.address (macPort 2 v))=seedPlace macF7Divisor v) ∧
      (∀ i, macF7Lanes.select i=none → out i=u i) ∧
      represented id [false,false,false] = ((1 : ZMod 7)+6).val := by
  obtain ⟨j,u,out,J,Prefix,Whole,Projected,Preserved⟩ := actualF7DenseMACReadyAt []
  refine ⟨j,u,out,J,Prefix,Whole,?_,?_,?_,?_,Preserved,by decide⟩
  · intro v
    rw [←macLanesProduct]
    exact (congrFun (congrArg Prod.snd Projected) (macPort 0 v)).trans (by change macBank _ _ _ _ _ _ (macPort 0 v)=_; rw [macBankAt]; rfl)
  · intro v
    exact (congrFun (congrArg Prod.snd Projected) (macPort 1 v)).trans (by change macBank _ _ _ _ _ _ (macPort 1 v)=_; rw [macBankAt]; rfl)
  · intro v
    exact (congrFun (congrArg Prod.snd Projected) (macPort 5 v)).trans (by change macBank _ _ _ _ _ _ (macPort 5 v)=_; rw [macBankAt]; rfl)

  · intro v
    exact (congrFun (congrArg Prod.snd Projected) (macPort 2 v)).trans
      (by change macBank _ _ _ _ _ _ (macPort 2 v)=_; rw [macBankAt]; rfl)

/-- The sixteen local rows do not include stuttering. -/
theorem actual_f7_dense_mac_local_clock :
    (denseMACCoefficient.runToHalt 16 macF7LocalStart).map Prod.fst=some 16 := by
  rfl

private def macJoinIssue : DenseMACJoinPhase → Option DenseMACPhase
  | .ready => some (.scan false false)
  | _ => none

private def macJoinAdmit : MacCore ⊕ DenseMACPhase → Option (DenseMACJoinPhase ⊕ DenseMACPhase)
  | .inr .ready => some (.inl .probe)
  | _ => none

private def macJoinThenScan :=
  (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseFixed)
    (residentTapeMachine macF7Lanes denseMACJoin)
    (residentTapeMachine macF7Lanes denseMACCoefficient) macJoinIssue

/-- Two ready-only router gates, clearing the first coefficient
strips on the actual reached bank, then restarting the same adder. -/
def f7DenseMACSuccession :=
  (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseFixed)
    f7DenseMACPrefix macJoinThenScan macJoinAdmit

private def macF7SecondTail : List Bool := [false,false,true]

private def macF7JoinCells : List DenseMACJoinCell :=
  [⟨true,false,false,true,false⟩,⟨false,true,false,true,false⟩,⟨false,true,false,true,false⟩]

private def macF7SecondColumns : List Digit :=
  [⟨false,false,true⟩,⟨false,false,true⟩,⟨false,true,true⟩]

private def macF7JoinBefore : MACJoinInput :=
  macJoinImage macF7JoinCells ⟨[],macF7Bits.drop 3⟩ ⟨[],macF7SecondTail⟩ macBlank macF7Divisor

private def macF7JoinAfter : MACJoinInput :=
  macJoinEnd macF7JoinCells ⟨[],macF7Bits.drop 3⟩ ⟨[],macF7SecondTail⟩ macBlank macF7Divisor

private def macF7SecondScanEnd : MACJoinInput :=
  macBank ⟨(macF7Bits.take 6).reverse,macF7Bits.drop 6⟩
    ⟨[true,false,false,true,true,false],[]⟩ ⟨[true,true,true],[]⟩
    ⟨[true,false,false],[]⟩ ⟨[true,false,true],[]⟩ ⟨[false,false,false],[]⟩

private abbrev MacSuccessionControl :=
  (MacCore ⊕ DenseMACPhase) ⊕ (DenseMACJoinPhase ⊕ DenseMACPhase)

private def macF7SuccessionStart : FixedBitMultitape.Config MacSuccessionControl 678 :=
  (.inl (macF7InitialAt macF7SecondTail).1,(macF7InitialAt macF7SecondTail).2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Actual product coefficients [1,0,3], old addend [6,4] parked from
startup, and first reduced output zero. The same-bank paid join and
next three original scan rows read the occupied-zero product coefficient
and retained addend 4, retain the first output and unread [3], and place
the new sum/difference strips 4/5. Not second emission or a polynomial loop. -/
theorem actual_f7_dense_mac_successive_scan :
    ∃ (j k : Nat) (old clean out : MacF7Bank),
      j≤120+(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget)+17 ∧
      k≤5 ∧
      f7DenseMACSuccession.run (j+1) macF7SuccessionStart=(.inr (.inl .probe),old) ∧
      f7DenseMACSuccession.run (j+1+(k+1)) macF7SuccessionStart=(.inr (.inr (.scan false false)),clean) ∧
      residentTapeView macF7Lanes (DenseMACPhase.scan false false,clean)=(.scan false false,macF7JoinAfter) ∧
      f7DenseMACSuccession.run (j+1+(k+1)+3) macF7SuccessionStart=(.inr (.inr (.scan false true)),out) ∧
      residentTapeView macF7Lanes (DenseMACPhase.scan false true,out)=(.scan false true,macF7SecondScanEnd) ∧
      (∀ a, macF7Lanes.select a=none → out a=old a) := by
  obtain ⟨ticks,_,old,B,_,OldRun,V,_⟩ := actualF7DenseMACReadyAt macF7SecondTail
  let A := f7DenseMACPrefix
  let S := macF7InitialAt macF7SecondTail
  let R : FixedBitMultitape.Config (MacCore ⊕ DenseMACPhase) 678 := (.inr .ready,old)
  obtain ⟨j,J,First⟩ := A.runToHalt_of_run S (ticks+17)
    (show A.step (A.run (ticks+17) S)=none from OldRun.symm ▸ (rfl : A.step R=none))
  have JExact : A.runToHalt j S=some (j,R) :=
    (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel)
      A S R (ticks+17) j (First.trans (congrArg (fun q => some (j,q)) OldRun))
  have Entry : f7DenseMACSuccession.run (j+1) macF7SuccessionStart=(.inr (.inl .probe),old) :=
    (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFusePrefix)
      A macJoinThenScan macJoinAdmit S R (.inl .probe) j JExact rfl
  let B₀ := residentTapeMachine macF7Lanes denseMACJoin
  let C := residentTapeMachine macF7Lanes denseMACCoefficient
  let I : FixedBitMultitape.Config DenseMACJoinPhase 678 := (.probe,old)
  let done := B₀.run 5 I
  have View : residentTapeView macF7Lanes I=(.probe,macF7JoinBefore) :=
    Prod.ext rfl (congrArg (fun q : MacConfig => q.2) V)
  obtain ⟨Clean,Keep⟩ := mountedDenseMACJoin macF7Lanes old macF7JoinCells
    ⟨[],macF7Bits.drop 3⟩ ⟨[],macF7SecondTail⟩ macBlank macF7Divisor View
  have Ready : done.1=.ready := congrArg Prod.fst Clean
  have Stop : B₀.step done=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      macF7Lanes denseMACJoin done (show denseMACJoin.step (residentTapeView macF7Lanes done)=none from
        Clean.symm ▸ (rfl : denseMACJoin.step (.ready,macF7JoinAfter)=none))
  obtain ⟨k,K,KRun⟩ := B₀.runToHalt_of_run I 5 Stop
  have KExact : B₀.runToHalt k I=some (k,done) :=
    (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel)
      B₀ I done 5 k KRun
  have Join : macJoinThenScan.run (k+1) (.inl .probe,old)=(.inr (.scan false false),done.2) :=
    (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFusePrefix)
      B₀ C macJoinIssue I done (.scan false false) k KExact (by rw [Ready]; rfl)
  let e : FixedBitMultitape.Config DenseMACPhase 678 := (.scan false false,done.2)
  have CV : residentTapeView macF7Lanes e=(.scan false false,macF7JoinAfter) :=
    Prod.ext rfl (congrArg (fun q : FixedBitMultitape.Config DenseMACJoinPhase 12 => q.2) Clean)
  have S₂ : denseMACCoefficient.run 3 (.scan false false,macF7JoinAfter)=
      (.scan false true,macF7SecondScanEnd) :=
    macScanRun macF7SecondColumns [false,false,true] [true,true,false] [] [] []
      (macF7Bits.drop 6) [] ⟨[false,false,false],[]⟩ false false
  let out := C.run 3 e
  obtain ⟨Observed,Keep₂⟩ := residentTapeRun macF7Lanes denseMACCoefficient e 3
  rw [CV,S₂] at Observed
  have Q : out.1=.scan false true := congrArg Prod.fst Observed
  have Mid : f7DenseMACSuccession.run (j+1+(k+1)) macF7SuccessionStart=
      (.inr (.inr (.scan false false)),done.2) := by
    rw [FixedBitMultitape.run_add,Entry]
    have L := (mac_origin CSLibReciprocalSeedTransfer
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      A macJoinThenScan macJoinAdmit (.inl .probe,old) (k+1)
    exact L.trans (congrArg (fun q : FixedBitMultitape.Config (DenseMACJoinPhase ⊕ DenseMACPhase) 678 =>
      (Sum.inr q.1,q.2)) Join)
  have Full : f7DenseMACSuccession.run (j+1+(k+1)+3) macF7SuccessionStart=(.inr (.inr out.1),out.2) := by
    rw [FixedBitMultitape.run_add,Mid]
    have L := (mac_origin CSLibReciprocalSeedTransfer
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      A macJoinThenScan macJoinAdmit (.inr e.1,e.2) 3
    have L₂ := (mac_origin CSLibReciprocalSeedTransfer
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      B₀ C macJoinIssue e 3
    exact L.trans (congrArg (fun q : FixedBitMultitape.Config (DenseMACJoinPhase ⊕ DenseMACPhase) 678 =>
      (Sum.inr q.1,q.2)) L₂)
  refine ⟨j,k,old,done.2,out.2,by omega,K,Entry,Mid,CV,?_,?_,?_⟩
  · rw [Full,Q]
  · have H := congrArg Prod.snd Observed
    exact Prod.ext rfl H
  · intro a H
    exact (Keep₂ a H).trans (Keep a H)

private def macF7SecondXP : List Bool := [false,false,true]
private def macF7SecondYP : List Bool := [true,true,false]
private def macF7FirstOutput : List Bool := [false,false,false]
private def macF7TwoOutput : List Bool := [false,false,false,false,false,true]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Finish the actual second scan of the same mounted F7 execution.
Eight original return/selection/emission rows append coefficient 4 to
the first occupied zero. Eight more original rows rewind that entire
six-bit output once. The original product head stays at window two,
with the third coefficient still unread, and the original addend and
modulus start heads for this window are restored. -/
theorem actual_f7_dense_mac_two_coefficients :
    ∃ (j k : Nat) (scan emitted out : MacF7Bank),
      j≤120+(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget)+17 ∧
      k≤5 ∧
      f7DenseMACSuccession.run (j+1+(k+1)+3) macF7SuccessionStart=(.inr (.inr (.scan false true)),scan) ∧
      f7DenseMACSuccession.run (j+1+(k+1)+3+8) macF7SuccessionStart=(.inr (.inr (.emit false)),emitted) ∧
      f7DenseMACSuccession.run (j+1+(k+1)+3+8+8) macF7SuccessionStart=(.inr (.inr .ready),out) ∧
      (∀ v, emitted (macF7Lanes.address (macPort 5 v))=seedPlace ⟨macF7TwoOutput.reverse,[]⟩ v) ∧
      (∀ v, out (macF7Lanes.address (macPort 5 v))=seedPlace ⟨[],macF7TwoOutput⟩ v) ∧
      (∀ v, out (macOld (macF7Product v))=seedPlace ⟨macF7SecondXP,macF7Bits.drop 3⟩ v) ∧
      (∀ v, out (macF7Lanes.address (macPort 1 v))=seedPlace ⟨macF7SecondYP,macF7SecondTail⟩ v) ∧
      (∀ v, out (macF7Lanes.address (macPort 2 v))=seedPlace macF7Divisor v) ∧
      (∀ i, macF7Lanes.select i=none → out i=scan i) ∧
      represented id macF7TwoOutput=32 := by
  obtain ⟨j,k,_,_,scan,J,K,_,_,_,Reached,View,_⟩ := actual_f7_dense_mac_successive_scan
  let A := f7DenseMACPrefix
  let B := residentTapeMachine macF7Lanes denseMACJoin
  let C := residentTapeMachine macF7Lanes denseMACCoefficient
  let s : FixedBitMultitape.Config DenseMACPhase 678 := (.scan false true,scan)
  let emitted := C.run 8 s
  let out := C.run 8 emitted
  obtain ⟨Appended,Rewound,Keep,_,_⟩ := mountedDenseMACFinishAt macF7Lanes scan macF7SecondColumns
    macF7SecondXP macF7SecondYP (macF7Bits.drop 6) [] macF7FirstOutput View (by decide) (by decide)
  have CarryEmit : emitted.1=.emit false := congrArg Prod.fst Appended
  have CarryReady : out.1=.ready := congrArg Prod.fst Rewound
  have Suffix (t : FixedBitMultitape.Config DenseMACPhase 678) (n : Nat) :
      f7DenseMACSuccession.run n (.inr (.inr t.1),t.2)=
        let z := C.run n t
        (.inr (.inr z.1),z.2) := by
    have H := (mac_origin CSLibReciprocalSeedTransfer
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      A macJoinThenScan macJoinAdmit (.inr t.1,t.2) n
    have I := (mac_origin CSLibReciprocalSeedTransfer
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      B C macJoinIssue t n
    exact H.trans (congrArg (fun q : FixedBitMultitape.Config (DenseMACJoinPhase ⊕ DenseMACPhase) 678 =>
      (Sum.inr q.1,q.2)) I)
  have E : f7DenseMACSuccession.run (j+1+(k+1)+3+8) macF7SuccessionStart=
      (.inr (.inr (.emit false)),emitted.2) := by
    rw [FixedBitMultitape.run_add,Reached]
    exact (Suffix s 8).trans (congrArg (fun q : DenseMACPhase => ((Sum.inr (Sum.inr q) : MacSuccessionControl),emitted.2)) CarryEmit)
  have F : f7DenseMACSuccession.run (j+1+(k+1)+3+8+8) macF7SuccessionStart=
      (.inr (.inr .ready),out.2) := by
    rw [FixedBitMultitape.run_add,E,←CarryEmit]
    exact (Suffix emitted 8).trans (congrArg (fun q : DenseMACPhase => ((Sum.inr (Sum.inr q) : MacSuccessionControl),out.2)) CarryReady)
  refine ⟨j,k,scan,emitted.2,out.2,J,K,Reached,E,F,?_,?_,?_,?_,?_,fun i I => (Keep i I).2,by decide⟩
  · intro v
    exact (congrFun (congrArg Prod.snd Appended) (macPort 5 v)).trans
      (by change macBank _ _ _ _ _ _ (macPort 5 v)=_; rw [macBankAt]; rfl)
  · intro v
    exact (congrFun (congrArg Prod.snd Rewound) (macPort 5 v)).trans
      (by change macBank _ _ _ _ _ _ (macPort 5 v)=_; rw [macBankAt]; rfl)
  · intro v
    rw [←macLanesProduct]
    exact (congrFun (congrArg Prod.snd Rewound) (macPort 0 v)).trans
      (by change macBank _ _ _ _ _ _ (macPort 0 v)=_; rw [macBankAt]; rfl)
  · intro v
    exact (congrFun (congrArg Prod.snd Rewound) (macPort 1 v)).trans
      (by change macBank _ _ _ _ _ _ (macPort 1 v)=_; rw [macBankAt]; rfl)
  · intro v
    exact (congrFun (congrArg Prod.snd Rewound) (macPort 2 v)).trans
      (by change macBank _ _ _ _ _ _ (macPort 2 v)=_; rw [macBankAt]; rfl)

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
