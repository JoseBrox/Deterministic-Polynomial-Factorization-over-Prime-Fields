import CSLibReciprocalSeedTransfer
import PrimeFieldFactorization.RawCoefficientFraming
import FactorizationAlgebra.PublicRemainderDecision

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

private def macAppendGate (q : DenseMACPhase) (h : Fin 12 → Bool) : Bool :=
  match q with
  | .emit _ => !(macRead h 3).1
  | _ => false

/-- Pause exactly at the genuine exhausted emission, before the
original adder's optional whole-output rewind. No other row changes. -/
private def macEngine : Bool → FixedBitMultitape DenseMACPhase 12
  | false => denseMACCoefficient
  | true => {
      controlFinite := denseMACCoefficient.controlFinite
      transition := fun q h => match macAppendGate q h with
        | true => none
        | false => denseMACCoefficient.transition q h }

private theorem macEngineOne {s t : MacConfig} {n : Nat} (hold : Bool)
    (G : macAppendGate s.1 (fun i => (s.2 i).head)=false)
    (H : denseMACCoefficient.advance s=t) :
    (macEngine hold).run (n+1) s=(macEngine hold).run n t := by
  have E : (macEngine hold).advance s=denseMACCoefficient.advance s := by
    cases hold
    · rfl
    · simp only [FixedBitMultitape.advance,FixedBitMultitape.step,macEngine,G]
  rw [FixedBitMultitape.run,E,H]

private theorem macScanRun (ds : List Digit) (xp yp pp sp dp xt yt : List Bool)
    (o : WordHead) (c b : Bool) (hold : Bool := false) :
    let r := scanColumns ds c b
    (macEngine hold).run ds.length
      (.scan c b,macBank ⟨xp,ds.map Digit.x++xt⟩ ⟨yp,ds.map Digit.y++yt⟩
        ⟨pp,ds.map Digit.p⟩ ⟨sp,[]⟩ ⟨dp,[]⟩ o) =
    (.scan r.carry r.borrow,macBank ⟨(ds.map Digit.x).reverse++xp,xt⟩
      ⟨(ds.map Digit.y).reverse++yp,yt⟩ ⟨(ds.map Digit.p).reverse++pp,[]⟩
      ⟨(r.cells.map PairBit.sum).reverse++sp,[]⟩ ⟨(r.cells.map PairBit.diff).reverse++dp,[]⟩ o) := by
  induction ds generalizing xp yp pp sp dp c b with
  | nil => rfl
  | cons z ds IH =>
    let r := addColumn z c b
    have H := macEngineOne (n:=ds.length) hold rfl (macScanOne ⟨xp,ds.map Digit.x++xt⟩ ⟨yp,ds.map Digit.y++yt⟩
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

private theorem macBackRun (l r : List PairBit) (xt yt : List Bool) (o : WordHead) (b : Bool) (xp yp : List Bool := []) (hold : Bool := false) :
    (macEngine hold).run (l.length+1) (.back b,macMoving true .left (macPull l r xt yt o xp yp)) =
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
    simpa only [FixedBitMultitape.run,List.length_nil,List.reverse_nil,List.nil_append,macMoveInvert] using macEngineOne (n:=0) hold rfl H
  | cons a l IH =>
    have H := macDriveMove (q:=.back b) (q':=.back b) true .left
      (t:=macPull l (a::r) xt yt o xp yp) (by simp only [denseMACCoefficient,macPull,macReadOfBank]; rfl)
    rw [macMovePull a l r xt yt o xp yp,List.length_cons,macEngineOne hold rfl H,IH]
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

private theorem macEmitRun (cs : List PairBit) (x y p : WordHead) (sp dp op : List Bool) (b : Bool) (hold : Bool := false) :
    (macEngine hold).run cs.length
      (.emit b,macBank x y p ⟨sp,cs.map PairBit.sum⟩ ⟨dp,cs.map PairBit.diff⟩ ⟨op,[]⟩) =
      (.emit b,macBank x y p ⟨(cs.map PairBit.sum).reverse++sp,[]⟩
        ⟨(cs.map PairBit.diff).reverse++dp,[]⟩ ⟨(cs.map (selected b)).reverse++op,[]⟩) := by
  induction cs generalizing sp dp op with
  | nil => rfl
  | cons a cs IH =>
    have H := macEngineOne (n:=cs.length) hold (by simp only [macAppendGate,macReadOfBank]; rfl) (macEmitOne x y p sp dp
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
private theorem macFinishAppend (ds : List Digit) (xp yp xt yt op : List Bool) (hold : Bool := false) :
    (macEngine hold).run (2*ds.length+2) (macScanDone ds xp yp xt yt op)=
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
  have Back : (macEngine hold).run (ds.length+2) (.scan r.carry r.borrow,t)=
      (.emit u,macBank xr yr pr ⟨[],cs.map PairBit.sum⟩ ⟨[],cs.map PairBit.diff⟩ o) := by
    have H := macBackRun cs.reverse [] xt yt o u xp yp hold
    rw [List.length_reverse,C,List.reverse_reverse,List.append_nil] at H
    simpa only [xr,yr,pr,macPull,List.map_nil,List.nil_append,X,Y,P] using
      (macEngineOne (n:=ds.length+1) hold rfl B).trans H
  have Emit : (macEngine hold).run ds.length
      (.emit u,macBank xr yr pr ⟨[],cs.map PairBit.sum⟩ ⟨[],cs.map PairBit.diff⟩ o) =
      macAppendDone ds xp yp xt yt op := by
    have I := macEmitRun cs xr yr pr [] [] op u hold
    rw [C] at I
    simpa only [o,macAppendDone,macFinishImage,macSelectedBits,xr,yr,pr,cs,r,u,List.append_nil] using I
  change (macEngine hold).run (2*ds.length+2) (.scan r.carry r.borrow,t)=_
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
      List.map_reverse,X,Y,P,List.map_nil,List.nil_append,List.append_nil,macEngine]
      using macScanRun ds [] [] [] [] [] xt yt macBlank false false
  have App : denseMACCoefficient.run (2*ds.length+2) (macScanDone ds [] [] xt yt [])=
      macAppendDone ds [] [] xt yt [] := macFinishAppend ds [] [] xt yt []
  rw [show 4*ds.length+4=ds.length+((2*ds.length+2)+(ds.length+0+2)) by omega,
    FixedBitMultitape.run_add,Scan,FixedBitMultitape.run_add,App]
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

private def macJoinAction (p : FlatBaseWipeLanePhase) (occupied advanceOutput : Bool) (i : Fin 6) :
    ReciprocalHighHeadAction :=
  if macJoinScratch i then (correctionWipeHeadPlan occupied p).2
  else if occupied && i≠2 && (i≠5 || advanceOutput) then .keep .right else .stay

private def macJoinRow (h : Fin 12 → Bool)
    (a : Fin 6 → ReciprocalHighHeadAction) : Fin 12 → Bool × Option Dir := fun j =>
  let (i,v) := macNumber j
  (mac_origin FactorizationAlgebra.MountedToomFixedSchedule
    PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction)
    (h j) (reciprocalHighHeadInstruction (a i) (fun b => h (macPort i b)) v)

/-- Reuse the two dirty, equally occupied scalar-add strips as an
actual width ruler. Their erase-left rows advance all three existing
data cursors simultaneously. The modulus stays parked. -/
private def denseMACJoinWith (adv : Bool) : FixedBitMultitape DenseMACJoinPhase 12 where
  controlFinite := inferInstance
  transition q h :=
    let occ i := (macRead h i).1
    let row p b := macJoinRow h (macJoinAction p b adv)
    match q with
    | .probe =>
      if !occ 3 && !occ 4 then some (.erase,row .gather false) else none
    | .erase =>
      if occ 3 && occ 4 then
        if occ 0 && occ 1 && (!adv || occ 5) then some (.erase,row .erase true) else none
      else if !occ 3 && !occ 4 then some (.ready,row .erase false) else none
    | .ready => none

/-- The original join advances the already rewound output alongside
the two source cursors. The append loop instead keeps output parked. -/
def denseMACJoin : FixedBitMultitape DenseMACJoinPhase 12 := denseMACJoinWith true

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

private def macJoinImage (cs : List DenseMACJoinCell) (x y o : WordHead) (p : WordHead) (adv : Bool := true) :
    MACJoinInput :=
  macBank ⟨x.past,cs.map (·.product)++x.rest⟩ ⟨y.past,cs.map (·.addend)++y.rest⟩ p
    ⟨cs.map (·.sum),[]⟩ ⟨cs.map (·.diff),[]⟩ (if adv then ⟨o.past,cs.map (·.output)++o.rest⟩ else o)

private def macJoinEnd (cs : List DenseMACJoinCell) (x y o : WordHead) (p : WordHead) (adv : Bool := true) :
    MACJoinInput :=
  macBank ⟨(cs.map (·.product)).reverse++x.past,x.rest⟩
    ⟨(cs.map (·.addend)).reverse++y.past,y.rest⟩ p
    macBlank macBlank (if adv then ⟨(cs.map (·.output)).reverse++o.past,o.rest⟩ else o)

private def macJoinLeft (t : MACJoinInput) (j : Fin 12) : Tape Bool :=
  if macJoinScratch (macNumber j).1 then (t j).move .left else t j

private theorem macJoinLeftAt (t : MACJoinInput) (i : Fin 6) (v : Bool) :
    macJoinLeft t (macPort i v)=if macJoinScratch i then (t (macPort i v)).move .left else t (macPort i v) := by
  simp only [macJoinLeft,macPort,Equiv.apply_symm_apply]

private theorem macJoinDrive {q q' : DenseMACJoinPhase} {t : MACJoinInput}
    (adv : Bool) (a : Fin 6 → ReciprocalHighHeadAction)
    (H : (denseMACJoinWith adv).transition q (fun j => (t j).head)=
      some (q',macJoinRow (fun j => (t j).head) a)) :
    (denseMACJoinWith adv).advance (q,t)=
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

private theorem macJoinProbeStep (cs : List DenseMACJoinCell) (x y o p : WordHead) (adv : Bool) :
    (denseMACJoinWith adv).advance (.probe,macJoinImage cs x y o p adv)=
      (.erase,macJoinLeft (macJoinImage cs x y o p adv)) := by
  rw [macJoinDrive adv (macJoinAction .gather false adv)
    (by simp only [denseMACJoinWith,macJoinImage,macReadOfBank]; rfl)]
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

private theorem macJoinAdvance (c : DenseMACJoinCell) (cs : List DenseMACJoinCell) (x y o p : WordHead) (adv : Bool) :
    (denseMACJoinWith adv).advance (.erase,macJoinLeft (macJoinImage (c::cs) x y o p adv))=
      (.erase,macJoinLeft (macJoinImage cs ⟨c.product::x.past,x.rest⟩
        ⟨c.addend::y.past,y.rest⟩ (if adv then ⟨c.output::o.past,o.rest⟩ else o) p adv)) := by
  let t := macJoinLeft (macJoinImage (c::cs) x y o p adv)
  have read (i : Fin 6) (v : Bool) :
      t (macPort i v) =
        seedPlace ((![⟨x.past,c.product::(cs.map (·.product)++x.rest)⟩,
          ⟨y.past,c.addend::(cs.map (·.addend)++y.rest)⟩,p,
          ⟨cs.map (·.sum),[c.sum]⟩,⟨cs.map (·.diff),[c.diff]⟩,
          (if adv then ⟨o.past,c.output::(cs.map (·.output)++o.rest)⟩ else o)] : Fin 6 → WordHead) i) v := by
    simp only [t,macJoinLeftAt,macJoinImage,macBankAt]
    fin_cases i <;> first | apply macSeedLeft | rfl
  have H : (denseMACJoinWith adv).transition .erase (fun j => (t j).head)=
      some (.erase,macJoinRow (fun j => (t j).head) (macJoinAction .erase true adv)) := by
    cases adv <;> simp only [denseMACJoinWith,macRead,read] <;> rfl
  change (denseMACJoinWith adv).advance (.erase,t)=_
  rw [macJoinDrive adv _ H]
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
  · cases adv
    · rfl
    · refine (macJoinKeepRight _ _ (read 5 v).symm).trans ?_
      rw [read 5 v]
      exact macSeedRight _ _ _ _

private theorem macJoinDone (x y o p : WordHead) (adv : Bool) :
    (denseMACJoinWith adv).advance (.erase,macJoinLeft (macBank x y p macBlank macBlank o))=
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
  change (denseMACJoinWith adv).advance (.erase,macJoinLeft t)=(.ready,t)
  rw [macJoinDrive adv (macJoinAction .erase false adv) (by simp only [denseMACJoinWith,R3,R4]; rfl)]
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

private theorem macJoinNext {s t : FixedBitMultitape.Config DenseMACJoinPhase 12} {n : Nat} {adv : Bool}
    (H : (denseMACJoinWith adv).advance s=t) :
    (denseMACJoinWith adv).run (n+1) s=(denseMACJoinWith adv).run n t := by
  rw [FixedBitMultitape.run,H]

private theorem macJoinEraseRun (cs : List DenseMACJoinCell) (x y o p : WordHead) (adv : Bool) :
    (denseMACJoinWith adv).run (cs.length+1) (.erase,macJoinLeft (macJoinImage cs x y o p adv))=
      (.ready,macJoinEnd cs x y o p adv) := by
  induction cs generalizing x y o with
  | nil =>
    rcases x with ⟨xp,xr⟩
    rcases y with ⟨yp,yr⟩
    rcases o with ⟨op,orr⟩
    cases adv <;> exact macJoinNext (n:=0) (macJoinDone _ _ _ p _)
  | cons c cs IH =>
    have H := macJoinNext (n:=cs.length+1) (macJoinAdvance c cs x y o p adv)
    have I := IH ⟨c.product::x.past,x.rest⟩ ⟨c.addend::y.past,y.rest⟩ (if adv then ⟨c.output::o.past,o.rest⟩ else o)
    cases adv <;> simpa only [macJoinEnd,List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append,Bool.false_eq_true,ite_true,ite_false] using H.trans I

private theorem macJoinRunWith (adv : Bool) (cs : List DenseMACJoinCell) (x y o p : WordHead) :
    (denseMACJoinWith adv).run (cs.length+2) (.probe,macJoinImage cs x y o p adv)=
      (.ready,macJoinEnd cs x y o p adv) :=
  (macJoinNext (n:=cs.length+1) (macJoinProbeStep cs x y o p adv)).trans
    (macJoinEraseRun cs x y o p adv)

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
    (macJoinRunWith true cs x y o p)),K⟩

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

private def macF7Spent (v : Bool) : Fin 668 :=
  macF7DenseNumber.symm (.inl (.inl 6,v))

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

private def macDenseStartAt (tail : List Bool) : FixedBitMultitape.Config MacCore 678 :=
  (.pack (.left .choose), (macF7InitialAt tail).2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
private theorem actualF7DenseMACEntryAt (tail : List Bool) :
    ∃ (j : Nat) (t : FixedBitMultitape.Config MacCore 678),
      j≤120+(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget) ∧
      (residentTapeMachine macOldLanes macDenseCore).runToHalt j (macDenseStartAt tail)=some (j,t) ∧
      macGate t.1=some (.scan false false) ∧
      residentTapeView macF7Lanes (DenseMACPhase.scan false false,t.2)=macF7LocalStartAt tail ∧
      (∀ v, t.2 (macOld (macF7Spent v))=seedPlace ⟨[true,true,true],[]⟩ v) := by
  obtain ⟨s,old,word,_,Runs,_,_,View,_,Pair,Word,Output,_,Spent⟩ := actual_f7_dense_resident_correction_withCount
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
  have P (v : Bool) : z.2 (macF7Product v)=seedPlace ⟨[],macF7Bits⟩ v := by
    exact (Pair v).trans (toomStandardWordTape_eq Word v)
  have E (i : Fin 10) : t.2 (macExtra i)=(macF7LocalStartAt tail).2 (macAddTwo i) := by
    rw [Keep (macExtra i) (by simp [macOldLanes,macExtra])]
    change macMountF7 tail start.2 (macExtra i)=_
    simpa [macMountF7,macExtra] using macF7Extra_eq tail i
  have Attach := macF7Attach tail z t.2 (by
    exact Prod.ext rfl (congrArg (fun q : FixedBitMultitape.Config MacCore 668 => q.2) Old)) P E
  have Count (v : Bool) : t.2 (macOld (macF7Spent v))=seedPlace ⟨[true,true,true],[]⟩ v := by
    have B := congrFun (congrArg Prod.snd Old) (macF7Spent v)
    exact B.trans (Spent v)
  exact ⟨j,t,J.trans Bound,Exact,Gate,Attach,Count⟩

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
  obtain ⟨j,t,J,Exact,Gate,Attach,_⟩ := actualF7DenseMACEntryAt tail
  let M := residentTapeMachine macOldLanes macDenseCore
  let N := residentTapeMachine macF7Lanes denseMACCoefficient
  let a := macDenseStartAt tail
  have Prefix : f7DenseMACPrefix.run (j+1) (macF7InitialAt tail)=(.inr (.scan false false),t.2) :=
    (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFusePrefix)
      M N macGate a t (.scan false false) j Exact Gate
  let b : FixedBitMultitape.Config DenseMACPhase 678 := (.scan false false,t.2)
  let out := N.run 16 b
  obtain ⟨Projected,Preserved,_,_⟩ := mountedDenseMACCoefficient macF7Lanes t.2
    macF7Columns (macF7Bits.drop 3) tail Attach (by decide) (by decide)
  have Whole : f7DenseMACPrefix.run (j+17) (macF7InitialAt tail)=(.inr out.1,out.2) := by
    rw [show j+17=j+1+16 by omega,FixedBitMultitape.run_add,Prefix]
    exact (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      M N macGate b 16
  have AtReady : out.1=.ready := congrArg Prod.fst Projected
  refine ⟨j,t.2,out.2,J,Prefix,?_,?_,Preserved⟩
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

inductive DenseMACFoldPhase where
  | choose | add (p : DenseMACPhase) | clear (p : DenseMACJoinPhase) | rewind (p : DenseMACPhase)
  deriving DecidableEq, Fintype

/-- The extra count pair is an ordinary, start-allocated physical pair,
disjoint from the original twelve adder tracks. -/
structure DenseMACFoldPorts (N : Nat) where
  words : ResidentTapeLanes 12 N
  count : Bool ↪ Fin N
  away : ∀ v, words.select (count v)=none

private def foldMove {N : Nat} (h : Fin N → Bool) (atTape : Bool → Fin N)
    (d : Dir) (j : Fin N) : Bool × Option Dir :=
  (h j,if j=atTape false ∨ j=atTape true then some d else none)

private def foldOut {N : Nat} (p : DenseMACFoldPorts N) (v : Bool) :=
  p.words.address (macPort 5 v)

private def addEngine {N : Nat} (p : DenseMACFoldPorts N) :=
  residentTapeMachine p.words (macEngine true)

private def clearEngine {N : Nat} (p : DenseMACFoldPorts N) :=
  residentTapeMachine p.words (denseMACJoinWith false)

private def rewindEngine {N : Nat} (p : DenseMACFoldPorts N) :=
  residentTapeMachine p.words denseMACCoefficient

/-- The next true mark issues the original adder. Only its authentic
exhausted emission issues the existing scratch-clear/advance; the
output remains at its right blank between coefficients. The first
blank count cell issues one whole-output rewind. -/
def denseMACFold {N : Nat} (p : DenseMACFoldPorts N) : FixedBitMultitape DenseMACFoldPhase N where
  controlFinite := inferInstance
  transition q h :=
    let idle := fun j => (h j,none)
    match q with
    | .choose =>
      if h (p.count false) then
        if h (p.count true) then some (.add (.scan false false),foldMove h p.count .right) else none
      else some (.rewind .rewind,foldMove h (foldOut p) .left)
    | .add q =>
      match (addEngine p).transition q h with
      | some (r,row) => some (.add r,row)
      | none =>
        if macAppendGate q (fun j => h (p.words.address j)) then some (.clear .probe,idle) else none
    | .clear q =>
      match (clearEngine p).transition q h with
      | some (r,row) => some (.clear r,row)
      | none => if q=.ready then some (.choose,idle) else none
    | .rewind q => ((rewindEngine p).transition q h).map fun (r,row) => (.rewind r,row)

private theorem foldRoute {Q R : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (M : FixedBitMultitape R N) (tag : Q → R)
    (F : ∀ s t : FixedBitMultitape.Config Q N, A.step s=some t →
      M.advance (tag s.1,s.2)=(tag t.1,t.2))
    (s z : FixedBitMultitape.Config Q N) (n : Nat) (endState : FixedBitMultitape.Config R N)
    (H : A.runToHalt n s=some (n,z)) (Z : M.advance (tag z.1,z.2)=endState) :
    M.run (n+1) (tag s.1,s.2)=endState := by
  induction n generalizing s with
  | zero =>
    cases K : A.step s with
    | none =>
      simp only [FixedBitMultitape.runToHalt,K,Option.some.injEq,Prod.mk.injEq] at H
      rw [H.2,FixedBitMultitape.run,Z]
      rfl
    | some _ => simp only [FixedBitMultitape.runToHalt,K,reduceCtorEq] at H
  | succ n IH =>
    cases K : A.step s with
    | none => simp only [FixedBitMultitape.runToHalt,K,Option.some.injEq,Prod.mk.injEq,Nat.zero_ne_add_one,false_and] at H
    | some u =>
      cases T : A.runToHalt n u with
      | none => simp only [FixedBitMultitape.runToHalt,K,T,Option.map_none,reduceCtorEq] at H
      | some w =>
        rcases w with ⟨i,v⟩
        simp only [FixedBitMultitape.runToHalt,K,T,Option.map_some,Option.some.injEq,Prod.mk.injEq,
          Nat.succ.injEq] at H
        rw [FixedBitMultitape.run,F s u K]
        exact IH u (by rw [T,H.1,H.2])

private theorem foldAddFollow {N : Nat} (p : DenseMACFoldPorts N)
    (s t : FixedBitMultitape.Config DenseMACPhase N) (H : (addEngine p).step s=some t) :
    (denseMACFold p).advance (.add s.1,s.2)=(.add t.1,t.2) := by
  rcases s with ⟨q,bank⟩
  cases E : (addEngine p).transition q (fun j => (bank j).head) with
  | none => simp only [FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at H
  | some z =>
    rcases z with ⟨r,row⟩
    simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at H
    rw [←H]
    simp only [FixedBitMultitape.advance,FixedBitMultitape.step,denseMACFold,E,Option.map_some,Option.getD_some]

private theorem foldClearFollow {N : Nat} (p : DenseMACFoldPorts N)
    (s t : FixedBitMultitape.Config DenseMACJoinPhase N) (H : (clearEngine p).step s=some t) :
    (denseMACFold p).advance (.clear s.1,s.2)=(.clear t.1,t.2) := by
  rcases s with ⟨q,bank⟩
  cases E : (clearEngine p).transition q (fun j => (bank j).head) with
  | none => simp only [FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at H
  | some z =>
    rcases z with ⟨r,row⟩
    simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at H
    rw [←H]
    simp only [FixedBitMultitape.advance,FixedBitMultitape.step,denseMACFold,E,Option.map_some,Option.getD_some]

private theorem foldAddSwitch {N : Nat} (p : DenseMACFoldPorts N)
    (z : FixedBitMultitape.Config DenseMACPhase N)
    (Stop : (addEngine p).step z=none)
    (Gate : macAppendGate z.1 (fun j => (z.2 (p.words.address j)).head)=true) :
    (denseMACFold p).advance (.add z.1,z.2)=(.clear .probe,z.2) := by
  rcases z with ⟨q,bank⟩
  simp only [FixedBitMultitape.step,Option.map_eq_none_iff] at Stop
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,denseMACFold,Stop,Gate,
    Option.map_some,Option.getD_some,ite_true,Tape.write_self]

private theorem foldClearSwitch {N : Nat} (p : DenseMACFoldPorts N) (bank : Fin N → Tape Bool) :
    (denseMACFold p).advance (.clear .ready,bank)=(.choose,bank) := by
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,denseMACFold,clearEngine,
    residentTapeMachine,denseMACJoinWith,Option.map_none,ite_true,Option.map_some,
    Option.getD_some,Tape.write_self]

private theorem foldRewindStep {N : Nat} (p : DenseMACFoldPorts N)
    (s : FixedBitMultitape.Config DenseMACPhase N) :
    (denseMACFold p).step (.rewind s.1,s.2)=((rewindEngine p).step s).map (fun c => (.rewind c.1,c.2)) := by
  simp only [FixedBitMultitape.step,denseMACFold,Option.map_map]
  rfl

private theorem foldRewindRun {N : Nat} (p : DenseMACFoldPorts N)
    (s : FixedBitMultitape.Config DenseMACPhase N) (n : Nat) :
    (denseMACFold p).run n (.rewind s.1,s.2)=
      let z := (rewindEngine p).run n s
      (.rewind z.1,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n IH =>
    cases K : (rewindEngine p).step s <;>
      simp only [FixedBitMultitape.run,FixedBitMultitape.advance,foldRewindStep,K,
        Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,IH]

private theorem foldRouteRun {Q R : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (M : FixedBitMultitape R N) (tag : Q → R)
    (F : ∀ s t : FixedBitMultitape.Config Q N, A.step s=some t →
      M.advance (tag s.1,s.2)=(tag t.1,t.2))
    (s : FixedBitMultitape.Config Q N) (n : Nat) (z : FixedBitMultitape.Config Q N)
    (H : A.run n s=z) (Stop : A.step z=none)
    (out : FixedBitMultitape.Config R N) (G : M.advance (tag z.1,z.2)=out) :
    ∃ j≤n+1, M.run j (tag s.1,s.2)=out := by
  obtain ⟨i,I,J⟩ := A.runToHalt_of_run s n (H.symm ▸ Stop)
  have K := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) A s (A.run n s) n i J
  rw [H] at K
  exact ⟨i+1,by omega,foldRoute A M tag F s z i out K G⟩

private def foldStartBank (ds : List Digit) (xp yp xt yt op : List Bool) : Fin 12 → Tape Bool :=
  macBank ⟨xp,ds.map Digit.x++xt⟩ ⟨yp,ds.map Digit.y++yt⟩ ⟨[],ds.map Digit.p⟩
    macBlank macBlank ⟨op,[]⟩

private theorem macScanAppend (ds : List Digit) (xp yp xt yt op : List Bool) :
    (macEngine true).run (3*ds.length+2) (.scan false false,foldStartBank ds xp yp xt yt op)=
      macAppendDone ds xp yp xt yt op := by
  obtain ⟨X,Y,P⟩ := macPulledInputs ds false false
  have Scan : (macEngine true).run ds.length (.scan false false,foldStartBank ds xp yp xt yt op)=
      macScanDone ds xp yp xt yt op := by
    simpa only [foldStartBank,macScanDone,macBlank,macPull,List.map_reverse,X,Y,P,
      List.map_nil,List.nil_append,List.append_nil]
      using macScanRun ds xp yp [] [] [] xt yt ⟨op,[]⟩ false false true
  rw [show 3*ds.length+2=ds.length+(2*ds.length+2) by omega,FixedBitMultitape.run_add,Scan]
  exact macFinishAppend ds xp yp xt yt op true

private theorem foldAppend {N : Nat} (p : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (ds : List Digit) (xp yp xt yt op : List Bool)
    (H : residentTapeView p.words (DenseMACPhase.scan false false,bank)=
      (.scan false false,foldStartBank ds xp yp xt yt op)) :
    ∃ j≤3*ds.length+3, ∃ t,
      (denseMACFold p).run j (.add (.scan false false),bank)=(.clear .probe,t) ∧
      residentTapeView p.words ((macAppendDone ds xp yp xt yt op).1,t)=macAppendDone ds xp yp xt yt op ∧
      ∀ a, p.words.select a=none → t a=bank a := by
  let s : FixedBitMultitape.Config DenseMACPhase N := (.scan false false,bank)
  let t := (addEngine p).run (3*ds.length+2) s
  obtain ⟨V,K⟩ := residentTapeRun p.words (macEngine true) s (3*ds.length+2)
  have R := V.trans ((congrArg ((macEngine true).run _) H).trans (macScanAppend ds xp yp xt yt op))
  have G₀ : macAppendGate (macAppendDone ds xp yp xt yt op).1
      (fun i => ((macAppendDone ds xp yp xt yt op).2 i).head)=true := by
    simp only [macAppendDone,macAppendGate,macFinishImage,macReadOfBank]
    rfl
  have G : macAppendGate t.1 (fun i => (t.2 (p.words.address i)).head)=true :=
    (congrArg (fun c : MacConfig => macAppendGate c.1 (fun i => (c.2 i).head)) R).trans G₀
  have Stop : (addEngine p).step t=none := by
    simp only [FixedBitMultitape.step,addEngine,residentTapeMachine,macEngine,G,Option.map_none]
  obtain ⟨j,J,Run⟩ := foldRouteRun (addEngine p) (denseMACFold p) DenseMACFoldPhase.add
    (foldAddFollow p) s (3*ds.length+2) t rfl Stop (.clear .probe,t.2) (foldAddSwitch p t Stop G)
  refine ⟨j,by omega,t.2,Run,?_,K⟩
  have U := congrArg Prod.snd R
  exact Prod.ext rfl U

private theorem foldClear {N : Nat} (p : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (cs : List DenseMACJoinCell) (x y o m : WordHead)
    (H : residentTapeView p.words (DenseMACJoinPhase.probe,bank)=(.probe,macJoinImage cs x y o m false)) :
    ∃ j≤cs.length+3, ∃ t,
      (denseMACFold p).run j (.clear .probe,bank)=(.choose,t) ∧
      residentTapeView p.words (DenseMACJoinPhase.ready,t)=(.ready,macJoinEnd cs x y o m false) ∧
      ∀ a, p.words.select a=none → t a=bank a := by
  let s : FixedBitMultitape.Config DenseMACJoinPhase N := (.probe,bank)
  let t := (clearEngine p).run (cs.length+2) s
  obtain ⟨V,K⟩ := residentTapeRun p.words (denseMACJoinWith false) s (cs.length+2)
  have R := V.trans ((congrArg ((denseMACJoinWith false).run _) H).trans (macJoinRunWith false cs x y o m))
  have C : t.1=.ready := congrArg Prod.fst R
  have Stop : (clearEngine p).step t=none := by
    rw [show t=(.ready,t.2) from Prod.ext C rfl]
    rfl
  have Switch : (denseMACFold p).advance (.clear t.1,t.2)=(.choose,t.2) := by
    rw [C]
    exact foldClearSwitch p _
  obtain ⟨j,J,Run⟩ := foldRouteRun (clearEngine p) (denseMACFold p) DenseMACFoldPhase.clear
    (foldClearFollow p) s (cs.length+2) t rfl Stop (.choose,t.2) Switch
  have U := congrArg Prod.snd R
  exact ⟨j,by omega,t.2,Run,Prod.ext rfl U,K⟩

private def foldMoveBank {N : Nat} (bank : Fin N → Tape Bool) (atTape : Bool → Fin N)
    (d : Dir) (j : Fin N) : Tape Bool :=
  if j=atTape false ∨ j=atTape true then (bank j).move d else bank j

private theorem foldMovePaid {N : Nat} (p : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (atTape : Bool → Fin N) (d : Dir) (q : DenseMACFoldPhase)
    (H : (denseMACFold p).transition .choose (fun i => (bank i).head)=
      some (q,foldMove (fun i => (bank i).head) atTape d)) :
    (denseMACFold p).advance (.choose,bank)=(q,foldMoveBank bank atTape d) := by
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,H,Option.map_some,Option.getD_some]
  refine Prod.ext rfl (funext fun j => ?_)
  unfold foldMove foldMoveBank
  by_cases J : j=atTape false ∨ j=atTape true <;> simp [J]

private theorem foldMark {N : Nat} (p : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (cp cr : List Bool) (H : ∀ v, bank (p.count v)=seedPlace ⟨cp,true::cr⟩ v) :
    let t := foldMoveBank bank p.count .right
    (denseMACFold p).advance (.choose,bank)=(.add (.scan false false),t) ∧
    (∀ v, t (p.count v)=seedPlace ⟨true::cp,cr⟩ v) ∧
    (∀ j, j≠p.count false → j≠p.count true → t j=bank j) := by
  intro t
  have O : (bank (p.count false)).head=true := by rw [H]; rfl
  have B : (bank (p.count true)).head=true := by rw [H]; rfl
  refine ⟨foldMovePaid p bank p.count .right _ (by simp only [denseMACFold,O,B,ite_true]),?_,?_⟩
  · intro v
    cases v <;> simp only [t,foldMoveBank,true_or,or_true,ite_true,H,macSeedRight]
  · intro j A B
    simp only [t,foldMoveBank,A,B,or_self,ite_false]

private theorem foldWordCountDisjoint {N : Nat} (p : DenseMACFoldPorts N) (i : Fin 12) (v : Bool) :
    p.words.address i≠p.count v := by
  intro E
  have H := p.words.selected i
  rw [E,p.away] at H
  cases H

private theorem foldCount {N : Nat} (p : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (cp : List Bool) (H : ∀ v, bank (p.count v)=seedPlace ⟨cp,[]⟩ v) :
    (denseMACFold p).advance (.choose,bank)=(.rewind .rewind,foldMoveBank bank (foldOut p) .left) := by
  have O : (bank (p.count false)).head=false := by rw [H]; rfl
  exact foldMovePaid p bank _ _ _ (by simp only [denseMACFold,O,Bool.false_eq_true,ite_false])

/-- One measured marked record of the resident loop. The arithmetic
and strip certificates concern the observed image only; the fixed
machine takes its mark and data from its own current heads. -/
theorem mountedDenseMACFoldRecord {N : Nat} (p : DenseMACFoldPorts N)
    (bank : Fin N → Tape Bool) (ds : List Digit) (xp yp xt yt op cp cr : List Bool)
    (cs : List DenseMACJoinCell) (x y o m : WordHead)
    (X : represented Digit.x ds<represented Digit.p ds)
    (Y : represented Digit.y ds<represented Digit.p ds)
    (L : cs.length=ds.length)
    (H : residentTapeView p.words (DenseMACPhase.scan false false,bank)=
      (.scan false false,foldStartBank ds xp yp xt yt op))
    (C : (macAppendDone ds xp yp xt yt op).2=macJoinImage cs x y o m false)
    (Marks : ∀ v, bank (p.count v)=seedPlace ⟨cp,true::cr⟩ v) :
    ∃ j≤4*ds.length+7, ∃ t,
      (denseMACFold p).run j (.choose,bank)=(.choose,t) ∧
      residentTapeView p.words (DenseMACJoinPhase.ready,t)=(.ready,macJoinEnd cs x y o m false) ∧
      (∀ v, t (p.count v)=seedPlace ⟨true::cp,cr⟩ v) ∧
      (∀ a, p.words.select a=none → a≠p.count false → a≠p.count true → t a=bank a) ∧
      represented id (macSelectedBits ds)=(represented Digit.x ds+represented Digit.y ds)%represented Digit.p ds := by
  let marked := foldMoveBank bank p.count .right
  obtain ⟨M,MC,MO⟩ := foldMark p bank cp cr Marks
  have W : residentTapeView p.words (DenseMACPhase.scan false false,marked)=
      (.scan false false,foldStartBank ds xp yp xt yt op) := by
    have R : residentTapeView p.words (DenseMACPhase.scan false false,marked)=
        residentTapeView p.words (DenseMACPhase.scan false false,bank) :=
      Prod.ext rfl (funext fun i => MO (p.words.address i)
        (foldWordCountDisjoint p i false) (foldWordCountDisjoint p i true))
    exact R.trans H
  obtain ⟨a,A,u,Add,B,KeepA⟩ := foldAppend p marked ds xp yp xt yt op W
  obtain ⟨b,B',t,Clear,T,KeepB⟩ := foldClear p u cs x y o m
    (Prod.ext rfl ((congrArg Prod.snd B).trans C))
  refine ⟨1+a+b,by omega,t,?_,T,?_,?_,reduced_value ds X Y⟩
  · rw [FixedBitMultitape.run_add,FixedBitMultitape.run_add,FixedBitMultitape.run,M]
    change (denseMACFold p).run b ((denseMACFold p).run a (.add (.scan false false),marked))=_
    rw [Add,Clear]
  · intro v
    exact (KeepB _ (p.away v)).trans ((KeepA _ (p.away v)).trans (MC v))
  · intro i I F T
    exact (KeepB i I).trans ((KeepA i I).trans (MO i F T))

private theorem foldOutView {N : Nat} (p : DenseMACFoldPorts N) (bank : Fin N → Tape Bool) :
    (residentTapeView p.words (DenseMACPhase.rewind,foldMoveBank bank (foldOut p) .left)).2=
      macMoving false .left (residentTapeView p.words (DenseMACPhase.rewind,bank)).2 := by
  apply macExt
  intro i v
  rw [macMovingAt]
  have Inj : Function.Injective p.words.address := by
    intro j l E
    have H := congrArg p.words.select E
    rw [p.words.selected,p.words.selected] at H
    exact Option.some.inj H
  change (if p.words.address (macPort i v)=p.words.address (macPort 5 false) ∨
    p.words.address (macPort i v)=p.words.address (macPort 5 true) then _ else _)=_
  simp only [Inj.eq_iff,macPort,Equiv.symm_apply_eq,Equiv.apply_symm_apply,Prod.mk.injEq]
  cases v <;> by_cases J : i=5 <;> simp [J,residentTapeView]

/-- A real blank count issues the original whole-output rewind once,
including a paid probe even for an empty output. No count or source
cursor is silently relocated. -/
theorem mountedDenseMACFoldRewind {N : Nat} (p : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (cp op : List Bool) (x y m : WordHead)
    (H : residentTapeView p.words (DenseMACPhase.rewind,bank)=
      (.rewind,macBank x y m macBlank macBlank ⟨op,[]⟩))
    (C : ∀ v, bank (p.count v)=seedPlace ⟨cp,[]⟩ v) :
    let t := (denseMACFold p).run (op.length+2) (.choose,bank)
    t.1=.rewind .ready ∧
    residentTapeView p.words (DenseMACPhase.ready,t.2)=
      (.ready,macBank x y m macBlank macBlank ⟨[],op.reverse⟩) ∧
    ∀ a, p.words.select a=none → t.2 a=bank a := by
  let moved := foldMoveBank bank (foldOut p) .left
  have H' : residentTapeView p.words (DenseMACPhase.rewind,moved)=
      (.rewind,macMoving false .left (macBank x y m macBlank macBlank ⟨op,[]⟩)) :=
    Prod.ext rfl ((foldOutView p bank).trans (congrArg (macMoving false .left) (congrArg Prod.snd H)))
  have Run : (denseMACFold p).run (op.length+2) (.choose,bank)=
      let out := (rewindEngine p).run (op.length+1) (.rewind,moved)
      (.rewind out.1,out.2) := by
    rw [show op.length+2=(op.length+1)+1 by omega,FixedBitMultitape.run,foldCount p bank cp C]
    exact foldRewindRun p (.rewind,moved) (op.length+1)
  obtain ⟨V,K⟩ := residentTapeRun p.words denseMACCoefficient (.rewind,moved) (op.length+1)
  have T := V.trans ((congrArg (denseMACCoefficient.run _) H').trans
    (macOutputRun op [] x y m macBlank macBlank))
  rw [List.append_nil] at T
  rw [Run]
  have S := congrArg Prod.snd T
  refine ⟨congrArg DenseMACFoldPhase.rewind (congrArg Prod.fst T),
    Prod.ext rfl S,?_⟩
  intro j J
  refine (K j J).trans ?_
  have U (v : Bool) : j≠foldOut p v := by
    intro E
    have F := p.words.selected (macPort 5 v)
    rw [←show j=p.words.address (macPort 5 v) from E,J] at F
    cases F
  simp only [moved,foldMoveBank,U false,U true,or_self,ite_false]

private theorem macZipMaps {α β γ δ : Type} (f : α → γ) (g : β → δ)
    (l : List α) (r : List β) (E : l.length=r.length) :
    List.zipWith (fun a _ => f a) l r=l.map f ∧
    List.zipWith (fun _ b => g b) l r=r.map g := by
  induction l generalizing r <;> cases r <;> simp_all

private def foldComputedJoin (ds : List Digit) : List DenseMACJoinCell :=
  let r := (scanColumns ds false false).cells
  List.zipWith (fun a b => ⟨a.original.x,a.original.y,false,b.sum,b.diff⟩) r r.reverse

private theorem foldComputedJoinSpec (ds : List Digit) :
    let cs := foldComputedJoin ds
    let r := (scanColumns ds false false).cells
    cs.length=ds.length ∧ cs.map DenseMACJoinCell.product=ds.map Digit.x ∧
    cs.map DenseMACJoinCell.addend=ds.map Digit.y ∧
    cs.map DenseMACJoinCell.sum=(r.map PairBit.sum).reverse ∧
    cs.map DenseMACJoinCell.diff=(r.map PairBit.diff).reverse := by
  intro cs r
  obtain ⟨X,Y,_⟩ := macPulledInputs ds false false
  have E : r.length=r.reverse.length := List.length_reverse.symm
  refine ⟨?_,?_,?_,?_,?_⟩
  · simp only [cs,foldComputedJoin,List.length_zipWith,List.length_reverse,min_self,scanColumns_length]
  · simpa only [cs,foldComputedJoin,List.map_zipWith] using
      ((macZipMaps macX PairBit.sum r r.reverse E).1.trans X)
  · simpa only [cs,foldComputedJoin,List.map_zipWith] using
      ((macZipMaps macY PairBit.diff r r.reverse E).1.trans Y)
  · simpa only [cs,foldComputedJoin,List.map_zipWith,List.map_reverse] using
      (macZipMaps macX PairBit.sum r r.reverse E).2
  · simpa only [cs,foldComputedJoin,List.map_zipWith,List.map_reverse] using
      (macZipMaps macY PairBit.diff r r.reverse E).2

/-- The two sources consist of the exact paired records in order.
Each uses the same literal modulus word, not just its numerical value. -/
def DenseMACRecordsValid (modulus : List Bool) (records : List (List Digit)) : Prop :=
  ∀ ds ∈ records, ds.map Digit.p=modulus ∧ represented Digit.x ds<represented id modulus ∧
    represented Digit.y ds<represented id modulus

/-- Occupied physical views at the common chooser. The modulus is
at the origin with no right suffix beyond its exact width. -/
def DenseMACRecordView {N : Nat} (p : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (modulus : List Bool) (x y o : WordHead) : Prop :=
  (fun j => bank (p.words.address j))=macBank x y ⟨[],modulus⟩ macBlank macBlank o

private theorem foldVerifiedRecord {N : Nat} (p : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (modulus : List Bool) (ds : List Digit) (xp yp xt yt op cp cr : List Bool)
    (D : ds.map Digit.p=modulus)
    (X : represented Digit.x ds<represented id modulus)
    (Y : represented Digit.y ds<represented id modulus)
    (W : DenseMACRecordView p bank modulus ⟨xp,ds.map Digit.x++xt⟩ ⟨yp,ds.map Digit.y++yt⟩ ⟨op,[]⟩)
    (Marks : ∀ v, bank (p.count v)=seedPlace ⟨cp,true::cr⟩ v) :
    ∃ j≤4*modulus.length+7, ∃ t,
      (denseMACFold p).run j (.choose,bank)=(.choose,t) ∧
      DenseMACRecordView p t modulus ⟨(ds.map Digit.x).reverse++xp,xt⟩
        ⟨(ds.map Digit.y).reverse++yp,yt⟩ ⟨(macSelectedBits ds).reverse++op,[]⟩ ∧
      (∀ v, t (p.count v)=seedPlace ⟨true::cp,cr⟩ v) ∧
      ∀ a, p.words.select a=none → a≠p.count false → a≠p.count true → t a=bank a := by
  let cs := foldComputedJoin ds
  obtain ⟨L,P,Q,S,F⟩ := foldComputedJoinSpec ds
  change cs.length=ds.length at L
  change cs.map DenseMACJoinCell.product=ds.map Digit.x at P
  change cs.map DenseMACJoinCell.addend=ds.map Digit.y at Q
  change cs.map DenseMACJoinCell.sum=_ at S
  change cs.map DenseMACJoinCell.diff=_ at F
  have H : residentTapeView p.words (DenseMACPhase.scan false false,bank)=
      (.scan false false,foldStartBank ds xp yp xt yt op) := by
    unfold foldStartBank
    rw [D]
    exact Prod.ext rfl W
  have C : (macAppendDone ds xp yp xt yt op).2=
      macJoinImage cs ⟨xp,xt⟩ ⟨yp,yt⟩ ⟨(macSelectedBits ds).reverse++op,[]⟩ ⟨[],modulus⟩ false := by
    simp only [macAppendDone,macFinishImage,macJoinImage,D,P,Q,S,F,Bool.false_eq_true,ite_false]
  have Mod : represented Digit.p ds=represented id modulus := by
    exact (represented_map id Digit.p ds).symm.trans (congrArg (represented id) D)
  obtain ⟨j,J,t,R,T,M,K,_⟩ := mountedDenseMACFoldRecord p bank ds xp yp xt yt op cp cr
    cs ⟨xp,xt⟩ ⟨yp,yt⟩ ⟨(macSelectedBits ds).reverse++op,[]⟩ ⟨[],modulus⟩ (Mod.symm ▸ X) (Mod.symm ▸ Y) L H C Marks
  have Len := congrArg List.length D
  rw [List.length_map] at Len
  have U := congrArg Prod.snd T
  refine ⟨j,by omega,t,R,?_,M,K⟩
  simpa only [DenseMACRecordView,residentTapeView,macJoinEnd,P,Q,Bool.false_eq_true,ite_false] using U

private def macInputRecords (f : Digit → Bool) (rs : List (List Digit)) : List Bool :=
  rs.flatMap (List.map f)

/-- The coefficient bits from the original scan, with every occupied
position retained (including a high all-zero record). -/
def denseMACRecordBits (rs : List (List Digit)) : List Bool := rs.flatMap macSelectedBits

private theorem foldRecordsLength (m : List Bool) (rs : List (List Digit))
    (A : DenseMACRecordsValid m rs) : (denseMACRecordBits rs).length=rs.length*m.length := by
  induction rs with
  | nil => simp [denseMACRecordBits]
  | cons ds rs IH =>
    have E := congrArg List.length (A ds (List.mem_cons_self ..)).1
    rw [List.length_map] at E
    change (macSelectedBits ds++denseMACRecordBits rs).length=_
    rw [List.length_append,macSelectedLength,E,IH (fun a h => A a (List.mem_cons_of_mem _ h)),List.length_cons,Nat.succ_mul]
    omega

private theorem foldAllRecords {N : Nat} (p : DenseMACFoldPorts N) (m : List Bool) (rs : List (List Digit))
    (bank : Fin N → Tape Bool) (xp yp xt yt op cp : List Bool)
    (A : DenseMACRecordsValid m rs)
    (W : DenseMACRecordView p bank m ⟨xp,macInputRecords Digit.x rs++xt⟩ ⟨yp,macInputRecords Digit.y rs++yt⟩ ⟨op,[]⟩)
    (Marks : ∀ v, bank (p.count v)=seedPlace ⟨cp,List.replicate rs.length true⟩ v) :
    ∃ j≤rs.length*(4*m.length+7), ∃ t,
      (denseMACFold p).run j (.choose,bank)=(.choose,t) ∧
      DenseMACRecordView p t m ⟨(macInputRecords Digit.x rs).reverse++xp,xt⟩
        ⟨(macInputRecords Digit.y rs).reverse++yp,yt⟩ ⟨(denseMACRecordBits rs).reverse++op,[]⟩ ∧
      (∀ v, t (p.count v)=seedPlace ⟨List.replicate rs.length true++cp,[]⟩ v) ∧
      ∀ a, p.words.select a=none → a≠p.count false → a≠p.count true → t a=bank a := by
  induction rs generalizing bank xp yp op cp with
  | nil => exact ⟨0,by omega,bank,rfl,W,Marks,fun _ _ _ _ => rfl⟩
  | cons ds rs IH =>
    obtain ⟨D,X,Y⟩ := A ds (List.mem_cons_self ..)
    have A' : DenseMACRecordsValid m rs := fun d H => A d (List.mem_cons_of_mem _ H)
    have W' : DenseMACRecordView p bank m ⟨xp,ds.map Digit.x++(macInputRecords Digit.x rs++xt)⟩
        ⟨yp,ds.map Digit.y++(macInputRecords Digit.y rs++yt)⟩ ⟨op,[]⟩ := by
      simpa only [macInputRecords,List.flatMap_cons,List.append_assoc] using W
    obtain ⟨i,I,b,R,B,C,K⟩ := foldVerifiedRecord p bank m ds xp yp
      (macInputRecords Digit.x rs++xt) (macInputRecords Digit.y rs++yt) op cp (List.replicate rs.length true)
      D X Y W' Marks
    obtain ⟨j,J,t,S,T,U,V⟩ := IH b ((ds.map Digit.x).reverse++xp) ((ds.map Digit.y).reverse++yp)
      ((macSelectedBits ds).reverse++op) (true::cp) A' B C
    refine ⟨i+j,?_ ,t,?_,?_,?_,fun a H F T => (V a H F T).trans (K a H F T)⟩
    · rw [List.length_cons,Nat.succ_mul]
      omega
    · rw [FixedBitMultitape.run_add,R,S]
    · simpa only [macInputRecords,denseMACRecordBits,List.flatMap_cons,List.reverse_append,List.append_assoc] using T
    · intro v
      simpa only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append] using U v

private theorem macFixedWord {xs ys : List Bool} (L : xs.length=ys.length)
    (E : represented id xs=represented id ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs IH =>
    cases ys with
    | nil => simp at L
    | cons y ys =>
      have K : xs.length=ys.length := Nat.succ.inj L
      cases x <;> cases y <;> simp [represented,bitN] at E
      all_goals first | exact congrArg (List.cons _) (IH K (by omega)) | omega

private def denseMACRecordValue (p : Nat) (ds : List Digit) : Nat :=
  (represented Digit.x ds+represented Digit.y ds)%p

private theorem foldRecordPacking (m : List Bool) (rs : List (List Digit)) (p : Nat)
    (P : represented id m=p) (Prime : 1<p) (A : DenseMACRecordsValid m rs) :
    denseMACRecordBits rs=packFixedBlocks m.length (rs.map (denseMACRecordValue p)) := by
  induction rs with
  | nil => rfl
  | cons ds rs IH =>
    obtain ⟨D,X,Y⟩ := A ds (List.mem_cons_self ..)
    have M : represented Digit.p ds=p := by
      exact (represented_map id Digit.p ds).symm.trans ((congrArg (represented id) D).trans P)
    have L := congrArg List.length D
    rw [List.length_map] at L
    have B : denseMACRecordValue p ds<2^m.length :=
      (Nat.mod_lt _ (by omega)).trans (P ▸ represented_lt id m)
    have T : represented id (canonicalBits m.length (denseMACRecordValue p ds))=denseMACRecordValue p ds := by
      unfold canonicalBits
      rw [represented_map]
      exact (encode_read _ _ 0 0 B (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
    have E : macSelectedBits ds=canonicalBits m.length (denseMACRecordValue p ds) := by
      apply macFixedWord (by rw [macSelectedLength,canonicalBits_length,L])
      rw [T]
      have U : represented id (macSelectedBits ds)=(represented Digit.x ds+represented Digit.y ds)%represented Digit.p ds :=
        reduced_value ds (by omega) (by omega)
      rw [M] at U
      exact U
    simp only [denseMACRecordBits,packFixedBlocks,List.map_cons,List.flatMap_cons] at IH ⊢
    rw [E,IH (fun a h => A a (List.mem_cons_of_mem _ h))]

/-- The existing finite MAC controller consumes just the mounted true
marks and the corresponding occupied input records. It appends every
n-bit reduced record at the actual right blank and rewinds once. The
literal modulus uses its own original n occupied positions; the proof
does not substitute a longer divisor tape (in particular `p < 2^n` by
`represented_lt`) or infer an addend count
from the product. Unread input suffixes and nonparticipating tapes
are unchanged; prior output and high zero records stay occupied. -/
theorem mountedDenseMACFoldAll {N : Nat} (ports : DenseMACFoldPorts N)
    (bank : Fin N → Tape Bool) (m : List Bool) (p : Nat) (rs : List (List Digit))
    (xp yp xt yt op cp : List Bool)
    (Modulus : represented id m=p) (Prime : 1<p) (A : DenseMACRecordsValid m rs)
    (W : DenseMACRecordView ports bank m ⟨xp,macInputRecords Digit.x rs++xt⟩
      ⟨yp,macInputRecords Digit.y rs++yt⟩ ⟨op,[]⟩)
    (Marks : ∀ v, bank (ports.count v)=seedPlace ⟨cp,List.replicate rs.length true⟩ v) :
    ∃ (j : Nat) (out : FixedBitMultitape.Config DenseMACFoldPhase N),
      j≤rs.length*(4*m.length+7)+op.length+rs.length*m.length+2 ∧
      (denseMACFold ports).runToHalt j (.choose,bank)=some (j,out) ∧ out.1=.rewind .ready ∧
      DenseMACRecordView ports out.2 m ⟨(macInputRecords Digit.x rs).reverse++xp,xt⟩
        ⟨(macInputRecords Digit.y rs).reverse++yp,yt⟩
        ⟨[],op.reverse++packFixedBlocks m.length (rs.map (denseMACRecordValue p))⟩ ∧
      (∀ v, out.2 (ports.count v)=seedPlace ⟨List.replicate rs.length true++cp,[]⟩ v) ∧
      ∀ a, ports.words.select a=none → a≠ports.count false → a≠ports.count true → out.2 a=bank a := by
  obtain ⟨i,I,b,R,V,C,K⟩ := foldAllRecords ports m rs bank xp yp xt yt op cp A W Marks
  let x : WordHead := ⟨(macInputRecords Digit.x rs).reverse++xp,xt⟩
  let y : WordHead := ⟨(macInputRecords Digit.y rs).reverse++yp,yt⟩
  let acc := (denseMACRecordBits rs).reverse++op
  let E := denseMACFold ports
  let out := E.run (acc.length+2) (.choose,b)
  obtain ⟨Tag,Read,Keep⟩ := mountedDenseMACFoldRewind ports b (List.replicate rs.length true++cp)
    acc x y ⟨[],m⟩ (Prod.ext rfl V) C
  have Run : E.run (i+(acc.length+2)) (.choose,bank)=out := by
    rw [FixedBitMultitape.run_add,R]
  have Halt : E.step out=none := by
    rw [show out=(.rewind .ready,out.2) from Prod.ext Tag rfl]
    rfl
  obtain ⟨j,J,F⟩ := E.runToHalt_of_run (.choose,bank) (i+(acc.length+2)) (Run.symm ▸ Halt)
  have Exact := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) E (.choose,bank) (E.run (i+(acc.length+2)) (.choose,bank)) _ j F
  have Len : acc.length=rs.length*m.length+op.length := by
    rw [show acc=(denseMACRecordBits rs).reverse++op from rfl,List.length_append,List.length_reverse,foldRecordsLength m rs A]
  refine ⟨j,out,by omega,by simpa only [Run] using Exact,Tag,?_,?_,?_⟩
  · have S : (fun a => out.2 (ports.words.address a))=macBank x y ⟨[],m⟩ macBlank macBlank ⟨[],acc.reverse⟩ :=
      congrArg Prod.snd Read
    have U : acc.reverse=op.reverse++packFixedBlocks m.length (rs.map (denseMACRecordValue p)) := by
      simp only [acc,List.reverse_append,List.reverse_reverse,foldRecordPacking m rs p Modulus Prime A]
    rw [U] at S
    exact S
  · intro v
    exact (Keep _ (ports.away v)).trans (C v)
  · intro a H F T
    exact (Keep a H).trans (K a H F T)

private def macCountIndex {N : Nat} (p : DenseMACFoldPorts N) (j : Fin N) : Option Bool :=
  if j=p.count false then some false else if j=p.count true then some true else none

private theorem macCountIndexAt {N : Nat} (p : DenseMACFoldPorts N) (v : Bool) :
    macCountIndex p (p.count v)=some v := by
  have K : p.count true≠p.count false := fun E => Bool.noConfusion (p.count.injective E)
  cases v <;> simp [macCountIndex,K]

private theorem macCountIndexExact {N : Nat} (p : DenseMACFoldPorts N) (j : Fin N) (v : Bool)
    (H : macCountIndex p j=some v) : j=p.count v := by
  unfold macCountIndex at H
  split at H
  · rename_i E
    cases H
    exact E
  · split at H
    · rename_i E
      cases H
      exact E
    · cases H

private theorem macCountFinite : Finite FlatBaseWipeLanePhase :=
  Finite.of_injective (fun | .gather => (0 : Fin 5) | .erase => 1 | .rewindStart => 2 | .rewind => 3 | .ready => 4)
    (by intro a b E; cases a <;> cases b <;> first | rfl | exact False.elim ((by decide : _≠_) E))

private def macCountReady : FlatBaseWipeLanePhase → Bool
  | .ready => true
  | _ => false

private def macCountInstruction {N : Nat} (p : DenseMACFoldPorts N) (h : Fin N → Bool)
    (a : ReciprocalHighHeadAction) (j : Fin N) : Bool × Option Dir :=
  (mac_origin FactorizationAlgebra.MountedToomFixedSchedule PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction)
    (h j) ((macCountIndex p j).bind (reciprocalHighHeadInstruction a (fun v => h (p.count v))))

private def macCountRewind {N : Nat} (p : DenseMACFoldPorts N) :
    FixedBitMultitape FlatBaseWipeLanePhase N where
  controlFinite := macCountFinite
  transition q h := if macCountReady q then none else
    let g := correctionWipeHeadPlan (h (p.count false)) q
    some (g.1,macCountInstruction p h g.2)

private def macCountImage {N : Nat} (p : DenseMACFoldPorts N) (t : Fin N → Tape Bool) (s : FlatBaseWipeLane) :
    FixedBitMultitape.Config FlatBaseWipeLanePhase N :=
  (s.phase,fun j => match macCountIndex p j with
    | none => t j
    | some v => toomStandardBitTape (s.pair v))

private theorem macCountHeads {N : Nat} (p : DenseMACFoldPorts N) (t : Fin N → Tape Bool)
    (s : FlatBaseWipeLane) (v : Bool) : ((macCountImage p t s).2 (p.count v)).head=(s.pair v).current := by
  simp only [macCountImage,macCountIndexAt]
  rfl

private theorem macCountAction {N : Nat} (p : DenseMACFoldPorts N) (t : Fin N → Tape Bool)
    (s : FlatBaseWipeLane) (a : ReciprocalHighHeadAction) (q : FlatBaseWipeLanePhase) :
    let c := macCountImage p t s
    (q,fun j => macApply (c.2 j) (macCountInstruction p (fun j => (c.2 j).head) a j))=
      macCountImage p t ⟨q,reciprocalHighHeadApply a s.pair⟩ := by
  intro c
  refine Prod.ext rfl (funext fun j => ?_)
  cases H : macCountIndex p j with
  | none =>
    change macApply (c.2 j) (macCountInstruction p (fun j => (c.2 j).head) a j)=_
    simp only [macCountInstruction,H,Option.bind,c,macCountImage]
    exact Tape.write_self _
  | some v =>
    have J := macCountIndexExact p j v H
    subst j
    change macApply (c.2 (p.count v)) (macCountInstruction p (fun j => (c.2 j).head) a (p.count v))=_
    simp only [macCountInstruction,macCountIndexAt,Option.bind,c,macCountImage,reciprocalHighHeadApply]
    let t := s.pair v
    have E (cmd : Option (Bool × ContinuationBitMove)) :
        macApply (toomStandardBitTape t)
          ((mac_origin FactorizationAlgebra.MountedToomFixedSchedule PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction)
            t.current cmd) = toomStandardBitTape (match cmd with
              | none => t
              | some (w,d) => continuationBitStep t w d) := by
      cases cmd with
      | none => exact Tape.write_self (toomStandardBitTape t)
      | some z =>
        rcases z with ⟨w,d⟩
        have R := toomStandardBitInstruction_eq t w d
        cases d <;> exact R
    exact E _

private theorem macCountAdvance {N : Nat} (p : DenseMACFoldPorts N) (t : Fin N → Tape Bool)
    (s : FlatBaseWipeLane) : (macCountRewind p).advance (macCountImage p t s)=
      macCountImage p t (flatBaseWipeLaneTick s).1 := by
  rw [←correctionWipeHeadTick_eq]
  rcases s with ⟨q,b⟩
  by_cases H : macCountReady q=true
  · cases q <;> first | rfl | cases H
  · have K := macCountAction p t ⟨q,b⟩ (correctionWipeHeadPlan (b false).current q).2
        (correctionWipeHeadPlan (b false).current q).1
    have R : ((macCountImage p t ⟨q,b⟩).2 (p.count false)).head=(b false).current :=
      macCountHeads p t ⟨q,b⟩ false
    change (Option.map _ ((macCountRewind p).transition q (fun j => ((macCountImage p t ⟨q,b⟩).2 j).head))).getD _=_
    simp only [macCountRewind,H,R]
    exact K

private theorem macCountRun {N : Nat} (p : DenseMACFoldPorts N) (t : Fin N → Tape Bool)
    (s : FlatBaseWipeLane) (fuel : Nat) : (macCountRewind p).run fuel (macCountImage p t s)=
      macCountImage p t (execute flatBaseWipeLaneTick fuel s).1 := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel IH => rw [FixedBitMultitape.run,macCountAdvance,IH,execute.eq_2]

private def macCountAdmit : FlatBaseWipeLanePhase → Option DenseMACFoldPhase
  | .ready => some .choose
  | _ => none

/-- The measured physical rewind of the old spent count lane. Only
its original ready tag is adopted by the already verified MAC chooser. -/
def denseMACRestoreCount {N : Nat} (p : DenseMACFoldPorts N) :=
  (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseFixed)
    (macCountRewind p) (denseMACFold p) macCountAdmit

/-- Exactly the old physical rewind budget plus its one stationary
ready gate. There is no copy or remount, and the original residue and
every other standard tape are unchanged. -/
theorem mountedDenseMACRestoreCount {N : Nat} (p : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (m : Nat) (w : BaseBitPair) (Spent : WordBitView w ⟨List.replicate m true,[]⟩)
    (On : ∀ v, bank (p.count v)=toomStandardBitTape (w v)) :
    ∃ j≤m+3, ∃ t,
      (denseMACRestoreCount p).run j (.inl .rewindStart,bank)=(.inr .choose,t) ∧
      (∀ v, t (p.count v)=seedPlace ⟨[],List.replicate m true⟩ v) ∧
      ∀ a, a≠p.count false → a≠p.count true → t a=bank a := by
  let M := macCountRewind p
  let s : FixedBitMultitape.Config FlatBaseWipeLanePhase N := (.rewindStart,bank)
  have Init : macCountImage p bank ⟨.rewindStart,w⟩=s := by
    refine Prod.ext rfl (funext fun j => ?_)
    change (match macCountIndex p j with | none => bank j | some v => toomStandardBitTape (w v))=bank j
    cases E : macCountIndex p j with
    | none => rfl
    | some v =>
      rw [macCountIndexExact p j v E]
      exact (On v).symm
  obtain ⟨u,Q,V⟩ := flatBaseWipeRewindRun w (List.replicate m true) Spent
  rw [List.length_replicate] at Q
  have View : WordBitView u ⟨[],List.replicate m true⟩ := by simpa only [List.reverse_replicate] using V
  let z := macCountImage p bank ⟨.ready,u⟩
  have R : M.run (m+2) s=z := by
    rw [←Init,macCountRun,Q]
  have Stop : M.step z=none := rfl
  obtain ⟨i,I,J⟩ := M.runToHalt_of_run s (m+2) (R.symm ▸ Stop)
  have E := (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel)
    M s (M.run (m+2) s) (m+2) i J
  rw [R] at E
  refine ⟨i+1,by omega,z.2,?_,?_,?_⟩
  · exact (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFusePrefix)
      M (denseMACFold p) macCountAdmit s z .choose i E rfl
  · intro v
    simp only [z,macCountImage,macCountIndexAt]
    exact toomStandardWordTape_eq View v
  · intro a A B
    simp only [z,macCountImage,macCountIndex,A,B,ite_false]

set_option maxRecDepth 10000 in
private def foldF7Ports : DenseMACFoldPorts 678 where
  words := macF7Lanes
  count := ⟨fun v => macOld (macF7Spent v),by decide⟩
  away v := by cases v <;> decide

private def foldF7Tail : List Bool := [false,false,true,false,false,true]
private abbrev foldF7Front := residentTapeMachine macOldLanes macDenseCore
private def foldF7Admit (q : MacCore) : Option (FlatBaseWipeLanePhase ⊕ DenseMACFoldPhase) :=
  (macGate q).map (fun _ => .inl .rewindStart)

/-- The original residue and spent count remain on their original
pairs 14 and 6. The original MAC addend, exact modulus, and blank
work/output are parked from startup, with no extra count pair. -/
def f7DenseMACFold :=
  (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseFixed)
    foldF7Front (denseMACRestoreCount foldF7Ports) foldF7Admit

private def foldF7Start : FixedBitMultitape.Config (MacCore ⊕ (FlatBaseWipeLanePhase ⊕ DenseMACFoldPhase)) 678 :=
  let s := macDenseStartAt foldF7Tail
  (.inl s.1,s.2)

private theorem foldF7Entry : ∃ j≤120+(mac_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget)+7, ∃ t,
    f7DenseMACFold.run j foldF7Start=(.inr (.inr .choose),t) ∧
    residentTapeView foldF7Ports.words (DenseMACPhase.scan false false,t)=macF7LocalStartAt foldF7Tail ∧
    ∀ v, t (foldF7Ports.count v)=seedPlace ⟨[],[true,true,true]⟩ v := by
  obtain ⟨j,t,J,H,G,V,Spent⟩ := actualF7DenseMACEntryAt foldF7Tail
  let E := denseMACRestoreCount foldF7Ports
  have Gate : foldF7Admit t.1=some (.inl .rewindStart) := by
    rw [foldF7Admit,G,Option.map_some]
  have Ingress : f7DenseMACFold.run (j+1) foldF7Start=(.inr (.inl .rewindStart),t.2) :=
    (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFusePrefix)
      foldF7Front E foldF7Admit (macDenseStartAt foldF7Tail) t (.inl .rewindStart) j H Gate
  let count : WordHead := ⟨[true,true,true],[]⟩
  obtain ⟨i,I,b,R,Marks,Keep⟩ := mountedDenseMACRestoreCount foldF7Ports t.2 3
    (wordBitMount count) (wordBitMount_view count) Spent
  refine ⟨j+1+i,by omega,b,?_,?_,Marks⟩
  · rw [FixedBitMultitape.run_add,Ingress]
    have Y := (mac_origin CSLibReciprocalSeedTransfer
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      foldF7Front E foldF7Admit (.inl .rewindStart,t.2) i
    rw [R] at Y
    exact Y
  · have K : residentTapeView foldF7Ports.words (DenseMACPhase.scan false false,b)=
        residentTapeView foldF7Ports.words (DenseMACPhase.scan false false,t.2) :=
      Prod.ext rfl (funext fun z => Keep _ (foldWordCountDisjoint foldF7Ports z false)
        (foldWordCountDisjoint foldF7Ports z true))
    exact K.trans V

private def foldF7ThirdColumns : List Digit :=
  [⟨true,false,true⟩,⟨true,false,true⟩,⟨false,true,true⟩]

private def foldF7Output : List Bool := [false,false,false,false,false,true,false,false,false]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The actual resident dense product supplies all three input
coefficients. The same marked loop consumes the pre-mounted 6,4,4,
producing 0,4,0 with the high zero still physically occupied. The
record charge is at most 19 each, plus the old count rewind and one
11-row whole-output rewind;
the old product and addend have been advanced to their actual ends. -/
theorem actual_f7_dense_mac_counted_fold_withView :
    ∃ (j : Nat) (out : FixedBitMultitape.Config (MacCore ⊕ (FlatBaseWipeLanePhase ⊕ DenseMACFoldPhase)) 678),
      j≤120+(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget)+75 ∧
      f7DenseMACFold.runToHalt j foldF7Start=some (j,out) ∧
      out.1=.inr (.inr (.rewind .ready)) ∧
      (∀ v, out.2 (foldOut foldF7Ports v)=seedPlace ⟨[],foldF7Output⟩ v) ∧
      (∀ v, out.2 (foldF7Ports.words.address (macPort 0 v))=seedPlace ⟨macF7Bits.reverse,[]⟩ v) ∧
      (∀ v, out.2 (foldF7Ports.words.address (macPort 1 v))=
        seedPlace ⟨([false,true,true]++foldF7Tail).reverse,[]⟩ v) ∧
      (∀ v, out.2 (foldF7Ports.count v)=seedPlace ⟨[true,true,true],[]⟩ v) ∧
      DenseMACRecordView foldF7Ports out.2 macF7Divisor.rest ⟨macF7Bits.reverse,[]⟩
        ⟨([false,true,true]++foldF7Tail).reverse,[]⟩ ⟨[],foldF7Output⟩ := by
  obtain ⟨a,A,start,Ingress,V,Marks⟩ := foldF7Entry
  let rs := [macF7Columns,macF7SecondColumns,foldF7ThirdColumns]
  have Good : DenseMACRecordsValid macF7Divisor.rest rs := by
    intro d D
    simp only [rs,List.mem_cons,List.not_mem_nil,or_false] at D
    rcases D with rfl|rfl|rfl <;> decide
  let E := denseMACFold foldF7Ports
  have W := congrArg Prod.snd V
  obtain ⟨b,t,B,Done,Ready,Last,Preserve,_⟩ := mountedDenseMACFoldAll foldF7Ports start macF7Divisor.rest 7 rs
    [] [] [] [] [] [] rfl (by decide) Good W Marks
  have L := (E.runToHalt_spec (.choose,start) b b t Done).1
  let z : FixedBitMultitape.Config (MacCore ⊕ (FlatBaseWipeLanePhase ⊕ DenseMACFoldPhase)) 678 := (.inr (.inr t.1),t.2)
  have H : f7DenseMACFold.run (a+b) foldF7Start=z := by
    rw [FixedBitMultitape.run_add,Ingress]
    have F := (mac_origin CSLibReciprocalSeedTransfer
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      (macCountRewind foldF7Ports) E macCountAdmit (.choose,start) b
    have X := (mac_origin CSLibReciprocalSeedTransfer
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      foldF7Front (denseMACRestoreCount foldF7Ports) foldF7Admit (.inr .choose,start) b
    have R : (denseMACRestoreCount foldF7Ports).run b (.inr .choose,start)=(.inr t.1,t.2) :=
      F.trans (congrArg (fun q : FixedBitMultitape.Config DenseMACFoldPhase 678 => (Sum.inr q.1,q.2)) L)
    rw [R] at X
    exact X
  have T : z.1=.inr (.inr (.rewind .ready)) := congrArg (fun r => Sum.inr (Sum.inr r)) Ready
  have Stop : f7DenseMACFold.step z=none := by
    rw [show z=(.inr (.inr (.rewind .ready)),z.2) from Prod.ext T rfl]
    rfl
  obtain ⟨u,U,F⟩ := f7DenseMACFold.runToHalt_of_run foldF7Start (a+b) (H.symm ▸ Stop)
  have Exact := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel)
    f7DenseMACFold foldF7Start (f7DenseMACFold.run (a+b) foldF7Start) _ u F
  have C : b≤68 := B
  refine ⟨u,z,by omega,by simpa only [H] using Exact,T,?_,?_,?_,Preserve,Last⟩
  · intro v
    exact (congrFun Last (macPort 5 v)).trans
      (by rw [macBankAt]; rfl)
  · intro v
    exact (congrFun Last (macPort 0 v)).trans
      (by rw [macBankAt]; rfl)
  · intro v
    exact (congrFun Last (macPort 1 v)).trans
      (by rw [macBankAt]; rfl)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The actual resident dense product supplies all three input
coefficients. The same marked loop consumes the pre-mounted 6,4,4,
producing 0,4,0 with the high zero still physically occupied. The
record charge is at most 19 each, plus the old count rewind and one
11-row whole-output rewind;
the old product and addend have been advanced to their actual ends. -/
theorem actual_f7_dense_mac_counted_fold :
    ∃ (j : Nat) (out : FixedBitMultitape.Config (MacCore ⊕ (FlatBaseWipeLanePhase ⊕ DenseMACFoldPhase)) 678),
      j≤120+(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget)+75 ∧
      f7DenseMACFold.runToHalt j foldF7Start=some (j,out) ∧
      out.1=.inr (.inr (.rewind .ready)) ∧
      (∀ v, out.2 (foldOut foldF7Ports v)=seedPlace ⟨[],foldF7Output⟩ v) ∧
      (∀ v, out.2 (foldF7Ports.words.address (macPort 0 v))=seedPlace ⟨macF7Bits.reverse,[]⟩ v) ∧
      (∀ v, out.2 (foldF7Ports.words.address (macPort 1 v))=
        seedPlace ⟨([false,true,true]++foldF7Tail).reverse,[]⟩ v) ∧
      (∀ v, out.2 (foldF7Ports.count v)=seedPlace ⟨[true,true,true],[]⟩ v) := by
  obtain ⟨j,o,J,H,T,Y,X,A,C,_⟩ := actual_f7_dense_mac_counted_fold_withView
  exact ⟨j,o,J,H,T,Y,X,A,C⟩

/-- The two-track packed alphabet. The original Boolean blank is
00, and the spare code 01 is the separator, not a data or blank cell. -/
def macPackedCode : PackedCell → Bool → Bool
  | .data x, v => wordBitCode x v
  | .sep, v => v

/-- The same standard paired tapes, now viewed in the four-cell alphabet
(blank, two occupied data bits, separator). -/
def macPackedTape (w : PackedHead) (v : Bool) : Tape Bool :=
  Tape.mk₂ (w.past.map (fun x => macPackedCode x v)) (w.rest.map (fun x => macPackedCode x v))

private theorem macPackedAppend (op : List PackedCell) (x : PackedCell) (v : Bool) :
    ((macPackedTape ⟨op,[]⟩ v).write (macPackedCode x v)).move .right=macPackedTape ⟨x::op,[]⟩ v := by
  simp [macPackedTape,Tape.mk₂,Tape.mk',Tape.write,Tape.move,ListBlank.cons_mk,ListBlank.head_mk,ListBlank.tail_mk]

private abbrev frameNumber :=
  mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedRoleNumber

private theorem frameExt {A : Type} {x y : Fin 6 → A}
    (H : ∀ i v, x (seedPort i v)=y (seedPort i v)) : x=y := by
  funext j
  rw [←frameNumber.symm_apply_apply j]
  exact H (frameNumber j).1 (frameNumber j).2

private def frameRow (h : Fin 6 → Bool) (x r : Option Dir) (o : Option PackedCell) (j : Fin 6) :
    Bool × Option Dir :=
  let (i,v) := frameNumber j
  if i=0 then (h j,x) else if i=1 then (h j,r) else
    match o with | none => (h j,none) | some a => (macPackedCode a v,some .right)

private def frameCode : FramingPhase → Fin 7
  | .start => 0
  | .copy => 1
  | .delimiter => 2
  | .rulerBack => 3
  | .outputBack => 4
  | .ready => 5
  | .bad => 6

private theorem frameFinite : Finite FramingPhase :=
  Finite.of_injective frameCode
    (by intro a b E; cases a <;> cases b <;> first | rfl | exact False.elim ((by decide : _≠_) E))

/-- This is the original raw framer up to its right-blank output gate.
The exact-width occupied ruler has no physical sentinel. Its blank
initiates high-zero padding. The separator row pays the left probe,
and the ruler-back fence returns one cell right to the original head. -/
def denseMACFrame : FixedBitMultitape FramingPhase 6 where
  controlFinite := frameFinite
  transition q h :=
    let row := frameRow h
    let src := h (seedPort 0 false)
    let ruler := h (seedPort 1 false)
    match q with
    | .start => some (if src then .copy else .outputBack,row none none none)
    | .copy =>
      if !ruler then some (.delimiter,row none none (some (.data false)))
      else if src then some (.copy,row (some .right) (some .right) (some (.data (h (seedPort 0 true)))))
      else some (.bad,row none none none)
    | .delimiter => some (.rulerBack,row none (some .left) (some .sep))
    | .rulerBack =>
      if ruler then some (.rulerBack,row none (some .left) none)
      else some (.start,row none (some .right) none)
    | .outputBack | .ready | .bad => none

private def frameBack : FramingPhase → Bool
  | .rulerBack => true
  | _ => false

private def frameBank (x r : WordHead) (back : Bool) (o : PackedHead) : Fin 6 → Tape Bool := fun j =>
  let (i,v) := frameNumber j
  if i=0 then seedPlace x v else if i=1 then
    if back then (seedPlace r v).move .left else seedPlace r v
  else macPackedTape o v

private theorem frameBankAt (x r : WordHead) (back : Bool) (o : PackedHead) (i : Fin 3) (v : Bool) :
    frameBank x r back o (seedPort i v)=
      if i=0 then seedPlace x v else if i=1 then
        if back then (seedPlace r v).move .left else seedPlace r v
      else macPackedTape o v := by
  simp only [frameBank,seedPort,Equiv.apply_symm_apply]

private abbrev FrameConfig := FixedBitMultitape.Config FramingPhase 6

private def frameImg (s : RawFramer) : FrameConfig :=
  (s.phase,frameBank s.input ⟨s.ruler.past,s.ruler.rest.dropLast⟩ (frameBack s.phase) s.output)

private def frameGood (s : RawFramer) : Prop :=
  (∃ r, s.ruler.rest=r++[false]) ∧ s.output.rest=[]

private def framePrefixTick (s : RawFramer) : RawFramer × List Bool :=
  match s.phase with | .outputBack => (s,[]) | _ => rawFramerTick s

private theorem frameDrive {p q : FramingPhase} {t : Fin 6 → Tape Bool}
    (x r : Option Dir) (o : Option PackedCell)
    (H : denseMACFrame.transition p (fun j => (t j).head)=
      some (q,frameRow (fun j => (t j).head) x r o)) :
    denseMACFrame.advance (p,t)=(q,fun j => macApply (t j) (frameRow (fun j => (t j).head) x r o j)) := by
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,H,Option.map_some,Option.getD_some]
  rfl

private def frameMoveTape (t : Tape Bool) (d : Option Dir) : Tape Bool :=
  match d with | none => t | some e => t.move e

private def frameWrite (t : Tape Bool) (o : Option PackedCell) (v : Bool) : Tape Bool :=
  match o with
  | none => t
  | some a => (t.write (macPackedCode a v)).move .right

private theorem frameApplied (t : Fin 6 → Tape Bool) (x r : Option Dir) (o : Option PackedCell)
    (i : Fin 3) (v : Bool) :
    macApply (t (seedPort i v)) (frameRow (fun j => (t j).head) x r o (seedPort i v))=
      if i=0 then frameMoveTape (t (seedPort i v)) x else if i=1 then frameMoveTape (t (seedPort i v)) r else
        frameWrite (t (seedPort i v)) o v := by
  simp only [frameRow,seedPort,Equiv.apply_symm_apply]
  fin_cases i
  · cases x with
    | none => exact Tape.write_self (t (seedPort 0 v))
    | some d => exact congrArg (fun a : Tape Bool => a.move d) (Tape.write_self (t (seedPort 0 v)))
  · cases r with
    | none => exact Tape.write_self (t (seedPort 1 v))
    | some d => exact congrArg (fun a : Tape Bool => a.move d) (Tape.write_self (t (seedPort 1 v)))
  · cases o with
    | none => exact Tape.write_self (t (seedPort 2 v))
    | some a => rfl

private theorem frameRowBank {p q : FramingPhase} (x r x' r' : WordHead) (o o' : PackedHead)
    (X R : Option Dir) (O : Option PackedCell)
    (H : denseMACFrame.transition p (fun j => (frameBank x r (frameBack p) o j).head)=
      some (q,frameRow (fun j => (frameBank x r (frameBack p) o j).head) X R O))
    (SX : ∀ v, frameMoveTape (seedPlace x v) X=seedPlace x' v)
    (SR : ∀ v, frameMoveTape (if frameBack p then (seedPlace r v).move .left else seedPlace r v) R=
      (if frameBack q then (seedPlace r' v).move .left else seedPlace r' v))
    (SO : ∀ v, frameWrite (macPackedTape o v) O v=macPackedTape o' v) :
    denseMACFrame.advance (p,frameBank x r (frameBack p) o)=(q,frameBank x' r' (frameBack q) o') := by
  rw [frameDrive X R O H]
  refine Prod.ext rfl (frameExt fun i v => ?_)
  change macApply (frameBank x r (frameBack p) o (seedPort i v))
    (frameRow (fun j => (frameBank x r (frameBack p) o j).head) X R O (seedPort i v)) =
      frameBank x' r' (frameBack q) o' (seedPort i v)
  rw [frameApplied]
  simp only [frameBankAt]
  fin_cases i <;> first | exact SX v | exact SR v | exact SO v

private theorem frameHeads (x r : WordHead) (back : Bool) (o : PackedHead) :
    (∀ v, (frameBank x r back o (seedPort 0 v)).head=(macHead x |> fun d => if v then d.2 else d.1)) ∧
    (frameBank x r back o (seedPort 1 false)).head=
      if back then !r.past.isEmpty else !r.rest.isEmpty := by
  refine ⟨?_,?_⟩
  · intro v
    rcases x with ⟨l,w⟩
    cases w <;> cases v <;> rfl
  · rw [frameBankAt]
    rcases r with ⟨l,w⟩
    cases back
    · cases w <;> rfl
    · cases l with
      | nil => exact macProbe _ _
      | cons a l =>
        have R := macSeedLeft l w a false
        change ((seedPlace ⟨a::l,w⟩ false).move .left).head=true
        rw [R]
        rfl

set_option linter.unusedSimpArgs false in
private theorem frameStep (s : RawFramer) (G : frameGood s) :
    denseMACFrame.advance (frameImg s)=frameImg (framePrefixTick s).1 ∧ frameGood (framePrefixTick s).1 := by
  rcases s with ⟨q,⟨xp,xr⟩,⟨rp,rr⟩,⟨op,orr⟩⟩
  rcases G with ⟨⟨r,rfl⟩,rfl⟩
  cases q with
  | start =>
    cases xr
    · refine ⟨?_,⟨⟨r,rfl⟩,rfl⟩⟩
      simpa only [frameImg,framePrefixTick,rawFramerTick,List.dropLast_concat,List.nil_append,List.dropLast_singleton] using
        (frameRowBank (p:=.start) (q:=.outputBack) ⟨xp,[]⟩ ⟨rp,r⟩ ⟨xp,[]⟩ ⟨rp,r⟩ ⟨op,[]⟩ ⟨op,[]⟩ none none none
          (by simp only [denseMACFrame,frameBankAt]; rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
    · rename_i x xs
      refine ⟨?_,⟨⟨r,rfl⟩,rfl⟩⟩
      simpa only [frameImg,framePrefixTick,rawFramerTick,List.dropLast_concat,List.nil_append,List.dropLast_singleton] using
        (frameRowBank (p:=.start) (q:=.copy) ⟨xp,x::xs⟩ ⟨rp,r⟩ ⟨xp,x::xs⟩ ⟨rp,r⟩ ⟨op,[]⟩ ⟨op,[]⟩ none none none
          (by simp only [denseMACFrame,frameBankAt]; rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
  | copy =>
    cases r with
    | nil =>
      refine ⟨?_,⟨⟨[],rfl⟩,rfl⟩⟩
      simpa only [frameImg,framePrefixTick,rawFramerTick,List.dropLast_concat,List.nil_append,List.dropLast_singleton] using
        (frameRowBank (p:=.copy) (q:=.delimiter) ⟨xp,xr⟩ ⟨rp,[]⟩ ⟨xp,xr⟩ ⟨rp,[]⟩ ⟨op,[]⟩ ⟨.data false::op,[]⟩ none none (some (.data false))
          (by simp only [denseMACFrame,frameBankAt]; rfl) (fun _ => rfl) (fun _ => rfl) (macPackedAppend op (.data false)))
    | cons a r =>
      cases xr with
      | nil =>
        have E : framePrefixTick ⟨.copy,⟨xp,[]⟩,⟨rp,(a::r)++[false]⟩,⟨op,[]⟩⟩=
            (⟨.bad,⟨xp,[]⟩,⟨rp,(a::r)++[false]⟩,⟨op,[]⟩⟩,[]) := by
          cases r <;> rfl
        rw [E]
        refine ⟨?_,⟨⟨a::r,rfl⟩,rfl⟩⟩
        simpa only [frameImg,List.dropLast_concat] using
          (frameRowBank (p:=.copy) (q:=.bad) ⟨xp,[]⟩ ⟨rp,a::r⟩ ⟨xp,[]⟩ ⟨rp,a::r⟩ ⟨op,[]⟩ ⟨op,[]⟩ none none none
            (by simp only [denseMACFrame,frameBankAt]; rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))
      | cons x xs =>
        have E : framePrefixTick ⟨.copy,⟨xp,x::xs⟩,⟨rp,(a::r)++[false]⟩,⟨op,[]⟩⟩=
            (⟨.copy,⟨x::xp,xs⟩,⟨a::rp,r++[false]⟩,⟨.data x::op,[]⟩⟩,[]) := by
          cases r <;> rfl
        rw [E]
        refine ⟨?_,⟨⟨r,rfl⟩,rfl⟩⟩
        simpa only [frameImg,List.dropLast_concat] using
          (frameRowBank (p:=.copy) (q:=.copy) ⟨xp,x::xs⟩ ⟨rp,a::r⟩ ⟨x::xp,xs⟩ ⟨a::rp,r⟩ ⟨op,[]⟩ ⟨.data x::op,[]⟩
            (some .right) (some .right) (some (.data x))
            (by simp only [denseMACFrame,frameBankAt]; rfl) (macSeedRight xp xs x) (macSeedRight rp r a) (macPackedAppend op (.data x)))
  | delimiter =>
    refine ⟨?_,⟨⟨r,rfl⟩,rfl⟩⟩
    simpa only [frameImg,framePrefixTick,rawFramerTick,List.dropLast_concat,List.nil_append,List.dropLast_singleton] using
      (frameRowBank (p:=.delimiter) (q:=.rulerBack) ⟨xp,xr⟩ ⟨rp,r⟩ ⟨xp,xr⟩ ⟨rp,r⟩ ⟨op,[]⟩ ⟨.sep::op,[]⟩ none (some .left) (some .sep)
        rfl (fun _ => rfl) (fun _ => rfl) (macPackedAppend op .sep))
  | rulerBack =>
    cases rp with
    | nil =>
      have H : (frameBank ⟨xp,xr⟩ ⟨[],r⟩ true ⟨op,[]⟩ (seedPort 1 false)).head=false :=
        (frameHeads ⟨xp,xr⟩ ⟨[],r⟩ true ⟨op,[]⟩).2
      refine ⟨?_,⟨⟨r,rfl⟩,rfl⟩⟩
      simpa only [frameImg,framePrefixTick,rawFramerTick,List.dropLast_concat,List.nil_append,List.dropLast_singleton] using
        (frameRowBank (p:=.rulerBack) (q:=.start) ⟨xp,xr⟩ ⟨[],r⟩ ⟨xp,xr⟩ ⟨[],r⟩ ⟨op,[]⟩ ⟨op,[]⟩ none (some .right) none
          (by simp only [denseMACFrame,frameBack,H]; rfl) (fun _ => rfl)
          (fun v => Tape.move_left_right (seedPlace ⟨[],r⟩ v)) (fun _ => rfl))
    | cons a rp =>
      have Drop : (a::(r++[false])).dropLast=a::r := by
        rw [←List.cons_append,List.dropLast_concat]
      have H : (frameBank ⟨xp,xr⟩ ⟨a::rp,r⟩ true ⟨op,[]⟩ (seedPort 1 false)).head=true :=
        (frameHeads ⟨xp,xr⟩ ⟨a::rp,r⟩ true ⟨op,[]⟩).2
      refine ⟨?_,⟨⟨a::r,rfl⟩,rfl⟩⟩
      simpa only [frameImg,framePrefixTick,rawFramerTick,List.dropLast_concat,Drop] using
        (frameRowBank (p:=.rulerBack) (q:=.rulerBack) ⟨xp,xr⟩ ⟨a::rp,r⟩ ⟨xp,xr⟩ ⟨rp,a::r⟩ ⟨op,[]⟩ ⟨op,[]⟩ none (some .left) none
          (by simp only [denseMACFrame,frameBack,H]; rfl) (fun _ => rfl)
          (fun v => congrArg (fun t : Tape Bool => t.move .left) (macSeedLeft rp r a v)) (fun _ => rfl))
  | outputBack => exact ⟨rfl,⟨⟨r,rfl⟩,rfl⟩⟩
  | ready => exact ⟨rfl,⟨⟨r,rfl⟩,rfl⟩⟩
  | bad => exact ⟨rfl,⟨⟨r,rfl⟩,rfl⟩⟩

private theorem frameExecute (s : RawFramer) (G : frameGood s) (i : Nat) :
    denseMACFrame.run i (frameImg s)=frameImg (execute framePrefixTick i s).1 := by
  induction i generalizing s with
  | zero => rfl
  | succ i IH =>
    obtain ⟨E,W⟩ := frameStep s G
    rw [FixedBitMultitape.run,E,IH _ W,execute.eq_2]

private def frameEnded (s : RawFramer) : Prop := s.phase=.outputBack ∨ s.phase=.ready

private theorem frameEndedStep (s : RawFramer) (E : frameEnded s) : frameEnded (rawFramerTick s).1 := by
  rcases s with ⟨q,x,r,⟨l,w⟩⟩
  rcases E with H|H
  · change q=.outputBack at H
    subst q
    cases l
    · exact Or.inr rfl
    · exact Or.inl rfl
  · change q=.ready at H
    subst q
    exact Or.inr rfl

private theorem frameEndedRun (s : RawFramer) (E : frameEnded s) (i : Nat) :
    frameEnded (execute rawFramerTick i s).1 := by
  induction i generalizing s with
  | zero => exact E
  | succ i IH =>
    rw [execute.eq_2]
    exact IH _ (frameEndedStep s E)

private theorem framePrefixTransport (s : RawFramer) (i : Nat)
    (H : (execute rawFramerTick i s).1.phase=.start) :
    execute framePrefixTick i s=execute rawFramerTick i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i IH =>
    have E : s.phase≠.outputBack := by
      intro T
      rcases frameEndedRun s (Or.inl T) (i+1) with L|R
      · rw [H] at L; cases L
      · rw [H] at R; cases R
    have B : framePrefixTick s=rawFramerTick s := by
      unfold framePrefixTick
      split
      · contradiction
      · rfl
    rw [execute.eq_2,execute.eq_2,B]
    have C : (execute rawFramerTick i (rawFramerTick s).1).1.phase=.start := by
      rw [execute.eq_2] at H
      exact H
    dsimp only
    rw [IH _ C]

/-- Paid right-blank framing prefix on the unmodified numbered bank.
There is no physical sentinel allocation or output rewind. The former
ruler and every other unselected tape are as before; the raw source
contents are preserved at their measured endpoint. `outputBack` is
the authenticated packed tape fence, not an executed trim. -/
theorem mountedDenseMACFrameTail {N : Nat} (ports : ResidentTapeLanes 6 N)
    (bank : Fin N → Tape Bool) (n : Nat) (ws : List (List Bool)) (r : List Bool)
    (W : r.length=n) (Pos : 0<n) (Each : ∀ bits ∈ ws, bits.length=n)
    (On : residentTapeView ports (FramingPhase.start,bank)=
      (.start,frameBank ⟨[],ws.flatten⟩ ⟨[],r⟩ false ⟨[],[]⟩)) :
    let t := (residentTapeMachine ports denseMACFrame).run ((2*n+4)*ws.length+1) (.start,bank)
    t.1=.outputBack ∧
    residentTapeView ports t=(.outputBack,frameBank ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false ⟨(framedWords ws).reverse,[]⟩) ∧
    ∀ a, ports.select a=none → t.2 a=bank a := by
  let s : RawFramer := ⟨.start,⟨[],ws.flatten⟩,⟨[],r++[false]⟩,⟨[],[]⟩⟩
  let z : RawFramer := ⟨.start,⟨ws.flatten.reverse,[]⟩,⟨[],r++[false]⟩,⟨(framedWords ws).reverse,[]⟩⟩
  have R : execute rawFramerTick ((2*n+4)*ws.length) s=(z,[]) := by
    simpa only [s,z,List.append_nil] using
      (mac_origin PrimeFieldFactorization.RawCoefficientFraming PrimeFieldTapeLedger.ReducedAddTape.frameWords)
        n ws r [] [] false [] W Pos Each
  have P := (framePrefixTransport s ((2*n+4)*ws.length) (by rw [R])).trans R
  have G : frameGood s := ⟨⟨r,rfl⟩,rfl⟩
  have H := frameExecute s G ((2*n+4)*ws.length)
  rw [P] at H
  have A : frameImg s=(.start,frameBank ⟨[],ws.flatten⟩ ⟨[],r⟩ false ⟨[],[]⟩) := by
    simp only [s,frameImg,List.dropLast_concat,frameBack]
  have End : denseMACFrame.advance (frameImg z)=frameImg {z with phase:=.outputBack} :=
    (frameStep z ⟨⟨r,rfl⟩,rfl⟩).1
  have T : denseMACFrame.run ((2*n+4)*ws.length+1) (frameImg s)=frameImg {z with phase:=.outputBack} := by
    rw [FixedBitMultitape.run_add,H,FixedBitMultitape.run,End]
    rfl
  obtain ⟨B,K⟩ := residentTapeRun ports denseMACFrame (.start,bank) ((2*n+4)*ws.length+1)
  have VF := B.trans ((congrArg (denseMACFrame.run _) (On.trans A.symm)).trans T)
  have C : frameImg {z with phase:=.outputBack}=
      (.outputBack,frameBank ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false ⟨(framedWords ws).reverse,[]⟩) := by
    simp only [z,frameImg,List.dropLast_concat,frameBack]
  exact ⟨congrArg Prod.fst (VF.trans C),VF.trans C,K⟩

private def frameMacRole (i : Fin 3) : Fin 6 := (![5,2,3] : Fin 3 → Fin 6) i
private def frameMacAddress (i : Fin 6) : Fin 12 :=
  macPort (frameMacRole (frameNumber i).1) (frameNumber i).2

private theorem frameMacAddressAt (i : Fin 3) (v : Bool) :
    frameMacAddress (seedPort i v)=macPort (frameMacRole i) v := by
  simp only [frameMacAddress,seedPort,Equiv.apply_symm_apply]

private def frameMacSelect (j : Fin 12) : Option (Fin 6) :=
  let (i,v) := macNumber j
  if i=5 then some (seedPort 0 v) else if i=2 then some (seedPort 1 v) else if i=3 then some (seedPort 2 v) else none

private theorem frameMacSelectAt (i : Fin 6) (v : Bool) :
    frameMacSelect (macPort i v)=
      (if i=5 then some (seedPort 0 v) else if i=2 then some (seedPort 1 v) else if i=3 then some (seedPort 2 v) else none) := by
  simp only [frameMacSelect,macPort,Equiv.apply_symm_apply]

private theorem frameMacSelectedAt (i : Fin 3) (v : Bool) :
    frameMacSelect (frameMacAddress (seedPort i v))=some (seedPort i v) := by
  rw [frameMacAddressAt,frameMacSelectAt]
  fin_cases i <;> rfl

private theorem frameMacSelected (j : Fin 6) : frameMacSelect (frameMacAddress j)=some j := by
  have K : seedPort (frameNumber j).1 (frameNumber j).2=j := frameNumber.symm_apply_apply j
  rw [←K]
  exact frameMacSelectedAt _ _

private theorem frameMacExactAt (k : Fin 6) (v : Bool) (i : Fin 6) (H : frameMacSelect (macPort k v)=some i) :
    frameMacAddress i=macPort k v := by
  rw [frameMacSelectAt] at H
  fin_cases k <;> cases H <;> rw [frameMacAddressAt] <;> rfl

private theorem frameMacExact (j : Fin 12) (i : Fin 6) (H : frameMacSelect j=some i) :
    frameMacAddress i=j := by
  have K : macPort (macNumber j).1 (macNumber j).2=j := macNumber.symm_apply_apply j
  rw [←K] at H ⊢
  exact frameMacExactAt _ _ _ H

/-- Shared projection for both framing modes: the result, modulus ruler,
and first erased arithmetic strip already live in these exact lanes. -/
def denseMACFrameLanes {N : Nat} (ports : DenseMACFoldPorts N) : ResidentTapeLanes 6 N where
  address i := ports.words.address (frameMacAddress i)
  select j := (ports.words.select j).bind frameMacSelect
  selected i := by rw [ports.words.selected]; exact frameMacSelected i
  exactSelect j i H := by
    cases E : ports.words.select j with
    | none => rw [E] at H; cases H
    | some a =>
      rw [E] at H
      exact (congrArg ports.words.address (frameMacExact a i H)).trans (ports.words.exactSelect j a E)

private def f7FrameLanes : ResidentTapeLanes 6 678 := denseMACFrameLanes foldF7Ports

private def f7FrameRaw : List (List Bool) := [[false,false,false],[false,false,true],[false,false,false]]
private abbrev F7MACControl := MacCore ⊕ (FlatBaseWipeLanePhase ⊕ DenseMACFoldPhase)
private def f7FrameAdmit : F7MACControl → Option FramingPhase
  | .inr (.inr (.rewind .ready)) => some .start
  | _ => none

/-- The framer reuses the actual MAC raw output, its exact-width modulus
ruler and its erased first strip. The bank size does not change. -/
def f7DenseMACFrame :=
  (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseFixed)
    f7DenseMACFold (residentTapeMachine f7FrameLanes denseMACFrame) f7FrameAdmit

private def f7DenseMACFrameStart : FixedBitMultitape.Config (F7MACControl ⊕ FramingPhase) 678 :=
  (.inl foldF7Start.1,foldF7Start.2)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The original F7 MAC output is framed in place on its same board.
All 15 encoded cells, including all three separators and the high
zero coefficient, wait at the right blank for a future trim phase. -/
theorem actual_f7_dense_mac_frame_tail :
    ∃ (j : Nat) (out : FixedBitMultitape.Config (F7MACControl ⊕ FramingPhase) 678),
      j≤120+(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget)+107 ∧
      f7DenseMACFrame.runToHalt j f7DenseMACFrameStart=some (j,out) ∧ out.1=.inr .outputBack ∧
      (∀ v, out.2 (f7FrameLanes.address (seedPort 2 v))=macPackedTape ⟨(framedWords f7FrameRaw).reverse,[]⟩ v) ∧
      (∀ v, out.2 (foldOut foldF7Ports v)=seedPlace ⟨foldF7Output.reverse,[]⟩ v) ∧
      (∀ v, out.2 (foldF7Ports.words.address (macPort 2 v))=seedPlace macF7Divisor v) ∧
      (∀ v, out.2 (foldF7Ports.count v)=seedPlace ⟨[true,true,true],[]⟩ v) ∧
      (framedWords f7FrameRaw).length=15 := by
  obtain ⟨a,u,A,Mac,Phase,_,_,_,Marks,View⟩ := actual_f7_dense_mac_counted_fold_withView
  let E := residentTapeMachine f7FrameLanes denseMACFrame
  have Gate : f7FrameAdmit u.1=some .start := by rw [Phase]; rfl
  have Prefix : f7DenseMACFrame.run (a+1) f7DenseMACFrameStart=(.inr .start,u.2) :=
    (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFusePrefix)
      f7DenseMACFold E f7FrameAdmit foldF7Start u .start a Mac Gate
  have Input : residentTapeView f7FrameLanes (FramingPhase.start,u.2)=
      (.start,frameBank ⟨[],f7FrameRaw.flatten⟩ macF7Divisor false ⟨[],[]⟩) := by
    refine Prod.ext rfl (frameExt fun i v => ?_)
    change u.2 (foldF7Ports.words.address (frameMacAddress (seedPort i v)))=
      frameBank ⟨[],f7FrameRaw.flatten⟩ macF7Divisor false ⟨[],[]⟩ (seedPort i v)
    rw [frameMacAddressAt,frameBankAt]
    have R := congrFun View (macPort (frameMacRole i) v)
    rw [macBankAt] at R
    fin_cases i <;> exact R
  have Each : ∀ bits ∈ f7FrameRaw, bits.length=3 := by
    intro x X
    simp only [f7FrameRaw,List.mem_cons,List.not_mem_nil,or_false] at X
    rcases X with rfl|rfl|rfl <;> rfl
  obtain ⟨Ready,Read,Keep⟩ := mountedDenseMACFrameTail f7FrameLanes u.2 3 f7FrameRaw macF7Divisor.rest rfl (by decide) Each Input
  let t := E.run 31 (.start,u.2)
  let z : FixedBitMultitape.Config (F7MACControl ⊕ FramingPhase) 678 := (.inr t.1,t.2)
  have R : f7DenseMACFrame.run (a+1+31) f7DenseMACFrameStart=z := by
    rw [FixedBitMultitape.run_add,Prefix]
    exact (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFuseRightRun)
      f7DenseMACFold E f7FrameAdmit (.start,u.2) 31
  have T : z.1=.inr .outputBack := congrArg Sum.inr Ready
  have Stop : f7DenseMACFrame.step z=none := by
    rw [show z=(.inr .outputBack,z.2) from Prod.ext T rfl]
    rfl
  obtain ⟨i,I,J⟩ := f7DenseMACFrame.runToHalt_of_run f7DenseMACFrameStart (a+1+31) (R.symm ▸ Stop)
  have Exact := (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel)
    f7DenseMACFrame f7DenseMACFrameStart (f7DenseMACFrame.run (a+1+31) f7DenseMACFrameStart) _ i J
  have B : (fun j => t.2 (f7FrameLanes.address j))=
      frameBank ⟨foldF7Output.reverse,[]⟩ macF7Divisor false ⟨(framedWords f7FrameRaw).reverse,[]⟩ :=
    congrArg Prod.snd Read
  refine ⟨i,z,by omega,by simpa only [R] using Exact,T,?_,?_,?_,?_,rfl⟩
  · intro v
    exact (congrFun B (seedPort 2 v)).trans (by rw [frameBankAt]; rfl)
  · intro v
    have Q : f7FrameLanes.address (seedPort 0 v)=foldOut foldF7Ports v :=
      congrArg foldF7Ports.words.address (frameMacAddressAt 0 v)
    rw [←Q]
    exact (congrFun B (seedPort 0 v)).trans (by rw [frameBankAt]; rfl)
  · intro v
    have Q : f7FrameLanes.address (seedPort 1 v)=foldF7Ports.words.address (macPort 2 v) :=
      congrArg foldF7Ports.words.address (frameMacAddressAt 1 v)
    rw [←Q]
    exact (congrFun B (seedPort 1 v)).trans (by rw [frameBankAt]; rfl)
  · intro v
    have H : f7FrameLanes.select (foldF7Ports.count v)=none := by
      change ((foldF7Ports.words.select (foldF7Ports.count v)).bind frameMacSelect)=none
      rw [foldF7Ports.away]
      rfl
    exact (Keep _ H).trans (Marks v)

private abbrev MACTailPhase := PublicHigherDerivativeTrim.Phase
private abbrev MACTail := PublicHigherDerivativeTrim.Trim
private abbrev macTailRef := PublicRemainderDecision.tailTick
private abbrev macTailCfg := FixedBitMultitape.Config MACTailPhase 2

/-- Read exactly the four codes used by the physical framer. In
particular an occupied data zero cannot terminate the trim. -/
def macPackedRead (h : Bool → Bool) : Option PackedCell :=
  if h false then some (.data (h true)) else if h true then some .sep else none

private def macTailCode : MACTailPhase → Fin 12
  | .seek => 0 | .tail => 1 | .probe false false => 2 | .probe false true => 3
  | .probe true false => 4 | .probe true true => 5 | .replayZero => 6
  | .eraseSep => 7 | .eraseBits => 8 | .rewind => 9 | .done => 10 | .bad => 11

private theorem macTailFinite : Finite MACTailPhase :=
  Finite.of_injective macTailCode (by
    intro a b E
    cases a <;> cases b <;> repeat (first | rfl | cases ‹Bool› | exact False.elim ((by decide : _≠_) E)))

private def macTailOffset : MACTailPhase → Bool
  | .tail | .probe _ _ | .eraseSep | .eraseBits | .rewind => true
  | _ => false

private def macTailRow {N : Nat} (h : Fin N → Bool) (erase : Bool) (d : Option Dir)
    (j : Fin N) : Bool × Option Dir := (if erase then false else h j,d)

/-- Original tail controls on a literal packed bit pair. Offset phases
read the logical left neighbor at the actual head. The replay/erase
retags and the done row account for that offset without a free reset. -/
def denseMACTail : FixedBitMultitape MACTailPhase 2 where
  controlFinite := macTailFinite
  transition p h :=
    let c := macPackedRead (fun v => h (finTwoEquiv.symm v))
    let row := macTailRow h
    let left := row false (some .left)
    let right := row false (some .right)
    let still := row false none
    let erase := row true (some .left)
    match p with
    | .tail => match c with
      | none => none
      | some .sep => some (.probe false false,left)
      | _ => some (.bad,right)
    | .probe b nz => match c with
      | some (.data d) => some (.probe true (nz || d),left)
      | _ => if b then if nz then some (.rewind,still) else some (.replayZero,right) else some (.bad,right)
    | .replayZero => match c with
      | some (.data false) => some (.replayZero,right)
      | some .sep => some (.eraseSep,still)
      | _ => some (.bad,still)
    | .eraseSep => match c with
      | some .sep => some (.eraseBits,erase)
      | _ => some (.bad,right)
    | .eraseBits => match c with
      | some (.data false) => some (.eraseBits,erase)
      | some (.data true) => some (.bad,right)
      | _ => some (.tail,still)
    | .rewind => match c with
      | none => some (.done,right)
      | some _ => some (.rewind,left)
    | .seek | .done | .bad => none

private def macTailTape (s : MACTail) (v : Bool) : Tape Bool :=
  if macTailOffset s.phase then (macPackedTape s.word v).move .left else macPackedTape s.word v

private def macTailImage (s : MACTail) : macTailCfg :=
  (s.phase,fun j => macTailTape s (finTwoEquiv j))

private def macTailGood (s : MACTail) : Prop :=
  match s.phase with
  | .seek => False
  | .tail | .eraseSep | .eraseBits => s.word.rest=[]
  | .probe _ _ | .replayZero => ∃ bs, s.word.rest=packet bs
  | _ => True

private theorem macPackedLeft (l r : List PackedCell) (x : PackedCell) (v : Bool) :
    (macPackedTape ⟨x::l,r⟩ v).move .left=macPackedTape ⟨l,x::r⟩ v := by
  simp only [macPackedTape,Tape.mk₂,List.map_cons,Tape.move_left_mk',
    ListBlank.tail_mk,ListBlank.head_mk,List.tail_cons,List.headI_cons,ListBlank.cons_mk]

private theorem macPackedRight (l r : List PackedCell) (x : PackedCell) (v : Bool) :
    (macPackedTape ⟨l,x::r⟩ v).move .right=macPackedTape ⟨x::l,r⟩ v := by
  rw [←macPackedLeft l r x v,Tape.move_left_right]

private theorem macPackedReadRight (w : PackedHead) :
    macPackedRead (fun v => (macPackedTape w v).head)=w.rest.head? := by
  rcases w with ⟨l,r⟩
  cases r with
  | nil => rfl
  | cons c r => cases c with | sep => rfl | data b => cases b <;> rfl

private theorem macPackedReadLeft (w : PackedHead) :
    macPackedRead (fun v => ((macPackedTape w v).move .left).head)=w.past.head? := by
  rcases w with ⟨l,r⟩
  cases l with
  | nil => rfl
  | cons c l =>
    have E : (fun v => ((macPackedTape ⟨c::l,r⟩ v).move .left).head)=fun v => (macPackedTape ⟨l,c::r⟩ v).head :=
      funext fun v => congrArg Tape.head (macPackedLeft l r c v)
    rw [E,macPackedReadRight]
    rfl

private theorem macTailReadImage (s : MACTail) :
    macPackedRead (fun v => ((macTailImage s).2 (finTwoEquiv.symm v)).head)=
      if macTailOffset s.phase then s.word.past.head? else s.word.rest.head? := by
  simp only [macTailImage,Equiv.apply_symm_apply,macTailTape]
  split
  · exact macPackedReadLeft s.word
  · exact macPackedReadRight s.word

private def macTailEffect (t : Tape Bool) (e : Bool) (d : Option Dir) : Tape Bool :=
  frameMoveTape (if e then t.write false else t) d

private theorem macTailDrive (s z : MACTail) (e : Bool) (d : Option Dir)
    (H : denseMACTail.transition s.phase (fun i => ((macTailImage s).2 i).head)=
      some (z.phase,macTailRow (fun i => ((macTailImage s).2 i).head) e d))
    (K : ∀ v, macTailEffect (macTailTape s v) e d=macTailTape z v) :
    denseMACTail.advance (macTailImage s)=macTailImage z := by
  have E : denseMACTail.transition (macTailImage s).1 (fun i => ((macTailImage s).2 i).head)=_ := H
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,E,Option.map_some,Option.getD_some]
  refine Prod.ext rfl (funext fun i => ?_)
  change macApply (macTailTape s (finTwoEquiv i)) _=macTailTape z (finTwoEquiv i)
  rw [←K (finTwoEquiv i)]
  cases e <;> cases d
  · exact Tape.write_self (macTailTape s (finTwoEquiv i))
  · rename_i d
    exact congrArg (fun t : Tape Bool => t.move d) (Tape.write_self (macTailTape s (finTwoEquiv i)))
  · rfl
  · rfl

private theorem macPackedEraseLeft (l : List PackedCell) (c : PackedCell) (v : Bool) :
    (((macPackedTape ⟨c::l,[]⟩ v).move .left).write false).move .left=
      (macPackedTape ⟨l,[]⟩ v).move .left := by
  rw [macPackedLeft]
  rfl

private theorem macTailBodyLeft (p q : MACTailPhase) (l r : List PackedCell) (x : PackedCell)
    (P : macTailOffset p=true) (Q : macTailOffset q=true) (v : Bool) :
    macTailEffect (macTailTape ⟨p,⟨x::l,r⟩⟩ v) false (some .left)=macTailTape ⟨q,⟨l,x::r⟩⟩ v := by
  simp only [macTailEffect,macTailTape,P,Q,ite_true,ite_false,Bool.false_eq_true,macPackedLeft]
  rfl

private theorem macTailUnshift (p q : MACTailPhase) (w : PackedHead) (P : macTailOffset p=true)
    (Q : macTailOffset q=false) (v : Bool) :
    macTailEffect (macTailTape ⟨p,w⟩ v) false (some .right)=macTailTape ⟨q,w⟩ v := by
  simp only [macTailEffect,macTailTape,P,Q,ite_true,ite_false,Bool.false_eq_true]
  exact Tape.move_left_right (macPackedTape w v)

private theorem macTailErase (p q : MACTailPhase) (l : List PackedCell) (x : PackedCell)
    (P : macTailOffset p=true) (Q : macTailOffset q=true) (v : Bool) :
    macTailEffect (macTailTape ⟨p,⟨x::l,[]⟩⟩ v) true (some .left)=macTailTape ⟨q,⟨l,[]⟩⟩ v := by
  simp only [macTailEffect,macTailTape,P,Q,ite_true]
  exact macPackedEraseLeft l x v

set_option linter.unusedSimpArgs false in
private theorem macTailProbeFence (seen nz : Bool) (l : List PackedCell) (bs : List Bool)
    (H : l=[] ∨ ∃ l',l=.sep::l') :
    let s : MACTail := ⟨.probe seen nz,⟨l,packet bs⟩⟩
    denseMACTail.advance (macTailImage s)=macTailImage (macTailRef s).1 ∧ macTailGood (macTailRef s).1 := by
  rcases H with rfl|⟨l,rfl⟩ <;> cases seen <;> cases nz <;>
    refine ⟨?_,?_⟩ <;> try exact True.intro
  all_goals
    try (simp only [macTailRef,PublicRemainderDecision.tailTick,PublicRemainderDecision.erased,
      PublicHigherDerivativeTrim.trimTick,macTailGood,Bool.false_eq_true,ite_true,ite_false]; exact ⟨bs,rfl⟩)
  all_goals
    first
    | apply macTailDrive (e:=false) (d:=some .right)
      · simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl
      · exact macTailUnshift _ _ _ rfl rfl
    | apply macTailDrive (e:=false) (d:=none)
      · simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl
      · intro v; rfl

set_option linter.unusedSimpArgs false in
private theorem macTailStep (s : MACTail) (G : macTailGood s) :
    denseMACTail.advance (macTailImage s)=macTailImage (macTailRef s).1 ∧ macTailGood (macTailRef s).1 := by
  rcases s with ⟨p,⟨l,r⟩⟩
  cases p with
  | seek => exact False.elim G
  | tail =>
    change r=[] at G
    subst r
    cases l with
    | nil => exact ⟨rfl,rfl⟩
    | cons c l =>
      cases c with
      | data x =>
        exact ⟨macTailDrive _ _ false (some .right)
          (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
          (macTailUnshift _ _ _ rfl rfl),True.intro⟩
      | sep =>
        exact ⟨macTailDrive _ _ false (some .left)
          (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
          (macTailBodyLeft _ _ l [] .sep rfl rfl),⟨[],rfl⟩⟩
  | probe seen nz =>
    obtain ⟨bs,rfl⟩ : ∃ bs,r=packet bs := G
    cases l with
    | nil => exact macTailProbeFence seen nz [] bs (Or.inl rfl)
    | cons c l =>
      cases c with
      | sep => exact macTailProbeFence seen nz (.sep::l) bs (Or.inr ⟨l,rfl⟩)
      | data x =>
        exact ⟨macTailDrive _ _ false (some .left)
          (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
          (macTailBodyLeft _ _ l (packet bs) (.data x) rfl rfl),⟨x::bs,rfl⟩⟩
  | replayZero =>
    obtain ⟨bs,rfl⟩ : ∃ bs,r=packet bs := G
    cases bs with
    | nil =>
      exact ⟨macTailDrive _ _ false none
        (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
        (fun v => (macPackedLeft l [] .sep v).symm),rfl⟩
    | cons x xs =>
      cases x
      · exact ⟨macTailDrive _ _ false (some .right)
          (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
          (macPackedRight l (packet xs) (.data false)),⟨xs,rfl⟩⟩
      · exact ⟨macTailDrive _ _ false none
          (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
          (fun _ => rfl),True.intro⟩
  | eraseSep =>
    change r=[] at G
    subst r
    cases l with
    | nil => exact ⟨macTailDrive _ _ false (some .right)
        (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
        (macTailUnshift _ _ _ rfl rfl),True.intro⟩
    | cons c l =>
      cases c with
      | sep => exact ⟨macTailDrive _ _ true (some .left)
          (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
          (macTailErase _ _ l .sep rfl rfl),rfl⟩
      | data x => exact ⟨macTailDrive _ _ false (some .right)
          (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
          (macTailUnshift _ _ _ rfl rfl),True.intro⟩
  | eraseBits =>
    change r=[] at G
    subst r
    cases l with
    | nil => exact ⟨macTailDrive _ _ false none
        (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl) (fun _ => rfl),rfl⟩
    | cons c l =>
      cases c with
      | sep => exact ⟨macTailDrive _ _ false none
          (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl) (fun _ => rfl),rfl⟩
      | data x =>
        cases x
        · exact ⟨macTailDrive _ _ true (some .left)
            (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
            (macTailErase _ _ l (.data false) rfl rfl),rfl⟩
        · exact ⟨macTailDrive _ _ false (some .right)
            (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
            (macTailUnshift _ _ _ rfl rfl),True.intro⟩
  | rewind =>
    cases l with
    | nil => exact ⟨macTailDrive _ _ false (some .right)
        (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
        (macTailUnshift _ _ _ rfl rfl),True.intro⟩
    | cons c l => exact ⟨macTailDrive _ _ false (some .left)
        (by simp only [denseMACTail,macTailReadImage,macTailOffset]; rfl)
        (macTailBodyLeft _ _ l r c rfl rfl),True.intro⟩
  | done => exact ⟨rfl,True.intro⟩
  | bad => exact ⟨rfl,True.intro⟩

private theorem macTailRun (s : MACTail) (G : macTailGood s) (i : Nat) :
    denseMACTail.run i (macTailImage s)=macTailImage (execute macTailRef i s).1 := by
  induction i generalizing s with
  | zero => rfl
  | succ i IH =>
    obtain ⟨E,W⟩ := macTailStep s G
    rw [FixedBitMultitape.run,E,IH _ W,execute.eq_2]

private theorem macTailOnBank {N : Nat} (ports : ResidentTapeLanes 2 N) (bank : Fin N → Tape Bool)
    (s z : MACTail) (i : Nat) (G : macTailGood s)
    (On : residentTapeView ports (s.phase,bank)=macTailImage s)
    (H : execute macTailRef i s=(z,[])) :
    let t := (residentTapeMachine ports denseMACTail).run i (s.phase,bank)
    residentTapeView ports t=macTailImage z ∧ ∀ j, ports.select j=none → t.2 j=bank j := by
  obtain ⟨P,Q⟩ := residentTapeRun ports denseMACTail (s.phase,bank) i
  have W := macTailRun s G i
  rw [H] at W
  exact ⟨P.trans ((congrArg (denseMACTail.run i) On).trans W),Q⟩

private theorem macTailBoardImage {N : Nat} (ports : ResidentTapeLanes 2 N) (bank : Fin N → Tape Bool)
    (w : PackedHead) (On : ∀ v, bank (ports.address (finTwoEquiv.symm v))=(macPackedTape w v).move .left) :
    residentTapeView ports (PublicHigherDerivativeTrim.Phase.tail,bank)=macTailImage ⟨.tail,w⟩ := by
  refine Prod.ext rfl (funext fun j => ?_)
  rw [←finTwoEquiv.symm_apply_apply j]
  change bank (ports.address (finTwoEquiv.symm (finTwoEquiv j)))=
    (macPackedTape w (finTwoEquiv (finTwoEquiv.symm (finTwoEquiv j)))).move .left
  rw [Equiv.apply_symm_apply,On]

private theorem macTailPackedBoundary (r : List (List Bool)) (l : List PackedCell)
    (H : PublicHigherDerivativeTrim.boundary l=true) :
    PublicHigherDerivativeTrim.boundary ((framedWords r).reverse++l)=true := by
  induction r generalizing l with
  | nil => exact H
  | cons a r IH =>
    simp only [framedWords,List.flatMap_cons,List.reverse_append,List.append_assoc]
    apply IH
    simp [packet,List.reverse_append,PublicHigherDerivativeTrim.boundary]

private theorem macTailAcceptingProbe (w d : Nat) (past : List PackedCell)
    (bits : List Bool) (L : bits.length=w) (Pos : 0<w)
    (B : PublicHigherDerivativeTrim.boundary past=true) (NZ : bits.any id=true) :
    let s : MACTail :=
      ⟨.tail,⟨((past.reverse++packet bits)++PublicHigherDerivativeTrim.zeroSuffix w d).reverse,[]⟩⟩
    let u : MACTail := ⟨.probe true true,⟨past,packet bits⟩⟩
    let z : MACTail := ⟨.rewind,⟨past,packet bits⟩⟩
    execute macTailRef (d*PublicHigherDerivativeTrim.zeroCost w+(1+w)) s=(u,[]) ∧
      macTailRef u=(z,[]) ∧
      execute macTailRef (past.length+1) z=(⟨.done,⟨[],past.reverse++packet bits⟩⟩,[]) := by
  intro s u z
  let left := (packet bits).reverse++past
  let afterZeros : MACTail := ⟨.tail,⟨left,[]⟩⟩
  let afterSep : MACTail := ⟨.probe false false,⟨bits.reverse.map PackedCell.data++past,[.sep]⟩⟩
  have P : PublicHigherDerivativeTrim.boundary left=true :=
    (mac_origin FactorizationAlgebra.PublicRemainderDecision
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision.packetBoundary) bits past
  have Zeros := PublicHigherDerivativeTrim.removeZeros w d left Pos P
  have Sep : PublicHigherDerivativeTrim.trimTick afterZeros=(afterSep,[]) := by
    simp [afterZeros,afterSep,left,packet,List.reverse_append,
      PublicHigherDerivativeTrim.trimTick,List.map_reverse]
  have Nonempty : bits.isEmpty=false := by
    cases bits <;> first | rfl | simp at NZ
  have Col := (mac_origin FactorizationAlgebra.PublicHigherDerivativeTrim
    PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim.collect) bits.reverse past [.sep] false false
  have Words : execute PublicHigherDerivativeTrim.trimTick w afterSep=(u,[]) := by
    simpa only [afterSep,u,List.length_reverse,L,Bool.false_or,List.isEmpty_reverse,Nonempty,
      Bool.not_false,List.any_reverse,NZ,List.reverse_reverse,packet] using Col
  have SepRun := (mac_origin FactorizationAlgebra.PublicRemainderDecision
    PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision.single) Sep
  have A := (mac_origin FactorizationAlgebra.PublicRemainderDecision
    PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision.joinRun) SepRun Words
  have R := (mac_origin FactorizationAlgebra.PublicRemainderDecision
    PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision.joinRun) Zeros A
  have Cut : execute PublicHigherDerivativeTrim.trimTick
      (d*PublicHigherDerivativeTrim.zeroCost w+(1+w)) s=(u,[]) := by
    simpa only [s,left,List.reverse_append,List.reverse_reverse,List.append_assoc] using R
  refine ⟨?_,?_,?_⟩
  · exact (mac_origin FactorizationAlgebra.PublicRemainderDecision
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision.tailLift) s u _ Cut
        (by intro E; cases E)
  · change PublicRemainderDecision.tailTick
      ⟨.probe true true,⟨past,packet bits⟩⟩=(⟨.rewind,⟨past,packet bits⟩⟩,[])
    cases past with
    | nil => rfl
    | cons h t =>
      cases h with
      | data x => simp [PublicHigherDerivativeTrim.boundary] at B
      | sep => rfl
  · exact (mac_origin FactorizationAlgebra.PublicRemainderDecision
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision.tailLift) z _ _
        ((mac_origin FactorizationAlgebra.PublicHigherDerivativeTrim
          PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim.rewindKept) past (packet bits))
        (by intro E; cases E)

/-- Consecutive views of the original positive tail's accepting probe
and issued rewind, with the original kept word proved from that prefix. -/
private theorem mountedDenseMACTailKeepWithRewindCut {N : Nat}
    (ports : ResidentTapeLanes 2 N) (bank : Fin N → Tape Bool)
    (n d : Nat) (earlier : List (List Bool)) (bs : List Bool)
    (Widths : ∀ x ∈ earlier, x.length=n) (Top : bs.length=n) (Nonzero : bs.any id=true)
    (On : ∀ v, bank (ports.address (finTwoEquiv.symm v))=(macPackedTape
      ⟨((framedWords earlier++packet (bs++[false]))++PublicHigherDerivativeTrim.zeroSuffix (n+1) d).reverse,[]⟩ v).move .left) :
    let l := (framedWords earlier).reverse
    let bits := bs++[false]
    let r := packet bits
    let j := d*PublicHigherDerivativeTrim.zeroCost (n+1)+(1+(n+1))
    let P := residentTapeMachine ports denseMACTail
    let u := P.run j (.tail,bank)
    let v := P.run (j+1) (.tail,bank)
    let t := P.run (PublicRemainderDecision.tailCost (n+1) ((n+2)*earlier.length) d) (.tail,bank)
    u.1=.probe true true ∧ P.step u=some v ∧
      residentTapeView ports v=macTailImage ⟨.rewind,⟨l,r⟩⟩ ∧
      (P.advance v).1=(if l=[] then .done else .rewind) ∧
      t.1=.done ∧
      (∀ a, t.2 (ports.address (finTwoEquiv.symm a))=macPackedTape ⟨[],framedWords earlier++r⟩ a) ∧
      ∀ a, ports.select a=none → t.2 a=bank a := by
  intro l bits r j P u v t
  let w : PackedHead := ⟨((framedWords earlier++packet bits)++PublicHigherDerivativeTrim.zeroSuffix (n+1) d).reverse,[]⟩
  let src : MACTail := ⟨.tail,w⟩
  let pre : MACTail := ⟨.probe true true,⟨l,r⟩⟩
  let rwd : MACTail := ⟨.rewind,⟨l,r⟩⟩
  let dst : MACTail := ⟨.done,⟨[],framedWords earlier++r⟩⟩
  have B : PublicHigherDerivativeTrim.boundary l=true := by
    simpa only [l,List.append_nil] using macTailPackedBoundary earlier [] rfl
  have W : bits.length=n+1 := by simp only [bits,List.length_append,Top,List.length_singleton]
  have NZ : bits.any id=true := by simp [bits,Nonzero]
  obtain ⟨Cut,Turn,Rew⟩ := macTailAcceptingProbe (n+1) d l bits W (by omega) B NZ
  have Cut' : execute macTailRef j src=(pre,[]) := by
    simpa only [j,src,w,pre,l,r,List.reverse_reverse] using Cut
  have Turn' : execute macTailRef 1 pre=(rwd,[]) :=
    (mac_origin FactorizationAlgebra.PublicRemainderDecision
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision.single) Turn
  have Enter : execute macTailRef (j+1) src=(rwd,[]) :=
    (mac_origin FactorizationAlgebra.PublicRemainderDecision
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision.joinRun) Cut' Turn'
  have Total : execute macTailRef ((j+1)+(l.length+1)) src=(dst,[]) := by
    have H := (mac_origin FactorizationAlgebra.PublicRemainderDecision
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision.joinRun) Enter Rew
    simpa only [dst,l,r,List.reverse_reverse] using H
  have L := (mac_origin PrimeFieldFactorization.RawCoefficientFraming
    PrimeFieldTapeLedger.ReducedAddTape.framedLength) n earlier Widths
  have LL : l.length=(n+2)*earlier.length := by simpa only [l,List.length_reverse] using L
  have Time : (j+1)+(l.length+1)=PublicRemainderDecision.tailCost (n+1) ((n+2)*earlier.length) d := by
    rw [LL]
    dsimp only [j,PublicRemainderDecision.tailCost]
    omega
  have Image := macTailBoardImage ports bank w On
  have U : residentTapeView ports u=macTailImage pre :=
    (macTailOnBank ports bank src pre j rfl Image Cut').1
  have V : residentTapeView ports v=macTailImage rwd :=
    (macTailOnBank ports bank src rwd (j+1) rfl Image Enter).1
  have UT : u.1=.probe true true := congrArg Prod.fst U
  have VT : v.1=.rewind := congrArg Prod.fst V
  have Next : P.advance u=v := by
    change P.run 1 (P.run j (.tail,bank))=P.run (j+1) (.tail,bank)
    exact (FixedBitMultitape.run_add P j 1 (.tail,bank)).symm
  have Step : P.step u=some v := by
    cases E : P.step u with
    | none =>
      have Eq : u=v := by simpa only [FixedBitMultitape.advance,E,Option.getD_none] using Next
      have F : (PublicHigherDerivativeTrim.Phase.probe true true)=.rewind :=
        UT.symm.trans ((congrArg Prod.fst Eq).trans VT)
      cases F
    | some a =>
      exact congrArg some (by simpa only [FixedBitMultitape.advance,E,Option.getD_some] using Next)
  have One : residentTapeView ports (P.advance v)=macTailImage (macTailRef rwd).1 :=
    (residentTapeAdvance ports denseMACTail v).1.trans
      ((congrArg denseMACTail.advance V).trans (macTailStep rwd True.intro).1)
  have RewindTag (a b : List PackedCell) :
      (macTailRef (⟨.rewind,⟨a,b⟩⟩ : MACTail)).1.phase=(if a=[] then .done else .rewind) := by
    cases a <;> simp [macTailRef,PublicRemainderDecision.tailTick,PublicRemainderDecision.erased,
      PublicHigherDerivativeTrim.trimTick]
  have Final : execute macTailRef
      (PublicRemainderDecision.tailCost (n+1) ((n+2)*earlier.length) d) src=(dst,[]) := by
    rw [←Time]
    exact Total
  obtain ⟨T,K⟩ := macTailOnBank ports bank src dst _ rfl Image Final
  refine ⟨UT,Step,V,(congrArg Prod.fst One).trans (RewindTag l r),congrArg Prod.fst T,?_,K⟩
  intro a
  exact (congrFun (congrArg Prod.snd T) (finTwoEquiv.symm a)).trans
    (by simp only [dst,macTailImage,Equiv.apply_symm_apply,macTailTape,macTailOffset,ite_false,Bool.false_eq_true])

/-- Source-certified complete padded records on an actual occupied/data
pair, already physically left-probed from the framer's right blank.
The original tail clock preserves the retained prefix and rewinds it
once; it erases precisely the authenticated high zero records. -/
theorem mountedDenseMACTailKeep {N : Nat} (ports : ResidentTapeLanes 2 N) (bank : Fin N → Tape Bool)
    (n d : Nat) (earlier : List (List Bool)) (bs : List Bool)
    (Widths : ∀ x ∈ earlier, x.length=n) (Top : bs.length=n) (Nonzero : bs.any id=true)
    (On : ∀ v, bank (ports.address (finTwoEquiv.symm v))=(macPackedTape
      ⟨((framedWords earlier++packet (bs++[false]))++PublicHigherDerivativeTrim.zeroSuffix (n+1) d).reverse,[]⟩ v).move .left) :
    let t := (residentTapeMachine ports denseMACTail).run
      (PublicRemainderDecision.tailCost (n+1) ((n+2)*earlier.length) d) (.tail,bank)
    t.1=.done ∧
    (∀ v, t.2 (ports.address (finTwoEquiv.symm v))=macPackedTape ⟨[],framedWords earlier++packet (bs++[false])⟩ v) ∧
    ∀ a, ports.select a=none → t.2 a=bank a := by
  exact (mountedDenseMACTailKeepWithRewindCut ports bank n d earlier bs Widths Top Nonzero On).2.2.2.2

private theorem macPackedBlankLeft (v : Bool) :
    (macPackedTape ⟨[],[]⟩ v).move .left=macPackedTape ⟨[],[]⟩ v := by
  simp [macPackedTape,Tape.mk₂,Tape.mk',Tape.move,ListBlank.cons_mk]
  refine ListBlank.ext fun j => ?_
  rw [ListBlank.nth_mk,ListBlank.nth_mk]
  cases j <;> rfl

/-- The all-zero branch reaches the genuine blank packed pair. The
original `.tail` tag at this empty boundary is a physical stop. -/
theorem mountedDenseMACTailZero {N : Nat} (ports : ResidentTapeLanes 2 N) (bank : Fin N → Tape Bool)
    (n d : Nat)
    (On : ∀ v, bank (ports.address (finTwoEquiv.symm v))=(macPackedTape
      ⟨(PublicHigherDerivativeTrim.zeroSuffix (n+1) d).reverse,[]⟩ v).move .left) :
    let M := residentTapeMachine ports denseMACTail
    let t := M.run (d*PublicHigherDerivativeTrim.zeroCost (n+1)) (.tail,bank)
    t.1=.tail ∧ M.step t=none ∧
    (∀ v, t.2 (ports.address (finTwoEquiv.symm v))=macPackedTape ⟨[],[]⟩ v) ∧
    ∀ a, ports.select a=none → t.2 a=bank a := by
  intro M t
  have R := PublicRemainderDecision.tail_all_zero (n+1) d (by omega)
  let w : PackedHead := ⟨(PublicHigherDerivativeTrim.zeroSuffix (n+1) d).reverse,[]⟩
  obtain ⟨V,K⟩ := macTailOnBank ports bank ⟨.tail,w⟩ _ _ rfl (macTailBoardImage ports bank w On) R
  have Tag : t.1=.tail := congrArg Prod.fst V
  have Empty (v : Bool) : t.2 (ports.address (finTwoEquiv.symm v))=macPackedTape ⟨[],[]⟩ v := by
    have E := congrFun (congrArg Prod.snd V) (finTwoEquiv.symm v)
    exact E.trans (by simp only [macTailImage,Equiv.apply_symm_apply,macTailTape,macTailOffset,ite_true,macPackedBlankLeft])
  refine ⟨Tag,?_,Empty,K⟩
  have Heads : (fun i => (t.2 (ports.address i)).head)=fun _ => false := by
    funext j
    have E := Empty (finTwoEquiv j)
    rw [Equiv.symm_apply_apply] at E
    rw [E]
    rfl
  have H₀ : (t.2 (ports.address (finTwoEquiv.symm false))).head=false := congrFun Heads _
  have H₁ : (t.2 (ports.address (finTwoEquiv.symm true))).head=false := congrFun Heads _
  simp only [M,FixedBitMultitape.step,residentTapeMachine,Tag,denseMACTail,macPackedRead,H₀,H₁]
  rfl

private def macTailFramePick (j : Fin 6) : Option (Fin 2) :=
  let (r,v) := frameNumber j
  if r=2 then some (finTwoEquiv.symm v) else none

private theorem macTailFrameSelected (v : Bool) :
    macTailFramePick (seedPort 2 v)=some (finTwoEquiv.symm v) := by
  simp only [macTailFramePick,seedPort,Equiv.apply_symm_apply,ite_true]

private theorem macTailFrameExact (j : Fin 6) (i : Fin 2) (H : macTailFramePick j=some i) :
    j=seedPort 2 (finTwoEquiv i) := by
  change (if (frameNumber j).1=2 then some (finTwoEquiv.symm (frameNumber j).2) else none)=some i at H
  by_cases E : (frameNumber j).1=2
  · simp only [E, ite_true] at H
    have B := Option.some.inj H
    rw [←B,Equiv.apply_symm_apply]
    have K : j=frameNumber.symm ((frameNumber j).1,(frameNumber j).2) := (frameNumber.symm_apply_apply j).symm
    rw [E] at K
    exact K
  · simp only [E, ite_false] at H
    cases H

private theorem macMonicEmbedStep {Q R : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (M : FixedBitMultitape R N) (tag : Q → R)
    (F : ∀ a h b row, A.transition a h=some (b,row) →
      M.transition (tag a) h=some (tag b,row))
    (s t : FixedBitMultitape.Config Q N) (H : A.step s=some t) :
    M.advance (tag s.1,s.2)=(tag t.1,t.2) := by
  rcases s with ⟨q,b⟩
  cases E : A.transition q (fun i => (b i).head) with
  | none => simp only [FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at H
  | some z =>
    rcases z with ⟨q',row⟩
    simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at H
    rw [←H]
    simp only [FixedBitMultitape.advance,FixedBitMultitape.step,F _ _ _ _ E,Option.map_some,Option.getD_some]

/-- The selected packed result pair, with no second set of tapes. -/
def denseMACTailLanes {N : Nat} (frame : ResidentTapeLanes 6 N) : ResidentTapeLanes 2 N where
  address i := frame.address (seedPort 2 (finTwoEquiv i))
  select j := (frame.select j).bind macTailFramePick
  selected i := by
    rw [frame.selected]
    exact (macTailFrameSelected (finTwoEquiv i)).trans (congrArg some (finTwoEquiv.symm_apply_apply i))
  exactSelect j i H := by
    cases E : frame.select j with
    | none => rw [E] at H; cases H
    | some a =>
      rw [E] at H
      exact (congrArg frame.address (macTailFrameExact a i H).symm).trans (frame.exactSelect j a E)

private def macLeftProbe {N : Nat} (ports : ResidentTapeLanes 2 N) (b : Fin N → Tape Bool) (j : Fin N) :=
  if (ports.select j).isSome then (b j).move .left else b j

/-- One measured routing row adds the physical left probe to the existing
packed pair. The original controller is not restarted at its output gate. -/
def macPaidTrim {Q : Type} {N : Nat} (A : FixedBitMultitape Q N) (ports : ResidentTapeLanes 2 N)
    (admit : Q → Bool) : FixedBitMultitape (Q ⊕ PublicHigherDerivativeTrim.Phase) N where
  controlFinite := by
    let : Finite Q := A.controlFinite
    let : Finite PublicHigherDerivativeTrim.Phase := denseMACTail.controlFinite
    infer_instance
  transition q h := match q with
    | .inl a => match A.transition a h with
      | some (r,row) => some (.inl r,row)
      | none =>
        if admit a then some (.inr .tail,fun j => (h j,if (ports.select j).isSome then some .left else none))
        else none
    | .inr a => ((residentTapeMachine ports denseMACTail).transition a h).map fun z => (.inr z.1,z.2)

private theorem macPaidTrim_joinWithGate {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (ports : ResidentTapeLanes 2 N) (admit : Q → Bool)
    (s u : FixedBitMultitape.Config Q N) (i n : Nat)
    (H : A.runToHalt i s=some (i,u)) (D : admit u.1=true) :
    let M := macPaidTrim A ports admit
    let P := residentTapeMachine ports denseMACTail
    let v := P.run n (.tail,macLeftProbe ports u.2)
    P.step v=none →
    ∃ k ≤ i+1+n, M.runToHalt k (.inl s.1,s.2)=some (k,(.inr v.1,v.2)) ∧
      ∃ e ≤ i+1, ∀ c,
        let z := P.run c (.tail,macLeftProbe ports u.2)
        M.run (e+c) (.inl s.1,s.2)=(.inr z.1,z.2) := by
  intro M P v S
  obtain ⟨R,Stop,_⟩ := A.runToHalt_spec _ _ _ _ H
  have E : A.transition u.1 (fun j => (u.2 j).head)=none := by
    cases L : A.transition u.1 (fun j => (u.2 j).head) with
    | none => rfl
    | some z => simp only [FixedBitMultitape.step,L,Option.map_some,reduceCtorEq] at Stop
  have Gate : M.advance (.inl u.1,u.2)=(.inr .tail,macLeftProbe ports u.2) := by
    simp only [M,FixedBitMultitape.advance,FixedBitMultitape.step,macPaidTrim,E,D,ite_true,
      Option.map_some,Option.getD_some]
    refine Prod.ext rfl (funext fun j => ?_)
    by_cases J : (ports.select j).isSome <;> simp [macLeftProbe,J,Tape.write_self]
  obtain ⟨j,J,Enter⟩ := foldRouteRun A M Sum.inl
    (macMonicEmbedStep A M Sum.inl (by intro a h r row W; simp only [M,macPaidTrim,W])) s i u R Stop _ Gate
  have Right (t : FixedBitMultitape.Config PublicHigherDerivativeTrim.Phase N) :
      M.step (.inr t.1,t.2)=(P.step t).map fun z => (.inr z.1,z.2) := by
    simp only [M,P,FixedBitMultitape.step,macPaidTrim,Option.map_map]
    rfl
  have RightRun (m : Nat) (t : FixedBitMultitape.Config PublicHigherDerivativeTrim.Phase N) :
      M.run m (.inr t.1,t.2)=(.inr (P.run m t).1,(P.run m t).2) := by
    induction m generalizing t with
    | zero => rfl
    | succ m ih =>
      cases K : P.step t <;>
        simp only [FixedBitMultitape.run,FixedBitMultitape.advance,Right,K,
          Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,ih]
  have TailAt (c : Nat) :
      let z := P.run c (.tail,macLeftProbe ports u.2)
      M.run (j+c) (.inl s.1,s.2)=(.inr z.1,z.2) := by
    rw [FixedBitMultitape.run_add, Enter]
    exact RightRun c (.tail,macLeftProbe ports u.2)
  have All : M.run (j+n) (.inl s.1,s.2)=(.inr v.1,v.2) := TailAt n
  have End : M.step (.inr v.1,v.2)=none := by rw [Right,S]; rfl
  obtain ⟨k,K,F⟩ := M.runToHalt_of_run (.inl s.1,s.2) (j+n) (All.symm ▸ End)
  have G := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M (.inl s.1,s.2) _ _ k F
  rw [All] at G
  exact ⟨k,by omega,G,j,J,TailAt⟩

private theorem macPaidTrim_join {Q : Type} {N : Nat} (A : FixedBitMultitape Q N)
    (ports : ResidentTapeLanes 2 N) (admit : Q → Bool)
    (s u : FixedBitMultitape.Config Q N) (i n : Nat)
    (H : A.runToHalt i s=some (i,u)) (D : admit u.1=true) :
    let M := macPaidTrim A ports admit
    let P := residentTapeMachine ports denseMACTail
    let v := P.run n (.tail,macLeftProbe ports u.2)
    P.step v=none →
    ∃ k ≤ i+1+n, M.runToHalt k (.inl s.1,s.2)=some (k,(.inr v.1,v.2)) := by
  intro M P v S
  obtain ⟨k,K,Run,_⟩ := macPaidTrim_joinWithGate A ports admit s u i n H D S
  exact ⟨k,K,Run⟩

private theorem macProbeAt {N : Nat} (frame : ResidentTapeLanes 6 N) (b : Fin N → Tape Bool) (v : Bool) :
    macLeftProbe (denseMACTailLanes frame) b ((denseMACTailLanes frame).address (finTwoEquiv.symm v))=
      (b (frame.address (seedPort 2 v))).move .left := by
  rw [macLeftProbe,(denseMACTailLanes frame).selected]
  change (b (frame.address (seedPort 2 (finTwoEquiv (finTwoEquiv.symm v))))).move .left=_
  rw [Equiv.apply_symm_apply]

private def f7TailLanes : ResidentTapeLanes 2 678 := denseMACTailLanes f7FrameLanes

private abbrev F7FrameControl := F7MACControl ⊕ FramingPhase
private abbrev f7TrimLocal := residentTapeMachine f7TailLanes denseMACTail

private def f7TailAdmit : F7FrameControl → Bool
  | .inr .outputBack => true
  | _ => false

/-- The measured F7 framer uses the shared paid left probe and the
original physical tail controller. -/
def f7DenseMACTrim : FixedBitMultitape (F7FrameControl ⊕ MACTailPhase) 678 :=
  macPaidTrim f7DenseMACFrame f7TailLanes f7TailAdmit

private def f7DenseMACTrimStart : FixedBitMultitape.Config (F7FrameControl ⊕ MACTailPhase) 678 :=
  (.inl f7DenseMACFrameStart.1,f7DenseMACFrameStart.2)

private def f7TailLow : List (List Bool) := [[false,false,false]]
private def f7TailHigh : List Bool := [false,false,true]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The actual F7 framed [0,4,0] takes one probe/admission and the
original 29 tail rows. The high zero packet is erased; the low occupied
zero packet and the nonzero packet are kept at their original origin. -/
theorem actual_f7_dense_mac_trim :
    ∃ (j : Nat) (out : FixedBitMultitape.Config (F7FrameControl ⊕ MACTailPhase) 678),
      j≤120+(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget)+137 ∧
      f7DenseMACTrim.runToHalt j f7DenseMACTrimStart=some (j,out) ∧ out.1=.inr .done ∧
      (∀ v, out.2 (f7FrameLanes.address (seedPort 2 v))=macPackedTape
        ⟨[],framedWords (f7TailLow++[f7TailHigh])⟩ v) ∧
      (∀ v, out.2 (foldF7Ports.count v)=seedPlace ⟨[true,true,true],[]⟩ v) := by
  obtain ⟨a,u,A,Framed,Phase,Pair,_,_,Marks,_⟩ := actual_f7_dense_mac_frame_tail
  let b := macLeftProbe f7TailLanes u.2
  have Gate : f7TailAdmit u.1=true := by rw [Phase]; rfl
  have On (v : Bool) : b (f7TailLanes.address (finTwoEquiv.symm v))=(macPackedTape
      ⟨((framedWords f7TailLow++packet (f7TailHigh++[false]))++PublicHigherDerivativeTrim.zeroSuffix 4 1).reverse,[]⟩ v).move .left := by
    change macLeftProbe (denseMACTailLanes f7FrameLanes) u.2
      ((denseMACTailLanes f7FrameLanes).address (finTwoEquiv.symm v))=_
    rw [macProbeAt]
    exact congrArg (fun t : Tape Bool => t.move .left) (Pair v)
  have widths : ∀ bits ∈ f7TailLow, bits.length=3 := by
    intro x X
    simp only [f7TailLow,List.mem_cons,List.not_mem_nil,or_false] at X
    subst x
    rfl
  obtain ⟨Ready,Read,Keep⟩ := mountedDenseMACTailKeep f7TailLanes b 3 1 f7TailLow f7TailHigh widths rfl (by decide) On
  let t := f7TrimLocal.run 29 (.tail,b)
  have T : t.1=.done := Ready
  have Stop : f7TrimLocal.step t=none := by
    rw [show t=(.done,t.2) from Prod.ext T rfl]
    rfl
  obtain ⟨i,I,J⟩ := macPaidTrim_join f7DenseMACFrame f7TailLanes f7TailAdmit
    f7DenseMACFrameStart u a 29 Framed Gate Stop
  refine ⟨i,(.inr t.1,t.2),by omega,J,congrArg Sum.inr T,?_,?_⟩
  · intro v
    have Q := Read v
    change t.2 (f7FrameLanes.address (seedPort 2 (finTwoEquiv (finTwoEquiv.symm v))))=_ at Q
    rw [Equiv.apply_symm_apply] at Q
    exact Q
  · intro v
    have H₀ : f7FrameLanes.select (foldF7Ports.count v)=none := by
      change ((foldF7Ports.words.select (foldF7Ports.count v)).bind frameMacSelect)=none
      rw [foldF7Ports.away]
      rfl
    have H : f7TailLanes.select (foldF7Ports.count v)=none := by
      change ((f7FrameLanes.select (foldF7Ports.count v)).bind macTailFramePick)=none
      rw [H₀]
      rfl
    exact (Keep _ H).trans (by simpa only [b,macLeftProbe,H,Option.isSome_none,Bool.false_eq_true,ite_false] using Marks v)

/-- The scan advances both packed rows in lockstep. The Boolean retained
in the rewind state is true precisely when the remainder is shorter. -/
inductive DenseMACComparePhase where
  | scan | back (smaller : Bool) | done (smaller : Bool)
  deriving DecidableEq, Fintype

private def macCompareLane : Fin 4 ≃ Bool × Bool :=
  (finProdFinEquiv (m:=2) (n:=2)).symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)

private def macCompareRead (h : Fin 4 → Bool) (side : Bool) : Option PackedCell :=
  macPackedRead fun lane => h (macCompareLane.symm (side,lane))

private def macCompareRow (h : Fin 4 → Bool) (d : Dir) (j : Fin 4) : Bool × Option Dir :=
  (h j,some d)

/-- No writes or separate width/count tapes are needed. The turn row and
the final row pay for the predecessor offset. -/
def denseMACCompare : FixedBitMultitape DenseMACComparePhase 4 where
  controlFinite := inferInstance
  transition p h := match p with
    | .scan =>
      match macCompareRead h false, macCompareRead h true with
      | some _, some _ => some (.scan,macCompareRow h .right)
      | none, some _ => some (.back true,macCompareRow h .left)
      | _, _ => some (.back false,macCompareRow h .left)
    | .back b =>
      match macCompareRead h false with
      | some _ => some (.back b,macCompareRow h .left)
      | none => some (.done b,macCompareRow h .right)
    | .done _ => none

private def macCompareTape (offset : Bool) (x y : PackedHead) (side lane : Bool) : Tape Bool :=
  let t := macPackedTape (if side then y else x) lane
  if offset then t.move .left else t

private def macCompareImage {Q : Type} (p : Q) (offset : Bool) (x y : PackedHead) :
    FixedBitMultitape.Config Q 4 :=
  (p,fun j => macCompareTape offset x y (macCompareLane j).1 (macCompareLane j).2)

private theorem macCompareReads {Q : Type} (p : Q) (o : Bool) (x y : PackedHead) (side : Bool) :
    macCompareRead (fun j => ((macCompareImage p o x y).2 j).head) side =
      if o then (if side then y else x).past.head? else (if side then y else x).rest.head? := by
  simp only [macCompareRead,macCompareImage,macCompareTape,Equiv.apply_symm_apply]
  cases o
  · exact macPackedReadRight (if side then y else x)
  · exact macPackedReadLeft (if side then y else x)

private theorem macCompareDrive (p q : DenseMACComparePhase) (o z : Bool)
    (x y x' y' : PackedHead) (d : Dir)
    (H : denseMACCompare.transition p (fun j => ((macCompareImage p o x y).2 j).head) =
      some (q,macCompareRow (fun j => ((macCompareImage p o x y).2 j).head) d))
    (K : ∀ side lane, (macCompareTape o x y side lane).move d = macCompareTape z x' y' side lane) :
    denseMACCompare.advance (macCompareImage p o x y)=macCompareImage q z x' y' := by
  have E : denseMACCompare.transition (macCompareImage p o x y).1
      (fun j => ((macCompareImage p o x y).2 j).head)=_ := H
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,E,Option.map_some,Option.getD_some]
  refine Prod.ext rfl (funext fun j => ?_)
  let t := macCompareTape o x y (macCompareLane j).1 (macCompareLane j).2
  change (t.write t.head).move d = _
  rw [Tape.write_self]
  exact K _ _

private theorem macCompareOneScan (l r x y : List PackedCell) (a b : PackedCell) :
    denseMACCompare.advance (macCompareImage .scan false ⟨l,a::x⟩ ⟨r,b::y⟩) =
      macCompareImage .scan false ⟨a::l,x⟩ ⟨b::r,y⟩ := by
  apply macCompareDrive _ _ _ _ _ _ _ _ .right
  · simp only [denseMACCompare,macCompareReads]; rfl
  · intro j v
    cases j
    · exact macPackedRight l x a v
    · exact macPackedRight r y b v

private theorem macCompareTurn (l r x y : List PackedCell) (H : x=[] ∨ y=[]) :
    denseMACCompare.advance (macCompareImage .scan false ⟨l,x⟩ ⟨r,y⟩) =
      macCompareImage (.back (decide (x=[] ∧ y≠[]))) true ⟨l,x⟩ ⟨r,y⟩ := by
  apply macCompareDrive _ _ _ _ _ _ _ _ .left
  · simp only [denseMACCompare,macCompareReads]
    cases x <;> cases y <;> simp_all
  · intro j v
    rfl

private theorem macCompareBack (b : Bool) (l r x y : List PackedCell) (a c : PackedCell) :
    denseMACCompare.advance (macCompareImage (.back b) true ⟨a::l,x⟩ ⟨c::r,y⟩) =
      macCompareImage (.back b) true ⟨l,a::x⟩ ⟨r,c::y⟩ := by
  apply macCompareDrive _ _ _ _ _ _ _ _ .left
  · simp only [denseMACCompare,macCompareReads]; rfl
  · intro j v
    cases j
    · exact congrArg (fun t : Tape Bool => t.move .left) (macPackedLeft l x a v)
    · exact congrArg (fun t : Tape Bool => t.move .left) (macPackedLeft r y c v)

private theorem macCompareFinish (b : Bool) (x y : List PackedCell) :
    denseMACCompare.advance (macCompareImage (.back b) true ⟨[],x⟩ ⟨[],y⟩) =
      macCompareImage (.done b) false ⟨[],x⟩ ⟨[],y⟩ := by
  apply macCompareDrive _ _ _ _ _ _ _ _ .right
  · simp only [denseMACCompare,macCompareReads]; rfl
  · intro j v
    cases j
    · exact Tape.move_left_right (macPackedTape ⟨[],x⟩ v)
    · exact Tape.move_left_right (macPackedTape ⟨[],y⟩ v)

private theorem macCompareForward (x y l r : List PackedCell) :
    let k := min x.length y.length
    denseMACCompare.run (k+1) (macCompareImage .scan false ⟨l,x⟩ ⟨r,y⟩) =
      macCompareImage (.back (decide (x.length < y.length))) true
        ⟨(x.take k).reverse++l,x.drop k⟩ ⟨(y.take k).reverse++r,y.drop k⟩ := by
  induction x generalizing y l r with
  | nil =>
    cases y
    · exact macCompareTurn l r [] [] (.inl rfl)
    · exact macCompareTurn l r [] (_::_) (.inl rfl)
  | cons a xs ih =>
    cases y with
    | nil => exact macCompareTurn l r (a::xs) [] (.inr rfl)
    | cons b ys =>
      have he : min (xs.length+1) (ys.length+1) = min xs.length ys.length+1 := by omega
      simp only [List.length_cons,he]
      rw [FixedBitMultitape.run,macCompareOneScan]
      have K := ih ys (a::l) (b::r)
      simpa only [List.take_succ_cons,List.drop_succ_cons,List.reverse_cons,List.append_assoc,
        List.singleton_append,Nat.add_lt_add_iff_right] using K

private theorem macCompareRewind (b : Bool) (l r x y : List PackedCell) (h : l.length=r.length) :
    denseMACCompare.run (l.length+1) (macCompareImage (.back b) true ⟨l,x⟩ ⟨r,y⟩) =
      macCompareImage (.done b) false ⟨[],l.reverse++x⟩ ⟨[],r.reverse++y⟩ := by
  induction l generalizing r x y with
  | nil =>
    cases r
    · exact macCompareFinish b x y
    · simp at h
  | cons a ls ih =>
    cases r with
    | nil => simp at h
    | cons c rs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.length_cons]
      rw [FixedBitMultitape.run,macCompareBack]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih rs (a::x) (c::y) h

/-- Comparison uses two simultaneous passes of the common prefix and
returns both heads to the original first cells. Equality keeps the
cancellation branch, just as in the public reference controller. -/
private theorem denseMACCompare_exact (x y : List PackedCell) :
    let k := min x.length y.length
    denseMACCompare.run ((k+1)+(k+1)) (macCompareImage .scan false ⟨[],x⟩ ⟨[],y⟩) =
      macCompareImage (.done (decide (x.length<y.length))) false ⟨[],x⟩ ⟨[],y⟩ := by
  intro k
  have hx : (x.take k).length=k := by rw [List.length_take]; dsimp [k]; omega
  have hy : (y.take k).length=k := by rw [List.length_take]; dsimp [k]; omega
  let b := decide (x.length<y.length)
  have A := macCompareForward x y [] []
  simp only [List.append_nil] at A
  have B := macCompareRewind b (x.take k).reverse (y.take k).reverse (x.drop k) (y.drop k)
    (by simp only [List.length_reverse,hx,hy])
  simp only [List.length_reverse,hx,List.reverse_reverse,List.take_append_drop] at B
  rw [FixedBitMultitape.run_add]
  exact (congrArg (denseMACCompare.run (k+1)) A).trans B

open PrimeFieldFactorization

/-- Static addresses for the two packed rows, each with a mark and data track. -/
def macComparePort (side lane : Bool) : Fin 4 := macCompareLane.symm (side,lane)

private theorem macComparePaddedLength {p : Nat} [Fact p.Prime] (cs : List (ZMod p)) :
    (PublicFactorInputCodec.paddedCoefficients cs).length =
      (PublicFactorInputCodec.rawWidth p+2)*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [PublicFactorInputCodec.paddedCoefficients, List.map_cons, framedWords,
      List.flatMap_cons, packet,List.length_append,List.length_map,List.length_cons,
      PublicFactorInputCodec.rawWord,canonicalBits_length]
    change PublicFactorInputCodec.rawWidth p+1+1+
      (PublicFactorInputCodec.paddedCoefficients cs).length = _
    rw [ih,Nat.mul_succ]
    omega

/-- An authenticated canonical dividend and divisor on the same board
are classified by their actual polynomial degrees. Both occupied
streams survive at the same first cells; all other tape addresses are
unchanged. No unrelated board state or packet is synthesized. -/
theorem mountedDenseMACCompare {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 4 N) (bank : Fin N → Tape Bool) (x y : List (ZMod p))
    (hx : PublicFactorInputCodec.CanonicalDense x) (hy : PublicFactorInputCodec.CanonicalDense y)
    (On : ∀ side lane, bank (ports.address (macComparePort side lane)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (if side then y else x)⟩ lane) :
    let k := (PublicFactorInputCodec.rawWidth p+2)*min x.length y.length
    let M := residentTapeMachine ports denseMACCompare
    let t := M.run ((k+1)+(k+1)) (.scan,bank)
    t.1 = .done (decide
      ((PublicFactorOutputCodec.ofDense x).natDegree < (PublicFactorOutputCodec.ofDense y).natDegree)) ∧
    M.step t = none ∧ (∀ j, t.2 j=bank j) := by
  let xs := PublicFactorInputCodec.paddedCoefficients x
  let ys := PublicFactorInputCodec.paddedCoefficients y
  let k := min xs.length ys.length
  have K : k = (PublicFactorInputCodec.rawWidth p+2)*min x.length y.length := by
    dsimp [k,xs,ys]
    rw [macComparePaddedLength,macComparePaddedLength,Nat.mul_min_mul_left]
  have hxpos : 0 < x.length := by rcases hx with hx | hx <;> omega
  have hypos : 0 < y.length := by rcases hy with hy | hy <;> omega
  have deg : xs.length < ys.length ↔
      (PublicFactorOutputCodec.ofDense x).natDegree < (PublicFactorOutputCodec.ofDense y).natDegree := by
    dsimp [xs,ys]
    rw [macComparePaddedLength,macComparePaddedLength,Nat.mul_lt_mul_left (by omega),
      PublicFactorInputCodec.ofDense_degree _ hx,PublicFactorInputCodec.ofDense_degree _ hy]
    omega
  intro _ M t
  have P : residentTapeView ports (DenseMACComparePhase.scan,bank) = macCompareImage DenseMACComparePhase.scan false ⟨[],xs⟩ ⟨[],ys⟩ := by
    refine Prod.ext rfl (funext fun j => ?_)
    have H := On (macCompareLane j).1 (macCompareLane j).2
    rw [macComparePort, Prod.eta, Equiv.symm_apply_apply] at H
    cases C : (macCompareLane j).1
    · simpa only [macCompareImage,residentTapeView,macCompareTape,C,Bool.false_eq_true,ite_false,xs] using H
    · simpa only [macCompareImage,residentTapeView,macCompareTape,C,ite_true,Bool.false_eq_true,ite_false,ys] using H
  have A := residentTapeRun ports denseMACCompare (.scan,bank) ((k+1)+(k+1))
  have U := denseMACCompare_exact xs ys
  rw [P,U,K] at A
  have tag : t.1 = .done (decide (xs.length < ys.length)) := congrArg Prod.fst A.1
  refine ⟨by simpa only [deg] using tag, ?_, ?_⟩
  · simp only [M,FixedBitMultitape.step,residentTapeMachine,tag,denseMACCompare]
    rfl
  · intro j
    cases E : ports.select j with
    | none => exact A.2 j E
    | some i =>
      have B := congrFun (congrArg Prod.snd A.1) i
      have C := congrFun (congrArg Prod.snd P) i
      change t.2 (ports.address i) = _ at B
      change bank (ports.address i) = _ at C
      rw [←ports.exactSelect j i E]
      exact B.trans C.symm

/-- The selected output pair of a literal coefficient framer. -/
def macFramerOutput {N : Nat} (frame : ResidentTapeLanes 6 N) : ResidentTapeLanes 2 N where
  address i := frame.address (seedPort 2 (finTwoEquiv i))
  select j := (frame.select j).bind macTailFramePick
  selected i := by
    rw [frame.selected]
    exact (macTailFrameSelected (finTwoEquiv i)).trans (congrArg some (finTwoEquiv.symm_apply_apply i))
  exactSelect j i H := by
    cases E : frame.select j with
    | none => rw [E] at H; cases H
    | some a =>
      rw [E] at H
      exact (congrArg frame.address (macTailFrameExact a i H).symm).trans (frame.exactSelect j a E)

abbrev DenseMACMonicComparePhase :=
  Sum FramingPhase (Sum MACTailPhase DenseMACComparePhase)

private def macMonicProbe {N : Nat} (frame : ResidentTapeLanes 6 N)
    (h : Fin N → Bool) (j : Fin N) : Bool × Option Dir :=
  (h j,if ((macFramerOutput frame).select j).isSome then some .left else none)

/-- The same board frames the native divisor, rewinds the resulting
nonzero packed word, and compares it to the parked packed dividend.
The two routing rows make no new board or modulus tape. -/
def denseMACMonicCompare {N : Nat} (frame : ResidentTapeLanes 6 N)
    (compare : ResidentTapeLanes 4 N) : FixedBitMultitape DenseMACMonicComparePhase N where
  controlFinite := by
    let : Finite FramingPhase := denseMACFrame.controlFinite
    let : Finite MACTailPhase := denseMACTail.controlFinite
    infer_instance
  transition p h :=
    match p with
    | .inl a => match (residentTapeMachine frame denseMACFrame).transition a h with
      | some (b,row) => some (.inl b,row)
      | none => match a with
        | .outputBack => some (.inr (.inl .tail),macMonicProbe frame h)
        | _ => none
    | .inr (.inl a) => match (residentTapeMachine (macFramerOutput frame) denseMACTail).transition a h with
      | some (b,row) => some (.inr (.inl b),row)
      | none => match a with
        | .done => some (.inr (.inr .scan),fun j => (h j,none))
        | _ => none
    | .inr (.inr a) => ((residentTapeMachine compare denseMACCompare).transition a h).map
      (fun z => (.inr (.inr z.1),z.2))

private theorem macMonicCompareRuns {N : Nat} (frame : ResidentTapeLanes 6 N)
    (compare : ResidentTapeLanes 4 N) (i : Nat)
    (s : FixedBitMultitape.Config DenseMACComparePhase N) :
    let M := denseMACMonicCompare frame compare
    let z := (residentTapeMachine compare denseMACCompare).run i s
    M.run i (.inr (.inr s.1),s.2)=(.inr (.inr z.1),z.2) := by
  let A := residentTapeMachine compare denseMACCompare
  let M := denseMACMonicCompare frame compare
  have E (u : FixedBitMultitape.Config DenseMACComparePhase N) :
      M.advance (.inr (.inr u.1),u.2)=(.inr (.inr (A.advance u).1),(A.advance u).2) := by
    rcases u with ⟨p,b⟩
    cases H : A.transition p (fun j => (b j).head) with
    | none =>
      have HM : M.transition (.inr (.inr p)) (fun j => (b j).head)=none := by
        change (A.transition p _).map _=none
        rw [H]; rfl
      simp only [FixedBitMultitape.advance,FixedBitMultitape.step,H,HM,Option.map_none,Option.getD_none]
    | some z =>
      have HM : M.transition (.inr (.inr p)) (fun j => (b j).head)=some (.inr (.inr z.1),z.2) := by
        change (A.transition p _).map _=_
        rw [H]; rfl
      simp only [FixedBitMultitape.advance,FixedBitMultitape.step,H,HM,Option.map_some,Option.getD_some]
  induction i generalizing s with
  | zero => rfl
  | succ i IH =>
    dsimp only
    rw [FixedBitMultitape.run,E,IH]
    rfl

/-- Actual resident framing, one paid predecessor probe, tail rewind
without erasing any record, and then the simultaneous comparison. The
raw divisor has its literal last coefficient 1 at entry. Neither the
dividend bank nor the ruler is reconstructed by this controller. -/
theorem mountedDenseMACMonicCompare {p N : Nat} [Fact p.Prime]
    (frame : ResidentTapeLanes 6 N) (compare : ResidentTapeLanes 4 N)
    (bank : Fin N → Tape Bool) (x pre : List (ZMod p)) (r : List Bool)
    (hx : PublicFactorInputCodec.CanonicalDense x)
    (width : r.length=PublicFactorInputCodec.rawWidth p)
    (On : residentTapeView frame (FramingPhase.start,bank)=
      (.start,frameBank ⟨[],PublicFactorInputCodec.rawCoefficients (pre++[1])⟩ ⟨[],r⟩ false ⟨[],[]⟩))
    (AtX : ∀ v, bank (compare.address (macComparePort false v)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients x⟩ v)
    (ParkX : ∀ v, frame.select (compare.address (macComparePort false v))=none)
    (SameY : ∀ v, compare.address (macComparePort true v)=frame.address (seedPort 2 v)) :
    let n := PublicFactorInputCodec.rawWidth p
    let y := pre++[1]
    let k := (n+2)*min x.length y.length
    let M := denseMACMonicCompare frame compare
    ∃ (j : Nat) (out : FixedBitMultitape.Config DenseMACMonicComparePhase N),
      j ≤ ((2*n+4)*y.length+2) + (PublicRemainderDecision.tailCost (n+1) ((n+2)*pre.length) 0+1)
        + ((k+1)+(k+1)) ∧
      M.run j (.inl .start,bank)=out ∧ M.step out=none ∧
      out.1 = .inr (.inr (.done (decide
        ((PublicFactorOutputCodec.ofDense x).natDegree < (PublicFactorOutputCodec.ofDense y).natDegree)))) ∧
      (∀ v, out.2 (compare.address (macComparePort false v)) = bank (compare.address (macComparePort false v))) ∧
      ∀ v, out.2 (compare.address (macComparePort true v)) =
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients y⟩ v := by
  let n := PublicFactorInputCodec.rawWidth p
  let y : List (ZMod p) := pre++[1]
  let ws := y.map PublicFactorInputCodec.rawWord
  let M := denseMACMonicCompare frame compare
  let A := residentTapeMachine frame denseMACFrame
  let dy := macFramerOutput frame
  let B := residentTapeMachine dy denseMACTail
  have hw (a : ZMod p) : (PublicFactorInputCodec.rawWord a).length=n :=
    canonicalBits_length _ _
  have Each : ∀ bits ∈ ws, bits.length=n := by
    intro bits mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact hw a
  have npos : 0<n := Nat.clog_pos (by decide) (Fact.out : p.Prime).one_lt
  have WF : framedWords ws = PublicFactorInputCodec.paddedCoefficients y := rfl
  have wl : ws.length=y.length := List.length_map _
  let steps := (2*n+4)*ws.length+1
  let a := A.run steps (.start,bank)
  obtain ⟨ha,hview,hpark⟩ := mountedDenseMACFrameTail frame bank n ws r width npos Each On
  change a.1=.outputBack at ha
  have stopA : A.step a=none := by
    simp only [A,FixedBitMultitape.step,residentTapeMachine,ha,denseMACFrame]
    rfl
  let probed (j : Fin N) := if (dy.select j).isSome then (a.2 j).move .left else a.2 j
  have RouteA : M.advance (.inl a.1,a.2)=(.inr (.inl .tail),probed) := by
    simp only [M,FixedBitMultitape.advance,FixedBitMultitape.step,denseMACMonicCompare,ha]
    refine Prod.ext rfl (funext fun j => ?_)
    change macApply (a.2 j) (macMonicProbe frame (fun i => (a.2 i).head) j)=probed j
    by_cases E : (dy.select j).isSome
    · have h : ((macFramerOutput frame).select j).isSome = true := E
      rw [show macMonicProbe frame (fun i => (a.2 i).head) j = ((a.2 j).head,some .left) by
        simp [macMonicProbe,h]]
      rw [show probed j=(a.2 j).move .left by simp [probed,E]]
      exact congrArg (fun t : Tape Bool => t.move .left) (Tape.write_self _)
    · have h : ¬((macFramerOutput frame).select j).isSome = true := E
      rw [show macMonicProbe frame (fun i => (a.2 i).head) j = ((a.2 j).head,none) by
        simp [macMonicProbe,h]]
      rw [show probed j=a.2 j by simp [probed,E]]
      exact Tape.write_self _
  obtain ⟨i,hi,runA⟩ := foldRouteRun A M Sum.inl
    (macMonicEmbedStep A M Sum.inl (by intro a h b row H; simp [M,denseMACMonicCompare,A] at H ⊢; rw [H]))
    (.start,bank) steps a rfl stopA _ RouteA
  let before := pre.map PublicFactorInputCodec.rawWord
  let top := PublicFactorInputCodec.rawWord (1 : ZMod p)
  have packs : PublicFactorInputCodec.paddedCoefficients y =
      framedWords before++packet (top++[false]) := by
    simp [y,PublicFactorInputCodec.paddedCoefficients,framedWords,before,top]
  have nz : top.any id=true := by
    have H := (mac_origin FactorizationAlgebra.PublicRemainderDecision
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderDecision.bits_nz) (1 : ZMod p) one_ne_zero
    change (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) (1 : ZMod p).val).any id=true at H
    rw [←PublicNonmonicPowerIngress.padded_word (1 : ZMod p)] at H
    simpa [top] using H
  have Top : ∀ v, probed (dy.address (finTwoEquiv.symm v)) =
      (macPackedTape ⟨((framedWords before++packet (top++[false]))++
        PublicHigherDerivativeTrim.zeroSuffix (n+1) 0).reverse,[]⟩ v).move .left := by
    intro v
    unfold probed
    rw [dy.selected]
    simp only [Option.isSome_some,ite_true,PublicHigherDerivativeTrim.zeroSuffix,List.append_nil,←packs]
    have H := congrFun (congrArg Prod.snd hview) (seedPort 2 v)
    change a.2 (frame.address (seedPort 2 v))=frameBank _ _ _ _ (seedPort 2 v) at H
    have H₁ : frameBank ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false ⟨(framedWords ws).reverse,[]⟩ (seedPort 2 v) =
        macPackedTape ⟨(framedWords ws).reverse,[]⟩ v := by
      simpa using frameBankAt ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false ⟨(framedWords ws).reverse,[]⟩ 2 v
    have L : dy.address (finTwoEquiv.symm v)=frame.address (seedPort 2 v) := by
      simp only [dy,macFramerOutput,Equiv.apply_symm_apply]
    rw [L,← WF]
    exact congrArg (fun t : Tape Bool => t.move .left) (H.trans H₁)
  have beforeWidths : ∀ bits ∈ before, bits.length=n := by
    intro bits mem
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
    exact hw a
  let ts := PublicRemainderDecision.tailCost (n+1) ((n+2)*before.length) 0
  let b := B.run ts (.tail,probed)
  obtain ⟨hb,hback,hhold⟩ := mountedDenseMACTailKeep dy probed n 0 before top beforeWidths
    (hw 1) nz Top
  change b.1=.done at hb
  have stopB : B.step b=none := by
    simp only [B,FixedBitMultitape.step,residentTapeMachine,hb,denseMACTail]
    rfl
  have RouteB : M.advance (.inr (.inl b.1),b.2)=(.inr (.inr .scan),b.2) := by
    simp only [M,FixedBitMultitape.advance,FixedBitMultitape.step,denseMACMonicCompare,hb]
    exact Prod.ext rfl (funext fun j => Tape.write_self _)
  obtain ⟨j,hj,runB⟩ := foldRouteRun B M (fun a => .inr (.inl a))
    (macMonicEmbedStep B M (fun a => .inr (.inl a)) (by
      intro a h b row H; simp [M,denseMACMonicCompare,B,dy] at H ⊢; rw [H]))
    (.tail,probed) ts b rfl stopB _ RouteB
  have input (side lane : Bool) : b.2 (compare.address (macComparePort side lane))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (if side then y else x)⟩ lane := by
    cases side
    · let u := compare.address (macComparePort false lane)
      have hd : dy.select u=none := by simp [dy,macFramerOutput,u,ParkX lane]
      have hB := hhold u hd
      change b.2 u = probed u at hB
      exact hB.trans ((by simp [probed,hd] : probed u = a.2 u).trans
        ((hpark u (ParkX lane)).trans (AtX lane)))
    · have hY := hback lane
      have L : dy.address (finTwoEquiv.symm lane)=compare.address (macComparePort true lane) := by
        rw [SameY]
        simp only [dy,macFramerOutput,Equiv.apply_symm_apply]
      rw [L,← packs] at hY
      exact hY
  let k := (n+2)*min x.length y.length
  let P := residentTapeMachine compare denseMACCompare
  let c := P.run ((k+1)+(k+1)) (.scan,b.2)
  have hy := PublicHigherDerivativeTrim.canonical_kept pre (1 : ZMod p) one_ne_zero
  obtain ⟨tag,hStop,hKeep⟩ := mountedDenseMACCompare compare b.2 x y hx hy input
  have hRun := macMonicCompareRuns frame compare ((k+1)+(k+1)) (.scan,b.2)
  have hDone : M.step (.inr (.inr c.1),c.2)=none := by
    cases H : P.transition c.1 (fun i => (c.2 i).head) with
    | none =>
      have HM : M.transition (.inr (.inr c.1)) (fun i => (c.2 i).head)=none := by
        change (P.transition c.1 _).map _=none
        rw [H]; rfl
      simp only [FixedBitMultitape.step,HM,Option.map_none]
    | some z =>
      change P.step c=none at hStop
      simp only [FixedBitMultitape.step,H,Option.map_some,reduceCtorEq] at hStop
  refine ⟨i+j+((k+1)+(k+1)),(.inr (.inr c.1),c.2),?_,?_,hDone,congrArg (fun t => (Sum.inr (Sum.inr t) : DenseMACMonicComparePhase)) tag,?_,?_⟩
  · have L : before.length=pre.length := List.length_map _
    have I : i ≤ (2*n+4)*y.length+2 := by simpa only [steps,wl] using hi
    have J : j ≤ PublicRemainderDecision.tailCost (n+1) ((n+2)*pre.length) 0+1 := by
      simpa only [ts,L] using hj
    exact Nat.add_le_add_right (Nat.add_le_add I J) _
  · have AB := (FixedBitMultitape.run_add M i j (.inl .start,bank)).trans
      ((congrArg (M.run j) runA).trans runB)
    exact (FixedBitMultitape.run_add M (i+j) ((k+1)+(k+1)) (.inl .start,bank)).trans
      ((congrArg (M.run ((k+1)+(k+1))) AB).trans hRun)
  · intro v
    exact (hKeep _).trans ((input false v).trans (AtX v).symm)
  · intro v
    exact (hKeep _).trans (input true v)

private abbrev MACAlign := PublicRemainderCancel.Align
private abbrev MACAlignMode := PublicRemainderCancel.AlignMode

private def macAlignCode : MACAlignMode → Fin 5
  | .seekTarget => 0 | .seekDivisor => 1 | .retreat => 2 | .ready => 3 | .bad => 4

private theorem macAlignFinite : Finite MACAlignMode :=
  Finite.of_injective macAlignCode (by intro a b h; cases a <;> cases b <;> first | rfl | cases h)

private def macAlignOffset : MACAlignMode → Bool
  | .retreat => true
  | _ => false

private def macAlignRow (h : Fin 4 → Bool) (d : Bool → Option Dir) (j : Fin 4) :
    Bool × Option Dir := (h j,d (macCompareLane j).1)

private def macAlignOnly (side : Bool) (v : Bool) : Option Dir :=
  if v=side then some .right else none

/-- Seek and align the same four packed tracks next to the high suffix.
The transition into retreat and exit from it pay for the left-head offset. -/
def denseMACAlign : FixedBitMultitape MACAlignMode 4 where
  controlFinite := macAlignFinite
  transition p h :=
    let x := macCompareRead h false
    let y := macCompareRead h true
    let row := macAlignRow h
    match p with
    | .seekTarget => if x.isSome then some (.seekTarget,row (macAlignOnly false))
      else some (.seekDivisor,row (fun _ => none))
    | .seekDivisor => if y.isSome then some (.seekDivisor,row (macAlignOnly true))
      else some (.retreat,row (fun _ => some .left))
    | .retreat => if y.isSome then
        if x.isSome then some (.retreat,row (fun _ => some .left))
        else some (.bad,row (fun _ => some .right))
      else some (.ready,row (fun _ => some .right))
    | .ready | .bad => none

private def macAlignImage (s : MACAlign) : FixedBitMultitape.Config MACAlignMode 4 :=
  macCompareImage s.mode (macAlignOffset s.mode) s.target s.divisor

private theorem macAlignDrive (s z : MACAlign) (d : Bool → Option Dir)
    (H : denseMACAlign.transition s.mode (fun j => ((macAlignImage s).2 j).head) =
      some (z.mode,macAlignRow (fun j => ((macAlignImage s).2 j).head) d))
    (K : ∀ side lane,
      frameMoveTape (macCompareTape (macAlignOffset s.mode) s.target s.divisor side lane) (d side) =
      macCompareTape (macAlignOffset z.mode) z.target z.divisor side lane) :
    denseMACAlign.advance (macAlignImage s)=macAlignImage z := by
  have E : denseMACAlign.transition (macAlignImage s).1 (fun j => ((macAlignImage s).2 j).head)=_ := H
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,E,Option.map_some,Option.getD_some]
  refine Prod.ext rfl (funext fun j => ?_)
  let t := macCompareTape (macAlignOffset s.mode) s.target s.divisor (macCompareLane j).1 (macCompareLane j).2
  change frameMoveTape (t.write t.head) (d (macCompareLane j).1) = _
  rw [Tape.write_self]
  exact K _ _

private theorem macAlignStep (s : MACAlign) :
    denseMACAlign.advance (macAlignImage s) =
      macAlignImage (PublicRemainderCancel.alignTick s).1 := by
  obtain ⟨p,⟨xl,xr⟩,⟨yl,yr⟩⟩ := s
  cases p with
  | seekTarget =>
    cases xr with
    | nil =>
      apply macAlignDrive _ _ (fun _ => none)
      · simp only [macAlignImage,denseMACAlign,macCompareReads,macAlignOffset]; rfl
      · intro _ _; rfl
    | cons a xr =>
      apply macAlignDrive _ _ (macAlignOnly false)
      · simp only [macAlignImage,denseMACAlign,macCompareReads,macAlignOffset]; rfl
      · intro side v
        cases side
        · exact macPackedRight xl xr a v
        · rfl
  | seekDivisor =>
    cases yr with
    | nil =>
      apply macAlignDrive _ _ (fun _ => some .left)
      · simp only [macAlignImage,denseMACAlign,macCompareReads,macAlignOffset]; rfl
      · intro _ _; rfl
    | cons a yr =>
      apply macAlignDrive _ _ (macAlignOnly true)
      · simp only [macAlignImage,denseMACAlign,macCompareReads,macAlignOffset]; rfl
      · intro side v
        cases side
        · rfl
        · exact macPackedRight yl yr a v
  | retreat =>
    cases yl with
    | nil =>
      apply macAlignDrive _ _ (fun _ => some .right)
      · simp only [macAlignImage,denseMACAlign,macCompareReads,macAlignOffset]; cases xl <;> rfl
      · intro side v
        cases side
        · exact Tape.move_left_right (macPackedTape ⟨xl,xr⟩ v)
        · exact Tape.move_left_right (macPackedTape ⟨[],yr⟩ v)
    | cons b yl =>
      cases xl with
      | nil =>
        apply macAlignDrive _ _ (fun _ => some .right)
        · simp only [macAlignImage,denseMACAlign,macCompareReads,macAlignOffset]; rfl
        · intro side v
          cases side
          · exact Tape.move_left_right (macPackedTape ⟨[],xr⟩ v)
          · exact Tape.move_left_right (macPackedTape ⟨b::yl,yr⟩ v)
      | cons a xl =>
        apply macAlignDrive _ _ (fun _ => some .left)
        · simp only [macAlignImage,denseMACAlign,macCompareReads,macAlignOffset]; rfl
        · intro side v
          cases side
          · exact congrArg (fun t : Tape Bool => t.move .left) (macPackedLeft xl xr a v)
          · exact congrArg (fun t : Tape Bool => t.move .left) (macPackedLeft yl yr b v)
  | ready => rfl
  | bad => rfl

private theorem macAlignExecute (s : MACAlign) (i : Nat) :
    denseMACAlign.run i (macAlignImage s)=
      macAlignImage (execute PublicRemainderCancel.alignTick i s).1 := by
  induction i generalizing s with
  | zero => rfl
  | succ i IH => rw [FixedBitMultitape.run,macAlignStep,IH,execute.eq_2]

/-- With both rows at the first occupied cells, the actual controller
moves the target head to the beginning of its high suffix and restores
the divisor head. Both row contents and all unselected tapes survive. -/
theorem mountedDenseMACAlign {N : Nat} (ports : ResidentTapeLanes 4 N)
    (bank : Fin N → Tape Bool) (early high divisor : List PackedCell)
    (L : high.length=divisor.length)
    (On : ∀ side lane, bank (ports.address (macComparePort side lane)) =
      macPackedTape ⟨[],if side then divisor else early++high⟩ lane) :
    let M := residentTapeMachine ports denseMACAlign
    let t := M.run (PublicRemainderCancel.alignCost (early++high).length divisor.length)
      (.seekTarget,bank)
    t.1=.ready ∧ M.step t=none ∧ (∀ side lane, t.2 (ports.address (macComparePort side lane)) =
      macPackedTape (if side then ⟨[],divisor⟩ else ⟨early.reverse,high⟩) lane) ∧
    ∀ j, ports.select j=none → t.2 j=bank j := by
  let s : MACAlign := ⟨.seekTarget,⟨[],early++high⟩,⟨[],divisor⟩⟩
  let z : MACAlign := ⟨.ready,⟨early.reverse,high⟩,⟨[],divisor⟩⟩
  have A : residentTapeView ports (.seekTarget,bank) = macAlignImage s := by
    refine Prod.ext rfl (funext fun j => ?_)
    have H := On (macCompareLane j).1 (macCompareLane j).2
    rw [macComparePort, Prod.eta, Equiv.symm_apply_apply] at H
    cases C : (macCompareLane j).1
    · simpa only [s,macAlignImage,macCompareImage,residentTapeView,macCompareTape,
        macAlignOffset,C,Bool.false_eq_true,ite_false] using H
    · simpa only [s,macAlignImage,macCompareImage,residentTapeView,macCompareTape,
        macAlignOffset,C,ite_true,Bool.false_eq_true,ite_false] using H
  let i := PublicRemainderCancel.alignCost (early++high).length divisor.length
  have B := macAlignExecute s i
  have H := PublicRemainderCancel.align_exact early high divisor L
  change execute PublicRemainderCancel.alignTick i s = (z,[]) at H
  rw [H] at B
  intro M t
  obtain ⟨C,K⟩ := residentTapeRun ports denseMACAlign (.seekTarget,bank) i
  have G := C.trans ((congrArg (denseMACAlign.run i) A).trans B)
  have tag : t.1=.ready := congrArg Prod.fst G
  refine ⟨tag,?_,?_,K⟩
  · simp only [M,FixedBitMultitape.step,residentTapeMachine,tag,denseMACAlign]
    rfl
  · intro j v
    have H' := congrFun (congrArg Prod.snd G) (macComparePort j v)
    cases j
    · simpa only [macAlignImage,macAlignOffset,macComparePort,macCompareImage,macCompareTape,
        residentTapeView,z,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false] using H'
    · simpa only [macAlignImage,macAlignOffset,macComparePort,macCompareImage,macCompareTape,
        residentTapeView,z,Equiv.apply_symm_apply,ite_true,Bool.false_eq_true,ite_false] using H'

/-- On the comparator's not-smaller branch the suffix begins at a
coefficient boundary. No numerical degree or target offset is stored in
the machine. The fixed-width native encoding proves the alignment. -/
theorem mountedDenseMACAlignCanonical {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 4 N) (bank : Fin N → Tape Bool) (x y : List (ZMod p))
    (hx : PublicFactorInputCodec.CanonicalDense x) (hy : PublicFactorInputCodec.CanonicalDense y)
    (degree : (PublicFactorOutputCodec.ofDense y).natDegree ≤ (PublicFactorOutputCodec.ofDense x).natDegree)
    (On : ∀ side lane, bank (ports.address (macComparePort side lane)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (if side then y else x)⟩ lane) :
    let k := x.length-y.length
    let early := PublicFactorInputCodec.paddedCoefficients (x.take k)
    let high := PublicFactorInputCodec.paddedCoefficients (x.drop k)
    let divisor := PublicFactorInputCodec.paddedCoefficients y
    let M := residentTapeMachine ports denseMACAlign
    let t := M.run (PublicRemainderCancel.alignCost
      (PublicFactorInputCodec.paddedCoefficients x).length divisor.length) (.seekTarget,bank)
    t.1=.ready ∧ M.step t=none ∧ (∀ side lane, t.2 (ports.address (macComparePort side lane)) =
      macPackedTape (if side then ⟨[],divisor⟩ else ⟨early.reverse,high⟩) lane) ∧
    ∀ j, ports.select j=none → t.2 j=bank j := by
  let k := x.length-y.length
  let early := PublicFactorInputCodec.paddedCoefficients (x.take k)
  let high := PublicFactorInputCodec.paddedCoefficients (x.drop k)
  let divisor := PublicFactorInputCodec.paddedCoefficients y
  have hxpos : 0 < x.length := by rcases hx with hx | hx <;> omega
  have hypos : 0 < y.length := by rcases hy with hy | hy <;> omega
  have hxy : y.length ≤ x.length := by
    rw [PublicFactorInputCodec.ofDense_degree _ hx,PublicFactorInputCodec.ofDense_degree _ hy] at degree
    omega
  have L : high.length=divisor.length := by
    have H : (x.drop k).length=y.length := by
      rw [List.length_drop]
      dsimp [k]
      omega
    dsimp only [high,divisor]
    rw [macComparePaddedLength,macComparePaddedLength,H]
  have X : PublicFactorInputCodec.paddedCoefficients x=early++high := by
    calc
      _ = PublicFactorInputCodec.paddedCoefficients (x.take k++x.drop k) :=
        congrArg PublicFactorInputCodec.paddedCoefficients (List.take_append_drop k x).symm
      _ = _ := by simp only [early,high,PublicFactorInputCodec.paddedCoefficients,framedWords,List.map_append,List.flatMap_append]
  have O (side lane : Bool) : bank (ports.address (macComparePort side lane)) =
      macPackedTape ⟨[],if side then divisor else early++high⟩ lane := by
    cases side
    · rw [On false lane]
      exact congrArg (fun z => macPackedTape ⟨[],z⟩ lane) X
    · exact On true lane
  dsimp only
  rw [X]
  exact mountedDenseMACAlign ports bank early high divisor L O

inductive DenseMACLeadPhase where
  | seek | probe | copy | rewind | done | bad
  deriving DecidableEq, Fintype

private def macLeadLeft : DenseMACLeadPhase → Bool
  | .probe | .copy | .rewind => true
  | _ => false

private def macLeadOtherLeft : DenseMACLeadPhase → Bool
  | .copy => true
  | _ => false

private def macLeadCell (w : Option Bool) (side lane head : Bool) : Bool :=
  if side then (w.map (fun b => macPackedCode (.data b) lane)).getD head else head

private def macLeadRow (h : Fin 4 → Bool) (d : Bool → Option Dir) (w : Option Bool)
    (j : Fin 4) : Bool × Option Dir :=
  let (side,lane) := macCompareLane j
  (macLeadCell w side lane (h j),d side)

/-- Capture the last packed coefficient from the actual right blank.
Writing the scratch pair backwards restores its little-endian order
without an extra copy. The target is rewound to its original first cell. -/
def denseMACLead : FixedBitMultitape DenseMACLeadPhase 4 where
  controlFinite := inferInstance
  transition p h :=
    let x := macCompareRead h false
    let row := macLeadRow h
    match p with
    | .seek => if x.isSome then some (.seek,row (macAlignOnly false) none)
      else some (.probe,row (fun b => if b then none else some .left) none)
    | .probe => match x with
      | some .sep => some (.copy,row (fun b => if b then none else some .left) none)
      | _ => some (.bad,row (fun _ => none) none)
    | .copy => match x with
      | some (.data b) => some (.copy,row (fun _ => some .left) (some b))
      | _ => some (.rewind,row (macAlignOnly true) none)
    | .rewind => if x.isSome then some (.rewind,row (fun b => if b then none else some .left) none)
      else some (.done,row (macAlignOnly false) none)
    | .done | .bad => none

private def macLeadTape (p : DenseMACLeadPhase) (x : PackedHead) (bits : List Bool)
    (side lane : Bool) : Tape Bool :=
  if side then
    let t := macPackedTape ⟨[],bits.map PackedCell.data⟩ lane
    if macLeadOtherLeft p then t.move .left else t
  else
    let t := macPackedTape x lane
    if macLeadLeft p then t.move .left else t

private def macLeadImage (p : DenseMACLeadPhase) (x : PackedHead) (bits : List Bool) :
    FixedBitMultitape.Config DenseMACLeadPhase 4 :=
  (p,fun j => macLeadTape p x bits (macCompareLane j).1 (macCompareLane j).2)

private theorem macLeadRead (p : DenseMACLeadPhase) (x : PackedHead) (bits : List Bool) :
    macCompareRead (fun j => ((macLeadImage p x bits).2 j).head) false =
      if macLeadLeft p then x.past.head? else x.rest.head? := by
  simp only [macCompareRead,macLeadImage,macLeadTape,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false]
  split
  · exact macPackedReadLeft x
  · exact macPackedReadRight x

private theorem macLeadDrive (p q : DenseMACLeadPhase) (x y : PackedHead) (bits bs : List Bool)
    (d : Bool → Option Dir) (w : Option Bool)
    (H : denseMACLead.transition p (fun j => ((macLeadImage p x bits).2 j).head) =
      some (q,macLeadRow (fun j => ((macLeadImage p x bits).2 j).head) d w))
    (K : ∀ side lane, let t := macLeadTape p x bits side lane
      frameMoveTape (t.write (macLeadCell w side lane t.head)) (d side) = macLeadTape q y bs side lane) :
    denseMACLead.advance (macLeadImage p x bits)=macLeadImage q y bs := by
  have E : denseMACLead.transition (macLeadImage p x bits).1
      (fun j => ((macLeadImage p x bits).2 j).head) = _ := H
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,E,Option.map_some,Option.getD_some]
  refine Prod.ext rfl (funext fun j => ?_)
  exact K (macCompareLane j).1 (macCompareLane j).2

private theorem macLeadPrepend (cs : List PackedCell) (c : PackedCell) (v : Bool) :
    ((macPackedTape ⟨[],cs⟩ v).move .left).write (macPackedCode c v) =
      macPackedTape ⟨[],c::cs⟩ v := by
  cases cs with
  | nil => rw [macPackedBlankLeft]; rfl
  | cons a rs =>
    simp [macPackedTape,Tape.mk₂,Tape.mk',Tape.write,Tape.move,ListBlank.cons_mk,
      ListBlank.head_mk,ListBlank.tail_mk]

private theorem macLeadSeek (xs l : List PackedCell) :
    denseMACLead.run (xs.length+1) (macLeadImage .seek ⟨l,xs⟩ []) =
      macLeadImage .probe ⟨xs.reverse++l,[]⟩ [] := by
  induction xs generalizing l with
  | nil =>
    change denseMACLead.advance (macLeadImage .seek ⟨l,[]⟩ []) = macLeadImage .probe ⟨l,[]⟩ []
    apply macLeadDrive _ _ _ _ _ _ (fun b => if b then none else some .left) none
    · simp only [denseMACLead,macLeadRead,macLeadLeft]; rfl
    · intro side v
      cases side <;> simp only [macLeadTape,macLeadLeft,macLeadOtherLeft,macLeadCell,
        Bool.false_eq_true,ite_false,ite_true,Option.map_none,Option.getD_none,Tape.write_self,frameMoveTape]
  | cons a xs ih =>
    have H : denseMACLead.advance (macLeadImage .seek ⟨l,a::xs⟩ []) =
        macLeadImage .seek ⟨a::l,xs⟩ [] := by
      apply macLeadDrive _ _ _ _ _ _ (macAlignOnly false) none
      · simp only [denseMACLead,macLeadRead,macLeadLeft]; rfl
      · intro side v
        cases side
        · simpa only [macLeadTape,macLeadLeft,macLeadCell,Bool.false_eq_true,ite_false,
            Tape.write_self,frameMoveTape,macAlignOnly,ite_true] using macPackedRight l xs a v
        · simp [macLeadTape,macLeadOtherLeft,macLeadCell,frameMoveTape,macAlignOnly]
    simp only [List.length_cons]
    rw [FixedBitMultitape.run,H]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (a::l)

private theorem macLeadProbe (l : List PackedCell) :
    denseMACLead.advance (macLeadImage .probe ⟨.sep::l,[]⟩ []) =
      macLeadImage .copy ⟨l,[.sep]⟩ [] := by
  apply macLeadDrive _ _ _ _ _ _ (fun b => if b then none else some .left) none
  · simp only [denseMACLead,macLeadRead,macLeadLeft]; rfl
  · intro j v
    cases j
    · simpa only [macLeadTape,macLeadLeft,macLeadCell,Bool.false_eq_true,ite_false,
        Tape.write_self,frameMoveTape,ite_true] using
        congrArg (fun t : Tape Bool => t.move .left) (macPackedLeft l [] .sep v)
    · simp only [macLeadTape,macLeadOtherLeft,macLeadCell,ite_true,Option.map_none,
        Option.getD_none,Tape.write_self,frameMoveTape,Bool.false_eq_true,ite_false]
      exact (macPackedBlankLeft v).symm

private abbrev LeadPrefix (l : List PackedCell) := l.head? = none ∨ l.head? = some PackedCell.sep

private theorem macLeadCopy (bs lead : List Bool) (l r : List PackedCell) (L : LeadPrefix l) :
    denseMACLead.run (bs.length+1) (macLeadImage .copy ⟨bs.map PackedCell.data++l,r⟩ lead) =
      macLeadImage .rewind ⟨l,bs.reverse.map PackedCell.data++r⟩ (bs.reverse++lead) := by
  induction bs generalizing r lead with
  | nil =>
    apply macLeadDrive _ _ _ _ _ _ (macAlignOnly true) none
    · simp only [List.map_nil,List.nil_append,denseMACLead,macLeadRead,macLeadLeft,ite_true]
      rcases L with E | E <;> rw [E]
    · intro side v
      cases side
      · simp only [macLeadTape,macLeadLeft,macLeadCell,Bool.false_eq_true,ite_false,
          Tape.write_self,frameMoveTape,macAlignOnly,List.map_nil,List.nil_append,List.reverse_nil]
      · simpa only [macLeadTape,macLeadOtherLeft,macLeadCell,ite_true,Option.map_none,
          Option.getD_none,Tape.write_self,frameMoveTape,macAlignOnly,List.reverse_nil,
          List.nil_append,Bool.false_eq_true,ite_false] using
          Tape.move_left_right (macPackedTape ⟨[],lead.map PackedCell.data⟩ v)
  | cons a bs IH =>
    have H : denseMACLead.advance (macLeadImage .copy ⟨(a::bs).map PackedCell.data++l,r⟩ lead) =
        macLeadImage .copy ⟨bs.map PackedCell.data++l,.data a::r⟩ (a::lead) := by
      apply macLeadDrive _ _ _ _ _ _ (fun _ => some .left) (some a)
      · simp only [List.map_cons,List.cons_append,denseMACLead,macLeadRead,macLeadLeft,ite_true]; rfl
      · intro side v
        cases side
        · simpa only [macLeadTape,macLeadLeft,macLeadCell,Bool.false_eq_true,ite_false,ite_true,
            Tape.write_self,frameMoveTape,List.map_cons,List.cons_append] using
            congrArg (fun t : Tape Bool => t.move .left) (macPackedLeft (bs.map PackedCell.data++l) r (.data a) v)
        · simpa only [macLeadTape,macLeadOtherLeft,macLeadCell,ite_true,Option.map_some,
            Option.getD_some,frameMoveTape,List.map_cons] using
            congrArg (fun t : Tape Bool => t.move .left) (macLeadPrepend (lead.map PackedCell.data) (.data a) v)
    simp only [List.length_cons]
    rw [FixedBitMultitape.run,H]
    simpa only [List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append] using IH (a::lead) (.data a::r)

private theorem macLeadRewind (l r : List PackedCell) (bits : List Bool) :
    denseMACLead.run (l.length+1) (macLeadImage .rewind ⟨l,r⟩ bits) =
      macLeadImage .done ⟨[],l.reverse++r⟩ bits := by
  induction l generalizing r with
  | nil =>
    change denseMACLead.advance (macLeadImage .rewind ⟨[],r⟩ bits) = macLeadImage .done ⟨[],r⟩ bits
    apply macLeadDrive _ _ _ _ _ _ (macAlignOnly false) none
    · simp only [denseMACLead,macLeadRead,macLeadLeft,ite_true]; rfl
    · intro side v
      cases side
      · simpa only [macLeadTape,macLeadLeft,macLeadCell,Bool.false_eq_true,ite_false,ite_true,
          Tape.write_self,frameMoveTape,macAlignOnly,List.reverse_nil,List.nil_append] using
          Tape.move_left_right (macPackedTape ⟨[],r⟩ v)
      · simp [macLeadTape,macLeadOtherLeft,macLeadCell,frameMoveTape,macAlignOnly]
  | cons a l ih =>
    have H : denseMACLead.advance (macLeadImage .rewind ⟨a::l,r⟩ bits) =
        macLeadImage .rewind ⟨l,a::r⟩ bits := by
      apply macLeadDrive _ _ _ _ _ _ (fun b => if b then none else some .left) none
      · simp only [denseMACLead,macLeadRead,macLeadLeft,ite_true]; rfl
      · intro side v
        cases side
        · simpa only [macLeadTape,macLeadLeft,macLeadCell,Bool.false_eq_true,ite_false,ite_true,
            Tape.write_self,frameMoveTape] using
            congrArg (fun t : Tape Bool => t.move .left) (macPackedLeft l r a v)
        · simp only [macLeadTape,macLeadOtherLeft,macLeadCell,ite_true,Option.map_none,
            Option.getD_none,Bool.false_eq_true,ite_false,Tape.write_self,frameMoveTape]
    simp only [List.length_cons]
    rw [FixedBitMultitape.run,H]
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (a::r)

/-- Seek and probe, copy the last word backwards, then rewind the target. -/
def macLeadCost (lo width : Nat) : Nat :=
  ((lo+width+1+1)+1)+(width+1)+(lo+1)

private theorem macLeadLocal (lo : List PackedCell) (bs : List Bool) (L : LeadPrefix lo.reverse) :
    denseMACLead.run (macLeadCost lo.length bs.length)
      (macLeadImage .seek ⟨[],lo++packet bs⟩ []) =
      macLeadImage .done ⟨[],lo++packet bs⟩ bs := by
  let x := lo++packet bs
  let a := macLeadImage .seek ⟨[],x⟩ []
  let b := macLeadImage .probe ⟨.sep::bs.reverse.map PackedCell.data++lo.reverse,[]⟩ []
  let c := macLeadImage .copy ⟨bs.reverse.map PackedCell.data++lo.reverse,[.sep]⟩ []
  let z := macLeadImage .rewind ⟨lo.reverse,packet bs⟩ bs
  have B : x.reverse = .sep::bs.reverse.map PackedCell.data++lo.reverse := by
    simp [x,packet,List.reverse_append,List.map_reverse]
  have A : denseMACLead.run (x.length+1) a=b := by
    simpa only [a,b,List.append_nil,B] using macLeadSeek x []
  have C : denseMACLead.advance b=c := macLeadProbe (bs.reverse.map PackedCell.data++lo.reverse)
  have D : denseMACLead.run (bs.length+1) c=z := by
    simpa only [c,z,packet,List.length_reverse,List.reverse_reverse,List.append_nil] using
      macLeadCopy bs.reverse [] lo.reverse [.sep] L
  have E : denseMACLead.run (lo.length+1) z=macLeadImage .done ⟨[],x⟩ bs := by
    simpa only [z,x,List.length_reverse,List.reverse_reverse] using
      macLeadRewind lo.reverse (packet bs) bs
  have Lx : x.length=lo.length+bs.length+1 := by simp [x,packet]; omega
  have hAB : denseMACLead.run (x.length+1+1) a=c := by
    rw [FixedBitMultitape.run_add,A]
    exact C
  have hABC : denseMACLead.run (x.length+1+1+(bs.length+1)) a=z :=
    (FixedBitMultitape.run_add denseMACLead _ _ a).trans ((congrArg (denseMACLead.run _) hAB).trans D)
  simpa only [macLeadCost,Lx] using
    (FixedBitMultitape.run_add denseMACLead _ _ a).trans ((congrArg (denseMACLead.run _) hABC).trans E)

private theorem macLeadWord (bs : List Bool) (v : Bool) :
    macPackedTape ⟨[],bs.map PackedCell.data⟩ v = seedPlace ⟨[],bs⟩ v := by
  rw [(mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedPlace_mk)]
  simp [macPackedTape,List.map_map,macPackedCode,Function.comp_def]

/-- At the original first occupied cell, capture the leading coefficient
into the blank register and restore the target exactly. The later
alignment may park this register; this call does not lose a preexisting
shift or pretend that a nonblank aligned suffix is a fresh left fence. -/
theorem mountedDenseMACLead {N : Nat} (ports : ResidentTapeLanes 4 N) (bank : Fin N → Tape Bool)
    (lo : List PackedCell) (bits : List Bool)
    (L : lo.reverse.head? = none ∨ lo.reverse.head? = some PackedCell.sep)
    (On : ∀ lane, bank (ports.address (macComparePort false lane)) =
      macPackedTape ⟨[],lo++packet bits⟩ lane)
    (Blank : ∀ lane, bank (ports.address (macComparePort true lane)) = seedPlace ⟨[],[]⟩ lane) :
    let M := residentTapeMachine ports denseMACLead
    let t := M.run (macLeadCost lo.length bits.length) (.seek,bank)
    t.1=.done ∧ M.step t=none ∧
    (∀ lane, t.2 (ports.address (macComparePort false lane))=bank (ports.address (macComparePort false lane))) ∧
    (∀ lane, t.2 (ports.address (macComparePort true lane))=seedPlace ⟨[],bits⟩ lane) ∧
    ∀ j, ports.select j=none → t.2 j=bank j := by
  let x : PackedHead := ⟨[],lo++packet bits⟩
  let i := macLeadCost lo.length bits.length
  have A : residentTapeView ports (.seek,bank) = macLeadImage .seek x [] := by
    refine Prod.ext rfl (funext fun j => ?_)
    have H (side : Bool) : bank (ports.address (macComparePort side (macCompareLane j).2)) =
        macLeadTape .seek x [] side (macCompareLane j).2 := by
      cases side
      · exact On _
      · exact (Blank _).trans (macLeadWord [] _).symm
    have H' := H (macCompareLane j).1
    rw [macComparePort, Prod.eta, Equiv.symm_apply_apply] at H'
    exact H'
  intro M t
  obtain ⟨E,K⟩ := residentTapeRun ports denseMACLead (.seek,bank) i
  have H := E.trans ((congrArg (denseMACLead.run i) A).trans (macLeadLocal lo bits L))
  have tag : t.1=.done := congrArg Prod.fst H
  refine ⟨tag,?_,?_,?_,K⟩
  · simp only [M,FixedBitMultitape.step,residentTapeMachine,tag,denseMACLead]
    rfl
  · intro l
    have G := congrFun (congrArg Prod.snd H) (macComparePort false l)
    have G' : t.2 (ports.address (macComparePort false l))=macPackedTape x l := by
      simpa only [macLeadImage,macComparePort,residentTapeView,macLeadTape,macLeadLeft,
        Equiv.apply_symm_apply,Bool.false_eq_true,ite_false,x] using G
    exact G'.trans (On l).symm
  · intro l
    have G := congrFun (congrArg Prod.snd H) (macComparePort true l)
    have G' : t.2 (ports.address (macComparePort true l))=macPackedTape ⟨[],bits.map PackedCell.data⟩ l := by
      simpa only [macLeadImage,macComparePort,residentTapeView,macLeadTape,macLeadOtherLeft,
        Equiv.apply_symm_apply,ite_true,Bool.false_eq_true,ite_false] using G
    exact G'.trans (macLeadWord bits l)

/-- For an actual padded coefficient vector, the copied register is
the literal canonical bit word of its final coefficient. It is not
loaded from a numerical coefficient computed by the host. -/
theorem mountedDenseMACLeadCanonical {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 4 N) (bank : Fin N → Tape Bool) (pre : List (ZMod p)) (a : ZMod p)
    (On : ∀ lane, bank (ports.address (macComparePort false lane)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (pre++[a])⟩ lane)
    (Blank : ∀ lane, bank (ports.address (macComparePort true lane)) = seedPlace ⟨[],[]⟩ lane) :
    let lo := PublicFactorInputCodec.paddedCoefficients pre
    let bits := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) a.val
    let M := residentTapeMachine ports denseMACLead
    let t := M.run (macLeadCost lo.length bits.length) (.seek,bank)
    t.1=.done ∧ M.step t=none ∧
    (∀ lane, t.2 (ports.address (macComparePort false lane))=bank (ports.address (macComparePort false lane))) ∧
    (∀ lane, t.2 (ports.address (macComparePort true lane))=seedPlace ⟨[],bits⟩ lane) ∧
    ∀ j, ports.select j=none → t.2 j=bank j := by
  let lo := PublicFactorInputCodec.paddedCoefficients pre
  let bits := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) a.val
  have B : PublicHigherDerivativeTrim.boundary lo.reverse=true := by
    simpa only [PublicFactorInputCodec.paddedCoefficients,lo,List.append_nil] using
      macTailPackedBoundary (pre.map PublicFactorInputCodec.rawWord) [] rfl
  have bp : LeadPrefix lo.reverse := by
    cases L : lo.reverse with
    | nil => exact .inl rfl
    | cons c r =>
      cases c
      · simp [PublicHigherDerivativeTrim.boundary,L] at B
      · exact .inr rfl
  have E : PublicFactorInputCodec.paddedCoefficients (pre++[a])=lo++packet bits := by
    change framedWords ((pre++[a]).map PublicFactorInputCodec.rawWord)=_
    simp only [List.map_append,List.map_cons,List.map_nil,framedWords,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [PublicNonmonicPowerIngress.padded_word]
    rfl
  exact mountedDenseMACLead ports bank lo bits bp
    (by intro lane; simpa only [E] using On lane) Blank

/-- A paid handoff that keeps the literal board. The second controller
starts only when the first is halted at an admitted phase. -/
def macPaidThen {Q R : Type} {N : Nat} (M : FixedBitMultitape Q N) (P : FixedBitMultitape R N)
    (admit : Q → Bool) (start : R) : FixedBitMultitape (Q ⊕ R) N where
  controlFinite := by
    let : Finite Q := M.controlFinite
    let : Finite R := P.controlFinite
    infer_instance
  transition q h := match q with
    | .inl a => match M.transition a h with
      | some (b,row) => some (.inl b,row)
      | none => if admit a then some (.inr start,fun j => (h j,none)) else none
    | .inr a => (P.transition a h).map fun z => (.inr z.1,z.2)

private theorem macPaidThen_admit {Q R : Type} {N : Nat}
    (M : FixedBitMultitape Q N) (P : FixedBitMultitape R N) (admit : Q → Bool) (start : R)
    (s : FixedBitMultitape.Config Q N) (halt : M.step s=none) (h : admit s.1=true) :
    (macPaidThen M P admit start).advance (.inl s.1,s.2)=(.inr start,s.2) := by
  have E : M.transition s.1 (fun j => (s.2 j).head)=none := by
    cases C : M.transition s.1 (fun j => (s.2 j).head) with
    | none => rfl
    | some z => simp only [FixedBitMultitape.step,C,Option.map_some,reduceCtorEq] at halt
  simp only [macPaidThen,FixedBitMultitape.advance,FixedBitMultitape.step,E,h,ite_true,
    Option.map_some,Option.getD_some]
  exact Prod.ext rfl (funext fun j => Tape.write_self _)

private theorem macPaidThen_first {Q R : Type} {N : Nat}
    (M : FixedBitMultitape Q N) (P : FixedBitMultitape R N) (admit : Q → Bool) (start : R)
    (s z : FixedBitMultitape.Config Q N) (n : Nat) (H : M.run n s=z) (halt : M.step z=none)
    (ha : admit z.1=true) :
    ∃ j≤n+1, (macPaidThen M P admit start).run j (.inl s.1,s.2)=(.inr start,z.2) := by
  apply foldRouteRun M (macPaidThen M P admit start) Sum.inl _ s n z H halt
    (.inr start,z.2) (macPaidThen_admit M P admit start z halt ha)
  apply macMonicEmbedStep
  intro a h b row E
  simp only [macPaidThen,E]

private theorem macPaidThen_last {Q R : Type} {N : Nat}
    (M : FixedBitMultitape Q N) (P : FixedBitMultitape R N) (admit : Q → Bool) (start : R)
    (n : Nat) (s : FixedBitMultitape.Config R N) :
    let z := P.run n s
    (macPaidThen M P admit start).run n (.inr s.1,s.2)=(.inr z.1,z.2) := by
  let Rm := macPaidThen M P admit start
  have E (u : FixedBitMultitape.Config R N) :
      Rm.advance (.inr u.1,u.2)=(.inr (P.advance u).1,(P.advance u).2) := by
    rcases u with ⟨p,b⟩
    cases H : P.step (p,b) with
    | none =>
      have H' : P.transition p (fun j => (b j).head)=none := by
        cases R : P.transition p (fun j => (b j).head) with
        | none => rfl
        | some z => simp only [FixedBitMultitape.step,R,Option.map_some,reduceCtorEq] at H
      simp only [Rm,macPaidThen,FixedBitMultitape.advance,FixedBitMultitape.step,H',
        Option.map_none,Option.getD_none]
    | some z =>
      have hx := macMonicEmbedStep P Rm Sum.inr
        (by intro a h b row hR; simp only [Rm,macPaidThen,hR,Option.map_some])
        (p,b) z H
      exact hx.trans (by simp only [FixedBitMultitape.advance,H,Option.getD_some])
  induction n generalizing s with
  | zero => rfl
  | succ n IH =>
    dsimp only
    rw [FixedBitMultitape.run,E,IH]
    rfl

private def macLeadDone : DenseMACLeadPhase → Bool
  | .done => true
  | _ => false

def denseMACLeadAlign {N : Nat} (capture align : ResidentTapeLanes 4 N) :
    FixedBitMultitape (DenseMACLeadPhase ⊕ MACAlignMode) N :=
  macPaidThen (residentTapeMachine capture denseMACLead) (residentTapeMachine align denseMACAlign)
    macLeadDone .seekTarget

/-- The non-smaller canonical inputs can capture the actual leading
coefficient and align the high suffix in one resident execution.
Neither stage reconstructs the other stage's input word: the same
divisor survives capture and the same scratch register survives
alignment. The routing row is paid. -/
theorem mountedDenseMACLeadAlign {p N : Nat} [Fact p.Prime]
    (capture align : ResidentTapeLanes 4 N) (bank : Fin N → Tape Bool)
    (pre : List (ZMod p)) (a : ZMod p) (y : List (ZMod p)) (ha : a≠0)
    (hy : PublicFactorInputCodec.CanonicalDense y)
    (degree : (PublicFactorOutputCodec.ofDense y).natDegree ≤
      (PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (AtX : ∀ lane, bank (capture.address (macComparePort false lane)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (pre++[a])⟩ lane)
    (Blank : ∀ lane, bank (capture.address (macComparePort true lane)) = seedPlace ⟨[],[]⟩ lane)
    (AtY : ∀ lane, bank (align.address (macComparePort true lane)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients y⟩ lane)
    (SameX : ∀ lane, align.address (macComparePort false lane)=capture.address (macComparePort false lane))
    (ParkY : ∀ lane, capture.select (align.address (macComparePort true lane))=none)
    (ParkLead : ∀ lane, align.select (capture.address (macComparePort true lane))=none) :
    let x := pre++[a]
    let bits := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) a.val
    let early := PublicFactorInputCodec.paddedCoefficients (x.take (x.length-y.length))
    let high := PublicFactorInputCodec.paddedCoefficients (x.drop (x.length-y.length))
    let divisor := PublicFactorInputCodec.paddedCoefficients y
    let M := denseMACLeadAlign capture align
    ∃ (j : Nat) (out : FixedBitMultitape.Config (DenseMACLeadPhase ⊕ MACAlignMode) N),
      j ≤ macLeadCost (PublicFactorInputCodec.paddedCoefficients pre).length bits.length+1+
        PublicRemainderCancel.alignCost (PublicFactorInputCodec.paddedCoefficients x).length divisor.length ∧
      M.run j (.inl .seek,bank)=out ∧ M.step out=none ∧ out.1=.inr .ready ∧
      (∀ side lane, out.2 (align.address (macComparePort side lane))=
        macPackedTape (if side then ⟨[],divisor⟩ else ⟨early.reverse,high⟩) lane) ∧
      (∀ lane, out.2 (capture.address (macComparePort true lane))=seedPlace ⟨[],bits⟩ lane) ∧
      ∀ j, capture.select j=none → align.select j=none → out.2 j=bank j := by
  let x : List (ZMod p) := pre++[a]
  let bits := canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) a.val
  let C := residentTapeMachine capture denseMACLead
  let A := residentTapeMachine align denseMACAlign
  let M := denseMACLeadAlign capture align
  let n := macLeadCost (PublicFactorInputCodec.paddedCoefficients pre).length bits.length
  let z := C.run n (.seek,bank)
  obtain ⟨tag,hStop,hKeep,hBits,hOther⟩ := mountedDenseMACLeadCanonical capture bank pre a AtX Blank
  have hz : macLeadDone z.1=true := by
    change z.1=.done at tag
    rw [tag]
    rfl
  obtain ⟨j,hj,hRun⟩ := macPaidThen_first C A macLeadDone .seekTarget (.seek,bank) z n rfl hStop hz
  have O (side lane : Bool) : z.2 (align.address (macComparePort side lane))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (if side then y else x)⟩ lane := by
    cases side
    · rw [SameX]
      exact (hKeep lane).trans (AtX lane)
    · exact (hOther _ (ParkY lane)).trans (AtY lane)
  have hx := PublicHigherDerivativeTrim.canonical_kept pre a ha
  obtain ⟨tag',hStop',hAligned,hParked⟩ := mountedDenseMACAlignCanonical align z.2 x y hx hy degree O
  let m := PublicRemainderCancel.alignCost (PublicFactorInputCodec.paddedCoefficients x).length
    (PublicFactorInputCodec.paddedCoefficients y).length
  let out := A.run m (.seekTarget,z.2)
  have Stops : M.step (.inr out.1,out.2)=none := by
    have H : A.transition out.1 (fun j => (out.2 j).head)=none := by
      change A.step out=none at hStop'
      cases E : A.transition out.1 (fun j => (out.2 j).head) with
      | none => rfl
      | some q => simp only [FixedBitMultitape.step,E,Option.map_some,reduceCtorEq] at hStop'
    simp only [M,denseMACLeadAlign,macPaidThen,A,FixedBitMultitape.step,H,Option.map_none]
  refine ⟨j+m,(.inr out.1,out.2),Nat.add_le_add_right hj m,?_,Stops,congrArg Sum.inr tag',hAligned,?_,?_⟩
  · have H := macPaidThen_last C A macLeadDone .seekTarget m (.seekTarget,z.2)
    exact (FixedBitMultitape.run_add M j m (.inl .seek,bank)).trans
      ((congrArg (M.run m) hRun).trans H)
  · intro lane
    exact (hParked _ (ParkLead lane)).trans (hBits lane)
  · intro j hC hA
    exact (hParked j hA).trans (hOther j hC)

inductive DenseMACNegPhase where
  | scan (borrow : Bool)
  | back | ready
  deriving DecidableEq, Fintype

/-- Subtract the captured nonzero coefficient from the modulus in place.
The guard checks both occupancy tracks at every step. The modulus is a
read-only width ruler and both head pairs return to their first cells. -/
def denseMACNeg : FixedBitMultitape DenseMACNegPhase 4 where
  controlFinite := inferInstance
  transition q h :=
    let x := macCompareRead h false
    let y := macCompareRead h true
    let row d := macLeadRow h (fun _ => some d)
    match q with
    | .scan b => match x,y with
      | some (.data a), some (.data c) =>
        some (.scan (borrowOut a c b),row .right (some (xor3 a c b)))
      | none,none => if b then none else some (.back,row .left none)
      | _,_ => none
    | .back => match x,y with
      | some (.data _),some (.data _) => some (.back,row .left none)
      | none,none => some (.ready,row .right none)
      | _,_ => none
    | .ready => none

private def macNegDigits : Bool → List (Bool × Bool) → Bool × List Bool
  | b, [] => (b,[])
  | b, (x,y)::ds =>
    let z := macNegDigits (borrowOut x y b) ds
    (z.1,xor3 x y b::z.2)

private theorem macNegDigits_length (b : Bool) (ds : List (Bool × Bool)) :
    (macNegDigits b ds).2.length=ds.length := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih => rcases d with ⟨x,y⟩; simp [macNegDigits,ih]

private theorem macNegDigits_value (b : Bool) (ds : List (Bool × Bool)) :
    let z := macNegDigits b ds
    represented id z.2 + represented Prod.snd ds + bitN b =
      represented Prod.fst ds + 2^ds.length * bitN z.1 := by
  induction ds generalizing b with
  | nil => simp [macNegDigits,represented]
  | cons c ds ih =>
    rcases c with ⟨x,y⟩
    have H := ih (borrowOut x y b)
    have K : bitN (xor3 x y b)+bitN y+bitN b=bitN x+2*bitN (borrowOut x y b) := by
      cases x <;> cases y <;> cases b <;> decide
    simp only [macNegDigits,represented,id_eq,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_assoc,Nat.mul_comm 2 (bitN _),←Nat.mul_assoc,Nat.mul_comm _ 2]
    omega

private theorem macNegDrive (p q : DenseMACNegPhase) (o z : Bool)
    (x y x' y' : PackedHead) (d : Dir) (w : Option Bool)
    (H : denseMACNeg.transition p (fun j => ((macCompareImage p o x y).2 j).head) =
      some (q,macLeadRow (fun j => ((macCompareImage p o x y).2 j).head) (fun _ => some d) w))
    (K : ∀ side lane, let t := macCompareTape o x y side lane
      (t.write (macLeadCell w side lane t.head)).move d = macCompareTape z x' y' side lane) :
    denseMACNeg.advance (macCompareImage p o x y)=macCompareImage q z x' y' := by
  have E : denseMACNeg.transition (macCompareImage p o x y).1
      (fun j => ((macCompareImage p o x y).2 j).head) = _ := H
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,E,Option.map_some,Option.getD_some]
  exact Prod.ext rfl (funext fun j => K (macCompareLane j).1 (macCompareLane j).2)

private theorem macNegWrite (l r : List PackedCell) (x y : Bool) (v : Bool) :
    (macPackedTape ⟨l,.data x::r⟩ v).write (wordBitCode y v) =
      macPackedTape ⟨l,.data y::r⟩ v := by
  rfl

private theorem macNegScanOne (b a c : Bool) (l r x y : List PackedCell) :
    denseMACNeg.advance (macCompareImage (.scan b) false ⟨l,.data a::x⟩ ⟨r,.data c::y⟩) =
      macCompareImage (.scan (borrowOut a c b)) false ⟨.data a::l,x⟩ ⟨.data (xor3 a c b)::r,y⟩ := by
  apply macNegDrive _ _ _ _ _ _ _ _ .right (some (xor3 a c b))
  · simp only [denseMACNeg,macCompareReads]; rfl
  · intro j v
    cases j
    · change ((macPackedTape ⟨l,.data a::x⟩ v).write (macPackedTape ⟨l,.data a::x⟩ v).head).move .right = _
      rw [Tape.write_self]
      exact macPackedRight l x (.data a) v
    · change ((macPackedTape ⟨r,.data c::y⟩ v).write (wordBitCode (xor3 a c b) v)).move .right = _
      rw [macNegWrite]
      exact macPackedRight r y (.data (xor3 a c b)) v

private theorem macNegScans (b : Bool) (ds : List (Bool × Bool)) (l r : List PackedCell) :
    let z := macNegDigits b ds
    denseMACNeg.run ds.length (macCompareImage (.scan b) false
      ⟨l,ds.map (fun d => .data d.1)⟩ ⟨r,ds.map (fun d => .data d.2)⟩) =
      macCompareImage (.scan z.1) false
        ⟨(ds.map (fun d => .data d.1)).reverse++l,[]⟩ ⟨(z.2.map PackedCell.data).reverse++r,[]⟩ := by
  induction ds generalizing b l r with
  | nil => rfl
  | cons d ds ih =>
    rcases d with ⟨a,c⟩
    simp only [List.length_cons,List.map_cons,FixedBitMultitape.run,macNegScanOne,macNegDigits,
      List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (borrowOut a c b) (.data a::l) (.data (xor3 a c b)::r)

private theorem macNegTurn (l r : List PackedCell) :
    denseMACNeg.advance (macCompareImage (.scan false) false ⟨l,[]⟩ ⟨r,[]⟩) =
      macCompareImage .back true ⟨l,[]⟩ ⟨r,[]⟩ := by
  apply macNegDrive _ _ _ _ _ _ _ _ .left none
  · simp only [denseMACNeg,macCompareReads]; rfl
  · intro j v
    cases j
    · let t := macPackedTape ⟨l,[]⟩ v
      change (t.write t.head).move .left = t.move .left
      rw [Tape.write_self]
    · let t := macPackedTape ⟨r,[]⟩ v
      change (t.write t.head).move .left = t.move .left
      rw [Tape.write_self]

private theorem macNegBack (l r x y : List PackedCell) (a c : Bool) :
    denseMACNeg.advance (macCompareImage .back true ⟨.data a::l,x⟩ ⟨.data c::r,y⟩) =
      macCompareImage .back true ⟨l,.data a::x⟩ ⟨r,.data c::y⟩ := by
  apply macNegDrive _ _ _ _ _ _ _ _ .left none
  · simp only [denseMACNeg,macCompareReads]; rfl
  · intro j v
    cases j
    · let t := (macPackedTape ⟨.data a::l,x⟩ v).move .left
      change (t.write t.head).move .left = _
      rw [Tape.write_self]
      exact congrArg (fun u : Tape Bool => u.move .left) (macPackedLeft l x (.data a) v)
    · let t := (macPackedTape ⟨.data c::r,y⟩ v).move .left
      change (t.write t.head).move .left = _
      rw [Tape.write_self]
      exact congrArg (fun u : Tape Bool => u.move .left) (macPackedLeft r y (.data c) v)

private theorem macNegDone (x y : List PackedCell) :
    denseMACNeg.advance (macCompareImage .back true ⟨[],x⟩ ⟨[],y⟩) =
      macCompareImage .ready false ⟨[],x⟩ ⟨[],y⟩ := by
  apply macNegDrive _ _ _ _ _ _ _ _ .right none
  · simp only [denseMACNeg,macCompareReads]; rfl
  · intro j v
    cases j
    · let t := macPackedTape ⟨[],x⟩ v
      change ((t.move .left).write (t.move .left).head).move .right = t
      rw [Tape.write_self,Tape.move_left_right]
    · let t := macPackedTape ⟨[],y⟩ v
      change ((t.move .left).write (t.move .left).head).move .right = t
      rw [Tape.write_self,Tape.move_left_right]

private theorem macNegRewind (l r : List Bool) (x y : List PackedCell) (h : l.length=r.length) :
    denseMACNeg.run (l.length+1) (macCompareImage .back true
      ⟨l.map PackedCell.data,x⟩ ⟨r.map PackedCell.data,y⟩) =
      macCompareImage .ready false ⟨[],(l.map PackedCell.data).reverse++x⟩
        ⟨[],(r.map PackedCell.data).reverse++y⟩ := by
  induction l generalizing r x y with
  | nil =>
    cases r
    · exact macNegDone x y
    · simp at h
  | cons a ls ih =>
    cases r with
    | nil => simp at h
    | cons c rs =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at h
      simp only [List.length_cons,List.map_cons,FixedBitMultitape.run,macNegBack,List.reverse_cons,
        List.append_assoc,List.singleton_append]
      exact ih rs (.data a::x) (.data c::y) h

private theorem macNeg_exact (ds : List (Bool × Bool)) (hb : (macNegDigits false ds).1=false) :
    denseMACNeg.run (ds.length+1+(ds.length+1))
      (macCompareImage (.scan false) false ⟨[],ds.map (fun d => .data d.1)⟩
        ⟨[],ds.map (fun d => .data d.2)⟩) =
      macCompareImage .ready false ⟨[],ds.map (fun d => .data d.1)⟩
        ⟨[],(macNegDigits false ds).2.map PackedCell.data⟩ := by
  let z := macNegDigits false ds
  have A := macNegScans false ds [] []
  simp only [hb,List.append_nil] at A
  have B := macNegRewind (ds.map Prod.fst).reverse z.2.reverse [] []
    (by simp [z,macNegDigits_length])
  simp only [List.length_reverse,List.length_map,List.map_reverse,List.map_map,List.reverse_reverse,
    List.append_nil,Function.comp_def,z] at B
  rw [Nat.add_assoc,FixedBitMultitape.run_add,A,
    show 1+(ds.length+1)=ds.length+1+1 by omega,FixedBitMultitape.run,macNegTurn]
  exact B

/-- For a captured nonzero field coefficient, the same occupied register
is rewritten to the canonical additive inverse, in two scans and two
boundary rows. The existing modulus word and all other tapes are restored
or untouched respectively. Zero is excluded: the unsigned result for zero
would be the modulus rather than a canonical residue. -/
theorem mountedDenseMACNeg {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 4 N) (bank : Fin N → Tape Bool) (a : ZMod p) (ha : a≠0)
    (On : ∀ side lane, bank (ports.address (macComparePort side lane)) =
      seedPlace ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p)
        (if side then a.val else p)⟩ lane) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let M := residentTapeMachine ports denseMACNeg
    let out := M.run (w+1+(w+1)) (.scan false,bank)
    out.1=.ready ∧ M.step out=none ∧
    (∀ lane, out.2 (ports.address (macComparePort true lane))=
      seedPlace ⟨[],canonicalBits w (-a).val⟩ lane) ∧
    (∀ lane, out.2 (ports.address (macComparePort false lane))=
      bank (ports.address (macComparePort false lane))) ∧
    ∀ j, ports.select j=none → out.2 j=bank j := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let x := canonicalBits w p
  let y := canonicalBits w a.val
  let ds := x.zip y
  let z := macNegDigits false ds
  have Eₓ : x.length=w := canonicalBits_length _ _
  have Eᵧ : y.length=w := canonicalBits_length _ _
  have len : ds.length=w := by simp [ds,Eₓ,Eᵧ]
  have F : ds.map Prod.fst=x := by simp [ds,List.map_fst_zip,Eₓ,Eᵧ]
  have G : ds.map Prod.snd=y := by simp [ds,List.map_snd_zip,Eₓ,Eᵧ]
  have hfit : p<2^w := by
    have H := Nat.le_pow_clog (by decide : 1<2) p
    have T := Nat.two_pow_pos (PublicFactorInputCodec.rawWidth p)
    simp only [w,PublicNonmonicPowerIngress.mountedWidth,Nat.pow_succ,PublicFactorInputCodec.rawWidth] at T ⊢
    omega
  have X : represented Prod.fst ds=p := by
    rw [←(show represented id (ds.map Prod.fst)=represented Prod.fst ds from represented_map _ _ _),F]
    exact PublicFactorOutputCodec.readCanonicalBits _ _ hfit
  have aval := ZMod.val_lt a
  have Y : represented Prod.snd ds=a.val := by
    rw [←(show represented id (ds.map Prod.snd)=represented Prod.snd ds from represented_map _ _ _),G]
    exact PublicFactorOutputCodec.readCanonicalBits _ _ (aval.trans hfit)
  have V := macNegDigits_value false ds
  change represented id z.2 + represented Prod.snd ds + bitN false =
    represented Prod.fst ds + 2^ds.length * bitN z.1 at V
  rw [X,Y,len] at V
  have L : z.2.length=w := (macNegDigits_length false ds).trans len
  have B : z.1=false := by
    have K := represented_lt id z.2
    rw [L] at K
    cases C : z.1 <;> simp [C,bitN] at V ⊢
    omega
  have R : z.2=canonicalBits w (-a).val := by
    apply sameBits (L.trans (canonicalBits_length _ _).symm)
    rw [PublicFactorOutputCodec.readCanonicalBits _ _ ((ZMod.val_lt (-a)).trans hfit),(@ZMod.val_neg_of_ne_zero p inferInstance a ⟨ha⟩)]
    simp only [B,bitN,Bool.false_eq_true,ite_false,Nat.mul_zero,Nat.add_zero] at V
    omega
  have F' : ds.map (fun d => PackedCell.data d.1)=x.map PackedCell.data := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map PackedCell.data) F
  have G' : ds.map (fun d => PackedCell.data d.2)=y.map PackedCell.data := by
    simpa only [List.map_map,Function.comp_def] using congrArg (List.map PackedCell.data) G
  let a₀ : PackedHead := ⟨[],x.map PackedCell.data⟩
  let b₀ : PackedHead := ⟨[],y.map PackedCell.data⟩
  let b₁ : PackedHead := ⟨[],(canonicalBits w (-a).val).map PackedCell.data⟩
  have A : residentTapeView ports (DenseMACNegPhase.scan false,bank) = macCompareImage (.scan false) false a₀ b₀ := by
    refine Prod.ext rfl (funext fun j => ?_)
    have H (side : Bool) : bank (ports.address (macComparePort side (macCompareLane j).2)) =
        macCompareTape false a₀ b₀ side (macCompareLane j).2 := by
      cases side
      · exact (On false _).trans (macLeadWord x _).symm
      · exact (On true _).trans (macLeadWord y _).symm
    have H' := H (macCompareLane j).1
    rw [macComparePort, Prod.eta, Equiv.symm_apply_apply] at H'
    exact H'
  have Run : denseMACNeg.run (w+1+(w+1)) (macCompareImage (.scan false) false a₀ b₀) =
      macCompareImage .ready false a₀ b₁ := by
    have H := macNeg_exact ds B
    rw [len,F',G',show (macNegDigits false ds).2=canonicalBits w (-a).val from R] at H
    exact H
  intro _ M out
  obtain ⟨E,K⟩ := residentTapeRun ports denseMACNeg (.scan false,bank) (w+1+(w+1))
  have H := E.trans ((congrArg (denseMACNeg.run _) A).trans Run)
  have tag : out.1=.ready := congrArg Prod.fst H
  refine ⟨tag,?_,?_,?_,K⟩
  · simp only [M,FixedBitMultitape.step,residentTapeMachine,tag,denseMACNeg]
    rfl
  · intro l
    have G₁ := congrFun (congrArg Prod.snd H) (macComparePort true l)
    change out.2 (ports.address (macComparePort true l)) =
      macCompareTape false a₀ b₁ (macCompareLane (macComparePort true l)).1
        (macCompareLane (macComparePort true l)).2 at G₁
    rw [macComparePort,Equiv.apply_symm_apply] at G₁
    exact G₁.trans (macLeadWord _ _)
  · intro l
    have G₀ := congrFun (congrArg Prod.snd H) (macComparePort false l)
    change out.2 (ports.address (macComparePort false l)) =
      macCompareTape false a₀ b₁ (macCompareLane (macComparePort false l)).1
        (macCompareLane (macComparePort false l)).2 at G₀
    rw [macComparePort,Equiv.apply_symm_apply] at G₀
    exact G₀.trans ((macLeadWord _ _).trans (On false l).symm)

private def macLeadAligned : DenseMACLeadPhase ⊕ MACAlignMode → Bool
  | .inr .ready => true
  | _ => false

def denseMACLeadAlignNeg {N : Nat} (capture align neg : ResidentTapeLanes 4 N) :
    FixedBitMultitape ((DenseMACLeadPhase ⊕ MACAlignMode) ⊕ DenseMACNegPhase) N :=
  macPaidThen (denseMACLeadAlign capture align) (residentTapeMachine neg denseMACNeg)
    macLeadAligned (.scan false)

/-- The same captured coefficient is negated on the same board after
alignment. No restored prefix or second copy of the captured coefficient
is required. The actual aligned polynomial streams and original modulus
word are kept in place for a later multiply-accumulate stage. -/
theorem mountedDenseMACLeadAlignNeg {p N : Nat} [Fact p.Prime]
    (capture align neg : ResidentTapeLanes 4 N) (bank : Fin N → Tape Bool)
    (pre : List (ZMod p)) (a : ZMod p) (y : List (ZMod p)) (ha : a≠0)
    (hy : PublicFactorInputCodec.CanonicalDense y)
    (degree : (PublicFactorOutputCodec.ofDense y).natDegree ≤
      (PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (AtX : ∀ lane, bank (capture.address (macComparePort false lane)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (pre++[a])⟩ lane)
    (Blank : ∀ lane, bank (capture.address (macComparePort true lane)) = seedPlace ⟨[],[]⟩ lane)
    (AtY : ∀ lane, bank (align.address (macComparePort true lane)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients y⟩ lane)
    (SameX : ∀ lane, align.address (macComparePort false lane)=capture.address (macComparePort false lane))
    (ParkY : ∀ lane, capture.select (align.address (macComparePort true lane))=none)
    (ParkLead : ∀ lane, align.select (capture.address (macComparePort true lane))=none)
    (SameLead : ∀ lane, neg.address (macComparePort true lane)=capture.address (macComparePort true lane))
    (ParkPoly : ∀ side lane, neg.select (align.address (macComparePort side lane))=none)
    (AtMod : ∀ lane, bank (neg.address (macComparePort false lane)) =
      seedPlace ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ lane)
    (ParkModC : ∀ lane, capture.select (neg.address (macComparePort false lane))=none)
    (ParkModA : ∀ lane, align.select (neg.address (macComparePort false lane))=none) :
    let x := pre++[a]
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let early := PublicFactorInputCodec.paddedCoefficients (x.take (x.length-y.length))
    let high := PublicFactorInputCodec.paddedCoefficients (x.drop (x.length-y.length))
    let divisor := PublicFactorInputCodec.paddedCoefficients y
    let M := denseMACLeadAlignNeg capture align neg
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        ((DenseMACLeadPhase ⊕ MACAlignMode) ⊕ DenseMACNegPhase) N),
      j ≤ macLeadCost (PublicFactorInputCodec.paddedCoefficients pre).length w+1+
        PublicRemainderCancel.alignCost (PublicFactorInputCodec.paddedCoefficients x).length divisor.length+
        1+(w+1+(w+1)) ∧
      M.run j (.inl (.inl .seek),bank)=out ∧ M.step out=none ∧ out.1=.inr .ready ∧
      (∀ side lane, out.2 (align.address (macComparePort side lane))=
        macPackedTape (if side then ⟨[],divisor⟩ else ⟨early.reverse,high⟩) lane) ∧
      (∀ lane, out.2 (capture.address (macComparePort true lane))=
        seedPlace ⟨[],canonicalBits w (-a).val⟩ lane) ∧
      (∀ lane, out.2 (neg.address (macComparePort false lane))=bank (neg.address (macComparePort false lane))) ∧
      (x.drop (x.length-y.length)).length=y.length ∧
      x.take (x.length-y.length) ++ x.drop (x.length-y.length)=x ∧
      PublicFactorInputCodec.CanonicalDense x ∧ (PublicFactorOutputCodec.ofDense x).leadingCoeff=a ∧
      ∀ j, capture.select j=none → align.select j=none → neg.select j=none → out.2 j=bank j := by
  let L := denseMACLeadAlign capture align
  let C := residentTapeMachine neg denseMACNeg
  let M := denseMACLeadAlignNeg capture align neg
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let m := w+1+(w+1)
  obtain ⟨i,z,hi,hL,hStop,hTag,hPoly,hLead,hKeep⟩ :=
    mountedDenseMACLeadAlign capture align bank pre a y ha hy degree AtX Blank AtY SameX ParkY ParkLead
  have E : macLeadAligned z.1=true := by rw [hTag]; rfl
  obtain ⟨j,hj,hRun⟩ := macPaidThen_first L C macLeadAligned (.scan false) (.inl .seek,bank)
    z i hL hStop E
  have On (side lane : Bool) : z.2 (neg.address (macComparePort side lane)) =
      seedPlace ⟨[],canonicalBits w (if side then a.val else p)⟩ lane := by
    cases side
    · exact (hKeep _ (ParkModC lane) (ParkModA lane)).trans (AtMod lane)
    · rw [SameLead]
      exact hLead lane
  obtain ⟨tag,hStop',hNeg,hMod,hPark⟩ := mountedDenseMACNeg neg z.2 a ha On
  let out := C.run m (.scan false,z.2)
  change out.1=.ready at tag
  have Stops : M.step (.inr out.1,out.2)=none := by
    rw [tag]
    simp only [M,denseMACLeadAlignNeg,macPaidThen,FixedBitMultitape.step,residentTapeMachine,denseMACNeg]
    rfl
  rw [canonicalBits_length] at hi
  refine ⟨j+m,(.inr out.1,out.2),by dsimp [m,w] at *; omega,?_,Stops,congrArg Sum.inr tag,?_,?_,?_,?_⟩
  · have H := macPaidThen_last L C macLeadAligned (.scan false) m (.scan false,z.2)
    exact (FixedBitMultitape.run_add M j m (.inl (.inl .seek),bank)).trans
      ((congrArg (M.run m) hRun).trans H)
  · intro side lane
    exact (hPark _ (ParkPoly side lane)).trans (hPoly side lane)
  · intro lane
    rw [←SameLead]
    exact hNeg lane
  · intro lane
    exact (hMod lane).trans (hKeep _ (ParkModC lane) (ParkModA lane))
  · let x := pre++[a]
    have X : x.length=pre.length+1 := by simp [x]
    have Last : (x[x.length-1]?).getD 0=a := by
      rw [X,Nat.add_sub_cancel]
      simp [x]
    have CanX : PublicFactorInputCodec.CanonicalDense x := by
      by_cases E : x.length=1
      · exact .inl E
      · exact .inr ⟨by omega,by rw [Last]; exact ha⟩
    have H := degree
    change (PublicFactorOutputCodec.ofDense y).natDegree ≤ (PublicFactorOutputCodec.ofDense x).natDegree at H
    rw [PublicFactorInputCodec.ofDense_degree y hy,PublicFactorInputCodec.ofDense_degree x CanX] at H
    have Y : 0<y.length := by rcases hy with h|h <;> omega
    have Align : (x.drop (x.length-y.length)).length=y.length := by
      rw [List.length_drop]
      omega
    have Lead : (PublicFactorOutputCodec.ofDense x).leadingCoeff=a := by
      change (PublicFactorOutputCodec.ofDense x).coeff (PublicFactorOutputCodec.ofDense x).natDegree=a
      rw [PublicFactorInputCodec.ofDense_degree x CanX]
      exact Last
    refine ⟨Align,List.take_append_drop _ _,CanX,Lead,?_⟩
    intro q hC hA hN
    exact (hPark q hN).trans (hKeep q hC hA)

inductive DenseMACUnframePhase where
  | copy | back | ready
  deriving DecidableEq, Fintype

private def macRawCells : List PackedCell → List Bool :=
  List.filterMap fun | .data b => some b | .sep => none

private def macRecordCells : List PackedCell → List Bool :=
  List.filterMap fun | .data _ => none | .sep => some true

private def macUnframeRow (h : Fin 6 → Bool) (x r c : Option Dir)
    (raw mark : Option Bool) (j : Fin 6) : Bool × Option Dir :=
  let (i,v) := frameNumber j
  if i=0 then (h j,x) else if i=1 then ((raw.map (fun b => wordBitCode b v)).getD (h j),r)
  else ((mark.map (fun b => wordBitCode b v)).getD (h j),c)

/-- Unframe one physically mounted suffix, preserving all its padded data
bits. Each true count mark is paid for by the corresponding separator
row. The reverse pass uses the two fresh tapes' left blanks, not the
source's left blank, so an earlier packed prefix may stay in place. -/
def denseMACUnframe : FixedBitMultitape DenseMACUnframePhase 6 where
  controlFinite := inferInstance
  transition q h :=
    let cell := macPackedRead (fun v => h (seedPort 0 v))
    let raw := h (seedPort 1 false)
    let mark := h (seedPort 2 false)
    let L := some Dir.left
    let R := some Dir.right
    let row := macUnframeRow h
    match q with
    | .copy => match cell with
      | some (.data b) => some (.copy,row R R none (some b) none)
      | some .sep => some (.copy,row R none R none (some true))
      | none => some (.back,row L L L none none)
    | .back =>
      if !raw && !mark then some (.ready,row R R R none none)
      else match cell with
        | some (.data _) => if raw then some (.back,row L L none none none) else none
        | some .sep => if mark then some (.back,row L none L none none) else none
        | none => none
    | .ready => none

private def macUnframeTape (o : Bool) (s : PackedHead) (r c : WordHead) (i : Fin 3) (v : Bool) :
    Tape Bool :=
  let t := if i=0 then macPackedTape s v else seedPlace (if i=1 then r else c) v
  if o then t.move .left else t

private def macUnframeImg (q : DenseMACUnframePhase) (o : Bool)
    (s : PackedHead) (r c : WordHead) : FixedBitMultitape.Config DenseMACUnframePhase 6 :=
  (q,fun j => macUnframeTape o s r c (frameNumber j).1 (frameNumber j).2)

private theorem macUnframeAt (q : DenseMACUnframePhase) (o : Bool)
    (s : PackedHead) (r c : WordHead) (i : Fin 3) (v : Bool) :
    (macUnframeImg q o s r c).2 (seedPort i v)=macUnframeTape o s r c i v := by
  simp only [macUnframeImg,seedPort,Equiv.apply_symm_apply]

private theorem macUnframeRead (q : DenseMACUnframePhase) (o : Bool)
    (s : PackedHead) (r c : WordHead) :
    macPackedRead (fun v => ((macUnframeImg q o s r c).2 (seedPort 0 v)).head) =
      if o then s.past.head? else s.rest.head? := by
  simp only [macUnframeAt,macUnframeTape,ite_true]
  cases o
  · exact macPackedReadRight s
  · exact macPackedReadLeft s

private theorem macUnframeOcc (q : DenseMACUnframePhase) (s : PackedHead) (r c : WordHead) (i : Bool) :
    ((macUnframeImg q true s r c).2 (seedPort (if i then 2 else 1) false)).head =
      !(if i then c else r).past.isEmpty := by
  cases i
  · rcases r with ⟨l,rs⟩
    cases l <;> rfl
  · rcases c with ⟨l,rs⟩
    cases l <;> rfl

private def macUnframeMove (t : Tape Bool) (d : Option Dir) : Tape Bool :=
  match d with | none => t | some k => t.move k

private theorem macUnframeDrive (M : FixedBitMultitape DenseMACUnframePhase 6) (q q' : DenseMACUnframePhase) (o o' : Bool)
    (s s' : PackedHead) (r c r' c' : WordHead)
    (d₀ d₁ d₂ : Option Dir) (w m : Option Bool)
    (H : M.transition q (fun j => ((macUnframeImg q o s r c).2 j).head) =
      some (q',macUnframeRow (fun j => ((macUnframeImg q o s r c).2 j).head) d₀ d₁ d₂ w m))
    (K : ∀ i v, let t := macUnframeTape o s r c i v
      macUnframeMove (t.write (if i=0 then t.head else
        ((if i=1 then w else m).map (fun b => wordBitCode b v)).getD t.head))
        (if i=0 then d₀ else if i=1 then d₁ else d₂) = macUnframeTape o' s' r' c' i v) :
    M.advance (macUnframeImg q o s r c)=macUnframeImg q' o' s' r' c' := by
  have E : M.transition (macUnframeImg q o s r c).1
      (fun j => ((macUnframeImg q o s r c).2 j).head) = _ := H
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,E,Option.map_some,Option.getD_some]
  refine Prod.ext rfl (frameExt fun i v => ?_)
  let h := fun j => ((macUnframeImg q o s r c).2 j).head
  have Row (i : Fin 3) (v : Bool) : macUnframeRow h d₀ d₁ d₂ w m (seedPort i v) =
      (if i=0 then h (seedPort i v) else
        ((if i=1 then w else m).map (fun b => wordBitCode b v)).getD (h (seedPort i v)),
        if i=0 then d₀ else if i=1 then d₁ else d₂) := by
    by_cases E₀ : i=0 <;> by_cases E₁ : i=1 <;> simp [macUnframeRow,seedPort,E₀,E₁]
  dsimp only [Prod.snd]
  rw [Row]
  dsimp only [h,Prod.fst,Prod.snd]
  simp only [macUnframeAt]
  fin_cases i
  · cases d₀ <;> simpa [macUnframeMove] using K 0 v
  · cases d₁ <;> simpa [macUnframeMove] using K 1 v
  · cases d₂ <;> simpa [macUnframeMove] using K 2 v

private theorem macUnframeCopy (l t : List PackedCell) (r c : List Bool) (x : PackedCell) :
    denseMACUnframe.advance (macUnframeImg .copy false ⟨l,x::t⟩ ⟨r,[]⟩ ⟨c,[]⟩) =
      macUnframeImg .copy false ⟨x::l,t⟩ ⟨macRawCells [x]++r,[]⟩ ⟨macRecordCells [x]++c,[]⟩ := by
  cases x with
  | data b =>
    apply macUnframeDrive denseMACUnframe _ _ _ _ _ _ _ _ _ _ (some .right) (some .right) none (some b) none
    · simp only [denseMACUnframe,macUnframeRead]; rfl
    · intro i v
      fin_cases i
      · change ((macPackedTape ⟨l,.data b::t⟩ v).write (macPackedTape ⟨l,.data b::t⟩ v).head).move .right = _
        rw [Tape.write_self]
        exact macPackedRight l t (.data b) v
      · exact (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedAppend) r b v
      · exact Tape.write_self _
  | sep =>
    apply macUnframeDrive denseMACUnframe _ _ _ _ _ _ _ _ _ _ (some .right) none (some .right) none (some true)
    · simp only [denseMACUnframe,macUnframeRead]; rfl
    · intro i v
      fin_cases i
      · change ((macPackedTape ⟨l,.sep::t⟩ v).write (macPackedTape ⟨l,.sep::t⟩ v).head).move .right = _
        rw [Tape.write_self]
        exact macPackedRight l t .sep v
      · exact Tape.write_self _
      · exact (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedAppend) c true v

private theorem macUnframeCopies (t l : List PackedCell) (r c : List Bool) :
    denseMACUnframe.run t.length (macUnframeImg .copy false ⟨l,t⟩ ⟨r,[]⟩ ⟨c,[]⟩) =
      macUnframeImg .copy false ⟨t.reverse++l,[]⟩
        ⟨(macRawCells t).reverse++r,[]⟩ ⟨(macRecordCells t).reverse++c,[]⟩ := by
  induction t generalizing l r c with
  | nil => rfl
  | cons x t ih =>
    simp only [List.length_cons,FixedBitMultitape.run,macUnframeCopy,List.reverse_cons,List.append_assoc,
      List.singleton_append]
    specialize ih (x::l) (macRawCells [x]++r) (macRecordCells [x]++c)
    cases x <;> simpa [macRawCells,macRecordCells,List.reverse_cons,List.append_assoc] using ih

private theorem macUnframeTurn (l : List PackedCell) (r c : List Bool) :
    denseMACUnframe.advance (macUnframeImg .copy false ⟨l,[]⟩ ⟨r,[]⟩ ⟨c,[]⟩) =
      macUnframeImg .back true ⟨l,[]⟩ ⟨r,[]⟩ ⟨c,[]⟩ := by
  apply macUnframeDrive denseMACUnframe _ _ _ _ _ _ _ _ _ _ (some .left) (some .left) (some .left) none none
  · simp only [denseMACUnframe,macUnframeRead]; rfl
  · intro i v
    fin_cases i
    · let u := macPackedTape ⟨l,[]⟩ v
      change (u.write u.head).move .left = u.move .left
      rw [Tape.write_self]
    · let u := seedPlace ⟨r,[]⟩ v
      change (u.write u.head).move .left = u.move .left
      rw [Tape.write_self]
    · let u := seedPlace ⟨c,[]⟩ v
      change (u.write u.head).move .left = u.move .left
      rw [Tape.write_self]

private theorem macUnframeBack (x : PackedCell) (l t : List PackedCell) (r c rs cs : List Bool) :
    denseMACUnframe.advance (macUnframeImg .back true ⟨x::l,t⟩
      ⟨macRawCells [x]++r,rs⟩ ⟨macRecordCells [x]++c,cs⟩) =
      macUnframeImg .back true ⟨l,x::t⟩
        ⟨r,macRawCells [x]++rs⟩ ⟨c,macRecordCells [x]++cs⟩ := by
  cases x with
  | data b =>
    apply macUnframeDrive denseMACUnframe _ _ _ _ _ _ _ _ _ _ (some .left) (some .left) none none none
    · have R := macUnframeOcc .back ⟨PackedCell.data b::l,t⟩ ⟨b::r,rs⟩ ⟨c,cs⟩ false
      change ((macUnframeImg .back true ⟨PackedCell.data b::l,t⟩ ⟨b::r,rs⟩ ⟨c,cs⟩).2
        (seedPort 1 false)).head = true at R
      simp only [denseMACUnframe,macRawCells,macRecordCells,List.filterMap_cons,List.filterMap_nil,
        List.singleton_append,List.nil_append,macUnframeRead,R]; rfl
    · intro i v
      fin_cases i
      · let u := (macPackedTape ⟨.data b::l,t⟩ v).move .left
        change (u.write u.head).move .left = _
        rw [Tape.write_self]
        exact congrArg (fun z : Tape Bool => z.move .left) (macPackedLeft l t (.data b) v)
      · let u := (seedPlace ⟨b::r,rs⟩ v).move .left
        change (u.write u.head).move .left = _
        rw [Tape.write_self]
        exact congrArg (fun z : Tape Bool => z.move .left) (macSeedLeft r rs b v)
      · exact Tape.write_self _
  | sep =>
    apply macUnframeDrive denseMACUnframe _ _ _ _ _ _ _ _ _ _ (some .left) none (some .left) none none
    · have C := macUnframeOcc .back ⟨PackedCell.sep::l,t⟩ ⟨r,rs⟩ ⟨true::c,cs⟩ true
      change ((macUnframeImg .back true ⟨PackedCell.sep::l,t⟩ ⟨r,rs⟩ ⟨true::c,cs⟩).2
        (seedPort 2 false)).head = true at C
      cases R : ((macUnframeImg .back true ⟨PackedCell.sep::l,t⟩ ⟨r,rs⟩ ⟨true::c,cs⟩).2
        (seedPort 1 false)).head <;>
        simp only [denseMACUnframe,macRawCells,macRecordCells,List.filterMap_cons,List.filterMap_nil,
          List.singleton_append,List.nil_append,macUnframeRead,C,R] <;> rfl
    · intro i v
      fin_cases i
      · let u := (macPackedTape ⟨.sep::l,t⟩ v).move .left
        change (u.write u.head).move .left = _
        rw [Tape.write_self]
        exact congrArg (fun z : Tape Bool => z.move .left) (macPackedLeft l t .sep v)
      · exact Tape.write_self _
      · let u := (seedPlace ⟨true::c,cs⟩ v).move .left
        change (u.write u.head).move .left = _
        rw [Tape.write_self]
        exact congrArg (fun z : Tape Bool => z.move .left) (macSeedLeft c cs true v)

private theorem macUnframeDone (s : PackedHead) (r c : List Bool) :
    denseMACUnframe.advance (macUnframeImg .back true s ⟨[],r⟩ ⟨[],c⟩) =
      macUnframeImg .ready false s ⟨[],r⟩ ⟨[],c⟩ := by
  apply macUnframeDrive denseMACUnframe _ _ _ _ _ _ _ _ _ _ (some .right) (some .right) (some .right) none none
  · have R := macUnframeOcc .back s ⟨[],r⟩ ⟨[],c⟩ false
    have C := macUnframeOcc .back s ⟨[],r⟩ ⟨[],c⟩ true
    change ((macUnframeImg .back true s ⟨[],r⟩ ⟨[],c⟩).2 (seedPort 1 false)).head=false at R
    change ((macUnframeImg .back true s ⟨[],r⟩ ⟨[],c⟩).2 (seedPort 2 false)).head=false at C
    simp only [denseMACUnframe,R,C]; rfl
  · intro i v
    let u := if i=0 then macPackedTape s v else seedPlace (if i=1 then ⟨[],r⟩ else ⟨[],c⟩) v
    have V : (if i=0 then (some Dir.right) else if i=1 then some .right else some .right)=some .right := by split <;> simp
    rw [V]
    have Q : ∀ h : Bool, (if i=0 then h else ((if i=1 then (none : Option Bool) else none).map
      (fun b => wordBitCode b v)).getD h)=h := by intro h; split <;> simp
    dsimp only
    rw [Q]
    change ((u.move .left).write (u.move .left).head).move .right = u
    rw [Tape.write_self,Tape.move_left_right]

private theorem macUnframeBacks (l e t : List PackedCell) (r c : List Bool) :
    denseMACUnframe.run (l.length+1) (macUnframeImg .back true ⟨l++e,t⟩
        ⟨macRawCells l,r⟩ ⟨macRecordCells l,c⟩) =
      macUnframeImg .ready false ⟨e,l.reverse++t⟩
        ⟨[],(macRawCells l).reverse++r⟩ ⟨[],(macRecordCells l).reverse++c⟩ := by
  induction l generalizing t r c with
  | nil => exact macUnframeDone ⟨e,t⟩ r c
  | cons x l ih =>
    have X : macRawCells (x::l)=macRawCells [x]++macRawCells l := by cases x <;> rfl
    have Y : macRecordCells (x::l)=macRecordCells [x]++macRecordCells l := by cases x <;> rfl
    simp only [List.length_cons,FixedBitMultitape.run,List.cons_append,X,Y,macUnframeBack,List.reverse_cons,
      List.reverse_append,List.append_assoc]
    cases x <;> exact ih _ _ _

private theorem macUnframeExact (e t : List PackedCell) :
    denseMACUnframe.run (t.length+1+(t.length+1)) (macUnframeImg .copy false ⟨e,t⟩ ⟨[],[]⟩ ⟨[],[]⟩) =
      macUnframeImg .ready false ⟨e,t⟩ ⟨[],macRawCells t⟩ ⟨[],macRecordCells t⟩ := by
  have A := macUnframeCopies t e [] []
  simp only [List.append_nil] at A
  have B := macUnframeBacks t.reverse e [] [] []
  simp only [macRawCells,macRecordCells,List.filterMap_reverse,List.length_reverse,List.reverse_reverse,
    List.append_nil] at B
  rw [Nat.add_assoc,FixedBitMultitape.run_add,A,
    show 1+(t.length+1)=t.length+1+1 by omega,FixedBitMultitape.run,macUnframeTurn]
  exact B

private theorem macRawPacket (bits : List Bool) : macRawCells (packet bits)=bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    change b::macRawCells (packet bs)=b::bs
    rw [ih]

private theorem macRecordPacket (bits : List Bool) : macRecordCells (packet bits)=[true] := by
  induction bits with
  | nil => rfl
  | cons _ bs ih => exact ih

private theorem macRawPadded {p : Nat} [Fact p.Prime] (xs : List (ZMod p)) :
    macRawCells (PublicFactorInputCodec.paddedCoefficients xs) =
      xs.flatMap (fun x => canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) x.val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change macRawCells (packet (PublicFactorInputCodec.rawWord x++[false])++
      PublicFactorInputCodec.paddedCoefficients xs) = _
    have H (a b : List PackedCell) : macRawCells (a++b)=macRawCells a++macRawCells b :=
      List.filterMap_append
    rw [H,macRawPacket,PublicNonmonicPowerIngress.padded_word,ih]
    rfl

private theorem macRecordPadded {p : Nat} [Fact p.Prime] (xs : List (ZMod p)) :
    macRecordCells (PublicFactorInputCodec.paddedCoefficients xs)=List.replicate xs.length true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change macRecordCells (packet (PublicFactorInputCodec.rawWord x++[false])++
      PublicFactorInputCodec.paddedCoefficients xs) = _
    have H (a b : List PackedCell) : macRecordCells (a++b)=macRecordCells a++macRecordCells b :=
      List.filterMap_append
    rw [H,macRecordPacket,ih]
    rfl

private theorem macMountedUnframeCells {N : Nat}
    (ports : ResidentTapeLanes 6 N) (bank : Fin N → Tape Bool) (pre t : List PackedCell)
    (Source : ∀ v, bank (ports.address (seedPort 0 v)) = macPackedTape ⟨pre,t⟩ v)
    (Blank : ∀ i : Fin 3, i≠0 → ∀ v, bank (ports.address (seedPort i v))=seedPlace ⟨[],[]⟩ v) :
    let M := residentTapeMachine ports denseMACUnframe
    let out := M.run (2*(t.length+1)) (.copy,bank)
    out.1=.ready ∧ M.step out=none ∧
    (∀ v, out.2 (ports.address (seedPort 0 v))=bank (ports.address (seedPort 0 v))) ∧
    (∀ v, out.2 (ports.address (seedPort 1 v))=seedPlace ⟨[],macRawCells t⟩ v) ∧
    (∀ v, out.2 (ports.address (seedPort 2 v))=seedPlace ⟨[],macRecordCells t⟩ v) ∧
    ∀ j, ports.select j=none → out.2 j=bank j := by
  let bits := macRawCells t
  let marks := macRecordCells t
  let n := 2*(t.length+1)
  have E₀ : n=t.length+1+(t.length+1) := by
    dsimp only [n]
    omega
  have A : residentTapeView ports (DenseMACUnframePhase.copy,bank) =
      macUnframeImg .copy false ⟨pre,t⟩ ⟨[],[]⟩ ⟨[],[]⟩ := by
    refine Prod.ext rfl (frameExt fun i v => ?_)
    change bank (ports.address (seedPort i v)) = _
    rw [macUnframeAt]
    fin_cases i
    · exact Source v
    · exact Blank 1 (by decide) v
    · exact Blank 2 (by decide) v
  have B : denseMACUnframe.run n (macUnframeImg .copy false ⟨pre,t⟩ ⟨[],[]⟩ ⟨[],[]⟩) =
      macUnframeImg .ready false ⟨pre,t⟩ ⟨[],bits⟩ ⟨[],marks⟩ := by
    rw [E₀,macUnframeExact]
  intro M out
  obtain ⟨R,K⟩ := residentTapeRun ports denseMACUnframe (.copy,bank) n
  have H := R.trans ((congrArg (denseMACUnframe.run n) A).trans B)
  have Tag : out.1=.ready := congrArg Prod.fst H
  refine ⟨Tag,?_,?_,?_,?_,K⟩
  · simp only [M,FixedBitMultitape.step,residentTapeMachine,Tag,denseMACUnframe]
    rfl
  · intro v
    have U := congrFun (congrArg Prod.snd H) (seedPort 0 v)
    rw [macUnframeAt] at U
    exact U.trans (Source v).symm
  · intro v
    have U := congrFun (congrArg Prod.snd H) (seedPort 1 v)
    rw [macUnframeAt] at U
    exact U
  · intro v
    have U := congrFun (congrArg Prod.snd H) (seedPort 2 v)
    rw [macUnframeAt] at U
    exact U

/-- The existing unframer also copies a data-only occupied word. The
counter receives no marks, so the very same blank count pair can be
reused on the next word. An already occupied source prefix is retained. -/
theorem mountedDenseMACCopyRawSuffix {N : Nat}
    (ports : ResidentTapeLanes 6 N) (bank : Fin N → Tape Bool) (pre bits : List Bool)
    (Source : ∀ v, bank (ports.address (seedPort 0 v)) = seedPlace ⟨pre,bits⟩ v)
    (Blank : ∀ i : Fin 3, i≠0 → ∀ v, bank (ports.address (seedPort i v))=seedPlace ⟨[],[]⟩ v) :
    let M := residentTapeMachine ports denseMACUnframe
    let out := M.run (2*(bits.length+1)) (.copy,bank)
    out.1=.ready ∧ M.step out=none ∧
    (∀ v, out.2 (ports.address (seedPort 0 v))=bank (ports.address (seedPort 0 v))) ∧
    (∀ v, out.2 (ports.address (seedPort 1 v))=seedPlace ⟨[],bits⟩ v) ∧
    (∀ v, out.2 (ports.address (seedPort 2 v))=seedPlace ⟨[],[]⟩ v) ∧
    ∀ j, ports.select j=none → out.2 j=bank j := by
  have E (v : Bool) : macPackedTape ⟨pre.map PackedCell.data,bits.map PackedCell.data⟩ v=
      seedPlace ⟨pre,bits⟩ v := by
    rw [(mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedPlace_mk)]
    simp [macPackedTape,List.map_map,macPackedCode,Function.comp_def]
  have F (xs : List Bool) :
      macRawCells (xs.map PackedCell.data)=xs ∧ macRecordCells (xs.map PackedCell.data)=[] := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons b bs ih =>
        exact ⟨congrArg (List.cons b) ih.1,ih.2⟩
  simpa only [List.length_map,(F bits).1,(F bits).2] using
    (macMountedUnframeCells ports bank (pre.map PackedCell.data) (bits.map PackedCell.data)
      (fun v => (Source v).trans (E v).symm) Blank)

/-- Turn the actual aligned packed suffix into a physical raw coefficient
stream and its physical unary count. The original source, including its
earlier packed prefix, is restored at the same suffix head. The copied
records retain their full mounted width, so no trimmed-bit proof or
separately supplied coefficient count is needed. -/
theorem mountedDenseMACUnframe {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 6 N) (bank : Fin N → Tape Bool) (pre : List PackedCell)
    (xs : List (ZMod p))
    (Source : ∀ v, bank (ports.address (seedPort 0 v)) =
      macPackedTape ⟨pre,PublicFactorInputCodec.paddedCoefficients xs⟩ v)
    (Blank : ∀ i : Fin 3, i≠0 → ∀ v, bank (ports.address (seedPort i v))=seedPlace ⟨[],[]⟩ v) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let bits := xs.flatMap (fun x => canonicalBits w x.val)
    let marks := List.replicate xs.length true
    let M := residentTapeMachine ports denseMACUnframe
    let out := M.run (2*(xs.length*(w+1)+1)) (.copy,bank)
    out.1=.ready ∧ M.step out=none ∧
    (∀ v, out.2 (ports.address (seedPort 0 v))=bank (ports.address (seedPort 0 v))) ∧
    (∀ v, out.2 (ports.address (seedPort 1 v))=seedPlace ⟨[],bits⟩ v) ∧
    (∀ v, out.2 (ports.address (seedPort 2 v))=seedPlace ⟨[],marks⟩ v) ∧
    ∀ j, ports.select j=none → out.2 j=bank j := by
  have L : (PublicFactorInputCodec.paddedCoefficients xs).length=
      xs.length*(PublicNonmonicPowerIngress.mountedWidth p+1) := by
    simpa only [PublicNonmonicPowerIngress.mountedWidth,Nat.mul_comm] using macComparePaddedLength xs
  simpa only [L,macRawPadded,macRecordPadded] using
    macMountedUnframeCells ports bank pre (PublicFactorInputCodec.paddedCoefficients xs) Source Blank

private def macWidthFanNumber (r : Nat) : Fin ((r+1)*2) ≃ Fin (r+1) × Bool :=
  (finProdFinEquiv (m:=r+1) (n:=2)).symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

def macWidthFanPort (r : Nat) (i : Fin (r+1)) (v : Bool) : Fin ((r+1)*2) :=
  (macWidthFanNumber r).symm (i,v)

private def macWidthFanRow (r : Nat) (h : Fin ((r+1)*2) → Bool) (d : Dir) (emit : Bool)
    (j : Fin ((r+1)*2)) : Bool × Option Dir :=
  let (i,v) := macWidthFanNumber r j
  (if i≠0 ∧ emit=true then wordBitCode false v else h j,some d)

/-- Copy occupation from the live modulus into any statically fixed
number of separate zero rulers. All writes happen in the same row;
adding the output-width ruler does not add another scan. -/
def denseMACWidthFanout (r : Nat) : FixedBitMultitape DenseMACUnframePhase ((r+1)*2) where
  controlFinite := inferInstance
  transition q h :=
    let cell := macPackedRead (fun v => h (macWidthFanPort r 0 v))
    let row := macWidthFanRow r h
    match q with
    | .copy => match cell with
      | some (.data _) => some (.copy,row .right true)
      | none => some (.back,row .left false)
      | some .sep => none
    | .back => match cell with
      | some (.data _) => some (.back,row .left false)
      | none => some (.ready,row .right false)
      | some .sep => none
    | .ready => none

private def macWidthFanTape {r : Nat} (o : Bool) (s : PackedHead) (c : WordHead)
    (i : Fin (r+1)) (v : Bool) : Tape Bool :=
  let t := if i=0 then macPackedTape s v else seedPlace c v
  if o then t.move .left else t

private def macWidthFanImg (r : Nat) (q : DenseMACUnframePhase) (o : Bool) (s : PackedHead) (c : WordHead) :
    FixedBitMultitape.Config DenseMACUnframePhase ((r+1)*2) :=
  (q,fun j => macWidthFanTape o s c (macWidthFanNumber r j).1 (macWidthFanNumber r j).2)

private theorem macWidthFanAt (r : Nat) (q : DenseMACUnframePhase) (o : Bool) (s : PackedHead)
    (c : WordHead) (i : Fin (r+1)) (v : Bool) :
    (macWidthFanImg r q o s c).2 (macWidthFanPort r i v)=macWidthFanTape o s c i v := by
  simp only [macWidthFanImg,macWidthFanPort,Equiv.apply_symm_apply]

private theorem macWidthFanRead (r : Nat) (q : DenseMACUnframePhase) (o : Bool) (s : PackedHead) (c : WordHead) :
    macPackedRead (fun v => ((macWidthFanImg r q o s c).2 (macWidthFanPort r 0 v)).head) =
      if o then s.past.head? else s.rest.head? := by
  simp only [macWidthFanAt,macWidthFanTape,ite_true]
  cases o
  · exact macPackedReadRight s
  · exact macPackedReadLeft s

private theorem macWidthFanDrive (r : Nat) (q q' : DenseMACUnframePhase) (o o' : Bool)
    (s s' : PackedHead) (c c' : WordHead) (d : Dir) (emit : Bool)
    (H : (denseMACWidthFanout r).transition q (fun j => ((macWidthFanImg r q o s c).2 j).head) =
      some (q',macWidthFanRow r (fun j => ((macWidthFanImg r q o s c).2 j).head) d emit))
    (K : ∀ i v, let t := macWidthFanTape (r:=r) o s c i v
      (t.write (if i≠0 ∧ emit=true then wordBitCode false v else t.head)).move d =
        macWidthFanTape (r:=r) o' s' c' i v) :
    (denseMACWidthFanout r).advance (macWidthFanImg r q o s c)=macWidthFanImg r q' o' s' c' := by
  have E : (denseMACWidthFanout r).transition (macWidthFanImg r q o s c).1
      (fun j => ((macWidthFanImg r q o s c).2 j).head)=_ := H
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,E,Option.map_some,Option.getD_some]
  exact Prod.ext rfl (funext fun j => K (macWidthFanNumber r j).1 (macWidthFanNumber r j).2)

private theorem macWidthFanCopy (r : Nat) (l t : List PackedCell) (c : List Bool) (a : Bool) :
    (denseMACWidthFanout r).advance (macWidthFanImg r .copy false ⟨l,.data a::t⟩ ⟨c,[]⟩) =
      macWidthFanImg r .copy false ⟨.data a::l,t⟩ ⟨false::c,[]⟩ := by
  apply macWidthFanDrive _ _ _ _ _ _ _ _ _ .right true
  · simp only [denseMACWidthFanout,macWidthFanRead]; rfl
  · intro j v
    by_cases h : j=0
    · simp [macWidthFanTape,h,Tape.write_self,macPackedRight]
    · simpa only [macWidthFanTape,h,ne_eq,not_false_eq_true,and_self,ite_true,ite_false,Bool.false_eq_true] using
        (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedAppend) c false v

private theorem macWidthFanCopies (r : Nat) (xs : List Bool) (l : List PackedCell) (c : List Bool) :
    (denseMACWidthFanout r).run xs.length
      (macWidthFanImg r .copy false ⟨l,xs.map PackedCell.data⟩ ⟨c,[]⟩) =
      macWidthFanImg r .copy false ⟨(xs.map PackedCell.data).reverse++l,[]⟩
        ⟨List.replicate xs.length false++c,[]⟩ := by
  induction xs generalizing l c with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons,List.map_cons,FixedBitMultitape.run,macWidthFanCopy,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.replicate_succ']
    simpa only [List.append_assoc,List.singleton_append] using ih (.data a::l) (false::c)

private theorem macWidthFanTurn (r : Nat) (l : List PackedCell) (c : List Bool) :
    (denseMACWidthFanout r).advance (macWidthFanImg r .copy false ⟨l,[]⟩ ⟨c,[]⟩) =
      macWidthFanImg r .back true ⟨l,[]⟩ ⟨c,[]⟩ := by
  apply macWidthFanDrive _ _ _ _ _ _ _ _ _ .left false
  · simp only [denseMACWidthFanout,macWidthFanRead]; rfl
  · intro j v
    simp [macWidthFanTape,Tape.write_self]

private theorem macWidthFanBack (r : Nat) (l t : List PackedCell) (c cs : List Bool) (a : Bool) :
    (denseMACWidthFanout r).advance (macWidthFanImg r .back true ⟨.data a::l,t⟩ ⟨false::c,cs⟩) =
      macWidthFanImg r .back true ⟨l,.data a::t⟩ ⟨c,false::cs⟩ := by
  apply macWidthFanDrive _ _ _ _ _ _ _ _ _ .left false
  · simp only [denseMACWidthFanout,macWidthFanRead]; rfl
  · intro j v
    by_cases h : j=0
    · simpa [macWidthFanTape,h,Tape.write_self] using
        congrArg (fun z : Tape Bool => z.move .left) (macPackedLeft l t (.data a) v)
    · simpa [macWidthFanTape,h,Tape.write_self] using
        congrArg (fun z : Tape Bool => z.move .left) (macSeedLeft c cs false v)

private theorem macWidthFanFinish (r : Nat) (x : List PackedCell) (c : List Bool) :
    (denseMACWidthFanout r).advance (macWidthFanImg r .back true ⟨[],x⟩ ⟨[],c⟩) =
      macWidthFanImg r .ready false ⟨[],x⟩ ⟨[],c⟩ := by
  apply macWidthFanDrive _ _ _ _ _ _ _ _ _ .right false
  · simp only [denseMACWidthFanout,macWidthFanRead]; rfl
  · intro j v
    simp [macWidthFanTape,Tape.write_self,Tape.move_left_right]

private theorem macWidthFanBacks (r : Nat) (xs : List Bool) (t : List PackedCell) (c : List Bool) :
    (denseMACWidthFanout r).run (xs.length+1) (macWidthFanImg r .back true ⟨xs.map PackedCell.data,t⟩
        ⟨List.replicate xs.length false,c⟩) =
      macWidthFanImg r .ready false ⟨[],(xs.map PackedCell.data).reverse++t⟩
        ⟨[],List.replicate xs.length false++c⟩ := by
  induction xs generalizing t c with
  | nil => exact macWidthFanFinish r t c
  | cons a xs ih =>
    simp only [List.length_cons,List.replicate_succ,List.map_cons]
    rw [FixedBitMultitape.run,macWidthFanBack]
    have Q : false::List.replicate xs.length false=List.replicate xs.length false++[false] :=
      List.replicate_succ'
    simpa only [List.reverse_cons,Q,List.append_assoc,List.singleton_append] using ih (.data a::t) (false::c)

private theorem macWidthFanExact (r : Nat) (bits : List Bool) :
    let z := List.replicate bits.length false
    let t : PackedHead := ⟨[],bits.map PackedCell.data⟩
    (denseMACWidthFanout r).run (bits.length+1+(bits.length+1))
      (macWidthFanImg r .copy false t ⟨[],[]⟩) = macWidthFanImg r .ready false t ⟨[],z⟩ := by
  dsimp only
  have C := macWidthFanCopies r bits [] []
  simp only [List.append_nil] at C
  have B := macWidthFanBacks r bits.reverse [] []
  simp only [List.length_reverse,List.map_reverse,List.reverse_reverse,List.append_nil] at B
  rw [Nat.add_assoc,FixedBitMultitape.run_add,C,
    show 1+(bits.length+1)=bits.length+1+1 by omega,FixedBitMultitape.run,macWidthFanTurn]
  exact B

/-- The actual modulus and every requested ruler return to their first
cell. Each ruler's length is exactly the original occupied width. -/
theorem mountedDenseMACWidthFanout {N : Nat} (r : Nat)
    (ports : ResidentTapeLanes ((r+1)*2) N) (bank : Fin N → Tape Bool) (modulus : List Bool)
    (On : ∀ v, bank (ports.address (macWidthFanPort r 0 v)) = seedPlace ⟨[],modulus⟩ v)
    (Blank : ∀ i : Fin (r+1), i≠0 → ∀ v, bank (ports.address (macWidthFanPort r i v))=seedPlace ⟨[],[]⟩ v) :
    let z := List.replicate modulus.length false
    let M := residentTapeMachine ports (denseMACWidthFanout r)
    let out := M.run (2*(modulus.length+1)) (.copy,bank)
    out.1=.ready ∧ M.step out=none ∧
    (∀ v, out.2 (ports.address (macWidthFanPort r 0 v))=bank (ports.address (macWidthFanPort r 0 v))) ∧
    (∀ i : Fin (r+1), i≠0 → ∀ v, out.2 (ports.address (macWidthFanPort r i v))=seedPlace ⟨[],z⟩ v) ∧
    ∀ j, ports.select j=none → out.2 j=bank j := by
  let t : PackedHead := ⟨[],modulus.map PackedCell.data⟩
  let z := List.replicate modulus.length false
  let n := 2*(modulus.length+1)
  have A : residentTapeView ports (DenseMACUnframePhase.copy,bank) =
      macWidthFanImg r .copy false t ⟨[],[]⟩ := by
    refine Prod.ext rfl (funext fun j => ?_)
    rw [←(macWidthFanNumber r).symm_apply_apply j]
    change bank (ports.address (macWidthFanPort r (macWidthFanNumber r j).1 (macWidthFanNumber r j).2))=
      (macWidthFanImg r .copy false t ⟨[],[]⟩).2 (macWidthFanPort r (macWidthFanNumber r j).1 (macWidthFanNumber r j).2)
    rw [macWidthFanAt]
    generalize (macWidthFanNumber r j).1=i
    by_cases h : i=0
    · subst i
      exact (On _).trans (macLeadWord modulus _).symm
    · simpa only [macWidthFanTape,h,ite_false,Bool.false_eq_true] using Blank i h (macWidthFanNumber r j).2
  have B : (denseMACWidthFanout r).run n (macWidthFanImg r .copy false t ⟨[],[]⟩) =
      macWidthFanImg r .ready false t ⟨[],z⟩ := by
    rw [show n=modulus.length+1+(modulus.length+1) by dsimp [n]; omega]
    exact macWidthFanExact r modulus
  intro _ M out
  obtain ⟨R,K⟩ := residentTapeRun ports (denseMACWidthFanout r) (.copy,bank) n
  have H := R.trans ((congrArg ((denseMACWidthFanout r).run n) A).trans B)
  have Tag : out.1=.ready := congrArg Prod.fst H
  refine ⟨Tag,?_,?_,?_,K⟩
  · simp only [M,FixedBitMultitape.step,residentTapeMachine,Tag,denseMACWidthFanout]
    rfl
  · intro v
    have U := congrFun (congrArg Prod.snd H) (macWidthFanPort r 0 v)
    rw [macWidthFanAt] at U
    exact U.trans ((macLeadWord modulus v).trans (On v).symm)
  · intro i hi v
    have U := congrFun (congrArg Prod.snd H) (macWidthFanPort r i v)
    rw [macWidthFanAt] at U
    simp only [macWidthFanTape,hi,ite_false,Bool.false_eq_true] at U
    exact U

/-- The existing two shared operand rulers are the two-output case. -/
def denseMACWidthPair : FixedBitMultitape DenseMACUnframePhase 6 :=
  denseMACWidthFanout 2

/-- Two actual packer rulers, with separate physical addresses, derived
from an already mounted modulus in two passes and two boundary rows. -/
theorem mountedDenseMACWidthPair {N : Nat}
    (ports : ResidentTapeLanes 6 N) (bank : Fin N → Tape Bool) (modulus : List Bool)
    (On : ∀ v, bank (ports.address (seedPort 0 v)) = seedPlace ⟨[],modulus⟩ v)
    (Blank : ∀ i : Fin 3, i≠0 → ∀ v, bank (ports.address (seedPort i v))=seedPlace ⟨[],[]⟩ v) :
    let z := List.replicate modulus.length false
    let M := residentTapeMachine ports denseMACWidthPair
    let out := M.run (2*(modulus.length+1)) (.copy,bank)
    out.1=.ready ∧ M.step out=none ∧
    (∀ v, out.2 (ports.address (seedPort 0 v))=bank (ports.address (seedPort 0 v))) ∧
    (∀ i : Fin 3, i≠0 → ∀ v, out.2 (ports.address (seedPort i v))=seedPlace ⟨[],z⟩ v) ∧
    ∀ j, ports.select j=none → out.2 j=bank j :=
  mountedDenseMACWidthFanout 2 ports bank modulus On Blank

private abbrev macDenseInvokeLeft :=
  mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseLeft
private abbrev macDenseInvokeRight :=
  mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseRight

private def macWidthDone : DenseMACUnframePhase → Bool
  | .ready => true
  | _ => false

def denseMACWidthInvokeFanout {Q : Type} (k r : Nat) (width : ResidentTapeLanes ((r+1)*2) (residentDenseTapeCount k))
    (M : FixedBitMultitape Q (residentDenseTapeCount k)) (enter : Q) :
    FixedBitMultitape (DenseMACUnframePhase ⊕ DenseInvokePhase Q) (residentDenseTapeCount k) :=
  let P := denseInvokeMultitape (residentDenseNumber k) (macDenseInvokeLeft k) (macDenseInvokeRight k) M enter
  macPaidThen (residentTapeMachine width (denseMACWidthFanout r)) P macWidthDone (.pack (.left .choose))

set_option maxRecDepth 10000 in
/-- Derive the shared packer rulers and any further fixed rulers from
the same live modulus, then enter the original computation on that
bank. Additional rulers, such as the output width, survive if the
operand packer parks their addresses. No second modulus scan is used. -/
theorem mountedDenseMACWidthInvokeFanout {Q : Type} (k r : Nat)
    (width : ResidentTapeLanes ((r+1)*2) (residentDenseTapeCount k))
    (wSlot pSlot : Fin (r+1)) (hw : wSlot≠0) (hp : pSlot≠0)
    (M : FixedBitMultitape Q (residentDenseTapeCount k)) (enter : Q)
    (bank : Fin (residentDenseTapeCount k) → Tape Bool) (modulus : List Bool)
    (xs ys : List (List Bool))
    (On : ∀ v, bank (width.address (macWidthFanPort r 0 v)) = seedPlace ⟨[],modulus⟩ v)
    (Blank : ∀ i : Fin (r+1), i≠0 → ∀ v, bank (width.address (macWidthFanPort r i v))=seedPlace ⟨[],[]⟩ v)
    (RulerW : ∀ v, width.address (macWidthFanPort r wSlot v)=denseLivePairAddr k 1 v)
    (RulerP : ∀ v, width.address (macWidthFanPort r pSlot v)=denseLivePairAddr k 3 v)
    (Park : ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, width.select (denseLivePairAddr k i v)=none)
    (Inputs : ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, bank (denseLivePairAddr k i v) =
      seedPlace ⟨[],denseLivePairWord xs ys [] [] i⟩ v)
    (ShapeX : ∀ bits ∈ xs, bits.length=modulus.length)
    (ShapeY : ∀ bits ∈ ys, bits.length=modulus.length) (Pos : 0<modulus.length) :
    let n := modulus.length
    let W := denseMACWidthInvokeFanout k r width M enter
    let number := residentDenseNumber k
    ∃ (j : ℕ) (out : Fin (residentDenseTapeCount k) → Tape Bool),
      j≤2*(n+1)+1+(residentDensePackingBudget n n xs.length ys.length+1) ∧
      W.run j (.inl .copy,bank)=(.inr (.compute enter),out) ∧
      (∀ v, out (number.symm (.inl (.inl 15,v)))=prepackedWordTape [] (radixPadded n xs) v) ∧
      (∀ v, out (number.symm (.inl (.inl 16,v)))=prepackedWordTape [] (radixPadded n ys) v) ∧
      (∀ i v,
        let a := number (width.address (macWidthFanPort r i v))
        spreadParked (macDenseInvokeLeft k) a → spreadParked (macDenseInvokeRight k) a →
          out (width.address (macWidthFanPort r i v)) =
            seedPlace ⟨[],if i=0 then modulus else List.replicate n false⟩ v) ∧
      ∀ a, width.select (number.symm a)=none → spreadParked (macDenseInvokeLeft k) a →
        spreadParked (macDenseInvokeRight k) a → out (number.symm a)=bank (number.symm a) := by
  let n := modulus.length
  let ticks := 2*(n+1)
  let bits := List.replicate n false
  let L := residentTapeMachine width (denseMACWidthFanout r)
  let P := denseInvokeMultitape (residentDenseNumber k) (macDenseInvokeLeft k) (macDenseInvokeRight k) M enter
  let W := denseMACWidthInvokeFanout k r width M enter
  let z := L.run ticks (.copy,bank)
  obtain ⟨tag,hStop,hModulus,hRulers,hKeep⟩ := mountedDenseMACWidthFanout r width bank modulus On Blank
  have E : macWidthDone z.1=true := by
    change z.1=.ready at tag
    rw [tag]
    rfl
  obtain ⟨j,hj,hRun⟩ := macPaidThen_first L P macWidthDone (.pack (.left .choose)) (.copy,bank) z ticks rfl hStop E
  have Ready : DenseLivePairInput k z.2 xs ys bits bits := by
    intro i v
    by_cases h₁ : i=1
    · subst i
      change z.2 (denseLivePairAddr k 1 v) = seedPlace ⟨[],bits⟩ v
      rw [←RulerW]
      exact hRulers wSlot hw v
    · by_cases h₃ : i=3
      · subst i
        change z.2 (denseLivePairAddr k 3 v) = seedPlace ⟨[],bits⟩ v
        rw [←RulerP]
        exact hRulers pSlot hp v
      · have Same : denseLivePairWord xs ys [] [] i=denseLivePairWord xs ys bits bits i := by
          fin_cases i <;> first | rfl | exact False.elim (h₁ rfl) | exact False.elim (h₃ rfl)
        exact (hKeep _ (Park i h₁ h₃ v)).trans (by rw [←Same]; exact Inputs i h₁ h₃ v)
  have Lw : bits.length=n := List.length_replicate
  obtain ⟨i,out,hi,hPack,hX,hY,_,_,hPark⟩ := mountedLiveDenseInvokeAt k M enter z.2 xs ys bits bits Ready
    (by simpa only [Lw] using ShapeX) (by simpa only [Lw] using ShapeY) (by simpa only [Lw] using Pos)
  rw [Lw] at hi hX hY
  refine ⟨j+i,out,by dsimp [ticks,n] at *; omega,?_,hX,hY,?_,?_⟩
  · have H := macPaidThen_last L P macWidthDone (.pack (.left .choose)) i (.pack (.left .choose),z.2)
    rw [hPack] at H
    exact (FixedBitMultitape.run_add W j i (.inl .copy,bank)).trans
      ((congrArg (W.run i) hRun).trans H)
  · intro i v a hL hR
    have H := hPark a hL hR
    dsimp only [a] at H
    rw [Equiv.symm_apply_apply] at H
    apply H.trans
    by_cases h : i=0
    · subst i
      exact (hModulus v).trans (On v)
    · simpa only [h,ite_false] using hRulers i h v
  · intro a h₀ h₁ h₂
    exact (hPark a h₁ h₂).trans (hKeep _ h₀)

def denseMACWidthInvoke {Q : Type} (k : Nat) (width : ResidentTapeLanes 6 (residentDenseTapeCount k))
    (M : FixedBitMultitape Q (residentDenseTapeCount k)) (enter : Q) :
    FixedBitMultitape (DenseMACUnframePhase ⊕ DenseInvokePhase Q) (residentDenseTapeCount k) :=
  denseMACWidthInvokeFanout k 2 width M enter

set_option maxRecDepth 10000 in
/-- Derive the two shared packer rulers from the actual resident modulus,
then enter the original computation controller on the same board. The
raw operands must already be mounted on their own literal pairs. Neither
the modulus nor those operands are supplied a second time on entry. -/
theorem mountedDenseMACWidthInvoke {Q : Type} (k : Nat)
    (width : ResidentTapeLanes 6 (residentDenseTapeCount k))
    (M : FixedBitMultitape Q (residentDenseTapeCount k)) (enter : Q)
    (bank : Fin (residentDenseTapeCount k) → Tape Bool) (modulus : List Bool)
    (xs ys : List (List Bool))
    (On : ∀ v, bank (width.address (seedPort 0 v)) = seedPlace ⟨[],modulus⟩ v)
    (Blank : ∀ i : Fin 3, i≠0 → ∀ v, bank (width.address (seedPort i v))=seedPlace ⟨[],[]⟩ v)
    (RulerW : ∀ v, width.address (seedPort 1 v)=denseLivePairAddr k 1 v)
    (RulerP : ∀ v, width.address (seedPort 2 v)=denseLivePairAddr k 3 v)
    (Park : ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, width.select (denseLivePairAddr k i v)=none)
    (Inputs : ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, bank (denseLivePairAddr k i v) =
      seedPlace ⟨[],denseLivePairWord xs ys [] [] i⟩ v)
    (ShapeX : ∀ bits ∈ xs, bits.length=modulus.length)
    (ShapeY : ∀ bits ∈ ys, bits.length=modulus.length) (Pos : 0<modulus.length) :
    let n := modulus.length
    let W := denseMACWidthInvoke k width M enter
    let number := residentDenseNumber k
    ∃ (j : ℕ) (out : Fin (residentDenseTapeCount k) → Tape Bool),
      j≤2*(n+1)+1+(residentDensePackingBudget n n xs.length ys.length+1) ∧
      W.run j (.inl .copy,bank)=(.inr (.compute enter),out) ∧
      (∀ v, out (number.symm (.inl (.inl 15,v)))=prepackedWordTape [] (radixPadded n xs) v) ∧
      (∀ v, out (number.symm (.inl (.inl 16,v)))=prepackedWordTape [] (radixPadded n ys) v) ∧
      ∀ a, width.select (number.symm a)=none → spreadParked (macDenseInvokeLeft k) a →
        spreadParked (macDenseInvokeRight k) a → out (number.symm a)=bank (number.symm a) := by
  obtain ⟨j,out,J,R,X,Y,_,K⟩ := mountedDenseMACWidthInvokeFanout k 2 width 1 2 (by decide) (by decide)
    M enter bank modulus xs ys On Blank RulerW RulerP Park Inputs ShapeX ShapeY Pos
  exact ⟨j,out,J,R,X,Y,K⟩

set_option maxRecDepth 10000 in
/-- In the actual resident numbering, the additional simultaneous ruler
occupies the output-width pair. The existing modulus pair survives the
same arithmetic-entry route. Neither is reconstructed at the gate. -/
theorem mountedDenseMACWidthInvokeThree {Q : Type} (k : Nat)
    (width : ResidentTapeLanes 8 (residentDenseTapeCount k))
    (M : FixedBitMultitape Q (residentDenseTapeCount k)) (enter : Q)
    (bank : Fin (residentDenseTapeCount k) → Tape Bool) (modulus : List Bool)
    (xs ys : List (List Bool))
    (On : ∀ v, bank (width.address (macWidthFanPort 3 0 v)) = seedPlace ⟨[],modulus⟩ v)
    (Blank : ∀ i : Fin 4, i≠0 → ∀ v, bank (width.address (macWidthFanPort 3 i v))=seedPlace ⟨[],[]⟩ v)
    (Modulus : ∀ v, width.address (macWidthFanPort 3 0 v)=(residentDenseNumber k).symm (.inl (.inl 7,v)))
    (RulerW : ∀ v, width.address (macWidthFanPort 3 1 v)=denseLivePairAddr k 1 v)
    (RulerP : ∀ v, width.address (macWidthFanPort 3 2 v)=denseLivePairAddr k 3 v)
    (RulerO : ∀ v, width.address (macWidthFanPort 3 3 v)=(residentDenseNumber k).symm (.inl (.inl 9,v)))
    (Park : ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, width.select (denseLivePairAddr k i v)=none)
    (Inputs : ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, bank (denseLivePairAddr k i v) =
      seedPlace ⟨[],denseLivePairWord xs ys [] [] i⟩ v)
    (ShapeX : ∀ bits ∈ xs, bits.length=modulus.length)
    (ShapeY : ∀ bits ∈ ys, bits.length=modulus.length) (Pos : 0<modulus.length) :
    let n := modulus.length
    let W := denseMACWidthInvokeFanout k 3 width M enter
    let number := residentDenseNumber k
    ∃ (j : ℕ) (out : Fin (residentDenseTapeCount k) → Tape Bool),
      j≤2*(n+1)+1+(residentDensePackingBudget n n xs.length ys.length+1) ∧
      W.run j (.inl .copy,bank)=(.inr (.compute enter),out) ∧
      (∀ v, out (number.symm (.inl (.inl 15,v)))=prepackedWordTape [] (radixPadded n xs) v) ∧
      (∀ v, out (number.symm (.inl (.inl 16,v)))=prepackedWordTape [] (radixPadded n ys) v) ∧
      (∀ v, out (number.symm (.inl (.inl 7,v)))=seedPlace ⟨[],modulus⟩ v) ∧
      (∀ v, out (number.symm (.inl (.inl 9,v)))=seedPlace ⟨[],List.replicate n false⟩ v) ∧
      ∀ a, width.select (number.symm a)=none → spreadParked (macDenseInvokeLeft k) a →
        spreadParked (macDenseInvokeRight k) a → out (number.symm a)=bank (number.symm a) := by
  obtain ⟨j,out,J,R,X,Y,V,K⟩ := mountedDenseMACWidthInvokeFanout k 3 width 1 2 (by decide)
    (by decide) M enter bank modulus xs ys On Blank RulerW RulerP Park Inputs ShapeX ShapeY Pos
  have P₁ (i : Fin 21) (h₇₉ : i=7 ∨ i=9) (v : Bool) :
      spreadParked (k:=k) (macDenseInvokeLeft k) (.inl (.inl i,v)) := by
    rcases h₇₉ with rfl|rfl <;> (intro s; fin_cases s <;> intro H <;> (have E := Sum.inl.inj H; revert E; decide))
  have P₂ (i : Fin 21) (h₇₉ : i=7 ∨ i=9) (v : Bool) :
      spreadParked (k:=k) (macDenseInvokeRight k) (.inl (.inl i,v)) := by
    rcases h₇₉ with rfl|rfl <;> (intro s; fin_cases s <;> intro H <;> (have E := Sum.inl.inj H; revert E; decide))
  refine ⟨j,out,J,R,X,Y,?_,?_,K⟩
  · intro v
    have H := V 0 v
    simp only [Modulus,Equiv.apply_symm_apply,ite_true] at H
    exact H (P₁ 7 (.inl rfl) v) (P₂ 7 (.inl rfl) v)
  · intro v
    have H := V 3 v
    simp only [RulerO,Equiv.apply_symm_apply] at H
    exact H (P₁ 9 (.inr rfl) v) (P₂ 9 (.inr rfl) v)


def denseMACDivisorInvoke {N : Nat} {Q : Type} (k : Nat)
    (core : ResidentTapeLanes (residentDenseTapeCount k) N)
    (extract : ResidentTapeLanes 6 N) (width : ResidentTapeLanes 6 (residentDenseTapeCount k))
    (M : FixedBitMultitape Q (residentDenseTapeCount k)) (enter : Q) :
    FixedBitMultitape (DenseMACUnframePhase ⊕ (DenseMACUnframePhase ⊕ DenseInvokePhase Q)) N :=
  macPaidThen (residentTapeMachine extract denseMACUnframe)
    (residentTapeMachine core (denseMACWidthInvoke k width M enter)) macWidthDone (.inl .copy)

set_option maxRecDepth 10000 in
/-- Use the actual packed divisor from outside the arithmetic core.
The raw bits and count are written directly to the core addresses; the
existing scalar is not reloaded. The core leaves the restored packed
divisor and all genuinely unselected ambient tapes alone. The count
is at its first cell at multiplication entry, before any computation. -/
theorem mountedDenseMACDivisorInvoke {p N : Nat} [Fact p.Prime] {Q : Type} (k : Nat)
    (core : ResidentTapeLanes (residentDenseTapeCount k) N)
    (extract : ResidentTapeLanes 6 N) (width : ResidentTapeLanes 6 (residentDenseTapeCount k))
    (M : FixedBitMultitape Q (residentDenseTapeCount k)) (enter : Q)
    (bank : Fin N → Tape Bool)
    (earlier : List PackedCell) (ys : List (ZMod p)) (a : ZMod p)
    (Source : ∀ v, bank (extract.address (seedPort 0 v)) =
      macPackedTape ⟨earlier,PublicFactorInputCodec.paddedCoefficients ys⟩ v)
    (SourcePark : ∀ v, core.select (extract.address (seedPort 0 v))=none)
    (RawCountBlank : ∀ i : Fin 3, i≠0 → ∀ v,
      bank (extract.address (seedPort i v))=seedPlace ⟨[],[]⟩ v)
    (Raw : ∀ v, extract.address (seedPort 1 v)=core.address (denseLivePairAddr k 0 v))
    (Count : ∀ v, extract.address (seedPort 2 v)=core.address ((residentDenseNumber k).symm (.inl (.inl 6,v))))
    (On : ∀ v, bank (core.address (width.address (seedPort 0 v))) = seedPlace
      ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ v)
    (RulerBlank : ∀ i : Fin 3, i≠0 → ∀ v,
      bank (core.address (width.address (seedPort i v)))=seedPlace ⟨[],[]⟩ v)
    (RulerW : ∀ v, width.address (seedPort 1 v)=denseLivePairAddr k 1 v)
    (RulerP : ∀ v, width.address (seedPort 2 v)=denseLivePairAddr k 3 v)
    (ParkWidth : ∀ i v, extract.select (core.address (width.address (seedPort i v)))=none)
    (WidthPark : ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, width.select (denseLivePairAddr k i v)=none)
    (CountPark : ∀ v, width.select ((residentDenseNumber k).symm (.inl (.inl 6,v)))=none)
    (InputPark : ∀ i : Fin 6, i≠0 → i≠1 → i≠3 → ∀ v, extract.select (core.address (denseLivePairAddr k i v))=none)
    (Input : ∀ i : Fin 6, i≠0 → i≠1 → i≠3 → ∀ v, bank (core.address (denseLivePairAddr k i v))=
      seedPlace ⟨[],denseLivePairWord [] [canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) a.val] [] [] i⟩ v) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let x := ys.map (fun b => canonicalBits w b.val)
    let y := [canonicalBits w a.val]
    let number := residentDenseNumber k
    let W := denseMACDivisorInvoke k core extract width M enter
    ∃ (j : ℕ) (out : Fin N → Tape Bool),
      j≤2*(ys.length*(w+1)+1)+1+(2*(w+1)+1+(residentDensePackingBudget w w ys.length 1+1)) ∧
      W.run j (.inl .copy,bank)=(.inr (.inr (.compute enter)),out) ∧
      (∀ v, out (core.address (number.symm (.inl (.inl 15,v))))=prepackedWordTape [] (radixPadded w x) v) ∧
      (∀ v, out (core.address (number.symm (.inl (.inl 16,v))))=prepackedWordTape [] (radixPadded w y) v) ∧
      (∀ v, out (core.address (number.symm (.inl (.inl 6,v))))=seedPlace ⟨[],List.replicate ys.length true⟩ v) ∧
      (∀ v, out (extract.address (seedPort 0 v))=bank (extract.address (seedPort 0 v))) ∧
      ∀ j, core.select j=none → extract.select j=none → out j=bank j := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let x := ys.map (fun b => canonicalBits w b.val)
  let y := [canonicalBits w a.val]
  let modulus := canonicalBits w p
  let n := 2*(ys.length*(w+1)+1)
  let L := residentTapeMachine extract denseMACUnframe
  let C := denseMACWidthInvoke k width M enter
  let P := residentTapeMachine core C
  let W := denseMACDivisorInvoke k core extract width M enter
  let z := L.run n (.copy,bank)
  obtain ⟨tag,hStop,hSrc,hRaw,hCount,hPark⟩ := mountedDenseMACUnframe extract bank earlier ys Source RawCountBlank
  have E : macWidthDone z.1=true := by
    change z.1=.ready at tag
    rw [tag]
    rfl
  obtain ⟨j,J,R⟩ := macPaidThen_first L P macWidthDone (.inl .copy) (.copy,bank) z n rfl hStop E
  let cb : Fin (residentDenseTapeCount k) → Tape Bool := fun i => z.2 (core.address i)
  have O (v : Bool) : cb (width.address (seedPort 0 v))=seedPlace ⟨[],modulus⟩ v :=
    (hPark _ (ParkWidth 0 v)).trans (On v)
  have B (i : Fin 3) (hi : i≠0) (v : Bool) :
      cb (width.address (seedPort i v))=seedPlace ⟨[],[]⟩ v :=
    (hPark _ (ParkWidth i v)).trans (RulerBlank i hi v)
  have F (i : Fin 6) (h₁ : i≠1) (h₃ : i≠3) (v : Bool) :
      cb (denseLivePairAddr k i v)=seedPlace ⟨[],denseLivePairWord x y [] [] i⟩ v := by
    by_cases h₀ : i=0
    · subst i
      change z.2 (core.address (denseLivePairAddr k 0 v))=_
      rw [←Raw v]
      change _ = seedPlace ⟨[],x.flatten⟩ v
      exact hRaw v
    · have hWord : denseLivePairWord x y [] [] i=denseLivePairWord [] y [] [] i := by
        fin_cases i <;> first | rfl | exact False.elim (h₀ rfl)
      rw [hWord]
      exact (hPark _ (InputPark i h₀ h₁ h₃ v)).trans (Input i h₀ h₁ h₃ v)
  have hMod : modulus.length=w := canonicalBits_length _ _
  have SA : ∀ bits ∈ x, bits.length=modulus.length := by
    intro bits hm
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hm
    rw [hMod,canonicalBits_length]
  have SB : ∀ bits ∈ y, bits.length=modulus.length := by
    intro bits hm
    have HB : bits=canonicalBits w a.val := List.mem_singleton.mp hm
    rw [HB,hMod,canonicalBits_length]
  have Pos : 0<modulus.length := by rw [hMod]; exact Nat.zero_lt_succ _
  obtain ⟨i,res,I,S,hX,hY,K⟩ := mountedDenseMACWidthInvoke k width M enter cb modulus x y O B
    RulerW RulerP WidthPark F SA SB Pos
  rw [hMod] at I hX hY
  have Xlen : x.length=ys.length := List.length_map _
  rw [Xlen] at I
  have Bound : j+i≤2*(ys.length*(w+1)+1)+1+(2*(w+1)+1+(residentDensePackingBudget w w ys.length 1+1)) := by
    change j≤2*(ys.length*(w+1)+1)+1 at J
    change i≤2*(w+1)+1+(residentDensePackingBudget w w ys.length 1+1) at I
    omega
  let out := P.run i (.inl .copy,z.2)
  obtain ⟨View,Keep⟩ := residentTapeRun core C (.inl .copy,z.2) i
  have E' : residentTapeView core out=(.inr (.compute enter),res) :=
    View.trans S
  have tag' : out.1=.inr (.compute enter) := congrArg Prod.fst E'
  have TapeAt (i : Fin (residentDenseTapeCount k)) : out.2 (core.address i)=res i :=
    congrFun (congrArg Prod.snd E') i
  refine ⟨j+i,out.2,Bound,?_,?_,?_,?_,?_,?_⟩
  · have H := macPaidThen_last L P macWidthDone (.inl .copy) i (.inl .copy,z.2)
    change (macPaidThen L P macWidthDone (.inl .copy)).run i (.inr (.inl .copy),z.2) =
      (.inr out.1,out.2) at H
    rw [tag'] at H
    exact (FixedBitMultitape.run_add W j i (.inl .copy,bank)).trans
      ((congrArg (W.run i) R).trans H)
  · intro v
    exact (TapeAt _).trans (hX v)
  · intro v
    exact (TapeAt _).trans (hY v)
  · intro v
    have A : spreadParked (k:=k) (macDenseInvokeLeft k) (.inl (.inl 6,v)) := by
      intro q
      fin_cases q <;> intro H <;> (have E := Sum.inl.inj H; revert E; decide)
    have C : spreadParked (k:=k) (macDenseInvokeRight k) (.inl (.inl 6,v)) := by
      intro q
      fin_cases q <;> intro H <;> (have E := Sum.inl.inj H; revert E; decide)
    have Rc := hCount v
    rw [Count v] at Rc
    exact (TapeAt _).trans ((K _ (CountPark v) A C).trans Rc)
  · intro v
    exact (Keep _ (SourcePark v)).trans (hSrc v)
  · intro i c e
    exact (Keep i c).trans (hPark i e)

inductive DenseMACDoubleWidthPhase where
  | copy | second | back | secondBack | ready
  deriving DecidableEq, Fintype

/-- Write two occupied zero cells for each occupied modulus cell. This
forms the actual radix-width ruler for two width-w factors, without
an independent width word. The reverse pass pays for the same two
destination cells per source cell and restores both heads. -/
def denseMACDoubleWidth : FixedBitMultitape DenseMACDoubleWidthPhase 4 where
  controlFinite := inferInstance
  transition q h :=
    let cell := macCompareRead h false
    let row := macLeadRow h
    let R := some Dir.right
    let L := some Dir.left
    match q with
    | .copy => match cell with
      | some (.data _) => some (.second,row (fun b => if b then R else none) (some false))
      | none => some (.back,row (fun _ => L) none)
      | some .sep => none
    | .second => some (.copy,row (fun _ => R) (some false))
    | .back => match cell with
      | some (.data _) => some (.secondBack,row (fun b => if b then L else none) none)
      | none => some (.ready,row (fun _ => R) none)
      | some .sep => none
    | .secondBack => some (.back,row (fun _ => L) none)
    | .ready => none

private theorem macDoubleDrive (p q : DenseMACDoubleWidthPhase) (o z : Bool)
    (x y x' y' : PackedHead) (d : Bool → Option Dir) (w : Option Bool)
    (H : denseMACDoubleWidth.transition p (fun j => ((macCompareImage p o x y).2 j).head) =
      some (q,macLeadRow (fun j => ((macCompareImage p o x y).2 j).head) d w))
    (K : ∀ side lane, let t := macCompareTape o x y side lane
      frameMoveTape (t.write (macLeadCell w side lane t.head)) (d side) = macCompareTape z x' y' side lane) :
    denseMACDoubleWidth.advance (macCompareImage p o x y)=macCompareImage q z x' y' := by
  have E : denseMACDoubleWidth.transition (macCompareImage p o x y).1
      (fun j => ((macCompareImage p o x y).2 j).head) = _ := H
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,E,Option.map_some,Option.getD_some]
  exact Prod.ext rfl (funext fun j => K (macCompareLane j).1 (macCompareLane j).2)

private theorem macDoubleCopy (l t r : List PackedCell) (b : Bool) :
    denseMACDoubleWidth.run 2 (macCompareImage .copy false ⟨l,.data b::t⟩ ⟨r,[]⟩) =
      macCompareImage .copy false ⟨.data b::l,t⟩ ⟨.data false::.data false::r,[]⟩ := by
  have A : denseMACDoubleWidth.advance (macCompareImage .copy false ⟨l,.data b::t⟩ ⟨r,[]⟩) =
      macCompareImage .second false ⟨l,.data b::t⟩ ⟨.data false::r,[]⟩ := by
    apply macDoubleDrive _ _ _ _ _ _ _ _ (fun b => if b then some .right else none) (some false)
    · simp only [denseMACDoubleWidth,macCompareReads]; rfl
    · intro s v
      cases s
      · exact Tape.write_self _
      · exact macPackedAppend r (.data false) v
  have B : denseMACDoubleWidth.advance (macCompareImage .second false ⟨l,.data b::t⟩ ⟨.data false::r,[]⟩) =
      macCompareImage .copy false ⟨.data b::l,t⟩ ⟨.data false::.data false::r,[]⟩ := by
    apply macDoubleDrive _ _ _ _ _ _ _ _ (fun _ => some .right) (some false)
    · rfl
    · intro s v
      cases s
      · let u := macPackedTape ⟨l,.data b::t⟩ v
        change (u.write u.head).move .right = _
        rw [Tape.write_self]
        exact macPackedRight l t (.data b) v
      · exact macPackedAppend (.data false::r) (.data false) v
  rw [FixedBitMultitape.run,A,FixedBitMultitape.run,B]
  rfl

private theorem macDoubleTurn (l r : List PackedCell) :
    denseMACDoubleWidth.advance (macCompareImage .copy false ⟨l,[]⟩ ⟨r,[]⟩) =
      macCompareImage .back true ⟨l,[]⟩ ⟨r,[]⟩ := by
  apply macDoubleDrive _ _ _ _ _ _ _ _ (fun _ => some .left) none
  · simp only [denseMACDoubleWidth,macCompareReads]; rfl
  · intro s v
    cases s
    · let u := macPackedTape ⟨l,[]⟩ v
      change (u.write u.head).move .left = u.move .left
      rw [Tape.write_self]
    · let u := macPackedTape ⟨r,[]⟩ v
      change (u.write u.head).move .left = u.move .left
      rw [Tape.write_self]

private theorem macDoubleBack (l t r s : List PackedCell) (b : Bool) :
    denseMACDoubleWidth.run 2 (macCompareImage .back true ⟨.data b::l,t⟩ ⟨.data false::.data false::r,s⟩) =
      macCompareImage .back true ⟨l,.data b::t⟩ ⟨r,.data false::.data false::s⟩ := by
  have A : denseMACDoubleWidth.advance
      (macCompareImage .back true ⟨.data b::l,t⟩ ⟨.data false::.data false::r,s⟩) =
      macCompareImage .secondBack true ⟨.data b::l,t⟩ ⟨.data false::r,.data false::s⟩ := by
    apply macDoubleDrive _ _ _ _ _ _ _ _ (fun b => if b then some .left else none) none
    · simp only [denseMACDoubleWidth,macCompareReads]; rfl
    · intro j v
      cases j
      · exact Tape.write_self _
      · let u := (macPackedTape ⟨.data false::.data false::r,s⟩ v).move .left
        change (u.write u.head).move .left = _
        rw [Tape.write_self]
        exact congrArg (fun z : Tape Bool => z.move .left) (macPackedLeft (.data false::r) s (.data false) v)
  have B : denseMACDoubleWidth.advance
      (macCompareImage .secondBack true ⟨.data b::l,t⟩ ⟨.data false::r,.data false::s⟩) =
      macCompareImage .back true ⟨l,.data b::t⟩ ⟨r,.data false::.data false::s⟩ := by
    apply macDoubleDrive _ _ _ _ _ _ _ _ (fun _ => some .left) none
    · rfl
    · intro j v
      cases j
      · let u := (macPackedTape ⟨.data b::l,t⟩ v).move .left
        change (u.write u.head).move .left = _
        rw [Tape.write_self]
        exact congrArg (fun z : Tape Bool => z.move .left) (macPackedLeft l t (.data b) v)
      · let u := (macPackedTape ⟨.data false::r,.data false::s⟩ v).move .left
        change (u.write u.head).move .left = _
        rw [Tape.write_self]
        exact congrArg (fun z : Tape Bool => z.move .left) (macPackedLeft r (.data false::s) (.data false) v)
  rw [FixedBitMultitape.run,A,FixedBitMultitape.run,B]
  rfl

private theorem macDoubleFinish (x y : List PackedCell) :
    denseMACDoubleWidth.advance (macCompareImage .back true ⟨[],x⟩ ⟨[],y⟩) =
      macCompareImage .ready false ⟨[],x⟩ ⟨[],y⟩ := by
  apply macDoubleDrive _ _ _ _ _ _ _ _ (fun _ => some .right) none
  · simp only [denseMACDoubleWidth,macCompareReads]; rfl
  · intro j v
    cases j
    · let u := macPackedTape ⟨[],x⟩ v
      change ((u.move .left).write (u.move .left).head).move .right = u
      rw [Tape.write_self,Tape.move_left_right]
    · let u := macPackedTape ⟨[],y⟩ v
      change ((u.move .left).write (u.move .left).head).move .right = u
      rw [Tape.write_self,Tape.move_left_right]

private def macDoubleZeros (n : Nat) : List PackedCell :=
  List.replicate (2*n) (.data false)

private theorem macDoubleZeros_cons (n : Nat) :
    macDoubleZeros (n+1)=.data false::.data false::macDoubleZeros n := by
  unfold macDoubleZeros
  rw [show 2*(n+1)=(2*n+1)+1 by omega]
  rfl

private theorem macDoubleZeros_snoc (n : Nat) :
    macDoubleZeros (n+1)=macDoubleZeros n++[.data false,.data false] := by
  unfold macDoubleZeros
  rw [show 2*(n+1)=(2*n+1)+1 by omega,List.replicate_succ',List.replicate_succ',List.append_assoc]
  rfl

private theorem macDoubleCopies (xs : List Bool) (l r : List PackedCell) :
    denseMACDoubleWidth.run (2*xs.length)
      (macCompareImage .copy false ⟨l,xs.map PackedCell.data⟩ ⟨r,[]⟩) =
      macCompareImage .copy false ⟨(xs.map PackedCell.data).reverse++l,[]⟩ ⟨macDoubleZeros xs.length++r,[]⟩ := by
  induction xs generalizing l r with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show 2*(xs.length+1)=2+2*xs.length by omega,FixedBitMultitape.run_add,macDoubleCopy,macDoubleZeros_snoc]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih (.data a::l) (.data false::.data false::r)

private theorem macDoubleBacks (xs : List Bool) (l r : List PackedCell) :
    denseMACDoubleWidth.run (2*xs.length+1)
      (macCompareImage .back true ⟨xs.map PackedCell.data,l⟩ ⟨macDoubleZeros xs.length,r⟩) =
      macCompareImage .ready false ⟨[],(xs.map PackedCell.data).reverse++l⟩ ⟨[],macDoubleZeros xs.length++r⟩ := by
  induction xs generalizing l r with
  | nil => exact macDoubleFinish l r
  | cons a xs ih =>
    simp only [List.length_cons,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [show 2*(xs.length+1)+1=2+(2*xs.length+1) by omega,FixedBitMultitape.run_add,macDoubleZeros_cons,macDoubleBack]
    rw [←macDoubleZeros_cons,macDoubleZeros_snoc]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih (.data a::l) (.data false::.data false::r)

private theorem macDoubleExact (xs : List Bool) :
    let l := 2*xs.length
    let t : PackedHead := ⟨[],xs.map PackedCell.data⟩
    denseMACDoubleWidth.run (l+1+(l+1)) (macCompareImage .copy false t ⟨[],[]⟩) =
      macCompareImage .ready false t ⟨[],macDoubleZeros xs.length⟩ := by
  dsimp only
  have C := macDoubleCopies xs [] []
  simp only [List.append_nil] at C
  have B := macDoubleBacks xs.reverse [] []
  simp only [List.length_reverse,List.map_reverse,List.reverse_reverse,List.append_nil] at B
  rw [Nat.add_assoc,FixedBitMultitape.run_add,C,
    show 1+(2*xs.length+1)=2*xs.length+1+1 by omega,FixedBitMultitape.run,macDoubleTurn]
  exact B

/-- Read the existing word as a ruler on the live board. The actual
fresh destination has exactly twice as many occupied positions; no
numeral supplied by the host is used by the controller. -/
theorem mountedDenseMACDoubleWidth {N : Nat}
    (ports : ResidentTapeLanes 4 N) (bank : Fin N → Tape Bool) (modulus : List Bool)
    (Src : ∀ v, bank (ports.address (macComparePort false v))=seedPlace ⟨[],modulus⟩ v)
    (Blank : ∀ v, bank (ports.address (macComparePort true v))=seedPlace ⟨[],[]⟩ v) :
    let M := residentTapeMachine ports denseMACDoubleWidth
    let out := M.run (4*modulus.length+2) (.copy,bank)
    out.1=.ready ∧ M.step out=none ∧
    (∀ v, out.2 (ports.address (macComparePort false v))=bank (ports.address (macComparePort false v))) ∧
    (∀ v, out.2 (ports.address (macComparePort true v))=seedPlace ⟨[],List.replicate (2*modulus.length) false⟩ v) ∧
    ∀ j, ports.select j=none → out.2 j=bank j := by
  let t : PackedHead := ⟨[],modulus.map PackedCell.data⟩
  let z : PackedHead := ⟨[],macDoubleZeros modulus.length⟩
  let n := 4*modulus.length+2
  have A : residentTapeView ports (DenseMACDoubleWidthPhase.copy,bank) =
      macCompareImage .copy false t ⟨[],[]⟩ := by
    refine Prod.ext rfl (funext fun j => ?_)
    have H (side : Bool) : bank (ports.address (macComparePort side (macCompareLane j).2)) =
        macCompareTape false t ⟨[],[]⟩ side (macCompareLane j).2 := by
      cases side
      · exact (Src _).trans (macLeadWord modulus _).symm
      · exact (Blank _).trans (macLeadWord [] _).symm
    have H' := H (macCompareLane j).1
    rw [macComparePort, Prod.eta, Equiv.symm_apply_apply] at H'
    exact H'
  have B : denseMACDoubleWidth.run n (macCompareImage .copy false t ⟨[],[]⟩) =
      macCompareImage .ready false t z := by
    rw [show n=2*modulus.length+1+(2*modulus.length+1) by dsimp [n]; omega]
    exact macDoubleExact modulus
  intro M out
  obtain ⟨R,K⟩ := residentTapeRun ports denseMACDoubleWidth (.copy,bank) n
  have H := R.trans ((congrArg (denseMACDoubleWidth.run n) A).trans B)
  have Tag : out.1=.ready := congrArg Prod.fst H
  refine ⟨Tag,?_,?_,?_,K⟩
  · simp only [M,FixedBitMultitape.step,residentTapeMachine,Tag,denseMACDoubleWidth]
    rfl
  · intro v
    have G := congrFun (congrArg Prod.snd H) (macComparePort false v)
    change out.2 (ports.address (macComparePort false v)) =
      macCompareTape false t z (macCompareLane (macComparePort false v)).1
        (macCompareLane (macComparePort false v)).2 at G
    rw [macComparePort,Equiv.apply_symm_apply] at G
    exact G.trans ((macLeadWord modulus v).trans (Src v).symm)
  · intro v
    have G := congrFun (congrArg Prod.snd H) (macComparePort true v)
    change out.2 (ports.address (macComparePort true v)) =
      macCompareTape false t z (macCompareLane (macComparePort true v)).1
        (macCompareLane (macComparePort true v)).2 at G
    rw [macComparePort,Equiv.apply_symm_apply] at G
    have Z : macDoubleZeros modulus.length=(List.replicate (2*modulus.length) false).map PackedCell.data := by
      rw [List.map_replicate]
      rfl
    exact G.trans ((congrArg (fun rs => macPackedTape ⟨[],rs⟩ v) Z).trans (macLeadWord _ _))

private abbrev macSeedAddress {n : Nat} {Lane Frame : Type}
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (l : Lane) (b : Bool) : Fin (14+n) :=
  (mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.prepResidentAddress)
    number l b
private abbrev macSeedAuxAddress :=
  mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.prepDividerAddress
private abbrev macSeedNumber :=
  mac_origin CSLibReciprocalSeedTransfer PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedNumber

private def macDoubleDone : DenseMACDoubleWidthPhase → Bool
  | .ready => true
  | _ => false

def denseMACDoubleSeed {n : Nat} {Lane Frame Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame)
    (double : ResidentTapeLanes 4 (14+n)) (dest ruler div : Lane) (N : dest≠ruler)
    (M : FixedBitMultitape Q n) (enter : Q) :=
  macPaidThen (residentTapeMachine double denseMACDoubleWidth)
    (residentFreshSeedCore number dest ruler div N M enter) macDoubleDone (.inl 0)

set_option maxRecDepth 10000 in
/-- Derive the actual double-width ruler and use it to run the existing
physical seed division, on the same board. In particular neither a
ruler nor a seed is supplied on input. The output is the real quotient
word and the original resident computation is entered, not yet run. -/
theorem mountedDenseMACDoubleSeed {n : Nat} {Lane Frame Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame)
    (double : ResidentTapeLanes 4 (14+n)) (dest ruler div : Lane) (N : dest≠ruler)
    (M : FixedBitMultitape Q n) (enter : Q)
    (modulus : List Bool) (bank : Fin (14+n) → Tape Bool)
    (Prime : 1<represented id modulus)
    (DivAddr : ∀ b, double.address (macComparePort false b)=macSeedAddress number div b)
    (RulerAddr : ∀ b, double.address (macComparePort true b)=macSeedAddress number ruler b)
    (D : ∀ b, bank (macSeedAddress number div b)=seedPlace ⟨[],modulus⟩ b)
    (NoRuler : ∀ b, bank (macSeedAddress number ruler b)=seedPlace ⟨[],[]⟩ b)
    (NoSeed : ∀ b, bank (macSeedAddress number dest b)=Tape.mk₂ [] [])
    (NoAux : ∀ a, bank (macSeedAuxAddress n a)=Tape.mk₂ [] [])
    (ParkSeed : ∀ b, double.select (macSeedAddress number dest b)=none)
    (ParkAux : ∀ a, double.select (macSeedAuxAddress n a)=none) :
    let w := modulus.length
    let p := represented id modulus
    let seed := canonicalBits (2*w) (2^(2*w)/p)
    let mid := (residentTapeMachine double denseMACDoubleWidth).run (4*w+2) (.copy,bank)
    let W := denseMACDoubleSeed number double dest ruler div N M enter
    ∃ (j : ℕ) (out : Fin (14+n) → Tape Bool),
      j≤4*w+2+1+residentFreshSeedRows (2*w) w ∧
      W.run j (.inl .copy,bank)=(.inr (.inr (.inr (.inr enter))),out) ∧
      (∀ b, out (macSeedAddress number dest b)=seedPlace ⟨[],seed⟩ b) ∧
      (∀ i : Fin n, out ((macSeedNumber n).symm (.inr i))=residentSeedImage number dest mid.2 seed i) ∧
      ReciprocalCertificate p (2*w) (represented id seed) := by
  let w := modulus.length
  let iv := 4*w+2
  let r := List.replicate (2*w) false
  let L := residentTapeMachine double denseMACDoubleWidth
  let P := residentFreshSeedCore number dest ruler div N M enter
  let W := denseMACDoubleSeed number double dest ruler div N M enter
  let z := L.run iv (.copy,bank)
  have On (b : Bool) : bank (double.address (macComparePort false b))=seedPlace ⟨[],modulus⟩ b :=
    (congrArg bank (DivAddr b)).trans (D b)
  have Blank (b : Bool) : bank (double.address (macComparePort true b))=seedPlace ⟨[],[]⟩ b :=
    (congrArg bank (RulerAddr b)).trans (NoRuler b)
  obtain ⟨tag,hStop,hDiv,hRuler,hKeep⟩ := mountedDenseMACDoubleWidth double bank modulus On Blank
  have E : macDoubleDone z.1=true := by
    change z.1=.ready at tag
    rw [tag]
    rfl
  obtain ⟨j,J,R⟩ := macPaidThen_first L P macDoubleDone (.inl 0) (.copy,bank) z iv rfl hStop E
  have Src (b : Bool) : z.2 (macSeedAddress number div b)=seedPlace ⟨[],modulus⟩ b := by
    rw [←DivAddr b]
    exact (hDiv b).trans (On b)
  have Rul (b : Bool) : z.2 (macSeedAddress number ruler b)=seedPlace ⟨[],r⟩ b := by
    rw [←RulerAddr b]
    exact hRuler b
  have Seed (b : Bool) : z.2 (macSeedAddress number dest b)=Tape.mk₂ [] [] :=
    (hKeep _ (ParkSeed b)).trans (NoSeed b)
  have Aux (a : QuotientAddr) : z.2 (macSeedAuxAddress n a)=Tape.mk₂ [] [] :=
    (hKeep _ (ParkAux a)).trans (NoAux a)
  obtain ⟨i,I,out,S,hSeed,hImage,hCert⟩ := mountedReciprocalSeedDenseEntry number dest ruler div N M enter
    r modulus z.2 Prime Rul Src Seed Aux
  have rl : r.length=2*w := List.length_replicate
  simp only [rl] at I hSeed hImage hCert
  have Bound : j+i≤4*w+2+1+residentFreshSeedRows (2*w) w := by
    change i≤residentFreshSeedRows (2*w) w at I
    change j≤4*w+2+1 at J
    omega
  refine ⟨j+i,out,Bound,?_,hSeed,hImage,hCert⟩
  have H := macPaidThen_last L P macDoubleDone (.inl 0) i (.inl 0,z.2)
  rw [S] at H
  exact (FixedBitMultitape.run_add W j i (.inl .copy,bank)).trans
    ((congrArg (W.run i) R).trans H)

private abbrev macLiveEntry :=
  mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentEntryAt
private abbrev macLiveKernel :=
  mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseMachineAt

private def macScalarReady {k : Nat} {hk : 0<k} : ResidentControl k hk → Bool
  | .inr (.inr (.correction (.ready _))) => true
  | _ => false

private theorem macScalarReadyStop {k : Nat} (hk : 0<k) (Hk : 1<k)
    (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
    (old : ToomFixedBatchState k (residentPackedTapeCount k) hk)
    (Proj : residentTapeView (residentDenseInclusion k) out=residentConfig (.reciprocal old))
    (Seen : (toomFixedBatchOutput
      ((mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentCorrectionAt) k)
      (residentPackedNumber k) old).isSome=true) :
    (macLiveKernel k hk Hk).step out=none ∧ macScalarReady out.1=true := by
  have H := residentMultitape_ready hk Hk (residentPackedNumber k)
    ((mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentPrimaryAt) k)
    ((mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentSpreadAt) k)
    ((mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentWiresAt) k) old Seen
  refine ⟨?_,?_⟩
  · exact (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      (residentDenseInclusion k)
      ((mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentMachineAt) k hk Hk)
      out (by rw [Proj]; exact H)
  · have Tag : out.1=(residentConfig (.reciprocal old)).1 := congrArg Prod.fst Proj
    rw [Tag]
    rcases old with ⟨q,t⟩
    cases q with
    | correction p => cases p <;> first | contradiction | rfl
    | _ => contradiction

open Polynomial in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- A nonempty dense row times one field coefficient on the live
packed input. The one-term bound fits the doubled radix, including
zero scalar and noncanonical high zero records. The actual ready
board remains a hypothesis; the original machine then computes the
entire physical coefficient word, without a multiplication witness. -/
theorem mountedDenseMACScalarProductReady {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (bank : Fin (residentDenseTapeCount k) → Tape Bool)
    (ys : List (ZMod p)) (hne : ys≠[]) (a : ZMod p)
    (Input :
      let w := PublicNonmonicPowerIngress.mountedWidth p
      let x := radixPadded w (ys.map fun b => canonicalBits w b.val)
      let y := radixPadded w [canonicalBits w a.val]
      let div := canonicalBits w p
      let seed := canonicalBits (2*w) (2^(2*w)/p)
      let active := macLiveEntry k hk (residentOperandFields x y seed div (2*w) ys.length w)
      residentTapeView (residentDenseInclusion k) (active.1,bank)=active) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let x := radixPadded w (ys.map fun b => canonicalBits w b.val)
    let y := radixPadded w [canonicalBits w a.val]
    let div := canonicalBits w p
    let seed := canonicalBits (2*w) (2^(2*w)/p)
    let active := macLiveEntry k hk (residentOperandFields x y seed div (2*w) ys.length w)
    let bits := packFixedBlocks w (ys.map fun b => (b*a).val)
    ∃ (j : ℕ) (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k)),
      j≤residentOperandBudgetAt k ((2*w)*ys.length) (2*w) (2*w) w (2*w) ys.length w ∧
      (macLiveKernel k hk Hk).run j (active.1,bank)=out ∧
      (macLiveKernel k hk Hk).step out=none ∧ macScalarReady out.1=true ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=prepackedWordTape [] bits v) ∧
      ∀ i, (residentDenseInclusion k).select i=none → out.2 i=bank i := by
  intro w x y div seed active bits
  let d := ys.length-1
  let f := PublicFactorOutputCodec.ofDense ys
  have hn : 0<ys.length := List.length_pos_iff.mpr hne
  have N : d+0+1=ys.length := by dsimp [d]; omega
  have hCoeff (i : Nat) : f.coeff i=ys[i]?.getD 0 := rfl
  have F : f.natDegree≤d := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
    have hi' : ys.length ≤ i := by omega
    rw [hCoeff,List.getElem?_eq_none hi',Option.getD_none]
  have Fcoeff : denseCoeffs f ys.length=ys := by
    apply List.ext_getElem
    · simp [denseCoeffs]
    · intro i _ h
      simp only [denseCoeffs,List.getElem_map,List.getElem_range,hCoeff,List.getElem?_eq_getElem h,Option.getD_some]
  have Prod : denseCoeffs (f * C a) ys.length=ys.map (fun b => b*a) := by
    apply List.ext_getElem
    · simp [denseCoeffs]
    · intro i _ h
      have h' : i<ys.length := by simpa only [List.length_map] using h
      simp only [denseCoeffs,List.getElem_map,List.getElem_range,coeff_mul_C,hCoeff,
        List.getElem?_eq_getElem h',Option.getD_some]
  have hpfit : p<2^w := by
    have H := Nat.le_pow_clog (by decide : 1<2) p
    have T := Nat.two_pow_pos (PublicFactorInputCodec.rawWidth p)
    simp only [w,PublicNonmonicPowerIngress.mountedWidth,PublicFactorInputCodec.rawWidth,Nat.pow_succ] at T ⊢
    omega
  have hwp : 0<w := Nat.zero_lt_succ _
  have HX : x=packedResidueBits (2*w) d f := by
    have H := (mac_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseCoefficientPadding) w w d f hpfit.le
    have C : residentDenseCoefficients w d f=ys.map (fun b => canonicalBits w b.val) := by
      unfold residentDenseCoefficients
      rw [show d+1=ys.length by omega,Fcoeff,List.map_map]
      rfl
    rw [C] at H
    simpa only [two_mul] using H
  have HY : y=packedResidueBits (2*w) 0 (C a) := by
    have H := (mac_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseCoefficientPadding) w w 0 (C a) hpfit.le
    have C' : residentDenseCoefficients w 0 (C a)=[canonicalBits w a.val] := by
      simp [residentDenseCoefficients,denseCoeffs]
    rw [C'] at H
    simpa only [two_mul] using H
  have Safe : (min d 0+1)*(p-1)^2<2^(2*w) := by
    rw [Nat.min_zero,Nat.zero_add,one_mul,mul_comm 2 w,pow_mul]
    exact Nat.pow_lt_pow_left (by omega) (by decide)
  have Prime : 1<p := (Fact.out : p.Prime).one_lt
  have HD : div.length=w := canonicalBits_length _ _
  have HS : seed.length=2*w := canonicalBits_length _ _
  have VD : represented id div=p := PublicFactorOutputCodec.readCanonicalBits _ _ hpfit
  have Seed : ReciprocalCertificate p (2*w) (represented id seed) :=
    (canonicalReciprocalCertificate Prime (2*w)).2
  have First : seed.length≤(2*(2*w))*(d+0+1) := by
    rw [HS,N]
    have M := Nat.mul_le_mul_left (2*(2*w)) hn
    rw [Nat.mul_one] at M
    omega
  have Trial : div.length≤(d+0+1)*(2*w) := by
    rw [HD,N]
    have M := Nat.mul_le_mul_right (2*w) hn
    rw [Nat.one_mul] at M
    omega
  have V :
      let old := macLiveEntry k hk (residentOperandFields
        (packedResidueBits (2*w) d f) (packedResidueBits (2*w) 0 (C a)) seed div (2*w) (d+0+1) w)
      residentTapeView (residentDenseInclusion k) (old.1,bank)=old := by
    rw [←HX,←HY,N]
    exact Input
  obtain ⟨j,out,old,word,J,R,Proj,Park,On,W,Output⟩ :=
    mountedLiveDenseProductAt hk Hk bank f (C a) (2*w) w d 0 seed div F (by simp) (Nat.zero_le _)
      (hpfit.le.trans (Nat.pow_le_pow_right (by decide) (by omega))) Safe (by omega)
      Prime hpfit.le First Trial VD Seed V
  rw [HS,HD,N,show (2*w)*(0+1)=2*w by omega] at J
  rw [←HX,←HY,N] at R
  change WordBitView word ⟨[],packFixedBlocks w ((denseCoeffs (f * C a) (d+0+1)).map ZMod.val)⟩ at W
  rw [N,Prod,List.map_map] at W
  have Seen : (toomFixedBatchOutput
      ((mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentCorrectionAt) k)
      (residentPackedNumber k) old).isSome=true := by rw [Output]; rfl
  obtain ⟨Stop,Admit⟩ := macScalarReadyStop hk Hk out old Proj Seen
  refine ⟨j,out,J,R,Stop,Admit,?_,Park⟩
  intro v
  rw [prepackedWordTape_eq]
  exact (On v).trans (toomStandardWordTape_eq W v)

open Polynomial in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- A nonempty dense row times one field coefficient on the live
packed input. The one-term bound fits the doubled radix, including
zero scalar and noncanonical high zero records. The actual ready
board remains a hypothesis; the original machine then computes the
entire physical coefficient word, without a multiplication witness. -/
theorem mountedDenseMACScalarProduct {k p : Nat} [Fact p.Prime] (hk : 0<k) (Hk : 1<k)
    (bank : Fin (residentDenseTapeCount k) → Tape Bool)
    (ys : List (ZMod p)) (hne : ys≠[]) (a : ZMod p)
    (Input :
      let w := PublicNonmonicPowerIngress.mountedWidth p
      let x := radixPadded w (ys.map fun b => canonicalBits w b.val)
      let y := radixPadded w [canonicalBits w a.val]
      let div := canonicalBits w p
      let seed := canonicalBits (2*w) (2^(2*w)/p)
      let active := macLiveEntry k hk (residentOperandFields x y seed div (2*w) ys.length w)
      residentTapeView (residentDenseInclusion k) (active.1,bank)=active) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let x := radixPadded w (ys.map fun b => canonicalBits w b.val)
    let y := radixPadded w [canonicalBits w a.val]
    let div := canonicalBits w p
    let seed := canonicalBits (2*w) (2^(2*w)/p)
    let active := macLiveEntry k hk (residentOperandFields x y seed div (2*w) ys.length w)
    let bits := packFixedBlocks w (ys.map fun b => (b*a).val)
    ∃ (j : ℕ) (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k)),
      j≤residentOperandBudgetAt k ((2*w)*ys.length) (2*w) (2*w) w (2*w) ys.length w ∧
      (macLiveKernel k hk Hk).run j (active.1,bank)=out ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=prepackedWordTape [] bits v) ∧
      ∀ i, (residentDenseInclusion k).select i=none → out.2 i=bank i := by
  obtain ⟨j,out,J,Run,_,_,W,Park⟩ := mountedDenseMACScalarProductReady hk Hk bank ys hne a Input
  exact ⟨j,out,J,Run,W,Park⟩

private theorem macFieldEncode (w x y p : Nat) :
    (encode w x y p).map Digit.x=canonicalBits w x ∧
    (encode w x y p).map Digit.y=canonicalBits w y ∧
    (encode w x y p).map Digit.p=canonicalBits w p := by
  induction w generalizing x y p with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ w ih =>
    obtain ⟨X,Y,P⟩ := ih (x/2) (y/2) (p/2)
    exact ⟨congrArg (List.cons _) X,congrArg (List.cons _) Y,congrArg (List.cons _) P⟩

/-- Add on the actual paired occupied streams, preserving high zero words.
The first stream may be a scalar product already returned by arithmetic.
No data is loaded or moved into a new bank. The supplied true marks are
the actual record count; this theorem does not acquire or trim them. -/
theorem mountedDenseMACFieldAdd {p N : Nat} [Fact p.Prime]
    (ports : DenseMACFoldPorts N) (bank : Fin N → Tape Bool) (w : Nat)
    (rows : List (ZMod p × ZMod p)) (xp yp xt yt op cp : List Bool) (Fit : p<2^w)
    (View : DenseMACRecordView ports bank (canonicalBits w p)
      ⟨xp,packFixedBlocks w (rows.map fun a => a.1.val)++xt⟩
      ⟨yp,packFixedBlocks w (rows.map fun a => a.2.val)++yt⟩ ⟨op,[]⟩)
    (Marks : ∀ v, bank (ports.count v)=seedPlace ⟨cp,List.replicate rows.length true⟩ v) :
    ∃ (j : Nat) (out : FixedBitMultitape.Config DenseMACFoldPhase N),
      j≤rows.length*(4*w+7)+op.length+rows.length*w+2 ∧
      (denseMACFold ports).runToHalt j (.choose,bank)=some (j,out) ∧ out.1=.rewind .ready ∧
      DenseMACRecordView ports out.2 (canonicalBits w p)
        ⟨(packFixedBlocks w (rows.map fun a => a.1.val)).reverse++xp,xt⟩
        ⟨(packFixedBlocks w (rows.map fun a => a.2.val)).reverse++yp,yt⟩
        ⟨[],op.reverse++packFixedBlocks w (rows.map fun a => (a.1+a.2).val)⟩ ∧
      (∀ v, out.2 (ports.count v)=seedPlace ⟨List.replicate rows.length true++cp,[]⟩ v) ∧
      ∀ a, ports.words.select a=none → a≠ports.count false → a≠ports.count true → out.2 a=bank a := by
  let e (a : ZMod p × ZMod p) := encode w a.1.val a.2.val p
  let rs := rows.map e
  have P : represented id (canonicalBits w p)=p :=
    PublicFactorOutputCodec.readCanonicalBits _ _ Fit
  have R (a : ZMod p × ZMod p) := encode_read w a.1.val a.2.val p
    ((ZMod.val_lt a.1).trans Fit) ((ZMod.val_lt a.2).trans Fit) Fit
  have A : DenseMACRecordsValid (canonicalBits w p) rs := by
    intro ds H
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp H
    obtain ⟨X,Y,_⟩ := R a
    exact ⟨(macFieldEncode w a.1.val a.2.val p).2.2, by rw [X,P]; exact ZMod.val_lt _,
      by rw [Y,P]; exact ZMod.val_lt _⟩
  have X : macInputRecords Digit.x rs=packFixedBlocks w (rows.map fun a => a.1.val) := by
    change (rs.flatMap fun ds => ds.map Digit.x) = _
    simp only [rs,packFixedBlocks,List.flatMap_def,List.map_map,Function.comp_def,e]
    exact congrArg List.flatten (List.map_congr_left fun a _ => (macFieldEncode w a.1.val a.2.val p).1)
  have Y : macInputRecords Digit.y rs=packFixedBlocks w (rows.map fun a => a.2.val) := by
    change (rs.flatMap fun ds => ds.map Digit.y) = _
    simp only [rs,packFixedBlocks,List.flatMap_def,List.map_map,Function.comp_def,e]
    exact congrArg List.flatten (List.map_congr_left fun a _ => (macFieldEncode w a.1.val a.2.val p).2.1)
  have Sum : rs.map (denseMACRecordValue p)=rows.map (fun a => (a.1+a.2).val) := by
    simp only [rs,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro a _
    obtain ⟨h,k,_⟩ := R a
    change (represented Digit.x (e a)+represented Digit.y (e a))%p=(a.1+a.2).val
    rw [h,k,ZMod.val_add]
  have Len : rs.length=rows.length := List.length_map _
  have B := mountedDenseMACFoldAll ports bank (canonicalBits w p) p rs xp yp xt yt op cp P
    (Fact.out : p.Prime).one_lt A (by rw [X,Y]; exact View) (by rwa [Len])
  simpa only [X,Y,Sum,Len,canonicalBits_length] using B

private def macUnframeFoldAdmit : DenseMACUnframePhase → Bool
  | .ready => true
  | _ => false

/-- Deblock the original packed addend, then use its exact count and raw
output at the same physical fold entry. The existing product is parked
during deblocking and is not copied. The packed source stays at its
original suffix head, outside the fold's writable lanes. -/
def denseMACUnframeFieldAdd {N : Nat} (unframe : ResidentTapeLanes 6 N)
    (fold : DenseMACFoldPorts N) :
    FixedBitMultitape (DenseMACUnframePhase ⊕ DenseMACFoldPhase) N :=
  macPaidThen (residentTapeMachine unframe denseMACUnframe) (denseMACFold fold)
    macUnframeFoldAdmit .choose

/-- The measured physical join uses the target's own count, not a separately
supplied ruler. The already present product and target have the same number
of coefficients, including high zero words; the sum is still untrimmed. -/
theorem mountedDenseMACUnframeFieldAdd {p N : Nat} [Fact p.Prime]
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (rows : List (ZMod p × ZMod p)) (pre : List PackedCell) (xp xt op : List Bool)
    (Source : ∀ v, bank (unframe.address (seedPort 0 v)) =
      macPackedTape ⟨pre,PublicFactorInputCodec.paddedCoefficients (rows.map Prod.snd)⟩ v)
    (Raw : ∀ v, unframe.address (seedPort 1 v)=fold.words.address (macPort 1 v))
    (Count : ∀ v, unframe.address (seedPort 2 v)=fold.count v)
    (View : DenseMACRecordView fold bank (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p)
      ⟨xp,packFixedBlocks (PublicNonmonicPowerIngress.mountedWidth p) (rows.map fun a => a.1.val)++xt⟩
      ⟨[],[]⟩ ⟨op,[]⟩)
    (BlankCount : ∀ v, bank (fold.count v)=seedPlace ⟨[],[]⟩ v)
    (ParkWords : ∀ (i : Fin 6), i≠1 → ∀ v,
      unframe.select (fold.words.address (macPort i v))=none)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config (DenseMACUnframePhase ⊕ DenseMACFoldPhase) N),
      j≤2*(rows.length*(w+1)+1)+1+(rows.length*(4*w+7)+op.length+rows.length*w+2) ∧
      (denseMACUnframeFieldAdd unframe fold).runToHalt j (.inl .copy,bank)=some (j,out) ∧
      out.1=.inr (.rewind .ready) ∧
      DenseMACRecordView fold out.2 (canonicalBits w p)
        ⟨(packFixedBlocks w (rows.map fun a => a.1.val)).reverse++xp,xt⟩
        ⟨(packFixedBlocks w (rows.map fun a => a.2.val)).reverse,[]⟩
        ⟨[],op.reverse++packFixedBlocks w (rows.map fun a => (a.1+a.2).val)⟩ ∧
      (∀ v, out.2 (unframe.address (seedPort 0 v))=bank (unframe.address (seedPort 0 v))) ∧
      (∀ v, out.2 (fold.count v)=seedPlace ⟨List.replicate rows.length true,[]⟩ v) ∧
      ∀ a, unframe.select a=none → fold.words.select a=none →
        a≠fold.count false → a≠fold.count true → out.2 a=bank a := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let x : WordHead := ⟨xp,packFixedBlocks w (rows.map fun a => a.1.val)++xt⟩
  let y : WordHead := ⟨[],packFixedBlocks w (rows.map fun a => a.2.val)⟩
  let U := residentTapeMachine unframe denseMACUnframe
  let F := denseMACFold fold
  let M := denseMACUnframeFieldAdd unframe fold
  let n := 2*(rows.length*(w+1)+1)
  let z := U.run n (.copy,bank)
  have On : ∀ (i : Fin 3), i≠0 → ∀ v, bank (unframe.address (seedPort i v))=seedPlace ⟨[],[]⟩ v := by
    intro i hi v
    fin_cases i
    · exact (hi rfl).elim
    · rw [show (⟨1,by decide⟩ : Fin 3)=1 from rfl, Raw]
      have H := congrFun View (macPort 1 v)
      rw [macBankAt] at H
      exact H
    · rw [show (⟨2,by decide⟩ : Fin 3)=2 from rfl, Count]
      exact BlankCount v
  obtain ⟨Tag,Stop,Keep,Read,Marks,Park⟩ := mountedDenseMACUnframe unframe bank pre
    (rows.map Prod.snd) Source On
  simp only [List.length_map] at Tag Stop Keep Read Marks Park
  have Ad : macUnframeFoldAdmit z.1=true := by
    change z.1=.ready at Tag
    rw [Tag]
    rfl
  obtain ⟨i,I,Run⟩ := macPaidThen_first U F macUnframeFoldAdmit .choose (.copy,bank) z n rfl Stop Ad
  have RawView : DenseMACRecordView fold z.2 (canonicalBits w p) x y ⟨op,[]⟩ := by
    apply macExt
    intro i v
    rw [macBankAt]
    by_cases H : i=1
    · subst i
      rw [← Raw v]
      have E : (rows.map Prod.snd).flatMap (fun a => canonicalBits w a.val)=y.rest := by
        simp only [y,packFixedBlocks,List.flatMap_def,List.map_map,Function.comp_def]
      change z.2 (unframe.address (seedPort 1 v))=seedPlace y v
      have R := Read v
      change z.2 (unframe.address (seedPort 1 v))=seedPlace ⟨[],(rows.map Prod.snd).flatMap (fun a => canonicalBits w a.val)⟩ v at R
      rw [E] at R
      exact R
    · rw [Park _ (ParkWords i H v)]
      have V := congrFun View (macPort i v)
      rw [macBankAt] at V
      fin_cases i <;> first | exact V | exact (H rfl).elim
  have RealCount : ∀ v, z.2 (fold.count v)=seedPlace ⟨[],List.replicate rows.length true⟩ v := by
    intro v
    rw [← Count v]
    exact Marks v
  have Fit : p<2^w := by
    change p<2^(PublicFactorInputCodec.rawWidth p+1)
    rw [Nat.pow_succ]
    have B : p≤2^PublicFactorInputCodec.rawWidth p := Nat.le_pow_clog (by decide) p
    have := Nat.two_pow_pos (PublicFactorInputCodec.rawWidth p)
    omega
  obtain ⟨j,Last,J,Done,Out,ViewOut,CountOut,Other⟩ := mountedDenseMACFieldAdd fold z.2 w rows
    xp [] xt [] op [] Fit (by simpa only [x,y,List.append_nil] using RawView) RealCount
  let out : FixedBitMultitape.Config (DenseMACUnframePhase ⊕ DenseMACFoldPhase) N := (.inr Last.1,Last.2)
  obtain ⟨Exec,_,_⟩ := F.runToHalt_spec _ _ _ _ Done
  have Both : M.run (i+j) (.inl .copy,bank)=out := by
    rw [FixedBitMultitape.run_add]
    change M.run i (.inl .copy,bank)=(.inr .choose,z.2) at Run
    rw [Run]
    exact (macPaidThen_last U F macUnframeFoldAdmit .choose j (.choose,z.2)).trans (by rw [Exec])
  have End : M.step out=none := by
    change M.step (.inr Last.1,Last.2)=none
    rw [Out]
    rfl
  obtain ⟨k,K,First⟩ := M.runToHalt_of_run (.inl .copy,bank) (i+j) (Both.symm ▸ End)
  have Exact := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M (.inl .copy,bank) _ _ k First
  rw [Both] at Exact
  refine ⟨k,out,?_,Exact,congrArg Sum.inr Out,?_,?_,?_,?_⟩
  · change k≤n+1+(rows.length*(4*w+7)+op.length+rows.length*w+2)
    omega
  · simpa only [out,List.append_nil] using ViewOut
  · intro v
    have ne (b : Bool) : unframe.address (seedPort 0 v)≠fold.count b := by
      rw [← Count b]
      intro h
      have hh := congrArg unframe.select h
      rw [unframe.selected,unframe.selected,Option.some.injEq] at hh
      have different : seedPort 0 v ≠ seedPort 2 b := by
        cases v <;> cases b <;> decide
      exact different hh
    exact (Other _ (ParkSource v) (ne false) (ne true)).trans (Keep v)
  · simpa only [out,List.append_nil] using CountOut
  · intro a A B C D
    exact (Other a B C D).trans (Park a A)

/-- For coefficient words that already have the codec's full padded width,
the ruler fence enters the separator phase without writing another bit.
All copying, separator writes, and ruler movement use the same framer. -/
def denseMACReframe : FixedBitMultitape FramingPhase 6 where
  controlFinite := frameFinite
  transition q h :=
    match q with
    | .copy =>
      if h (seedPort 1 false) then denseMACFrame.transition q h
      else some (.delimiter,frameRow h none none none)
    | _ => denseMACFrame.transition q h

private theorem reframeAdvance (s : FixedBitMultitape.Config FramingPhase 6)
    (H : ¬ (s.1=.copy ∧ (s.2 (seedPort 1 false)).head=false)) :
    denseMACReframe.advance s=denseMACFrame.advance s := by
  rcases s with ⟨q,b⟩
  cases q <;> try rfl
  have B : (b (seedPort 1 false)).head=true := by
    cases C : (b (seedPort 1 false)).head
    · exact (H ⟨rfl,C⟩).elim
    · rfl
  simp only [denseMACReframe,FixedBitMultitape.advance,FixedBitMultitape.step,B,ite_true]

private theorem reframeBoundary (x r : WordHead) (o : PackedHead) (H : r.rest=[]) :
    denseMACReframe.advance (.copy,frameBank x r false o)=(.delimiter,frameBank x r false o) := by
  have E : (frameBank x r false o (seedPort 1 false)).head=false := by
    rw [(frameHeads x r false o).2,H]
    rfl
  simp only [denseMACReframe,FixedBitMultitape.advance,FixedBitMultitape.step,E,Bool.false_eq_true,ite_false,
    Option.map_some,Option.getD_some]
  refine Prod.ext rfl (frameExt fun i v => ?_)
  change macApply (frameBank x r false o (seedPort i v))
    (frameRow (fun j => (frameBank x r false o j).head) none none none (seedPort i v))=_
  rw [frameApplied]
  fin_cases i <;> rfl

private theorem reframeCopy (xs rs ip rp : List Bool) (op : List PackedCell)
    (hlen : xs.length=rs.length) (tail : List Bool) :
    denseMACReframe.run xs.length (.copy,frameBank ⟨ip,xs++tail⟩ ⟨rp,rs⟩ false ⟨op,[]⟩)=
      (.copy,frameBank ⟨xs.reverse++ip,tail⟩ ⟨rs.reverse++rp,[]⟩ false
        ⟨(xs.map PackedCell.data).reverse++op,[]⟩) := by
  induction xs generalizing rs ip rp op with
  | nil => cases rs <;> first | rfl | simp at hlen
  | cons x xs ih =>
    cases rs with
    | nil => simp at hlen
    | cons a rs =>
      have E : denseMACReframe.advance (.copy,frameBank ⟨ip,x::(xs++tail)⟩ ⟨rp,a::rs⟩ false ⟨op,[]⟩)=
          (.copy,frameBank ⟨x::ip,xs++tail⟩ ⟨a::rp,rs⟩ false ⟨.data x::op,[]⟩) := by
        rw [reframeAdvance _ (by
          intro H
          have K := (frameHeads ⟨ip,x::(xs++tail)⟩ ⟨rp,a::rs⟩ false ⟨op,[]⟩).2
          exact Bool.noConfusion (K.symm.trans H.2))]
        exact frameRowBank (p:=.copy) (q:=.copy) ⟨ip,x::(xs++tail)⟩ ⟨rp,a::rs⟩
          ⟨x::ip,xs++tail⟩ ⟨a::rp,rs⟩ ⟨op,[]⟩ ⟨.data x::op,[]⟩
          (some .right) (some .right) (some (.data x))
          (by simp only [denseMACFrame,frameBankAt]; rfl)
          (macSeedRight ip _ x) (macSeedRight rp rs a) (macPackedAppend op (.data x))
      simp only [List.length_cons,Nat.succ_inj] at hlen
      rw [List.length_cons,FixedBitMultitape.run,List.cons_append,E,ih rs (x::ip) (a::rp) (.data x::op) hlen]
      simp only [List.reverse_cons,List.map_cons,List.append_assoc,List.singleton_append]

private theorem reframeRewind (x : WordHead) (op : List PackedCell) (rp rr : List Bool) :
    denseMACReframe.run (rp.length+1) (.rulerBack,frameBank x ⟨rp,rr⟩ true ⟨op,[]⟩)=
      (.start,frameBank x ⟨[],rp.reverse++rr⟩ false ⟨op,[]⟩) := by
  induction rp generalizing rr with
  | nil =>
    rw [List.length_nil,FixedBitMultitape.run,reframeAdvance _ (fun H => FramingPhase.noConfusion H.1)]
    have H : (frameBank x ⟨[],rr⟩ (frameBack .rulerBack) ⟨op,[]⟩ (seedPort 1 false)).head=false :=
      (frameHeads x ⟨[],rr⟩ true ⟨op,[]⟩).2
    exact frameRowBank (p:=.rulerBack) (q:=.start) x ⟨[],rr⟩ x ⟨[],rr⟩ ⟨op,[]⟩ ⟨op,[]⟩
      none (some .right) none
      (by simp only [denseMACFrame,H,Bool.false_eq_true,ite_false]) (fun _ => rfl)
      (fun v => Tape.move_left_right (seedPlace ⟨[],rr⟩ v)) (fun _ => rfl)
  | cons a rp ih =>
    have E : denseMACReframe.advance (.rulerBack,frameBank x ⟨a::rp,rr⟩ true ⟨op,[]⟩)=
        (.rulerBack,frameBank x ⟨rp,a::rr⟩ true ⟨op,[]⟩) := by
      rw [reframeAdvance _ (fun H => FramingPhase.noConfusion H.1)]
      have H : (frameBank x ⟨a::rp,rr⟩ (frameBack .rulerBack) ⟨op,[]⟩ (seedPort 1 false)).head=true :=
        (frameHeads x ⟨a::rp,rr⟩ true ⟨op,[]⟩).2
      exact frameRowBank (p:=.rulerBack) (q:=.rulerBack) x ⟨a::rp,rr⟩ x ⟨rp,a::rr⟩ ⟨op,[]⟩ ⟨op,[]⟩
        none (some .left) none
        (by simp only [denseMACFrame,H,ite_true]) (fun _ => rfl)
        (fun v => congrArg (fun t : Tape Bool => t.move .left) (macSeedLeft rp rr a v)) (fun _ => rfl)
    rw [show (a::rp).length+1=(rp.length+1)+1 from rfl,FixedBitMultitape.run,E,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem reframeOne (xs r ip tail : List Bool) (op : List PackedCell)
    (hlen : xs.length=r.length) (pos : 0<xs.length) :
    denseMACReframe.run (2*xs.length+4) (.start,frameBank ⟨ip,xs++tail⟩ ⟨[],r⟩ false ⟨op,[]⟩)=
      (.start,frameBank ⟨xs.reverse++ip,tail⟩ ⟨[],r⟩ false ⟨(packet xs).reverse++op,[]⟩) := by
  let src : WordHead := ⟨xs.reverse++ip,tail⟩
  let r' : WordHead := ⟨r.reverse,[]⟩
  let out : List PackedCell := (xs.map PackedCell.data).reverse++op
  have A : denseMACReframe.advance (.start,frameBank ⟨ip,xs++tail⟩ ⟨[],r⟩ false ⟨op,[]⟩)=
      (.copy,frameBank ⟨ip,xs++tail⟩ ⟨[],r⟩ false ⟨op,[]⟩) := by
    rw [reframeAdvance _ (fun H => FramingPhase.noConfusion H.1)]
    cases xs with
    | nil => simp at pos
    | cons x xs =>
      exact frameRowBank (p:=.start) (q:=.copy) ⟨ip,x::(xs++tail)⟩ ⟨[],r⟩
        ⟨ip,x::(xs++tail)⟩ ⟨[],r⟩ ⟨op,[]⟩ ⟨op,[]⟩ none none none
        (by simp only [denseMACFrame,frameBankAt]; rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have B : denseMACReframe.advance (.delimiter,frameBank src r' false ⟨out,[]⟩)=
      (.rulerBack,frameBank src r' true ⟨.sep::out,[]⟩) := by
    rw [reframeAdvance _ (fun H => FramingPhase.noConfusion H.1)]
    exact frameRowBank (p:=.delimiter) (q:=.rulerBack) src r' src r' ⟨out,[]⟩ ⟨.sep::out,[]⟩
      none (some .left) (some .sep) rfl (fun _ => rfl) (fun _ => rfl) (macPackedAppend out .sep)
  have C := reframeCopy xs r ip [] op hlen tail
  simp only [List.append_nil] at C
  have D := reframeRewind src (.sep::out) r.reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at D
  rw [show 2*xs.length+4=(xs.length+((r.length+1)+1+1))+1 by omega,FixedBitMultitape.run,A,
    FixedBitMultitape.run_add,C]
  change denseMACReframe.run ((r.length+1)+1+1) (.copy,frameBank src r' false ⟨out,[]⟩)=_
  rw [FixedBitMultitape.run,reframeBoundary _ _ _ rfl,FixedBitMultitape.run,B]
  exact D.trans (by simp only [src,out,packet,List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append])

private theorem reframeWords (n : Nat) (ws : List (List Bool)) (r ip : List Bool) (op : List PackedCell)
    (hlen : r.length=n) (pos : 0<n) (Each : ∀ bits ∈ ws, bits.length=n) :
    denseMACReframe.run ((2*n+4)*ws.length) (.start,frameBank ⟨ip,ws.flatten⟩ ⟨[],r⟩ false ⟨op,[]⟩)=
      (.start,frameBank ⟨ws.flatten.reverse++ip,[]⟩ ⟨[],r⟩ false ⟨(ws.flatMap packet).reverse++op,[]⟩) := by
  induction ws generalizing ip op with
  | nil => rfl
  | cons bs ws ih =>
    have H := Each bs List.mem_cons_self
    have One := reframeOne bs r ip ws.flatten op (H.trans hlen.symm) (by omega)
    rw [H] at One
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm ((2*n+4)*ws.length) (2*n+4),
      FixedBitMultitape.run_add,List.flatten_cons,One,ih _ _ (by intro a A; exact Each a (List.mem_cons_of_mem _ A))]
    simp only [List.flatMap_cons,List.reverse_append,List.append_assoc]

/-- Already-padded field records go back to the exact original packet
format. Each record is copied without inserting a second padding zero;
only the usual separator is added, then the original ruler is restored. -/
theorem mountedDenseMACReframeTail {N : Nat} (ports : ResidentTapeLanes 6 N)
    (bank : Fin N → Tape Bool) (n : Nat) (ws : List (List Bool)) (r : List Bool)
    (W : r.length=n) (Pos : 0<n) (Each : ∀ bits ∈ ws, bits.length=n)
    (On : residentTapeView ports (FramingPhase.start,bank)=
      (.start,frameBank ⟨[],ws.flatten⟩ ⟨[],r⟩ false ⟨[],[]⟩)) :
    let M := residentTapeMachine ports denseMACReframe
    let t := M.run ((2*n+4)*ws.length+1) (.start,bank)
    t.1=.outputBack ∧ M.step t=none ∧
    residentTapeView ports t=(.outputBack,frameBank ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false
      ⟨(ws.flatMap packet).reverse,[]⟩) ∧ ∀ a, ports.select a=none → t.2 a=bank a := by
  let E := denseMACReframe
  let M := residentTapeMachine ports E
  let n' := (2*n+4)*ws.length+1
  let t := M.run n' (.start,bank)
  let x : WordHead := ⟨ws.flatten.reverse,[]⟩
  let o : PackedHead := ⟨(ws.flatMap packet).reverse,[]⟩
  have End : E.advance (.start,frameBank x ⟨[],r⟩ false o)=(.outputBack,frameBank x ⟨[],r⟩ false o) := by
    change denseMACReframe.advance _=_
    rw [reframeAdvance _ (fun H => FramingPhase.noConfusion H.1)]
    exact frameRowBank (p:=.start) (q:=.outputBack) x ⟨[],r⟩ x ⟨[],r⟩ o o
      none none none (by simp only [denseMACFrame,frameBankAt,x]; rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨R,K⟩ := residentTapeRun ports E (.start,bank) n'
  have Words := reframeWords n ws r [] [] W Pos Each
  simp only [List.append_nil] at Words
  have Finish : residentTapeView ports t=(.outputBack,frameBank x ⟨[],r⟩ false o) := by
    refine R.trans ?_
    rw [On]
    change denseMACReframe.run ((2*n+4)*ws.length+1) _=_
    rw [FixedBitMultitape.run_add,Words]
    exact End
  have Tag : t.1=.outputBack := congrArg Prod.fst Finish
  refine ⟨Tag,?_,Finish,K⟩
  change M.step t=none
  rw [show t=(.outputBack,t.2) from Prod.ext Tag rfl]
  rfl

/-- Reframe a pure fresh field fold output on its own physical lanes, with
no extra zero per word. The hard boundary for trimming is the right blank
of the canonical input-codec packets, not a shifted or widened encoding. -/
theorem mountedDenseMACReframeFieldTail {p N : Nat} [Fact p.Prime]
    (ports : DenseMACFoldPorts N) (bank : Fin N → Tape Bool) (x y : WordHead) (zs : List (ZMod p))
    (View : DenseMACRecordView ports bank (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p)
      x y ⟨[],packFixedBlocks (PublicNonmonicPowerIngress.mountedWidth p) (zs.map fun a => a.val)⟩) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let lanes := denseMACFrameLanes ports
    let M := residentTapeMachine lanes denseMACReframe
    let t := M.run ((2*w+4)*zs.length+1) (.start,bank)
    t.1=.outputBack ∧ M.step t=none ∧
    (∀ v, t.2 (lanes.address (seedPort 2 v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v) ∧
    (∀ v, t.2 (ports.words.address (macPort 2 v))=seedPlace ⟨[],canonicalBits w p⟩ v) ∧
    ∀ a, lanes.select a=none → t.2 a=bank a := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let r := canonicalBits w p
  let ws := zs.map fun a => canonicalBits w a.val
  let lanes := denseMACFrameLanes ports
  have B : ws.flatten=packFixedBlocks w (zs.map fun a => a.val) := by
    simp only [ws,packFixedBlocks,List.flatMap_def,List.map_map,Function.comp_def]
  have On : residentTapeView lanes (FramingPhase.start,bank)=
      (FramingPhase.start,frameBank ⟨[],ws.flatten⟩ ⟨[],r⟩ false ⟨[],[]⟩) := by
    refine Prod.ext rfl (frameExt fun i v => ?_)
    change bank (ports.words.address (frameMacAddress (seedPort i v)))=
      frameBank ⟨[],ws.flatten⟩ ⟨[],r⟩ false ⟨[],[]⟩ (seedPort i v)
    rw [frameMacAddressAt,frameBankAt]
    have V := congrFun View (macPort (frameMacRole i) v)
    rw [macBankAt] at V
    rw [B]
    fin_cases i <;> exact V
  have Each : ∀ bits ∈ ws, bits.length=w := by
    intro bits H
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp H
    exact canonicalBits_length _ _
  have Padded : ws.flatMap packet=PublicFactorInputCodec.paddedCoefficients zs := by
    simp only [ws,PublicFactorInputCodec.paddedCoefficients,framedWords,List.flatMap_def,List.map_map,Function.comp_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro a _
    rw [← PublicNonmonicPowerIngress.padded_word a]
  obtain ⟨Tag,Stop,V,Keep⟩ := mountedDenseMACReframeTail lanes bank w ws r (canonicalBits_length _ _)
    (Nat.succ_pos _) Each On
  simp only [ws,List.length_map] at Tag Stop V Keep
  let t := (residentTapeMachine lanes denseMACReframe).run ((2*w+4)*zs.length+1) (.start,bank)
  refine ⟨Tag,Stop,?_,?_,Keep⟩
  · intro v
    have H := congrFun (congrArg Prod.snd V) (seedPort 2 v)
    change t.2 (lanes.address (seedPort 2 v))=
      frameBank ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false ⟨(ws.flatMap packet).reverse,[]⟩ (seedPort 2 v) at H
    rw [frameBankAt] at H
    change _ = macPackedTape ⟨(ws.flatMap packet).reverse,[]⟩ v at H
    rwa [Padded] at H
  · intro v
    have H := congrFun (congrArg Prod.snd V) (seedPort 1 v)
    change t.2 (lanes.address (seedPort 1 v))=
      frameBank ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false ⟨(ws.flatMap packet).reverse,[]⟩ (seedPort 1 v) at H
    rw [frameBankAt] at H
    change _ = seedPlace ⟨[],r⟩ v at H
    have A : lanes.address (seedPort 1 v)=ports.words.address (macPort 2 v) := by
      change ports.words.address (frameMacAddress (seedPort 1 v))=_
      rw [frameMacAddressAt]
      rfl
    rwa [A] at H

private def macFieldFoldAdmit : DenseMACUnframePhase ⊕ DenseMACFoldPhase → Bool
  | .inr (.rewind .ready) => true
  | _ => false

/-- Only the actual field-fold finish is routed into the exact-width
framer, which uses the existing result and the same original ruler. -/
def denseMACUnframeFieldReframe {N : Nat} (unframe : ResidentTapeLanes 6 N)
    (fold : DenseMACFoldPorts N) :
    FixedBitMultitape ((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) N :=
  macPaidThen (denseMACUnframeFieldAdd unframe fold)
    (residentTapeMachine (denseMACFrameLanes fold) denseMACReframe) macFieldFoldAdmit .start

/-- On one numbered tape bank, start with an aligned packed target and an
already computed scalar-product stream, and return canonical packed sums.
The source is restored, the existing count is derived from the source,
and the result is packed exactly once. The result is not yet trimmed. -/
theorem mountedDenseMACUnframeFieldReframe {p N : Nat} [Fact p.Prime]
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (rows : List (ZMod p × ZMod p)) (pre : List PackedCell) (xp xt : List Bool)
    (Source : ∀ v, bank (unframe.address (seedPort 0 v)) =
      macPackedTape ⟨pre,PublicFactorInputCodec.paddedCoefficients (rows.map Prod.snd)⟩ v)
    (Raw : ∀ v, unframe.address (seedPort 1 v)=fold.words.address (macPort 1 v))
    (Count : ∀ v, unframe.address (seedPort 2 v)=fold.count v)
    (View : DenseMACRecordView fold bank (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p)
      ⟨xp,packFixedBlocks (PublicNonmonicPowerIngress.mountedWidth p) (rows.map fun a => a.1.val)++xt⟩
      ⟨[],[]⟩ ⟨[],[]⟩)
    (BlankCount : ∀ v, bank (fold.count v)=seedPlace ⟨[],[]⟩ v)
    (ParkWords : ∀ (i : Fin 6), i≠1 → ∀ v,
      unframe.select (fold.words.address (macPort i v))=none)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let lanes := denseMACFrameLanes fold
    let zs := rows.map fun a => a.1+a.2
    let M := denseMACUnframeFieldReframe unframe fold
    ∃ (j : Nat) (out : FixedBitMultitape.Config ((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) N),
      j≤2*(rows.length*(w+1)+1)+1+(rows.length*(4*w+7)+rows.length*w+2)+1+
        ((2*w+4)*rows.length+1) ∧
      M.runToHalt j (.inl (.inl .copy),bank)=some (j,out) ∧
      out.1=.inr .outputBack ∧
      (∀ v, out.2 (lanes.address (seedPort 2 v))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v) ∧
      (∀ v, out.2 (unframe.address (seedPort 0 v))=bank (unframe.address (seedPort 0 v))) ∧
      (∀ v, out.2 (fold.words.address (macPort 2 v))=seedPlace ⟨[],canonicalBits w p⟩ v) ∧
      ∀ a, unframe.select a=none → fold.words.select a=none →
        a≠fold.count false → a≠fold.count true → out.2 a=bank a := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let lanes := denseMACFrameLanes fold
  let zs := rows.map fun a => a.1+a.2
  let A := denseMACUnframeFieldAdd unframe fold
  let B := residentTapeMachine lanes denseMACReframe
  let M := denseMACUnframeFieldReframe unframe fold
  let n := (2*w+4)*rows.length+1
  obtain ⟨i,u,I,First,Tag,Words,SourceKeep,_,Keep⟩ := mountedDenseMACUnframeFieldAdd unframe fold bank
    rows pre xp xt [] Source Raw Count View BlankCount ParkWords ParkSource
  obtain ⟨Run,Stop,_⟩ := A.runToHalt_spec _ _ _ _ First
  have Gate : macFieldFoldAdmit u.1=true := by rw [Tag]; rfl
  obtain ⟨j,J,Joined⟩ := macPaidThen_first A B macFieldFoldAdmit .start (.inl .copy,bank) u i Run Stop Gate
  have W : DenseMACRecordView fold u.2 (canonicalBits w p)
      ⟨(packFixedBlocks w (rows.map fun a => a.1.val)).reverse++xp,xt⟩
      ⟨(packFixedBlocks w (rows.map fun a => a.2.val)).reverse,[]⟩
      ⟨[],packFixedBlocks w (zs.map fun a => a.val)⟩ := by
    simpa only [zs,List.map_map,Function.comp_def,List.reverse_nil,List.nil_append] using Words
  obtain ⟨Tag₂,Stop₂,Encoded,Ruler,Park⟩ := mountedDenseMACReframeFieldTail fold u.2 _ _ zs W
  simp only [zs,List.length_map] at Tag₂ Stop₂ Encoded Ruler Park
  let v := B.run n (.start,u.2)
  let out : FixedBitMultitape.Config ((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) N :=
    (.inr v.1,v.2)
  have End : v.1=.outputBack := Tag₂
  have All : M.run (j+n) (.inl (.inl .copy),bank)=out := by
    rw [FixedBitMultitape.run_add]
    change M.run j (.inl (.inl .copy),bank)=(.inr .start,u.2) at Joined
    rw [Joined]
    exact macPaidThen_last A B macFieldFoldAdmit .start n (.start,u.2)
  have Halt : M.step out=none := by
    change M.step (.inr v.1,v.2)=none
    rw [End]
    rfl
  obtain ⟨k,K,H⟩ := M.runToHalt_of_run (.inl (.inl .copy),bank) (j+n) (All.symm ▸ Halt)
  have Exact := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M (.inl (.inl .copy),bank) _ _ k H
  rw [All] at Exact
  refine ⟨k,out,?_,Exact,congrArg Sum.inr End,Encoded,?_,Ruler,?_⟩
  · have L : i≤2*(rows.length*(w+1)+1)+1+(rows.length*(4*w+7)+rows.length*w+2) := by
      simpa only [w,List.length_nil,Nat.add_zero] using I
    change k≤2*(rows.length*(w+1)+1)+1+(rows.length*(4*w+7)+rows.length*w+2)+1+n
    omega
  · intro l
    exact (Park _ (by change ((fold.words.select _).bind _)=none; rw [ParkSource l]; rfl)).trans (SourceKeep l)
  · intro a P F H₀ H₁
    exact (Park a (by change ((fold.words.select a).bind _)=none; rw [F]; rfl)).trans (Keep a P F H₀ H₁)

private theorem macProbeAtPair {N : Nat} (P : ResidentTapeLanes 2 N) (b : Fin N → Tape Bool) (v : Bool) :
    macLeftProbe P b (P.address (finTwoEquiv.symm v))=(b (P.address (finTwoEquiv.symm v))).move .left := by
  simp only [macLeftProbe,P.selected,Option.isSome_some,ite_true]

/-- Three original control readbacks around an accepting trim probe, tied
to the length of the unchanged positive kept word. -/
def DenseMACPositiveTrimVisit {Q : Type} {N : Nat}
    (lift : PublicHigherDerivativeTrim.Phase → Q)
    (M : FixedBitMultitape Q N) (s : FixedBitMultitape.Config Q N) (length : Nat) : Prop :=
  ∃ e : Nat, (M.run e s).1=lift (.probe true true) ∧
    (M.run (e+1) s).1=lift .rewind ∧
    (M.run (e+2) s).1=lift (if length=1 then .done else .rewind)

/-- From an actual observed reframe halt with a nonzero top coefficient
and trailing zeros, probe left once and run the existing measured tail
trimmer on exactly those packets. The produced prefix is canonical. -/
private theorem mountedDenseMACTrimReframedKeepWithVisit {p N : Nat} [Fact p.Prime] {Q : Type}
    (A : FixedBitMultitape Q N) (P : ResidentTapeLanes 2 N) (admit : Q → Bool)
    (s u : FixedBitMultitape.Config Q N) (i : Nat)
    (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (d : Nat)
    (H : A.runToHalt i s=some (i,u)) (D : admit u.1=true)
    (On : ∀ v, u.2 (P.address (finTwoEquiv.symm v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients ((pre++[a])++List.replicate d 0)).reverse,[]⟩ v) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config (Q ⊕ PublicHigherDerivativeTrim.Phase) N),
      j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*pre.length) d ∧
      (macPaidTrim A P admit).runToHalt j (.inl s.1,s.2)=some (j,out) ∧
      out.1=.inr .done ∧
      (∀ v, out.2 (P.address (finTwoEquiv.symm v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (pre++[a])⟩ v) ∧
      (∀ j, P.select j=none → out.2 j=u.2 j) ∧
      DenseMACPositiveTrimVisit Sum.inr (macPaidTrim A P admit) (.inl s.1,s.2) (pre++[a]).length := by
  let n := PublicFactorInputCodec.rawWidth p
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let early := pre.map PublicFactorInputCodec.rawWord
  let bits := PublicFactorInputCodec.rawWord a
  let b := macLeftProbe P u.2
  let budget := PublicRemainderDecision.tailCost w ((w+1)*pre.length) d
  let v := (residentTapeMachine P denseMACTail).run budget (.tail,b)
  have Top : bits.length=n := canonicalBits_length _ _
  have Each : ∀ x ∈ early, x.length=n := by
    intro x X
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp X
    exact canonicalBits_length _ _
  have Zeros : PublicFactorInputCodec.paddedCoefficients (List.replicate d (0 : ZMod p))=
      PublicHigherDerivativeTrim.zeroSuffix (n+1) d :=
    (mac_origin FactorizationAlgebra.PublicHigherDerivativeTrim
      PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim.padded_zeros) d
  have App := (mac_origin FactorizationAlgebra.PublicHigherDerivativeTrim
    PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim.padded_append) (pre++[a]) (List.replicate d 0)
  have Sbs : PublicFactorInputCodec.paddedCoefficients (pre++[a])=framedWords early++packet (bits++[false]) := by
    change framedWords ((pre++[a]).map _)=_
    simp only [early,bits,List.map_append,List.map_cons,List.map_nil,framedWords,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have Nonzero : bits.any id=true := by
    have B := (mac_origin FactorizationAlgebra.PublicHigherDerivativeTrim
      PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim.a_bits_nz) a ha
    change (canonicalBits w a.val).any id=true at B
    rw [← PublicNonmonicPowerIngress.padded_word a] at B
    simpa only [List.any_append,List.any_cons,List.any_nil,id,
      Bool.false_or,Bool.or_false] using B
  have In (l : Bool) : b (P.address (finTwoEquiv.symm l))=(macPackedTape
      ⟨((framedWords early++packet (bits++[false]))++PublicHigherDerivativeTrim.zeroSuffix (n+1) d).reverse,[]⟩ l).move .left := by
    change macLeftProbe P u.2 _=_
    rw [macProbeAtPair,On,App,Zeros,Sbs]
  obtain ⟨Probe,_,Rewind,One,Tag,Out,Keep⟩ :=
    mountedDenseMACTailKeepWithRewindCut P b n d early bits Each Top Nonzero In
  simp only [early,List.length_map] at Tag Out Keep
  have T : v.1=.done := Tag
  have Stop : (residentTapeMachine P denseMACTail).step v=none := by
    rw [show v=(.done,v.2) from Prod.ext T rfl]
    rfl
  obtain ⟨j,J,Run,e,_,TailAt⟩ := macPaidTrim_joinWithGate A P admit s u i budget H D Stop
  refine ⟨j,(.inr v.1,v.2),J,Run,congrArg Sum.inr T,?_,?_,?_⟩
  · intro l
    have K := Out l
    change v.2 (P.address (finTwoEquiv.symm l))=
      macPackedTape ⟨[],framedWords early++packet (bits++[false])⟩ l at K
    rwa [← Sbs] at K
  · intro j J
    have K := Keep j J
    change v.2 j=macLeftProbe P u.2 j at K
    simpa only [macLeftProbe,J,Option.isSome_none,Bool.false_eq_true,ite_false] using K
  · let c := d*PublicHigherDerivativeTrim.zeroCost (n+1)+(1+(n+1))
    let F := residentTapeMachine P denseMACTail
    let inlet : FixedBitMultitape.Config PublicHigherDerivativeTrim.Phase N := (.tail,b)
    have L := (mac_origin PrimeFieldFactorization.RawCoefficientFraming
      PrimeFieldTapeLedger.ReducedAddTape.framedLength) n early Each
    have LL : (framedWords early).reverse.length=(n+2)*pre.length := by
      simpa only [early,List.length_map,List.length_reverse] using L
    have Single : (framedWords early).reverse=[] ↔ (pre++[a]).length=1 := by
      rw [←List.length_eq_zero_iff,LL,Nat.mul_eq_zero,List.length_append,List.length_singleton]
      omega
    have At0 : (F.run c inlet).1=.probe true true := Probe
    have At1 : (F.run (c+1) inlet).1=.rewind := congrArg Prod.fst Rewind
    have At2 : (F.run (c+2) inlet).1=(if (pre++[a]).length=1 then .done else .rewind) := by
      have R : F.run (c+2) inlet=F.advance (F.run (c+1) inlet) :=
        FixedBitMultitape.run_add F (c+1) 1 inlet
      rw [R]
      by_cases h : (pre++[a]).length=1
      · rw [ite_eq_left h]
        exact One.trans (ite_eq_left (Single.mpr h))
      · rw [ite_eq_right h]
        exact One.trans (ite_eq_right (fun H => h (Single.mp H)))
    refine ⟨e+c,?_,?_,?_⟩
    · exact (congrArg Prod.fst (TailAt c)).trans (congrArg Sum.inr At0)
    · rw [Nat.add_assoc]
      exact (congrArg Prod.fst (TailAt (c+1))).trans (congrArg Sum.inr At1)
    · rw [Nat.add_assoc]
      exact (congrArg Prod.fst (TailAt (c+2))).trans (congrArg Sum.inr At2)

/-- Existing canonical positive trim, without the intermediate positive visit. -/
theorem mountedDenseMACTrimReframedKeep {p N : Nat} [Fact p.Prime] {Q : Type}
    (A : FixedBitMultitape Q N) (P : ResidentTapeLanes 2 N) (admit : Q → Bool)
    (s u : FixedBitMultitape.Config Q N) (i : Nat)
    (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (d : Nat)
    (H : A.runToHalt i s=some (i,u)) (D : admit u.1=true)
    (On : ∀ v, u.2 (P.address (finTwoEquiv.symm v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients ((pre++[a])++List.replicate d 0)).reverse,[]⟩ v) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config (Q ⊕ PublicHigherDerivativeTrim.Phase) N),
      j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*pre.length) d ∧
      (macPaidTrim A P admit).runToHalt j (.inl s.1,s.2)=some (j,out) ∧
      out.1=.inr .done ∧
      (∀ v, out.2 (P.address (finTwoEquiv.symm v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (pre++[a])⟩ v) ∧
      ∀ j, P.select j=none → out.2 j=u.2 j := by
  intro w
  obtain ⟨j,out,J,Run,End,Read,Hold,_⟩ :=
    mountedDenseMACTrimReframedKeepWithVisit A P admit s u i pre a ha d H D On
  exact ⟨j,out,J,Run,End,Read,Hold⟩

/-- The companion branch really halts with the original blank encoding
when every framed coefficient is zero. It does not emit a zero record. -/
theorem mountedDenseMACTrimReframedZero {p N : Nat} [Fact p.Prime] {Q : Type}
    (A : FixedBitMultitape Q N) (P : ResidentTapeLanes 2 N) (admit : Q → Bool)
    (s u : FixedBitMultitape.Config Q N) (i d : Nat)
    (H : A.runToHalt i s=some (i,u)) (D : admit u.1=true)
    (On : ∀ v, u.2 (P.address (finTwoEquiv.symm v))=macPackedTape
      ⟨(PublicFactorInputCodec.paddedCoefficients (List.replicate d (0 : ZMod p))).reverse,[]⟩ v) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config (Q ⊕ PublicHigherDerivativeTrim.Phase) N),
      j ≤ i+1+d*PublicHigherDerivativeTrim.zeroCost w ∧
      (macPaidTrim A P admit).runToHalt j (.inl s.1,s.2)=some (j,out) ∧
      out.1=.inr .tail ∧
      (∀ v, out.2 (P.address (finTwoEquiv.symm v))=macPackedTape ⟨[],[]⟩ v) ∧
      ∀ j, P.select j=none → out.2 j=u.2 j := by
  let n := PublicFactorInputCodec.rawWidth p
  let b := macLeftProbe P u.2
  let budget := d*PublicHigherDerivativeTrim.zeroCost (n+1)
  let v := (residentTapeMachine P denseMACTail).run budget (.tail,b)
  have Zeros : PublicFactorInputCodec.paddedCoefficients (List.replicate d (0 : ZMod p))=
      PublicHigherDerivativeTrim.zeroSuffix (n+1) d :=
    (mac_origin FactorizationAlgebra.PublicHigherDerivativeTrim
      PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrim.padded_zeros) d
  have In (l : Bool) : b (P.address (finTwoEquiv.symm l))=(macPackedTape
      ⟨(PublicHigherDerivativeTrim.zeroSuffix (n+1) d).reverse,[]⟩ l).move .left := by
    change macLeftProbe P u.2 _=_
    rw [macProbeAtPair,On,Zeros]
  obtain ⟨Tag,Stop,Out,Keep⟩ := mountedDenseMACTailZero P b n d In
  obtain ⟨j,J,Run⟩ := macPaidTrim_join A P admit s u i budget H D Stop
  refine ⟨j,(.inr v.1,v.2),J,Run,congrArg Sum.inr Tag,?_,?_⟩
  · exact Out
  · intro j J
    have K := Keep j J
    change v.2 j=macLeftProbe P u.2 j at K
    simpa only [macLeftProbe,J,Option.isSome_none,Bool.false_eq_true,ite_false] using K

private theorem macTrimShape {p : Nat} (xs : List (ZMod p)) :
    (∃ d, xs=List.replicate d 0) ∨
    ∃ (before : List (ZMod p)) (a : ZMod p) (d : Nat), a≠0 ∧ xs=(before++[a])++List.replicate d 0 := by
  induction xs using List.reverseRecOn with
  | nil => exact .inl ⟨0,rfl⟩
  | append_singleton ys a ih =>
    by_cases H : a=0
    · subst a
      rcases ih with ⟨d,rfl⟩ | ⟨before,a,d,Ne,rfl⟩
      · exact .inl ⟨d+1,by rw [List.replicate_succ']⟩
      · exact .inr ⟨before,a,d+1,Ne,by rw [List.replicate_succ',List.append_assoc]⟩
    · exact .inr ⟨ys,a,0,H,by simp⟩

/-- The measured physical trimmer needs only the actual packed pair
at its observed right blank, not a phase-specific lane bundle. It
discovers the high zero suffix. A blank is the physical zero; other
outputs have the canonical nonempty codec. -/
private theorem mountedDenseMACTrimCanonicalNonzeroWithVisit {p N : Nat} [Fact p.Prime] {Q : Type}
    (A : FixedBitMultitape Q N) (P : ResidentTapeLanes 2 N) (admit : Q → Bool)
    (s u : FixedBitMultitape.Config Q N) (i : Nat) (zs : List (ZMod p))
    (H : A.runToHalt i s=some (i,u)) (D : admit u.1=true)
    (On : ∀ v, u.2 (P.address (finTwoEquiv.symm v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config (Q ⊕ PublicHigherDerivativeTrim.Phase) N)
      (kept : List (ZMod p)),
      j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*zs.length) zs.length ∧
      (macPaidTrim A P admit).runToHalt j (.inl s.1,s.2)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ PublicFactorOutputCodec.ofDense kept≠0 ∧
          out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense zs ∧
      (∀ v, out.2 (P.address (finTwoEquiv.symm v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ a, P.select a=none → out.2 a=u.2 a) ∧
      (out.1=.inr .done →
        DenseMACPositiveTrimVisit Sum.inr (macPaidTrim A P admit) (.inl s.1,s.2) kept.length) := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let m := zs.length
  let budget := PublicRemainderDecision.tailCost w ((w+1)*m) m
  rcases macTrimShape zs with ⟨d,E⟩ | ⟨before,a,d,Ne,E⟩
  · have L : d=m := by simp only [m,E,List.length_replicate]
    obtain ⟨j,out,J,Run,End,Exact,TrimPark⟩ := mountedDenseMACTrimReframedZero A P admit
      s u i d H D (by simpa only [E] using On)
    have G : PublicFactorOutputCodec.ofDense ([] : List (ZMod p))=PublicFactorOutputCodec.ofDense zs := by
      rw [E]
      exact (PublicHigherDerivativeTrim.trailing_zeros ([] : List (ZMod p)) d).symm
    refine ⟨j,out,[],?_,Run,.inl ⟨rfl,End⟩,G,Exact,TrimPark,?_⟩
    · change j ≤ i+1+budget
      rw [L] at J
      have U : m*PublicHigherDerivativeTrim.zeroCost w≤budget := Nat.le_add_right _ _
      change j ≤ i+1+m*PublicHigherDerivativeTrim.zeroCost w at J
      omega
    · intro Bad
      rw [End] at Bad
      cases Bad
  · obtain ⟨j,out,J,Run,End,Exact,TrimPark,Visit⟩ :=
      mountedDenseMACTrimReframedKeepWithVisit A P admit
        s u i before a Ne d H D (by simpa only [E] using On)
    have G : PublicFactorOutputCodec.ofDense (before++[a])=PublicFactorOutputCodec.ofDense zs := by
      rw [E,PublicHigherDerivativeTrim.trailing_zeros]
    have NZ : PublicFactorOutputCodec.ofDense (before++[a])≠0 := by
      intro Eq
      have C := congrArg (fun f : Polynomial (ZMod p) => f.coeff before.length) Eq
      change ((before++[a])[before.length]?).getD 0=0 at C
      exact Ne (by simpa [List.getElem?_append_right le_rfl] using C)
    refine ⟨j,out,before++[a],?_,Run,.inr ⟨PublicHigherDerivativeTrim.canonical_kept before a Ne,NZ,End⟩,
      G,Exact,TrimPark,fun _ => Visit⟩
    change j ≤ i+1+budget
    have L : before.length+1+d=m := by simp only [m,E,List.length_append,List.length_replicate,List.length_singleton]
    have Ch : d≤m := by omega
    have Bh : before.length≤m := by omega
    have D' := Nat.mul_le_mul_right (PublicHigherDerivativeTrim.zeroCost w) Ch
    have P' := Nat.mul_le_mul_left (w+1) Bh
    have U : PublicRemainderDecision.tailCost w ((w+1)*before.length) d≤budget := by
      unfold budget PublicRemainderDecision.tailCost
      omega
    change j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*before.length) d at J
    omega

/-- Existing canonical trim result, without the intermediate positive visit. -/
theorem mountedDenseMACTrimCanonicalNonzero {p N : Nat} [Fact p.Prime] {Q : Type}
    (A : FixedBitMultitape Q N) (P : ResidentTapeLanes 2 N) (admit : Q → Bool)
    (s u : FixedBitMultitape.Config Q N) (i : Nat) (zs : List (ZMod p))
    (H : A.runToHalt i s=some (i,u)) (D : admit u.1=true)
    (On : ∀ v, u.2 (P.address (finTwoEquiv.symm v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config (Q ⊕ PublicHigherDerivativeTrim.Phase) N)
      (kept : List (ZMod p)),
      j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*zs.length) zs.length ∧
      (macPaidTrim A P admit).runToHalt j (.inl s.1,s.2)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ PublicFactorOutputCodec.ofDense kept≠0 ∧
          out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense zs ∧
      (∀ v, out.2 (P.address (finTwoEquiv.symm v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      ∀ a, P.select a=none → out.2 a=u.2 a := by
  intro w
  obtain ⟨j,out,kept,J,Run,Shape,Value,Read,Park,_⟩ :=
    mountedDenseMACTrimCanonicalNonzeroWithVisit A P admit s u i zs H D On
  exact ⟨j,out,kept,J,Run,Shape,Value,Read,Park⟩

/-- The measured physical trimmer needs only the actual packed pair
at its observed right blank, not a phase-specific lane bundle. It
discovers the high zero suffix. A blank is the physical zero; other
outputs have the canonical nonempty codec. -/
theorem mountedDenseMACTrimCanonical {p N : Nat} [Fact p.Prime] {Q : Type}
    (A : FixedBitMultitape Q N) (P : ResidentTapeLanes 2 N) (admit : Q → Bool)
    (s u : FixedBitMultitape.Config Q N) (i : Nat) (zs : List (ZMod p))
    (H : A.runToHalt i s=some (i,u)) (D : admit u.1=true)
    (On : ∀ v, u.2 (P.address (finTwoEquiv.symm v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config (Q ⊕ PublicHigherDerivativeTrim.Phase) N)
      (kept : List (ZMod p)),
      j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*zs.length) zs.length ∧
      (macPaidTrim A P admit).runToHalt j (.inl s.1,s.2)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense zs ∧
      (∀ v, out.2 (P.address (finTwoEquiv.symm v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      ∀ a, P.select a=none → out.2 a=u.2 a := by
  obtain ⟨j,out,kept,Cost,Run,Shape,Value,Read,Frame⟩ :=
    mountedDenseMACTrimCanonicalNonzero A P admit s u i zs H D On
  exact ⟨j,out,kept,Cost,Run,
    Shape.elim Or.inl (fun ⟨Canonical,_,Done⟩ => Or.inr ⟨Canonical,Done⟩),
    Value,Read,Frame⟩

private def macReframedAdmit : (DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase → Bool
  | .inr .outputBack => true
  | _ => false

/-- After the measured decode, addition, and reframing passes, a single
left probe on the physical output pair starts the existing tail trimmer.
The original target is outside the result pair throughout. -/
def denseMACUnframeFieldTrim {N : Nat} (unframe : ResidentTapeLanes 6 N)
    (fold : DenseMACFoldPorts N) :=
  macPaidTrim (denseMACUnframeFieldReframe unframe fold)
    (denseMACTailLanes (denseMACFrameLanes fold)) macReframedAdmit

/-- The measured run discovers the zero suffix itself. The case split in
the proof does not supply a length, highest coefficient, or zero test to
the machine. The blank result denotes zero; every nonblank result has the
canonical padded codec and denotes the same polynomial as the field sums. -/
theorem mountedDenseMACUnframeFieldTrim {p N : Nat} [Fact p.Prime]
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (rows : List (ZMod p × ZMod p)) (pre : List PackedCell) (xp xt : List Bool)
    (Source : ∀ v, bank (unframe.address (seedPort 0 v)) =
      macPackedTape ⟨pre,PublicFactorInputCodec.paddedCoefficients (rows.map Prod.snd)⟩ v)
    (Raw : ∀ v, unframe.address (seedPort 1 v)=fold.words.address (macPort 1 v))
    (Count : ∀ v, unframe.address (seedPort 2 v)=fold.count v)
    (View : DenseMACRecordView fold bank (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p)
      ⟨xp,packFixedBlocks (PublicNonmonicPowerIngress.mountedWidth p) (rows.map fun a => a.1.val)++xt⟩
      ⟨[],[]⟩ ⟨[],[]⟩)
    (BlankCount : ∀ v, bank (fold.count v)=seedPlace ⟨[],[]⟩ v)
    (ParkWords : ∀ (i : Fin 6), i≠1 → ∀ v,
      unframe.select (fold.words.address (macPort i v))=none)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let lanes := denseMACFrameLanes fold
    let zs := rows.map fun a => a.1+a.2
    let M := denseMACUnframeFieldTrim unframe fold
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        (((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕ PublicHigherDerivativeTrim.Phase) N)
      (kept : List (ZMod p)),
      j≤2*(rows.length*(w+1)+1)+1+(rows.length*(4*w+7)+rows.length*w+2)+1+
        ((2*w+4)*rows.length+1)+1+
        PublicRemainderDecision.tailCost w ((w+1)*rows.length) rows.length ∧
      M.runToHalt j (.inl (.inl (.inl .copy)),bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense zs ∧
      (∀ v, out.2 (lanes.address (seedPort 2 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (unframe.address (seedPort 0 v))=bank (unframe.address (seedPort 0 v))) ∧
      ∀ a, unframe.select a=none → fold.words.select a=none →
        a≠fold.count false → a≠fold.count true → out.2 a=bank a := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let lanes := denseMACFrameLanes fold
  let P := denseMACTailLanes lanes
  let zs := rows.map fun a => a.1+a.2
  let A := denseMACUnframeFieldReframe unframe fold
  let s : FixedBitMultitape.Config ((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) N :=
    (.inl (.inl .copy),bank)
  obtain ⟨i,u,I,First,Tag,Encoded,SourceKeep,_,Keep⟩ := mountedDenseMACUnframeFieldReframe unframe fold bank
    rows pre xp xt Source Raw Count View BlankCount ParkWords ParkSource
  have Gate : macReframedAdmit u.1=true := by rw [Tag]; rfl
  have At (v : Bool) : P.address (finTwoEquiv.symm v)=lanes.address (seedPort 2 v) := by
    change lanes.address (seedPort 2 (finTwoEquiv (finTwoEquiv.symm v)))=_
    rw [Equiv.apply_symm_apply]
  have On (v : Bool) : u.2 (P.address (finTwoEquiv.symm v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v := by
    rw [At]
    exact Encoded v
  obtain ⟨j,out,kept,J,Run,Shape,Same,Read,Other⟩ := mountedDenseMACTrimCanonical A P
    macReframedAdmit s u i zs First Gate On
  have Park (a : Fin N) (F : fold.words.select a=none) : P.select a=none := by
    change ((lanes.select a).bind _) = none
    have E : lanes.select a=none := by change ((fold.words.select a).bind _)=none; rw [F]; rfl
    rw [E]
    rfl
  refine ⟨j,out,kept,?_,Run,Shape,Same,?_,?_,?_⟩
  · have L : zs.length=rows.length := List.length_map _
    change j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*zs.length) zs.length at J
    rw [L] at J
    change i ≤ 2*(rows.length*(w+1)+1)+1+(rows.length*(4*w+7)+rows.length*w+2)+1+
      ((2*w+4)*rows.length+1) at I
    dsimp only [w] at I J
    omega
  · intro v
    simpa only [At] using Read v
  · intro v
    exact (Other _ (Park _ (ParkSource v))).trans (SourceKeep v)
  · intro a X Y Z W
    exact (Other _ (Park _ Y)).trans (Keep a X Y Z W)

inductive DenseMACWritePhase where
  | probe | rewind | copy | ready | bad
  deriving DecidableEq, Fintype

private def macWriteRow (h : Fin 4 → Bool) (x y : Option Dir) (c : Option PackedCell)
    (j : Fin 4) : Bool × Option Dir :=
  let (side,v) := macCompareLane j
  if side then (h j,y) else ((c.map fun a => macPackedCode a v).getD (h j),x)

/-- Rewind only the new packed result, then copy over the old aligned
suffix. Both blank fences are checked together. The original lower
prefix is never visited by the overwrite pass. -/
def denseMACWriteBack : FixedBitMultitape DenseMACWritePhase 4 where
  controlFinite := inferInstance
  transition q h := match q with
    | .probe => some (.rewind,macWriteRow h none (some .left) none)
    | .rewind =>
      match macCompareRead h true with
      | some _ => some (.rewind,macWriteRow h none (some .left) none)
      | none => some (.copy,macWriteRow h none (some .right) none)
    | .copy =>
      match macCompareRead h false,macCompareRead h true with
      | some _,some c => some (.copy,macWriteRow h (some .right) (some .right) (some c))
      | none,none => some (.ready,macWriteRow h none none none)
      | _,_ => some (.bad,macWriteRow h none none none)
    | .ready | .bad => none

private def macWriteImage (q : DenseMACWritePhase) (o : Bool) (x y : PackedHead) :
    FixedBitMultitape.Config DenseMACWritePhase 4 :=
  (q,fun j => macCompareTape (o && (macCompareLane j).1) x y (macCompareLane j).1 (macCompareLane j).2)

private theorem macWriteAt (q : DenseMACWritePhase) (o : Bool) (x y : PackedHead)
    (s v : Bool) : (macWriteImage q o x y).2 (macComparePort s v)=macCompareTape (o && s) x y s v := by
  simp only [macWriteImage,macComparePort,Equiv.apply_symm_apply]

private theorem macWriteReads (q : DenseMACWritePhase) (o : Bool) (x y : PackedHead) (s : Bool) :
    macCompareRead (fun j => ((macWriteImage q o x y).2 j).head) s =
      if o && s then (if s then y else x).past.head? else (if s then y else x).rest.head? := by
  change macPackedRead (fun v => ((macWriteImage q o x y).2 (macComparePort s v)).head)=_
  simp only [macWriteAt]
  change macPackedRead (fun v =>
    (if o && s then (macPackedTape (if s then y else x) v).move .left
    else macPackedTape (if s then y else x) v).head)=_
  cases o <;> cases s
  · exact macPackedReadRight x
  · exact macPackedReadRight y
  · exact macPackedReadRight x
  · exact macPackedReadLeft y

private theorem macWriteDrive (q q' : DenseMACWritePhase) (o o' : Bool) (x y x' y' : PackedHead)
    (d e : Option Dir) (c : Option PackedCell)
    (H : denseMACWriteBack.transition q (fun j => ((macWriteImage q o x y).2 j).head) =
      some (q',macWriteRow (fun j => ((macWriteImage q o x y).2 j).head) d e c))
    (X : ∀ v, let t := macCompareTape false x y false v
      macApply t ((c.map fun a => macPackedCode a v).getD t.head,d)=macCompareTape false x' y' false v)
    (Y : ∀ v, let t := macCompareTape o x y true v
      macApply t (t.head,e)=macCompareTape o' x' y' true v) :
    denseMACWriteBack.advance (macWriteImage q o x y)=macWriteImage q' o' x' y' := by
  have E : denseMACWriteBack.transition (macWriteImage q o x y).1
      (fun j => ((macWriteImage q o x y).2 j).head)=_ := H
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,E,Option.map_some,Option.getD_some]
  refine Prod.ext rfl (funext fun j => ?_)
  rw [←macCompareLane.symm_apply_apply j]
  let s := (macCompareLane j).1
  let v := (macCompareLane j).2
  change macApply ((macWriteImage q o x y).2 (macComparePort s v))
      (macWriteRow (fun i => ((macWriteImage q o x y).2 i).head) d e c (macComparePort s v)) =
    (macWriteImage q' o' x' y').2 (macComparePort s v)
  simp only [macWriteRow,macComparePort,Equiv.apply_symm_apply]
  change macApply ((macWriteImage q o x y).2 (macComparePort s v))
    (if s then (((macWriteImage q o x y).2 (macComparePort s v)).head,e)
     else ((c.map fun a => macPackedCode a v).getD ((macWriteImage q o x y).2 (macComparePort s v)).head,d))=
    (macWriteImage q' o' x' y').2 (macComparePort s v)
  rw [macWriteAt,macWriteAt]
  cases s
  · simpa only [Bool.and_false,Bool.false_eq_true,ite_false] using X v
  · simpa only [Bool.and_true,ite_true] using Y v

private theorem macWriteRewind (x : PackedHead) (l r : List PackedCell) :
    denseMACWriteBack.run (l.length+1) (macWriteImage .rewind true x ⟨l,r⟩)=
      macWriteImage .copy false x ⟨[],l.reverse++r⟩ := by
  induction l generalizing r with
  | nil =>
    rw [List.length_nil,FixedBitMultitape.run]
    apply macWriteDrive _ _ _ _ _ _ _ _ none (some .right) none
    · simp only [denseMACWriteBack,macWriteReads]; rfl
    · intro v
      exact Tape.write_self _
    · intro v
      change ((macPackedTape ⟨[],r⟩ v).move .left |>.write ((macPackedTape ⟨[],r⟩ v).move .left).head).move .right=_
      rw [Tape.write_self]
      exact Tape.move_left_right _
  | cons a l ih =>
    have E : denseMACWriteBack.advance (macWriteImage .rewind true x ⟨a::l,r⟩)=
        macWriteImage .rewind true x ⟨l,a::r⟩ := by
      apply macWriteDrive _ _ _ _ _ _ _ _ none (some .left) none
      · simp only [denseMACWriteBack,macWriteReads]; rfl
      · intro v
        exact Tape.write_self _
      · intro v
        change (((macPackedTape ⟨a::l,r⟩ v).move .left).write ((macPackedTape ⟨a::l,r⟩ v).move .left).head).move .left=_
        rw [Tape.write_self]
        exact congrArg (fun t : Tape Bool => t.move .left) (macPackedLeft l r a v)
    rw [show (a::l).length+1=(l.length+1)+1 from rfl,FixedBitMultitape.run,E,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem macPackedOverwrite (l r : List PackedCell) (old fresh : PackedCell) (v : Bool) :
    ((macPackedTape ⟨l,old::r⟩ v).write (macPackedCode fresh v)).move .right =
      macPackedTape ⟨fresh::l,r⟩ v := by
  simp [macPackedTape,Tape.mk₂,Tape.mk',Tape.write,Tape.move,ListBlank.cons_mk,ListBlank.head_mk,ListBlank.tail_mk]

private theorem macWriteCopy (lp rp old fresh : List PackedCell) (L : old.length=fresh.length) :
    denseMACWriteBack.run (fresh.length+1) (macWriteImage .copy false ⟨lp,old⟩ ⟨rp,fresh⟩)=
      macWriteImage .ready false ⟨fresh.reverse++lp,[]⟩ ⟨fresh.reverse++rp,[]⟩ := by
  induction fresh generalizing old lp rp with
  | nil =>
    cases old with
    | nil =>
      rw [List.length_nil,FixedBitMultitape.run]
      apply macWriteDrive _ _ _ _ _ _ _ _ none none none
      · simp only [denseMACWriteBack,macWriteReads]; rfl
      · intro v
        exact Tape.write_self _
      · intro v
        exact Tape.write_self _
    | cons => simp at L
  | cons a fresh ih =>
    cases old with
    | nil => simp at L
    | cons b old =>
      have E : denseMACWriteBack.advance (macWriteImage .copy false ⟨lp,b::old⟩ ⟨rp,a::fresh⟩)=
          macWriteImage .copy false ⟨a::lp,old⟩ ⟨a::rp,fresh⟩ := by
        apply macWriteDrive _ _ _ _ _ _ _ _ (some .right) (some .right) (some a)
        · simp only [denseMACWriteBack,macWriteReads]; rfl
        · intro v
          exact macPackedOverwrite lp old b a v
        · intro v
          change ((macPackedTape ⟨rp,a::fresh⟩ v).write (macPackedTape ⟨rp,a::fresh⟩ v).head).move .right=_
          rw [Tape.write_self]
          exact macPackedRight rp fresh a v
      simp only [List.length_cons,Nat.succ_inj] at L
      rw [show (a::fresh).length+1=(fresh.length+1)+1 from rfl,FixedBitMultitape.run,E,ih _ _ _ L]
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

/-- From a true right blank on the new result, replace only the original
aligned equal-width suffix, keeping every lower cell, every cell of
the source, and all unrelated tapes. Both resulting heads end at a
right blank, with all physical motion charged. -/
theorem mountedDenseMACWriteBack {N : Nat} (ports : ResidentTapeLanes 4 N) (bank : Fin N → Tape Bool)
    (low old fresh : List PackedCell) (L : old.length=fresh.length)
    (Target : ∀ v, bank (ports.address (macComparePort false v))=macPackedTape ⟨low.reverse,old⟩ v)
    (New : ∀ v, bank (ports.address (macComparePort true v))=macPackedTape ⟨fresh.reverse,[]⟩ v) :
    let M := residentTapeMachine ports denseMACWriteBack
    let u := M.run (2*fresh.length+3) (.probe,bank)
    u.1=.ready ∧ M.step u=none ∧
    (∀ v, u.2 (ports.address (macComparePort false v))=macPackedTape ⟨(low++fresh).reverse,[]⟩ v) ∧
    (∀ v, u.2 (ports.address (macComparePort true v))=bank (ports.address (macComparePort true v))) ∧
    ∀ a, ports.select a=none → u.2 a=bank a := by
  let x : PackedHead := ⟨low.reverse,old⟩
  let y : PackedHead := ⟨fresh.reverse,[]⟩
  let z := macWriteImage .ready false ⟨(low++fresh).reverse,[]⟩ y
  have On : residentTapeView ports (DenseMACWritePhase.probe,bank)=macWriteImage .probe false x y := by
    refine Prod.ext rfl (funext fun j => ?_)
    rw [←macCompareLane.symm_apply_apply j]
    change bank (ports.address (macComparePort (macCompareLane j).1 (macCompareLane j).2))=
      (macWriteImage .probe false x y).2 (macComparePort (macCompareLane j).1 (macCompareLane j).2)
    rw [macWriteAt]
    cases (macCompareLane j).1
    · exact Target _
    · exact New _
  have Probe : denseMACWriteBack.advance (macWriteImage .probe false x y)=macWriteImage .rewind true x y := by
    apply macWriteDrive _ _ _ _ _ _ _ _ none (some .left) none
    · rfl
    · intro v
      exact Tape.write_self _
    · intro v
      change (macPackedTape y v |>.write (macPackedTape y v).head).move .left=_
      rw [Tape.write_self]
      rfl
  have R := macWriteRewind x fresh.reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at R
  have C := macWriteCopy low.reverse [] old fresh L
  simp only [List.append_nil,←List.reverse_append] at C
  have All : denseMACWriteBack.run (2*fresh.length+3) (macWriteImage .probe false x y)=z := by
    rw [show 2*fresh.length+3=((fresh.length+1)+(fresh.length+1))+1 by omega,FixedBitMultitape.run,
      Probe,FixedBitMultitape.run_add]
    change denseMACWriteBack.run (fresh.length+1)
      (denseMACWriteBack.run (fresh.length+1) (macWriteImage .rewind true x ⟨fresh.reverse,[]⟩))=_
    rw [R]
    exact C
  let M := residentTapeMachine ports denseMACWriteBack
  let u := M.run (2*fresh.length+3) (.probe,bank)
  obtain ⟨E,K⟩ := residentTapeRun ports denseMACWriteBack (.probe,bank) (2*fresh.length+3)
  have Out : residentTapeView ports u=z := E.trans ((congrArg (denseMACWriteBack.run _) On).trans All)
  have Tag : u.1=.ready := congrArg Prod.fst Out
  refine ⟨Tag,?_,?_,?_,K⟩
  · change M.step u=none
    rw [show u=(.ready,u.2) from Prod.ext Tag rfl]
    rfl
  · intro v
    have H := congrFun (congrArg Prod.snd Out) (macComparePort false v)
    change u.2 (ports.address (macComparePort false v))=_
      at H
    exact H.trans (macWriteAt _ _ _ _ _ _)
  · intro v
    have H := congrFun (congrArg Prod.snd Out) (macComparePort true v)
    change u.2 (ports.address (macComparePort true v))=_
      at H
    exact (H.trans (macWriteAt _ _ _ _ _ _)).trans (New v).symm

private theorem macAddressInj {m N : Nat} (ports : ResidentTapeLanes m N) :
    Function.Injective ports.address := by
  intro i j H
  have E := congrArg ports.select H
  simpa only [ports.selected,Option.some.injEq] using E

/-- Finite static lookup tables for fixed distinct physical addresses.
This lookup depends only on the allocated lane layout, not on tape
contents or the size of any input word. -/
def macStaticLanes {m N : Nat} (address : Fin m → Fin N)
    (hinj : Function.Injective address) : ResidentTapeLanes m N where
  address := address
  select j := (List.finRange m).find? fun i => decide (address i=j)
  selected i := by
    cases H : (List.finRange m).find? (fun k => decide (address k=address i)) with
    | none =>
      have F := (List.find?_eq_none.mp H) i (List.mem_finRange i)
      simp at F
    | some j =>
      have E : address j=address i := of_decide_eq_true (List.find?_some (p:=fun k => decide (address k=address i)) H)
      exact congrArg some (hinj E)
  exactSelect j i H := of_decide_eq_true (List.find?_some (p:=fun k => decide (address k=j)) H)

private def macFieldWriteAddress {N : Nat} (unframe : ResidentTapeLanes 6 N)
    (fold : DenseMACFoldPorts N) (j : Fin 4) : Fin N :=
  let (s,v) := macCompareLane j
  if s then (denseMACFrameLanes fold).address (seedPort 2 v) else unframe.address (seedPort 0 v)

private theorem macFieldWriteAt {N : Nat} (unframe : ResidentTapeLanes 6 N)
    (fold : DenseMACFoldPorts N) (s v : Bool) :
    macFieldWriteAddress unframe fold (macComparePort s v)=
      if s then (denseMACFrameLanes fold).address (seedPort 2 v) else unframe.address (seedPort 0 v) := by
  simp only [macFieldWriteAddress,macComparePort,Equiv.apply_symm_apply]

private theorem macFieldWriteInj {N : Nat} (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :
    Function.Injective (macFieldWriteAddress unframe fold) := by
  have fresh (v : Bool) : (denseMACFrameLanes fold).address (seedPort 2 v)=
      fold.words.address (macPort 3 v) := by
    change fold.words.address (frameMacAddress (seedPort 2 v))=_
    rw [frameMacAddressAt]
    rfl
  have disjoint (v l : Bool) :
      unframe.address (seedPort 0 v)≠(denseMACFrameLanes fold).address (seedPort 2 l) := by
    rw [fresh]
    intro E
    have H := congrArg fold.words.select E
    rw [ParkSource,fold.words.selected] at H
    cases H
  intro i j E
  rw [←macCompareLane.symm_apply_apply i,←macCompareLane.symm_apply_apply j] at E ⊢
  let s := (macCompareLane i).1
  let t := (macCompareLane j).1
  let v := (macCompareLane i).2
  let l := (macCompareLane j).2
  change macFieldWriteAddress unframe fold (macComparePort s v)=
    macFieldWriteAddress unframe fold (macComparePort t l) at E
  change macComparePort s v=macComparePort t l
  rw [macFieldWriteAt,macFieldWriteAt] at E
  cases hs : s <;> cases ht : t <;> simp [hs,ht] at E ⊢
  · have H := macAddressInj unframe E
    have U : v=l := by
      have Q := congrArg frameNumber H
      change frameNumber (frameNumber.symm (0,v))=frameNumber (frameNumber.symm (0,l)) at Q
      simpa only [Equiv.apply_symm_apply,Prod.mk.injEq,true_and] using Q
    exact congrArg (macComparePort false) U
  · exact (disjoint v l E).elim
  · exact (disjoint l v E.symm).elim
  · have H := macAddressInj (denseMACFrameLanes fold) E
    have U : v=l := by
      have Q := congrArg frameNumber H
      change frameNumber (frameNumber.symm (2,v))=frameNumber (frameNumber.symm (2,l)) at Q
      simpa only [Equiv.apply_symm_apply,Prod.mk.injEq,true_and] using Q
    exact congrArg (macComparePort true) U

/-- The output and destination are exactly the already allocated framed
sum pair and the original target pair. No fresh tape or runtime address
search is added. -/
def denseMACFieldWritePorts {N : Nat} (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) : ResidentTapeLanes 4 N :=
  macStaticLanes (macFieldWriteAddress unframe fold) (macFieldWriteInj unframe fold ParkSource)

/-- The measured prefix produces its own packed result and then the one
checked re-copy overwrites the original high suffix. The original lower
prefix remains untouched on the same pair. -/
def denseMACUnframeFieldWrite {N : Nat} (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :=
  macPaidThen (denseMACUnframeFieldReframe unframe fold)
    (residentTapeMachine (denseMACFieldWritePorts unframe fold ParkSource) denseMACWriteBack)
    macReframedAdmit .probe

/-- Use the actual observed output of addition and reframing, not an
independently loaded replacement. At the final halt, the complete
modified original target is at its right blank. This works even if the
entire new high suffix is zero; trimming the whole target is separate. -/
theorem mountedDenseMACUnframeFieldWrite {p N : Nat} [Fact p.Prime]
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (rows : List (ZMod p × ZMod p)) (low : List (ZMod p)) (xp xt : List Bool)
    (Source : ∀ v, bank (unframe.address (seedPort 0 v)) =
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients low).reverse,
        PublicFactorInputCodec.paddedCoefficients (rows.map Prod.snd)⟩ v)
    (Raw : ∀ v, unframe.address (seedPort 1 v)=fold.words.address (macPort 1 v))
    (Count : ∀ v, unframe.address (seedPort 2 v)=fold.count v)
    (View : DenseMACRecordView fold bank (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p)
      ⟨xp,packFixedBlocks (PublicNonmonicPowerIngress.mountedWidth p) (rows.map fun a => a.1.val)++xt⟩
      ⟨[],[]⟩ ⟨[],[]⟩)
    (BlankCount : ∀ v, bank (fold.count v)=seedPlace ⟨[],[]⟩ v)
    (ParkWords : ∀ (i : Fin 6), i≠1 → ∀ v,
      unframe.select (fold.words.address (macPort i v))=none)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let zs := rows.map fun a => a.1+a.2
    let M := denseMACUnframeFieldWrite unframe fold ParkSource
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        (((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕ DenseMACWritePhase) N),
      j≤2*(rows.length*(w+1)+1)+1+(rows.length*(4*w+7)+rows.length*w+2)+1+
        ((2*w+4)*rows.length+1)+1+(2*((w+1)*rows.length)+3) ∧
      M.runToHalt j (.inl (.inl (.inl .copy)),bank)=some (j,out) ∧
      out.1=.inr .ready ∧
      (∀ v, out.2 (unframe.address (seedPort 0 v))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients (low++zs)).reverse,[]⟩ v) ∧
      (∀ v, out.2 ((denseMACFrameLanes fold).address (seedPort 2 v))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v) ∧
      ∀ a, unframe.select a=none → fold.words.select a=none →
        a≠fold.count false → a≠fold.count true → out.2 a=bank a := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let zs := rows.map fun a => a.1+a.2
  let P := denseMACFieldWritePorts unframe fold ParkSource
  let A := denseMACUnframeFieldReframe unframe fold
  let B := residentTapeMachine P denseMACWriteBack
  let M := denseMACUnframeFieldWrite unframe fold ParkSource
  let lp := PublicFactorInputCodec.paddedCoefficients low
  let old := PublicFactorInputCodec.paddedCoefficients (rows.map Prod.snd)
  let fresh := PublicFactorInputCodec.paddedCoefficients zs
  let n := 2*fresh.length+3
  have PA (s v : Bool) : P.address (macComparePort s v)=
      if s then (denseMACFrameLanes fold).address (seedPort 2 v) else unframe.address (seedPort 0 v) :=
    macFieldWriteAt unframe fold s v
  obtain ⟨i,u,I,First,Tag,Encoded,KeepTarget,_,Keep⟩ := mountedDenseMACUnframeFieldReframe unframe fold bank
    rows lp.reverse xp xt Source Raw Count View BlankCount ParkWords ParkSource
  obtain ⟨Run,Stop,_⟩ := A.runToHalt_spec _ _ _ _ First
  have Gate : macReframedAdmit u.1=true := by rw [Tag]; rfl
  obtain ⟨j,J,Joined⟩ := macPaidThen_first A B macReframedAdmit .probe (.inl (.inl .copy),bank) u i Run Stop Gate
  have Old (v : Bool) : u.2 (P.address (macComparePort false v))=macPackedTape ⟨lp.reverse,old⟩ v := by
    rw [PA]
    exact (KeepTarget v).trans (Source v)
  have Fresh (v : Bool) : u.2 (P.address (macComparePort true v))=macPackedTape ⟨fresh.reverse,[]⟩ v := by
    rw [PA]
    exact Encoded v
  have L (as : List (ZMod p)) : (PublicFactorInputCodec.paddedCoefficients as).length=(w+1)*as.length :=
    (macComparePaddedLength as).trans (by rfl)
  have Lold : old.length=(w+1)*rows.length := by simp only [old,L,List.length_map]
  have Lfresh : fresh.length=(w+1)*rows.length := by simp only [fresh,zs,L,List.length_map]
  obtain ⟨Done,_,Written,NewKeep,Park⟩ := mountedDenseMACWriteBack P u.2 lp old fresh (Lold.trans Lfresh.symm) Old Fresh
  let v := B.run n (.probe,u.2)
  let out : FixedBitMultitape.Config
      (((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕ DenseMACWritePhase) N := (.inr v.1,v.2)
  have End : v.1=.ready := Done
  have Both : M.run (j+n) (.inl (.inl (.inl .copy)),bank)=out := by
    rw [FixedBitMultitape.run_add]
    change M.run j (.inl (.inl (.inl .copy)),bank)=(.inr .probe,u.2) at Joined
    rw [Joined]
    exact macPaidThen_last A B macReframedAdmit .probe n (.probe,u.2)
  have Halt : M.step out=none := by
    change M.step (.inr v.1,v.2)=none
    rw [End]
    rfl
  obtain ⟨k,K,H⟩ := M.runToHalt_of_run (.inl (.inl (.inl .copy)),bank) (j+n) (Both.symm ▸ Halt)
  have Exact := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M (.inl (.inl (.inl .copy)),bank) _ _ k H
  rw [Both] at Exact
  have Padded : lp++fresh=PublicFactorInputCodec.paddedCoefficients (low++zs) := by
    simp only [lp,fresh,PublicFactorInputCodec.paddedCoefficients,framedWords,List.map_append,List.flatMap_append]
  refine ⟨k,out,?_,Exact,congrArg Sum.inr End,?_,?_,?_⟩
  · have I' : i≤2*(rows.length*(w+1)+1)+1+(rows.length*(4*w+7)+rows.length*w+2)+1+
        ((2*w+4)*rows.length+1) := I
    have N : n=2*((w+1)*rows.length)+3 := by rw [show n=2*fresh.length+3 from rfl,Lfresh]
    change k≤2*(rows.length*(w+1)+1)+1+(rows.length*(4*w+7)+rows.length*w+2)+1+
      ((2*w+4)*rows.length+1)+1+(2*((w+1)*rows.length)+3)
    omega
  · intro l
    have E := Written l
    change v.2 (P.address (macComparePort false l))=macPackedTape ⟨(lp++fresh).reverse,[]⟩ l at E
    rwa [PA,Padded] at E
  · intro l
    have E := (NewKeep l).trans (Fresh l)
    change v.2 (P.address (macComparePort true l))=macPackedTape ⟨fresh.reverse,[]⟩ l at E
    rwa [PA] at E
  · intro a X Y Z W
    have U : P.select a=none := by
      cases H : P.select a with
      | none => rfl
      | some b =>
        have E := P.exactSelect a b H
        rw [←macCompareLane.symm_apply_apply b] at E
        change P.address (macComparePort (macCompareLane b).1 (macCompareLane b).2)=a at E
        rw [PA] at E
        cases HB : (macCompareLane b).1 <;> simp [HB] at E
        · rw [←E,unframe.selected] at X
          cases X
        · rw [←E] at Y
          change fold.words.select (fold.words.address _)=none at Y
          rw [fold.words.selected] at Y
          cases Y
    exact (Park a U).trans (Keep a X Y Z W)

/-- The target pair is exactly the originally aligned target, whether
it was previously observed at a suffix or now at its whole right blank. -/
def denseMACFieldTargetPorts {N : Nat} (unframe : ResidentTapeLanes 6 N) : ResidentTapeLanes 2 N :=
  macStaticLanes (fun i => unframe.address (seedPort 0 (finTwoEquiv i))) (by
    intro i j H
    have E := macAddressInj unframe H
    have C := congrArg frameNumber E
    simp only [seedPort,Equiv.apply_symm_apply,Prod.mk.injEq,true_and] at C
    exact finTwoEquiv.injective C)

private def macWriteFinishAdmit :
    ((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕ DenseMACWritePhase → Bool
  | .inr .ready => true
  | _ => false

/-- Probe and trim the full overwritten target at the end of the actual
writeback, not the separate short sum buffer. -/
def denseMACUnframeFieldWriteTrim {N : Nat} (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :=
  macPaidTrim (denseMACUnframeFieldWrite unframe fold ParkSource)
    (denseMACFieldTargetPorts unframe) macWriteFinishAdmit

/-- With an already mounted product, the whole aligned target is updated
and then physically trimmed. The low prefix is not reloaded, and may be
trimmed if the new high suffix is entirely zero. The returned packed
target denotes exactly the resulting polynomial, including blank zero. -/
theorem mountedDenseMACUnframeFieldWriteTrim {p N : Nat} [Fact p.Prime]
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (rows : List (ZMod p × ZMod p)) (low : List (ZMod p)) (xp xt : List Bool)
    (Source : ∀ v, bank (unframe.address (seedPort 0 v)) =
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients low).reverse,
        PublicFactorInputCodec.paddedCoefficients (rows.map Prod.snd)⟩ v)
    (Raw : ∀ v, unframe.address (seedPort 1 v)=fold.words.address (macPort 1 v))
    (Count : ∀ v, unframe.address (seedPort 2 v)=fold.count v)
    (View : DenseMACRecordView fold bank (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p)
      ⟨xp,packFixedBlocks (PublicNonmonicPowerIngress.mountedWidth p) (rows.map fun a => a.1.val)++xt⟩
      ⟨[],[]⟩ ⟨[],[]⟩)
    (BlankCount : ∀ v, bank (fold.count v)=seedPlace ⟨[],[]⟩ v)
    (ParkWords : ∀ (i : Fin 6), i≠1 → ∀ v,
      unframe.select (fold.words.address (macPort i v))=none)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let zs := low++rows.map fun a => a.1+a.2
    let total := low.length+rows.length
    let M := denseMACUnframeFieldWriteTrim unframe fold ParkSource
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕ DenseMACWritePhase) ⊕
          PublicHigherDerivativeTrim.Phase) N) (kept : List (ZMod p)),
      j≤2*(rows.length*(w+1)+1)+1+(rows.length*(4*w+7)+rows.length*w+2)+1+
        ((2*w+4)*rows.length+1)+1+(2*((w+1)*rows.length)+3)+1+
        PublicRemainderDecision.tailCost w ((w+1)*total) total ∧
      M.runToHalt j (.inl (.inl (.inl (.inl .copy))),bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense zs ∧
      (∀ v, out.2 (unframe.address (seedPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      ∀ a, unframe.select a=none → fold.words.select a=none →
        a≠fold.count false → a≠fold.count true → out.2 a=bank a := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let zs := low++rows.map fun a => a.1+a.2
  let P := denseMACFieldTargetPorts unframe
  let A := denseMACUnframeFieldWrite unframe fold ParkSource
  let s : FixedBitMultitape.Config
      (((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕ DenseMACWritePhase) N :=
    (.inl (.inl (.inl .copy)),bank)
  obtain ⟨i,u,I,First,Tag,Written,_,Keep⟩ := mountedDenseMACUnframeFieldWrite unframe fold bank
    rows low xp xt Source Raw Count View BlankCount ParkWords ParkSource
  have Gate : macWriteFinishAdmit u.1=true := by rw [Tag]; rfl
  have At (v : Bool) : P.address (finTwoEquiv.symm v)=unframe.address (seedPort 0 v) := by
    change unframe.address (seedPort 0 (finTwoEquiv (finTwoEquiv.symm v)))=_
    rw [Equiv.apply_symm_apply]
  have On (v : Bool) : u.2 (P.address (finTwoEquiv.symm v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v := by
    rw [At]
    exact Written v
  obtain ⟨j,out,kept,J,Run,Shape,Same,Read,Other⟩ := mountedDenseMACTrimCanonical A P
    macWriteFinishAdmit s u i zs First Gate On
  refine ⟨j,out,kept,?_,Run,Shape,Same,?_,?_⟩
  · have L : zs.length=low.length+rows.length := by simp only [zs,List.length_append,List.length_map]
    change j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*zs.length) zs.length at J
    rw [L] at J
    change i ≤ 2*(rows.length*(w+1)+1)+1+(rows.length*(4*w+7)+rows.length*w+2)+1+
      ((2*w+4)*rows.length+1)+1+(2*((w+1)*rows.length)+3) at I
    dsimp only [w] at I J
    omega
  · intro v
    simpa only [At] using Read v
  · intro a X Y Z W
    have Park : P.select a=none := by
      cases H : P.select a with
      | none => rfl
      | some b =>
        have E := P.exactSelect a b H
        change unframe.address (seedPort 0 (finTwoEquiv b))=a at E
        rw [←E,unframe.selected] at X
        cases X
    exact (Other _ Park).trans (Keep a X Y Z W)

open Polynomial in
private theorem macDenseScalar {p : Nat} [Fact p.Prime] (xs : List (ZMod p)) (a : ZMod p) :
    PublicFactorOutputCodec.ofDense (xs.map fun b => b*a)=PublicFactorOutputCodec.ofDense xs*C a := by
  ext i
  rw [coeff_mul_C]
  change ((xs.map fun b => b*a)[i]?).getD 0=(xs[i]?).getD 0*a
  rw [List.getElem?_map]
  cases xs[i]? <;> simp

private def macCancelFieldRows {p : Nat} (gs high : List (ZMod p)) (a : ZMod p) :
    List (ZMod p × ZMod p) :=
  (gs.zip high).map fun v => (v.1*(-a),v.2)

private theorem macCancelFieldSnd {p : Nat} (gs high : List (ZMod p)) (a : ZMod p)
    (L : gs.length=high.length) : (macCancelFieldRows gs high a).map Prod.snd=high := by
  simpa only [macCancelFieldRows,List.map_map,Function.comp_def] using List.map_snd_zip L.ge

private theorem macCancelFieldFst {p : Nat} (gs high : List (ZMod p)) (a : ZMod p)
    (L : gs.length=high.length) :
    (macCancelFieldRows gs high a).map (fun v => v.1.val)=gs.map (fun b => (b*(-a)).val) := by
  simpa only [macCancelFieldRows,List.map_map,Function.comp_def] using
    congrArg (List.map fun b => (b*(-a)).val) (List.map_fst_zip L.le)

private theorem macCancelFieldValues {p : Nat} (gs high : List (ZMod p)) (a : ZMod p) :
    (macCancelFieldRows gs high a).map (fun v => v.1+v.2)=
      high.zipWith (· - ·) (gs.map fun b => b*a) := by
  induction gs generalizing high with
  | nil => cases high <;> rfl
  | cons g gs ih =>
    cases high with
    | nil => rfl
    | cons h high =>
      change (g*(-a)+h) :: (macCancelFieldRows gs high a).map (fun v => v.1+v.2) =
        (h-g*a) :: high.zipWith (· - ·) (gs.map fun b => b*a)
      rw [ih,mul_neg,sub_eq_add_neg,add_comm (-(g*a)) h]

open Polynomial in
private theorem macMonicCancelDrops {p : Nat} [Fact p.Prime] (F G : (ZMod p)[X])
    (Gm : G.Monic) (Pos : 0<F.natDegree) (L : G.natDegree≤F.natDegree) :
    (F-X^(F.natDegree-G.natDegree)*(G*C F.leadingCoeff)).natDegree<F.natDegree := by
  let n := F.natDegree
  let g := G.natDegree
  let k := n-g
  let R := F-X^k*(G*C F.leadingCoeff)
  have Le : k≤n := Nat.sub_le _ _
  have K : n-k=g := by dsimp [n,g,k] at *; omega
  have B : R.natDegree≤n-1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro i Hi
    have Hn : n ≤ i := by omega
    have Hk : k ≤ i := Le.trans Hn
    change (F-X^k*(G*C F.leadingCoeff)).coeff i=0
    rw [coeff_sub,coeff_X_pow_mul',ite_eq_left Hk,coeff_mul_C]
    rcases Nat.eq_or_lt_of_le Hn with E | E
    · rw [←E,K,coeff_natDegree,coeff_natDegree,Gm,one_mul,sub_self]
    · have Eg : g < i-k := by omega
      rw [coeff_eq_zero_of_natDegree_lt E,coeff_eq_zero_of_natDegree_lt Eg,zero_mul,sub_zero]
  change R.natDegree<n
  omega

open Polynomial in
private theorem macCancelGCD {p : Nat} [Fact p.Prime] (F G : (ZMod p)[X]) (a : ZMod p) (k : Nat) :
    normalize (EuclideanDomain.gcd (F-X^k*(G*C a)) G)=normalize (EuclideanDomain.gcd F G) := by
  let R := F-X^k*(G*C a)
  change normalize (EuclideanDomain.gcd R G)=normalize (EuclideanDomain.gcd F G)
  have step (x : (ZMod p)[X]) (D : x ∣ G) : x ∣ X^k*(G*C a) :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left D _) _
  apply normalize_eq_normalize
  · have DG := EuclideanDomain.gcd_dvd_right R G
    apply EuclideanDomain.dvd_gcd _ DG
    have E : R+X^k*(G*C a)=F := sub_add_cancel _ _
    rw [← E]
    exact dvd_add (EuclideanDomain.gcd_dvd_left R G) (step _ DG)
  · have DG := EuclideanDomain.gcd_dvd_right F G
    exact EuclideanDomain.dvd_gcd (dvd_sub (EuclideanDomain.gcd_dvd_left F G) (step _ DG)) DG

open Polynomial in
/-- The measured physical target update implements exact cancellation by a
monic divisor, assuming the already mounted scalar product with minus the
original leading coefficient. Positive target degree strictly decreases;
the normalized GCD is unchanged. This does not execute the multiplication
or select its scalar. -/
theorem mountedDenseMACMonicCancellation {p N : Nat} [Fact p.Prime]
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (low high gs : List (ZMod p)) (xp xt : List Bool)
    (L : gs.length=high.length)
    (CanF : PublicFactorInputCodec.CanonicalDense (low++high))
    (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (Gm : (PublicFactorOutputCodec.ofDense gs).Monic)
    (Pos : 0<(PublicFactorOutputCodec.ofDense (low++high)).natDegree)
    (Source : ∀ v, bank (unframe.address (seedPort 0 v)) =
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients low).reverse,
        PublicFactorInputCodec.paddedCoefficients high⟩ v)
    (Raw : ∀ v, unframe.address (seedPort 1 v)=fold.words.address (macPort 1 v))
    (Count : ∀ v, unframe.address (seedPort 2 v)=fold.count v)
    (View :
      let w := PublicNonmonicPowerIngress.mountedWidth p
      let a := (PublicFactorOutputCodec.ofDense (low++high)).leadingCoeff
      DenseMACRecordView fold bank (canonicalBits w p)
        ⟨xp,packFixedBlocks w (gs.map fun b => (b*(-a)).val)++xt⟩ ⟨[],[]⟩ ⟨[],[]⟩)
    (BlankCount : ∀ v, bank (fold.count v)=seedPlace ⟨[],[]⟩ v)
    (ParkWords : ∀ (i : Fin 6), i≠1 → ∀ v,
      unframe.select (fold.words.address (macPort i v))=none)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let F := PublicFactorOutputCodec.ofDense (low++high)
    let G := PublicFactorOutputCodec.ofDense gs
    let m := high.length
    let total := low.length+m
    let M := denseMACUnframeFieldWriteTrim unframe fold ParkSource
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕ DenseMACWritePhase) ⊕
          PublicHigherDerivativeTrim.Phase) N) (kept : List (ZMod p)),
      j≤2*(m*(w+1)+1)+1+(m*(4*w+7)+m*w+2)+1+((2*w+4)*m+1)+1+(2*((w+1)*m)+3)+1+
        PublicRemainderDecision.tailCost w ((w+1)*total) total ∧
      M.runToHalt j (.inl (.inl (.inl (.inl .copy))),bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨ (PublicFactorInputCodec.CanonicalDense kept ∧ out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=F-X^(F.natDegree-G.natDegree)*(G*C F.leadingCoeff) ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree ∧
      normalize (EuclideanDomain.gcd (PublicFactorOutputCodec.ofDense kept) G)=normalize (EuclideanDomain.gcd F G) ∧
      (∀ v, out.2 (unframe.address (seedPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      ∀ q, unframe.select q=none → fold.words.select q=none →
        q≠fold.count false → q≠fold.count true → out.2 q=bank q := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let F := PublicFactorOutputCodec.ofDense (low++high)
  let G := PublicFactorOutputCodec.ofDense gs
  let a := F.leadingCoeff
  let rows := macCancelFieldRows gs high a
  let m := high.length
  have Snd : rows.map Prod.snd=high := macCancelFieldSnd gs high a L
  have Fst : rows.map (fun b => b.1.val)=gs.map (fun b => (b*(-a)).val) := macCancelFieldFst gs high a L
  have Len : rows.length=m := by simp only [rows,macCancelFieldRows,List.length_map,List.length_zip,L,min_self,m]
  have In (v : Bool) : bank (unframe.address (seedPort 0 v))=macPackedTape
      ⟨(PublicFactorInputCodec.paddedCoefficients low).reverse,PublicFactorInputCodec.paddedCoefficients (rows.map Prod.snd)⟩ v := by
    rw [Snd]
    exact Source v
  obtain ⟨j,out,kept,J,Run,Shape,Same,Read,Keep⟩ := mountedDenseMACUnframeFieldWriteTrim unframe fold bank
    rows low xp xt In Raw Count (by rwa [Fst]) BlankCount ParkWords ParkSource
  have FD : F.natDegree=(low++high).length-1 := PublicFactorInputCodec.ofDense_degree _ CanF
  have GD : G.natDegree=gs.length-1 := PublicFactorInputCodec.ofDense_degree _ CanG
  have LenPos : 0 < gs.length := by rcases CanG with H | ⟨H,_⟩ <;> omega
  have Align : F.natDegree-G.natDegree=low.length := by
    rw [FD,GD,List.length_append,← L]
    omega
  have Deg : G.natDegree≤F.natDegree := by
    rw [FD,GD,List.length_append,← L]
    omega
  have B : high.length=(gs.map fun b => b*a).length := by simpa only [List.length_map] using L.symm
  have E : PublicFactorOutputCodec.ofDense kept=F-X^(F.natDegree-G.natDegree)*(G*C F.leadingCoeff) := by
    rw [Same,show rows.map (fun v => v.1+v.2)=_ from macCancelFieldValues gs high a,
      PublicRemainderCancel.affine_update low high _ B,macDenseScalar,Align]
  refine ⟨j,out,kept,?_,Run,Shape,E,?_,?_,Read,Keep⟩
  · simpa only [Len] using J
  · rw [E]
    exact macMonicCancelDrops F G Gm Pos Deg
  · rw [E]
    exact macCancelGCD F G _ _

section MacLowTrimExample

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def macLowTrimFold : DenseMACFoldPorts 16 where
  words := macStaticLanes (fun i => (⟨i.val,by omega⟩ : Fin 16)) (by
    intro i j H
    exact Fin.ext (congrArg (fun x : Fin 16 => x.val) H))
  count := ⟨fun v => if v then 13 else 12, by decide⟩
  away := by decide

private def macLowTrimUnframe : ResidentTapeLanes 6 16 :=
  macStaticLanes (fun j =>
    let (i,v) := frameNumber j
    if i=0 then (if v then 15 else 14)
    else if i=1 then macLowTrimFold.words.address (macPort 1 v)
    else macLowTrimFold.count v) (by decide)

private def macLowTrimRows : List (ZMod 7 × ZMod 7) := [(4,3),(5,2)]
private def macLowTrimPrefix : List (ZMod 7) := [0,4,0]

private def macLowTrimBank : Fin 16 → Tape Bool := fun j =>
  if h : j.val<12 then
    macBank ⟨[],packFixedBlocks 4 [4,5]⟩ ⟨[],[]⟩ ⟨[],canonicalBits 4 7⟩
      ⟨[],[]⟩ ⟨[],[]⟩ ⟨[],[]⟩ ⟨j.val,h⟩
  else if j=14 ∨ j=15 then
    macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients macLowTrimPrefix).reverse,
      PublicFactorInputCodec.paddedCoefficients (macLowTrimRows.map Prod.snd)⟩ (decide (j=15))
  else seedPlace ⟨[],[]⟩ false

private theorem macLowTrimPark : ∀ v, macLowTrimFold.words.select (macLowTrimUnframe.address (seedPort 0 v))=none := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
/-- The measured F7 example replaces [3,2] by [0,0] after the
staged product [4,5] is added. Trimming continues across the former
alignment point: it drops the final zero of the old lower [0,4,0].
The original target pair returns the codec for exactly [0,4]. -/
theorem actual_f7_overwrite_crosses_alignment :
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕ DenseMACWritePhase) ⊕
          PublicHigherDerivativeTrim.Phase) 16),
      j≤247 ∧
      (denseMACUnframeFieldWriteTrim macLowTrimUnframe macLowTrimFold macLowTrimPark).runToHalt j
        (.inl (.inl (.inl (.inl .copy))),macLowTrimBank)=some (j,out) ∧
      out.1=.inr .done ∧
      ∀ v, out.2 (macLowTrimUnframe.address (seedPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients ([0,4] : List (ZMod 7))⟩ v := by
  have Src (v : Bool) : macLowTrimBank (macLowTrimUnframe.address (seedPort 0 v)) =
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients macLowTrimPrefix).reverse,
        PublicFactorInputCodec.paddedCoefficients (macLowTrimRows.map Prod.snd)⟩ v := by cases v <;> rfl
  have View : DenseMACRecordView macLowTrimFold macLowTrimBank (canonicalBits 4 7)
      ⟨[],packFixedBlocks 4 (macLowTrimRows.map fun a => a.1.val)⟩ ⟨[],[]⟩ ⟨[],[]⟩ := by
    funext j
    fin_cases j <;> rfl
  have Width : PublicNonmonicPowerIngress.mountedWidth 7=4 := by decide
  obtain ⟨j,out,kept,J,Run,Shape,Same,Read,_⟩ := mountedDenseMACUnframeFieldWriteTrim
    macLowTrimUnframe macLowTrimFold macLowTrimBank macLowTrimRows macLowTrimPrefix [] []
    Src (by decide) (by decide) (by simpa only [Width,List.append_nil] using View)
    (by intro v; cases v <;> rfl) (by decide) macLowTrimPark
  have Z : macLowTrimPrefix++macLowTrimRows.map (fun v => v.1+v.2)=
      ([0,4] : List (ZMod 7))++List.replicate 3 0 := by decide
  rw [Z,PublicHigherDerivativeTrim.trailing_zeros] at Same
  have Can : PublicFactorInputCodec.CanonicalDense ([0,4] : List (ZMod 7)) := by decide
  have Degree : (PublicFactorOutputCodec.ofDense kept).natDegree=1 := by
    rw [Same,PublicFactorInputCodec.ofDense_degree _ Can]
    rfl
  have R : PublicFactorInputCodec.CanonicalDense kept ∧ out.1=.inr .done := by
    rcases Shape with ⟨H,_⟩ | H
    · subst kept
      have Zero : PublicFactorOutputCodec.ofDense ([] : List (ZMod 7))=(0 : Polynomial (ZMod 7)) := by
        ext i
        rfl
      rw [Zero,Polynomial.natDegree_zero] at Degree
      cases Degree
    · exact H
  have L : kept.length=([0,4] : List (ZMod 7)).length := by
    have H := PublicFactorInputCodec.ofDense_degree kept R.1
    rw [Degree] at H
    change kept.length=2
    omega
  have E : kept=([0,4] : List (ZMod 7)) := by
    refine List.ext_getElem L ?_
    intro i I K
    have H := congrArg (fun f : Polynomial (ZMod 7) => f.coeff i) Same
    change (kept[i]?).getD 0=(([0,4] : List (ZMod 7))[i]?).getD 0 at H
    rw [List.getElem?_eq_getElem I,List.getElem?_eq_getElem K] at H
    exact H
  refine ⟨j,out,J.trans (by decide),Run,R.2,?_⟩
  simpa only [E] using Read

end MacLowTrimExample

private def macLiveCancellationEntry {k p : Nat} [Fact p.Prime] (hk : 0<k)
    (gs : List (ZMod p)) (a : ZMod p) :=
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let x := radixPadded w (gs.map fun b => canonicalBits w b.val)
  let y := radixPadded w [canonicalBits w a.val]
  let div := canonicalBits w p
  let seed := canonicalBits (2*w) (2^(2*w)/p)
  macLiveEntry k hk (residentOperandFields x y seed div (2*w) gs.length w)

/-- The live packed-ready arithmetic runs first. Only its actual
residue-ready halt admits the monic cancellation controller, which
consumes the previously allocated result pair, not a loaded product. -/
def denseMACLiveMonicCancellation {k N : Nat} (hk : 0<k) (Hk : 1<k)
    (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :=
  macPaidThen (residentTapeMachine ambient (macLiveKernel k hk Hk))
    (denseMACUnframeFieldWriteTrim unframe fold ParkSource) macScalarReady (.inl (.inl (.inl (.inl .copy))))

open Polynomial in
/-- Starting with the actual ready arithmetic bank, multiply the
monic divisor by the supplied negative leading coefficient, then
update and trim the original target in a single measured run.
The exact Euclidean update, strict degree drop and invariant
normalized GCD come from the returned physical multiplication.
No claim is made about preparing the initial arithmetic view. -/
theorem mountedDenseMACLiveMonicCancellation {k p N : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (low high gs : List (ZMod p))
    (L : gs.length=high.length)
    (CanF : PublicFactorInputCodec.CanonicalDense (low++high))
    (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (Gm : (PublicFactorOutputCodec.ofDense gs).Monic)
    (Pos : 0<(PublicFactorOutputCodec.ofDense (low++high)).natDegree)
    (Input :
      let a := -(PublicFactorOutputCodec.ofDense (low++high)).leadingCoeff
      let active := macLiveCancellationEntry hk gs a
      residentTapeView (residentDenseInclusion k) (residentTapeView ambient (active.1,bank))=active)
    (Source : ∀ v, bank (unframe.address (seedPort 0 v))=macPackedTape
      ⟨(PublicFactorInputCodec.paddedCoefficients low).reverse,PublicFactorInputCodec.paddedCoefficients high⟩ v)
    (Raw : ∀ v, unframe.address (seedPort 1 v)=fold.words.address (macPort 1 v))
    (Count : ∀ v, unframe.address (seedPort 2 v)=fold.count v)
    (Product : ∀ v, fold.words.address (macPort 0 v)=
      ambient.address ((residentDenseNumber k).symm (.inl (.inl 14,v))))
    (Other : ∀ (i : Fin 6), i≠0 → ∀ v, bank (fold.words.address (macPort i v))=
      seedPlace (if i=2 then ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ else ⟨[],[]⟩) v)
    (BlankCount : ∀ v, bank (fold.count v)=seedPlace ⟨[],[]⟩ v)
    (CoreSource : ∀ v, ambient.select (unframe.address (seedPort 0 v))=none)
    (CoreCount : ∀ v, ambient.select (fold.count v)=none)
    (CoreWords : ∀ (i : Fin 6), i≠0 → ∀ v, ambient.select (fold.words.address (macPort i v))=none)
    (ParkWords : ∀ (i : Fin 6), i≠1 → ∀ v, unframe.select (fold.words.address (macPort i v))=none)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let F := PublicFactorOutputCodec.ofDense (low++high)
    let G := PublicFactorOutputCodec.ofDense gs
    let m := high.length
    let total := low.length+m
    let active := macLiveCancellationEntry hk gs (-F.leadingCoeff)
    let M := denseMACLiveMonicCancellation hk Hk ambient unframe fold ParkSource
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        (ResidentControl k hk ⊕ ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕
          DenseMACWritePhase) ⊕ PublicHigherDerivativeTrim.Phase)) N) (kept : List (ZMod p)),
      j≤residentOperandBudgetAt k ((2*w)*gs.length) (2*w) (2*w) w (2*w) gs.length w+1+
        (2*(m*(w+1)+1)+1+(m*(4*w+7)+m*w+2)+1+((2*w+4)*m+1)+1+(2*((w+1)*m)+3)+1+
          PublicRemainderDecision.tailCost w ((w+1)*total) total) ∧
      M.runToHalt j (.inl active.1,bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr (.inr .tail)) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ out.1=.inr (.inr .done))) ∧
      PublicFactorOutputCodec.ofDense kept=F-X^(F.natDegree-G.natDegree)*(G*C F.leadingCoeff) ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree ∧
      normalize (EuclideanDomain.gcd (PublicFactorOutputCodec.ofDense kept) G)=normalize (EuclideanDomain.gcd F G) ∧
      (∀ v, out.2 (unframe.address (seedPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      ∀ q, ambient.select q=none → unframe.select q=none → fold.words.select q=none →
        q≠fold.count false → q≠fold.count true → out.2 q=bank q := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let F := PublicFactorOutputCodec.ofDense (low++high)
  let G := PublicFactorOutputCodec.ofDense gs
  let a := -F.leadingCoeff
  let active := macLiveCancellationEntry hk gs a
  let A := residentTapeMachine ambient (macLiveKernel k hk Hk)
  let B := denseMACUnframeFieldWriteTrim unframe fold ParkSource
  let M := denseMACLiveMonicCancellation hk Hk ambient unframe fold ParkSource
  let b := fun j => bank (ambient.address j)
  have Gn : gs≠[] := by
    intro E
    rw [E] at CanG
    rcases CanG with H | ⟨H,_⟩ <;> simp at H
  obtain ⟨i,u,I,Run,Stop,Ad,On,_⟩ := mountedDenseMACScalarProductReady hk Hk b gs Gn a Input
  let v := A.run i (active.1,bank)
  have R : residentTapeView ambient v=u := by
    obtain ⟨E,_⟩ := residentTapeRun ambient (macLiveKernel k hk Hk) (active.1,bank) i
    exact E.trans Run
  have T : A.step v=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      ambient (macLiveKernel k hk Hk) v (by rw [R]; exact Stop)
  have Q : macScalarReady v.1=true := by
    change macScalarReady (residentTapeView ambient v).1=true
    rw [R]
    exact Ad
  obtain ⟨j,J,Enter⟩ := macPaidThen_first A B macScalarReady (.inl (.inl (.inl (.inl .copy))))
    (active.1,bank) v i rfl T Q
  obtain ⟨_,Park⟩ := residentTapeRun ambient (macLiveKernel k hk Hk) (active.1,bank) i
  have In (b : Bool) : v.2 (unframe.address (seedPort 0 b))=macPackedTape
      ⟨(PublicFactorInputCodec.paddedCoefficients low).reverse,PublicFactorInputCodec.paddedCoefficients high⟩ b :=
    (Park _ (CoreSource b)).trans (Source b)
  have CountOn (b : Bool) : v.2 (fold.count b)=seedPlace ⟨[],[]⟩ b :=
    (Park _ (CoreCount b)).trans (BlankCount b)
  have View : DenseMACRecordView fold v.2 (canonicalBits w p)
      ⟨[],packFixedBlocks w (gs.map fun b => (b*a).val)++[]⟩ ⟨[],[]⟩ ⟨[],[]⟩ := by
    apply macExt
    intro i b
    rw [macBankAt]
    by_cases H : i=0
    · subst i
      rw [Product]
      have E := congrFun (congrArg Prod.snd R) ((residentDenseNumber k).symm (.inl (.inl 14,b)))
      change v.2 (ambient.address ((residentDenseNumber k).symm (.inl (.inl 14,b))))=_ at E
      rw [E,On b,prepackedWordTape_eq,List.append_nil]
      rfl
    · rw [Park _ (CoreWords i H b)]
      have E := Other i H b
      fin_cases i <;> first | exact E | exact (H rfl).elim
  obtain ⟨l,out,kept,Cost,Done,Shape,Value,Drop,Gcd,Read,Keep⟩ := mountedDenseMACMonicCancellation unframe fold v.2
    low high gs [] [] L CanF CanG Gm Pos In Raw Count View CountOn ParkWords ParkSource
  obtain ⟨RunB,StopB,_⟩ := B.runToHalt_spec _ _ _ _ Done
  let final : FixedBitMultitape.Config
      (ResidentControl k hk ⊕ ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕
        DenseMACWritePhase) ⊕ PublicHigherDerivativeTrim.Phase)) N := (.inr out.1,out.2)
  have Both : M.run (j+l) (.inl active.1,bank)=final := by
    rw [FixedBitMultitape.run_add]
    change M.run j (.inl active.1,bank)=(.inr (.inl (.inl (.inl (.inl .copy)))),v.2) at Enter
    rw [Enter]
    exact (macPaidThen_last A B macScalarReady (.inl (.inl (.inl (.inl .copy)))) l
      (.inl (.inl (.inl (.inl .copy))),v.2)).trans (by rw [RunB])
  have Halt : M.step final=none := by
    have H : B.transition out.1 (fun i => (out.2 i).head)=none := by
      cases C : B.transition out.1 (fun i => (out.2 i).head) with
      | none => rfl
      | some b => simp only [FixedBitMultitape.step,C,Option.map_some,reduceCtorEq] at StopB
    change (Option.map _ ((B.transition out.1 (fun i => (out.2 i).head)).map fun z => ((Sum.inr z.1),z.2)))=none
    rw [H]
    rfl
  obtain ⟨t,K,U⟩ := M.runToHalt_of_run (.inl active.1,bank) (j+l) (Both.symm ▸ Halt)
  have Exact := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M (.inl active.1,bank) _ _ t U
  rw [Both] at Exact
  refine ⟨t,final,kept,?_,Exact,?_,Value,Drop,Gcd,Read,?_⟩
  · exact K.trans (Nat.add_le_add (J.trans (Nat.add_le_add_right I 1)) Cost)
  · rcases Shape with ⟨X,Y⟩ | ⟨X,Y⟩
    · exact .inl ⟨X,congrArg Sum.inr Y⟩
    · exact .inr ⟨X,congrArg Sum.inr Y⟩
  · intro q ha hu hw h₀ h₁
    exact (Keep q hu hw h₀ h₁).trans (Park q ha)


private abbrev macOldLift :=
  mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseLiftAddr

private def macWidthOwned (k : Nat) : ToomFixedScheduleAddr k (ResidentPackedLane k) → Prop
  | .inl (.inl i,_) => i=7 ∨ i=9 ∨ i=15 ∨ i=16
  | _ => False

private def macWidthThreeLane (i : Fin 4) : Fin 21 :=
  (![7,19,20,9] : Fin 4 → Fin 21) i

private theorem macWidthThreeKeep {k : Nat}
    (width : ResidentTapeLanes 8 (residentDenseTapeCount k))
    (Ports : ∀ i v, width.address (macWidthFanPort 3 i v) =
      (residentDenseNumber k).symm (.inl (.inl (macWidthThreeLane i),v)))
    (bank out : Fin (residentDenseTapeCount k) → Tape Bool)
    (Keep : ∀ a, width.select ((residentDenseNumber k).symm a)=none →
      spreadParked (macDenseInvokeLeft k) a → spreadParked (macDenseInvokeRight k) a →
      out ((residentDenseNumber k).symm a)=bank ((residentDenseNumber k).symm a))
    (a : ToomFixedScheduleAddr k (ResidentPackedLane k)) (H : ¬macWidthOwned k a) :
    out ((residentDenseNumber k).symm (macOldLift k a))=
      bank ((residentDenseNumber k).symm (macOldLift k a)) := by
  refine Keep _ ?_ ?_ ?_
  · cases C : width.select ((residentDenseNumber k).symm (macOldLift k a)) with
    | none => rfl
    | some j =>
      have E := width.exactSelect _ _ C
      rw [←(macWidthFanNumber 3).symm_apply_apply j,show
        (macWidthFanNumber 3).symm ((macWidthFanNumber 3) j)=
          macWidthFanPort 3 ((macWidthFanNumber 3) j).1 ((macWidthFanNumber 3) j).2 from rfl,Ports] at E
      have A := (residentDenseNumber k).symm.injective E
      generalize ((macWidthFanNumber 3) j).1=i at A
      generalize ((macWidthFanNumber 3) j).2=v at A
      rcases a with ⟨lane,b⟩|c <;> try solve | cases A
      rcases lane with l|l <;> try solve | cases A
      change Sum.inl (Sum.inl (macWidthThreeLane i), v) =
        Sum.inl (Sum.inl (⟨l.val, l.isLt.trans (by decide : 17<21)⟩ : Fin 21), b) at A
      have I := congrArg Fin.val (Sum.inl.inj (congrArg Prod.fst (Sum.inl.inj A)))
      change ¬(l=7 ∨ l=9 ∨ l=15 ∨ l=16) at H
      have B := l.isLt
      fin_cases i <;> (simp [macWidthThreeLane] at I; omega)
  · rcases a with ⟨lane,b⟩|a <;> try exact trivial
    rcases lane with l|l
    · intro j E
      have A := Sum.inl.inj E
      change ¬(l=7 ∨ l=9 ∨ l=15 ∨ l=16) at H
      have B := l.isLt
      fin_cases j <;> (
        have I := congrArg Fin.val A
        first | change l.val=17 at I | change l.val=19 at I | change l.val=15 at I | change l.val=20 at I
        omega)
    · intro j E; fin_cases j <;> cases E
  · rcases a with ⟨lane,b⟩|a <;> try exact trivial
    rcases lane with l|l
    · intro j E
      have A := Sum.inl.inj E
      change ¬(l=7 ∨ l=9 ∨ l=15 ∨ l=16) at H
      have B := l.isLt
      fin_cases j <;> (
        have I := congrArg Fin.val A
        first | change l.val=18 at I | change l.val=19 at I | change l.val=16 at I | change l.val=20 at I
        omega)
    · intro j E; fin_cases j <;> cases E


set_option maxRecDepth 10000 in
/-- Authenticate the arithmetic entry on the actual width-and-pack output.
Only the projected, untouched tapes are compared with the caller's entry
data. The four live pairs come from the physical producer's readbacks. -/
theorem mountedDenseMACWidthThreeEntry {k : Nat} (hk : 0<k)
    (width : ResidentTapeLanes 8 (residentDenseTapeCount k))
    (Ports : ∀ i v, width.address (macWidthFanPort 3 i v) =
      (residentDenseNumber k).symm (.inl (.inl (macWidthThreeLane i),v)))
    (bank out : Fin (residentDenseTapeCount k) → Tape Bool)
    (x y seed div : List Bool) (w count : Nat)
    (Untouched : let old := macLiveEntry k hk (residentOperandFields x y seed div w count div.length)
      ∀ a, ¬macWidthOwned k a → bank ((residentDenseNumber k).symm (macOldLift k a)) =
        old.2 ((residentPackedNumber k).symm a))
    (X : ∀ v, out ((residentDenseNumber k).symm (.inl (.inl 15,v)))=prepackedWordTape [] x v)
    (Y : ∀ v, out ((residentDenseNumber k).symm (.inl (.inl 16,v)))=prepackedWordTape [] y v)
    (Modulus : ∀ v, out ((residentDenseNumber k).symm (.inl (.inl 7,v)))=seedPlace ⟨[],div⟩ v)
    (Ruler : ∀ v, out ((residentDenseNumber k).symm (.inl (.inl 9,v)))=
      seedPlace ⟨[],List.replicate div.length false⟩ v)
    (Keep : ∀ a, width.select ((residentDenseNumber k).symm a)=none →
      spreadParked (macDenseInvokeLeft k) a → spreadParked (macDenseInvokeRight k) a →
      out ((residentDenseNumber k).symm a)=bank ((residentDenseNumber k).symm a)) :
    let old := macLiveEntry k hk (residentOperandFields x y seed div w count div.length)
    residentTapeView (residentDenseInclusion k) (old.1,out)=old := by
  intro old
  refine Prod.ext rfl (funext fun i => ?_)
  rw [←Equiv.symm_apply_apply (residentPackedNumber k) i]
  change out ((residentDenseNumber k).symm (macOldLift k
    ((residentPackedNumber k) ((residentPackedNumber k).symm ((residentPackedNumber k) i)))))=_
  rw [Equiv.apply_symm_apply]
  generalize (residentPackedNumber k) i=a
  by_cases E : macWidthOwned k a
  · rcases a with ⟨lane,v⟩|c <;> try contradiction
    rcases lane with l|l <;> try contradiction
    change l=7 ∨ l=9 ∨ l=15 ∨ l=16 at E
    change _ = (macLiveEntry k hk (residentOperandFields x y seed div w count div.length)).2 _
    rw [(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentBankAddressAt)]
    rcases E with rfl|rfl|rfl|rfl
    · exact Modulus v
    · exact Ruler v
    · have R := X v
      rw [prepackedWordTape_eq] at R
      exact R
    · have R := Y v
      rw [prepackedWordTape_eq] at R
      exact R
  · exact (macWidthThreeKeep width Ports bank out Keep a E).trans (Untouched a E)

set_option maxRecDepth 10000 in
/-- The measured three-ruler producer reaches an authenticated entry to the
original arithmetic kernel on the same board. In particular the output
ruler need not be present before the fanout. -/
private theorem macWidthPackReadyWith {k : Nat} (hk : 0<k) {Q : Type}
    (kernel : FixedBitMultitape Q (residentDenseTapeCount k)) (enter : Q)
    (width : ResidentTapeLanes 8 (residentDenseTapeCount k))
    (Ports : ∀ i v, width.address (macWidthFanPort 3 i v) =
      (residentDenseNumber k).symm (.inl (.inl (macWidthThreeLane i),v)))
    (bank : Fin (residentDenseTapeCount k) → Tape Bool)
    (modulus seed : List Bool) (xs ys : List (List Bool)) (count : Nat)
    (On : ∀ v, bank (width.address (macWidthFanPort 3 0 v)) = seedPlace ⟨[],modulus⟩ v)
    (Blank : ∀ i : Fin 4, i≠0 → ∀ v, bank (width.address (macWidthFanPort 3 i v))=seedPlace ⟨[],[]⟩ v)
    (Park : ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, width.select (denseLivePairAddr k i v)=none)
    (Inputs : ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, bank (denseLivePairAddr k i v) =
      seedPlace ⟨[],denseLivePairWord xs ys [] [] i⟩ v)
    (ShapeX : ∀ bits ∈ xs, bits.length=modulus.length)
    (ShapeY : ∀ bits ∈ ys, bits.length=modulus.length) (Pos : 0<modulus.length)
    (Untouched :
      let n := modulus.length
      let old := macLiveEntry k hk (residentOperandFields (radixPadded n xs) (radixPadded n ys)
        seed modulus (2*n) count n)
      ∀ a, ¬macWidthOwned k a → bank ((residentDenseNumber k).symm (macOldLift k a)) =
        old.2 ((residentPackedNumber k).symm a)) :
    let n := modulus.length
    let old := macLiveEntry k hk (residentOperandFields (radixPadded n xs) (radixPadded n ys)
      seed modulus (2*n) count n)
    let W := denseMACWidthInvokeFanout k 3 width kernel enter
    ∃ (j : ℕ) (out : Fin (residentDenseTapeCount k) → Tape Bool),
      j≤2*(n+1)+1+(residentDensePackingBudget n n xs.length ys.length+1) ∧
      W.run j (.inl .copy,bank)=(.inr (.compute enter),out) ∧
      residentTapeView (residentDenseInclusion k) (old.1,out)=old := by
  intro n old W
  obtain ⟨j,out,J,R,X,Y,V,U,K⟩ := mountedDenseMACWidthInvokeThree k width
    kernel enter bank modulus xs ys On Blank (Ports 0) (Ports 1) (Ports 2) (Ports 3)
    Park Inputs ShapeX ShapeY Pos
  exact ⟨j,out,J,R,mountedDenseMACWidthThreeEntry hk width Ports bank out _ _ seed modulus
    (2*n) count Untouched X Y V U K⟩

set_option maxRecDepth 10000 in
/-- The measured three-ruler producer reaches an authenticated entry to the
original arithmetic kernel on the same board. In particular the output
ruler need not be present before the fanout. -/
theorem mountedDenseMACWidthPackReady {k : Nat} (hk : 0<k) (Hk : 1<k)
    (width : ResidentTapeLanes 8 (residentDenseTapeCount k))
    (Ports : ∀ i v, width.address (macWidthFanPort 3 i v) =
      (residentDenseNumber k).symm (.inl (.inl (macWidthThreeLane i),v)))
    (bank : Fin (residentDenseTapeCount k) → Tape Bool)
    (modulus seed : List Bool) (xs ys : List (List Bool)) (count : Nat)
    (On : ∀ v, bank (width.address (macWidthFanPort 3 0 v)) = seedPlace ⟨[],modulus⟩ v)
    (Blank : ∀ i : Fin 4, i≠0 → ∀ v, bank (width.address (macWidthFanPort 3 i v))=seedPlace ⟨[],[]⟩ v)
    (Park : ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, width.select (denseLivePairAddr k i v)=none)
    (Inputs : ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, bank (denseLivePairAddr k i v) =
      seedPlace ⟨[],denseLivePairWord xs ys [] [] i⟩ v)
    (ShapeX : ∀ bits ∈ xs, bits.length=modulus.length)
    (ShapeY : ∀ bits ∈ ys, bits.length=modulus.length) (Pos : 0<modulus.length)
    (Untouched :
      let n := modulus.length
      let old := macLiveEntry k hk (residentOperandFields (radixPadded n xs) (radixPadded n ys)
        seed modulus (2*n) count n)
      ∀ a, ¬macWidthOwned k a → bank ((residentDenseNumber k).symm (macOldLift k a)) =
        old.2 ((residentPackedNumber k).symm a)) :
    let n := modulus.length
    let old := macLiveEntry k hk (residentOperandFields (radixPadded n xs) (radixPadded n ys)
      seed modulus (2*n) count n)
    let W := denseMACWidthInvokeFanout k 3 width (macLiveKernel k hk Hk) old.1
    ∃ (j : ℕ) (out : Fin (residentDenseTapeCount k) → Tape Bool),
      j≤2*(n+1)+1+(residentDensePackingBudget n n xs.length ys.length+1) ∧
      W.run j (.inl .copy,bank)=(.inr (.compute old.1),out) ∧
      residentTapeView (residentDenseInclusion k) (old.1,out)=old := by
  intro n old W
  exact macWidthPackReadyWith hk (macLiveKernel k hk Hk) old.1 width Ports bank
    modulus seed xs ys count On Blank Park Inputs ShapeX ShapeY Pos Untouched

private def macPackStop (n : Nat) : FixedBitMultitape Unit n :=
  ⟨inferInstance,fun _ _ => none⟩

/-- The existing bare two-operand packer, with a stationary compute stop.
The next caller can admit the actual arithmetic from the same packed bank. -/
def denseMACPackEntryOnly (k : Nat) :
    FixedBitMultitape (DenseInvokePhase Unit) (residentDenseTapeCount k) :=
  denseInvokeMultitape (residentDenseNumber k) (macDenseInvokeLeft k) (macDenseInvokeRight k)
    (macPackStop (residentDenseTapeCount k)) ()

/-- The arithmetic entry view of the actual two packing passes. The
nine-field image is only a comparison for the already prepared bank;
no ordinary wire is booted and no arithmetic step is executed. -/
theorem mountedDenseMACPackEntryOnly_ready_withRightSpent {k : Nat} (hk : 0<k)
    (bank : Fin (residentDenseTapeCount k) → Tape Bool)
    (xs ys : List (List Bool)) (seed div width pad : List Bool) (w count o : Nat)
    (On : ∀ j, bank j=(residentDenseLoadReadyAt k hk
      (denseFieldPayload xs.flatten ys.flatten seed div (List.replicate w false)
        (List.replicate count true) (List.replicate o false) width pad)).2 j.succ.succ)
    (ShapeX : ∀ bits ∈ xs, bits.length=width.length)
    (ShapeY : ∀ bits ∈ ys, bits.length=width.length) (Pos : 0<width.length) :
    let px := radixPadded pad.length xs
    let py := radixPadded pad.length ys
    let active := macLiveEntry k hk (residentOperandFields px py seed div w count o)
    ∃ (i : Nat) (packed : Fin (residentDenseTapeCount k) → Tape Bool),
      i≤residentDensePackingBudget width.length pad.length xs.length ys.length+1 ∧
      (denseMACPackEntryOnly k).runToHalt i (.pack (.left .choose),bank)=
        some (i,(.compute (),packed)) ∧
      residentTapeView (residentDenseInclusion k) (active.1,packed)=active ∧
      ∀ v, packed ((residentDenseNumber k).symm (.inl (.inl 18,v)))=
        prepackedWordTape ys.flatten.reverse [] v := by
  intro px py active
  let pay := denseFieldPayload xs.flatten ys.flatten seed div (List.replicate w false)
    (List.replicate count true) (List.replicate o false) width pad
  let img := (mac_origin CSLibDenseOperandPack
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldBankAt) k pay
  have B : bank=img := funext On
  have I : DenseLivePairInput k bank xs ys width pad := by
    rw [B]
    exact (mac_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldLivePairInputAt) k xs ys width pad
        seed div (List.replicate w false) (List.replicate count true) (List.replicate o false)
  obtain ⟨i,packed,T,Run,X,Y,_,_,Keep,Spent⟩ :=
    mountedLiveDenseInvokeAt_withRightSpent k (macPackStop (residentDenseTapeCount k)) ()
      bank xs ys width pad I ShapeX ShapeY Pos
  have Stopped : (denseMACPackEntryOnly k).step
      ((denseMACPackEntryOnly k).run i (.pack (.left .choose),bank))=none := by
    change (denseMACPackEntryOnly k).run i (.pack (.left .choose),bank)=(.compute (),packed) at Run
    rw [Run]
    rfl
  obtain ⟨j,J,Done⟩ := (denseMACPackEntryOnly k).runToHalt_of_run
    (.pack (.left .choose),bank) i Stopped
  change (denseMACPackEntryOnly k).run i (.pack (.left .choose),bank)=(.compute (),packed) at Run
  rw [Run] at Done
  have First := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel)
    (denseMACPackEntryOnly k) (.pack (.left .choose),bank) (.compute (),packed) i j Done
  refine ⟨j,packed,J.trans T,First,?_,Spent⟩
  apply mountedDenseReadyViewAt k hk xs.flatten ys.flatten seed div width pad px py w count o packed
    (wordBitMount ⟨[],px⟩) (wordBitMount ⟨[],py⟩)
    (fun v => (X v).trans (prepackedWordTape_eq [] px v))
    (fun v => (Y v).trans (prepackedWordTape_eq [] py v))
    (wordBitMount_view _) (wordBitMount_view _)
  intro a L R
  exact (Keep a L R).trans (congrFun B _)

/-- The legacy readback from the same stronger physical witness. -/
theorem mountedDenseMACPackEntryOnly_ready {k : Nat} (hk : 0<k)
    (bank : Fin (residentDenseTapeCount k) → Tape Bool)
    (xs ys : List (List Bool)) (seed div width pad : List Bool) (w count o : Nat)
    (On : ∀ j, bank j=(residentDenseLoadReadyAt k hk
      (denseFieldPayload xs.flatten ys.flatten seed div (List.replicate w false)
        (List.replicate count true) (List.replicate o false) width pad)).2 j.succ.succ)
    (ShapeX : ∀ bits ∈ xs, bits.length=width.length)
    (ShapeY : ∀ bits ∈ ys, bits.length=width.length) (Pos : 0<width.length) :
    let px := radixPadded pad.length xs
    let py := radixPadded pad.length ys
    let active := macLiveEntry k hk (residentOperandFields px py seed div w count o)
    ∃ (i : Nat) (packed : Fin (residentDenseTapeCount k) → Tape Bool),
      i≤residentDensePackingBudget width.length pad.length xs.length ys.length+1 ∧
      (denseMACPackEntryOnly k).runToHalt i (.pack (.left .choose),bank)=
        some (i,(.compute (),packed)) ∧
      residentTapeView (residentDenseInclusion k) (active.1,packed)=active := by
  dsimp only
  obtain ⟨i,packed,I,Run,Ready,_⟩ :=
    mountedDenseMACPackEntryOnly_ready_withRightSpent hk bank xs ys seed div width pad w count o
      On ShapeX ShapeY Pos
  exact ⟨i,packed,I,Run,Ready⟩

private def macPackAdmit : DenseMACUnframePhase ⊕ DenseInvokePhase Unit → Bool
  | .inr (.compute ()) => true
  | _ => false

/-- Pack both operands, then run cancellation, using only existing rows.
The stationary interface row transfers control, not tape contents. -/
def denseMACPackMonicCancellation {k N : Nat} (hk : 0<k) (Hk : 1<k)
    (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (width : ResidentTapeLanes 8 (residentDenseTapeCount k))
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none)
    (enter : ResidentControl k hk) :=
  macPaidThen (residentTapeMachine ambient (denseMACWidthInvokeFanout k 3 width
    (macPackStop (residentDenseTapeCount k)) ()))
    (denseMACLiveMonicCancellation hk Hk ambient unframe fold ParkSource) macPackAdmit (.inl enter)


private theorem macWidthThreeLaneInj : Function.Injective macWidthThreeLane := by decide

/-- The fixed physical width board: modulus, two packer rulers, output ruler.
Its addresses depend only on the chosen arity, not on the input. -/
def denseMACWidthThreePorts (k : Nat) : ResidentTapeLanes 8 (residentDenseTapeCount k) :=
  macStaticLanes (fun j =>
    let q := macWidthFanNumber 3 j
    (residentDenseNumber k).symm (.inl (.inl (macWidthThreeLane q.1),q.2))) (by
      intro i j H
      have E := Sum.inl.inj ((residentDenseNumber k).symm.injective H)
      apply (macWidthFanNumber 3).injective
      exact Prod.ext (macWidthThreeLaneInj (Sum.inl.inj (congrArg Prod.fst E))) (congrArg (fun z : ResidentDenseLane k × Bool => z.2) E))

theorem denseMACWidthThreePorts_exact (k : Nat) (i : Fin 4) (v : Bool) :
    (denseMACWidthThreePorts k).address (macWidthFanPort 3 i v) =
      (residentDenseNumber k).symm (.inl (.inl (macWidthThreeLane i),v)) := by
  change (let q := macWidthFanNumber 3 ((macWidthFanNumber 3).symm (i,v))
          (residentDenseNumber k).symm (.inl (.inl (macWidthThreeLane q.1),q.2))) = _
  rw [Equiv.apply_symm_apply]

private theorem macWidthThreePortsPark (k : Nat) (i : Fin 6) (A : i≠1) (B : i≠3) (v : Bool) :
    (denseMACWidthThreePorts k).select (denseLivePairAddr k i v)=none := by
  cases E : (denseMACWidthThreePorts k).select (denseLivePairAddr k i v) with
  | none => rfl
  | some j =>
    have H := (denseMACWidthThreePorts k).exactSelect _ _ E
    rw [←(macWidthFanNumber 3).symm_apply_apply j,show
      (macWidthFanNumber 3).symm ((macWidthFanNumber 3) j)=
        macWidthFanPort 3 ((macWidthFanNumber 3) j).1 ((macWidthFanNumber 3) j).2 from rfl,
      denseMACWidthThreePorts_exact] at H
    have V := congrArg Prod.fst (Sum.inl.inj ((residentDenseNumber k).symm.injective H))
    have Q := Sum.inl.inj V
    generalize ((macWidthFanNumber 3) j).1 = s at Q
    fin_cases i <;> fin_cases s <;> contradiction


private theorem macPaidThen_finish {Q R : Type} {N : Nat}
    (A : FixedBitMultitape Q N) (B : FixedBitMultitape R N) (admit : Q → Bool) (start : R)
    (initial : FixedBitMultitape.Config Q N) (dst : Fin N → Tape Bool)
    (u : FixedBitMultitape.Config R N) (j l : ℕ)
    (Enter : (macPaidThen A B admit start).run j (.inl initial.1,initial.2)=(.inr start,dst))
    (Done : B.runToHalt l (start,dst)=some (l,u)) :
    ∃ t≤j+l, (macPaidThen A B admit start).runToHalt t (.inl initial.1,initial.2)
      =some (t,(.inr u.1,u.2)) := by
  let M := macPaidThen A B admit start
  obtain ⟨RunB,StopB,_⟩ := B.runToHalt_spec _ _ _ _ Done
  let final := (Sum.inr (α := Q) u.1,u.2)
  have Both : M.run (j+l) (.inl initial.1,initial.2)=final := by
    rw [FixedBitMultitape.run_add,Enter]
    exact (macPaidThen_last A B admit start l (start,dst)).trans (by rw [RunB])
  have StopM : M.step final=none := by
    have H : B.transition u.1 (fun i => (u.2 i).head)=none := by
      cases C : B.transition u.1 (fun i => (u.2 i).head) with
      | none => rfl
      | some z => simp only [FixedBitMultitape.step,C,Option.map_some,reduceCtorEq] at StopB
    change (Option.map _ ((B.transition u.1 (fun i => (u.2 i).head)).map fun z => ((Sum.inr z.1),z.2)))=none
    rw [H]
    rfl
  obtain ⟨t,K,U⟩ := M.runToHalt_of_run (.inl initial.1,initial.2) (j+l) (Both.symm ▸ StopM)
  have Exact := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M (.inl initial.1,initial.2) _ _ t U
  rw [Both] at Exact
  exact ⟨t,K,Exact⟩

private def macUnframeLeadGate : DenseMACUnframePhase → Bool
  | .ready => true
  | _ => false

/-- Count/unframe the parked polynomial, then read the actual last
coefficient of the other polynomial. Both packed source heads return. -/
def denseMACUnframeLead {N : Nat} (U : ResidentTapeLanes 6 N) (L : ResidentTapeLanes 4 N) :
    FixedBitMultitape (DenseMACUnframePhase ⊕ DenseMACLeadPhase) N :=
  macPaidThen (residentTapeMachine U denseMACUnframe)
    (residentTapeMachine L denseMACLead) macUnframeLeadGate .seek

/-- Exact first paid operand producer. The scalar is read from the test,
not supplied to the controller. No arithmetic or second packed R is run. -/
theorem mountedDenseMACUnframeLead {p N : Nat} [Fact p.Prime]
    (U : ResidentTapeLanes 6 N) (L : ResidentTapeLanes 4 N) (bank : Fin N → Tape Bool)
    (rs pre : List (ZMod p)) (a : ZMod p)
    (R : ∀ v, bank (U.address (seedPort 0 v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients rs⟩ v)
    (Test : ∀ v, bank (L.address (macComparePort false v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (pre++[a])⟩ v)
    (BlankR : ∀ i : Fin 3, i≠0 → ∀ v, bank (U.address (seedPort i v))=seedPlace ⟨[],[]⟩ v)
    (BlankLead : ∀ v, bank (L.address (macComparePort true v))=seedPlace ⟨[],[]⟩ v)
    (UL : ∀ side v, U.select (L.address (macComparePort side v))=none)
    (LU : ∀ i v, L.select (U.address (seedPort i v))=none) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (t : Nat) (out : Fin N → Tape Bool),
      t≤2*(rs.length*(w+1)+1)+1+macLeadCost (PublicFactorInputCodec.paddedCoefficients pre).length w ∧
      (denseMACUnframeLead U L).runToHalt t (.inl .copy,bank)=some (t,(.inr .done,out)) ∧
      (∀ v, out (U.address (seedPort 1 v))=seedPlace
        ⟨[],rs.flatMap (fun x => canonicalBits w x.val)⟩ v) ∧
      (∀ v, out (U.address (seedPort 2 v))=seedPlace ⟨[],List.replicate rs.length true⟩ v) ∧
      (∀ v, out (L.address (macComparePort true v))=seedPlace ⟨[],canonicalBits w a.val⟩ v) ∧
      (∀ v, out (U.address (seedPort 0 v))=bank (U.address (seedPort 0 v))) ∧
      (∀ v, out (L.address (macComparePort false v))=bank (L.address (macComparePort false v))) ∧
      ∀ j, U.select j=none → L.select j=none → out j=bank j := by
  intro w
  let A := residentTapeMachine U denseMACUnframe
  let B := residentTapeMachine L denseMACLead
  let n := 2*(rs.length*(w+1)+1)
  let ell := macLeadCost (PublicFactorInputCodec.paddedCoefficients pre).length
    (canonicalBits w a.val).length
  let mid := A.run n (.copy,bank)
  let last := B.run ell (.seek,mid.2)
  obtain ⟨ATag,AStop,AR,AX,AC,AF⟩ := mountedDenseMACUnframe U bank [] rs R BlankR
  have Gate : macUnframeLeadGate mid.1=true :=
    (congrArg macUnframeLeadGate ATag).trans rfl
  obtain ⟨j,J,Enter⟩ := macPaidThen_first A B macUnframeLeadGate .seek
    (.copy,bank) mid n rfl AStop Gate
  obtain ⟨BTag,BStop,BTest,BS,BF⟩ := mountedDenseMACLeadCanonical L mid.2 pre a
    (fun v => (AF _ (UL false v)).trans (Test v))
    (fun v => (AF _ (UL true v)).trans (BlankLead v))
  change last.1=.done at BTag
  obtain ⟨l,K,BRun⟩ := B.runToHalt_of_run (.seek,mid.2) ell BStop
  have LeadRun := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel)
    B (.seek,mid.2) last ell l BRun
  obtain ⟨t,T,Run⟩ := macPaidThen_finish A B macUnframeLeadGate .seek
    (.copy,bank) mid.2 last j l Enter LeadRun
  have Time : t≤n+1+ell := by omega
  refine ⟨t,last.2,?_,?_,?_,?_,BS,?_,?_,?_⟩
  · simpa only [n,ell,canonicalBits_length] using Time
  · rw [BTag] at Run
    exact Run
  · intro v
    exact (BF _ (LU 1 v)).trans (AX v)
  · intro v
    exact (BF _ (LU 2 v)).trans (AC v)
  · intro v
    exact (BF _ (LU 0 v)).trans (AR v)
  · intro v
    exact (BTest v).trans (AF _ (UL false v))
  · intro j h g
    exact (BF j g).trans (AF j h)

open Polynomial in
/-- Measured same-board monic cancellation from mounted raw coefficients.
The fixed width board derives the address equations and packer noninterference. -/
theorem mountedDenseMACPackMonicCancellation {k p N : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (low high gs : List (ZMod p))
    (L : gs.length=high.length)
    (CanF : PublicFactorInputCodec.CanonicalDense (low++high))
    (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (Gm : (PublicFactorOutputCodec.ofDense gs).Monic)
    (Pos : 0<(PublicFactorOutputCodec.ofDense (low++high)).natDegree)
    (On : ∀ v, bank (ambient.address ((denseMACWidthThreePorts k).address (macWidthFanPort 3 0 v))) = seedPlace
      ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ v)
    (Blank : ∀ i : Fin 4, i≠0 → ∀ v,
      bank (ambient.address ((denseMACWidthThreePorts k).address (macWidthFanPort 3 i v)))=seedPlace ⟨[],[]⟩ v)
    (Inputs :
      let w := PublicNonmonicPowerIngress.mountedWidth p
      let F := PublicFactorOutputCodec.ofDense (low++high)
      let xs := gs.map fun b => canonicalBits w b.val
      let ys := [canonicalBits w (-F.leadingCoeff).val]
      ∀ i : Fin 6, i≠1 → i≠3 → ∀ v, bank (ambient.address (denseLivePairAddr k i v)) =
        seedPlace ⟨[],denseLivePairWord xs ys [] [] i⟩ v)
    (Untouched :
      let F := PublicFactorOutputCodec.ofDense (low++high)
      let active := macLiveCancellationEntry hk gs (-F.leadingCoeff)
      ∀ a, ¬macWidthOwned k a → bank (ambient.address ((residentDenseNumber k).symm (macOldLift k a))) =
        active.2 ((residentPackedNumber k).symm a))
    (Source : ∀ v, bank (unframe.address (seedPort 0 v))=macPackedTape
      ⟨(PublicFactorInputCodec.paddedCoefficients low).reverse,PublicFactorInputCodec.paddedCoefficients high⟩ v)
    (Raw : ∀ v, unframe.address (seedPort 1 v)=fold.words.address (macPort 1 v))
    (Count : ∀ v, unframe.address (seedPort 2 v)=fold.count v)
    (Product : ∀ v, fold.words.address (macPort 0 v)=
      ambient.address ((residentDenseNumber k).symm (.inl (.inl 14,v))))
    (Other : ∀ (i : Fin 6), i≠0 → ∀ v, bank (fold.words.address (macPort i v))=
      seedPlace (if i=2 then ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ else ⟨[],[]⟩) v)
    (BlankCount : ∀ v, bank (fold.count v)=seedPlace ⟨[],[]⟩ v)
    (CoreSource : ∀ v, ambient.select (unframe.address (seedPort 0 v))=none)
    (CoreCount : ∀ v, ambient.select (fold.count v)=none)
    (CoreWords : ∀ (i : Fin 6), i≠0 → ∀ v, ambient.select (fold.words.address (macPort i v))=none)
    (ParkWords : ∀ (i : Fin 6), i≠1 → ∀ v, unframe.select (fold.words.address (macPort i v))=none)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let F := PublicFactorOutputCodec.ofDense (low++high)
    let G := PublicFactorOutputCodec.ofDense gs
    let m := high.length
    let total := low.length+m
    let active := macLiveCancellationEntry hk gs (-F.leadingCoeff)
    let M := denseMACPackMonicCancellation hk Hk ambient (denseMACWidthThreePorts k) unframe fold ParkSource active.1
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        ((DenseMACUnframePhase ⊕ DenseInvokePhase Unit) ⊕
          (ResidentControl k hk ⊕ ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕
            DenseMACWritePhase) ⊕ PublicHigherDerivativeTrim.Phase))) N) (kept : List (ZMod p)),
      j≤2*(w+1)+1+(residentDensePackingBudget w w gs.length 1+1)+1+
        (residentOperandBudgetAt k ((2*w)*gs.length) (2*w) (2*w) w (2*w) gs.length w+1+
          (2*(m*(w+1)+1)+1+(m*(4*w+7)+m*w+2)+1+((2*w+4)*m+1)+1+(2*((w+1)*m)+3)+1+
            PublicRemainderDecision.tailCost w ((w+1)*total) total)) ∧
      M.runToHalt j (.inl (.inl .copy),bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr (.inr (.inr .tail))) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ out.1=.inr (.inr (.inr .done)))) ∧
      PublicFactorOutputCodec.ofDense kept=F-X^(F.natDegree-G.natDegree)*(G*C F.leadingCoeff) ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree ∧
      normalize (EuclideanDomain.gcd (PublicFactorOutputCodec.ofDense kept) G)=normalize (EuclideanDomain.gcd F G) ∧
      (∀ v, out.2 (unframe.address (seedPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      ∀ q, ambient.select q=none → unframe.select q=none → fold.words.select q=none →
        q≠fold.count false → q≠fold.count true → out.2 q=bank q := by
  let width := denseMACWidthThreePorts k
  have Ports := denseMACWidthThreePorts_exact k
  have Park := macWidthThreePortsPark k
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let F := PublicFactorOutputCodec.ofDense (low++high)
  let a := -F.leadingCoeff
  let active := macLiveCancellationEntry hk gs a
  let b := fun j => bank (ambient.address j)
  let xs := gs.map fun v => canonicalBits w v.val
  let ys := [canonicalBits w a.val]
  let div := canonicalBits w p
  let seed := canonicalBits (2*w) (2^(2*w)/p)
  let stop := macPackStop (residentDenseTapeCount k)
  let P := denseMACWidthInvokeFanout k 3 width stop ()
  let A := residentTapeMachine ambient P
  let B := denseMACLiveMonicCancellation hk Hk ambient unframe fold ParkSource
  let M := denseMACPackMonicCancellation hk Hk ambient width unframe fold ParkSource active.1
  have E : div.length=w := canonicalBits_length _ _
  have PosW : 0<w := Nat.zero_lt_succ _
  have X : ∀ bits ∈ xs, bits.length=div.length := by
    intro bits mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact (canonicalBits_length _ _).trans E.symm
  have Y : ∀ bits ∈ ys, bits.length=div.length := by
    intro bits mem
    have H := List.mem_singleton.mp mem
    rw [H]
    exact (canonicalBits_length _ _).trans E.symm
  have Prep :
      let old := macLiveEntry k hk (residentOperandFields (radixPadded div.length xs) (radixPadded div.length ys)
        seed div (2*div.length) gs.length div.length)
      ∀ c, ¬macWidthOwned k c → b ((residentDenseNumber k).symm (macOldLift k c)) =
        old.2 ((residentPackedNumber k).symm c) := by
    simp only [E]
    exact Untouched
  obtain ⟨j,out,J,Run,View⟩ := macWidthPackReadyWith hk stop () width Ports b div seed xs ys
    gs.length On Blank Park Inputs X Y (E.symm ▸ PosW) Prep
  let v := A.run j (.inl .copy,bank)
  obtain ⟨At,Keep⟩ := residentTapeRun ambient P (.inl .copy,bank) j
  have At' : residentTapeView ambient v=(.inr (.compute ()),out) := At.trans Run
  have Ready : v.1=.inr (.compute ()) := congrArg Prod.fst At'
  have Halt : A.step v=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      ambient P v (by rw [At']; rfl)
  have Ad : macPackAdmit v.1=true := by rw [Ready]; rfl
  obtain ⟨j',J',Enter⟩ := macPaidThen_first A B macPackAdmit (.inl active.1)
    (.inl .copy,bank) v j rfl Halt Ad
  have Tapes : (residentTapeView ambient (active.1,v.2)).2=out := congrArg Prod.snd At'
  have Input : residentTapeView (residentDenseInclusion k) (residentTapeView ambient (active.1,v.2))=active := by
    change residentTapeView (residentDenseInclusion k)
      (active.1,(residentTapeView ambient (active.1,v.2)).2)=active
    rw [Tapes]
    rw [E] at View
    exact View
  obtain ⟨l,u,kept,Cost,Done,Shape,Value,Drop,Gcd,Read,Parked⟩ := mountedDenseMACLiveMonicCancellation
    hk Hk ambient unframe fold v.2 low high gs L CanF CanG Gm Pos Input
    (fun z => (Keep _ (CoreSource z)).trans (Source z)) Raw Count Product
    (fun i h z => (Keep _ (CoreWords i h z)).trans (Other i h z))
    (fun z => (Keep _ (CoreCount z)).trans (BlankCount z)) CoreSource CoreCount CoreWords ParkWords ParkSource
  obtain ⟨t,K,Exact⟩ := macPaidThen_finish A B macPackAdmit (.inl active.1)
    (.inl .copy,bank) v.2 u j' l Enter Done
  refine ⟨t,(.inr u.1,u.2),kept,?_,Exact,?_,Value,Drop,Gcd,Read,?_⟩
  · have K' : j'≤2*(w+1)+1+(residentDensePackingBudget w w gs.length 1+1)+1 :=
      J'.trans (Nat.add_le_add_right (by
        simpa only [E,xs,List.length_map,ys,List.length_cons,List.length_nil,Nat.zero_add] using J) 1)
    exact K.trans (Nat.add_le_add K' Cost)
  · rcases Shape with ⟨X,Y⟩ | ⟨X,Y⟩
    · exact .inl ⟨X,congrArg Sum.inr Y⟩
    · exact .inr ⟨X,congrArg Sum.inr Y⟩
  · intro q ha hu hw h₀ h₁
    exact (Parked q ha hu hw h₀ h₁).trans (Keep q ha)

private def macNegReady : (DenseMACLeadPhase ⊕ MACAlignMode) ⊕ DenseMACNegPhase → Bool
  | .inr .ready => true
  | _ => false

private def macAheadPark {N : Nat} (capture align neg : ResidentTapeLanes 4 N) (j : Fin N) : Prop :=
  capture.select j=none ∧ align.select j=none ∧ neg.select j=none

/-- A single paid route: capture and negate, align, then pack and cancel.
The resident arithmetic and the alignment use the original ambient bank. -/
def denseMACCapturedMonicCancellation {k N : Nat} (hk : 0<k) (Hk : 1<k)
    (capture align neg : ResidentTapeLanes 4 N)
    (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none)
    (enter : ResidentControl k hk) :=
  macPaidThen (denseMACLeadAlignNeg capture align neg)
    (denseMACPackMonicCancellation hk Hk ambient (denseMACWidthThreePorts k) unframe fold ParkSource enter)
    macNegReady (.inl (.inl .copy))


/-- The measured cap of the captured monic-cancellation step. The three
lengths at the front are actual packed-word lengths; no tape compilation
or repeated Euclidean step is included. -/
def macCapturedCancellationClock (k w lo nx ng m total : Nat) : Nat :=
  macLeadCost lo w+1+PublicRemainderCancel.alignCost nx ng+1+(w+1+(w+1))+1+
    (2*(w+1)+1+(residentDensePackingBudget w w m 1+1)+1+
      (residentOperandBudgetAt k ((2*w)*m) (2*w) (2*w) w (2*w) m w+1+
        (2*(m*(w+1)+1)+1+(m*(4*w+7)+m*w+2)+1+((2*w+4)*m+1)+1+
          (2*((w+1)*m)+3)+1+PublicRemainderDecision.tailCost w ((w+1)*total) total)))

set_option maxHeartbeats 1500000 in
/-- Reduce the complete measured one-step cap to the existing fixed-arity
dense product bucket, plus linear scans bounded by the same bucket. -/
theorem macCapturedCancellationClock_le_bucket {k w lo nx ng m total : Nat}
    (K : 2≤k) (W : 0<w) (M : 0<m) (Fit : m≤total)
    (Lo : lo≤(w+1)*total) (X : nx≤(w+1)*total) (G : ng≤(w+1)*total) :
    let N := (2*w)*total
    let h := Nat.clog k (2*N+1)
    macCapturedCancellationClock k w lo nx ng m total ≤
      (residentDenseSourceCoefficientAt k+80)*(toomPointCount k)^h := by
  intro N h
  let d := m-1
  have E : d+1=m := by dsimp [d]; omega
  have Q : 1≤w+w := by omega
  have Q' : w≤w+w := by omega
  have Seed : 2*w≤(2*(w+w))*(d+0+1) := by
    rw [Nat.add_zero,E]
    have H := Nat.mul_le_mul_left (2*(w+w)) (show 1≤m by omega)
    simp only [Nat.mul_one] at H
    omega
  have Mod : w≤(d+0+1)*(w+w) := by
    rw [Nat.add_zero,E]
    have H := Nat.mul_le_mul_right (w+w) (show 1≤m by omega)
    simp only [Nat.one_mul] at H
    omega
  have Source := residentDenseSourceClockAt_le_bucket K Q (Nat.zero_le d) Q' Seed Mod
  dsimp only at Source
  rw [Nat.add_zero,E,←two_mul] at Source
  have Time : (Nat.clog k (2*(m*(2*w))+1)) ≤ h := by
    apply Nat.clog_mono_right
    dsimp only [N]
    rw [Nat.mul_comm m (2*w)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2*w) Fit)) 1
  have Pow : (toomPointCount k)^(Nat.clog k (2*(m*(2*w))+1)) ≤ (toomPointCount k)^h :=
    Nat.pow_le_pow_right (by unfold toomPointCount; omega) Time
  have Src : residentDenseSourceClockAt k w w w d 0 (2*w) w≤
      residentDenseSourceCoefficientAt k*(toomPointCount k)^h :=
    Source.trans (Nat.mul_le_mul_left _ Pow)
  have Product :
      residentDensePackingBudget w w m 1+residentOperandBudgetAt k ((2*w)*m) (2*w) (2*w) w (2*w) m w
        ≤ residentDenseSourceClockAt k w w w d 0 (2*w) w := by
    unfold residentDenseSourceClockAt
    simp only [Nat.add_zero, E, ←two_mul,Nat.zero_add,Nat.mul_one]
    omega
  have Shell :
      macCapturedCancellationClock k w lo nx ng m total ≤
        residentDensePackingBudget w w m 1+residentOperandBudgetAt k ((2*w)*m) (2*w) (2*w) w (2*w) m w+
        80*(2*N+1) := by
    have H₁ := Nat.mul_le_mul_left w Fit
    have H₂ := Nat.mul_le_mul_right total (show 1≤w by omega)
    have H₃ := Nat.mul_le_mul_left w (show 1≤total by omega)
    simp only [Nat.one_mul,Nat.mul_one] at H₂ H₃
    unfold macCapturedCancellationClock macLeadCost PublicRemainderCancel.alignCost
      PublicRemainderDecision.tailCost PublicHigherDerivativeTrim.zeroCost
    dsimp only [N]
    nlinarith only [H₁,H₂,H₃,Lo,X,G,Fit]
  have B : 2*N+1≤(toomPointCount k)^h :=
    (Nat.le_pow_clog (show 1<k by omega) _).trans
      (Nat.pow_le_pow_left (by unfold toomPointCount; omega : k≤toomPointCount k) _)
  rw [Nat.add_mul]
  exact Shell.trans (Nat.add_le_add (Product.trans Src) (Nat.mul_le_mul_left _ B))

/-- For any positive exponent slack, one fixed arity bounds the physical
source rows of this cancellation step. The arity is input independent. -/
theorem macCapturedCancellationClock_uniform_epsilon (ε : ℝ) (Eps : 0<ε) :
    ∃ k : Nat, 2≤k ∧ ∃ cap : ℝ,
      ∀ {w lo nx ng m total : Nat}, 0<w → 0<m → m≤total →
        lo≤(w+1)*total → nx≤(w+1)*total → ng≤(w+1)*total →
        (macCapturedCancellationClock k w lo nx ng m total : ℝ) ≤
          cap*(2*((2*w)*total)+1 : Nat)^(1+ε) := by
  let δ := ε/2
  have D0 : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨k,K,G⟩ :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseChooseArity) δ D0
  let c := (residentDenseSourceCoefficientAt k+80 : Nat)
  refine ⟨k,K,(c:ℝ)*((toomPointCount k:ℝ)*(2+1/(δ*Real.log k))),?_⟩
  intro w lo nx ng m total W M Fit Lo X Ng
  let B := 2*((2*w)*total)+1
  let h := Nat.clog k B
  have B0 : 1≤B := by dsimp only [B]; omega
  have Lift :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseBucketPower) K B0 D0 G
  have U : (macCapturedCancellationClock k w lo nx ng m total : ℝ) ≤
      (c:ℝ)*(toomPointCount k:ℝ)^h := by
    exact_mod_cast (macCapturedCancellationClock_le_bucket K W M Fit Lo X Ng)
  have S : 1+ε=1+2*δ := by dsimp only [δ]; ring
  change _ ≤ (c:ℝ)*((toomPointCount k:ℝ)*(2+1/(δ*Real.log k)))*(B:ℝ)^(1+ε)
  rw [S]
  calc
    _ ≤ _ := U
    _ ≤ (c:ℝ)*((toomPointCount k:ℝ)^h*((h:ℝ)+1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_mul_of_one_le_right (by positivity) (by linarith [Nat.cast_nonneg (α:=ℝ) h])
    _ ≤ _ := (mul_le_mul_of_nonneg_left Lift (by positivity)).trans_eq (by ring)

open Polynomial in
/-- The arithmetic consumes the actual captured negative leading coefficient
and aligned suffix. The raw divisor and reciprocal seed remain caller data. -/
theorem mountedDenseMACCapturedMonicCancellation {k p N : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (capture align neg : ResidentTapeLanes 4 N)
    (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (unframe : ResidentTapeLanes 6 N) (fold : DenseMACFoldPorts N) (bank : Fin N → Tape Bool)
    (pre : List (ZMod p)) (a : ZMod p) (gs : List (ZMod p)) (ha : a≠0)
    (CanG : PublicFactorInputCodec.CanonicalDense gs) (Gm : (PublicFactorOutputCodec.ofDense gs).Monic)
    (Pos : 0<(PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (degree : (PublicFactorOutputCodec.ofDense gs).natDegree ≤
      (PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (AtX : ∀ lane, bank (capture.address (macComparePort false lane)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (pre++[a])⟩ lane)
    (Blank : ∀ lane, bank (capture.address (macComparePort true lane)) = seedPlace ⟨[],[]⟩ lane)
    (AtY : ∀ lane, bank (align.address (macComparePort true lane)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ lane)
    (SameX : ∀ lane, align.address (macComparePort false lane)=capture.address (macComparePort false lane))
    (ParkY : ∀ lane, capture.select (align.address (macComparePort true lane))=none)
    (ParkLead : ∀ lane, align.select (capture.address (macComparePort true lane))=none)
    (SameLead : ∀ lane, neg.address (macComparePort true lane)=capture.address (macComparePort true lane))
    (ParkPoly : ∀ side lane, neg.select (align.address (macComparePort side lane))=none)
    (AtMod : ∀ lane, bank (neg.address (macComparePort false lane)) =
      seedPlace ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ lane)
    (ParkModC : ∀ lane, capture.select (neg.address (macComparePort false lane))=none)
    (ParkModA : ∀ lane, align.select (neg.address (macComparePort false lane))=none)
    (SameTarget : ∀ v, unframe.address (seedPort 0 v)=align.address (macComparePort false v))
    (SameScalar : ∀ v, ambient.address (denseLivePairAddr k 4 v)=capture.address (macComparePort true v))
    (SameMod : ∀ v, ambient.address ((denseMACWidthThreePorts k).address (macWidthFanPort 3 0 v))=
      neg.address (macComparePort false v))
    (Rulers :
      ∀ i : Fin 4, i≠0 → ∀ v,
        let q := ambient.address ((denseMACWidthThreePorts k).address (macWidthFanPort 3 i v))
        macAheadPark capture align neg q ∧ bank q=seedPlace ⟨[],[]⟩ v)
    (PackInputs :
      let w := PublicNonmonicPowerIngress.mountedWidth p
      let xs := gs.map fun b => canonicalBits w b.val
      ∀ i : Fin 6, i≠1 → i≠3 → i≠4 → ∀ v,
        let q := ambient.address (denseLivePairAddr k i v)
        macAheadPark capture align neg q ∧ bank q=seedPlace ⟨[],denseLivePairWord xs [] [] [] i⟩ v)
    (Untouched :
      let active := macLiveCancellationEntry hk gs (-a)
      ∀ c, ¬macWidthOwned k c →
        let q := ambient.address ((residentDenseNumber k).symm (macOldLift k c))
        macAheadPark capture align neg q ∧ bank q=active.2 ((residentPackedNumber k).symm c))
    (Raw : ∀ v, unframe.address (seedPort 1 v)=fold.words.address (macPort 1 v))
    (Count : ∀ v, unframe.address (seedPort 2 v)=fold.count v)
    (Product : ∀ v, fold.words.address (macPort 0 v)=
      ambient.address ((residentDenseNumber k).symm (.inl (.inl 14,v))))
    (Other : ∀ (i : Fin 6), i≠0 → ∀ v, bank (fold.words.address (macPort i v))=
      seedPlace (if i=2 then ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ else ⟨[],[]⟩) v)
    (FoldPark : ∀ i : Fin 6, i≠0 → ∀ v,
      macAheadPark capture align neg (fold.words.address (macPort i v)))
    (CountPark : ∀ v, macAheadPark capture align neg (fold.count v))
    (BlankCount : ∀ v, bank (fold.count v)=seedPlace ⟨[],[]⟩ v)
    (CoreSource : ∀ v, ambient.select (unframe.address (seedPort 0 v))=none)
    (CoreCount : ∀ v, ambient.select (fold.count v)=none)
    (CoreWords : ∀ (i : Fin 6), i≠0 → ∀ v, ambient.select (fold.words.address (macPort i v))=none)
    (ParkWords : ∀ (i : Fin 6), i≠1 → ∀ v, unframe.select (fold.words.address (macPort i v))=none)
    (ParkSource : ∀ v, fold.words.select (unframe.address (seedPort 0 v))=none)
    (DivisorPark : ∀ v,
      let q := align.address (macComparePort true v)
      ambient.select q=none ∧ unframe.select q=none ∧ fold.words.select q=none ∧
        q≠fold.count false ∧ q≠fold.count true) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let x := pre++[a]
    let F := PublicFactorOutputCodec.ofDense x
    let G := PublicFactorOutputCodec.ofDense gs
    let m := gs.length
    let total := x.length
    let active := macLiveCancellationEntry hk gs (-a)
    let M := denseMACCapturedMonicCancellation hk Hk capture align neg ambient unframe fold ParkSource active.1
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        (((DenseMACLeadPhase ⊕ MACAlignMode) ⊕ DenseMACNegPhase) ⊕
          ((DenseMACUnframePhase ⊕ DenseInvokePhase Unit) ⊕
            (ResidentControl k hk ⊕ ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕
              DenseMACWritePhase) ⊕ PublicHigherDerivativeTrim.Phase)))) N) (kept : List (ZMod p)),
      j≤macCapturedCancellationClock k w
        (PublicFactorInputCodec.paddedCoefficients pre).length
        (PublicFactorInputCodec.paddedCoefficients x).length
        (PublicFactorInputCodec.paddedCoefficients gs).length m total ∧
      j≤(residentDenseSourceCoefficientAt k+80)*(toomPointCount k)^(Nat.clog k (2*((2*w)*total)+1)) ∧
      M.runToHalt j (.inl (.inl (.inl .seek)),bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr (.inr (.inr (.inr .tail)))) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ out.1=.inr (.inr (.inr (.inr .done))))) ∧
      PublicFactorOutputCodec.ofDense kept=F-X^(F.natDegree-G.natDegree)*(G*C F.leadingCoeff) ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree ∧
      normalize (EuclideanDomain.gcd (PublicFactorOutputCodec.ofDense kept) G)=normalize (EuclideanDomain.gcd F G) ∧
      (∀ v, out.2 (unframe.address (seedPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      ∀ v, out.2 (align.address (macComparePort true v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v := by
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let x := pre++[a]
  let low := x.take (x.length-gs.length)
  let high := x.drop (x.length-gs.length)
  let F := PublicFactorOutputCodec.ofDense x
  let active := macLiveCancellationEntry hk gs (-a)
  let A := denseMACLeadAlignNeg capture align neg
  let B := denseMACPackMonicCancellation hk Hk ambient (denseMACWidthThreePorts k) unframe fold ParkSource active.1
  obtain ⟨i,z,I,Run,Stop,Ready,Poly,Scalar,Mod,High,Join,CanX,Lead,Park⟩ :=
    mountedDenseMACLeadAlignNeg capture align neg bank pre a gs ha CanG degree
      AtX Blank AtY SameX ParkY ParkLead SameLead ParkPoly AtMod ParkModC ParkModA
  have E : low++high=x := Join
  have L : gs.length=high.length := High.symm
  have Leading : (PublicFactorOutputCodec.ofDense (low++high)).leadingCoeff=a := by rw [E]; exact Lead
  have Keep (q) (h : macAheadPark capture align neg q) : z.2 q=bank q :=
    Park q h.1 h.2.1 h.2.2
  have Source : ∀ v, z.2 (unframe.address (seedPort 0 v))=macPackedTape
      ⟨(PublicFactorInputCodec.paddedCoefficients low).reverse,PublicFactorInputCodec.paddedCoefficients high⟩ v := by
    intro v
    rw [SameTarget]
    exact Poly false v
  have On : ∀ v, z.2 (ambient.address ((denseMACWidthThreePorts k).address (macWidthFanPort 3 0 v)))=
      seedPlace ⟨[],canonicalBits w p⟩ v := by
    intro v
    rw [SameMod,Mod]
    exact AtMod v
  have Rul i h v := (Keep _ (Rulers i h v).1).trans (Rulers i h v).2
  have Xs : ∀ (i : Fin 6), i≠1 → i≠3 → ∀ v, z.2 (ambient.address (denseLivePairAddr k i v))=
      seedPlace ⟨[],denseLivePairWord (gs.map fun b => canonicalBits w b.val)
        [canonicalBits w (-(PublicFactorOutputCodec.ofDense (low++high)).leadingCoeff).val] [] [] i⟩ v := by
    intro i hi hj v
    rw [Leading]
    by_cases h : i=4
    · subst i
      rw [SameScalar]
      change _ = seedPlace ⟨[],canonicalBits w (-a).val ++ []⟩ v
      rw [List.append_nil]
      exact Scalar v
    · have R := (Keep _ (PackInputs i hi hj h v).1).trans (PackInputs i hi hj h v).2
      fin_cases i <;> first | contradiction | exact R
  have Un : ∀ c, ¬macWidthOwned k c → z.2 (ambient.address ((residentDenseNumber k).symm (macOldLift k c))) =
      (macLiveCancellationEntry hk gs (-(PublicFactorOutputCodec.ofDense (low++high)).leadingCoeff)).2
        ((residentPackedNumber k).symm c) := by
    intro c h
    rw [Leading]
    exact (Keep _ (Untouched c h).1).trans (Untouched c h).2
  obtain ⟨l,u,kept,Cost,Done,Shape,Value,Drop,Gcd,Read,Parked⟩ := mountedDenseMACPackMonicCancellation
    hk Hk ambient unframe fold z.2 low high gs L (E.symm ▸ CanX) CanG Gm (E.symm ▸ Pos)
    On Rul Xs Un Source Raw Count Product
    (fun t h v => (Keep _ (FoldPark t h v)).trans (Other t h v))
    (fun v => (Keep _ (CountPark v)).trans (BlankCount v)) CoreSource CoreCount CoreWords ParkWords ParkSource
  have Done' : B.runToHalt l (.inl (.inl .copy),z.2)=some (l,u) := by
    rw [Leading] at Done
    exact Done
  have Ad : macNegReady z.1=true := by rw [Ready]; rfl
  obtain ⟨i',I',Enter⟩ := macPaidThen_first A B macNegReady (.inl (.inl .copy))
    (.inl (.inl .seek),bank) z i Run Stop Ad
  obtain ⟨t,T,Exact⟩ := macPaidThen_finish A B macNegReady (.inl (.inl .copy))
    (.inl (.inl .seek),bank) z.2 u i' l Enter Done'
  have Size : low.length+high.length=x.length := by
    rw [←List.length_append,E]
  rw [Size,←L] at Cost
  rw [E] at Value Drop Gcd
  have Measured : t≤macCapturedCancellationClock k w
        (PublicFactorInputCodec.paddedCoefficients pre).length
        (PublicFactorInputCodec.paddedCoefficients x).length
        (PublicFactorInputCodec.paddedCoefficients gs).length gs.length x.length :=
    T.trans (Nat.add_le_add (I'.trans (Nat.add_le_add_right I 1)) Cost)
  have GPos : 0<gs.length := by rcases CanG with h|h <;> omega
  have Fit : gs.length≤x.length := by rw [L,←Size]; omega
  have Lo : (PublicFactorInputCodec.paddedCoefficients pre).length≤(w+1)*x.length := by
    rw [macComparePaddedLength]
    apply Nat.mul_le_mul_left
    simp [x]
  have Xu : (PublicFactorInputCodec.paddedCoefficients x).length≤(w+1)*x.length := by
    rw [macComparePaddedLength]
    rfl
  have Gu : (PublicFactorInputCodec.paddedCoefficients gs).length≤(w+1)*x.length := by
    rw [macComparePaddedLength]
    exact Nat.mul_le_mul_left _ Fit
  have Bucket := Measured.trans (macCapturedCancellationClock_le_bucket (by omega : 2≤k)
    (Nat.zero_lt_succ _) GPos Fit Lo Xu Gu)
  refine ⟨t,(.inr u.1,u.2),kept,Measured,Bucket,Exact,?_,Value,Drop,Gcd,Read,?_⟩
  · rcases Shape with ⟨h,J⟩|⟨h,J⟩
    · exact .inl ⟨h,congrArg Sum.inr J⟩
    · exact .inr ⟨h,congrArg Sum.inr J⟩
  · intro v
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := DivisorPark v
    exact (Parked _ h₁ h₂ h₃ h₄ h₅).trans (Poly true v)


private abbrev MacCaptureRole := Fin 21 ⊕ Fin 8

private def macCaptureOutsideNumber : Fin 16 ≃ Fin 8 × Bool :=
  (finProdFinEquiv : Fin 8 × Fin 2 ≃ Fin (8*2)).symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

private def macCaptureAddress (k : Nat) (a : MacCaptureRole × Bool) :
    Fin (residentDenseTapeCount k+16) :=
  match a.1 with
  | .inl r => ((residentDenseNumber k).symm (.inl (.inl r,a.2))).castAdd 16
  | .inr r => (macCaptureOutsideNumber.symm (r,a.2)).natAdd (residentDenseTapeCount k)

private theorem macCaptureAddressInj (k : Nat) : Function.Injective (macCaptureAddress k) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ H
  rcases a with a|a <;> rcases b with b|b
  · have V := congrArg Fin.val H
    have E : (((.inl a : ResidentDenseLane k),u))=(.inl b,v) :=
      Sum.inl.inj ((residentDenseNumber k).symm.injective (Fin.ext V))
    have R : (a,u)=(b,v) :=
      Prod.ext (Sum.inl.inj (congrArg Prod.fst E)) (congrArg (fun z : ResidentDenseLane k × Bool => z.2) E)
    exact congrArg (fun z : Fin 21 × Bool => (Sum.inl z.1,z.2)) R
  · have V := congrArg Fin.val H
    change ((residentDenseNumber k).symm (.inl (.inl a,u))).val =
      residentDenseTapeCount k+(macCaptureOutsideNumber.symm (b,v)).val at V
    have B := ((residentDenseNumber k).symm (.inl (.inl a,u))).isLt
    omega
  · have V := congrArg Fin.val H
    change residentDenseTapeCount k+(macCaptureOutsideNumber.symm (a,u)).val =
      ((residentDenseNumber k).symm (.inl (.inl b,v))).val at V
    have B := ((residentDenseNumber k).symm (.inl (.inl b,v))).isLt
    omega
  · have V := congrArg Fin.val H
    change residentDenseTapeCount k+(macCaptureOutsideNumber.symm (a,u)).val =
      residentDenseTapeCount k+(macCaptureOutsideNumber.symm (b,v)).val at V
    have E : (a,u)=(b,v) := macCaptureOutsideNumber.symm.injective (Fin.ext (Nat.add_left_cancel V))
    exact congrArg (fun z : Fin 8 × Bool => (Sum.inr z.1,z.2)) E

private def macCaptureLanes {I : Type} {m : Nat} (k : Nat) (index : Fin m ≃ I × Bool)
    (role : I → MacCaptureRole) (Inj : Function.Injective role) :
    ResidentTapeLanes m (residentDenseTapeCount k+16) :=
  macStaticLanes (fun j => macCaptureAddress k (role (index j).1,(index j).2)) (by
    intro i j H
    have E := macCaptureAddressInj k H
    apply index.injective
    exact Prod.ext (Inj (congrArg Prod.fst E)) (congrArg (fun p : MacCaptureRole × Bool => p.2) E))

private theorem macCaptureLanes_address {I : Type} {m : Nat} (k : Nat)
    (index : Fin m ≃ I × Bool) (role : I → MacCaptureRole) (Inj : Function.Injective role) (i : I) (v : Bool) :
    (macCaptureLanes k index role Inj).address (index.symm (i,v))=macCaptureAddress k (role i,v) := by
  change macCaptureAddress k (role (index (index.symm (i,v))).1,(index (index.symm (i,v))).2)=_
  rw [Equiv.apply_symm_apply]

private theorem macCaptureLanes_park {I : Type} {m : Nat} (k : Nat)
    (index : Fin m ≃ I × Bool) (role : I → MacCaptureRole) (Inj : Function.Injective role)
    (r : MacCaptureRole) (v : Bool) (Avoid : ∀ i, role i≠r) :
    (macCaptureLanes k index role Inj).select (macCaptureAddress k (r,v))=none := by
  cases E : (macCaptureLanes k index role Inj).select (macCaptureAddress k (r,v)) with
  | none => rfl
  | some j =>
    have H := (macCaptureLanes k index role Inj).exactSelect _ _ E
    apply False.elim
    apply Avoid (index j).1
    exact congrArg Prod.fst (macCaptureAddressInj k H)

private def macFixedCaptureRole (i : Bool) : MacCaptureRole :=
  if i then .inl 18 else .inr 0
private def macFixedAlignRole (i : Bool) : MacCaptureRole :=
  if i then .inr 1 else .inr 0
private def macFixedNegRole (i : Bool) : MacCaptureRole :=
  if i then .inl 18 else .inl 7

/-- All three prefixes use the same physical pair addresses. In
particular, the leading-word register is the raw scalar lane. -/
def denseMACFixedCaptureLanes (k : Nat) :=
  macCaptureLanes k macCompareLane macFixedCaptureRole (by decide)
def denseMACFixedAlignLanes (k : Nat) :=
  macCaptureLanes k macCompareLane macFixedAlignRole (by decide)
def denseMACFixedNegLanes (k : Nat) :=
  macCaptureLanes k macCompareLane macFixedNegRole (by decide)

theorem denseMACFixedCaptureLinks (k : Nat) :
    (∀ v, (denseMACFixedAlignLanes k).address (macComparePort false v)=
      (denseMACFixedCaptureLanes k).address (macComparePort false v)) ∧
    (∀ v, (denseMACFixedNegLanes k).address (macComparePort true v)=
      (denseMACFixedCaptureLanes k).address (macComparePort true v)) ∧
    (∀ v, (denseMACFixedCaptureLanes k).address (macComparePort true v)=
      (denseLivePairAddr k 4 v).castAdd 16) ∧
    ∀ v, (denseMACFixedNegLanes k).address (macComparePort false v)=
      ((denseMACWidthThreePorts k).address (macWidthFanPort 3 0 v)).castAdd 16 := by
  simp only [denseMACFixedCaptureLanes,denseMACFixedAlignLanes,denseMACFixedNegLanes,macComparePort,
    macCaptureLanes_address,denseMACWidthThreePorts_exact]
  exact ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem denseMACFixedCaptureParking (k : Nat) :
    (∀ v, (denseMACFixedCaptureLanes k).select ((denseMACFixedAlignLanes k).address
      (macComparePort true v))=none) ∧
    (∀ v, (denseMACFixedAlignLanes k).select ((denseMACFixedCaptureLanes k).address
      (macComparePort true v))=none) ∧
    (∀ side v, (denseMACFixedNegLanes k).select ((denseMACFixedAlignLanes k).address
      (macComparePort side v))=none) ∧
    (∀ v, (denseMACFixedCaptureLanes k).select ((denseMACFixedNegLanes k).address
      (macComparePort false v))=none) ∧
    ∀ v, (denseMACFixedAlignLanes k).select ((denseMACFixedNegLanes k).address
      (macComparePort false v))=none := by
  simp only [denseMACFixedCaptureLanes,denseMACFixedAlignLanes,denseMACFixedNegLanes,macComparePort,
    macCaptureLanes_address]
  refine ⟨fun v => macCaptureLanes_park _ _ _ _ _ v (by decide),
    fun v => macCaptureLanes_park _ _ _ _ _ v (by decide),?_,
    fun v => macCaptureLanes_park _ _ _ _ _ v (by decide),
    fun v => macCaptureLanes_park _ _ _ _ _ v (by decide)⟩
  intro side v
  cases side <;> exact macCaptureLanes_park _ _ _ _ _ v (by decide)

/-- The arithmetic core occupies the initial segment of the ambient tape
indices; the outer target, divisor, fold workspace and counter follow it. -/
def denseMACFixedResidualCore (k : Nat) :
    ResidentTapeLanes (residentDenseTapeCount k) (residentDenseTapeCount k+16) :=
  macStaticLanes (fun j => j.castAdd 16) (by intro i j E; exact Fin.ext (congrArg (fun q : Fin (residentDenseTapeCount k+16) => q.val) E))

private theorem macCaptureCoreAway (k : Nat) (r : Fin 8) (v : Bool) :
    (denseMACFixedResidualCore k).select (macCaptureAddress k (.inr r,v))=none := by
  cases E : (denseMACFixedResidualCore k).select (macCaptureAddress k (.inr r,v)) with
  | none => rfl
  | some j =>
    have H := (denseMACFixedResidualCore k).exactSelect _ _ E
    have V := congrArg Fin.val H
    change j.val=residentDenseTapeCount k+(macCaptureOutsideNumber.symm (r,v)).val at V
    have J := j.isLt
    omega

private def macFixedFoldRole (i : Fin 6) : MacCaptureRole :=
  (![.inl 14,.inr 2,.inr 3,.inr 4,.inr 5,.inr 6] : Fin 6 → MacCaptureRole) i
private def macFixedUnframeRole (i : Fin 3) : MacCaptureRole :=
  (![.inr 0,.inr 2,.inr 7] : Fin 3 → MacCaptureRole) i

def denseMACFixedResidualFold (k : Nat) : DenseMACFoldPorts (residentDenseTapeCount k+16) where
  words := macCaptureLanes k macNumber macFixedFoldRole (by decide)
  count := ⟨fun v => macCaptureAddress k (.inr 7,v),fun _ _ H =>
    congrArg Prod.snd (macCaptureAddressInj k H)⟩
  away v := macCaptureLanes_park k macNumber macFixedFoldRole (by decide) (.inr 7) v (by decide)

def denseMACFixedResidualUnframe (k : Nat) : ResidentTapeLanes 6 (residentDenseTapeCount k+16) :=
  macCaptureLanes k frameNumber macFixedUnframeRole (by decide)

theorem denseMACFixedResidualLinks (k : Nat) :
    let core := denseMACFixedResidualCore k
    let unframe := denseMACFixedResidualUnframe k
    let fold := denseMACFixedResidualFold k
    (∀ v, unframe.address (seedPort 0 v)=(denseMACFixedAlignLanes k).address (macComparePort false v)) ∧
    (∀ v, unframe.address (seedPort 1 v)=fold.words.address (macPort 1 v)) ∧
    (∀ v, unframe.address (seedPort 2 v)=fold.count v) ∧
    (∀ v, fold.words.address (macPort 0 v)=core.address ((residentDenseNumber k).symm (.inl (.inl 14,v)))) ∧
    (∀ v, fold.words.select (unframe.address (seedPort 0 v))=none) ∧
    (∀ v, core.select (unframe.address (seedPort 0 v))=none) ∧
    (∀ v, core.select (fold.count v)=none) ∧
    (∀ (i : Fin 6), i≠0 → ∀ v, core.select (fold.words.address (macPort i v))=none) ∧
    ∀ (i : Fin 6), i≠1 → ∀ v, unframe.select (fold.words.address (macPort i v))=none := by
  simp only [denseMACFixedResidualUnframe,denseMACFixedResidualFold,denseMACFixedAlignLanes,
    macComparePort,show macPort=(fun i v => macNumber.symm (i,v)) from rfl,
    show seedPort=(fun i v => frameNumber.symm (i,v)) from rfl,macCaptureLanes_address]
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_,?_⟩
  · intro v
    exact macCaptureLanes_park k macNumber macFixedFoldRole (by decide) (.inr 0) v (by decide)
  · exact macCaptureCoreAway k 0
  · exact macCaptureCoreAway k 7
  · intro i h v
    fin_cases i <;> first | contradiction | exact macCaptureCoreAway k _ v
  · intro i h v
    fin_cases i <;> first | contradiction | exact (macCaptureLanes_park k frameNumber macFixedUnframeRole (by decide) _ v (by decide))


private theorem macCaptureLanes_parkCore {I : Type} {m : Nat} (k : Nat)
    (index : Fin m ≃ I × Bool) (role : I → MacCaptureRole) (Inj : Function.Injective role)
    (a : ToomFixedScheduleAddr k (ResidentDenseLane k))
    (Avoid : ∀ i r, role i=.inl r → ∀ v, a≠ .inl (.inl r,v)) :
    (macCaptureLanes k index role Inj).select (((residentDenseNumber k).symm a).castAdd 16)=none := by
  cases E : (macCaptureLanes k index role Inj).select (((residentDenseNumber k).symm a).castAdd 16) with
  | none => rfl
  | some j =>
    have H := (macCaptureLanes k index role Inj).exactSelect _ _ E
    change macCaptureAddress k (role (index j).1,(index j).2) =
      ((residentDenseNumber k).symm a).castAdd 16 at H
    cases C : role (index j).1 with
    | inl r =>
      rw [C] at H
      have V := congrArg (fun q : Fin (residentDenseTapeCount k+16) => q.val) H
      exact False.elim (Avoid (index j).1 r C (index j).2
        ((residentDenseNumber k).symm.injective (Fin.ext V)).symm)
    | inr r =>
      rw [C] at H
      have V := congrArg (fun q : Fin (residentDenseTapeCount k+16) => q.val) H
      change residentDenseTapeCount k+(macCaptureOutsideNumber.symm (r,(index j).2)).val =
        ((residentDenseNumber k).symm a).val at V
      have B := ((residentDenseNumber k).symm a).isLt
      omega

private theorem macFixedAheadCore {k : Nat} (a : ToomFixedScheduleAddr k (ResidentDenseLane k))
    (H₇ : ∀ v, a≠ .inl (.inl 7,v)) (H₁₈ : ∀ v, a≠ .inl (.inl 18,v)) :
    macAheadPark (denseMACFixedCaptureLanes k) (denseMACFixedAlignLanes k) (denseMACFixedNegLanes k)
      (((residentDenseNumber k).symm a).castAdd 16) := by
  refine ⟨macCaptureLanes_parkCore _ _ _ _ a ?_,macCaptureLanes_parkCore _ _ _ _ a ?_,
    macCaptureLanes_parkCore _ _ _ _ a ?_⟩
  · intro i r E v
    cases i
    · cases E
    · exact (Sum.inl.inj E) ▸ H₁₈ v
  · intro i r E v
    cases i <;> cases E
  · intro i r E v
    cases i
    · exact (Sum.inl.inj E) ▸ H₇ v
    · exact (Sum.inl.inj E) ▸ H₁₈ v

private theorem macFixedAheadOutside {k : Nat} (r : Fin 8) (v : Bool) (H₀ : r≠0) (H₁ : r≠1) :
    macAheadPark (denseMACFixedCaptureLanes k) (denseMACFixedAlignLanes k) (denseMACFixedNegLanes k)
      (macCaptureAddress k (.inr r,v)) := by
  refine ⟨macCaptureLanes_park _ _ _ _ _ v ?_,macCaptureLanes_park _ _ _ _ _ v ?_,
    macCaptureLanes_park _ _ _ _ _ v ?_⟩
  · intro i E
    cases i
    · exact H₀ (Sum.inr.inj E).symm
    · cases E
  · intro i E
    cases i
    · exact H₀ (Sum.inr.inj E).symm
    · exact H₁ (Sum.inr.inj E).symm
  · intro i E
    cases i <;> cases E

private theorem macFixedAheadProjected {k : Nat} (a : ToomFixedScheduleAddr k (ResidentPackedLane k))
    (H : ¬macWidthOwned k a) :
    macAheadPark (denseMACFixedCaptureLanes k) (denseMACFixedAlignLanes k) (denseMACFixedNegLanes k)
      (((residentDenseNumber k).symm (macOldLift k a)).castAdd 16) := by
  refine macFixedAheadCore _ ?_ ?_
  · intro v E
    rcases a with ⟨lane,b⟩|c <;> try cases E
    rcases lane with i|i <;> try cases E
    have V := congrArg Fin.val (Sum.inl.inj (congrArg Prod.fst (Sum.inl.inj E)))
    change i.val=7 at V
    apply H
    exact .inl (Fin.ext V)
  · intro v E
    rcases a with ⟨lane,b⟩|c <;> try cases E
    rcases lane with i|i <;> try cases E
    have V := congrArg Fin.val (Sum.inl.inj (congrArg Prod.fst (Sum.inl.inj E)))
    change i.val=18 at V
    have I := i.isLt
    omega

private theorem macFixedTargetPark (k : Nat) :
    ∀ v, (denseMACFixedResidualFold k).words.select
      ((denseMACFixedResidualUnframe k).address (seedPort 0 v))=none :=
  (denseMACFixedResidualLinks k).2.2.2.2.1

def denseMACFixedCapturedCancellation {k : Nat} (hk : 0<k) (Hk : 1<k) (enter : ResidentControl k hk) :=
  denseMACCapturedMonicCancellation hk Hk (denseMACFixedCaptureLanes k) (denseMACFixedAlignLanes k)
    (denseMACFixedNegLanes k) (denseMACFixedResidualCore k) (denseMACFixedResidualUnframe k)
    (denseMACFixedResidualFold k) (macFixedTargetPark k) enter

open Polynomial in
/-- The actual cancellation step on a single fixed board. Only data
placement, not inter-stage address equations, is assumed. -/
theorem mountedDenseMACFixedCapturedCancellation {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (bank : Fin (residentDenseTapeCount k+16) → Tape Bool)
    (pre : List (ZMod p)) (a : ZMod p) (gs : List (ZMod p)) (ha : a≠0)
    (CanG : PublicFactorInputCodec.CanonicalDense gs) (Gm : (PublicFactorOutputCodec.ofDense gs).Monic)
    (Pos : 0<(PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (degree : (PublicFactorOutputCodec.ofDense gs).natDegree ≤
      (PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (AtX : ∀ lane, bank ((denseMACFixedCaptureLanes k).address (macComparePort false lane)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (pre++[a])⟩ lane)
    (Blank : ∀ lane, bank ((denseMACFixedCaptureLanes k).address (macComparePort true lane)) = seedPlace ⟨[],[]⟩ lane)
    (AtY : ∀ lane, bank ((denseMACFixedAlignLanes k).address (macComparePort true lane)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ lane)
    (AtMod : ∀ lane, bank ((denseMACFixedNegLanes k).address (macComparePort false lane)) =
      seedPlace ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ lane)
    (Rulers :
      ∀ i : Fin 4, i≠0 → ∀ v,
        let q := (denseMACFixedResidualCore k).address ((denseMACWidthThreePorts k).address (macWidthFanPort 3 i v))
        bank q=seedPlace ⟨[],[]⟩ v)
    (PackInputs :
      let w := PublicNonmonicPowerIngress.mountedWidth p
      let xs := gs.map fun b => canonicalBits w b.val
      ∀ i : Fin 6, i≠1 → i≠3 → i≠4 → ∀ v,
        let q := (denseMACFixedResidualCore k).address (denseLivePairAddr k i v)
        bank q=seedPlace ⟨[],denseLivePairWord xs [] [] [] i⟩ v)
    (Untouched :
      let active := macLiveCancellationEntry hk gs (-a)
      ∀ c, ¬macWidthOwned k c →
        let q := (denseMACFixedResidualCore k).address ((residentDenseNumber k).symm (macOldLift k c))
        bank q=active.2 ((residentPackedNumber k).symm c))
    (Other : ∀ (i : Fin 6), i≠0 → ∀ v, bank ((denseMACFixedResidualFold k).words.address (macPort i v))=
      seedPlace (if i=2 then ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ else ⟨[],[]⟩) v)
    (BlankCount : ∀ v, bank ((denseMACFixedResidualFold k).count v)=seedPlace ⟨[],[]⟩ v) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let x := pre++[a]
    let F := PublicFactorOutputCodec.ofDense x
    let G := PublicFactorOutputCodec.ofDense gs
    let m := gs.length
    let total := x.length
    let active := macLiveCancellationEntry hk gs (-a)
    let M := denseMACFixedCapturedCancellation hk Hk active.1
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        (((DenseMACLeadPhase ⊕ MACAlignMode) ⊕ DenseMACNegPhase) ⊕
          ((DenseMACUnframePhase ⊕ DenseInvokePhase Unit) ⊕
            (ResidentControl k hk ⊕ ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕
              DenseMACWritePhase) ⊕ PublicHigherDerivativeTrim.Phase)))) (residentDenseTapeCount k+16)) (kept : List (ZMod p)),
      j≤macCapturedCancellationClock k w
        (PublicFactorInputCodec.paddedCoefficients pre).length
        (PublicFactorInputCodec.paddedCoefficients x).length
        (PublicFactorInputCodec.paddedCoefficients gs).length m total ∧
      j≤(residentDenseSourceCoefficientAt k+80)*(toomPointCount k)^(Nat.clog k (2*((2*w)*total)+1)) ∧
      M.runToHalt j (.inl (.inl (.inl .seek)),bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr (.inr (.inr (.inr .tail)))) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ out.1=.inr (.inr (.inr (.inr .done))))) ∧
      PublicFactorOutputCodec.ofDense kept=F-X^(F.natDegree-G.natDegree)*(G*C F.leadingCoeff) ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree ∧
      normalize (EuclideanDomain.gcd (PublicFactorOutputCodec.ofDense kept) G)=normalize (EuclideanDomain.gcd F G) ∧
      (∀ v, out.2 ((denseMACFixedResidualUnframe k).address (seedPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      ∀ v, out.2 ((denseMACFixedAlignLanes k).address (macComparePort true v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v := by
  obtain ⟨SameX,SameLead,SameScalar,SameMod⟩ := denseMACFixedCaptureLinks k
  obtain ⟨ParkY,ParkLead,ParkPoly,ParkModC,ParkModA⟩ := denseMACFixedCaptureParking k
  obtain ⟨SameTarget,Raw,Count,Product,ParkSource,CoreSource,CoreCount,CoreWords,ParkWords⟩ :=
    denseMACFixedResidualLinks k
  apply mountedDenseMACCapturedMonicCancellation hk Hk (denseMACFixedCaptureLanes k)
    (denseMACFixedAlignLanes k) (denseMACFixedNegLanes k) (denseMACFixedResidualCore k)
    (denseMACFixedResidualUnframe k) (denseMACFixedResidualFold k) bank pre a gs ha CanG Gm Pos degree
    AtX Blank AtY SameX ParkY ParkLead SameLead ParkPoly AtMod ParkModC ParkModA
    SameTarget (fun v => (SameScalar v).symm) (fun v => (SameMod v).symm)
    ?_ ?_ ?_ Raw Count Product Other ?_ ?_ BlankCount CoreSource CoreCount CoreWords ParkWords ParkSource ?_
  · intro i h v
    refine ⟨?_,Rulers i h v⟩
    rw [denseMACWidthThreePorts_exact]
    change macAheadPark _ _ _ (((residentDenseNumber k).symm (.inl (.inl (macWidthThreeLane i),v))).castAdd 16)
    apply macFixedAheadCore
    all_goals
      intro b E
      have V := congrArg Prod.fst (Sum.inl.inj E)
      have V' := Sum.inl.inj V
      fin_cases i <;> contradiction
  · intro w xs i h j s v
    refine ⟨?_,PackInputs i h j s v⟩
    change macAheadPark _ _ _ ((denseLivePairAddr k i v).castAdd 16)
    apply macFixedAheadCore
    all_goals
      intro b E
      have V := congrArg Prod.fst (Sum.inl.inj E)
      have V' := Sum.inl.inj V
      fin_cases i <;> contradiction
  · intro active c h
    exact ⟨macFixedAheadProjected c h,Untouched c h⟩
  · intro i h v
    change macAheadPark _ _ _
      ((macCaptureLanes k macNumber macFixedFoldRole (by decide)).address (macNumber.symm (i,v)))
    rw [macCaptureLanes_address]
    fin_cases i <;> first | contradiction | exact macFixedAheadOutside _ v (by decide) (by decide)
  · intro v
    exact macFixedAheadOutside 7 v (by decide) (by decide)
  · intro v
    rw [denseMACFixedAlignLanes,show macComparePort true v=macCompareLane.symm (true,v) from rfl,
      macCaptureLanes_address]
    change (denseMACFixedResidualCore k).select (macCaptureAddress k (.inr 1,v))=none ∧ _
    refine ⟨macCaptureCoreAway k 1 v,?_,?_,?_,?_⟩
    · exact macCaptureLanes_park k frameNumber macFixedUnframeRole (by decide) (.inr 1) v (by decide)
    · exact macCaptureLanes_park k macNumber macFixedFoldRole (by decide) (.inr 1) v (by decide)
    · intro E
      change macCaptureAddress k (.inr 1,v)=macCaptureAddress k (.inr 7,false) at E
      have H := congrArg Prod.fst (macCaptureAddressInj k E)
      cases H
    · intro E
      change macCaptureAddress k (.inr 1,v)=macCaptureAddress k (.inr 7,true) at E
      have H := congrArg Prod.fst (macCaptureAddressInj k E)
      cases H


private abbrev MacIngressTapes (k : Nat) := residentDenseTapeCount k+16+4

private def macIngressPort (k : Nat) (i : Fin 4) (v : Bool) : Fin (MacIngressTapes k) :=
  if v then ((denseMACFixedAlignLanes k).address i).castAdd 4
  else i.natAdd (residentDenseTapeCount k+16)

private theorem macIngressPort_inj (k : Nat) {i j : Fin 4} {u v : Bool}
    (H : macIngressPort k i u=macIngressPort k j v) : i=j ∧ u=v := by
  cases u <;> cases v
  · have V := congrArg (fun q : Fin (MacIngressTapes k) => q.val) H
    change residentDenseTapeCount k+16+i.val=residentDenseTapeCount k+16+j.val at V
    exact ⟨Fin.ext (Nat.add_left_cancel V),rfl⟩
  · have V := congrArg (fun q : Fin (MacIngressTapes k) => q.val) H
    change residentDenseTapeCount k+16+i.val=((denseMACFixedAlignLanes k).address j).val at V
    have B := ((denseMACFixedAlignLanes k).address j).isLt
    omega
  · have V := congrArg (fun q : Fin (MacIngressTapes k) => q.val) H
    change ((denseMACFixedAlignLanes k).address i).val=residentDenseTapeCount k+16+j.val at V
    have B := ((denseMACFixedAlignLanes k).address i).isLt
    omega
  · have V := congrArg (fun q : Fin (MacIngressTapes k) => q.val) H
    have E : (denseMACFixedAlignLanes k).address i=(denseMACFixedAlignLanes k).address j := Fin.ext V
    have S := congrArg (denseMACFixedAlignLanes k).select E
    rw [(denseMACFixedAlignLanes k).selected,(denseMACFixedAlignLanes k).selected] at S
    exact ⟨Option.some.inj S,rfl⟩

private def macIngressBits (xs ys : List PackedCell) (i : Fin 4) : List Bool :=
  let (s,v) := macCompareLane i
  (if s then ys else xs).map fun c => macPackedCode c v

def denseMACPackedInputFields (xs ys : List PackedCell) : List (Fin 4 × List Bool) :=
  [(0,macIngressBits xs ys 0),(1,macIngressBits xs ys 1),
    (2,macIngressBits xs ys 2),(3,macIngressBits xs ys 3)]

private def macIngressInstall (k : Nat) (bits : Fin 4 → List Bool)
    (i : Fin 4) (bank : Fin (MacIngressTapes k) → Tape Bool) :=
  prepackedInstall (macIngressPort k i) (prepackedWordTape [] (bits i)) bank

private theorem macIngressInstallAt (k : Nat) (bits : Fin 4 → List Bool) (i : Fin 4)
    (bank : Fin (MacIngressTapes k) → Tape Bool) (v : Bool) :
    macIngressInstall k bits i bank (macIngressPort k i v)=prepackedWordTape [] (bits i) v := by
  unfold macIngressInstall prepackedInstall
  cases v
  · rw [ite_eq_left rfl]
  · have N : macIngressPort k i true≠macIngressPort k i false := by
      intro E
      cases (macIngressPort_inj k E).2
    rw [ite_eq_right N,ite_eq_left rfl]

private theorem macIngressInstallAway (k : Nat) (bits : Fin 4 → List Bool) (i : Fin 4)
    (bank : Fin (MacIngressTapes k) → Tape Bool) (q : Fin (MacIngressTapes k))
    (h : ∀ v, q≠macIngressPort k i v) :
    macIngressInstall k bits i bank q=bank q := by
  unfold macIngressInstall prepackedInstall
  rw [ite_eq_right (h false),ite_eq_right (h true)]

private theorem macIngressOther (k : Nat) (bits : Fin 4 → List Bool) {i j : Fin 4} (N : i≠j)
    (bank : Fin (MacIngressTapes k) → Tape Bool) (v : Bool) :
    macIngressInstall k bits i bank (macIngressPort k j v)=bank (macIngressPort k j v) :=
  macIngressInstallAway k bits i bank _ fun _ E => N (macIngressPort_inj k E).1.symm

private theorem macIngressWord (xs ys : List PackedCell) (s v : Bool) :
    prepackedWordTape [] (macIngressBits xs ys (macComparePort s v)) true=
      macPackedTape ⟨[],if s then ys else xs⟩ v := by
  unfold macIngressBits macComparePort
  rw [Equiv.apply_symm_apply]
  have C (b : Bool) : wordBitCode b true=b := by cases b <;> rfl
  simp only [prepackedWordTape,macPackedTape,List.map_map,List.map_nil,C]
  rfl

/-- Load the four existing packed tracks from their literal escaped stream
and enter the chosen continuation. Dummy occupancy tapes are separate.
Every other mounted arithmetic input stays on its original tape. -/
theorem mountedDenseMACPackedIngress {k : Nat} {Q : Type}
    (M : FixedBitMultitape Q (MacIngressTapes k)) (enter : Q)
    (bank : Fin (MacIngressTapes k) → Tape Bool) (xs ys : List PackedCell)
    (Blank : ∀ i v, bank (macIngressPort k i v)=prepackedWordTape [] [] v) (past : List Bool := []) :
    let fields := denseMACPackedInputFields xs ys
    ∃ out : Fin (MacIngressTapes k) → Tape Bool,
      (prepackedMultitape M enter (macIngressPort k)).run (prepackedTicks fields)
        (.inl (0,.tag),Fin.cases (Tape.mk₂ past (prepackedStream fields)) bank)=
          prepackedLift (Tape.mk₂ ((prepackedStream fields).reverse++past) []) (enter,out) ∧
      (∀ s v, out (((denseMACFixedAlignLanes k).address (macComparePort s v)).castAdd 4)=
        macPackedTape ⟨[],if s then ys else xs⟩ v) ∧
      ∀ q, (∀ i v, q≠macIngressPort k i v) → out q=bank q := by
  intro fields
  let bits := macIngressBits xs ys
  let p₁ := macIngressInstall k bits 0 bank
  let p₂ := macIngressInstall k bits 1 p₁
  let p₃ := macIngressInstall k bits 2 p₂
  let p₄ := macIngressInstall k bits 3 p₃
  have I (i : Fin 4) : Function.Injective (macIngressPort k i) := fun _ _ H => (macIngressPort_inj k H).2
  have B₁ v : p₁ (macIngressPort k 1 v)=prepackedWordTape [] [] v :=
    (macIngressOther k bits (by decide : (0:Fin 4)≠1) bank v).trans (Blank 1 v)
  have B₂ v : p₂ (macIngressPort k 2 v)=prepackedWordTape [] [] v := by
    rw [show p₂=macIngressInstall k bits 1 p₁ from rfl,macIngressOther k bits (by decide : (1:Fin 4)≠2),
      show p₁=macIngressInstall k bits 0 bank from rfl,macIngressOther k bits (by decide : (0:Fin 4)≠2)]
    exact Blank 2 v
  have B₃ v : p₃ (macIngressPort k 3 v)=prepackedWordTape [] [] v := by
    rw [show p₃=macIngressInstall k bits 2 p₂ from rfl,macIngressOther k bits (by decide : (2:Fin 4)≠3),
      show p₂=macIngressInstall k bits 1 p₁ from rfl,macIngressOther k bits (by decide : (1:Fin 4)≠3),
      show p₁=macIngressInstall k bits 0 bank from rfl,macIngressOther k bits (by decide : (0:Fin 4)≠3)]
    exact Blank 3 v
  have Route : PrepackedLoadRoute (macIngressPort k) enter fields (.inl (0,.tag)) bank p₄ :=
    .more 0 (bits 0) _ _ _ (I 0) (Blank 0)
      (.more 1 (bits 1) _ _ _ (I 1) B₁
        (.more 2 (bits 2) _ _ _ (I 2) B₂
          (.more 3 (bits 3) _ _ _ (I 3) B₃ (.done p₄))))
  have Read (i : Fin 4) : p₄ (macIngressPort k i true)=prepackedWordTape [] (bits i) true := by
    fin_cases i
    · exact (macIngressOther k bits (by decide : (3:Fin 4)≠0) p₃ true).trans
        ((macIngressOther k bits (by decide : (2:Fin 4)≠0) p₂ true).trans
          ((macIngressOther k bits (by decide : (1:Fin 4)≠0) p₁ true).trans
            (macIngressInstallAt k bits 0 bank true)))
    · exact (macIngressOther k bits (by decide : (3:Fin 4)≠1) p₃ true).trans
        ((macIngressOther k bits (by decide : (2:Fin 4)≠1) p₂ true).trans
          (macIngressInstallAt k bits 1 p₁ true))
    · exact (macIngressOther k bits (by decide : (3:Fin 4)≠2) p₃ true).trans
        (macIngressInstallAt k bits 2 p₂ true)
    · exact macIngressInstallAt k bits 3 p₃ true
  refine ⟨p₄,?_,?_,?_⟩
  · simpa only [List.append_nil] using
      prepackedMultitape_load M enter (macIngressPort k) Route past []
  · intro s v
    exact (Read (macComparePort s v)).trans (macIngressWord xs ys s v)
  · intro q P
    exact (macIngressInstallAway k bits 3 p₃ q (P 3)).trans
      ((macIngressInstallAway k bits 2 p₂ q (P 2)).trans
        ((macIngressInstallAway k bits 1 p₁ q (P 1)).trans
          (macIngressInstallAway k bits 0 bank q (P 0))))

/-- Exact ordinary bit length and measured source time for the four
literal input tracks. No alternate representation of a packed cell is
read by the source controller. -/
theorem denseMACPackedInputFields_cost (xs ys : List PackedCell) :
    let fields := denseMACPackedInputFields xs ys
    (prepackedStream fields).length=4*(xs.length+ys.length)+4 ∧
    prepackedTicks fields=6*(xs.length+ys.length)+16 := by
  intro fields
  have B₀ : (macIngressBits xs ys 0).length=xs.length := List.length_map _
  have B₁ : (macIngressBits xs ys 1).length=xs.length := List.length_map _
  have B₂ : (macIngressBits xs ys 2).length=ys.length := List.length_map _
  have B₃ : (macIngressBits xs ys 3).length=ys.length := List.length_map _
  have F := (mac_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.fieldLength)
  constructor
  · simp only [fields,denseMACPackedInputFields,prepackedStream,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,F,B₀,B₁,B₂,B₃]
    omega
  · simp only [fields,denseMACPackedInputFields,prepackedTicks,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,prepackedFieldTicks,B₀,B₁,B₂,B₃]
    omega


private def macIngressCore (k : Nat) :
    ResidentTapeLanes (residentDenseTapeCount k+16) (MacIngressTapes k) :=
  macStaticLanes (fun j => j.castAdd 4) (by
    intro i j E
    exact Fin.ext (congrArg (fun q : Fin (MacIngressTapes k) => q.val) E))

private theorem macIngressOriginalPark (k : Nat) (q : Fin (residentDenseTapeCount k+16))
    (Away : ∀ i, q≠(denseMACFixedAlignLanes k).address i) :
    ∀ i v, q.castAdd 4≠macIngressPort k i v := by
  intro i v E
  cases v
  · have V := congrArg (fun r : Fin (MacIngressTapes k) => r.val) E
    change q.val=residentDenseTapeCount k+16+i.val at V
    have Q := q.isLt
    omega
  · exact Away i (Fin.ext (congrArg (fun r : Fin (MacIngressTapes k) => r.val) E))

private theorem macIngressAlignedAddress (k : Nat) (i : Fin 4) :
    (denseMACFixedAlignLanes k).address i =
      macCaptureAddress k (macFixedAlignRole (macCompareLane i).1,(macCompareLane i).2) := rfl

private theorem macIngressCorePark (k : Nat) (q : Fin (residentDenseTapeCount k)) :
    ∀ i v, ((denseMACFixedResidualCore k).address q).castAdd 4≠macIngressPort k i v := by
  apply macIngressOriginalPark
  intro i H
  rw [macIngressAlignedAddress] at H
  have E := congrArg (fun r : Fin (residentDenseTapeCount k+16) => r.val) H
  generalize (macCompareLane i).1=s at E
  generalize (macCompareLane i).2=b at E
  cases s <;> (change q.val=residentDenseTapeCount k+_ at E; have Q := q.isLt; omega)

private theorem macIngressExteriorPark (k : Nat) (r : Fin 8) (v : Bool)
    (H₀ : r≠0) (H₁ : r≠1) :
    ∀ i b, (macCaptureAddress k (.inr r,v)).castAdd 4≠macIngressPort k i b := by
  apply macIngressOriginalPark
  intro i H
  rw [macIngressAlignedAddress] at H
  have E := congrArg Prod.fst (macCaptureAddressInj k H)
  generalize (macCompareLane i).1=s at E
  cases s
  · exact H₀ (Sum.inr.inj E)
  · exact H₁ (Sum.inr.inj E)

private theorem macIngressFoldPark (k : Nat) (i : Fin 6) (H : i≠0) (v : Bool) :
    ∀ j b, (((denseMACFixedResidualFold k).words.address (macPort i v)).castAdd 4)≠macIngressPort k j b := by
  change ∀ j b, ((macCaptureLanes k macNumber macFixedFoldRole (by decide)).address
    (macNumber.symm (i,v))).castAdd 4≠macIngressPort k j b
  simp only [macCaptureLanes_address]
  fin_cases i <;> first | contradiction | exact macIngressExteriorPark k _ v (by decide) (by decide)

/-- Ordinary escaped target/divisor fields enter fixed captured cancellation,
with the rest of the physical board left idle during the loader. -/
def denseMACLiteralCapturedCancellation {k : Nat} (hk : 0<k) (Hk : 1<k) (enter : ResidentControl k hk) :=
  let fixed := denseMACFixedCapturedCancellation hk Hk enter
  let extended := residentTapeMachine (macIngressCore k) fixed
  prepackedMultitape extended (.inl (.inl (.inl .seek))) (macIngressPort k)

open Polynomial in
/-- The measured source loads the four literal packed input tracks, then
runs captured cancellation without re-mounting the input board. Raw
divisor data and the reciprocal seed remain mounted inputs. -/
theorem mountedDenseMACLiteralCapturedCancellation {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (bank : Fin (MacIngressTapes k) → Tape Bool)
    (pre : List (ZMod p)) (a : ZMod p) (gs : List (ZMod p)) (ha : a≠0)
    (CanG : PublicFactorInputCodec.CanonicalDense gs) (Gm : (PublicFactorOutputCodec.ofDense gs).Monic)
    (Pos : 0<(PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (degree : (PublicFactorOutputCodec.ofDense gs).natDegree ≤
      (PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (IngressBlank : ∀ i v, bank (macIngressPort k i v)=prepackedWordTape [] [] v)
    (Blank : ∀ lane, bank (((denseMACFixedCaptureLanes k).address (macComparePort true lane)).castAdd 4) = seedPlace ⟨[],[]⟩ lane)
    (AtMod : ∀ lane, bank (((denseMACFixedNegLanes k).address (macComparePort false lane)).castAdd 4) =
      seedPlace ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ lane)
    (Rulers :
      ∀ i : Fin 4, i≠0 → ∀ v,
        let q := (denseMACFixedResidualCore k).address ((denseMACWidthThreePorts k).address (macWidthFanPort 3 i v))
        bank (q.castAdd 4)=seedPlace ⟨[],[]⟩ v)
    (PackInputs :
      let w := PublicNonmonicPowerIngress.mountedWidth p
      let xs := gs.map fun b => canonicalBits w b.val
      ∀ i : Fin 6, i≠1 → i≠3 → i≠4 → ∀ v,
        let q := (denseMACFixedResidualCore k).address (denseLivePairAddr k i v)
        bank (q.castAdd 4)=seedPlace ⟨[],denseLivePairWord xs [] [] [] i⟩ v)
    (Untouched :
      let active := macLiveCancellationEntry hk gs (-a)
      ∀ c, ¬macWidthOwned k c →
        let q := (denseMACFixedResidualCore k).address ((residentDenseNumber k).symm (macOldLift k c))
        bank (q.castAdd 4)=active.2 ((residentPackedNumber k).symm c))
    (Other : ∀ (i : Fin 6), i≠0 → ∀ v, bank (((denseMACFixedResidualFold k).words.address (macPort i v)).castAdd 4)=
      seedPlace (if i=2 then ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ else ⟨[],[]⟩) v)
    (BlankCount : ∀ v, bank (((denseMACFixedResidualFold k).count v).castAdd 4)=seedPlace ⟨[],[]⟩ v) (past : List Bool := []) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let x := pre++[a]
    let F := PublicFactorOutputCodec.ofDense x
    let G := PublicFactorOutputCodec.ofDense gs
    let m := gs.length
    let total := x.length
    let active := macLiveCancellationEntry hk gs (-a)
    let xs := PublicFactorInputCodec.paddedCoefficients x
    let ys := PublicFactorInputCodec.paddedCoefficients gs
    let wire := prepackedStream (denseMACPackedInputFields xs ys)
    let M := denseMACLiteralCapturedCancellation hk Hk active.1
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        (PrepackedControl 4
          (((DenseMACLeadPhase ⊕ MACAlignMode) ⊕ DenseMACNegPhase) ⊕
            ((DenseMACUnframePhase ⊕ DenseInvokePhase Unit) ⊕
              (ResidentControl k hk ⊕ ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕
                DenseMACWritePhase) ⊕ PublicHigherDerivativeTrim.Phase))))) (MacIngressTapes k+1))
        (kept : List (ZMod p)),
      j≤6*(xs.length+ys.length)+16+macCapturedCancellationClock k w
        (PublicFactorInputCodec.paddedCoefficients pre).length xs.length ys.length m total ∧
      j≤6*(xs.length+ys.length)+16+
        (residentDenseSourceCoefficientAt k+80)*(toomPointCount k)^(Nat.clog k (2*((2*w)*total)+1)) ∧
      M.runToHalt j (.inl (0,.tag),Fin.cases (Tape.mk₂ past wire) bank)=some (j,out) ∧
      out.2 0=Tape.mk₂ (wire.reverse++past) [] ∧
      ((kept=[] ∧ out.1=.inr (.inr (.inr (.inr (.inr .tail))))) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ out.1=.inr (.inr (.inr (.inr (.inr .done)))))) ∧
      PublicFactorOutputCodec.ofDense kept=F-X^(F.natDegree-G.natDegree)*(G*C F.leadingCoeff) ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree ∧
      normalize (EuclideanDomain.gcd (PublicFactorOutputCodec.ofDense kept) G)=normalize (EuclideanDomain.gcd F G) ∧
      ∀ v, out.2 (((denseMACFixedResidualUnframe k).address (seedPort 0 v)).castAdd 4).succ=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v := by
  let active := macLiveCancellationEntry hk gs (-a)
  let A := denseMACFixedCapturedCancellation hk Hk active.1
  let lift := macIngressCore k
  let B := residentTapeMachine lift A
  let entry : (((DenseMACLeadPhase ⊕ MACAlignMode) ⊕ DenseMACNegPhase) ⊕
      ((DenseMACUnframePhase ⊕ DenseInvokePhase Unit) ⊕
        (ResidentControl k hk ⊕ ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕
          DenseMACWritePhase) ⊕ PublicHigherDerivativeTrim.Phase)))) := .inl (.inl (.inl .seek))
  let xs := PublicFactorInputCodec.paddedCoefficients (pre++[a])
  let ys := PublicFactorInputCodec.paddedCoefficients gs
  let fields := denseMACPackedInputFields xs ys
  let wire := prepackedStream fields
  let source := Tape.mk₂ (wire.reverse++past) []
  let M := denseMACLiteralCapturedCancellation hk Hk active.1
  obtain ⟨mid,Run,Read,Keep⟩ := mountedDenseMACPackedIngress B entry bank xs ys IngressBlank past
  let board := fun j : Fin (residentDenseTapeCount k+16) => mid (j.castAdd 4)
  have KeepCore (q : Fin (residentDenseTapeCount k)) :
      board ((denseMACFixedResidualCore k).address q)=bank (((denseMACFixedResidualCore k).address q).castAdd 4) :=
    Keep _ (macIngressCorePark k q)
  obtain ⟨SameX,SameLead,SameScalar,SameMod⟩ := denseMACFixedCaptureLinks k
  have InX v : board ((denseMACFixedCaptureLanes k).address (macComparePort false v))=macPackedTape ⟨[],xs⟩ v := by
    rw [←SameX]
    exact Read false v
  have InY v : board ((denseMACFixedAlignLanes k).address (macComparePort true v))=macPackedTape ⟨[],ys⟩ v :=
    Read true v
  have CBlank (v : Bool) : board ((denseMACFixedCaptureLanes k).address (macComparePort true v))=seedPlace ⟨[],[]⟩ v := by
    have E := Blank v
    rw [SameScalar v] at E ⊢
    exact (KeepCore (denseLivePairAddr k 4 v)).trans E
  have Mod (v : Bool) :
      board ((denseMACFixedNegLanes k).address (macComparePort false v))=
        seedPlace ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ v := by
    have E := AtMod v
    rw [SameMod v] at E ⊢
    exact (KeepCore ((denseMACWidthThreePorts k).address (macWidthFanPort 3 0 v))).trans E
  obtain ⟨l,u,kept,Cost,Bucket,Done,Shape,Value,Drop,Gcd,Result,_⟩ := mountedDenseMACFixedCapturedCancellation
    hk Hk board pre a gs ha CanG Gm Pos degree InX CBlank InY
    Mod
    (fun i h v => (KeepCore _).trans (Rulers i h v))
    (fun i h j s v => (KeepCore _).trans (PackInputs i h j s v))
    (fun c h => (KeepCore _).trans (Untouched c h))
    (fun i h v => (Keep _ (macIngressFoldPark k i h v)).trans (Other i h v))
    (fun v => (Keep _ (macIngressExteriorPark k 7 v (by decide) (by decide))).trans (BlankCount v))
  obtain ⟨RunA,StopA,_⟩ := A.runToHalt_spec _ _ _ _ Done
  let tail := B.run l (entry,mid)
  have View : residentTapeView lift tail=u := by
    have R := (residentTapeRun lift A (entry,mid) l).1
    exact R.trans RunA
  have StopB : B.step tail=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      lift A tail (by rw [View]; exact StopA)
  let final := prepackedLift (m:=4) source tail
  have StopM : M.step final=none := by
    change (prepackedMultitape B entry (macIngressPort k)).step
      (prepackedLift source tail)=none
    rw [prepackedMultitape_liftStep,StopB]
    rfl
  have End : M.run (prepackedTicks fields+l) (.inl (0,.tag),Fin.cases (Tape.mk₂ past wire) bank)=final := by
    rw [FixedBitMultitape.run_add]
    change M.run (prepackedTicks fields) (.inl (0,.tag),Fin.cases (Tape.mk₂ past wire) bank)=
      prepackedLift source (entry,mid) at Run
    rw [Run]
    exact prepackedMultitape_liftRun B entry (macIngressPort k) source (entry,mid) l
  obtain ⟨t,T,Seen⟩ := M.runToHalt_of_run (.inl (0,.tag),Fin.cases (Tape.mk₂ past wire) bank)
    (prepackedTicks fields+l) (End.symm ▸ StopM)
  have Exact := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M
    (.inl (0,.tag),Fin.cases (Tape.mk₂ past wire) bank) _ _ t Seen
  rw [End] at Exact
  have Clock : prepackedTicks fields=6*(xs.length+ys.length)+16 := (denseMACPackedInputFields_cost xs ys).2
  have Fst : final.1=.inr u.1 := congrArg Sum.inr (congrArg Prod.fst View)
  refine ⟨t,final,kept,T.trans (Nat.add_le_add (Nat.le_of_eq Clock) Cost),
    T.trans (Nat.add_le_add (Nat.le_of_eq Clock) Bucket),Exact,rfl,?_,Value,Drop,Gcd,?_⟩
  · rw [Fst]
    rcases Shape with ⟨h,J⟩|⟨h,J⟩
    · exact .inl ⟨h,congrArg Sum.inr J⟩
    · exact .inr ⟨h,congrArg Sum.inr J⟩
  · intro v
    exact (congrFun (congrArg Prod.snd View) _).trans (Result v)


inductive DenseMACOutputPhase where
  | scan | first | secondTag | second | done
  deriving DecidableEq, Fintype

private def macOutputRow (h : Fin 4 → Bool) (x : Bool) (bump : Bool)
    (j : Fin 4) : Bool × Option Dir :=
  let (side,v) := macCompareLane j
  if side then (wordBitCode x v,some .right) else (h j,if bump then some .right else none)

/-- Emit the escaped two-bit packed alphabet on a separate output pair.
The input tracks are read-only and move together, once per packed cell. -/
def denseMACOutput : FixedBitMultitape DenseMACOutputPhase 4 where
  controlFinite := inferInstance
  transition p h :=
    match p with
    | .scan =>
      if (macCompareRead h false).isSome then some (.first,macOutputRow h true false)
      else some (.done,macOutputRow h false false)
    | .first => some (.secondTag,macOutputRow h (h (macComparePort false false)) false)
    | .secondTag => some (.second,macOutputRow h true false)
    | .second => some (.scan,macOutputRow h (h (macComparePort false true)) true)
    | .done => none

def denseMACOutputWire (cs : List PackedCell) : List Bool :=
  prepackedField (cs.flatMap fun c => [macPackedCode c false,macPackedCode c true])

private def macOutputImage (p : DenseMACOutputPhase) (x : PackedHead) (z : List Bool) :
    FixedBitMultitape.Config DenseMACOutputPhase 4 :=
  (p,fun j => let (s,v) := macCompareLane j
             if s then prepackedWordTape z [] v else macPackedTape x v)

private theorem macOutputRead (p : DenseMACOutputPhase) (x : PackedHead) (z : List Bool) :
    macCompareRead (fun j => ((macOutputImage p x z).2 j).head) false=x.rest.head? := by
  change macPackedRead (fun v => ((macOutputImage p x z).2 (macComparePort false v)).head)=_
  simp only [macComparePort,macOutputImage,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false]
  exact macPackedReadRight x

private theorem macOutputHead (p : DenseMACOutputPhase) (l r : List PackedCell) (c : PackedCell)
    (z : List Bool) (v : Bool) :
    ((macOutputImage p ⟨l,c::r⟩ z).2 (macComparePort false v)).head=macPackedCode c v := by
  simp only [macComparePort,macOutputImage,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false]
  rfl

private def macOutputMove (t : Tape Bool) (d : Option Dir) : Tape Bool :=
  match d with | none => t | some e => t.move e

private theorem macOutputAdvance (p q : DenseMACOutputPhase) (w w' : PackedHead)
    (z : List Bool) (x bump : Bool)
    (E : denseMACOutput.transition p (fun j => ((macOutputImage p w z).2 j).head) =
      some (q,macOutputRow (fun j => ((macOutputImage p w z).2 j).head) x bump))
    (Source : ∀ v, macOutputMove (macPackedTape w v) (if bump then some .right else none)=macPackedTape w' v) :
    denseMACOutput.advance (macOutputImage p w z)=macOutputImage q w' (x::z) := by
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,show (macOutputImage p w z).1=p from rfl,
    E,Option.map_some,Option.getD_some]
  refine Prod.ext rfl (funext fun j => ?_)
  rw [←(macCompareLane).symm_apply_apply j]
  simp only [macOutputRow,macOutputImage,Equiv.apply_symm_apply]
  generalize (macCompareLane j).1=s
  generalize (macCompareLane j).2=v
  cases s
  · simp only [Bool.false_eq_true,ite_false,Tape.write_self]
    exact Source v
  · simp only [ite_true]
    exact (mac_origin FactorizationAlgebra.MountedToomFixedSchedule
      PrimeFieldTapeLedger.ReducedAddTape.prepackedAppend) z x v

private theorem macOutputOne (l r : List PackedCell) (c : PackedCell) (z : List Bool) :
    denseMACOutput.run 4 (macOutputImage .scan ⟨l,c::r⟩ z)=
      macOutputImage .scan ⟨c::l,r⟩ (macPackedCode c true::true::macPackedCode c false::true::z) := by
  have E₁ : denseMACOutput.advance (macOutputImage .scan ⟨l,c::r⟩ z)=
      macOutputImage .first ⟨l,c::r⟩ (true::z) := by
    apply macOutputAdvance _ _ _ _ _ _ false
    · simp only [denseMACOutput,macOutputRead,List.head?_cons,Option.isSome_some,ite_true]
    · intro v; rfl
  have E₂ : denseMACOutput.advance (macOutputImage .first ⟨l,c::r⟩ (true::z))=
      macOutputImage .secondTag ⟨l,c::r⟩ (macPackedCode c false::true::z) := by
    apply macOutputAdvance _ _ _ _ _ _ false
    · simp only [denseMACOutput,macOutputHead]
    · intro v; rfl
  have E₃ : denseMACOutput.advance (macOutputImage .secondTag ⟨l,c::r⟩ (macPackedCode c false::true::z))=
      macOutputImage .second ⟨l,c::r⟩ (true::macPackedCode c false::true::z) := by
    apply macOutputAdvance _ _ _ _ _ _ false <;> (try intro v) <;> rfl
  have E₄ : denseMACOutput.advance (macOutputImage .second ⟨l,c::r⟩ (true::macPackedCode c false::true::z))=
      macOutputImage .scan ⟨c::l,r⟩ (macPackedCode c true::true::macPackedCode c false::true::z) := by
    apply macOutputAdvance _ _ _ _ _ _ true
    · simp only [denseMACOutput,macOutputHead]
    · exact macPackedRight l r c
  rw [FixedBitMultitape.run,E₁,FixedBitMultitape.run,E₂,FixedBitMultitape.run,E₃,
    FixedBitMultitape.run,E₄]
  rfl

private theorem macOutputExact (r l : List PackedCell) (z : List Bool) :
    denseMACOutput.run (4*r.length+1) (macOutputImage .scan ⟨l,r⟩ z)=
      macOutputImage .done ⟨r.reverse++l,[]⟩ ((denseMACOutputWire r).reverse++z) := by
  induction r generalizing l z with
  | nil =>
    change denseMACOutput.advance (macOutputImage .scan ⟨l,[]⟩ z)=
      macOutputImage .done ⟨l,[]⟩ (false::z)
    apply macOutputAdvance _ _ _ _ _ _ false
    · simp only [denseMACOutput,macOutputRead,List.head?_nil,Option.isSome_none,Bool.false_eq_true,ite_false]
    · intro v; rfl
  | cons c r ih =>
    rw [show 4*(c::r).length+1=4+(4*r.length+1) by simp; omega,
      FixedBitMultitape.run_add,macOutputOne,ih]
    simp [denseMACOutputWire,prepackedField,List.reverse_cons,List.append_assoc]

/-- Drain the actual packed pair to the escaped output buffer, with one
delimiter and no second target copy. The input pair ends at its original
word's right boundary, and the output pair is at its right boundary. -/
theorem mountedDenseMACOutput {N : Nat} (ports : ResidentTapeLanes 4 N)
    (bank : Fin N → Tape Bool) (cs : List PackedCell)
    (On : ∀ v, bank (ports.address (macComparePort false v))=macPackedTape ⟨[],cs⟩ v)
    (Blank : ∀ v, bank (ports.address (macComparePort true v))=prepackedWordTape [] [] v) :
    let M := residentTapeMachine ports denseMACOutput
    let out := M.run (4*cs.length+1) (.scan,bank)
    out.1=.done ∧ M.step out=none ∧
      (∀ v, out.2 (ports.address (macComparePort false v))=macPackedTape ⟨cs.reverse,[]⟩ v) ∧
      (∀ v, out.2 (ports.address (macComparePort true v))=prepackedWordTape (denseMACOutputWire cs).reverse [] v) ∧
      ∀ j, ports.select j=none → out.2 j=bank j := by
  intro M out
  have I : residentTapeView ports (.scan,bank)=macOutputImage .scan ⟨[],cs⟩ [] := by
    refine Prod.ext rfl (funext fun j => ?_)
    rw [←(macCompareLane).symm_apply_apply j]
    change bank (ports.address (macComparePort (macCompareLane j).1 (macCompareLane j).2))=_
    simp only [macOutputImage,Equiv.apply_symm_apply]
    generalize (macCompareLane j).1=s
    generalize (macCompareLane j).2=v
    cases s
    · exact On v
    · exact Blank v
  obtain ⟨Proj,Keep⟩ := residentTapeRun ports denseMACOutput (.scan,bank) (4*cs.length+1)
  have E : residentTapeView ports out=macOutputImage .done ⟨cs.reverse,[]⟩ (denseMACOutputWire cs).reverse := by
    rw [Proj,I,macOutputExact,List.append_nil,List.append_nil]
  have Halt : M.step out=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      ports denseMACOutput out (by rw [E]; rfl)
  refine ⟨congrArg Prod.fst E,Halt,?_,?_,Keep⟩
  · intro v
    have H := congrFun (congrArg Prod.snd E) (macComparePort false v)
    simp only [macComparePort,macOutputImage,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false] at H
    exact H
  · intro v
    have H := congrFun (congrArg Prod.snd E) (macComparePort true v)
    simp only [macComparePort,macOutputImage,Equiv.apply_symm_apply,ite_true] at H
    exact H


inductive DenseMACOutputRewindPhase where
  | start | walk | done
  deriving DecidableEq, Fintype

private def macOutputRewindRow (h : Fin 4 → Bool) (d : Dir) (j : Fin 4) :=
  (h j,if (macCompareLane j).1 then some d else none)

private def denseMACOutputRewind : FixedBitMultitape DenseMACOutputRewindPhase 4 where
  controlFinite := inferInstance
  transition p h := match p with
    | .start => some (.walk,macOutputRewindRow h .left)
    | .walk =>
      if h (macComparePort true false) then some (.walk,macOutputRewindRow h .left)
      else some (.done,macOutputRewindRow h .right)
    | .done => none

private def macOutputRewindImage (p : DenseMACOutputRewindPhase)
    (x : PackedHead) (l r : List Bool) (offset : Bool) :
    FixedBitMultitape.Config DenseMACOutputRewindPhase 4 :=
  (p,fun j =>
    let (s,v) := macCompareLane j
    if s then
      if offset then (prepackedWordTape l r v).move .left else prepackedWordTape l r v
    else macPackedTape x v)

private theorem macOutputRewindAdvance (p q : DenseMACOutputRewindPhase)
    (x : PackedHead) (l r a b : List Bool) (off of' : Bool) (d : Dir)
    (H : denseMACOutputRewind.transition p (fun j => ((macOutputRewindImage p x l r off).2 j).head)
      =some (q,macOutputRewindRow (fun j => ((macOutputRewindImage p x l r off).2 j).head) d))
    (Go : ∀ v, (if off then (prepackedWordTape l r v).move .left else prepackedWordTape l r v).move d=
      if of' then (prepackedWordTape a b v).move .left else prepackedWordTape a b v) :
    denseMACOutputRewind.advance (macOutputRewindImage p x l r off)=macOutputRewindImage q x a b of' := by
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,
    show (macOutputRewindImage p x l r off).1=p from rfl,H,Option.map_some,Option.getD_some]
  refine Prod.ext rfl (funext fun j => ?_)
  rw [←macCompareLane.symm_apply_apply j]
  simp only [macOutputRewindRow,macOutputRewindImage,Equiv.apply_symm_apply]
  generalize (macCompareLane j).1=s
  generalize (macCompareLane j).2=v
  cases s
  · simp only [Bool.false_eq_true,ite_false,Tape.write_self]
  · simp only [ite_true,Tape.write_self]
    exact Go v

private theorem macOutputRewindWalk (x : PackedHead) (l r : List Bool) :
    denseMACOutputRewind.run (l.length+1) (macOutputRewindImage .walk x l r true)=
      macOutputRewindImage .done x [] (l.reverse++r) false := by
  induction l generalizing r with
  | nil =>
    have H : ((macOutputRewindImage .walk x [] r true).2 (macComparePort true false)).head=false := by
      exact (mac_origin FactorizationAlgebra.MountedToomFixedSchedule
        PrimeFieldTapeLedger.ReducedAddTape.prepackedBlankLeft) r
    change denseMACOutputRewind.advance (macOutputRewindImage .walk x [] r true)=_
    apply macOutputRewindAdvance _ _ _ _ _ _ _ _ _ .right
    · simp only [denseMACOutputRewind,H,Bool.false_eq_true,ite_false]
    · intro v
      exact Tape.move_left_right (prepackedWordTape [] r v)
  | cons c l ih =>
    have Read (v : Bool) : (prepackedWordTape (c::l) r v).move .left=prepackedWordTape l (c::r) v :=
      (mac_origin FactorizationAlgebra.MountedToomFixedSchedule
        PrimeFieldTapeLedger.ReducedAddTape.prepackedOccupiedLeft) l r c v
    have H : ((macOutputRewindImage .walk x (c::l) r true).2 (macComparePort true false)).head=true := by
      change ((prepackedWordTape (c::l) r false).move .left).head=true
      rw [Read]
      cases c <;> rfl
    have E : denseMACOutputRewind.advance (macOutputRewindImage .walk x (c::l) r true)=
        macOutputRewindImage .walk x l (c::r) true := by
      apply macOutputRewindAdvance _ _ _ _ _ _ _ _ _ .left
      · simp only [denseMACOutputRewind,H,ite_true]
      · intro v
        change ((prepackedWordTape (c::l) r v).move .left).move .left=_
        rw [Read]
        rfl
    rw [List.length_cons,Nat.succ_add,FixedBitMultitape.run,E,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

private def macOutputDrainDone : DenseMACOutputPhase → Bool
  | .done => true
  | _ => false

/-- After emission the same output pair rewinds by its occupied cells.
The input tracks are not moved during this pass. -/
def denseMACOutputAtStart {N : Nat} (ports : ResidentTapeLanes 4 N) :=
  macPaidThen (residentTapeMachine ports denseMACOutput)
    (residentTapeMachine ports denseMACOutputRewind) macOutputDrainDone .start

private theorem macOutputFlatLength (cs : List PackedCell) :
    (cs.flatMap fun c => [macPackedCode c false,macPackedCode c true]).length=2*cs.length := by
  induction cs with
  | nil => rfl
  | cons a t ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega

theorem mountedDenseMACOutputAtStart {N : Nat} (ports : ResidentTapeLanes 4 N)
    (bank : Fin N → Tape Bool) (cs : List PackedCell)
    (On : ∀ v, bank (ports.address (macComparePort false v))=macPackedTape ⟨[],cs⟩ v)
    (Blank : ∀ v, bank (ports.address (macComparePort true v))=prepackedWordTape [] [] v) :
    let M := denseMACOutputAtStart ports
    ∃ (j : Nat) (out : FixedBitMultitape.Config (DenseMACOutputPhase ⊕ DenseMACOutputRewindPhase) N),
      j≤8*cs.length+5 ∧ M.runToHalt j (.inl .scan,bank)=some (j,out) ∧ out.1=.inr .done ∧
      (∀ v, out.2 (ports.address (macComparePort false v))=macPackedTape ⟨cs.reverse,[]⟩ v) ∧
      ∀ v, out.2 (ports.address (macComparePort true v))=prepackedWordTape [] (denseMACOutputWire cs) v := by
  let A := residentTapeMachine ports denseMACOutput
  let B := residentTapeMachine ports denseMACOutputRewind
  let M := denseMACOutputAtStart ports
  let s := A.run (4*cs.length+1) (.scan,bank)
  obtain ⟨Tag,Stop,Target,Word,_⟩ := mountedDenseMACOutput ports bank cs On Blank
  have Ad : macOutputDrainDone s.1=true := by rw [Tag]; rfl
  obtain ⟨i,I,Enter⟩ := macPaidThen_first A B macOutputDrainDone .start (.scan,bank)
    s (4*cs.length+1) rfl Stop Ad
  let wire := denseMACOutputWire cs
  let x : PackedHead := ⟨cs.reverse,[]⟩
  let v := B.run (wire.length+2) (.start,s.2)
  have In : residentTapeView ports (.start,s.2)=macOutputRewindImage .start x wire.reverse [] false := by
    refine Prod.ext rfl (funext fun j => ?_)
    rw [←macCompareLane.symm_apply_apply j]
    change s.2 (ports.address (macComparePort (macCompareLane j).1 (macCompareLane j).2))=_
    simp only [macOutputRewindImage,Equiv.apply_symm_apply]
    generalize (macCompareLane j).1=a
    generalize (macCompareLane j).2=b
    cases a
    · exact Target b
    · exact Word b
  have Step : denseMACOutputRewind.advance (macOutputRewindImage .start x wire.reverse [] false)=
      macOutputRewindImage .walk x wire.reverse [] true := by
    apply macOutputRewindAdvance _ _ _ _ _ _ _ _ _ .left
    · rfl
    · intro v; rfl
  have E : residentTapeView ports v=macOutputRewindImage .done x [] wire false := by
    have P := (residentTapeRun ports denseMACOutputRewind (.start,s.2) (wire.length+2)).1
    change residentTapeView ports v=_ at P
    rw [P,In,show wire.length+2=(wire.reverse.length+1)+1 by simp,
      FixedBitMultitape.run,Step,macOutputRewindWalk,List.reverse_reverse,List.append_nil]
  have End : B.step v=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      ports denseMACOutputRewind v (by rw [E]; rfl)
  obtain ⟨l,L,H⟩ := B.runToHalt_of_run (.start,s.2) (wire.length+2) End
  have Exact := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) B (.start,s.2) _ _ l H
  obtain ⟨t,T,Done⟩ := macPaidThen_finish A B macOutputDrainDone .start (.scan,bank) s.2 v i l Enter Exact
  refine ⟨t,(.inr v.1,v.2),?_,Done,congrArg Sum.inr (congrArg Prod.fst E),?_,?_⟩
  · have U : wire.length=4*cs.length+1 := by
      have F := (mac_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.fieldLength)
      change (prepackedField _).length=_
      rw [F,macOutputFlatLength]
      omega
    omega
  · intro b
    have P := congrFun (congrArg Prod.snd E) (macComparePort false b)
    simp only [macComparePort,macOutputRewindImage,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false] at P
    exact P
  · intro b
    have P := congrFun (congrArg Prod.snd E) (macComparePort true b)
    simp only [macComparePort,macOutputRewindImage,Equiv.apply_symm_apply,ite_true,Bool.false_eq_true,ite_false] at P
    exact P


private abbrev MacLiteralOutputPhase (k : Nat) (hk : 0<k) :=
  PrepackedControl 4
    (((DenseMACLeadPhase ⊕ MACAlignMode) ⊕ DenseMACNegPhase) ⊕
      ((DenseMACUnframePhase ⊕ DenseInvokePhase Unit) ⊕
        (ResidentControl k hk ⊕ ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕
          DenseMACWritePhase) ⊕ PublicHigherDerivativeTrim.Phase))))

private def macLiteralOutputAdmit {k : Nat} {hk : 0<k} : MacLiteralOutputPhase k hk → Bool
  | .inr (.inr (.inr (.inr (.inr .tail)))) => true
  | .inr (.inr (.inr (.inr (.inr .done)))) => true
  | _ => false

private abbrev MacLiteralSourceTapes (k : Nat) := MacIngressTapes k+1
private abbrev MacLiteralOutputTapes (k : Nat) := MacLiteralSourceTapes k+2

private def macLiteralTarget (k : Nat) (v : Bool) : Fin (MacLiteralSourceTapes k) :=
  (((denseMACFixedResidualUnframe k).address (seedPort 0 v)).castAdd 4).succ

private def macLiteralOut (k : Nat) (v : Bool) : Fin (MacLiteralOutputTapes k) :=
  (finTwoEquiv.symm v).natAdd (MacLiteralSourceTapes k)

private def macLiteralExtend (k : Nat) :
    ResidentTapeLanes (MacLiteralSourceTapes k) (MacLiteralOutputTapes k) :=
  macStaticLanes (fun j => j.castAdd 2) (by
    intro i j H
    exact Fin.ext (congrArg (fun q : Fin (MacLiteralOutputTapes k) => q.val) H))

private theorem macLiteralOutPark (k : Nat) (v : Bool) :
    (macLiteralExtend k).select (macLiteralOut k v)=none := by
  cases E : (macLiteralExtend k).select (macLiteralOut k v) with
  | none => rfl
  | some i =>
    have H := (macLiteralExtend k).exactSelect _ _ E
    have V := congrArg (fun q : Fin (MacLiteralOutputTapes k) => q.val) H
    change i.val=MacLiteralSourceTapes k+(finTwoEquiv.symm v).val at V
    have I := i.isLt
    omega

private def macLiteralOutputPair (k : Nat) (a : Bool × Bool) : Fin (MacLiteralOutputTapes k) :=
  if a.1 then macLiteralOut k a.2 else (macLiteralTarget k a.2).castAdd 2

private theorem macLiteralOutputPairInj (k : Nat) : Function.Injective (macLiteralOutputPair k) := by
  rintro ⟨s,v⟩ ⟨t,b⟩ H
  have E := congrArg (fun q : Fin (MacLiteralOutputTapes k) => q.val) H
  cases s <;> cases t
  · have V : macLiteralTarget k v=macLiteralTarget k b := Fin.ext E
    have Q : ((denseMACFixedResidualUnframe k).address (seedPort 0 v))=
        ((denseMACFixedResidualUnframe k).address (seedPort 0 b)) := by
      have U := congrArg (fun q : Fin (MacLiteralSourceTapes k) => q.val) V
      exact Fin.ext (by change _+1=_+1 at U; omega)
    have S := congrArg (denseMACFixedResidualUnframe k).select Q
    rw [(denseMACFixedResidualUnframe k).selected,(denseMACFixedResidualUnframe k).selected] at S
    have Z := Option.some.inj S
    have R : v=b := by
      cases v <;> cases b <;> first | rfl | cases Z
    exact congrArg (fun x => (false,x)) R
  · have B := (macLiteralTarget k v).isLt
    change (macLiteralTarget k v).val=MacLiteralSourceTapes k+(finTwoEquiv.symm b).val at E
    omega
  · have B := (macLiteralTarget k b).isLt
    change MacLiteralSourceTapes k+(finTwoEquiv.symm v).val=(macLiteralTarget k b).val at E
    omega
  · change MacLiteralSourceTapes k+(finTwoEquiv.symm v).val=
      MacLiteralSourceTapes k+(finTwoEquiv.symm b).val at E
    exact congrArg (fun x => (true,x)) (finTwoEquiv.symm.injective (Fin.ext (Nat.add_left_cancel E)))

private def macLiteralOutPorts (k : Nat) : ResidentTapeLanes 4 (MacLiteralOutputTapes k) :=
  macStaticLanes (fun j => macLiteralOutputPair k (macCompareLane j))
    (fun _ _ h => macCompareLane.injective (macLiteralOutputPairInj k h))

/-- The measured source continues from the literal cancellation halt
into the actual packed target serializer, with two extra output tapes. -/
def denseMACLiteralWithOutput {k : Nat} (hk : 0<k) (Hk : 1<k) (enter : ResidentControl k hk) :=
  macPaidThen (residentTapeMachine (macLiteralExtend k) (denseMACLiteralCapturedCancellation hk Hk enter))
    (denseMACOutputAtStart (macLiteralOutPorts k)) macLiteralOutputAdmit (.inl .scan)

/-- Consumes the actual first-halt receipt of literal cancellation.
Both valid terminal branches serialize their original target pair.
No mounted result is reconstructed at the handoff. -/
theorem mountedDenseMACLiteralWithOutput {k : Nat} (hk : 0<k) (Hk : 1<k)
    (enter : ResidentControl k hk)
    (s u : FixedBitMultitape.Config (MacLiteralOutputPhase k hk) (MacLiteralSourceTapes k))
    (bank : Fin (MacLiteralOutputTapes k) → Tape Bool) (cs : List PackedCell) (i : Nat)
    (Initial : ∀ q, bank (q.castAdd 2)=s.2 q)
    (Blank : ∀ v, bank (macLiteralOut k v)=prepackedWordTape [] [] v)
    (Done : (denseMACLiteralCapturedCancellation hk Hk enter).runToHalt i s=some (i,u))
    (Tag : (u.1=.inr (.inr (.inr (.inr (.inr .tail)))) ∨
      u.1=.inr (.inr (.inr (.inr (.inr .done))))))
    (On : ∀ v, u.2 (macLiteralTarget k v)=macPackedTape ⟨[],cs⟩ v) :
    let M := denseMACLiteralWithOutput hk Hk enter
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        (MacLiteralOutputPhase k hk ⊕ (DenseMACOutputPhase ⊕ DenseMACOutputRewindPhase))
        (MacLiteralOutputTapes k)),
      j ≤ i + 8*cs.length+6 ∧ M.runToHalt j (.inl s.1,bank)=some (j,out) ∧ out.1=.inr (.inr .done) ∧
      (∀ v, out.2 ((macLiteralTarget k v).castAdd 2)=macPackedTape ⟨cs.reverse,[]⟩ v) ∧
      ∀ v, out.2 (macLiteralOut k v)=prepackedWordTape [] (denseMACOutputWire cs) v := by
  let core := macLiteralExtend k
  let A := denseMACLiteralCapturedCancellation hk Hk enter
  let B := residentTapeMachine core A
  let ports := macLiteralOutPorts k
  let C := denseMACOutputAtStart ports
  have In : residentTapeView core (s.1,bank)=s := Prod.ext rfl (funext Initial)
  obtain ⟨Run,Stop,_⟩ := A.runToHalt_spec _ _ _ _ Done
  let v := B.run i (s.1,bank)
  obtain ⟨P,Keep⟩ := residentTapeRun core A (s.1,bank) i
  have View : residentTapeView core v=u := P.trans (by rw [In,Run])
  have Halt : B.step v=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      core A v (by rw [View]; exact Stop)
  have Ad : macLiteralOutputAdmit v.1=true := by
    have F := congrArg Prod.fst View
    change v.1=u.1 at F
    rcases Tag with T|T <;> (rw [F,T]; rfl)
  obtain ⟨n,N,Next⟩ := macPaidThen_first B C macLiteralOutputAdmit (.inl .scan) (s.1,bank) v i rfl Halt Ad
  have Address (side b : Bool) : ports.address (macComparePort side b)=macLiteralOutputPair k (side,b) := by
    change macLiteralOutputPair k (macCompareLane (macCompareLane.symm (side,b)))=_
    rw [Equiv.apply_symm_apply]
  have Read (b : Bool) : v.2 (ports.address (macComparePort false b))=macPackedTape ⟨[],cs⟩ b := by
    rw [Address]
    exact (congrFun (congrArg Prod.snd View) (macLiteralTarget k b)).trans (On b)
  have Empty (b : Bool) : v.2 (ports.address (macComparePort true b))=prepackedWordTape [] [] b := by
    rw [Address]
    exact (Keep _ (macLiteralOutPark k b)).trans (Blank b)
  obtain ⟨l,z,L,S,Ready,Original,Wire⟩ := mountedDenseMACOutputAtStart ports v.2 cs Read Empty
  obtain ⟨t,T,Exact⟩ := macPaidThen_finish B C macLiteralOutputAdmit (.inl .scan) (s.1,bank) v.2 z n l Next S
  refine ⟨t,(.inr z.1,z.2),by omega,Exact,congrArg Sum.inr Ready,?_,?_⟩
  · intro b
    have H := Original b
    rw [Address] at H
    exact H
  · intro b
    have H := Wire b
    rw [Address] at H
    exact H


private def macLiteralOutputBoot {k : Nat}
    (bank : Fin (MacIngressTapes k) → Tape Bool) (past wire : List Bool) :
    Fin (MacLiteralOutputTapes k) → Tape Bool :=
  Fin.addCases (Fin.cases (Tape.mk₂ past wire) bank) (fun _ => Tape.mk₁ [])

private theorem macPlainOutputWord (bits : List Bool) : prepackedWordTape [] bits true=Tape.mk₁ bits := by
  have E (b : Bool) : wordBitCode b true=b := by cases b <;> rfl
  simp only [prepackedWordTape,Tape.mk₁,List.map_nil,E]
  change Tape.mk₂ [] (List.map id bits)=_
  rw [List.map_id]

open Polynomial in
/-- The complete mounted source pass from the literal packed inputs to
the literal escaped result at its first bit. The other arithmetic inputs
are mounted before this pass; all output tapes start blank. -/
theorem mountedDenseMACLiteralEscapedResult {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (bank : Fin (MacIngressTapes k) → Tape Bool)
    (pre : List (ZMod p)) (a : ZMod p) (gs : List (ZMod p)) (ha : a≠0)
    (CanG : PublicFactorInputCodec.CanonicalDense gs) (Gm : (PublicFactorOutputCodec.ofDense gs).Monic)
    (Pos : 0<(PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (degree : (PublicFactorOutputCodec.ofDense gs).natDegree ≤
      (PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (IngressBlank : ∀ i v, bank (macIngressPort k i v)=prepackedWordTape [] [] v)
    (Blank : ∀ lane, bank (((denseMACFixedCaptureLanes k).address (macComparePort true lane)).castAdd 4) = seedPlace ⟨[],[]⟩ lane)
    (AtMod : ∀ lane, bank (((denseMACFixedNegLanes k).address (macComparePort false lane)).castAdd 4) =
      seedPlace ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ lane)
    (Rulers :
      ∀ i : Fin 4, i≠0 → ∀ v,
        let q := (denseMACFixedResidualCore k).address ((denseMACWidthThreePorts k).address (macWidthFanPort 3 i v))
        bank (q.castAdd 4)=seedPlace ⟨[],[]⟩ v)
    (PackInputs :
      let w := PublicNonmonicPowerIngress.mountedWidth p
      let xs := gs.map fun b => canonicalBits w b.val
      ∀ i : Fin 6, i≠1 → i≠3 → i≠4 → ∀ v,
        let q := (denseMACFixedResidualCore k).address (denseLivePairAddr k i v)
        bank (q.castAdd 4)=seedPlace ⟨[],denseLivePairWord xs [] [] [] i⟩ v)
    (Untouched :
      let active := macLiveCancellationEntry hk gs (-a)
      ∀ c, ¬macWidthOwned k c →
        let q := (denseMACFixedResidualCore k).address ((residentDenseNumber k).symm (macOldLift k c))
        bank (q.castAdd 4)=active.2 ((residentPackedNumber k).symm c))
    (Other : ∀ (i : Fin 6), i≠0 → ∀ v, bank (((denseMACFixedResidualFold k).words.address (macPort i v)).castAdd 4)=
      seedPlace (if i=2 then ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ else ⟨[],[]⟩) v)
    (BlankCount : ∀ v, bank (((denseMACFixedResidualFold k).count v).castAdd 4)=seedPlace ⟨[],[]⟩ v) (past : List Bool := []) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let x := pre++[a]
    let F := PublicFactorOutputCodec.ofDense x
    let G := PublicFactorOutputCodec.ofDense gs
    let total := x.length
    let active := macLiveCancellationEntry hk gs (-a)
    let xs := PublicFactorInputCodec.paddedCoefficients x
    let ys := PublicFactorInputCodec.paddedCoefficients gs
    let wire := prepackedStream (denseMACPackedInputFields xs ys)
    let M := denseMACLiteralWithOutput hk Hk active.1
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        (MacLiteralOutputPhase k hk ⊕ (DenseMACOutputPhase ⊕ DenseMACOutputRewindPhase))
        (MacLiteralOutputTapes k)) (kept : List (ZMod p)),
      j≤6*(xs.length+ys.length)+16+
        (residentDenseSourceCoefficientAt k+80)*(toomPointCount k)^(Nat.clog k (2*((2*w)*total)+1))+
        (8*(PublicFactorInputCodec.paddedCoefficients kept).length+6) ∧
      M.runToHalt j (.inl (.inl (0,.tag)),macLiteralOutputBoot bank past wire)=some (j,out) ∧
      out.1=.inr (.inr .done) ∧
      out.2 (macLiteralOut k true)=Tape.mk₁ (denseMACOutputWire (PublicFactorInputCodec.paddedCoefficients kept)) ∧
      (kept=[] ∨ PublicFactorInputCodec.CanonicalDense kept) ∧
      PublicFactorOutputCodec.ofDense kept=F-X^(F.natDegree-G.natDegree)*(G*C F.leadingCoeff) ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree ∧
      normalize (EuclideanDomain.gcd (PublicFactorOutputCodec.ofDense kept) G)=normalize (EuclideanDomain.gcd F G) ∧
      ∀ v, out.2 ((macLiteralTarget k v).castAdd 2)=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients kept).reverse,[]⟩ v := by
  let active := macLiveCancellationEntry hk gs (-a)
  let xs := PublicFactorInputCodec.paddedCoefficients (pre++[a])
  let ys := PublicFactorInputCodec.paddedCoefficients gs
  let wire := prepackedStream (denseMACPackedInputFields xs ys)
  let s : FixedBitMultitape.Config (MacLiteralOutputPhase k hk) (MacLiteralSourceTapes k) :=
    (.inl (0,.tag),Fin.cases (Tape.mk₂ past wire) bank)
  obtain ⟨i,u,kept,_,Bucket,Run,_,Shape,Value,Drop,Gcd,Result⟩ :=
    mountedDenseMACLiteralCapturedCancellation hk Hk bank pre a gs ha CanG Gm Pos degree
      IngressBlank Blank AtMod Rulers PackInputs Untouched Other BlankCount past
  have I (q : Fin (MacLiteralSourceTapes k)) : (macLiteralOutputBoot bank past wire) (q.castAdd 2)=s.2 q := by
    exact Fin.addCases_left q
  have B (v : Bool) : (macLiteralOutputBoot bank past wire) (macLiteralOut k v)=prepackedWordTape [] [] v := by
    exact (Fin.addCases_right (finTwoEquiv.symm v)).trans (by cases v <;> rfl)
  have Tag := Shape.imp And.right And.right
  obtain ⟨j,out,J,Done,Admit,Target,Output⟩ := mountedDenseMACLiteralWithOutput hk Hk active.1 s u
    (macLiteralOutputBoot bank past wire) (PublicFactorInputCodec.paddedCoefficients kept) i I B Run Tag Result
  refine ⟨j,out,kept,?_,Done,Admit,(Output true).trans (macPlainOutputWord _),
    Shape.imp And.left And.left,Value,Drop,Gcd,Target⟩
  exact J.trans (by omega)


private def macBootIndex (m : Nat) : Fin (m*2) ≃ Fin m × Bool :=
  (finProdFinEquiv (m:=m) (n:=2)).symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

private def macBootPort {m N : Nat} (ports : ResidentTapeLanes (m*2) N) (i : Fin m) (b : Bool) :=
  ports.address ((macBootIndex m).symm (i,b))

private def macBootBoard {m N : Nat} (ports : ResidentTapeLanes (m*2) N)
    (payload : Fin m → List Bool) (mounted : Nat) (q : Fin N) : Tape Bool :=
  match ports.select q with
    | none => Tape.mk₁ []
    | some j =>
      let (i,b) := macBootIndex m j
      if i.val < mounted then prepackedWordTape [] (payload i) b else Tape.mk₁ []

private def macBootFields {m : Nat} (payload : Fin m → List Bool) :
    (r : Nat) → r≤m → List (Fin m × List Bool)
  | 0,_ => []
  | r+1,h =>
      let i : Fin m := ⟨m-(r+1),by omega⟩
      (i,payload i)::macBootFields payload r (by omega)

private theorem macBootPortInjective {m N : Nat} (ports : ResidentTapeLanes (m*2) N)
    {i j : Fin m} {a b : Bool} (E : macBootPort ports i a=macBootPort ports j b) :
    (i,a)=(j,b) := by
  have K := congrArg ports.select E
  change ports.select (ports.address ((macBootIndex m).symm (i,a)))=
    ports.select (ports.address ((macBootIndex m).symm (j,b))) at K
  rw [ports.selected,ports.selected] at K
  exact (macBootIndex m).symm.injective (Option.some.inj K)

private theorem macBootBlank {m N : Nat} (ports : ResidentTapeLanes (m*2) N)
    (payload : Fin m → List Bool) (i : Fin m) (b : Bool) :
    macBootBoard ports payload i.val (macBootPort ports i b)=prepackedWordTape [] [] b := by
  simp only [macBootBoard,macBootPort,ports.selected,Equiv.apply_symm_apply,lt_self_iff_false,ite_false]
  cases b <;> rfl

private theorem macBootInstall {m N : Nat} (ports : ResidentTapeLanes (m*2) N)
    (payload : Fin m → List Bool) (i : Fin m) :
    prepackedInstall (macBootPort ports i) (prepackedWordTape [] (payload i))
      (macBootBoard ports payload i.val)=macBootBoard ports payload (i.val+1) := by
  funext q
  by_cases L : q=macBootPort ports i false
  · subst q
    simp only [prepackedInstall,ite_true,macBootBoard,macBootPort,ports.selected,Equiv.apply_symm_apply]
    rw [ite_eq_left (show i.val < i.val+1 by omega)]
  by_cases R : q=macBootPort ports i true
  · subst q
    rw [prepackedInstall,ite_eq_right L,ite_eq_left rfl]
    simp only [macBootBoard,macBootPort,ports.selected,Equiv.apply_symm_apply]
    rw [ite_eq_left (show i.val < i.val+1 by omega)]
  simp only [prepackedInstall,ite_eq_right L,ite_eq_right R,macBootBoard]
  cases E : ports.select q with
  | none => rfl
  | some t =>
    have H := ports.exactSelect _ _ E
    have I : (macBootIndex m t).1≠i := by
      intro G
      have S : ports.address t=macBootPort ports i (macBootIndex m t).2 := by
        unfold macBootPort
        rw [←G]
        exact congrArg ports.address ((macBootIndex m).symm_apply_apply t).symm
      cases B : (macBootIndex m t).2
      · exact L (H.symm.trans (B ▸ S))
      · exact R (H.symm.trans (B ▸ S))
    have F : ¬(macBootIndex m t).1.val=i.val := fun H => I (Fin.ext H)
    have Eq : ((macBootIndex m t).1.val < i.val+1) = ((macBootIndex m t).1.val < i.val) := propext (by omega)
    dsimp only
    simp only [Eq]

private def macBootTag {m : Nat} {Q : Type} (enter : Q) (t : Nat) : PrepackedControl m Q :=
  if H : t < m then .inl (⟨t,H⟩,.tag) else .inr enter

private theorem macBootRoute {m N : Nat} {Q : Type} (ports : ResidentTapeLanes (m*2) N)
    (enter : Q) (payload : Fin m → List Bool) (r : Nat) (H : r≤m) :
    PrepackedLoadRoute (macBootPort ports) enter (macBootFields payload r H)
      (macBootTag enter (m-r)) (macBootBoard ports payload (m-r)) (macBootBoard ports payload m) := by
  induction r with
  | zero =>
    simp only [Nat.sub_zero,macBootFields,macBootTag,dite_eq_right (not_lt_of_ge (le_refl m))]
    exact .done _
  | succ r IH =>
    let i : Fin m := ⟨m-(r+1),by omega⟩
    have B : macBootTag enter (m-(r+1))=.inl (i,.tag) := by
      unfold macBootTag
      rw [dite_eq_left i.isLt]
    have K : i.val+1=m-r := by dsimp [i]; omega
    have Next : prepackedNext enter i=macBootTag enter (m-r) := by
      unfold prepackedNext macBootTag
      simp only [K]
    rw [B]
    refine .more i (payload i) _ _ _ (fun a b E => congrArg Prod.snd
      (macBootPortInjective ports E)) (macBootBlank ports payload i) ?_
    rw [macBootInstall,K,Next]
    exact IH (by omega)

/-- The existing finite loader admits a fixed, ordered set of escaped fields
from the actual input tape. Any remaining suffix stays at the same head.
No payload, decoded image or route is supplied at run time except the wire. -/
theorem mountedDenseMACArityBootThen {m N : Nat} {Q : Type} (pos : 0<m)
    (ports : ResidentTapeLanes (m*2) N) (M : FixedBitMultitape Q N) (enter : Q)
    (payload : Fin m → List Bool) (past rest : List Bool) :
    let fields := macBootFields payload m (le_refl m)
    (prepackedMultitape M enter (macBootPort ports)).run (prepackedTicks fields)
      (.inl (⟨0,pos⟩,.tag),Fin.cases (Tape.mk₂ past (prepackedStream fields++rest))
        (fun _ => Tape.mk₁ []))=
    prepackedLift (Tape.mk₂ ((prepackedStream fields).reverse++past) rest) (enter,macBootBoard ports payload m) := by
  intro fields
  have E := macBootRoute ports enter payload m (le_refl m)
  have Z : macBootBoard ports payload 0=(fun _ => Tape.mk₁ []) := by
    funext j
    unfold macBootBoard
    cases C : ports.select j <;> simp only [Nat.not_lt_zero,ite_false]
  rw [Nat.sub_self,macBootTag,dite_eq_left pos,Z] at E
  exact prepackedMultitape_load M enter (macBootPort ports) E past rest


/-- The existing finite loader admits a fixed, ordered set of escaped fields
from the actual input tape. No payload, decoded image or route is supplied
at run time except the wire itself. -/
theorem mountedDenseMACArityBoot {m N : Nat} {Q : Type} (pos : 0<m)
    (ports : ResidentTapeLanes (m*2) N) (M : FixedBitMultitape Q N) (enter : Q)
    (payload : Fin m → List Bool) :
    let fields := macBootFields payload m (le_refl m)
    (prepackedMultitape M enter (macBootPort ports)).run (prepackedTicks fields)
      (prepackedInitial (⟨0,pos⟩ : Fin m) (prepackedStream fields))=
    prepackedLift (Tape.mk₂ (prepackedStream fields).reverse []) (enter,macBootBoard ports payload m) := by
  intro fields
  simpa only [List.append_nil,prepackedInitial,Tape.mk₁] using
    mountedDenseMACArityBootThen pos ports M enter payload [] []


private def macLiteralArithRoles (i : Fin 6) : MacCaptureRole :=
  (![.inl 17,.inl 1,.inl 7,.inl 4,.inl 6,.inr 3] : Fin 6 → MacCaptureRole) i

private def macLiteralArithPorts (k : Nat) : ResidentTapeLanes 12 (MacIngressTapes k) :=
  macStaticLanes (fun j => (macCaptureAddress k (macLiteralArithRoles (macNumber j).1,(macNumber j).2)).castAdd 4)
    (by
      intro i j H
      have E := macCaptureAddressInj k (Fin.ext (congrArg (fun q : Fin (MacIngressTapes k) => q.val) H))
      have K : Function.Injective macLiteralArithRoles := by decide
      apply macNumber.injective
      exact Prod.ext (K (congrArg Prod.fst E)) (congrArg (fun q : MacCaptureRole × Bool => q.2) E))

/-- The arithmetic words that must be mounted before the literal
cancellation. Scope is the given raw divisor and reciprocal seed;
this does not find or recompute either from another tape. -/
def denseMACLiteralArithWords {p : Nat} [Fact p.Prime] (gs : List (ZMod p)) : Fin 6 → List Bool :=
  let w := PublicNonmonicPowerIngress.mountedWidth p
  let div := canonicalBits w p
  ![(gs.map fun b => canonicalBits w b.val).flatten,
    canonicalBits (2*w) (2^(2*w)/p),div,List.replicate (2*w) false,List.replicate gs.length true,div]

/-- Fixed physical view of the six words, with blank on every other
track. A later loader must produce this view on the actual board. -/
def denseMACLiteralArithBoard {p : Nat} [Fact p.Prime] (k : Nat) (gs : List (ZMod p)) :
    Fin (MacIngressTapes k) → Tape Bool :=
  fun q => match (macLiteralArithPorts k).select q with
    | none => Tape.mk₁ []
    | some j => prepackedWordTape [] (denseMACLiteralArithWords gs (macNumber j).1) (macNumber j).2

private theorem macLiteralArithAt {p : Nat} [Fact p.Prime] (k : Nat) (gs : List (ZMod p))
    (i : Fin 6) (v : Bool) :
    denseMACLiteralArithBoard k gs ((macCaptureAddress k (macLiteralArithRoles i,v)).castAdd 4)=
      prepackedWordTape [] (denseMACLiteralArithWords gs i) v := by
  have E : (macLiteralArithPorts k).address (macPort i v)=
      (macCaptureAddress k (macLiteralArithRoles i,v)).castAdd 4 := by
    change (macCaptureAddress k (macLiteralArithRoles (macNumber (macNumber.symm (i,v))).1,
      (macNumber (macNumber.symm (i,v))).2)).castAdd 4=_
    rw [Equiv.apply_symm_apply]
  unfold denseMACLiteralArithBoard
  rw [←E,(macLiteralArithPorts k).selected]
  change prepackedWordTape [] (denseMACLiteralArithWords gs (macNumber (macNumber.symm (i,v))).1)
    (macNumber (macNumber.symm (i,v))).2=_
  rw [Equiv.apply_symm_apply]

private theorem macLiteralArithAway {p : Nat} [Fact p.Prime] (k : Nat) (gs : List (ZMod p))
    (q : Fin (MacIngressTapes k)) (H : ∀ i v, q≠(macCaptureAddress k (macLiteralArithRoles i,v)).castAdd 4) :
    denseMACLiteralArithBoard k gs q=Tape.mk₁ [] := by
  unfold denseMACLiteralArithBoard
  split
  · rfl
  · rename_i j E
    have V := (macLiteralArithPorts k).exactSelect _ _ E
    exact (H (macNumber j).1 (macNumber j).2 V.symm).elim

private theorem macLiteralArithTaggedAway {p : Nat} [Fact p.Prime] (k : Nat) (gs : List (ZMod p))
    (a : MacCaptureRole) (v : Bool) (H : ∀ i, a≠macLiteralArithRoles i) :
    denseMACLiteralArithBoard k gs ((macCaptureAddress k (a,v)).castAdd 4)=Tape.mk₁ [] := by
  apply macLiteralArithAway
  intro i b E
  exact H i (congrArg Prod.fst (macCaptureAddressInj k
    (Fin.ext (congrArg (fun q : Fin (MacIngressTapes k) => q.val) E))))

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 10000 in
/-- The six explicitly named arithmetic fields and blank workspace
supply every initial mounted-data premise of the literal source pass. -/
theorem denseMACLiteralArithBoard_ready {p k : Nat} [Fact p.Prime] (hk : 0<k)
    (gs : List (ZMod p)) (a : ZMod p) :
    let bank := denseMACLiteralArithBoard k gs
    (∀ i v, bank (macIngressPort k i v)=prepackedWordTape [] [] v) ∧
    (∀ lane, bank (((denseMACFixedCaptureLanes k).address (macComparePort true lane)).castAdd 4) = seedPlace ⟨[],[]⟩ lane) ∧
    (∀ lane, bank (((denseMACFixedNegLanes k).address (macComparePort false lane)).castAdd 4) =
      seedPlace ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ lane) ∧
    (
      ∀ i : Fin 4, i≠0 → ∀ v,
        let q := (denseMACFixedResidualCore k).address ((denseMACWidthThreePorts k).address (macWidthFanPort 3 i v))
        bank (q.castAdd 4)=seedPlace ⟨[],[]⟩ v) ∧
    (
      let w := PublicNonmonicPowerIngress.mountedWidth p
      let xs := gs.map fun b => canonicalBits w b.val
      ∀ i : Fin 6, i≠1 → i≠3 → i≠4 → ∀ v,
        let q := (denseMACFixedResidualCore k).address (denseLivePairAddr k i v)
        bank (q.castAdd 4)=seedPlace ⟨[],denseLivePairWord xs [] [] [] i⟩ v) ∧
    (
      let active := macLiveCancellationEntry hk gs (-a)
      ∀ c, ¬macWidthOwned k c →
        let q := (denseMACFixedResidualCore k).address ((residentDenseNumber k).symm (macOldLift k c))
        bank (q.castAdd 4)=active.2 ((residentPackedNumber k).symm c)) ∧
    (∀ (i : Fin 6), i≠0 → ∀ v, bank (((denseMACFixedResidualFold k).words.address (macPort i v)).castAdd 4)=
      seedPlace (if i=2 then ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ else ⟨[],[]⟩) v) ∧
    (∀ v, bank (((denseMACFixedResidualFold k).count v).castAdd 4)=seedPlace ⟨[],[]⟩ v) := by
  let bank := denseMACLiteralArithBoard k gs
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j v
    cases v
    · change denseMACLiteralArithBoard k gs (j.natAdd (residentDenseTapeCount k+16))=_
      apply macLiteralArithAway
      intro i b E
      have V := congrArg (fun q : Fin (MacIngressTapes k) => q.val) E
      change residentDenseTapeCount k+16+j.val=(macCaptureAddress k (macLiteralArithRoles i,b)).val at V
      have I := (macCaptureAddress k (macLiteralArithRoles i,b)).isLt
      omega
    · change denseMACLiteralArithBoard k gs (((denseMACFixedAlignLanes k).address j).castAdd 4)=_
      change denseMACLiteralArithBoard k gs
        ((macCaptureAddress k (macFixedAlignRole (macCompareLane j).1,(macCompareLane j).2)).castAdd 4)=_
      apply macLiteralArithTaggedAway
      intro i
      cases (macCompareLane j).1 <;> fin_cases i <;> decide
  · intro v
    have H := (denseMACFixedCaptureLinks k).2.2.1 v
    rw [H]
    exact macLiteralArithTaggedAway k gs (.inl 18) v (by decide)
  · intro v
    rw [(denseMACFixedCaptureLinks k).2.2.2 v,denseMACWidthThreePorts_exact]
    exact macLiteralArithAt k gs 2 v
  · intro i h v
    rw [denseMACWidthThreePorts_exact]
    exact macLiteralArithTaggedAway k gs (.inl (macWidthThreeLane i)) v
      (by fin_cases i <;> first | contradiction | decide)
  · intro w xs i h j s v
    fin_cases i
    · have E := macLiteralArithAt k gs 0 v
      rw [prepackedWordTape_eq] at E
      exact E
    · exact (h rfl).elim
    · exact macLiteralArithTaggedAway k gs (.inl 15) v (by decide)
    · exact (j rfl).elim
    · exact (s rfl).elim
    · exact macLiteralArithTaggedAway k gs (.inl 16) v (by decide)
  · intro active c h
    change bank _=(macLiveEntry k hk _).2 _
    rw [(mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentBankAddressAt)]
    rcases c with ⟨lane,v⟩|c
    · rcases lane with i|i
      · fin_cases i
        · exact macLiteralArithTaggedAway k gs (.inl 0) v (by decide)
        · have E := macLiteralArithAt k gs 1 v
          rw [prepackedWordTape_eq] at E
          exact E
        · exact macLiteralArithTaggedAway k gs (.inl 2) v (by decide)
        · exact macLiteralArithTaggedAway k gs (.inl 3) v (by decide)
        · have E := macLiteralArithAt k gs 3 v
          rw [prepackedWordTape_eq] at E
          exact E
        · exact macLiteralArithTaggedAway k gs (.inl 5) v (by decide)
        · have E := macLiteralArithAt k gs 4 v
          rw [prepackedWordTape_eq] at E
          exact E
        · exact (h (show (7 : Fin 17)=7 ∨ (7 : Fin 17)=9 ∨ (7 : Fin 17)=15 ∨ (7 : Fin 17)=16 by decide)).elim
        · exact macLiteralArithTaggedAway k gs (.inl 8) v (by decide)
        · exact (h (show (9 : Fin 17)=7 ∨ (9 : Fin 17)=9 ∨ (9 : Fin 17)=15 ∨ (9 : Fin 17)=16 by decide)).elim
        · exact macLiteralArithTaggedAway k gs (.inl 10) v (by decide)
        · exact macLiteralArithTaggedAway k gs (.inl 11) v (by decide)
        · exact macLiteralArithTaggedAway k gs (.inl 12) v (by decide)
        · exact macLiteralArithTaggedAway k gs (.inl 13) v (by decide)
        · exact macLiteralArithTaggedAway k gs (.inl 14) v (by decide)
        · exact (h (show (15 : Fin 17)=7 ∨ (15 : Fin 17)=9 ∨ (15 : Fin 17)=15 ∨ (15 : Fin 17)=16 by decide)).elim
        · exact (h (show (16 : Fin 17)=7 ∨ (16 : Fin 17)=9 ∨ (16 : Fin 17)=15 ∨ (16 : Fin 17)=16 by decide)).elim
      · apply macLiteralArithAway
        intro j b E
        have V := congrArg (fun q : Fin (MacIngressTapes k) => q.val) E
        fin_cases j <;> first |
          (have T := (residentDenseNumber k).symm.injective (Fin.ext V); cases T) |
          (have Q := ((residentDenseNumber k).symm (.inl (.inr i,v))).isLt
           change ((residentDenseNumber k).symm (.inl (.inr i,v))).val =
             residentDenseTapeCount k+_ at V; omega)
    · have Empty : bank (((denseMACFixedResidualCore k).address
            ((residentDenseNumber k).symm (macOldLift k (.inr c)))).castAdd 4)=Tape.mk₁ [] := by
        apply macLiteralArithAway
        intro j b E
        have V := congrArg (fun q : Fin (MacIngressTapes k) => q.val) E
        fin_cases j <;> first |
          (have T := (residentDenseNumber k).symm.injective (Fin.ext V); cases T) |
          (have Q := ((residentDenseNumber k).symm (.inr c)).isLt
           change ((residentDenseNumber k).symm (.inr c)).val =
             residentDenseTapeCount k+_ at V; omega)
      refine Empty.trans ?_
      rcases c with j|j
      · rfl
      · cases j; rfl

  · intro i h v
    change bank (((macCaptureLanes k macNumber macFixedFoldRole (by decide)).address
      (macNumber.symm (i,v))).castAdd 4) = _
    rw [macCaptureLanes_address]
    fin_cases i
    · exact (h rfl).elim
    · exact macLiteralArithTaggedAway k gs (.inr 2) v (by decide)
    · exact macLiteralArithAt k gs 5 v
    · exact macLiteralArithTaggedAway k gs (.inr 4) v (by decide)
    · exact macLiteralArithTaggedAway k gs (.inr 5) v (by decide)
    · exact macLiteralArithTaggedAway k gs (.inr 6) v (by decide)
  · intro v
    exact macLiteralArithTaggedAway k gs (.inr 7) v (by decide)


private def macLiteralArithWide (k : Nat) :
    ResidentTapeLanes 12 (MacIngressTapes k+2) :=
  macStaticLanes (fun j => ((macLiteralArithPorts k).address j).castAdd 2) (by
    intro i j E
    have H : (macLiteralArithPorts k).address i=(macLiteralArithPorts k).address j :=
      Fin.ext (congrArg (fun q : Fin (MacIngressTapes k+2) => q.val) E)
    have S := congrArg (macLiteralArithPorts k).select H
    rw [(macLiteralArithPorts k).selected,(macLiteralArithPorts k).selected] at S
    exact Option.some.inj S)

private theorem macLiteralArithWideSelect (k : Nat) (q : Fin (MacIngressTapes k)) :
    (macLiteralArithWide k).select (q.castAdd 2)=(macLiteralArithPorts k).select q := by
  cases E : (macLiteralArithPorts k).select q with
  | none =>
    cases V : (macLiteralArithWide k).select (q.castAdd 2) with
    | none => rfl
    | some j =>
      have A := (macLiteralArithWide k).exactSelect _ _ V
      have W : (macLiteralArithPorts k).address j=q :=
        Fin.ext (congrArg (fun x : Fin (MacIngressTapes k+2) => x.val) A)
      rw [←W,(macLiteralArithPorts k).selected] at E
      cases E
  | some j =>
    have W := (macLiteralArithPorts k).exactSelect _ _ E
    have A : (macLiteralArithWide k).address j=q.castAdd 2 := congrArg (fun z => z.castAdd 2) W
    rw [←A,(macLiteralArithWide k).selected]

private theorem macLiteralArithWidePark (k : Nat) (q : Fin 2) :
    (macLiteralArithWide k).select (q.natAdd (MacIngressTapes k))=none := by
  cases V : (macLiteralArithWide k).select (q.natAdd (MacIngressTapes k)) with
  | none => rfl
  | some j =>
    have A := (macLiteralArithWide k).exactSelect _ _ V
    have E := congrArg (fun t : Fin (MacIngressTapes k+2) => t.val) A
    change ((macLiteralArithPorts k).address j).val=MacIngressTapes k+q.val at E
    have H := ((macLiteralArithPorts k).address j).isLt
    omega

private theorem macLiteralArithBootBoard {p : Nat} [Fact p.Prime] (k : Nat) (gs : List (ZMod p)) :
    macBootBoard (macLiteralArithWide k) (denseMACLiteralArithWords gs) 6=
      Fin.addCases (denseMACLiteralArithBoard k gs) (fun _ : Fin 2 => Tape.mk₁ []) := by
  funext q
  refine Fin.addCases (fun q => ?_) (fun q => ?_) q
  · rw [Fin.addCases_left]
    unfold macBootBoard denseMACLiteralArithBoard
    rw [macLiteralArithWideSelect]
    cases S : (macLiteralArithPorts k).select q with
    | none => rfl
    | some j =>
      have B := (macBootIndex 6 j).1.isLt
      change (if (macBootIndex 6 j).1.val < 6 then
        prepackedWordTape [] (denseMACLiteralArithWords gs (macBootIndex 6 j).1) (macBootIndex 6 j).2
        else Tape.mk₁ []) = _
      rw [ite_eq_left B]
      rfl
  · rw [Fin.addCases_right]
    unfold macBootBoard
    rw [macLiteralArithWidePark]

private def macArithPreloadStop (n : Nat) : FixedBitMultitape Unit n :=
  ⟨inferInstance,fun _ _ => none⟩

private def macArithPreloadReady : PrepackedControl 6 Unit → Bool
  | .inr () => true
  | _ => false

def denseMACLiteralArithFields {p : Nat} [Fact p.Prime] (gs : List (ZMod p)) : List (Fin 6 × List Bool) :=
  macBootFields (denseMACLiteralArithWords gs) 6 (le_refl 6)

def denseMACLiteralArithPreloader (k : Nat) :=
  prepackedMultitape (macArithPreloadStop (MacIngressTapes k+2)) ()
    (macBootPort (m:=6) (macLiteralArithWide k))

/-- The measured source reads the six escaped arithmetic words into
their actual pairs from a blank board. It leaves the next part of the
wire untouched at the same head and keeps both future output tapes blank. -/
theorem mountedDenseMACLiteralArithPreload {p : Nat} [Fact p.Prime] (k : Nat)
    (gs : List (ZMod p)) (rest : List Bool) :
    let fields := denseMACLiteralArithFields gs
    let M := denseMACLiteralArithPreloader k
    let t := M.run (prepackedTicks fields) (prepackedInitial (0 : Fin 6)
      (prepackedStream fields++rest))
    t=prepackedLift (Tape.mk₂ (prepackedStream fields).reverse rest)
      ((),Fin.addCases (denseMACLiteralArithBoard k gs) (fun _ : Fin 2 => Tape.mk₁ [])) ∧
    M.step t=none ∧ macArithPreloadReady t.1=true := by
  intro fields M t
  have Run := mountedDenseMACArityBootThen (by decide : 0<6) (macLiteralArithWide k)
    (macArithPreloadStop (MacIngressTapes k+2)) () (denseMACLiteralArithWords gs) [] rest
  have E : t=prepackedLift (Tape.mk₂ (prepackedStream fields).reverse rest)
      ((),Fin.addCases (denseMACLiteralArithBoard k gs) (fun _ : Fin 2 => Tape.mk₁ [])) := by
    rw [macLiteralArithBootBoard] at Run
    simp only [List.append_nil] at Run
    exact Run
  refine ⟨E,?_,?_⟩
  · rw [E]
    rfl
  · rw [E]
    rfl


private theorem macSourceExtendAssoc {n : Nat}
    (source : Tape Bool) (board : Fin n → Tape Bool) (extra : Fin 2 → Tape Bool) :
    Fin.cases (motive:=fun _ => Tape Bool) source
      (Fin.addCases (motive:=fun _ => Tape Bool) board extra) =
    Fin.addCases (motive:=fun _ => Tape Bool)
      (Fin.cases (motive:=fun _ => Tape Bool) source board) extra := by
  funext q
  refine Fin.cases ?_ (fun i => ?_) q
  · rfl
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change Fin.addCases (motive:=fun _ => Tape Bool) board extra (j.castAdd 2)=
        Fin.addCases (motive:=fun _ => Tape Bool)
          (Fin.cases (motive:=fun _ => Tape Bool) source board) extra ((j.castAdd 2).succ)
      have I : (j.castAdd 2).succ=j.succ.castAdd 2 := rfl
      rw [I,Fin.addCases_left,Fin.addCases_left]
      rfl
    · change Fin.addCases (motive:=fun _ => Tape Bool) board extra (j.natAdd n)=
        Fin.addCases (motive:=fun _ => Tape Bool)
          (Fin.cases (motive:=fun _ => Tape Bool) source board) extra ((j.natAdd n).succ)
      have I : (j.natAdd n).succ=j.natAdd (n+1) := Fin.ext (by
        change n+j.val+1=(n+1)+j.val
        omega)
      rw [I,Fin.addCases_right,Fin.addCases_right]

private def macLiteralStaticEntry (k : Nat) (hk : 0<k) : ResidentControl k hk :=
  (macLiveEntry k hk (fun _ => [])).1

private theorem macLiteralStaticEntry_eq {k p : Nat} [Fact p.Prime] (hk : 0<k)
    (gs : List (ZMod p)) (a : ZMod p) :
    (macLiveCancellationEntry hk gs a).1=macLiteralStaticEntry k hk := rfl

/-- Fixed source controller with an input-independent arithmetic entry.
The two loaders share one literal input head. -/
def denseMACFullLiteralPass {k : Nat} (hk : 0<k) (Hk : 1<k) :=
  macPaidThen (denseMACLiteralArithPreloader k) (denseMACLiteralWithOutput hk Hk (macLiteralStaticEntry k hk))
    macArithPreloadReady (.inl (.inl (0,.tag)))

open Polynomial in
/-- One measured monic cancellation from a single escaped wire and
otherwise blank work tapes. The supplied raw arithmetic words, including
the reciprocal seed, are explicitly part of the ordinary wire. -/
theorem mountedDenseMACFullLiteralPass {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (pre : List (ZMod p)) (a : ZMod p) (gs : List (ZMod p))
    (ha : a≠0) (CanG : PublicFactorInputCodec.CanonicalDense gs) (Gm : (PublicFactorOutputCodec.ofDense gs).Monic)
    (Pos : 0<(PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (degree : (PublicFactorOutputCodec.ofDense gs).natDegree ≤
      (PublicFactorOutputCodec.ofDense (pre++[a])).natDegree) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let x := pre++[a]
    let F := PublicFactorOutputCodec.ofDense x
    let G := PublicFactorOutputCodec.ofDense gs
    let xs := PublicFactorInputCodec.paddedCoefficients x
    let ys := PublicFactorInputCodec.paddedCoefficients gs
    let fields := denseMACLiteralArithFields gs
    let data := prepackedStream (denseMACPackedInputFields xs ys)
    let wire := prepackedStream fields++data
    let s := prepackedInitial (0 : Fin 6) wire
    let M := denseMACFullLiteralPass hk Hk
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        (PrepackedControl 6 Unit ⊕
          (MacLiteralOutputPhase k hk ⊕ (DenseMACOutputPhase ⊕ DenseMACOutputRewindPhase)))
        (MacLiteralOutputTapes k)) (kept : List (ZMod p)),
      j≤prepackedTicks fields+1+(6*(xs.length+ys.length)+16+
        (residentDenseSourceCoefficientAt k+80)*(toomPointCount k)^(Nat.clog k (2*((2*w)*x.length)+1))+
        (8*(PublicFactorInputCodec.paddedCoefficients kept).length+6)) ∧
      M.runToHalt j (.inl s.1,s.2)=some (j,out) ∧ out.1=.inr (.inr (.inr .done)) ∧
      out.2 (macLiteralOut k true)=Tape.mk₁ (denseMACOutputWire (PublicFactorInputCodec.paddedCoefficients kept)) ∧
      (kept=[] ∨ PublicFactorInputCodec.CanonicalDense kept) ∧
      PublicFactorOutputCodec.ofDense kept=F-X^(F.natDegree-G.natDegree)*(G*C F.leadingCoeff) ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree ∧
      normalize (EuclideanDomain.gcd (PublicFactorOutputCodec.ofDense kept) G)=normalize (EuclideanDomain.gcd F G) := by
  let fields := denseMACLiteralArithFields gs
  let xs := PublicFactorInputCodec.paddedCoefficients (pre++[a])
  let ys := PublicFactorInputCodec.paddedCoefficients gs
  let data := prepackedStream (denseMACPackedInputFields xs ys)
  let wire := prepackedStream fields ++ data
  let s : FixedBitMultitape.Config (PrepackedControl 6 Unit) (MacLiteralOutputTapes k) :=
    prepackedInitial (0 : Fin 6) wire
  let A := denseMACLiteralArithPreloader k
  let B := denseMACLiteralWithOutput hk Hk (macLiteralStaticEntry k hk)
  let M := denseMACFullLiteralPass hk Hk
  let v := A.run (prepackedTicks fields) s
  obtain ⟨Image,Halt,Ad⟩ := mountedDenseMACLiteralArithPreload k gs data
  obtain ⟨IngressBlank,Blank,AtMod,Rulers,PackInputs,Untouched,Other,BlankCount⟩ :=
    denseMACLiteralArithBoard_ready hk gs a
  obtain ⟨l,u,kept,Cost,Done,Tag,Wire,Shape,Value,Drop,Gcd,_⟩ :=
    mountedDenseMACLiteralEscapedResult hk Hk (denseMACLiteralArithBoard k gs) pre a gs ha CanG Gm Pos degree
      IngressBlank Blank AtMod Rulers PackInputs Untouched Other BlankCount (prepackedStream fields).reverse
  have E : v.2=macLiteralOutputBoot (denseMACLiteralArithBoard k gs) (prepackedStream fields).reverse data := by
    have H := congrArg Prod.snd Image
    have Assoc := macSourceExtendAssoc (Tape.mk₂ (prepackedStream fields).reverse data)
      (denseMACLiteralArithBoard k gs) (fun _ : Fin 2 => Tape.mk₁ [])
    exact H.trans Assoc
  have D : B.runToHalt l (.inl (.inl (0,.tag)),v.2)=some (l,u) := by
    rw [E]
    exact Done
  obtain ⟨i,I,Next⟩ := macPaidThen_first A B macArithPreloadReady (.inl (.inl (0,.tag)))
    s v (prepackedTicks fields) rfl Halt Ad
  obtain ⟨t,T,Exact⟩ := macPaidThen_finish A B macArithPreloadReady (.inl (.inl (0,.tag)))
    s v.2 u i l Next D
  refine ⟨t,(.inr u.1,u.2),kept,?_,Exact,congrArg Sum.inr Tag,Wire,Shape,Value,Drop,Gcd⟩
  exact T.trans (Nat.add_le_add I Cost)


section OrdinaryBootAdmission

open Turing.MultiTapeTM.HennieStearns

private def macOrdinaryBootBank {n : Nat} (i : Fin n) (w : List Bool) (j : Fin n) : Tape Bool :=
  if j=i then Tape.mk₁ w else Tape.mk₁ []

private theorem macOrdinaryBootImage {n : Nat} {Q : Type} (i : Fin n) (w : List Bool) (q : Q) :
    ordinaryBootSource i w (some q)=image (some q) (macOrdinaryBootBank i w) (fun _ => 0) := by
  refine Cfg.ext ?_ ?_ ?_ ?_ ?_ <;> try rfl
  funext j z
  change (if j=i ∧ 0≤z then letter (w.getD z.toNat false) else none) =
    letter ((macOrdinaryBootBank i w j).nth (z-0))
  rw [sub_zero]
  have F := (mac_origin CSLibReciprocalAdmission PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.mkOneAt)
  by_cases E : j=i
  · rw [show macOrdinaryBootBank i w j=Tape.mk₁ w from ite_eq_left E,F]
    simp only [E,true_and]
    split <;> rfl
  · rw [show macOrdinaryBootBank i w j=Tape.mk₁ [] from ite_eq_right E,F]
    simp [E,List.getD,letter]

/-- From the actual paid boot at depth J, run the imported simulator
to the exact source first-halt receipt. The source control and the input
lane need not belong to the older prepacked arithmetic program. -/
theorem mountedDenseMACOrdinaryAdmittedReady {n : Nat} {Q : Type}
    (i : Fin n) (q₀ : Q) (w : List Bool) (J : Nat) (W : w.length≤2^J)
    (M : FixedBitMultitape Q n) (budget t : Nat) (out : FixedBitMultitape.Config Q n)
    (E : M.runToHalt budget (q₀,macOrdinaryBootBank i w)=some (t,out)) :
    let H := (machine M q₀).hennieStearns
    let c₀ := ordinaryBootSource i w (some q₀)
    ∃ (T J' : Nat) (Z : Fin n → ZTrack Unit) (p : Fin n → ℤ),
      T ≤ (80*n+2)*(t+2)*(Nat.log 2 (t+2)+1) ∧
      let ready := H.runFrom (recordedCfg c₀ J) T
      (bootAdmissionMachine i M q₀).runFrom ((bootFinal i w J).mapState (Option.map Sum.inl))
          (1+T) = ready.mapState (Option.map Sum.inr) ∧
      Rep (image none out.2 p) Z J' ready ∧ ready.state=some (.apply none) ∧ ready.output=[] ∧
      ∀ a z, recordedBit (Z a) J' z=(out.2 a).nth z := by
  intro H c₀
  have B : c₀ = image (some q₀) (macOrdinaryBootBank i w) (fun _ => 0) := macOrdinaryBootImage i w q₀
  have S := ordinaryBootSource_support i w (some q₀) J W
  obtain ⟨p,R,L⟩ := run_ready M q₀ (q₀,macOrdinaryBootBank i w) out (fun _ => 0) budget t E
  obtain ⟨_,All⟩ := (machine M q₀).hennieStearns_recorded_prefix_at_depth c₀ J S
  have L' : _ := B.symm ▸ L
  obtain ⟨T,K⟩ := All (t+1) L'
  have live : ((machine M q₀).runFrom c₀ (t+1)).state ≠ none := by
    rw [B]
    rw [R]
    exact Option.some_ne_none _
  obtain ⟨Z,J',Rep0⟩ := K.rep live
  have R' : Rep (image (Q:=_) none out.2 p) Z J' (H.runFrom (recordedCfg c₀ J) T) :=
    (show (machine M q₀).runFrom c₀ (t+1)=image none out.2 p from B.symm ▸ R) ▸ Rep0
  refine ⟨T,J',Z,p,K.time_le,?_,R',congrArg Cfg.state R'.eq,congrArg Cfg.output R'.eq,
    recordedBit_eq R'⟩
  rw [MultiTapeTM.runFrom_add]
  change (bootAdmissionMachine i M q₀).runFrom
    ((bootAdmissionMachine i M q₀).step ((bootFinal i w J).mapState (Option.map Sum.inl))) T = _
  rw [bootAdmission_step i M q₀ w J W,bootAdmission_run]

private theorem macFullLiteralBootBank (k : Nat) (w : List Bool) :
    macOrdinaryBootBank (0 : Fin (MacLiteralOutputTapes k)) w =
      Fin.cases (Tape.mk₁ w) (fun _ => Tape.mk₁ []) := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · unfold macOrdinaryBootBank
    rw [ite_eq_right (Fin.succ_ne_zero i)]
    rfl

/-- The measured one-wire cancellation receipt can enter the actual
two-work-tape simulator from completed ordinary boot, without changing
the source program or supplying a simulated output. This theorem stops
at simulator readiness, before serialization to two binary tapes. -/
theorem mountedDenseMACFullLiteralAdmitted {k : Nat} (hk : 0<k) (Hk : 1<k)
    (w : List Bool) (J : Nat) (W : w.length≤2^J)
    (budget t : Nat) (out : FixedBitMultitape.Config
      (PrepackedControl 6 Unit ⊕
        (MacLiteralOutputPhase k hk ⊕ (DenseMACOutputPhase ⊕ DenseMACOutputRewindPhase)))
      (MacLiteralOutputTapes k))
    (E : (denseMACFullLiteralPass hk Hk).runToHalt budget
      (.inl (.inl (0,.tag)),Fin.cases (Tape.mk₁ w) (fun _ => Tape.mk₁ []))=some (t,out)) :
    let M := denseMACFullLiteralPass hk Hk
    let q₀ : PrepackedControl 6 Unit ⊕
        (MacLiteralOutputPhase k hk ⊕ (DenseMACOutputPhase ⊕ DenseMACOutputRewindPhase)) := .inl (.inl (0,.tag))
    let i : Fin (MacLiteralOutputTapes k) := 0
    ∃ (T J' : Nat) (Z : Fin (MacLiteralOutputTapes k) → ZTrack Unit)
      (p : Fin (MacLiteralOutputTapes k) → ℤ),
      T ≤ (80*MacLiteralOutputTapes k+2)*(t+2)*(Nat.log 2 (t+2)+1) ∧
      let ready := (machine M q₀).hennieStearns.runFrom (recordedCfg (ordinaryBootSource i w (some q₀)) J) T
      (bootAdmissionMachine i M q₀).runFrom ((bootFinal i w J).mapState (Option.map Sum.inl))
          (1+T) = ready.mapState (Option.map Sum.inr) ∧
      Rep (image none out.2 p) Z J' ready ∧ ready.state=some (.apply none) ∧ ready.output=[] ∧
      ∀ a z, recordedBit (Z a) J' z=(out.2 a).nth z := by
  intro M q₀ i
  exact mountedDenseMACOrdinaryAdmittedReady i q₀ w J W M budget t out (by
    rw [show i=0 from rfl,macFullLiteralBootBank]
    exact E)

end OrdinaryBootAdmission

section OrdinarySerial

open Turing.MultiTapeTM.HennieStearns

set_option maxHeartbeats 1500000 in
/-- Paid ordinary mirror, boot, simulation and serial drain for a fixed
source program with arbitrary virtual input and output lanes. The sole
arithmetic receipt is that actual source's first halt. -/
theorem mountedDenseMACOrdinarySerial {m n : Nat} {Q : Type} (fields : List (List Bool))
    (Count : fields.length=m+1) (i o : Fin n) (M : FixedBitMultitape Q n) (q₀ : Q)
    (budget t : Nat) (out : FixedBitMultitape.Config Q n) (bits : List Bool)
    (E : M.runToHalt budget (q₀,macOrdinaryBootBank i (bootWire fields))=some (t,out))
    (Word : out.2 o=Tape.mk₁ (prepackedField bits)) :
    let w := bootWire fields
    let J := bootDepth w
    let c₀ := ordinaryBootSource i w (some q₀)
    let P := serialTwoTape m i o M q₀
    let start := serialTwoTapeStart w
    ∃ (b T U J' : Nat) (x : ℤ),
      b≤54*w.length ∧ T≤(80*n+2)*(t+2)*(Nat.log 2 (t+2)+1) ∧
      U≤zs J'+(prepackedField bits).length+5 ∧
      U≤max (zs J) (T+1)+(prepackedField bits).length+5 ∧
      let ready := (machine M q₀).hennieStearns.runFrom (recordedCfg c₀ J) T
      let cost := (3*w.length+3+1)+(b+(1+T))+U+1
      P.runFrom start cost =
        (drainBoard .done (ready.workTapes 0) (drainTape false (prepackedField bits)) x 1).mapState
          (fun _ => none) ∧
      ∀ j<cost, (P.runFrom start j).state≠none := by
  intro w J c₀ P start
  let a := 3*w.length+3
  let mirror := (bootMachine m i).runFrom (bootStart (m:=m) w) a
  have Mirror : mirror =
      bootBoard .ready (centreOnly (bootCentre i (w.getD 0 false)))
        (bootMirrorTape w (w.length-1) true) 0 1 := mountedBootMirror i m fields Count
  have mState : mirror.state=some .ready := by rw [Mirror]; rfl
  have mInput : mirror.inputPos=0 := by rw [Mirror]; rfl
  have mOutput : mirror.output=[] := by rw [Mirror]; rfl
  obtain ⟨b,BC,Reached,W⟩ := mountedRepeatedBoot i m fields Count
  change (bootLoopMachine i).runFrom (bootLoopStart mirror) b=bootFinal i w J at Reached
  obtain ⟨T,J',Z,p,Bound,Admit,Rep0,Phase,Stream,View⟩ :=
    mountedDenseMACOrdinaryAdmittedReady i q₀ w J W M budget t out E
  let ready := (machine M q₀).hennieStearns.runFrom (recordedCfg c₀ J) T
  have R : Rep (image none out.2 p) Z J' ready := Rep0
  have readyState : ready.state=some (.apply none) := Phase
  have readyIn : ready.inputPos=0 := Fin.ext R.pos
  have readyOut : ready.output=[] := Stream
  obtain ⟨U,x,Clock,_,DB,Drain⟩ := mountedDrain R o bits (fun j => by
    rw [View o (j:ℤ),Word]
    exact (mac_origin CSLibReciprocalTwoTape PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.nthWire) _ j)
  have Ext := drainExtent_le _ _ _ _ Z J J' T rfl rfl
    (congrArg (fun c => c.workTapes 0) R.eq) rfl
  have DB' : U≤max (zs J) (T+1)+(prepackedField bits).length+5 := by omega
  have M1 : P.runFrom start a = mirror.mapState (Option.map Sum.inl) :=
    (mac_origin CSLibReciprocalTwoTape PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.mirrorLift) i o M q₀ _ a (by change mirror.state≠none; simp [mState])
  have M2 : P.runFrom start (a+1) =
      ((bootLoopStart mirror).mapState (Option.map Sum.inl)).mapState (Option.map (mac_origin CSLibReciprocalTwoTape PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.middleTag)) := by
    rw [MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,M1]
    exact (mac_origin CSLibReciprocalTwoTape PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.toMiddle) i o M q₀ mirror mState mInput mOutput
  have B1 : (bootAdmissionMachine i M q₀).runFrom
      ((bootLoopStart mirror).mapState (Option.map Sum.inl)) (b+(1+T)) =
      ready.mapState (Option.map Sum.inr) := by
    rw [MultiTapeTM.runFrom_add,(mac_origin CSLibReciprocalTwoTape PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.bootLift) i M q₀ _ b (by rw [Reached]; exact Option.some_ne_none _),
      Reached]
    exact Admit
  let mid := (a+1)+(b+(1+T))
  have M3 : P.runFrom start mid = (ready.mapState (Option.map Sum.inr)).mapState
      (Option.map (mac_origin CSLibReciprocalTwoTape PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.middleTag)) := by
    dsimp only [mid]
    rw [MultiTapeTM.runFrom_add,M2,(mac_origin CSLibReciprocalTwoTape PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.middleLift) i o M q₀ _ _ (by rw [B1]; simp [readyState]),B1]
  let u := U-1
  have UP : U=1+u := by dsimp [u]; omega
  let done := drainBoard .done (ready.workTapes 0) (drainTape false (prepackedField bits)) x 1
  have DL : (drainMachine o).runFrom ((drainMachine o).step (drainStart ready)) u=done := by
    rw [←MultiTapeTM.runFrom_one,←MultiTapeTM.runFrom_add,←UP]
    exact Drain
  have M4 : P.runFrom start (mid+U) = done.mapState (Option.map (mac_origin CSLibReciprocalTwoTape PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.finishTag)) := by
    rw [MultiTapeTM.runFrom_add,M3,UP,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,
      (mac_origin CSLibReciprocalTwoTape PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.toDrain) i o M q₀ ready readyState readyIn readyOut,
      (mac_origin CSLibReciprocalTwoTape PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.drainLift) i o M q₀ _ _ (by rw [DL]; exact Option.some_ne_none _),DL]
  refine ⟨b,T,U,J',x,BC,Bound,DB,DB',?_,?_⟩
  · change P.runFrom start (mid+U+1) = done.mapState (fun _ => none)
    rw [MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,M4]
    exact (mac_origin CSLibReciprocalTwoTape PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.drainStop) i o M q₀ _ _ _ _
  · intro j Jt Hj
    have le : j≤mid+U := by change j<mid+U+1 at Jt; omega
    have K := P.runFrom_eq_of_halt start le Hj
    rw [M4] at K
    have F := congrArg Cfg.state K
    rw [Hj] at F
    cases F

end OrdinarySerial


section OrdinaryBinary

open Turing.MultiTapeTM.HennieStearns

/-- Two binary tapes, literal escaped input, and ordinary escaped output
at the first physical halt. The bound includes blocking and deblocking. -/
def DenseMACOrdinaryBinaryResult {m n width : Nat} {Q : Type}
    (C : BinaryCodec (DrainSymbol n) width) (fields : List (List Bool))
    (i o : Fin n) (M : FixedBitMultitape Q n) (q₀ : Q) (bits : List Bool) (t : Nat) : Prop :=
  let v := bootWire fields
  let N := deblockAfter C (rawThenBinary m C (reverseTwoTape
    (binaryBlockMachine C (serialTwoTape m i o M q₀))))
  let start := deblockInitial (w:=width) ((rawBlockStart v).mapState (Option.map Sum.inl))
  ∃ cost≤rawReciprocalClock n (width+1) v.length (2*bits.length+1) t,
    let result := N.runFrom start cost
    result.state=none ∧ result.workTapePos 0=1 ∧ result.workTapes 0=ordinaryDeblockWord (prepackedField bits) ∧
    result.output=[] ∧ ∀ j<cost, (N.runFrom start j).state≠none

/-- Compile the exact ordinary source first halt, without an externally
supplied simulator or binary execution. -/
theorem mountedDenseMACOrdinaryBinary {m n width : Nat} {Q : Type}
    (C : BinaryCodec (DrainSymbol n) width) (fields : List (List Bool)) (Count : fields.length=m+1)
    (i o : Fin n) (M : FixedBitMultitape Q n) (q₀ : Q)
    (budget t : Nat) (out : FixedBitMultitape.Config Q n) (bits : List Bool)
    (E : M.runToHalt budget (q₀,macOrdinaryBootBank i (bootWire fields))=some (t,out))
    (Word : out.2 o=Tape.mk₁ (prepackedField bits)) :
    DenseMACOrdinaryBinaryResult (m:=m) C fields i o M q₀ bits t := by
  let v := bootWire fields
  let r := (prepackedField bits).length
  let S := (80*n+2)*(t+2)*(Nat.log 2 (t+2)+1)
  let P := serialTwoTape m i o M q₀
  obtain ⟨b,T,U,J,x,B,HS,D,UA,F,Live⟩ :=
    mountedDenseMACOrdinarySerial fields Count i o M q₀ budget t out bits E Word
  let q := (3*v.length+3+1)+(b+(1+T))+U+1
  change T≤S at HS
  change b≤54*v.length at B
  change U≤max (zs (bootDepth v)) (T+1)+r+5 at UA
  have L : 0<v.length := by
    dsimp only [v]
    rw [bootWireLength,Count]
    omega
  have Z := (mac_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.bootExtent) v L
  have Max : max (zs (bootDepth v)) (T+1)≤4*v.length+T+1 := max_le (by omega) (by omega)
  have Small : q≤61*v.length+2*S+r+12 := by
    dsimp only [q]
    omega
  have A := mountedRawThenDeblock (m:=m) C fields Count i o M q₀ q bits
    ⟨by rw [F]; rfl,by rw [F]; rfl,by rw [F]; rfl⟩ Live
  let c := 2*(v.length*(1+(width+1)))+2+1+q*(5*(width+1))+deblockTime width r
  refine ⟨c,?_,A⟩
  have Mul := Nat.mul_le_mul_right (5*(width+1)) Small
  rw [←(mac_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.fieldLength)]
  unfold rawReciprocalClock
  change c≤2*v.length*((width+1)+1)+3+5*(width+1)*(61*v.length+2*S+r+12)+r*(2*(width+1)+8)+(width+1)+12
  rw [show 2*v.length*((width+1)+1)=2*(v.length*(1+(width+1))) by ac_rfl,
    show 5*(width+1)*(61*v.length+2*S+r+12)=(61*v.length+2*S+r+12)*(5*(width+1)) by ac_rfl]
  dsimp only [c,deblockTime]
  omega

/-- The six arithmetic fields and four packed Boolean tracks, in the
literal order used by the measured source. -/
def denseMACFullLiteralFields {p : Nat} [Fact p.Prime] (pre : List (ZMod p)) (a : ZMod p)
    (gs : List (ZMod p)) : List (List Bool) :=
  (denseMACLiteralArithFields gs).map Prod.snd ++
    (denseMACPackedInputFields (PublicFactorInputCodec.paddedCoefficients (pre++[a]))
      (PublicFactorInputCodec.paddedCoefficients gs)).map Prod.snd

private theorem macFullFieldsLength {p : Nat} [Fact p.Prime] (pre : List (ZMod p)) (a : ZMod p)
    (gs : List (ZMod p)) : (denseMACFullLiteralFields pre a gs).length=10 := rfl

private theorem macBootWireAppend (a b : List (List Bool)) : bootWire (a++b)=bootWire a++bootWire b := by
  induction a with
  | nil => rfl
  | cons h t IH =>
    change prepackedField h ++ bootWire (t++b)=(prepackedField h++bootWire t)++bootWire b
    rw [IH,List.append_assoc]

private theorem macFullFieldWire {p : Nat} [Fact p.Prime] (pre : List (ZMod p)) (a : ZMod p)
    (gs : List (ZMod p)) :
    bootWire (denseMACFullLiteralFields pre a gs)=prepackedStream (denseMACLiteralArithFields gs)++
      prepackedStream (denseMACPackedInputFields (PublicFactorInputCodec.paddedCoefficients (pre++[a]))
        (PublicFactorInputCodec.paddedCoefficients gs)) := by
  have E {m : Nat} (f : List (Fin m × List Bool)) := (mac_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.wireStream) f
  unfold denseMACFullLiteralFields
  rw [macBootWireAppend,E,E]

open Polynomial in
/-- One measured monic cancellation on two binary tapes, from the ten
supplied fields to the ordinary escaped remainder. The raw divisor
and reciprocal seed are input fields; this theorem does not derive
them or claim a full factorization clock. -/
theorem mountedDenseMACFullLiteralBinary {k p width : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (codec : BinaryCodec (DrainSymbol (MacLiteralOutputTapes k)) width)
    (pre : List (ZMod p)) (a : ZMod p) (gs : List (ZMod p)) (ha : a≠0)
    (CanG : PublicFactorInputCodec.CanonicalDense gs) (Gm : (PublicFactorOutputCodec.ofDense gs).Monic)
    (Pos : 0<(PublicFactorOutputCodec.ofDense (pre++[a])).natDegree)
    (degree : (PublicFactorOutputCodec.ofDense gs).natDegree ≤
      (PublicFactorOutputCodec.ofDense (pre++[a])).natDegree) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let x := pre++[a]
    let F := PublicFactorOutputCodec.ofDense x
    let G := PublicFactorOutputCodec.ofDense gs
    let xs := PublicFactorInputCodec.paddedCoefficients x
    let ys := PublicFactorInputCodec.paddedCoefficients gs
    let fields := denseMACFullLiteralFields pre a gs
    let M := denseMACFullLiteralPass hk Hk
    let q₀ : PrepackedControl 6 Unit ⊕
      (MacLiteralOutputPhase k hk ⊕ (DenseMACOutputPhase ⊕ DenseMACOutputRewindPhase)) := .inl (.inl (0,.tag))
    ∃ (t : Nat) (kept : List (ZMod p)),
      t≤prepackedTicks (denseMACLiteralArithFields gs)+1+(6*(xs.length+ys.length)+16+
        (residentDenseSourceCoefficientAt k+80)*(toomPointCount k)^(Nat.clog k (2*((2*w)*x.length)+1))+
        (8*(PublicFactorInputCodec.paddedCoefficients kept).length+6)) ∧
      DenseMACOrdinaryBinaryResult (m:=9) codec fields 0 (macLiteralOut k true) M q₀
        ((PublicFactorInputCodec.paddedCoefficients kept).flatMap
          fun c => [macPackedCode c false,macPackedCode c true]) t ∧
      (kept=[] ∨ PublicFactorInputCodec.CanonicalDense kept) ∧
      PublicFactorOutputCodec.ofDense kept=F-X^(F.natDegree-G.natDegree)*(G*Polynomial.C F.leadingCoeff) ∧
      (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree ∧
      normalize (EuclideanDomain.gcd (PublicFactorOutputCodec.ofDense kept) G)=normalize (EuclideanDomain.gcd F G) := by
  intro w x F G xs ys fields M q₀
  obtain ⟨t,out,kept,Cost,Done,_,On,Shape,Value,Drop,Gcd⟩ :=
    mountedDenseMACFullLiteralPass hk Hk pre a gs ha CanG Gm Pos degree
  have I : M.runToHalt t (q₀,macOrdinaryBootBank 0 (bootWire fields))=some (t,out) := by
    rw [show fields=denseMACFullLiteralFields pre a gs from rfl,macFullFieldWire,macFullLiteralBootBank]
    exact Done
  exact ⟨t,kept,Cost,mountedDenseMACOrdinaryBinary codec fields (macFullFieldsLength pre a gs)
    0 (macLiteralOut k true) M q₀ t t out _ I On,Shape,Value,Drop,Gcd⟩

end OrdinaryBinary

section BinaryClock

open Turing.MultiTapeTM.HennieStearns

private theorem macFlatConstLength {α β : Type} (f : α → List β) (xs : List α) (w : Nat)
    (H : ∀ a, (f a).length=w) : (xs.flatMap f).length=w*xs.length := by
  induction xs with
  | nil => simp
  | cons a rs ih =>
    simp only [List.flatMap_cons,List.length_append,H,ih,List.length_cons,Nat.mul_succ]
    omega

private theorem macArithWordSum {p : Nat} [Fact p.Prime] (gs : List (ZMod p)) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    (((denseMACLiteralArithFields gs).map fun f => f.2.length).sum)=
      (w+1)*gs.length+6*w := by
  intro w
  have E : ((gs.map fun b => canonicalBits w b.val).flatten).length=w*gs.length := by
    change (gs.flatMap fun b => canonicalBits w b.val).length=_
    exact macFlatConstLength _ gs w (fun _ => canonicalBits_length _ _)
  have Wire : (denseMACLiteralArithFields gs).map (fun f => f.2.length) =
      [(w*gs.length),(2*w),w,2*w,gs.length,w] := by
    change [((gs.map fun b => canonicalBits w b.val).flatten).length,
      (canonicalBits (2*w) (2^(2*w)/p)).length,(canonicalBits w p).length,
      (List.replicate (2*w) false).length,(List.replicate gs.length true).length,
      (canonicalBits w p).length]=_
    simp only [E,canonicalBits_length,List.length_replicate]
  rw [Wire]
  simp only [List.sum_cons,List.sum_nil,Nat.add_mul,one_mul]
  omega

private theorem macLiteralArithTicks {p : Nat} [Fact p.Prime] (gs : List (ZMod p)) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    prepackedTicks (denseMACLiteralArithFields gs)=3*((w+1)*gs.length+6*w)+24 := by
  intro w
  have E : ∀ {m} (xs : List (Fin m × List Bool)),
      prepackedTicks xs=3*(xs.map fun f => f.2.length).sum+4*xs.length := by
    intro m xs
    induction xs with
    | nil => rfl
    | cons h t IH =>
      change prepackedFieldTicks h.2+prepackedTicks t=_
      rw [IH]
      simp only [prepackedFieldTicks,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add]
      omega
  rw [E,macArithWordSum]
  rfl

private theorem macLiteralInputLength {p : Nat} [Fact p.Prime]
    (pre : List (ZMod p)) (a : ZMod p) (gs : List (ZMod p)) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    (bootWire (denseMACFullLiteralFields pre a gs)).length=
      4*((w+1)*(pre++[a]).length)+6*((w+1)*gs.length)+12*w+10 := by
  intro w
  rw [macFullFieldWire,List.length_append,(denseMACPackedInputFields_cost _ _).1]
  have E : (prepackedStream (denseMACLiteralArithFields gs)).length=
      2*((w+1)*gs.length+6*w)+6 := by
    have V := (mac_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.wireStream)
      (denseMACLiteralArithFields gs)
    rw [←V,bootWireLength,List.map_map]
    have K := macArithWordSum gs
    change 2*((denseMACLiteralArithFields gs).map (fun f => f.2.length)).sum+6=_
    rw [K]
  rw [E,macComparePaddedLength,macComparePaddedLength]
  change 2*((w+1)*gs.length+6*w)+6+ (4*((w+1)*(pre++[a]).length+(w+1)*gs.length)+4)=_
  omega

private theorem macBinaryClockBucket {k n W L R t B c a d : Nat}
    (K : 2≤k) (B0 : 1≤B)
    (In : L≤a*B) (Out : R≤d*B)
    (Source : t≤c*(toomPointCount k)^(Nat.clog k B)) :
    let h := Nat.clog k B
    let j := Nat.clog 2 (toomPointCount k)
    let e := Nat.clog 2 (c+2)
    let u := 80*n+2
    let cap := 2*a*(W+1)+5*W*(61*a+2*(u*(c+2)*(e+j))+d+12)+d*(2*W+8)+W+15
    rawReciprocalClock n W L R t≤cap*(toomPointCount k)^h*(h+1) := by
  intro h j e u cap
  let G := (toomPointCount k)^h
  let P := G*(h+1)
  have Point : k≤toomPointCount k := by unfold toomPointCount; omega
  have BG : B≤G := (Nat.le_pow_clog (show 1<k by omega) _).trans (Nat.pow_le_pow_left Point _)
  have GP : G≤P := by
    simpa only [mul_one] using Nat.mul_le_mul_left G (show 1≤h+1 by omega)
  have BP := BG.trans GP
  have P₀ : 1≤P := B0.trans BP
  have L' := In.trans (Nat.mul_le_mul_left a BP)
  have R' := Out.trans (Nat.mul_le_mul_left d BP)
  have T₂ : t+2≤(c+2)*G := by
    have G₀ := B0.trans BG
    have U : 2≤2*G := by simpa only [mul_one] using Nat.mul_le_mul_left 2 G₀
    simp only [Nat.add_mul]
    exact Nat.add_le_add Source U
  have Pow : G≤2^(j*h) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  have Ex : t+2≤2^(e+j*h) := by
    rw [pow_add]
    exact T₂.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) Pow)
  have Log : Nat.log 2 (t+2)+1≤(e+j)*(h+1) := by
    have H := Nat.log_monotone (b:=2) Ex
    rw [Nat.log_pow (by decide)] at H
    have J : 1≤j := Nat.clog_pos (by decide) (by omega)
    rw [show (e+j)*(h+1)=e*h+j*h+e+j by ring]
    omega
  have HS : u*(t+2)*(Nat.log 2 (t+2)+1)≤(u*(c+2)*(e+j))*P :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left u T₂) Log).trans (by dsimp only [P]; ring_nf; exact le_rfl)
  have Mid : 61*L+2*(u*(t+2)*(Nat.log 2 (t+2)+1))+R+12≤
      (61*a+2*(u*(c+2)*(e+j))+d+12)*P := by
    calc
      _≤61*(a*P)+2*((u*(c+2)*(e+j))*P)+d*P+12*P := by
        gcongr
        simpa only [mul_one] using Nat.mul_le_mul_left 12 P₀
      _=_ := by ring
  unfold rawReciprocalClock
  change 2*L*(W+1)+3+5*W*(61*L+2*(u*(t+2)*(Nat.log 2 (t+2)+1))+R+12)+R*(2*W+8)+W+12 ≤ cap*G*(h+1)
  calc
    _ ≤ 2*(a*P)*(W+1)+3*P+5*W*((61*a+2*(u*(c+2)*(e+j))+d+12)*P)
        +(d*P)*(2*W+8)+W*P+12*P := by
      gcongr
      · simpa only [mul_one] using Nat.mul_le_mul_left 3 P₀
      · simpa only [mul_one] using Nat.mul_le_mul_left W P₀
      · simpa only [mul_one] using Nat.mul_le_mul_left 12 P₀
    _=_ := by dsimp only [P,cap]; ring

/-- The measured source and exact input/output lengths for one complete
binary cancellation fit one fixed-arity bucket with one logarithmic
factor. The coefficients do not depend on either input polynomial. -/
theorem macDenseMACBinaryClock_le_bucket {k p W t : Nat} [Fact p.Prime]
    (K : 2≤k) (pre : List (ZMod p)) (a : ZMod p) (gs kept : List (ZMod p))
    (Fit : gs.length≤(pre++[a]).length) (Kept : kept.length≤(pre++[a]).length)
    (Source :
      let w := PublicNonmonicPowerIngress.mountedWidth p
      let x := pre++[a]
      let xs := PublicFactorInputCodec.paddedCoefficients x
      let ys := PublicFactorInputCodec.paddedCoefficients gs
      t≤prepackedTicks (denseMACLiteralArithFields gs)+1+(6*(xs.length+ys.length)+16+
        (residentDenseSourceCoefficientAt k+80)*(toomPointCount k)^(Nat.clog k (2*((2*w)*x.length)+1))+
        (8*(PublicFactorInputCodec.paddedCoefficients kept).length+6))) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let B := 2*((2*w)*(pre++[a]).length)+1
    let h := Nat.clog k B
    let n := MacLiteralOutputTapes k
    let c := residentDenseSourceCoefficientAt k+80+64
    let j := Nat.clog 2 (toomPointCount k)
    let e := Nat.clog 2 (c+2)
    let u := 80*n+2
    let cap := 2*12*(W+1)+5*W*(61*12+2*(u*(c+2)*(e+j))+2+12)+2*(2*W+8)+W+15
    rawReciprocalClock n W (bootWire (denseMACFullLiteralFields pre a gs)).length
      (denseMACOutputWire (PublicFactorInputCodec.paddedCoefficients kept)).length t
      ≤ cap*(toomPointCount k)^h*(h+1) := by
  intro w B h n c j e u cap
  let N := (pre++[a]).length
  have W₀ : 1≤w := Nat.succ_le_succ (Nat.zero_le _)
  have N₀ : 1≤N := by simp [N]
  have WN := Nat.mul_le_mul_left w N₀
  have NW := Nat.mul_le_mul_right N W₀
  simp only [Nat.one_mul,Nat.mul_one] at WN NW
  have GFit := Nat.mul_le_mul_left (w+1) Fit
  have KFit := Nat.mul_le_mul_left (w+1) Kept
  have Scale : (w+1)*N≤2*(w*N) := by nlinarith only [NW]
  have In : (bootWire (denseMACFullLiteralFields pre a gs)).length≤12*B := by
    rw [macLiteralInputLength]
    change 4*((w+1)*N)+6*((w+1)*gs.length)+12*w+10≤12*(2*((2*w)*N)+1)
    nlinarith only [GFit,Scale,WN]
  have Len (cs : List PackedCell) : (denseMACOutputWire cs).length=4*cs.length+1 := by
    unfold denseMACOutputWire
    rw [(mac_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.fieldLength),
      macOutputFlatLength]
    omega
  have Out : (denseMACOutputWire (PublicFactorInputCodec.paddedCoefficients kept)).length≤2*B := by
    rw [Len,macComparePaddedLength]
    change 4*((w+1)*kept.length)+1≤2*(2*((2*w)*N)+1)
    nlinarith only [KFit,Scale]
  let G := (toomPointCount k)^h
  have Point : k≤toomPointCount k := by unfold toomPointCount; omega
  have BG : B≤G := (Nat.le_pow_clog (show 1<k by omega) _).trans (Nat.pow_le_pow_left Point _)
  have Cost : t≤(residentDenseSourceCoefficientAt k+80)*G+64*B := by
    dsimp only at Source
    rw [macLiteralArithTicks,macComparePaddedLength,macComparePaddedLength,macComparePaddedLength] at Source
    change t≤3*((w+1)*gs.length+6*w)+24+1+
      (6*((w+1)*N+(w+1)*gs.length)+16+(residentDenseSourceCoefficientAt k+80)*G+
        (8*((w+1)*kept.length)+6)) at Source
    change t≤(residentDenseSourceCoefficientAt k+80)*G+64*(2*((2*w)*N)+1)
    nlinarith only [Source,GFit,KFit,Scale,WN]
  have Time : t≤c*G := by
    refine Cost.trans ?_
    dsimp only [c]
    simp only [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 64 BG) _
  exact macBinaryClockBucket K (by dsimp [B]; omega) In Out Time

end BinaryClock

section UniformBinary

open Turing.MultiTapeTM.HennieStearns

private def macBinaryLiteralCoefficient (k W : Nat) : Nat :=
  let n := MacLiteralOutputTapes k
  let c := residentDenseSourceCoefficientAt k+80+64
  let j := Nat.clog 2 (toomPointCount k)
  let e := Nat.clog 2 (c+2)
  let u := 80*n+2
  2*12*(W+1)+5*W*(61*12+2*(u*(c+2)*(e+j))+2+12)+2*(2*W+8)+W+15

/-- Strengthen the numerical bound on the same first-halt receipt,
without changing any state, output or machine. -/
def DenseMACOrdinaryBinaryWithin {m n width : Nat} {Q : Type}
    (codec : BinaryCodec (DrainSymbol n) width) (fields : List (List Bool))
    (i o : Fin n) (M : FixedBitMultitape Q n) (q₀ : Q) (bits : List Bool) (bound : ℝ) : Prop :=
  let v := bootWire fields
  let N := deblockAfter codec (rawThenBinary m codec (reverseTwoTape
    (binaryBlockMachine codec (serialTwoTape m i o M q₀))))
  let start := deblockInitial (w:=width) ((rawBlockStart v).mapState (Option.map Sum.inl))
  ∃ (cost : Nat), (cost:ℝ)≤bound ∧
    let result := N.runFrom start cost
    result.state=none ∧ result.workTapePos 0=1 ∧ result.workTapes 0=ordinaryDeblockWord (prepackedField bits) ∧
    result.output=[] ∧ ∀ j<cost, (N.runFrom start j).state≠none

open Polynomial in
/-- Each positive exponent slack admits one fixed arity and binary
codec before the input is chosen. The *actual two-binary-tape first
halt* of one supplied-data monic cancellation is bounded by the stated
power of the input coefficient span. Not a complete division bound. -/
theorem mountedDenseMACFullLiteralBinary_uniform_epsilon (ε : ℝ) (Eps : 0<ε) :
    ∃ (k : Nat) (K : 2≤k) (cap : ℝ),
      ∀ {p : Nat} [Fact p.Prime] (pre : List (ZMod p)) (a : ZMod p) (gs : List (ZMod p)),
        a≠0 → PublicFactorInputCodec.CanonicalDense gs → (PublicFactorOutputCodec.ofDense gs).Monic →
        0<(PublicFactorOutputCodec.ofDense (pre++[a])).natDegree →
        (PublicFactorOutputCodec.ofDense gs).natDegree ≤ (PublicFactorOutputCodec.ofDense (pre++[a])).natDegree →
        let x := pre++[a]
        let F := PublicFactorOutputCodec.ofDense x
        let G := PublicFactorOutputCodec.ofDense gs
        let w := PublicNonmonicPowerIngress.mountedWidth p
        let B := 2*((2*w)*x.length)+1
        let hk : 0<k := by omega
        let Hk : 1<k := by omega
        let codec := standardBinaryCodec (DrainSymbol (MacLiteralOutputTapes k))
        let q₀ : PrepackedControl 6 Unit ⊕
          (MacLiteralOutputPhase k hk ⊕ (DenseMACOutputPhase ⊕ DenseMACOutputRewindPhase)) := .inl (.inl (0,.tag))
        ∃ kept : List (ZMod p),
          DenseMACOrdinaryBinaryWithin (m:=9) codec (denseMACFullLiteralFields pre a gs) 0 (macLiteralOut k true)
            (denseMACFullLiteralPass hk Hk) q₀
            ((PublicFactorInputCodec.paddedCoefficients kept).flatMap
              fun c => [macPackedCode c false,macPackedCode c true]) (cap*(B:ℝ)^(1+ε)) ∧
          (kept=[] ∨ PublicFactorInputCodec.CanonicalDense kept) ∧
          PublicFactorOutputCodec.ofDense kept=F-X^(F.natDegree-G.natDegree)*(G*Polynomial.C F.leadingCoeff) ∧
          (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree ∧
          normalize (EuclideanDomain.gcd (PublicFactorOutputCodec.ofDense kept) G)=normalize (EuclideanDomain.gcd F G) := by
  let δ := ε/2
  have D0 : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨k,K,Exp⟩ :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseChooseArity) δ D0
  let width := Fintype.card (DrainSymbol (MacLiteralOutputTapes k))
  let C₀ := macBinaryLiteralCoefficient k (width+1)
  let C₁ := (toomPointCount k : ℝ)*(2+1/(δ*Real.log k))
  refine ⟨k,K,(C₀:ℝ)*C₁,?_⟩
  intro p _ pre a gs ha CanG Gm Pos Deg x F G w B hk Hk codec q₀
  obtain ⟨t,kept,Cost,Run,Shape,Value,Drop,Gcd⟩ :=
    mountedDenseMACFullLiteralBinary hk Hk codec pre a gs ha CanG Gm Pos Deg
  have XL : x.length=pre.length+1 := by simp [x]
  have Last : (x[x.length-1]?).getD 0=a := by
    rw [XL,Nat.add_sub_cancel]
    simp [x]
  have CanX : PublicFactorInputCodec.CanonicalDense x := by
    by_cases E : x.length=1
    · exact .inl E
    · exact .inr ⟨by omega,by rw [Last]; exact ha⟩
  have GPos : 0<gs.length := by rcases CanG with h|h <;> omega
  have FX : F.natDegree=x.length-1 := PublicFactorInputCodec.ofDense_degree _ CanX
  have GX : G.natDegree=gs.length-1 := PublicFactorInputCodec.ofDense_degree _ CanG
  have Fit : gs.length≤x.length := by
    change G.natDegree≤F.natDegree at Deg
    omega
  have Kept : kept.length≤x.length := by
    rcases Shape with E|H
    · rw [E]; exact Nat.zero_le _
    · have R := PublicFactorInputCodec.ofDense_degree kept H
      change (PublicFactorOutputCodec.ofDense kept).natDegree<F.natDegree at Drop
      omega
  have Bound := macDenseMACBinaryClock_le_bucket K pre a gs kept Fit Kept Cost (W:=width+1)
  let h := Nat.clog k B
  have B0 : 1≤B := by dsimp only [B]; omega
  have Lift :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseBucketPower)
      K B0 D0 Exp
  obtain ⟨cost,Upper,Result⟩ := Run
  have R : cost ≤ C₀*(toomPointCount k)^h*(h+1) := by
    have L :
        (prepackedField ((PublicFactorInputCodec.paddedCoefficients kept).flatMap
          fun c => [macPackedCode c false,macPackedCode c true])).length=
        2*((PublicFactorInputCodec.paddedCoefficients kept).flatMap
          fun c => [macPackedCode c false,macPackedCode c true]).length+1 :=
      (mac_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.fieldLength) _
    unfold denseMACOutputWire at Bound
    rw [L] at Bound
    exact Upper.trans Bound
  have R' : (cost:ℝ)≤(C₀:ℝ)*(toomPointCount k:ℝ)^h*((h:ℝ)+1) := by exact_mod_cast R
  have S : 1+ε=1+2*δ := by dsimp only [δ]; ring
  refine ⟨kept,⟨cost,?_,Result⟩,Shape,Value,Drop,Gcd⟩
  rw [S]
  calc
    _ ≤ _ := R'
    _ = (C₀:ℝ)*((toomPointCount k:ℝ)^h*((h:ℝ)+1)) := by ring
    _ ≤ (C₀:ℝ)*C₁*(B:ℝ)^(1+2*δ) := (mul_le_mul_of_nonneg_left Lift (by positivity)).trans_eq (by dsimp only [C₁]; ring)

end UniformBinary

private abbrev MacResidentCutControl (k : Nat) (hk : 0<k) :=
  (((DenseMACLeadPhase ⊕ MACAlignMode) ⊕ DenseMACNegPhase) ⊕
    ((DenseMACUnframePhase ⊕ DenseInvokePhase Unit) ⊕
      (ResidentControl k hk ⊕ ((((DenseMACUnframePhase ⊕ DenseMACFoldPhase) ⊕ FramingPhase) ⊕
        DenseMACWritePhase) ⊕ PublicHigherDerivativeTrim.Phase))))

private def macResidentCutCompareAdmit {k : Nat} {hk : 0<k} :
    MacResidentCutControl k hk → Bool
  | .inr (.inr (.inr (.inr .done))) => true
  | _ => false

/-- Classify the original packed pairs after the first actual fixed-board
monic cut. Admit only the nonblank branch. The existing arithmetic and
comparator run unchanged, and the admission costs one stationary row. -/
def denseMACResidentCutCompare {k : Nat} (hk : 0<k) (Hk : 1<k) (enter : ResidentControl k hk) :=
  macPaidThen (denseMACFixedCapturedCancellation hk Hk enter)
    (residentTapeMachine (denseMACFixedAlignLanes k) denseMACCompare) macResidentCutCompareAdmit .scan

open Polynomial in
/-- The nonzero trim branch and its two literal packed heads are obtained
from the actual fixed cancellation receipt. The comparator rewinds both;
all boards agree at the boundary, including the dirty arithmetic workspace.
The resulting guard does not imply that another cut can already start. -/
theorem mountedDenseMACResidentCutCompare {k p : Nat} [Fact p.Prime]
    (hk : 0<k) (Hk : 1<k) (enter : ResidentControl k hk)
    (bank : Fin (residentDenseTapeCount k+16) → Tape Bool)
    (j : Nat) (out : FixedBitMultitape.Config (MacResidentCutControl k hk) (residentDenseTapeCount k+16))
    (kept gs : List (ZMod p))
    (Run : (denseMACFixedCapturedCancellation hk Hk enter).runToHalt j
      (.inl (.inl (.inl .seek)),bank)=some (j,out))
    (Tag : out.1=.inr (.inr (.inr (.inr .done))))
    (CanX : PublicFactorInputCodec.CanonicalDense kept)
    (CanG : PublicFactorInputCodec.CanonicalDense gs)
    (Target : ∀ v, out.2 ((denseMACFixedResidualUnframe k).address (seedPort 0 v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v)
    (Divisor : ∀ v, out.2 ((denseMACFixedAlignLanes k).address (macComparePort true v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v) :
    let M := denseMACResidentCutCompare hk Hk enter
    let m := (PublicFactorInputCodec.rawWidth p+2)*min kept.length gs.length
    let q := Sum.inr (α:=MacResidentCutControl k hk) (DenseMACComparePhase.done
      (decide ((PublicFactorOutputCodec.ofDense kept).natDegree < (PublicFactorOutputCodec.ofDense gs).natDegree)))
    M.run (j+1+2*(m+1)) (.inl (.inl (.inl (.inl .seek))),bank)=(q,out.2) ∧
      M.step (q,out.2)=none := by
  let A := denseMACFixedCapturedCancellation hk Hk enter
  let P := residentTapeMachine (denseMACFixedAlignLanes k) denseMACCompare
  let M := denseMACResidentCutCompare hk Hk enter
  have On (side v : Bool) : out.2 ((denseMACFixedAlignLanes k).address (macComparePort side v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (if side then gs else kept)⟩ v := by
    cases side
    · rw [←(denseMACFixedResidualLinks k).1]
      exact Target v
    · exact Divisor v
  obtain ⟨_,Halt,_⟩ := A.runToHalt_spec _ _ _ _ Run
  have Fence : macResidentCutCompareAdmit out.1=true := by rw [Tag]; rfl
  have Next : M.run (j+1) (.inl (.inl (.inl (.inl .seek))),bank)=(.inr .scan,out.2) := by
    apply foldRoute A M Sum.inl _ _ out j _ Run
    · exact macPaidThen_admit A P macResidentCutCompareAdmit .scan out Halt Fence
    · apply macMonicEmbedStep
      intro a h b row E
      change (denseMACFixedCapturedCancellation hk Hk enter).transition a h=some (b,row) at E
      simp only [M,denseMACResidentCutCompare,macPaidThen,E]
  obtain ⟨Seen,Stop,Keep⟩ := mountedDenseMACCompare (denseMACFixedAlignLanes k) out.2 kept gs CanX CanG On
  intro _ m q
  let u := P.run (2*(m+1)) (.scan,out.2)
  have C : u.1=(match q with | .inl _ => .scan | .inr b => b) := by
    dsimp only [u,q,m,P]
    rw [two_mul]
    exact Seen
  have D : u.2=out.2 := by
    dsimp only [u,m,P]
    rw [two_mul]
    exact funext Keep
  have E : P.step u=none := by
    dsimp only [u,m,P]
    rwa [two_mul]
  have F : P.transition u.1 (fun i => (u.2 i).head)=none := by
    cases H : P.transition u.1 (fun i => (u.2 i).head) with
    | none => rfl
    | some b => simp only [FixedBitMultitape.step,H,Option.map_some,reduceCtorEq] at E
  refine ⟨?_,?_⟩
  · rw [FixedBitMultitape.run_add,Next]
    exact (macPaidThen_last A P macResidentCutCompareAdmit .scan (2*(m+1)) (.scan,out.2)).trans (by
      change ((Sum.inr u.1 : MacResidentCutControl k hk ⊕ DenseMACComparePhase),u.2)=(q,out.2)
      rw [D,C])
  · have Ends : M.step (.inr u.1,u.2)=none := by
      change (Option.map _ ((P.transition u.1 (fun i => (u.2 i).head)).map
        fun z => ((Sum.inr z.1),z.2)))=none
      rw [F]
      rfl
    rw [D,C] at Ends
    exact Ends

inductive ColdPackedSubPhase where
  | probe | rewind | choose | scan (borrow carry : Bool)
  | back (correct : Bool) | replay | afterRow | ready
  deriving DecidableEq, Fintype

private def coldSubNumber : Fin 8 ≃ Fin 4 × Bool :=
  (finProdFinEquiv (m:=4) (n:=2)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

def coldSubPort (i : Fin 4) (b : Bool) : Fin 8 :=
  coldSubNumber.symm (i,b)

private def coldSubRow (h : Fin 8 → Bool) (move : Fin 4 → Option Dir)
    (write : Fin 4 → Option (Option PackedCell)) : Fin 8 → Bool × Option Dir := fun j =>
  let (i,b) := coldSubNumber j
  ((match write i with
    | none => h j
    | some none => false
    | some (some c) => macPackedCode c b), move i)

/-- The original one-coefficient borrow/carry kernel, on finite current
heads. Roles: writable packed A, read-only packed FQ, field modulus,
and a one-coefficient scratch. Back uses the one-left physical view. -/
def coldPackedSubtract : FixedBitMultitape ColdPackedSubPhase 8 where
  controlFinite := inferInstance
  transition q h :=
    let rd (i : Fin 4) := macPackedRead fun b => h (coldSubPort i b)
    let row (a g m s : Option Dir)
        (x z : Option (Option PackedCell)) :=
      coldSubRow h ![a,g,m,s] ![x,none,none,z]
    let stay := row none none none none none none
    let l : Option Dir := some .left
    let r : Option Dir := some .right
    match q with
    | .probe =>
      match rd 0,rd 1 with
      | none,none => some (.rewind,row l l none none none none)
      | _,_ => none
    | .rewind =>
      match rd 0,rd 1 with
      | some _,some _ => some (.rewind,row l l none none none none)
      | none,none => some (.choose,row r r none none none none)
      | _,_ => none
    | .choose =>
      match rd 0,rd 1 with
      | some (.data _),some (.data _) => some (.scan false false,stay)
      | none,none => some (.ready,stay)
      | _,_ => none
    | .scan b c =>
      match rd 0,rd 1,rd 2,rd 3 with
      | some (.data x),some (.data y),some (.data p),none =>
        let a := PublicRemainderCancel.column x y p b c
        some (.scan a.borrow a.carry,
          row r r r r (some (some (.data a.lo))) (some (some (.data a.hi))))
      | some .sep,some .sep,none,none =>
        some (.back b,row l r l l none none)
      | _,_,_,_ => none
    | .back use =>
      match rd 0,rd 2,rd 3 with
      | some (.data x),some (.data _),some (.data y) =>
        some (.back use,row l none l l (some (some (.data (if use then y else x)))) (some none))
      | _,none,none => some (.replay,row r none r r none none)
      | _,_,_ => none
    | .replay =>
      match rd 0 with
      | some (.data _) => some (.replay,row r none none none none none)
      | some .sep => some (.afterRow,row r none none none none none)
      | none => none
    | .afterRow => some (.choose,stay)
    | .ready => none

def coldSubTargetPorts {N : Nat} (ports : ResidentTapeLanes 8 N) :
    ResidentTapeLanes 2 N :=
  macStaticLanes (fun j => ports.address (coldSubPort 0 (finTwoEquiv j))) (by
    intro i j H
    have B := congrArg coldSubNumber (macAddressInj ports H)
    apply finTwoEquiv.injective
    simpa only [coldSubPort,Equiv.apply_symm_apply] using congrArg Prod.snd B)

private def coldSubAdmit : ColdPackedSubPhase → Bool
  | .ready => true
  | _ => false

def coldPackedSubtractTrim {N : Nat} (ports : ResidentTapeLanes 8 N) :=
  macPaidTrim (residentTapeMachine ports coldPackedSubtract) (coldSubTargetPorts ports) coldSubAdmit

open PublicRemainderCancel (Diff DiffMode diffTick diffCost)

private def coldDiffTag : DiffMode → ColdPackedSubPhase
  | .forward b c => .scan b c
  | .back use => .back use
  | .replay => .replay
  | .done => .afterRow
  | .bad => .probe -- not related to any admitted step

private def coldDiffOffset (s : Diff) (i : Fin 4) : Bool :=
  match s.mode with | .back _ => i≠1 | _ => false

private def coldDiffWord (a : WordHead) : PackedHead :=
  ⟨a.past.map PackedCell.data,a.rest.map PackedCell.data⟩

private def coldDiffRole (s : Diff) (i : Fin 4) : PackedHead :=
  (![s.target,s.divisor,coldDiffWord s.modulus,coldDiffWord s.scratch] : Fin 4 → PackedHead) i

private def coldDiffTape (s : Diff) (i : Fin 4) (v : Bool) : Tape Bool :=
  let t := macPackedTape (coldDiffRole s i) v
  if coldDiffOffset s i then t.move .left else t

private def coldDiffImage (s : Diff) : FixedBitMultitape.Config ColdPackedSubPhase 8 :=
  (coldDiffTag s.mode,fun j => coldDiffTape s (coldSubNumber j).1 (coldSubNumber j).2)

private theorem coldDiffRead (s : Diff) (i : Fin 4) :
    macPackedRead (fun v => ((coldDiffImage s).2 (coldSubPort i v)).head)=
      if coldDiffOffset s i then (coldDiffRole s i).past.head? else (coldDiffRole s i).rest.head? := by
  simp only [coldDiffImage,coldSubPort,Equiv.apply_symm_apply,coldDiffTape]
  split
  · exact macPackedReadLeft _
  · exact macPackedReadRight _

private def coldDiffEffect (t : Tape Bool) (v : Bool)
    (d : Option Dir) (w : Option (Option PackedCell)) : Tape Bool :=
  let x := match w with | none => t | some none => t.write false | some (some a) => t.write (macPackedCode a v)
  match d with | none => x | some m => x.move m

private theorem coldDiffDrive (s z : Diff) (d : Fin 4 → Option Dir)
    (w : Fin 4 → Option (Option PackedCell))
    (E : coldPackedSubtract.transition (coldDiffImage s).1 (fun j => ((coldDiffImage s).2 j).head)=
      some (coldDiffTag z.mode,coldSubRow (fun j => ((coldDiffImage s).2 j).head) d w))
    (H : ∀ i v, coldDiffEffect (coldDiffTape s i v) v (d i) (w i)=coldDiffTape z i v) :
    coldPackedSubtract.step (coldDiffImage s)=some (coldDiffImage z) := by
  change (coldPackedSubtract.transition _ _).map _=_
  rw [E]
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  let i := (coldSubNumber j).1
  let v := (coldSubNumber j).2
  have K := H i v
  let x := match w i with
    | none => (coldDiffTape s i v).head
    | some none => false
    | some (some c) => macPackedCode c v
  change macApply (coldDiffTape s i v) (x,d i)=coldDiffTape z i v
  rw [← K]
  cases W : w i with
  | none =>
    cases d i with
    | none =>
      change (coldDiffTape s i v).write x=_
      simp only [x,W,coldDiffEffect,Tape.write_self]
    | some m =>
      change ((coldDiffTape s i v).write x).move m=_
      simp only [x,W,coldDiffEffect,Tape.write_self]
  | some c => cases c <;> cases d i <;> simp only [x,W,coldDiffEffect] <;> rfl

private theorem coldPackedOverwrite (l r : List PackedCell) (x y : PackedCell) (v : Bool) :
    (macPackedTape ⟨l,x::r⟩ v).write (macPackedCode y v)=macPackedTape ⟨l,y::r⟩ v := by
  simp only [macPackedTape,Tape.mk₂,List.map_cons,ListBlank.head_mk,ListBlank.tail_mk,
    Tape.mk',Tape.write,List.headI_cons,List.tail_cons]

set_option linter.unusedSimpArgs false in
private theorem coldDiffScanBit (x y p b c : Bool) (lp lu gp gu : List PackedCell)
    (mp ps hist : List Bool) :
    let s : Diff := ⟨.forward b c,⟨lp,.data x::lu⟩,⟨gp,.data y::gu⟩,⟨mp,p::ps⟩,⟨hist,[]⟩⟩
    coldPackedSubtract.step (coldDiffImage s)=some (coldDiffImage (diffTick s).1) := by
  intro s
  let a := PublicRemainderCancel.column x y p b c
  apply coldDiffDrive (d:=![some .right,some .right,some .right,some .right])
    (w:=![some (some (.data a.lo)),none,none,some (some (.data a.hi))])
  · simp only [s, a, coldPackedSubtract,coldDiffTag,coldDiffRead,coldDiffOffset,coldDiffRole,
      coldDiffWord,diffTick]
    rfl
  · intro i v
    fin_cases i <;> simp [s,a,coldDiffEffect,coldDiffTape,coldDiffOffset,coldDiffRole,coldDiffWord,
      diffTick,WordHead.advance,coldPackedOverwrite,macPackedRight,macPackedAppend]

set_option linter.unusedSimpArgs false in
private theorem coldDiffScanSep (b c : Bool) (lp lu gp gu : List PackedCell) (mp hist : List Bool) :
    let s : Diff := ⟨.forward b c,⟨lp,.sep::lu⟩,⟨gp,.sep::gu⟩,⟨mp,[]⟩,⟨hist,[]⟩⟩
    coldPackedSubtract.step (coldDiffImage s)=some (coldDiffImage (diffTick s).1) := by
  intro s
  apply coldDiffDrive (d:=![some .left,some .right,some .left,some .left])
    (w:=![none,none,none,none])
  · simp only [s,coldPackedSubtract,coldDiffTag,coldDiffRead,coldDiffOffset,coldDiffRole,
      coldDiffWord,diffTick]
    rfl
  · intro i v
    fin_cases i <;> simp [s,coldDiffEffect,coldDiffTape,coldDiffOffset,coldDiffRole,coldDiffWord,diffTick,macPackedRight]

set_option linter.unusedSimpArgs false in
private theorem coldDiffBackBit (use x p y : Bool) (lp lu : List PackedCell)
    (g : PackedHead) (mp mr hist : List Bool) :
    let s : Diff := ⟨.back use,⟨.data x::lp,lu⟩,g,⟨p::mp,mr⟩,⟨y::hist,[]⟩⟩
    coldPackedSubtract.step (coldDiffImage s)=some (coldDiffImage (diffTick s).1) := by
  intro s
  apply coldDiffDrive (d:=![some .left,none,some .left,some .left])
    (w:=![some (some (.data (if use then y else x))),none,none,some none])
  · simp only [s,coldPackedSubtract,coldDiffTag,coldDiffRead,coldDiffOffset,coldDiffRole,
      coldDiffWord,diffTick]
    rfl
  · intro i v
    fin_cases i <;>
      first
      | (simp [s,coldDiffEffect,coldDiffTape,coldDiffOffset,coldDiffRole,coldDiffWord,diffTick,
          coldPackedOverwrite,macPackedEraseLeft,macPackedLeft]; done)
      | (change (((macPackedTape ⟨.data y::hist.map PackedCell.data,[]⟩ v).move .left).write false).move .left=_
         exact macPackedEraseLeft (hist.map PackedCell.data) (.data y) v)

set_option linter.unusedSimpArgs false in
private theorem coldDiffBackFence (use : Bool) (a g : PackedHead) (ps : List Bool) :
    let s : Diff := ⟨.back use,a,g,⟨[],ps⟩,⟨[],[]⟩⟩
    coldPackedSubtract.step (coldDiffImage s)=some (coldDiffImage (diffTick s).1) := by
  intro s
  apply coldDiffDrive (d:=![some .right,none,some .right,some .right])
    (w:=![none,none,none,none])
  · change coldPackedSubtract.transition (.back use) (fun j => ((coldDiffImage s).2 j).head)=_
    rcases a with ⟨l,r⟩
    cases l with
    | nil =>
      simp only [s,coldPackedSubtract,coldDiffTag,coldDiffRead,coldDiffOffset,coldDiffRole,
        coldDiffWord,diffTick]
      rfl
    | cons x l =>
      cases x <;>
        simp only [s,coldPackedSubtract,coldDiffTag,coldDiffRead,coldDiffOffset,coldDiffRole,
          coldDiffWord,diffTick] <;> rfl
  · intro i v
    fin_cases i <;> simp [s,coldDiffEffect,coldDiffTape,coldDiffOffset,coldDiffRole,coldDiffWord,
      diffTick,Tape.move_left_right]

set_option linter.unusedSimpArgs false in
private theorem coldDiffReplayCell (a : PackedCell) (l r : List PackedCell)
    (g : PackedHead) (p h : WordHead) :
    let s : Diff := ⟨.replay,⟨l,a::r⟩,g,p,h⟩
    coldPackedSubtract.step (coldDiffImage s)=some (coldDiffImage (diffTick s).1) := by
  intro s
  cases a <;>
    (apply coldDiffDrive (d:=![some .right,none,none,none]) (w:=![none,none,none,none])
     · simp only [s,coldPackedSubtract,coldDiffTag,coldDiffRead,coldDiffOffset,coldDiffRole,
         coldDiffWord,diffTick]
       rfl
     · intro i v
       fin_cases i <;> simp [s,coldDiffEffect,coldDiffTape,coldDiffOffset,coldDiffRole,coldDiffWord,
         diffTick,macPackedRight])

private def coldDiffVirgin (s : Diff) : Prop :=
  s.scratch.rest=[] ∧ s.scratch.past.length=s.modulus.past.length

set_option maxHeartbeats 800000 in
private theorem coldDiffStep (s : Diff) (G : coldDiffVirgin s)
    (Live : s.mode ≠ .done) (Good : (diffTick s).1.mode ≠ .bad) :
    coldPackedSubtract.step (coldDiffImage s)=some (coldDiffImage (diffTick s).1) ∧
      coldDiffVirgin (diffTick s).1 := by
  rcases s with ⟨mode,⟨lp,lu⟩,⟨gp,gu⟩,⟨mp,pr⟩,⟨hist,sr⟩⟩
  obtain ⟨E,L⟩ : sr=[] ∧ hist.length=mp.length := G
  subst sr
  cases mode with
  | forward b c =>
    cases lu with
    | nil => exact (Good rfl).elim
    | cons x lu =>
      cases gu with
      | nil => cases x <;> cases pr <;> exact (Good rfl).elim
      | cons y gu =>
        cases x <;> cases y <;> cases pr <;> try exact (Good rfl).elim
        · exact ⟨coldDiffScanBit _ _ _ b c lp lu gp gu mp _ hist,
            ⟨rfl,congrArg Nat.succ L⟩⟩
        · exact ⟨coldDiffScanSep b c lp lu gp gu mp hist,⟨rfl,L⟩⟩
  | back use =>
    cases mp with
    | nil =>
      have E : hist=[] := List.length_eq_zero_iff.mp L
      subst hist
      exact ⟨coldDiffBackFence use ⟨lp,lu⟩ ⟨gp,gu⟩ pr,⟨rfl,rfl⟩⟩
    | cons p mp =>
      cases lp with
      | nil => exact (Good rfl).elim
      | cons x lp =>
        cases x with
        | sep => exact (Good rfl).elim
        | data x =>
          cases hist with
          | nil => exact (Good rfl).elim
          | cons y hist =>
            exact ⟨coldDiffBackBit use x p y lp lu ⟨gp,gu⟩ mp pr hist,
              ⟨rfl,Nat.succ.inj L⟩⟩
  | replay =>
    cases lu with
    | nil => exact (Good rfl).elim
    | cons x lu =>
      refine ⟨coldDiffReplayCell x lp lu ⟨gp,gu⟩ ⟨mp,pr⟩ ⟨hist,[]⟩,?_⟩
      cases x <;> exact ⟨rfl,L⟩
  | done => exact (Live rfl).elim
  | bad => exact (Good rfl).elim

private theorem coldDiffIdle (s : Diff) (E : s.mode=.done ∨ s.mode=.bad) (n : Nat) :
    (execute diffTick n s).1=s := by
  have H : diffTick s=(s,[]) := by rcases E with H|H <;> simp only [diffTick,H]
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,H,ih]

private theorem coldDiffTrace (s z : Diff) (n : Nat) (G : coldDiffVirgin s)
    (R : (execute diffTick n s).1=z) (Z : z.mode=.done) :
    ∃ t≤n, coldPackedSubtract.run t (coldDiffImage s)=coldDiffImage z ∧
      ∀ j<t, coldPackedSubtract.step (coldPackedSubtract.run j (coldDiffImage s))≠none := by
  induction n generalizing s with
  | zero =>
    have H : s=z := R
    subst z
    exact ⟨0,Nat.le_refl _,rfl,fun _ J => (Nat.not_lt_zero _ J).elim⟩
  | succ n ih =>
    by_cases D : s.mode=.done
    · rw [coldDiffIdle s (.inl D)] at R
      subst z
      exact ⟨0,Nat.zero_le _,rfl,fun _ J => (Nat.not_lt_zero _ J).elim⟩
    · let q := (diffTick s).1
      have T : (execute diffTick n q).1=z := by
        simpa only [execute.eq_2] using R
      have N : q.mode≠.bad := by
        intro B
        rw [coldDiffIdle q (.inr B)] at T
        rw [T,Z] at B
        cases B
      obtain ⟨Step,Q⟩ := coldDiffStep s G D N
      obtain ⟨t,K,Run,Live⟩ := ih q Q T
      refine ⟨t+1,Nat.succ_le_succ K,?_,?_⟩
      · simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,Step,Option.getD_some] using Run
      · intro j J
        cases j with
        | zero =>
          change coldPackedSubtract.step (coldDiffImage s)≠none
          rw [Step]
          intro Z
          cases Z
        | succ j =>
          simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,Step,Option.getD_some] using
            Live j (Nat.lt_of_succ_lt_succ J)

/-- The original one-coefficient trace, on the eight physical tapes. Its
two candidates and rewind are the supplied diff_exact arithmetic;
the mounted scratch starts truly virgin and returns to the same blank. -/
private theorem coldDiffCoefficientExact (w p x y : Nat) (hp : 0<p) (fit : p<2^w)
    (hx : x<p) (hy : y<p) (lp lu gp gu : List PackedCell) :
    let a := packet (canonicalBits w x)
    let g := packet (canonicalBits w y)
    let d := packet (canonicalBits w (PublicRemainderCancel.subValue p x y))
    let s : Diff := ⟨.forward false false,⟨lp,a++lu⟩,⟨gp,g++gu⟩,⟨[],canonicalBits w p⟩,⟨[],[]⟩⟩
    let z : Diff := ⟨.done,⟨d.reverse++lp,lu⟩,⟨g.reverse++gp,gu⟩,⟨[],canonicalBits w p⟩,⟨[],[]⟩⟩
    ∃ t≤diffCost w, coldPackedSubtract.run t (coldDiffImage s)=coldDiffImage z ∧
      ∀ j<t, coldPackedSubtract.step (coldPackedSubtract.run j (coldDiffImage s))≠none := by
  intro a g d s z
  have R : execute diffTick (diffCost w) s=(z,[]) :=
    PublicRemainderCancel.diff_exact w p x y hp fit hx hy lp lu gp gu []
  exact coldDiffTrace s z _ ⟨rfl,rfl⟩ (congrArg Prod.fst R) rfl

open PublicHigherNormalizeRows (packets packets_length)
open PublicRemainderCancel (zipSub subValue)

private def coldSubLive (n : Nat) (s z : FixedBitMultitape.Config ColdPackedSubPhase 8) : Prop :=
  coldPackedSubtract.run n s=z ∧
    ∀ j<n, coldPackedSubtract.step (coldPackedSubtract.run j s)≠none

private theorem coldSubLive_one {s z : FixedBitMultitape.Config ColdPackedSubPhase 8}
    (R : coldPackedSubtract.step s=some z) : coldSubLive 1 s z := by
  refine ⟨by simp only [FixedBitMultitape.run,FixedBitMultitape.advance,R,Option.getD_some],?_⟩
  intro j J
  have E : j=0 := by omega
  subst j
  change coldPackedSubtract.step s≠none
  rw [R]
  intro Q
  cases Q

private theorem coldSubLive_join {i j : Nat} {s m z : FixedBitMultitape.Config ColdPackedSubPhase 8}
    (A : coldSubLive i s m) (B : coldSubLive j m z) : coldSubLive (i+j) s z := by
  refine ⟨by rw [FixedBitMultitape.run_add,A.1]; exact B.1,?_⟩
  intro l L
  by_cases H : l < i
  · exact A.2 l H
  · have K : l-i<j := by omega
    rw [show l=i+(l-i) by omega,FixedBitMultitape.run_add,A.1]
    exact B.2 _ K

/-- Only the probe/rewind view offsets the two packed tapes. It is
a view of the literal eight-lane board, not a second machine. -/
private def coldSubView (q : ColdPackedSubPhase) (back : Bool)
    (a g : PackedHead) (p h : WordHead) : FixedBitMultitape.Config ColdPackedSubPhase 8 :=
  (q,fun j =>
    let i := (coldSubNumber j).1
    let v := (coldSubNumber j).2
    let t := macPackedTape ((![a,g,coldDiffWord p,coldDiffWord h] : Fin 4 → PackedHead) i) v
    if back && (i.val<2) then t.move .left else t)

private theorem coldSubViewAt (q : ColdPackedSubPhase) (back : Bool)
    (a g : PackedHead) (p h : WordHead) (i : Fin 4) (v : Bool) :
    (coldSubView q back a g p h).2 (coldSubPort i v)=
      let t := macPackedTape ((![a,g,coldDiffWord p,coldDiffWord h] : Fin 4 → PackedHead) i) v
      if back && (i.val<2) then t.move .left else t := by
  simp only [coldSubView,coldSubPort,Equiv.apply_symm_apply]

private theorem coldSubReadAt (q : ColdPackedSubPhase) (back : Bool)
    (a g : PackedHead) (p h : WordHead) (i : Fin 4) :
    macPackedRead (fun v => ((coldSubView q back a g p h).2 (coldSubPort i v)).head)=
      let u := (![a,g,coldDiffWord p,coldDiffWord h] : Fin 4 → PackedHead) i
      if back && (i.val<2) then u.past.head? else u.rest.head? := by
  simp only [coldSubViewAt]
  split
  · exact macPackedReadLeft _
  · exact macPackedReadRight _

private def coldSubShift (t : Tape Bool) (d : Option Dir) : Tape Bool :=
  match d with | none => t | some m => t.move m

private theorem coldSubBoundaryDrive (s z : FixedBitMultitape.Config ColdPackedSubPhase 8)
    (d : Fin 4 → Option Dir)
    (E : coldPackedSubtract.transition s.1 (fun j => (s.2 j).head)=
      some (z.1,coldSubRow (fun j => (s.2 j).head) d ![none,none,none,none]))
    (H : ∀ i v, coldSubShift (s.2 (coldSubPort i v)) (d i)=z.2 (coldSubPort i v)) :
    coldPackedSubtract.step s=some z := by
  change (coldPackedSubtract.transition _ _).map _=_
  rw [E]
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  let i := (coldSubNumber j).1
  let v := (coldSubNumber j).2
  have J : coldSubPort i v=j := Equiv.symm_apply_apply coldSubNumber j
  have K := H i v
  rw [J] at K
  have W (u : Fin 4) : (![none,none,none,none] : Fin 4 → Option (Option PackedCell)) u=none := by
    fin_cases u <;> rfl
  have E' : coldSubRow (fun j => (s.2 j).head) d ![none,none,none,none] j=
      ((s.2 j).head,d i) := by
    change ((match (![none,none,none,none] : Fin 4 → Option (Option PackedCell)) i with
      | none => (s.2 j).head
      | some none => false
      | some (some a) => macPackedCode a v),d i)=_
    rw [W]
  change macApply (s.2 j) (coldSubRow (fun j => (s.2 j).head) d ![none,none,none,none] j)=z.2 j
  rw [E',←K]
  cases d i with
  | none => exact Tape.write_self _
  | some m => exact congrArg (fun t : Tape Bool => t.move m) (Tape.write_self _)

set_option linter.unusedSimpArgs false in
private theorem coldSubProbe (a g : List PackedCell) (p h : WordHead) :
    coldSubLive 1 (coldSubView .probe false ⟨a,[]⟩ ⟨g,[]⟩ p h)
      (coldSubView .rewind true ⟨a,[]⟩ ⟨g,[]⟩ p h) := by
  apply coldSubLive_one
  apply coldSubBoundaryDrive (d:=![some .left,some .left,none,none])
  · change coldPackedSubtract.transition .probe _=_
    simp only [coldPackedSubtract,coldSubReadAt]
    rfl
  · intro i v
    fin_cases i <;> simp [coldSubViewAt,coldSubShift]

set_option linter.unusedSimpArgs false in
private theorem coldSubRewind (ap ar gp gr : List PackedCell) (Eq : ap.length=gp.length)
    (p h : WordHead) :
    coldSubLive (ap.length+1) (coldSubView .rewind true ⟨ap,ar⟩ ⟨gp,gr⟩ p h)
      (coldSubView .choose false ⟨[],ap.reverse++ar⟩ ⟨[],gp.reverse++gr⟩ p h) := by
  induction ap generalizing ar gp gr with
  | nil =>
    have E : gp=[] := List.length_eq_zero_iff.mp Eq.symm
    subst gp
    apply coldSubLive_one
    apply coldSubBoundaryDrive (d:=![some .right,some .right,none,none])
    · change coldPackedSubtract.transition .rewind _=_
      simp only [coldPackedSubtract,coldSubReadAt]
      rfl
    · intro i v
      fin_cases i <;> simp [coldSubViewAt,coldSubShift,Tape.move_left_right]
  | cons a ap ih =>
    cases gp with
    | nil => simp at Eq
    | cons g gp =>
      have R : coldSubLive 1 (coldSubView .rewind true ⟨a::ap,ar⟩ ⟨g::gp,gr⟩ p h)
          (coldSubView .rewind true ⟨ap,a::ar⟩ ⟨gp,g::gr⟩ p h) := by
        apply coldSubLive_one
        apply coldSubBoundaryDrive (d:=![some .left,some .left,none,none])
        · change coldPackedSubtract.transition .rewind _=_
          simp only [coldPackedSubtract,coldSubReadAt]
          cases a <;> cases g <;> rfl
        · intro i v
          fin_cases i <;> simp [coldSubViewAt,coldSubShift,macPackedLeft]
      have T := coldSubLive_join R (ih (a::ar) gp (g::gr) (Nat.succ.inj Eq))
      have K : (a::ap).length+1=1+(ap.length+1) := by simp only [List.length_cons]; omega
      rw [K]
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using T

private theorem coldSubChoose (a g : PackedHead) (p h : WordHead) (x y : Bool)
    (A : a.rest.head?=some (.data x)) (G : g.rest.head?=some (.data y)) :
    coldSubLive 1 (coldSubView .choose false a g p h) (coldSubView (.scan false false) false a g p h) := by
  apply coldSubLive_one
  apply coldSubBoundaryDrive (d:=![none,none,none,none])
  · change coldPackedSubtract.transition .choose _=_
    simp only [coldPackedSubtract,coldSubReadAt]
    change (match a.rest.head?,g.rest.head? with
      | some (.data _),some (.data _) => _
      | none,none => _
      | _,_ => none)=_
    rw [A,G]
    rfl
  · intro i v
    fin_cases i <;> rfl

private theorem coldSubAfter (a g : PackedHead) (p h : WordHead) :
    coldSubLive 1 (coldSubView .afterRow false a g p h) (coldSubView .choose false a g p h) := by
  apply coldSubLive_one
  apply coldSubBoundaryDrive (d:=![none,none,none,none])
  · rfl
  · intro i v
    fin_cases i <;> rfl

private theorem coldSubReady (a g : List PackedCell) (p h : WordHead) :
    coldSubLive 1 (coldSubView .choose false ⟨a,[]⟩ ⟨g,[]⟩ p h)
      (coldSubView .ready false ⟨a,[]⟩ ⟨g,[]⟩ p h) := by
  apply coldSubLive_one
  apply coldSubBoundaryDrive (d:=![none,none,none,none])
  · change coldPackedSubtract.transition .choose _=_
    simp only [coldPackedSubtract,coldSubReadAt]
    rfl
  · intro i v
    fin_cases i <;> rfl

private theorem coldPackedHeadData (w x : Nat) (W : 0<w) (r : List PackedCell) :
    ∃ c, (packet (canonicalBits w x)++r).head?=some (.data c) := by
  cases E : canonicalBits w x with
  | nil =>
    have H := congrArg List.length E
    rw [canonicalBits_length] at H
    exact (Nat.ne_of_gt W H).elim
  | cons c cs =>
    exact ⟨c,rfl⟩

private theorem coldSubStream (w p : Nat) (xs ys : List Nat) (Eq : xs.length=ys.length)
    (hp : 0<p) (fit : p<2^w) (hx : ∀ a ∈ xs, a<p) (hy : ∀ b ∈ ys, b<p)
    (lp lu gp gu : List PackedCell) :
    let m : WordHead := ⟨[],canonicalBits w p⟩
    let h : WordHead := ⟨[],[]⟩
    ∃ t≤xs.length*(1+(diffCost w+1)),
      coldSubLive t
        (coldSubView .choose false ⟨lp,packets w xs++lu⟩ ⟨gp,packets w ys++gu⟩ m h)
        (coldSubView .choose false ⟨(packets w (zipSub p xs ys)).reverse++lp,lu⟩
          ⟨(packets w ys).reverse++gp,gu⟩ m h) := by
  intro m h
  have W : 0<w := by
    cases w
    · simp only [pow_zero] at fit
      omega
    · omega
  induction xs generalizing ys lp gp with
  | nil =>
    have E : ys=[] := List.length_eq_zero_iff.mp Eq.symm
    subst ys
    exact ⟨0,Nat.zero_le _,rfl,fun _ J => (Nat.not_lt_zero _ J).elim⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at Eq
    | cons y ys =>
      let a := packet (canonicalBits w x)
      let g := packet (canonicalBits w y)
      let d := packet (canonicalBits w (subValue p x y))
      let ar := packets w xs++lu
      let gr := packets w ys++gu
      obtain ⟨first,HA⟩ := coldPackedHeadData w x W ar
      obtain ⟨second,HG⟩ := coldPackedHeadData w y W gr
      have In := coldSubChoose ⟨lp,a++ar⟩ ⟨gp,g++gr⟩ m h first second HA HG
      obtain ⟨c,C,Run,Live⟩ := coldDiffCoefficientExact w p x y hp fit
        (hx x (by simp)) (hy y (by simp)) lp ar gp gr
      have One : coldSubLive c
          (coldSubView (.scan false false) false ⟨lp,a++ar⟩ ⟨gp,g++gr⟩ m h)
          (coldSubView .afterRow false ⟨d.reverse++lp,ar⟩ ⟨g.reverse++gp,gr⟩ m h) :=
        ⟨Run,Live⟩
      have Out := coldSubAfter ⟨d.reverse++lp,ar⟩ ⟨g.reverse++gp,gr⟩ m h
      obtain ⟨t,T,Rest⟩ := ih ys (Nat.succ.inj Eq) (fun u U => hx u (by simp [U]))
        (fun u U => hy u (by simp [U])) (d.reverse++lp) (g.reverse++gp)
      refine ⟨((1+c)+1)+t,?_,?_⟩
      · rw [List.length_cons,Nat.succ_mul]
        omega
      · have J := coldSubLive_join (coldSubLive_join (coldSubLive_join In One) Out) Rest
        simpa [ar,gr,a,g,d,packets,zipSub,List.reverse_append,List.append_assoc] using J

private theorem coldSubPackedReady (w p : Nat) (xs ys : List Nat)
    (Eq : xs.length=ys.length) (hp : 0<p) (fit : p<2^w)
    (hx : ∀ a ∈ xs, a<p) (hy : ∀ b ∈ ys, b<p) :
    let a := packets w xs
    let g := packets w ys
    let d := packets w (zipSub p xs ys)
    let m : WordHead := ⟨[],canonicalBits w p⟩
    let h : WordHead := ⟨[],[]⟩
    ∃ t≤a.length+3+xs.length*(1+(diffCost w+1)),
      coldSubLive t (coldSubView .probe false ⟨a.reverse,[]⟩ ⟨g.reverse,[]⟩ m h)
        (coldSubView .ready false ⟨d.reverse,[]⟩ ⟨g.reverse,[]⟩ m h) := by
  intro a g d m h
  have E : a.reverse.length=g.reverse.length := by
    simp only [a,g,List.length_reverse,packets_length,Eq]
  have Probe := coldSubProbe a.reverse g.reverse m h
  have Rewind := coldSubRewind a.reverse [] g.reverse [] E m h
  obtain ⟨t,T,R⟩ := coldSubStream w p xs ys Eq hp fit hx hy [] [] [] []
  have End := coldSubReady d.reverse g.reverse m h
  have Front : coldSubLive (1+(a.length+1))
      (coldSubView .probe false ⟨a.reverse,[]⟩ ⟨g.reverse,[]⟩ m h)
      (coldSubView .choose false ⟨[],a⟩ ⟨[],g⟩ m h) := by
    simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using coldSubLive_join Probe Rewind
  have Mid : coldSubLive t (coldSubView .choose false ⟨[],a⟩ ⟨[],g⟩ m h)
      (coldSubView .choose false ⟨d.reverse,[]⟩ ⟨g.reverse,[]⟩ m h) := by
    simpa only [a,g,d,List.append_nil] using R
  refine ⟨((1+(a.length+1))+t)+1,by omega,?_⟩
  exact coldSubLive_join (coldSubLive_join Front Mid) End

private theorem coldSubWordTape (x y : List Bool) (v : Bool) :
    macPackedTape (coldDiffWord ⟨x,y⟩) v=prepackedWordTape x y v := by
  simp only [macPackedTape,coldDiffWord,List.map_map,Function.comp_def,macPackedCode,prepackedWordTape]

private theorem coldSubMountedStops {N : Nat} (ports : ResidentTapeLanes 8 N)
    (s : FixedBitMultitape.Config ColdPackedSubPhase N) :
    (residentTapeMachine ports coldPackedSubtract).step s=none ↔
      coldPackedSubtract.step (residentTapeView ports s)=none := by
  let q := coldPackedSubtract.transition s.1 (fun i => (s.2 (ports.address i)).head)
  change ((q.map _).map _=none) ↔ (q.map _=none)
  cases q <;> simp only [Option.map_none,Option.map_some,reduceCtorEq]

open PrimeFieldFactorization

/-- Actual pre-trim subtraction receipt on the original packed pairs.
The writable target keeps every padded coefficient, including high zeros,
at its right fence. All other physical tapes return unchanged. -/
theorem mountedColdPackedSubtractReady {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 8 N) (bank : Fin N → Tape Bool) (xs ys : List (ZMod p))
    (Eq : xs.length=ys.length)
    (OnA : ∀ v, bank (ports.address (coldSubPort 0 v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients xs).reverse,[]⟩ v)
    (OnG : ∀ v, bank (ports.address (coldSubPort 1 v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients ys).reverse,[]⟩ v)
    (OnP : ∀ v, bank (ports.address (coldSubPort 2 v))=
      prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (OnS : ∀ v, bank (ports.address (coldSubPort 3 v))=Tape.mk₂ [] []) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let B := residentTapeMachine ports coldPackedSubtract
    let zs := xs.zipWith (· - ·) ys
    ∃ (i : Nat) (u : FixedBitMultitape.Config ColdPackedSubPhase N),
      i ≤ (PublicFactorInputCodec.paddedCoefficients xs).length+3+xs.length*(1+(diffCost w+1)) ∧
      B.runToHalt i (.probe,bank)=some (i,u) ∧ u.1=.ready ∧
      (∀ v, u.2 (ports.address (coldSubPort 0 v))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v) ∧
      PublicFactorOutputCodec.ofDense zs=
        PublicFactorOutputCodec.ofDense xs-PublicFactorOutputCodec.ofDense ys ∧
      (∀ v, u.2 (ports.address (coldSubPort 1 v))=bank (ports.address (coldSubPort 1 v))) ∧
      (∀ v, u.2 (ports.address (coldSubPort 2 v))=bank (ports.address (coldSubPort 2 v))) ∧
      (∀ v, u.2 (ports.address (coldSubPort 3 v))=bank (ports.address (coldSubPort 3 v))) ∧
      (∀ a, ports.select a=none → u.2 a=bank a) := by
  intro w B zs
  let x := xs.map ZMod.val
  let y := ys.map ZMod.val
  let m : WordHead := ⟨[],canonicalBits w p⟩
  let h : WordHead := ⟨[],[]⟩
  have Padded (l : List (ZMod p)) : packets w (l.map ZMod.val)=PublicFactorInputCodec.paddedCoefficients l :=
    (mac_origin FactorizationAlgebra.PublicRemainderCancel
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel.paddedPackets) l
  have D : packets w (zipSub p x y)=PublicFactorInputCodec.paddedCoefficients zs := by
    change packets w (zipSub p (xs.map ZMod.val) (ys.map ZMod.val))=PublicFactorInputCodec.paddedCoefficients zs
    rw [(mac_origin FactorizationAlgebra.PublicRemainderCancel
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel.mapped_diff) xs ys]
    exact Padded zs
  have V (l : List (ZMod p)) : ∀ a ∈ l.map ZMod.val, a<p := by
    intro a A
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp A
    exact ZMod.val_lt b
  have L : x.length=y.length := by simpa only [x,y,List.length_map] using Eq
  obtain ⟨t,T,Local⟩ := coldSubPackedReady w p x y L (Fact.out : p.Prime).pos
    (PublicNonmonicPowerIngress.mountedWidth_fits p) (V xs) (V ys)
  let s : FixedBitMultitape.Config ColdPackedSubPhase N := (.probe,bank)
  let u := B.run t s
  have Init : residentTapeView ports s=coldSubView .probe false
      ⟨(PublicFactorInputCodec.paddedCoefficients xs).reverse,[]⟩ ⟨(PublicFactorInputCodec.paddedCoefficients ys).reverse,[]⟩ m h := by
    refine Prod.ext rfl (funext fun j => ?_)
    rcases E : coldSubNumber j with ⟨i,v⟩
    have J : coldSubPort i v=j := by
      change (coldSubNumber).symm (i,v)=j
      rw [←E,Equiv.symm_apply_apply]
    rw [←J]
    change bank (ports.address (coldSubPort i v))=
      (coldSubView .probe false ⟨(PublicFactorInputCodec.paddedCoefficients xs).reverse,[]⟩
        ⟨(PublicFactorInputCodec.paddedCoefficients ys).reverse,[]⟩ m h).2 (coldSubPort i v)
    rw [coldSubViewAt]
    fin_cases i
    · exact OnA v
    · exact OnG v
    · change bank (ports.address (coldSubPort 2 v))=
        macPackedTape (coldDiffWord ⟨[],canonicalBits w p⟩) v
      rw [coldSubWordTape]
      exact OnP v
    · exact OnS v
  have At : residentTapeView ports u=coldSubView .ready false
      ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ ⟨(PublicFactorInputCodec.paddedCoefficients ys).reverse,[]⟩ m h := by
    rw [(residentTapeRun ports coldPackedSubtract s t).1,Init]
    have Xa : packets w x=PublicFactorInputCodec.paddedCoefficients xs := Padded xs
    have Ya : packets w y=PublicFactorInputCodec.paddedCoefficients ys := Padded ys
    simpa only [Xa,Ya,D,m,h] using Local.1
  have Tag : u.1=.ready := congrArg Prod.fst At
  have Halt : B.step u=none := by
    apply (coldSubMountedStops ports u).2
    rw [At]
    rfl
  have Xa : packets w x=PublicFactorInputCodec.paddedCoefficients xs := Padded xs
  have Ya : packets w y=PublicFactorInputCodec.paddedCoefficients ys := Padded ys
  have Live (j : Nat) (Before : j<t) : B.step (B.run j s)≠none := by
    intro W
    have Vj := (coldSubMountedStops ports (B.run j s)).1 W
    rw [(residentTapeRun ports coldPackedSubtract s j).1,Init] at Vj
    have Lj := Local.2 j Before
    apply Lj
    simpa only [Xa,Ya,m,h] using Vj
  have First : B.runToHalt t s=some (t,u) := by
    obtain ⟨i,I,J⟩ := B.runToHalt_of_run s t Halt
    obtain ⟨Run,Stop,_⟩ := B.runToHalt_spec _ _ _ _ J
    have E : i=t := by
      by_contra Different
      exact Live i (lt_of_le_of_ne I Different) (Run.symm ▸ Stop)
    simpa only [E] using J
  have View (i : Fin 4) (v : Bool) :
      u.2 (ports.address (coldSubPort i v))=
        (coldSubView .ready false ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩
          ⟨(PublicFactorInputCodec.paddedCoefficients ys).reverse,[]⟩ m h).2 (coldSubPort i v) :=
    congrArg (fun c : FixedBitMultitape.Config ColdPackedSubPhase 8 => c.2 (coldSubPort i v)) At
  have Poly : PublicFactorOutputCodec.ofDense zs=
      PublicFactorOutputCodec.ofDense xs-PublicFactorOutputCodec.ofDense ys := by
    simpa [zs] using PublicRemainderCancel.affine_update [] xs ys Eq
  refine ⟨t,u,?_,First,Tag,?_,Poly,?_,?_,?_,
    (residentTapeRun ports coldPackedSubtract s t).2⟩
  · simpa only [Xa,x,List.length_map] using T
  · intro v
    have Z := View 0 v
    rw [coldSubViewAt] at Z
    exact Z
  · intro v
    have Z := View 1 v
    rw [coldSubViewAt] at Z
    exact Z.trans (OnG v).symm
  · intro v
    have Z := View 2 v
    rw [coldSubViewAt] at Z
    change u.2 (ports.address (coldSubPort 2 v))=macPackedTape (coldDiffWord ⟨[],canonicalBits w p⟩) v at Z
    rw [coldSubWordTape] at Z
    exact Z.trans (OnP v).symm
  · intro v
    have Z := View 3 v
    rw [coldSubViewAt] at Z
    change u.2 (ports.address (coldSubPort 3 v))=macPackedTape (coldDiffWord ⟨[],[]⟩) v at Z
    rw [coldSubWordTape] at Z
    exact Z.trans (OnS v).symm

/-- Exact mounted post-framer subtraction on the original packed A/FQ
pairs and original modulus with a true virgin scratch; the original
macPaidTrim consumes the actual right-fenced computed A and retains the
trimmer's nonzero witness on its `.done` branch. -/
theorem mountedColdPackedSubtractTrimNonzero {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 8 N) (bank : Fin N → Tape Bool) (xs ys : List (ZMod p))
    (Eq : xs.length=ys.length)
    (OnA : ∀ v, bank (ports.address (coldSubPort 0 v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients xs).reverse,[]⟩ v)
    (OnG : ∀ v, bank (ports.address (coldSubPort 1 v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients ys).reverse,[]⟩ v)
    (OnP : ∀ v, bank (ports.address (coldSubPort 2 v))=
      prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (OnS : ∀ v, bank (ports.address (coldSubPort 3 v))=Tape.mk₂ [] []) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let B := residentTapeMachine ports coldPackedSubtract
    let target := coldSubTargetPorts ports
    ∃ (i : Nat) (u : FixedBitMultitape.Config ColdPackedSubPhase N) (j : Nat)
        (out : FixedBitMultitape.Config (ColdPackedSubPhase ⊕ PublicHigherDerivativeTrim.Phase) N)
        (kept : List (ZMod p)),
      i ≤ (PublicFactorInputCodec.paddedCoefficients xs).length+3+xs.length*(1+(diffCost w+1)) ∧
      B.runToHalt i (.probe,bank)=some (i,u) ∧ u.1=.ready ∧
      j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*xs.length) xs.length ∧
      (coldPackedSubtractTrim ports).runToHalt j (.inl .probe,bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ PublicFactorOutputCodec.ofDense kept≠0 ∧ out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense xs-PublicFactorOutputCodec.ofDense ys ∧
      (∀ v, out.2 (ports.address (coldSubPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ a, ports.select a=none → u.2 a=bank a) ∧
      (∀ a, target.select a=none → out.2 a=u.2 a) := by
  intro w B target
  let zs := xs.zipWith (· - ·) ys
  let s : FixedBitMultitape.Config ColdPackedSubPhase N := (.probe,bank)
  obtain ⟨i,u,Cost,First,Tag,Ready,Poly,_,_,_,Frame⟩ :=
    mountedColdPackedSubtractReady ports bank xs ys Eq OnA OnG OnP OnS
  have OnZ (v : Bool) : u.2 (target.address (finTwoEquiv.symm v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v := by
    change u.2 (ports.address (coldSubPort 0 (finTwoEquiv (finTwoEquiv.symm v))))=_
    rw [Equiv.apply_symm_apply]
    exact Ready v
  obtain ⟨j,out,kept,Jbound,Run,Shape,Same,Read,Other⟩ :=
    mountedDenseMACTrimCanonicalNonzero B target coldSubAdmit s u i zs First (by rw [Tag]; rfl) OnZ
  have Size : zs.length=xs.length := by simp [zs,List.length_zipWith,Eq]
  refine ⟨i,u,j,out,kept,Cost,First,Tag,?_,Run,Shape,Same.trans Poly,?_,Frame,Other⟩
  · simpa only [Size] using Jbound
  · intro v
    have R := Read v
    change out.2 (ports.address (coldSubPort 0 (finTwoEquiv (finTwoEquiv.symm v))))=_ at R
    rwa [Equiv.apply_symm_apply] at R

/-- Compatibility projection of the same mounted subtraction and trim run. -/
theorem mountedColdPackedSubtractTrim {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 8 N) (bank : Fin N → Tape Bool) (xs ys : List (ZMod p))
    (Eq : xs.length=ys.length)
    (OnA : ∀ v, bank (ports.address (coldSubPort 0 v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients xs).reverse,[]⟩ v)
    (OnG : ∀ v, bank (ports.address (coldSubPort 1 v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients ys).reverse,[]⟩ v)
    (OnP : ∀ v, bank (ports.address (coldSubPort 2 v))=
      prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (OnS : ∀ v, bank (ports.address (coldSubPort 3 v))=Tape.mk₂ [] []) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let B := residentTapeMachine ports coldPackedSubtract
    let target := coldSubTargetPorts ports
    ∃ (i : Nat) (u : FixedBitMultitape.Config ColdPackedSubPhase N) (j : Nat)
        (out : FixedBitMultitape.Config (ColdPackedSubPhase ⊕ PublicHigherDerivativeTrim.Phase) N)
        (kept : List (ZMod p)),
      i ≤ (PublicFactorInputCodec.paddedCoefficients xs).length+3+xs.length*(1+(diffCost w+1)) ∧
      B.runToHalt i (.probe,bank)=some (i,u) ∧ u.1=.ready ∧
      j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*xs.length) xs.length ∧
      (coldPackedSubtractTrim ports).runToHalt j (.inl .probe,bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense xs-PublicFactorOutputCodec.ofDense ys ∧
      (∀ v, out.2 (ports.address (coldSubPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ a, ports.select a=none → u.2 a=bank a) ∧
      (∀ a, target.select a=none → out.2 a=u.2 a) := by
  obtain ⟨i,u,j,out,kept,Cost,Sub,Ready,TrimCost,Trim,Shape,Value,Read,SubFrame,TrimFrame⟩ :=
    mountedColdPackedSubtractTrimNonzero ports bank xs ys Eq OnA OnG OnP OnS
  exact ⟨i,u,j,out,kept,Cost,Sub,Ready,TrimCost,Trim,
    Shape.elim Or.inl (fun ⟨Canonical,_,Done⟩ => Or.inr ⟨Canonical,Done⟩),
    Value,Read,SubFrame,TrimFrame⟩

inductive DdfOnePhase where
  | skip (seen : Bool)
  | scan (first borrow carry : Bool)
  | back (borrow : Bool)
  | replay | suffix
  deriving DecidableEq, Fintype

private def ddfOneCore : FixedBitMultitape DdfOnePhase 8 where
  controlFinite := inferInstance
  transition q h :=
    let rd (i : Fin 4) := macPackedRead fun v => h (coldSubPort i v)
    let row (a p s : Option Dir) (x z : Option (Option PackedCell)) :=
      coldSubRow h ![a,none,p,s] ![x,none,none,z]
    let l := some Dir.left
    let r := some Dir.right
    match q with
    | .skip seen =>
      match rd 0 with
      | some (.data _) => some (.skip true,row r none none none none)
      | some .sep => if seen then some (.scan true false false,row r none none none none) else none
      | none => none
    | .scan first b c =>
      match rd 0,rd 2,rd 3 with
      | some (.data x),some (.data p),none =>
        let a := PublicRemainderCancel.column x first p b c
        some (.scan false a.borrow a.carry,
          row r r r (some (some (.data a.lo))) (some (some (.data a.hi))))
      | some .sep,none,none => some (.back b,row l l l none none)
      | _,_,_ => none
    | .back use =>
      match rd 2 with
      | none => some (.replay,row r r r none none)
      | some (.data _) =>
        match rd 0,rd 3 with
        | some (.data x),some (.data y) =>
          some (.back use,row l l l (some (some (.data (if use then y else x)))) (some none))
        | _,_ => none
      | some .sep => none
    | .replay =>
      match rd 0 with
      | some (.data _) => some (.replay,row r none none none none)
      | some .sep => some (.suffix,row r none none none none)
      | none => none
    | .suffix =>
      (rd 0).map fun _ => (.suffix,row r none none none none)


/-- The DDF target is slot 0. Only its authentic suffix halt admits the old paid trim. -/
def ddfRole4SubX {N : Nat} (ports : ResidentTapeLanes 8 N) :
    FixedBitMultitape (DdfOnePhase ⊕ PublicHigherDerivativeTrim.Phase) N :=
  macPaidTrim (residentTapeMachine ports ddfOneCore) (coldSubTargetPorts ports)
    (fun | .suffix => true | _ => false)

private def ddfOnePhaseOf (s : Diff) : DdfOnePhase :=
  match s.mode with
  | .forward b c => .scan s.modulus.past.isEmpty b c
  | .back use => .back use
  | .replay => .replay
  | .done => .suffix
  | .bad => .skip false

private def ddfOneWord (old : List PackedCell) (s : Diff) (i : Fin 4) : PackedHead :=
  if i=3 then ⟨s.scratch.past.map PackedCell.data++old,s.scratch.rest.map PackedCell.data⟩
  else coldDiffRole s i

private def ddfOneTape (old : List PackedCell) (park : Bool → Tape Bool)
    (s : Diff) (i : Fin 4) (v : Bool) : Tape Bool :=
  if i=1 then park v else
  let t := macPackedTape (ddfOneWord old s i) v
  if coldDiffOffset s i then t.move .left else t

private def ddfOneImage (old : List PackedCell) (park : Bool → Tape Bool)
    (s : Diff) : FixedBitMultitape.Config DdfOnePhase 8 :=
  (ddfOnePhaseOf s,fun j => ddfOneTape old park s (coldSubNumber j).1 (coldSubNumber j).2)

private theorem ddfOneRead (old : List PackedCell) (park : Bool → Tape Bool)
    (s : Diff) (i : Fin 4) (I : i≠1) :
    macPackedRead (fun v => ((ddfOneImage old park s).2 (coldSubPort i v)).head) =
      if coldDiffOffset s i then (ddfOneWord old s i).past.head?
      else (ddfOneWord old s i).rest.head? := by
  simp only [ddfOneImage,coldSubPort,Equiv.apply_symm_apply,ddfOneTape,I,ite_false]
  split
  · exact macPackedReadLeft _
  · exact macPackedReadRight _

private theorem ddfOneDrive (old : List PackedCell) (park : Bool → Tape Bool)
    (s z : Diff) (d : Fin 4 → Option Dir) (w : Fin 4 → Option (Option PackedCell))
    (E : ddfOneCore.transition (ddfOneImage old park s).1
      (fun j => ((ddfOneImage old park s).2 j).head) =
      some (ddfOnePhaseOf z,coldSubRow (fun j => ((ddfOneImage old park s).2 j).head) d w))
    (H : ∀ i v, coldDiffEffect (ddfOneTape old park s i v) v (d i) (w i) =
      ddfOneTape old park z i v) :
    ddfOneCore.step (ddfOneImage old park s)=some (ddfOneImage old park z) := by
  change (ddfOneCore.transition _ _).map _=_
  rw [E]
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  let i := (coldSubNumber j).1
  let v := (coldSubNumber j).2
  have K := H i v
  let x := match w i with
    | none => (ddfOneTape old park s i v).head
    | some none => false
    | some (some a) => macPackedCode a v
  change macApply (ddfOneTape old park s i v) (x,d i)=ddfOneTape old park z i v
  rw [← K]
  cases W : w i with
  | none =>
    cases d i with
    | none =>
      change (ddfOneTape old park s i v).write x=_
      simp only [x,W,coldDiffEffect,Tape.write_self]
    | some m =>
      change ((ddfOneTape old park s i v).write x).move m=_
      simp only [x,W,coldDiffEffect,Tape.write_self]
  | some c => cases c <;> cases d i <;> simp only [x,W,coldDiffEffect] <;> rfl

private theorem ddfOneBackFence (old : List PackedCell) (park : Bool → Tape Bool)
    (use : Bool) (a g : PackedHead) (ps : List Bool) :
    let s : Diff := ⟨.back use,a,g,⟨[],ps⟩,⟨[],[]⟩⟩
    ddfOneCore.step (ddfOneImage old park s)=
      some (ddfOneImage old park (diffTick s).1) := by
  intro s
  apply ddfOneDrive (d:=![some .right,none,some .right,some .right]) (w:=![none,none,none,none])
  · change ddfOneCore.transition (ddfOnePhaseOf s) _ = _
    simp only [ddfOneCore,s,ddfOnePhaseOf]
    rw [ddfOneRead old park s 2 (by decide)]
    rfl
  · intro i v
    fin_cases i <;> simp [s,ddfOneTape,ddfOneWord,coldDiffOffset,coldDiffRole,coldDiffWord,
      coldDiffEffect,diffTick,Tape.move_left_right]

private def ddfGhostCells : Bool → List Bool → List PackedCell
  | _, [] => [.sep]
  | first, _::ps => .data first :: ddfGhostCells false ps

private def ddfGhost (s : Diff) : Prop :=
  match s.mode with
  | .forward .. => s.divisor.rest = ddfGhostCells s.modulus.past.isEmpty s.modulus.rest
  | _ => True

private theorem ddfGhostZeros (ps : List Bool) :
    ddfGhostCells false ps = packet (List.replicate ps.length false) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [ddfGhostCells,packet,List.replicate_succ,ih]

private theorem ddfOneZeroBits (n : Nat) : canonicalBits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have E : canonicalBits (n+1) 0 = false::canonicalBits n 0 := rfl
    rw [E,ih,List.replicate_succ]

private theorem ddfGhostStart (w p : Nat) :
    ddfGhostCells true (canonicalBits w p) = packet (canonicalBits w 1) := by
  cases w with
  | zero => rfl
  | succ n =>
    cases H : canonicalBits (n+1) p with
    | nil =>
      have L := canonicalBits_length (n+1) p
      rw [H] at L
      simp at L
    | cons b ps =>
      have L : ps.length=n := by
        have L := canonicalBits_length (n+1) p
        rw [H,List.length_cons] at L
        exact Nat.succ.inj L
      have E : canonicalBits (n+1) 1 = true::canonicalBits n 0 := rfl
      simp [ddfGhostCells,ddfGhostZeros,E,ddfOneZeroBits,L,packet]

private theorem ddfOneScanBit (old : List PackedCell) (park : Bool → Tape Bool)
    (x p b c : Bool) (lp lu gp gu : List PackedCell) (mp pr hist : List Bool) :
    let s : Diff := ⟨.forward b c,⟨lp,.data x::lu⟩,⟨gp,.data mp.isEmpty::gu⟩,
      ⟨mp,p::pr⟩,⟨hist,[]⟩⟩
    ddfOneCore.step (ddfOneImage old park s)=
      some (ddfOneImage old park (diffTick s).1) := by
  intro s
  let a := PublicRemainderCancel.column x mp.isEmpty p b c
  apply ddfOneDrive (d:=![some .right,none,some .right,some .right])
    (w:=![some (some (.data a.lo)),none,none,some (some (.data a.hi))])
  · change ddfOneCore.transition (ddfOnePhaseOf s) _ = _
    simp only [ddfOneCore,s,ddfOnePhaseOf]
    rw [ddfOneRead old park s 0 (by decide),ddfOneRead old park s 2 (by decide),
      ddfOneRead old park s 3 (by decide)]
    rfl
  · intro i v
    fin_cases i <;> simp [s,a,ddfOneTape,ddfOneWord,coldDiffOffset,coldDiffRole,
      coldDiffWord,diffTick,WordHead.advance,coldDiffEffect,
      coldPackedOverwrite,macPackedRight,macPackedAppend]

private theorem ddfOneDelimiter (old : List PackedCell) (park : Bool → Tape Bool)
    (b c : Bool) (lp lu gp gu : List PackedCell) (mp hist : List Bool) :
    let s : Diff := ⟨.forward b c,⟨lp,.sep::lu⟩,⟨gp,.sep::gu⟩,⟨mp,[]⟩,⟨hist,[]⟩⟩
    ddfOneCore.step (ddfOneImage old park s)=
      some (ddfOneImage old park (diffTick s).1) := by
  intro s
  apply ddfOneDrive (d:=![some .left,none,some .left,some .left]) (w:=![none,none,none,none])
  · change ddfOneCore.transition (ddfOnePhaseOf s) _ = _
    simp only [ddfOneCore,s,ddfOnePhaseOf]
    rw [ddfOneRead old park s 0 (by decide),ddfOneRead old park s 2 (by decide),
      ddfOneRead old park s 3 (by decide)]
    rfl
  · intro i v
    fin_cases i <;> simp [s,ddfOneTape,ddfOneWord,coldDiffOffset,coldDiffRole,
      coldDiffWord,diffTick,coldDiffEffect]

private theorem ddfOneBackBit (old : List PackedCell) (park : Bool → Tape Bool)
    (use x p y : Bool) (lp lu : List PackedCell) (g : PackedHead) (mp pr hist : List Bool) :
    let s : Diff := ⟨.back use,⟨.data x::lp,lu⟩,g,⟨p::mp,pr⟩,⟨y::hist,[]⟩⟩
    ddfOneCore.step (ddfOneImage old park s)=
      some (ddfOneImage old park (diffTick s).1) := by
  intro s
  apply ddfOneDrive (d:=![some .left,none,some .left,some .left])
    (w:=![some (some (.data (if use then y else x))),none,none,some none])
  · change ddfOneCore.transition (ddfOnePhaseOf s) _ = _
    simp only [ddfOneCore,s,ddfOnePhaseOf]
    rw [ddfOneRead old park s 2 (by decide),ddfOneRead old park s 0 (by decide),
      ddfOneRead old park s 3 (by decide)]
    rfl
  · intro i v
    fin_cases i <;>
      first
      | (simp [s,ddfOneTape,ddfOneWord,coldDiffEffect,coldDiffOffset,coldDiffRole,
          coldDiffWord,diffTick,coldPackedOverwrite,macPackedLeft]; done)
      | (change
          (((macPackedTape ⟨.data y::(hist.map PackedCell.data++old),[]⟩ v).move .left).write false).move .left =
          (macPackedTape ⟨hist.map PackedCell.data++old,[]⟩ v).move .left
         exact macPackedEraseLeft (hist.map PackedCell.data++old) (.data y) v)

private theorem ddfOneReplay (old : List PackedCell) (park : Bool → Tape Bool)
    (a : PackedCell) (l r : List PackedCell) (g : PackedHead) (p h : WordHead) :
    let s : Diff := ⟨.replay,⟨l,a::r⟩,g,p,h⟩
    ddfOneCore.step (ddfOneImage old park s)=
      some (ddfOneImage old park (diffTick s).1) := by
  intro s
  cases a <;>
    (apply ddfOneDrive (d:=![some .right,none,none,none]) (w:=![none,none,none,none])
     · change ddfOneCore.transition (ddfOnePhaseOf s) _ = _
       simp only [ddfOneCore,s,ddfOnePhaseOf]
       rw [ddfOneRead old park s 0 (by decide)]
       rfl
     · intro i v
       fin_cases i <;> simp [s,ddfOneTape,ddfOneWord,coldDiffEffect,coldDiffOffset,
         coldDiffRole,coldDiffWord,diffTick,macPackedRight])

private theorem ddfOneStep (old : List PackedCell) (park : Bool → Tape Bool)
    (s : Diff) (G : coldDiffVirgin s) (V : ddfGhost s)
    (Live : s.mode ≠ .done) (Good : (diffTick s).1.mode ≠ .bad) :
    ddfOneCore.step (ddfOneImage old park s)=some (ddfOneImage old park (diffTick s).1) ∧
      coldDiffVirgin (diffTick s).1 ∧ ddfGhost (diffTick s).1 := by
  have K := (coldDiffStep s G Live Good).2
  suffices H : ddfOneCore.step (ddfOneImage old park s)=
      some (ddfOneImage old park (diffTick s).1) ∧ ddfGhost (diffTick s).1 by
    exact ⟨H.1,K,H.2⟩
  rcases s with ⟨mode,⟨lp,lu⟩,⟨gp,gu⟩,⟨mp,pr⟩,⟨hist,sr⟩⟩
  obtain ⟨E,L⟩ : sr=[] ∧ hist.length=mp.length := G
  subst sr
  cases mode with
  | forward b c =>
    cases pr with
    | nil =>
      change gu=[.sep] at V
      subst gu
      cases lu with
      | nil => exact (Good rfl).elim
      | cons a lu =>
        cases a with
        | sep => exact ⟨ddfOneDelimiter old park b c lp lu gp [] mp hist,True.intro⟩
        | data x => exact (Good rfl).elim
    | cons p pr =>
      change gu=.data mp.isEmpty::ddfGhostCells false pr at V
      subst gu
      cases lu with
      | nil => exact (Good rfl).elim
      | cons a lu =>
        cases a with
        | sep => exact (Good rfl).elim
        | data x =>
          refine ⟨ddfOneScanBit old park x p b c lp lu gp (ddfGhostCells false pr) mp pr hist,?_⟩
          rfl
  | back use =>
    cases mp with
    | nil =>
      have E : hist=[] := List.length_eq_zero_iff.mp L
      subst hist
      exact ⟨ddfOneBackFence old park use ⟨lp,lu⟩ ⟨gp,gu⟩ pr,True.intro⟩
    | cons p mp =>
      cases lp with
      | nil => exact (Good rfl).elim
      | cons x lp =>
        cases x with
        | sep => exact (Good rfl).elim
        | data x =>
          cases hist with
          | nil => exact (Good rfl).elim
          | cons y hist =>
            exact ⟨ddfOneBackBit old park use x p y lp lu ⟨gp,gu⟩ mp pr hist,True.intro⟩
  | replay =>
    cases lu with
    | nil => exact (Good rfl).elim
    | cons a lu =>
      refine ⟨ddfOneReplay old park a lp lu ⟨gp,gu⟩ ⟨mp,pr⟩ ⟨hist,[]⟩,?_⟩
      cases a <;> exact True.intro
  | done => exact (Live rfl).elim
  | bad => exact (Good rfl).elim

-- Ends LIVE in .suffix. Do not attach this using a halt at the replay boundary.
private theorem ddfOneTrace (old : List PackedCell) (park : Bool → Tape Bool)
    (s z : Diff) (n : Nat) (G : coldDiffVirgin s) (V : ddfGhost s)
    (R : (execute diffTick n s).1=z) (Z : z.mode=.done) :
    ∃ t≤n, ddfOneCore.run t (ddfOneImage old park s)=ddfOneImage old park z ∧
      ∀ j<t, ddfOneCore.step (ddfOneCore.run j (ddfOneImage old park s))≠none := by
  induction n generalizing s with
  | zero =>
    have H : s=z := R
    subst z
    exact ⟨0,Nat.le_refl _,rfl,fun _ J => (Nat.not_lt_zero _ J).elim⟩
  | succ n ih =>
    by_cases D : s.mode=.done
    · rw [coldDiffIdle s (.inl D)] at R
      subst z
      exact ⟨0,Nat.zero_le _,rfl,fun _ J => (Nat.not_lt_zero _ J).elim⟩
    · let q := (diffTick s).1
      have T : (execute diffTick n q).1=z := by
        simpa only [execute.eq_2] using R
      have N : q.mode≠.bad := by
        intro B
        rw [coldDiffIdle q (.inr B)] at T
        rw [T,Z] at B
        cases B
      obtain ⟨Step,G',V'⟩ := ddfOneStep old park s G V D N
      obtain ⟨t,K,Run,Live⟩ := ih q G' V' T
      refine ⟨t+1,Nat.succ_le_succ K,?_,?_⟩
      · simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,Step,Option.getD_some] using Run
      · intro j J
        cases j with
        | zero =>
          change ddfOneCore.step (ddfOneImage old park s)≠none
          rw [Step]
          exact Option.some_ne_none _
        | succ j =>
          simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,Step,Option.getD_some]
            using Live j (Nat.lt_of_succ_lt_succ J)

private theorem ddfOnePaid (old : List PackedCell) (park : Bool → Tape Bool)
    (w p x : Nat) (hp : 1<p) (fit : p<2^w) (hx : x<p) (lp lu : List PackedCell) :
    let s : Diff := ⟨.forward false false,⟨lp,packet (canonicalBits w x)++lu⟩,
      ⟨[],packet (canonicalBits w 1)⟩,⟨[],canonicalBits w p⟩,⟨[],[]⟩⟩
    let z : Diff := ⟨.done,⟨(packet (canonicalBits w (PublicRemainderCancel.subValue p x 1))).reverse++lp,lu⟩,
      ⟨(packet (canonicalBits w 1)).reverse,[]⟩,⟨[],canonicalBits w p⟩,⟨[],[]⟩⟩
    ∃ t≤diffCost w,
      ddfOneCore.run t (ddfOneImage old park s)=ddfOneImage old park z ∧
      ∀ j<t, ddfOneCore.step (ddfOneCore.run j (ddfOneImage old park s))≠none := by
  intro s z
  have H : execute diffTick (diffCost w) s=(z,[]) := by
    simpa only [s,z,List.append_nil] using
      PublicRemainderCancel.diff_exact w p x 1 (by omega) fit hx hp lp lu [] [] []
  have G : coldDiffVirgin s := ⟨rfl,rfl⟩
  have V : ddfGhost s := by
    change packet (canonicalBits w 1) = ddfGhostCells true (canonicalBits w p)
    exact (ddfGhostStart w p).symm
  exact ddfOneTrace old park s z _ G V (congrArg Prod.fst H) rfl

private theorem ddfOneMountedNone {N : Nat} (P : ResidentTapeLanes 8 N)
    (s : FixedBitMultitape.Config DdfOnePhase N) :
    (residentTapeMachine P ddfOneCore).step s=none ↔
      ddfOneCore.step (residentTapeView P s)=none := by
  let q := ddfOneCore.transition s.1 (fun i => (s.2 (P.address i)).head)
  change ((q.map _).map _=none) ↔ (q.map _=none)
  cases q <;> simp only [Option.map_none,Option.map_some,reduceCtorEq]


private def ddfOneFlat (old : List PackedCell) (park : Bool → Tape Bool) (mu : List Bool)
    (q : DdfOnePhase) (l r : List PackedCell) :
    FixedBitMultitape.Config DdfOnePhase 8 :=
  (q,(ddfOneImage old park
    ⟨.done,⟨l,r⟩,⟨[],[]⟩,⟨[],mu⟩,⟨[],[]⟩⟩).2)

private theorem ddfOneFlatRead (old : List PackedCell) (park : Bool → Tape Bool)
    (mu : List Bool) (q : DdfOnePhase) (l r : List PackedCell) :
    macPackedRead (fun v => ((ddfOneFlat old park mu q l r).2 (coldSubPort 0 v)).head)=r.head? := by
  let s : Diff := ⟨.done,⟨l,r⟩,⟨[],[]⟩,⟨[],mu⟩,⟨[],[]⟩⟩
  change macPackedRead (fun v => ((ddfOneImage old park s).2 (coldSubPort 0 v)).head)=_
  exact ddfOneRead old park s 0 (by decide)

private theorem ddfOneFlatTape (old : List PackedCell) (park : Bool → Tape Bool)
    (mu : List Bool) (q : DdfOnePhase) (l r : List PackedCell)
    (i : Fin 4) (v : Bool) :
    (ddfOneFlat old park mu q l r).2 (coldSubPort i v) =
      ddfOneTape old park ⟨.done,⟨l,r⟩,⟨[],[]⟩,⟨[],mu⟩,⟨[],[]⟩⟩ i v := by
  simp only [ddfOneFlat,ddfOneImage,coldSubPort,Equiv.apply_symm_apply]

private def ddfOneRightRow (h : Fin 8 → Bool) : Fin 8 → Bool × Option Dir :=
  coldSubRow h ![some .right,none,none,none] ![none,none,none,none]

private theorem ddfOneFlatStep (old : List PackedCell) (park : Bool → Tape Bool)
    (mu : List Bool) (q q' : DdfOnePhase) (l r : List PackedCell) (a : PackedCell)
    (Row : ∀ h, macPackedRead (fun v => h (coldSubPort 0 v))=some a →
      ddfOneCore.transition q h=some (q',ddfOneRightRow h)) :
    ddfOneCore.step (ddfOneFlat old park mu q l (a::r)) =
      some (ddfOneFlat old park mu q' (a::l) r) := by
  let s := ddfOneFlat old park mu q l (a::r)
  have E := Row (fun j => (s.2 j).head)
    (ddfOneFlatRead old park mu q l (a::r))
  change (ddfOneCore.transition q (fun j => (s.2 j).head)).map _=_
  rw [E]
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  obtain ⟨⟨i,v⟩,rfl⟩ := coldSubNumber.symm.surjective j
  change macApply (s.2 (coldSubPort i v))
    (ddfOneRightRow (fun j => (s.2 j).head) (coldSubPort i v)) =
      (ddfOneFlat old park mu q' (a::l) r).2 (coldSubPort i v)
  simp only [s,ddfOneRightRow,coldSubPort,coldSubRow,ddfOneFlat,ddfOneImage,
    Equiv.apply_symm_apply]
  fin_cases i
  · exact (congrArg (fun t : Tape Bool => t.move .right) (Tape.write_self _)).trans
      (macPackedRight l r a v)
  · exact Tape.write_self _
  · exact Tape.write_self _
  · exact Tape.write_self _

private def ddfNativeLive {Q : Type} {N : Nat} (M : FixedBitMultitape Q N) (n : Nat)
    (s z : FixedBitMultitape.Config Q N) : Prop :=
  M.run n s=z ∧ ∀ j<n, M.step (M.run j s)≠none

private theorem ddfNativeLive_cons {Q : Type} {N : Nat} (M : FixedBitMultitape Q N)
    {n : Nat} {s t z : FixedBitMultitape.Config Q N}
    (Step : M.step s=some t) (Run : ddfNativeLive M n t z) :
    ddfNativeLive M (n+1) s z := by
  refine ⟨by simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,Step,Option.getD_some]
    using Run.1,?_⟩
  intro j J
  cases j with
  | zero =>
    change M.step s≠none
    rw [Step]
    exact Option.some_ne_none _
  | succ j =>
    simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,Step,Option.getD_some]
      using Run.2 j (Nat.lt_of_succ_lt_succ J)

private theorem ddfNativeLive_join {Q : Type} {N : Nat} (M : FixedBitMultitape Q N)
    {i j : Nat} {s t z : FixedBitMultitape.Config Q N}
    (A : ddfNativeLive M i s t) (B : ddfNativeLive M j t z) :
    ddfNativeLive M (i+j) s z := by
  refine ⟨by rw [FixedBitMultitape.run_add,A.1]; exact B.1,?_⟩
  intro l L
  by_cases H : l < i
  · exact A.2 l H
  · have K : l-i<j := by omega
    rw [show l=i+(l-i) by omega,FixedBitMultitape.run_add,A.1]
    exact B.2 _ K

private theorem ddfNativeLive_then_first {Q : Type} {N : Nat} (M : FixedBitMultitape Q N)
    {i j : Nat} {s t z : FixedBitMultitape.Config Q N}
    (A : ddfNativeLive M i s t) (B : M.runToHalt j t=some (j,z)) :
    M.runToHalt (i+j) s=some (i+j,z) := by
  induction i generalizing s with
  | zero =>
    have E : s=t := A.1
    simpa only [Nat.zero_add,E] using B
  | succ i ih =>
    cases E : M.step s with
    | none => exact (A.2 0 (Nat.zero_lt_succ i) E).elim
    | some u =>
      have F (r : Nat) : M.run (r+1) s=M.run r u := by
        simp only [FixedBitMultitape.run,FixedBitMultitape.advance,E,Option.getD_some]
      have T : ddfNativeLive M i u t := by
        refine ⟨(F i).symm.trans A.1,?_⟩
        intro r R
        rw [←F]
        exact A.2 (r+1) (Nat.succ_lt_succ R)
      rw [Nat.succ_add,FixedBitMultitape.runToHalt,E]
      change (M.runToHalt (i+j) u).map (fun c => (c.1+1,c.2))=_
      rw [ih T]
      rfl

private theorem ddfOneSkip (old : List PackedCell) (park : Bool → Tape Bool)
    (mu bs : List Bool) (l r : List PackedCell) (seen : Bool)
    (Nonempty : bs=[] → seen=true) :
    ddfNativeLive ddfOneCore (bs.length+1)
      (ddfOneFlat old park mu (.skip seen) l (packet bs++r))
      (ddfOneFlat old park mu (.scan true false false) ((packet bs).reverse++l) r) := by
  induction bs generalizing l seen with
  | nil =>
    have S := Nonempty rfl
    subst seen
    have H := ddfOneFlatStep old park mu (.skip true) (.scan true false false) l r .sep
      (by intro h R; simp [ddfOneCore,ddfOneRightRow,R])
    let z := ddfOneFlat old park mu (.scan true false false) (.sep::l) r
    have Z : ddfNativeLive ddfOneCore 0 z z :=
      ⟨rfl,fun _ J => (Nat.not_lt_zero _ J).elim⟩
    simpa [packet,z] using ddfNativeLive_cons ddfOneCore H Z
  | cons a bs ih =>
    have H := ddfOneFlatStep old park mu (.skip seen) (.skip true)
      l (packet bs++r) (.data a)
      (by intro h R; simp [ddfOneCore,ddfOneRightRow,R])
    have T := ih (.data a::l) true (by intro; rfl)
    have E : packet (a::bs)=.data a::packet bs := rfl
    simpa only [E,List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,List.nil_append] using ddfNativeLive_cons ddfOneCore H T

private theorem ddfOneSuffixFirst (old : List PackedCell) (park : Bool → Tape Bool)
    (mu : List Bool) (l r : List PackedCell) :
    ddfOneCore.runToHalt r.length (ddfOneFlat old park mu .suffix l r)=
      some (r.length,ddfOneFlat old park mu .suffix (r.reverse++l) []) := by
  induction r generalizing l with
  | nil =>
    let s := ddfOneFlat old park mu .suffix l []
    have H : ddfOneCore.step s=none := by
      have R : macPackedRead (fun v => (s.2 (coldSubPort 0 v)).head)=none :=
        ddfOneFlatRead old park mu .suffix l []
      change (ddfOneCore.transition .suffix (fun j => (s.2 j).head)).map _=none
      simp only [ddfOneCore,R,Option.map_none]
    simp only [s,List.length_nil,List.reverse_nil,List.nil_append,FixedBitMultitape.runToHalt,H]
  | cons a r ih =>
    have H := ddfOneFlatStep old park mu .suffix .suffix l r a
      (by intro h R; simp [ddfOneCore,ddfOneRightRow,R])
    simp only [List.length_cons,FixedBitMultitape.runToHalt,H,ih (a::l),Option.map_some,
      List.reverse_cons,List.append_assoc,List.singleton_append]

private theorem ddfOneLocalFirst (old : List PackedCell) (park : Bool → Tape Bool)
    (w p x₀ x₁ : Nat) (hp : 1<p) (fit : p<2^w) (hx : x₁<p) (r : List PackedCell) :
    let mu := canonicalBits w p
    let a := packet (canonicalBits w x₀)
    let b := packet (canonicalBits w x₁)
    let c := packet (canonicalBits w (PublicRemainderCancel.subValue p x₁ 1))
    ∃ t, 0<t ∧ t≤(w+1)+diffCost w+r.length ∧
      ddfOneCore.runToHalt t (ddfOneFlat old park mu (.skip false) [] (a++b++r)) =
        some (t,ddfOneFlat old park mu .suffix ((a++c++r).reverse) []) := by
  intro mu a b c
  have W : 0<w := by
    cases w with
    | zero => simp at fit; omega
    | succ n => exact Nat.succ_pos n
  have NE : canonicalBits w x₀=[] → false=true := by
    intro E
    have L := canonicalBits_length w x₀
    rw [E,List.length_nil] at L
    omega
  have Skip := ddfOneSkip old park mu (canonicalBits w x₀) [] (b++r) false NE
  obtain ⟨j,J,Run,Live⟩ := ddfOnePaid old park w p x₁ hp fit hx a.reverse r
  have View :
      ddfOneImage old park
        ⟨.forward false false,⟨a.reverse,b++r⟩,⟨[],packet (canonicalBits w 1)⟩,⟨[],mu⟩,⟨[],[]⟩⟩ =
        ddfOneFlat old park mu (.scan true false false) a.reverse (b++r) ∧
      ddfOneImage old park
        ⟨.done,⟨c.reverse++a.reverse,r⟩,⟨(packet (canonicalBits w 1)).reverse,[]⟩,⟨[],mu⟩,⟨[],[]⟩⟩ =
        ddfOneFlat old park mu .suffix (c.reverse++a.reverse) r := by
    constructor <;> refine Prod.ext rfl (funext fun j => ?_)
    all_goals
      obtain ⟨⟨i,v⟩,rfl⟩ := coldSubNumber.symm.surjective j
      simp only [ddfOneImage,ddfOneFlat,Equiv.apply_symm_apply]
      fin_cases i <;> rfl
  have Scan : ddfNativeLive ddfOneCore j
      (ddfOneFlat old park mu (.scan true false false) a.reverse (b++r))
      (ddfOneFlat old park mu .suffix (c.reverse++a.reverse) r) := by
    rw [←View.1,←View.2]
    exact ⟨Run,Live⟩
  have Skip' : ddfNativeLive ddfOneCore (w+1)
      (ddfOneFlat old park mu (.skip false) [] (a++b++r))
      (ddfOneFlat old park mu (.scan true false false) a.reverse (b++r)) := by
    simpa only [a,List.append_assoc,List.append_nil,canonicalBits_length] using Skip
  have Before := ddfNativeLive_join ddfOneCore Skip' Scan
  have Finish := ddfOneSuffixFirst old park mu (c.reverse++a.reverse) r
  refine ⟨(w+1)+j+r.length,by omega,by omega,?_⟩
  simpa only [List.reverse_append,List.append_assoc] using
    ddfNativeLive_then_first ddfOneCore Before Finish

private theorem ddfOneStaticFirst {N : Nat} (P : ResidentTapeLanes 8 N)
    (s : FixedBitMultitape.Config DdfOnePhase N)
    (t : Nat) (u : FixedBitMultitape.Config DdfOnePhase 8)
    (K : ddfOneCore.runToHalt t (residentTapeView P s) = some (t,u)) :
    let A := residentTapeMachine P ddfOneCore
    ∃ z, A.runToHalt t s=some (t,z) ∧ residentTapeView P z=u ∧
      ∀ a, P.select a=none → z.2 a=s.2 a := by
  intro A
  obtain ⟨Run,Stop,Live⟩ := ddfOneCore.runToHalt_spec _ _ _ _ K
  let z := A.run t s
  obtain ⟨At,Park⟩ := residentTapeRun P ddfOneCore s t
  have View : residentTapeView P z=u := At.trans Run
  have End : A.step z=none := (ddfOneMountedNone P z).2 (View.symm ▸ Stop)
  obtain ⟨i,I,J⟩ := A.runToHalt_of_run s t End
  have E : i=t := by
    refine le_antisymm I ?_
    by_contra Bad
    have H : i<t := Nat.lt_of_not_ge Bad
    obtain ⟨Reach,Stop',_⟩ := A.runToHalt_spec _ _ _ _ J
    have X : A.step (A.run i s)=none := Reach.symm ▸ Stop'
    have V := (residentTapeRun P ddfOneCore s i).1
    exact Live i H (V ▸ (ddfOneMountedNone P (A.run i s)).1 X)
  exact ⟨z,by simpa only [E] using J,View,Park⟩

private theorem ddfActualPadded {p : Nat} [Fact p.Prime] (x : ZMod p) (xs : List (ZMod p)) :
    PublicFactorInputCodec.paddedCoefficients (x::xs) =
      packet (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) x.val) ++
        PublicFactorInputCodec.paddedCoefficients xs := by
  change packet (PublicFactorInputCodec.rawWord x++[false]) ++
    PublicFactorInputCodec.paddedCoefficients xs=_
  rw [PublicNonmonicPowerIngress.padded_word]

private theorem ddfTargetOff {N : Nat} (P : ResidentTapeLanes 8 N)
    (a : Fin N) (Away : ∀ v, P.address (coldSubPort 0 v)≠a) :
    (coldSubTargetPorts P).select a=none := by
  cases E : (coldSubTargetPorts P).select a with
  | none => rfl
  | some i =>
    have H := (coldSubTargetPorts P).exactSelect a i E
    exact (Away (finTwoEquiv i) H).elim

/-- Execute the actual role-4 child, from the left-fenced warm return,
through the existing paid trim. Other occupied slots return exactly. -/
theorem mountedDdfRole4SubX {p N : Nat} [Fact p.Prime] (P : ResidentTapeLanes 8 N)
    (b : Fin N → Tape Bool) (x₀ x₁ : ZMod p) (xs : List (ZMod p)) (old : List PackedCell)
    (On : ∀ v, b (P.address (coldSubPort 0 v)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients (x₀::x₁::xs)⟩ v)
    (Prime : ∀ v, b (P.address (coldSubPort 2 v)) =
      prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (FQ : ∀ v, b (P.address (coldSubPort 3 v)) = macPackedTape ⟨old,[]⟩ v) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    let zs := x₀::(x₁-1)::xs
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        (DdfOnePhase ⊕ PublicHigherDerivativeTrim.Phase) N) (kept : List (ZMod p)),
      0<j ∧ j≤(w+1)+diffCost w+(PublicFactorInputCodec.paddedCoefficients xs).length+1+
        PublicRemainderDecision.tailCost w ((w+1)*zs.length) zs.length ∧
      (ddfRole4SubX P).runToHalt j (.inl (.skip false),b)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨
        (PublicFactorInputCodec.CanonicalDense kept ∧ PublicFactorOutputCodec.ofDense kept≠0 ∧
          out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense zs ∧
      (∀ v, out.2 (P.address (coldSubPort 0 v)) =
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ (i : Fin 4) (v : Bool), i≠0 →
        out.2 (P.address (coldSubPort i v))=b (P.address (coldSubPort i v))) ∧
      ∀ a, P.select a=none → out.2 a=b a := by
  intro w zs
  let A := residentTapeMachine P ddfOneCore
  let T := coldSubTargetPorts P
  let s : FixedBitMultitape.Config DdfOnePhase N := (.skip false,b)
  let mu := canonicalBits w p
  let tail := PublicFactorInputCodec.paddedCoefficients xs
  let park := fun v => b (P.address (coldSubPort 1 v))
  let a := packet (canonicalBits w x₀.val)
  let c := packet (canonicalBits w (PublicRemainderCancel.subValue p x₁.val 1))
  have hp : 1<p := (Fact.out : p.Prime).one_lt
  have Start : residentTapeView P s =
      ddfOneFlat old park mu (.skip false) [] (a++packet (canonicalBits w x₁.val)++tail) := by
    refine Prod.ext rfl (funext fun j => ?_)
    obtain ⟨⟨i,v⟩,rfl⟩ := coldSubNumber.symm.surjective j
    change b (P.address (coldSubPort i v))=
      (ddfOneFlat old park mu (.skip false) [] (a++packet (canonicalBits w x₁.val)++tail)).2
        (coldSubPort i v)
    rw [ddfOneFlatTape]
    fin_cases i
    · change b (P.address (coldSubPort 0 v)) =
        macPackedTape ⟨[],a++packet (canonicalBits w x₁.val)++tail⟩ v
      simpa only [a,tail,w,ddfActualPadded,List.append_assoc] using On v
    · rfl
    · change b (P.address (coldSubPort 2 v))=macPackedTape (coldDiffWord ⟨[],mu⟩) v
      rw [coldSubWordTape]
      exact Prime v
    · exact FQ v
  obtain ⟨i,I,ICap,Local⟩ := ddfOneLocalFirst old park w p x₀.val x₁.val hp
    (PublicNonmonicPowerIngress.mountedWidth_fits p) (ZMod.val_lt x₁) tail
  change ddfOneCore.runToHalt i
      (ddfOneFlat old park mu (.skip false) [] (a++packet (canonicalBits w x₁.val)++tail)) =
      some (i,ddfOneFlat old park mu .suffix ((a++c++tail).reverse) []) at Local
  rw [←Start] at Local
  obtain ⟨mid,First,At,PrePark⟩ := ddfOneStaticFirst P s i _ Local
  have ReadAt (j : Fin 4) (v : Bool) : mid.2 (P.address (coldSubPort j v)) =
      ddfOneTape old park ⟨.done,⟨(a++c++tail).reverse,[]⟩,⟨[],[]⟩,⟨[],mu⟩,⟨[],[]⟩⟩ j v := by
    simpa only [residentTapeView,ddfOneFlatTape] using
      congrFun (congrArg Prod.snd At) (coldSubPort j v)
  have One : (1 : ZMod p).val=1 := by
    simpa only [Nat.cast_one] using (ZMod.val_natCast_of_lt hp)
  have Sub : PublicRemainderCancel.subValue p x₁.val 1=(x₁-1).val := by
    have H := (mac_origin FactorizationAlgebra.PublicRemainderCancel
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel.sub_val) x₁ 1
    simpa only [One] using H
  have Words : a++c++tail=PublicFactorInputCodec.paddedCoefficients zs := by
    simp only [a,c,tail,zs,w,ddfActualPadded,Sub,List.append_assoc]
  have Fence (v : Bool) : mid.2 (T.address (finTwoEquiv.symm v)) =
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients zs).reverse,[]⟩ v := by
    change mid.2 (P.address (coldSubPort 0 (finTwoEquiv (finTwoEquiv.symm v))))=_
    rw [Equiv.apply_symm_apply,←Words]
    exact ReadAt 0 v
  have Same (j : Fin 4) (v : Bool) (H : j≠0) :
      mid.2 (P.address (coldSubPort j v))=b (P.address (coldSubPort j v)) := by
    fin_cases j
    · exact (H rfl).elim
    · exact ReadAt 1 v
    · have R : mid.2 (P.address (coldSubPort 2 v))=
          macPackedTape (coldDiffWord ⟨[],mu⟩) v := ReadAt 2 v
      exact (R.trans (coldSubWordTape [] mu v)).trans (Prime v).symm
    · have R : mid.2 (P.address (coldSubPort 3 v))=
          macPackedTape ⟨old,[]⟩ v := ReadAt 3 v
      exact R.trans (FQ v).symm
  have Tag : mid.1=.suffix := congrArg Prod.fst At
  let admit : DdfOnePhase → Bool := fun | .suffix => true | _ => false
  have Gate : admit mid.1=true := by rw [Tag]
  obtain ⟨j,out,kept,Cap,Run,Shape,Value,Read,PostPark⟩ :=
    mountedDenseMACTrimCanonicalNonzero A T admit s mid i zs First Gate Fence
  have FirstLive : A.step s≠none := (A.runToHalt_spec _ _ _ _ First).2.2 0 I
  have TrimLive : (ddfRole4SubX P).step (.inl (.skip false),b)≠none := by
    have H : A.transition s.1 (fun j => (s.2 j).head) ≠ none := by
      intro E
      exact FirstLive (by simp only [FixedBitMultitape.step,E,Option.map_none])
    cases E : A.transition s.1 (fun j => (s.2 j).head) with
    | none => exact (H E).elim
    | some row =>
      rcases row with ⟨q,row⟩
      change ((macPaidTrim A T admit).transition (.inl s.1) (fun j => (s.2 j).head)).map _≠none
      simp only [macPaidTrim,E,Option.map_some]
      exact Option.some_ne_none _
  have Jpos : 0<j := by
    by_contra H
    have Z : j=0 := by omega
    obtain ⟨R,Halt,_⟩ := (ddfRole4SubX P).runToHalt_spec _ _ _ _ Run
    have R' : (.inl (.skip false),b)=out :=
      by simpa only [Z,FixedBitMultitape.run] using R
    exact TrimLive (R'.symm ▸ Halt)
  change j ≤ i+1+PublicRemainderDecision.tailCost w ((w+1)*zs.length) zs.length at Cap
  change i ≤ w+1+diffCost w+(PublicFactorInputCodec.paddedCoefficients xs).length at ICap
  have OuterRead (v : Bool) : out.2 (P.address (coldSubPort 0 v)) =
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v := by
    have R := Read v
    change out.2 (P.address (coldSubPort 0 (finTwoEquiv (finTwoEquiv.symm v))))=_ at R
    rwa [Equiv.apply_symm_apply] at R
  refine ⟨j,out,kept,Jpos,by omega,Run,Shape,Value,OuterRead,?_,?_⟩
  · intro j v H
    have V (z : Bool) : P.address (coldSubPort 0 z) ≠ P.address (coldSubPort j v) := by
      intro E
      have K := congrArg (fun i => (coldSubNumber i).1) (macAddressInj P E)
      exact H (by simpa only [coldSubPort,Equiv.apply_symm_apply] using K.symm)
    exact (PostPark _ (ddfTargetOff P _ V)).trans (Same j v H)
  · intro a H
    have V (v : Bool) : P.address (coldSubPort 0 v)≠a := by
      intro E
      have K := P.selected (coldSubPort 0 v)
      rw [E,H] at K
      cases K
    exact (PostPark a (ddfTargetOff P a V)).trans (PrePark a H)

/- The two local returns share the already implemented non-erasing
   two-track rewind. In particular 01 is a packed separator, not EOF. -/
abbrev MacDdfR0Rewind := Unit ⊕ PublicHigherDerivativeTrim.Phase

private def macDdfR0Rewind : FixedBitMultitape MacDdfR0Rewind 2 where
  controlFinite := by
    let : Finite PublicHigherDerivativeTrim.Phase := denseMACTail.controlFinite
    infer_instance
  transition q h :=
    match q with
    | .inl () => some (.inr .rewind, fun j => (h j, some .left))
    | .inr q => (denseMACTail.transition q h).map fun (r,row) => (.inr r,row)

private def macDdfR0Pair {N : Nat} (frame : ResidentTapeLanes 6 N) (i : Fin 3) :
    ResidentTapeLanes 2 N :=
  macStaticLanes (fun j => frame.address (seedPort i (finTwoEquiv j))) (by
    intro a b E
    apply finTwoEquiv.injective
    simpa only [seedPort,Equiv.apply_symm_apply] using
      congrArg (fun j : Fin 6 => (frameNumber j).2) (macAddressInj frame E))

private def macDdfR0Framed : FramingPhase → Bool
  | .outputBack => true
  | _ => false

private def macDdfR0Back {N : Nat} (frame : ResidentTapeLanes 6 N) (i : Fin 3) :=
  residentTapeMachine (macDdfR0Pair frame i) macDdfR0Rewind

private def macDdfR0Packed {N : Nat} (frame : ResidentTapeLanes 6 N) :=
  macPaidThen (residentTapeMachine frame denseMACFrame) (macDdfR0Back frame 2)
    macDdfR0Framed (.inl ())

abbrev MacDdfInitialResidualPhase := (FramingPhase ⊕ MacDdfR0Rewind) ⊕ MacDdfR0Rewind

/-- Frame the original raw monic word into the actual reserved residual
pair, then return that pair and the original source to their left
fences. Ruler and other old heads are unchanged at the gate. -/
def denseMACDdfInitialResidual {N : Nat} (frame : ResidentTapeLanes 6 N) :
    FixedBitMultitape MacDdfInitialResidualPhase N :=
  macPaidThen (macDdfR0Packed frame) (macDdfR0Back frame 0)
    (fun q => match q with | .inr (.inr .done) => true | _ => false) (.inl ())

def denseMACDdfInitialResidualReady : MacDdfInitialResidualPhase → Bool
  | .inr (.inr .done) => true
  | _ => false

private theorem macDdfR0BackRef (l r : List PackedCell) :
    execute macTailRef (l.length+1) ⟨.rewind,⟨l,r⟩⟩ =
      (⟨.done,⟨[],l.reverse++r⟩⟩,[]) := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons,execute.eq_2]
    simpa [macTailRef,PublicRemainderDecision.tailTick,PublicRemainderDecision.erased,
      PublicHigherDerivativeTrim.trimTick,List.reverse_cons,List.append_assoc] using ih (a::r)

private theorem macDdfR0BackRun (i : Nat) (s : macTailCfg) :
    macDdfR0Rewind.run i (.inr s.1,s.2) =
      let t := denseMACTail.run i s
      (.inr t.1,t.2) := by
  let tag : macTailCfg → FixedBitMultitape.Config MacDdfR0Rewind 2 :=
    fun s => (.inr s.1,s.2)
  change macDdfR0Rewind.run i (tag s)=tag (denseMACTail.run i s)
  have A (u : macTailCfg) :
      macDdfR0Rewind.advance (tag u)=tag (denseMACTail.advance u) := by
    cases u with
    | mk q b =>
      cases E : denseMACTail.transition q (fun j => (b j).head) <;>
        simp only [tag,macDdfR0Rewind,FixedBitMultitape.advance,FixedBitMultitape.step,
          E,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some]
  induction i generalizing s with
  | zero => rfl
  | succ i ih => rw [FixedBitMultitape.run,A,ih,FixedBitMultitape.run]

private theorem mountedMacDdfR0Rewind {N : Nat} (ports : ResidentTapeLanes 2 N)
    (b : Fin N → Tape Bool) (cs : List PackedCell)
    (On : ∀ v, b (ports.address (finTwoEquiv.symm v))=macPackedTape ⟨cs.reverse,[]⟩ v) :
    let M := residentTapeMachine ports macDdfR0Rewind
    ∃ (j : Nat) (u : FixedBitMultitape.Config MacDdfR0Rewind N), j≤cs.length+2 ∧
      M.runToHalt j (.inl (),b)=some (j,u) ∧ u.1=.inr .done ∧
      (∀ v, u.2 (ports.address (finTwoEquiv.symm v))=macPackedTape ⟨[],cs⟩ v) ∧
      ∀ a, ports.select a=none → u.2 a=b a := by
  intro M
  let bank := fun j : Fin 2 => macPackedTape ⟨cs.reverse,[]⟩ (finTwoEquiv j)
  let src : FixedBitMultitape.Config MacDdfR0Rewind 2 := (.inl (),bank)
  have Source : residentTapeView ports (.inl (),b)=src := by
    refine Prod.ext rfl (funext fun j => ?_)
    rw [←finTwoEquiv.symm_apply_apply j]
    change b (ports.address (finTwoEquiv.symm (finTwoEquiv j)))=
      macPackedTape ⟨cs.reverse,[]⟩ (finTwoEquiv (finTwoEquiv.symm (finTwoEquiv j)))
    rw [Equiv.apply_symm_apply,On]
  have Probe : macDdfR0Rewind.advance src=(.inr .rewind,(macTailImage ⟨.rewind,⟨cs.reverse,[]⟩⟩).2) := by
    simp only [src,macDdfR0Rewind,FixedBitMultitape.advance,FixedBitMultitape.step,
      Option.map_some,Option.getD_some]
    refine Prod.ext rfl (funext fun j => ?_)
    change ((bank j).write (bank j).head).move .left=(bank j).move .left
    rw [Tape.write_self]
  have Return : denseMACTail.run (cs.length+1) (macTailImage ⟨.rewind,⟨cs.reverse,[]⟩⟩)=
      macTailImage ⟨.done,⟨[],cs⟩⟩ := by
    have H := macTailRun ⟨.rewind,⟨cs.reverse,[]⟩⟩ True.intro (cs.reverse.length+1)
    rw [macDdfR0BackRef,List.reverse_reverse,List.append_nil,List.length_reverse] at H
    exact H
  let u := M.run (cs.length+2) (.inl (),b)
  have V : residentTapeView ports u=(.inr .done,(macTailImage ⟨.done,⟨[],cs⟩⟩).2) := by
    rw [show residentTapeView ports u=_ from (residentTapeRun ports macDdfR0Rewind (.inl (),b) (cs.length+2)).1,
      Source,show cs.length+2=(cs.length+1)+1 by omega,FixedBitMultitape.run,Probe]
    exact (macDdfR0BackRun (cs.length+1) (macTailImage ⟨.rewind,⟨cs.reverse,[]⟩⟩)).trans
      (congrArg (fun t : macTailCfg => ((.inr t.1 : MacDdfR0Rewind),t.2)) Return)
  have Stop : M.step u=none :=
    (mac_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentTapeStop)
      ports macDdfR0Rewind u (by rw [V]; rfl)
  obtain ⟨j,J,T⟩ := M.runToHalt_of_run (.inl (),b) (cs.length+2) Stop
  have E := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) M (.inl (),b) u (cs.length+2) j T
  refine ⟨j,u,J,E,congrArg Prod.fst V,?_,(residentTapeRun ports macDdfR0Rewind (.inl (),b) (cs.length+2)).2⟩
  intro v
  have K := congrFun (congrArg Prod.snd V) (finTwoEquiv.symm v)
  simpa only [residentTapeView,macTailImage,Equiv.apply_symm_apply,macTailTape,macTailOffset,
    Bool.false_eq_true,ite_false] using K

private theorem macDdfR0PairAt {N : Nat} (P : ResidentTapeLanes 6 N) (i : Fin 3) (v : Bool) :
    (macDdfR0Pair P i).address (finTwoEquiv.symm v)=P.address (seedPort i v) := by
  change P.address (seedPort i (finTwoEquiv (finTwoEquiv.symm v)))=_
  rw [Equiv.apply_symm_apply]

private theorem macDdfR0PairAway {N : Nat} (P : ResidentTapeLanes 6 N) (i : Fin 3) (a : Fin N)
    (A : ∀ v, P.address (seedPort i v)≠a) : (macDdfR0Pair P i).select a=none := by
  cases E : (macDdfR0Pair P i).select a with
  | none => rfl
  | some j => exact (A (finTwoEquiv j) ((macDdfR0Pair P i).exactSelect a j E)).elim

private theorem macDdfR0Raw (l r : List Bool) (v : Bool) :
    macPackedTape ⟨l.map PackedCell.data,r.map PackedCell.data⟩ v=seedPlace ⟨l,r⟩ v := by
  rw [mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedPlace_mk]
  simp only [macPackedTape,List.map_map,Function.comp_def,macPackedCode]

private theorem macDdfR0RoleNe {N : Nat} (P : ResidentTapeLanes 6 N) {i j : Fin 3}
    (H : i≠j) (v w : Bool) : P.address (seedPort i v)≠P.address (seedPort j w) := by
  intro E
  have K := congrArg (fun z : Fin 6 => (frameNumber z).1) (macAddressInj P E)
  exact H (by simpa only [seedPort,Equiv.apply_symm_apply] using K)

private theorem macDdfR0PairSkip {N : Nat} (P : ResidentTapeLanes 6 N) (i : Fin 3) (a : Fin N)
    (H : P.select a=none) : (macDdfR0Pair P i).select a=none := by
  apply macDdfR0PairAway
  intro v E
  have K := P.selected (seedPort i v)
  rw [E,H] at K
  cases K

/-- Produce the first packed residual from the same raw word the
fixed modulus controller already owns. The original source and ruler
are restored exactly. The only newly occupied physical lane pair is
frame role 2. Every other address is a literal frame. -/
theorem mountedDenseMACDdfInitialResidual {N : Nat} (P : ResidentTapeLanes 6 N)
    (b : Fin N → Tape Bool) (m : Nat) (ws : List (List Bool)) (r : List Bool)
    (W : r.length=m) (Pos : 0<m) (Each : ∀ bits ∈ ws, bits.length=m)
    (Source : ∀ v, b (P.address (seedPort 0 v))=seedPlace ⟨[],ws.flatten⟩ v)
    (Width : ∀ v, b (P.address (seedPort 1 v))=seedPlace ⟨[],r⟩ v)
    (Blank : ∀ v, b (P.address (seedPort 2 v))=Tape.mk₁ []) :
    let M := denseMACDdfInitialResidual P
    ∃ (j : Nat) (out : FixedBitMultitape.Config MacDdfInitialResidualPhase N),
      j≤(2*m+4)*ws.length+(framedWords ws).length+ws.flatten.length+7 ∧
      M.runToHalt j (.inl (.inl .start),b)=some (j,out) ∧ out.1=.inr (.inr .done) ∧
      (∀ v, out.2 (P.address (seedPort 2 v))=macPackedTape ⟨[],framedWords ws⟩ v) ∧
      ∀ a, (∀ v, P.address (seedPort 2 v)≠a) → out.2 a=b a := by
  intro M
  let A := residentTapeMachine P denseMACFrame
  let B := macDdfR0Back P 2
  let C := macDdfR0Back P 0
  let G := macDdfR0Packed P
  let n := (2*m+4)*ws.length+1
  let cut := A.run n (.start,b)
  have On : residentTapeView P (FramingPhase.start,b)=
      (FramingPhase.start,frameBank ⟨[],ws.flatten⟩ ⟨[],r⟩ false ⟨[],[]⟩) := by
    refine Prod.ext rfl (frameExt fun i v => ?_)
    change b (P.address (seedPort i v))=
      frameBank ⟨[],ws.flatten⟩ ⟨[],r⟩ false ⟨[],[]⟩ (seedPort i v)
    rw [frameBankAt]
    fin_cases i
    · exact Source v
    · exact Width v
    · exact Blank v
  obtain ⟨Tag,Read,Hold⟩ := mountedDenseMACFrameTail P b m ws r W Pos Each On
  change cut.1=.outputBack at Tag
  have Stop : A.step cut=none := by
    simp only [A,FixedBitMultitape.step,residentTapeMachine,Tag,denseMACFrame,Option.map_none]
  obtain ⟨i,I,J⟩ := macPaidThen_first A B macDdfR0Framed (.inl ()) (.start,b) cut n rfl Stop
    (by rw [Tag]; rfl)
  have A0 (v : Bool) : cut.2 (P.address (seedPort 0 v))=seedPlace ⟨ws.flatten.reverse,[]⟩ v := by
    have H := congrFun (congrArg Prod.snd Read) (seedPort 0 v)
    exact H.trans (by
      change frameBank ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false
        ⟨(framedWords ws).reverse,[]⟩ (seedPort 0 v)=_
      rw [frameBankAt]
      rfl)
  have A1 (v : Bool) : cut.2 (P.address (seedPort 1 v))=b (P.address (seedPort 1 v)) := by
    have H := congrFun (congrArg Prod.snd Read) (seedPort 1 v)
    have R : frameBank ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false
        ⟨(framedWords ws).reverse,[]⟩ (seedPort 1 v)=seedPlace ⟨[],r⟩ v := by
      rw [frameBankAt]
      rfl
    exact H.trans (R.trans (Width v).symm)
  have A2 (v : Bool) : cut.2 ((macDdfR0Pair P 2).address (finTwoEquiv.symm v))=
      macPackedTape ⟨(framedWords ws).reverse,[]⟩ v := by
    rw [macDdfR0PairAt]
    have H := congrFun (congrArg Prod.snd Read) (seedPort 2 v)
    exact H.trans (by
      change frameBank ⟨ws.flatten.reverse,[]⟩ ⟨[],r⟩ false
        ⟨(framedWords ws).reverse,[]⟩ (seedPort 2 v)=_
      rw [frameBankAt]
      rfl)
  obtain ⟨h,u,H,BRun,BTag,PB,HB⟩ := mountedMacDdfR0Rewind (macDdfR0Pair P 2) cut.2
    (framedWords ws) A2
  obtain ⟨g,Gle,GRun⟩ := macPaidThen_finish A B macDdfR0Framed (.inl ())
    (.start,b) cut.2 u i h J BRun
  let stop := ((.inr u.1 : FramingPhase ⊕ MacDdfR0Rewind),u.2)
  change G.runToHalt g (.inl .start,b)=some (g,stop) at GRun
  obtain ⟨GEnd,GStop,_⟩ := G.runToHalt_spec _ _ _ _ GRun
  obtain ⟨d,D,Enter⟩ := macPaidThen_first G C
    (fun q => match q with | .inr (.inr .done) => true | _ => false)
    (.inl ()) (.inl .start,b) stop g GEnd GStop (by simp only [stop,BTag])
  let raw := ws.flatten.map PackedCell.data
  have AC (v : Bool) : u.2 ((macDdfR0Pair P 0).address (finTwoEquiv.symm v))=
      macPackedTape ⟨raw.reverse,[]⟩ v := by
    rw [macDdfR0PairAt]
    have S := HB _ (macDdfR0PairAway P 2 _ (fun w => macDdfR0RoleNe P (by decide : (2 : Fin 3)≠0) w v))
    rw [show raw.reverse=ws.flatten.reverse.map PackedCell.data by simp only [raw,List.map_reverse]]
    exact S.trans ((A0 v).trans (macDdfR0Raw _ [] v).symm)
  obtain ⟨l,z,L,CRun,CTag,PC,HC⟩ := mountedMacDdfR0Rewind (macDdfR0Pair P 0) u.2 raw AC
  obtain ⟨j,Jle,Final⟩ := macPaidThen_finish G C
    (fun q => match q with | .inr (.inr .done) => true | _ => false)
    (.inl ()) (.inl .start,b) u.2 z d l Enter CRun
  refine ⟨j,(.inr z.1,z.2),?_,Final,congrArg Sum.inr CTag,?_,?_⟩
  · have R : raw.length=ws.flatten.length := List.length_map _
    dsimp only [n] at I
    omega
  · intro v
    have S := HC _ (macDdfR0PairAway P 0 _ (fun w => macDdfR0RoleNe P (by decide : (0 : Fin 3)≠2) w v))
    exact S.trans (by simpa only [macDdfR0PairAt] using PB v)
  · intro a NotR
    cases E : P.select a with
    | none =>
      exact (HC a (macDdfR0PairSkip P 0 a E)).trans
        ((HB a (macDdfR0PairSkip P 2 a E)).trans (Hold a E))
    | some j =>
      have Addr := P.exactSelect a j E
      have K : P.address (seedPort (frameNumber j).1 (frameNumber j).2)=a := by
        change P.address (frameNumber.symm (frameNumber j))=a
        rw [frameNumber.symm_apply_apply]
        exact Addr
      rcases T : frameNumber j with ⟨i,v⟩
      have L : P.address (seedPort i v)=a := by simpa only [T] using K
      clear Addr K
      subst a
      fin_cases i
      · have R := PC v
        rw [macDdfR0PairAt] at R
        exact (R.trans (macDdfR0Raw [] ws.flatten v)).trans (Source v).symm
      · exact (HC _ (macDdfR0PairAway P 0 _ (fun w => macDdfR0RoleNe P (by decide : (0 : Fin 3)≠1) w v))).trans
          ((HB _ (macDdfR0PairAway P 2 _ (fun w => macDdfR0RoleNe P (by decide : (2 : Fin 3)≠1) w v))).trans (A1 v))
      · exact (NotR v rfl).elim

/-- Bind a completed retained-residual mount to its actual next machine
on the same bank. The admission is a single paid stationary row. -/
theorem mountedDenseMACDdfInitialResidual_continue {N : Nat} {Q : Type}
    (P : ResidentTapeLanes 6 N) (D : FixedBitMultitape Q N) (start : Q)
    (b : Fin N → Tape Bool) (j l : Nat)
    (z : FixedBitMultitape.Config MacDdfInitialResidualPhase N)
    (out : FixedBitMultitape.Config Q N)
    (Mounted : (denseMACDdfInitialResidual P).runToHalt j (.inl (.inl .start),b)=some (j,z))
    (Ready : z.1=.inr (.inr .done))
    (Next : D.runToHalt l (start,z.2)=some (l,out)) :
    ∃ t≤j+1+l, (macPaidThen (denseMACDdfInitialResidual P) D
      denseMACDdfInitialResidualReady start).runToHalt t (.inl (.inl (.inl .start)),b)=
        some (t,(.inr out.1,out.2)) := by
  let A := denseMACDdfInitialResidual P
  obtain ⟨Prefix,Stop,_⟩ := A.runToHalt_spec _ _ _ _ Mounted
  obtain ⟨g,G,Enter⟩ := macPaidThen_first A D denseMACDdfInitialResidualReady start
    (.inl (.inl .start),b) z j Prefix Stop (by rw [Ready]; rfl)
  obtain ⟨t,T,Run⟩ := macPaidThen_finish A D denseMACDdfInitialResidualReady start
    (.inl (.inl .start),b) z.2 out g l Enter Next
  exact ⟨t,by omega,Run⟩

private def macBRCutRole (k : Nat) (i : Fin 4) : Option (ResidentDenseLane k) :=
  ![some (.inr (residentDrainLoanIndex k)),none,some (.inl 7),some (.inl 10)] i

private theorem macBRCutRole_injective (k : Nat) : Function.Injective (macBRCutRole k) := by
  intro i j H
  let code : Option (ResidentDenseLane k) → Nat
    | none => 21
    | some (.inl r) => r.val
    | some (.inr _) => 22
  have C (r : Fin 4) : code (macBRCutRole k r)=(![22,21,7,10] : Fin 4 → Nat) r := by
    fin_cases r <;> rfl
  exact (by decide : Function.Injective (![22,21,7,10] : Fin 4 → Nat))
    (by simpa only [C] using congrArg code H)

private def macBRCutAddr {k N : Nat} (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (divisor : Bool ↪ Fin N) (i : Fin 4) (v : Bool) : Fin N :=
  match macBRCutRole k i with
  | none => divisor v
  | some d => ambient.address ((residentDenseNumber k).symm (.inl (d,v)))

/-- The selected product loan, original trimmed divisor pair, and the
same arithmetic return's modulus and blank correction scratch. -/
def denseMACBRCutPorts {k N : Nat} (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (divisor : Bool ↪ Fin N) (off : ∀ v, ambient.select (divisor v)=none) :
    ResidentTapeLanes 8 N :=
  macStaticLanes (fun j => macBRCutAddr ambient divisor (coldSubNumber j).1 (coldSubNumber j).2) (by
    intro i j E
    change macBRCutAddr ambient divisor (coldSubNumber i).1 (coldSubNumber i).2=
      macBRCutAddr ambient divisor (coldSubNumber j).1 (coldSubNumber j).2 at E
    apply coldSubNumber.injective
    rcases I : coldSubNumber i with ⟨a,u⟩
    rcases J : coldSubNumber j with ⟨b,v⟩
    rw [I,J] at E
    cases X : macBRCutRole k a with
    | none =>
      cases Y : macBRCutRole k b with
      | none =>
        simp only [macBRCutAddr,X,Y] at E
        exact Prod.ext (macBRCutRole_injective k (X.trans Y.symm)) (divisor.injective E)
      | some y =>
        simp only [macBRCutAddr,X,Y] at E
        have C := congrArg ambient.select E
        rw [off,ambient.selected] at C
        cases C
    | some x =>
      cases Y : macBRCutRole k b with
      | none =>
        simp only [macBRCutAddr,X,Y] at E
        have C := congrArg ambient.select E
        rw [ambient.selected,off] at C
        cases C
      | some y =>
        simp only [macBRCutAddr,X,Y] at E
        have C := Sum.inl.inj ((residentDenseNumber k).symm.injective (macAddressInj ambient E))
        have D : x = y := congrArg (fun z : ResidentDenseLane k × Bool => z.1) C
        have UV : u = v := congrArg (fun z : ResidentDenseLane k × Bool => z.2) C
        have AB : a = b := macBRCutRole_injective k (by rw [X,Y,D])
        exact Prod.ext AB UV)

private theorem macBRCutPortAt {k N : Nat} (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (divisor : Bool ↪ Fin N) (off : ∀ v, ambient.select (divisor v)=none) (i : Fin 4) (v : Bool) :
    (denseMACBRCutPorts ambient divisor off).address (coldSubPort i v)=macBRCutAddr ambient divisor i v := by
  change macBRCutAddr ambient divisor (coldSubNumber (coldSubNumber.symm (i,v))).1
    (coldSubNumber (coldSubNumber.symm (i,v))).2=_
  rw [Equiv.apply_symm_apply]

/-- No coordinate outside both the local arithmetic board and the test
pair is selected by the first cut. -/
theorem denseMACBRCutPorts_away {k N : Nat} (ambient : ResidentTapeLanes (residentDenseTapeCount k) N)
    (divisor : Bool ↪ Fin N) (off : ∀ v, ambient.select (divisor v)=none) (a : Fin N)
    (A : ambient.select a=none) (G : ∀ v, a≠divisor v) :
    (denseMACBRCutPorts ambient divisor off).select a=none := by
  cases E : (denseMACBRCutPorts ambient divisor off).select a with
  | none => rfl
  | some i =>
    have H := (denseMACBRCutPorts ambient divisor off).exactSelect a i E
    let r := coldSubNumber i
    have I : coldSubPort r.1 r.2=i := coldSubNumber.symm_apply_apply i
    rw [←I,macBRCutPortAt] at H
    cases C : macBRCutRole k r.1 with
    | none =>
      exact (G r.2 (by simpa only [macBRCutAddr,C] using H.symm)).elim
    | some j =>
      have P : ambient.address ((residentDenseNumber k).symm (.inl (j,r.2)))=a := by
        simpa only [macBRCutAddr,C] using H
      rw [←P,ambient.selected] at A
      cases A

private def macBRCutAlignRole (side : Bool) : Fin 4 := if side then 1 else 0

private def macBRCutAlignPorts {N : Nat} (ports : ResidentTapeLanes 8 N) : ResidentTapeLanes 4 N :=
  macStaticLanes (fun j => ports.address
    (coldSubPort (macBRCutAlignRole (macCompareLane j).1) (macCompareLane j).2)) (by
      intro i j E
      change ports.address (coldSubPort (macBRCutAlignRole (macCompareLane i).1) (macCompareLane i).2)=
        ports.address (coldSubPort (macBRCutAlignRole (macCompareLane j).1) (macCompareLane j).2) at E
      apply macCompareLane.injective
      rcases I : macCompareLane i with ⟨s,u⟩
      rcases J : macCompareLane j with ⟨t,v⟩
      rw [I,J] at E
      have A := coldSubNumber.symm.injective (macAddressInj ports E)
      have B : macBRCutAlignRole s=macBRCutAlignRole t := congrArg Prod.fst A
      have UV : u = v := congrArg (fun z : Fin 4 × Bool => z.2) A
      exact Prod.ext ((by decide : Function.Injective macBRCutAlignRole) B) UV)

private theorem macBRCutAlignAt {N : Nat} (ports : ResidentTapeLanes 8 N) (side v : Bool) :
    (macBRCutAlignPorts ports).address (macComparePort side v)=
      ports.address (coldSubPort (macBRCutAlignRole side) v) := by
  change ports.address (coldSubPort
    (macBRCutAlignRole (macCompareLane (macCompareLane.symm (side,v))).1)
    (macCompareLane (macCompareLane.symm (side,v))).2)=_
  rw [Equiv.apply_symm_apply]

private theorem macBRCutAlignFrame {N : Nat} (ports : ResidentTapeLanes 8 N) (j : Fin N)
    (H : ports.select j=none) : (macBRCutAlignPorts ports).select j=none := by
  cases E : (macBRCutAlignPorts ports).select j with
  | none => rfl
  | some i =>
    have Q := (macBRCutAlignPorts ports).exactSelect j i E
    rw [←macCompareLane.symm_apply_apply i] at Q
    change (macBRCutAlignPorts ports).address
      (macComparePort (macCompareLane i).1 (macCompareLane i).2)=j at Q
    rw [macBRCutAlignAt] at Q
    rw [←Q,ports.selected] at H
    cases H

private theorem macBRCutAlignRuler {N : Nat} (ports : ResidentTapeLanes 8 N)
    (i : Fin 4) (I : i=2 ∨ i=3) (v : Bool) :
    (macBRCutAlignPorts ports).select (ports.address (coldSubPort i v))=none := by
  cases E : (macBRCutAlignPorts ports).select (ports.address (coldSubPort i v)) with
  | none => rfl
  | some j =>
    have Q := (macBRCutAlignPorts ports).exactSelect _ _ E
    rw [←macCompareLane.symm_apply_apply j] at Q
    change (macBRCutAlignPorts ports).address
      (macComparePort (macCompareLane j).1 (macCompareLane j).2)=ports.address (coldSubPort i v) at Q
    rw [macBRCutAlignAt] at Q
    have H : macBRCutAlignRole (macCompareLane j).1=i :=
      congrArg Prod.fst (coldSubNumber.symm.injective (macAddressInj ports Q))
    generalize (macCompareLane j).1=s at H
    rcases I with rfl | rfl <;> cases s
    · exact False.elim ((by decide : (0 : Fin 4)≠2) H)
    · exact False.elim ((by decide : (1 : Fin 4)≠2) H)
    · exact False.elim ((by decide : (0 : Fin 4)≠3) H)
    · exact False.elim ((by decide : (1 : Fin 4)≠3) H)

private def macBRAligned : MACAlignMode → Bool
  | .ready => true
  | _ => false

private def macBRSubReady : MACAlignMode ⊕ ColdPackedSubPhase → Bool
  | .inr .ready => true
  | _ => false

private def denseMACBRAlignedSub {N : Nat} (ports : ResidentTapeLanes 8 N) :=
  macPaidThen (residentTapeMachine (macBRCutAlignPorts ports) denseMACAlign)
    (residentTapeMachine ports coldPackedSubtract) macBRAligned .choose

/-- Cancel the aligned suffix in place, then trim that same writable pair.
No serializer, numerator unframe, or product is run here. -/
def denseMACBRFirstCutCore {N : Nat} (ports : ResidentTapeLanes 8 N) :=
  macPaidTrim (denseMACBRAlignedSub ports) (coldSubTargetPorts ports) macBRSubReady

private theorem macBRAlignFromRight {N : Nat} (ports : ResidentTapeLanes 4 N)
    (bank : Fin N → Tape Bool) (low high gs : List PackedCell) (L : high.length=gs.length)
    (On : ∀ side v, bank (ports.address (macComparePort side v))=
      macPackedTape (if side then ⟨[],gs⟩ else ⟨(low++high).reverse,[]⟩) v) :
    let A := residentTapeMachine ports denseMACAlign
    let x := A.run (2*(gs.length+1)) (.seekDivisor,bank)
    x.1=.ready ∧ A.step x=none ∧
      (∀ side v, x.2 (ports.address (macComparePort side v))=
        macPackedTape (if side then ⟨[],gs⟩ else ⟨low.reverse,high⟩) v) ∧
      ∀ a, ports.select a=none → x.2 a=bank a := by
  intro A x
  let s : MACAlign := ⟨.seekDivisor,⟨(low++high).reverse,[]⟩,⟨[],gs⟩⟩
  let t : MACAlign := ⟨.retreat,⟨(low++high).reverse,[]⟩,⟨gs.reverse,[]⟩⟩
  let z : MACAlign := ⟨.ready,⟨low.reverse,high⟩,⟨[],gs⟩⟩
  have B :
      execute PublicRemainderCancel.alignTick (gs.length+1) s=(t,[]) := by
    simpa only [s,t,List.append_nil] using
      (mac_origin FactorizationAlgebra.PublicRemainderCancel
        PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel.scanDivisor)
        [] gs (⟨(low++high).reverse,[]⟩ : PackedHead)
  have C :
      execute PublicRemainderCancel.alignTick (gs.length+1) t=(z,[]) := by
    simpa only [t,z,List.length_reverse,List.reverse_reverse,List.append_nil,List.reverse_append] using
      (mac_origin FactorizationAlgebra.PublicRemainderCancel
        PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel.retreat)
        high.reverse gs.reverse low.reverse [] [] (by simpa only [List.length_reverse] using L)
  have Init : residentTapeView ports (.seekDivisor,bank)=macAlignImage s := by
    refine Prod.ext rfl (funext fun j => ?_)
    have H := On (macCompareLane j).1 (macCompareLane j).2
    change bank (ports.address (macCompareLane.symm (macCompareLane j)))=_ at H
    rw [Equiv.symm_apply_apply] at H
    cases K : (macCompareLane j).1 <;> simpa only [s,macAlignImage,macCompareImage,
      residentTapeView,macCompareTape,macAlignOffset,K,Bool.false_eq_true,ite_true,ite_false] using H
  have Run : denseMACAlign.run (2*(gs.length+1)) (macAlignImage s)=macAlignImage z := by
    have E₁ : denseMACAlign.run (gs.length+1) (macAlignImage s)=macAlignImage t := by
      rw [macAlignExecute,B]
    have E₂ : denseMACAlign.run (gs.length+1) (macAlignImage t)=macAlignImage z := by
      rw [macAlignExecute,C]
    rw [two_mul,FixedBitMultitape.run_add,E₁,E₂]
  have View : residentTapeView ports x=macAlignImage z :=
    ((residentTapeRun ports denseMACAlign (.seekDivisor,bank) _).1.trans
      ((congrArg (denseMACAlign.run _) Init).trans Run))
  have Tag : x.1=.ready := congrArg Prod.fst View
  refine ⟨Tag,?_,?_,(residentTapeRun ports denseMACAlign (.seekDivisor,bank) _).2⟩
  · rw [show x=(.ready,x.2) from Prod.ext Tag rfl]
    rfl
  · intro side v
    have H := congrFun (congrArg Prod.snd View) (macComparePort side v)
    cases side <;> simpa only [macAlignImage,macAlignOffset,macComparePort,macCompareImage,
      macCompareTape,residentTapeView,z,Equiv.apply_symm_apply,Bool.false_eq_true,ite_true,ite_false] using H

private theorem macBRCutTrimOff {N : Nat} (ports : ResidentTapeLanes 8 N)
    (a : Fin N) (A : ∀ v, a≠ports.address (coldSubPort 0 v)) :
    (coldSubTargetPorts ports).select a=none := by
  cases E : (coldSubTargetPorts ports).select a with
  | none => rfl
  | some i =>
    have H := (coldSubTargetPorts ports).exactSelect a i E
    exact (A (finTwoEquiv i) H.symm).elim

/-- Literal retained modulus and cleared correction scratch on the first-cut board. -/
def DenseMACBRCutLoans {N : Nat} (p : Nat) (ports : ResidentTapeLanes 8 N)
    (bank : Fin N → Tape Bool) : Prop :=
  (∀ v, bank (ports.address (coldSubPort 2 v))=
    prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v) ∧
  ∀ v, bank (ports.address (coldSubPort 3 v))=Tape.mk₁ []

private theorem macBRCutRoleNe {N : Nat} (ports : ResidentTapeLanes 8 N)
    {i j : Fin 4} (H : i≠j) (v u : Bool) :
    ports.address (coldSubPort i v)≠ports.address (coldSubPort j u) := by
  intro E
  exact H (congrArg Prod.fst (coldSubNumber.symm.injective (macAddressInj ports E)))

private def macBRCutLeadRole (smaller side : Bool) : Fin 4 :=
  if side then 3 else if smaller then 0 else 1

private def macBRCutLeadPorts {N : Nat} (ports : ResidentTapeLanes 8 N)
    (smaller : Bool) : ResidentTapeLanes 4 N :=
  macStaticLanes (fun j => ports.address
    (coldSubPort (macBRCutLeadRole smaller (macCompareLane j).1) (macCompareLane j).2)) (by
      intro i j E
      apply macCompareLane.injective
      rcases I : macCompareLane i with ⟨s,v⟩
      rcases J : macCompareLane j with ⟨t,u⟩
      change ports.address (coldSubPort (macBRCutLeadRole smaller (macCompareLane i).1)
        (macCompareLane i).2)=ports.address (coldSubPort (macBRCutLeadRole smaller (macCompareLane j).1)
        (macCompareLane j).2) at E
      rw [I,J] at E
      have A := coldSubNumber.symm.injective (macAddressInj ports E)
      have V : Function.Injective (macBRCutLeadRole smaller) := by
        cases smaller <;> decide
      have hVU : v = u := congrArg (fun z : Fin 4 × Bool => z.2) A
      exact Prod.ext (V (congrArg Prod.fst A)) hVU)

private theorem macBRCutLeadAt {N : Nat} (ports : ResidentTapeLanes 8 N)
    (smaller side v : Bool) :
    (macBRCutLeadPorts ports smaller).address (macComparePort side v)=
      ports.address (coldSubPort (macBRCutLeadRole smaller side) v) := by
  change ports.address (coldSubPort
    (macBRCutLeadRole smaller (macCompareLane (macCompareLane.symm (side,v))).1)
    (macCompareLane (macCompareLane.symm (side,v))).2)=_
  rw [Equiv.apply_symm_apply]

private theorem macBRCutLead_onlyScratch {N : Nat} (ports : ResidentTapeLanes 8 N)
    (smaller : Bool) (out bank : Fin N → Tape Bool)
    (Restore : ∀ v, out ((macBRCutLeadPorts ports smaller).address (macComparePort false v))=
      bank ((macBRCutLeadPorts ports smaller).address (macComparePort false v)))
    (Frame : ∀ j, (macBRCutLeadPorts ports smaller).select j=none → out j=bank j)
    (j : Fin N) (Away : ∀ v, j≠ports.address (coldSubPort 3 v)) : out j=bank j := by
  let L := macBRCutLeadPorts ports smaller
  cases E : L.select j with
  | none => exact Frame j E
  | some i =>
    have At := L.exactSelect j i E
    change (macBRCutLeadPorts ports smaller).address i=j at At
    have I : macComparePort (macCompareLane i).1 (macCompareLane i).2=i :=
      macCompareLane.symm_apply_apply i
    rw [←I] at At
    cases K : (macCompareLane i).1 with
    | false =>
      rw [K] at At
      rw [←At]
      exact Restore _
    | true =>
      rw [K,macBRCutLeadAt] at At
      exact (Away _ (show j=ports.address (coldSubPort 3 (macCompareLane i).2) from At.symm)).elim

private theorem macBRAlignFromSplit {N : Nat} (ports : ResidentTapeLanes 4 N)
    (bank : Fin N → Tape Bool) (ap ar bp br low high gs : List PackedCell)
    (TA : ar.reverse++ap=high.reverse++low.reverse) (TB : br.reverse++bp=gs.reverse)
    (L : high.length=gs.length)
    (On : ∀ side v, bank (ports.address (macComparePort side v))=
      macPackedTape (if side then ⟨bp,br⟩ else ⟨ap,ar⟩) v) :
    let A := residentTapeMachine ports denseMACAlign
    let x := A.run ((ar.length+1)+(br.length+1)+(gs.length+1)) (.seekTarget,bank)
    x.1=.ready ∧ A.step x=none ∧
      (∀ side v, x.2 (ports.address (macComparePort side v))=
        macPackedTape (if side then ⟨[],gs⟩ else ⟨low.reverse,high⟩) v) ∧
      ∀ a, ports.select a=none → x.2 a=bank a := by
  intro A x
  let s : MACAlign := ⟨.seekTarget,⟨ap,ar⟩,⟨bp,br⟩⟩
  let t : MACAlign := ⟨.seekDivisor,⟨high.reverse++low.reverse,[]⟩,⟨bp,br⟩⟩
  let u : MACAlign := ⟨.retreat,⟨high.reverse++low.reverse,[]⟩,⟨gs.reverse,[]⟩⟩
  let z : MACAlign := ⟨.ready,⟨low.reverse,high⟩,⟨[],gs⟩⟩
  have E₁ : execute PublicRemainderCancel.alignTick (ar.length+1) s=(t,[]) := by
    simpa only [s,t,TA] using
      (mac_origin FactorizationAlgebra.PublicRemainderCancel
        PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel.scanTarget)
        ap ar (⟨bp,br⟩ : PackedHead)
  have E₂ : execute PublicRemainderCancel.alignTick (br.length+1) t=(u,[]) := by
    simpa only [t,u,TB] using
      (mac_origin FactorizationAlgebra.PublicRemainderCancel
        PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel.scanDivisor)
        bp br (⟨high.reverse++low.reverse,[]⟩ : PackedHead)
  have E₃ : execute PublicRemainderCancel.alignTick (gs.length+1) u=(z,[]) := by
    simpa only [u,z,List.length_reverse,List.reverse_reverse,List.append_nil] using
      (mac_origin FactorizationAlgebra.PublicRemainderCancel
        PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel.retreat)
        high.reverse gs.reverse low.reverse [] [] (by simpa only [List.length_reverse] using L)
  have Init : residentTapeView ports (.seekTarget,bank)=macAlignImage s := by
    refine Prod.ext rfl (funext fun j => ?_)
    have H := On (macCompareLane j).1 (macCompareLane j).2
    change bank (ports.address (macCompareLane.symm (macCompareLane j)))=_ at H
    rw [Equiv.symm_apply_apply] at H
    cases K : (macCompareLane j).1 <;> simpa only [s,macAlignImage,macCompareImage,
      residentTapeView,macCompareTape,macAlignOffset,K,Bool.false_eq_true,ite_true,ite_false] using H
  have A₁ : denseMACAlign.run (ar.length+1) (macAlignImage s)=macAlignImage t := by
    rw [macAlignExecute,E₁]
  have A₂ : denseMACAlign.run (br.length+1) (macAlignImage t)=macAlignImage u := by
    rw [macAlignExecute,E₂]
  have A₃ : denseMACAlign.run (gs.length+1) (macAlignImage u)=macAlignImage z := by
    rw [macAlignExecute,E₃]
  have Run : denseMACAlign.run ((ar.length+1)+(br.length+1)+(gs.length+1)) (macAlignImage s)=
      macAlignImage z := by
    rw [show (ar.length+1)+(br.length+1)+(gs.length+1)=
      (ar.length+1)+((br.length+1)+(gs.length+1)) from Nat.add_assoc _ _ _]
    rw [FixedBitMultitape.run_add,A₁,FixedBitMultitape.run_add,A₂,A₃]
  have View : residentTapeView ports x=macAlignImage z :=
    ((residentTapeRun ports denseMACAlign (.seekTarget,bank) _).1.trans
      ((congrArg (denseMACAlign.run _) Init).trans Run))
  have Tag : x.1=.ready := congrArg Prod.fst View
  refine ⟨Tag,?_,?_,(residentTapeRun ports denseMACAlign (.seekTarget,bank) _).2⟩
  · rw [show x=(.ready,x.2) from Prod.ext Tag rfl]
    rfl
  · intro side v
    have H := congrFun (congrArg Prod.snd View) (macComparePort side v)
    cases side <;> simpa only [macAlignImage,macAlignOffset,macComparePort,macCompareImage,
      macCompareTape,residentTapeView,z,Equiv.apply_symm_apply,Bool.false_eq_true,ite_true,ite_false] using H

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
private theorem mountedDenseMACBRFirstCutCoreOfAlign {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 8 N) (bank : Fin N → Tape Bool) (low high gs : List (ZMod p))
    (L : high.length=gs.length)
    (start : MACAlignMode) (a : Nat)
    (Align :
      let la := macBRCutAlignPorts ports
      let A := residentTapeMachine la denseMACAlign
      let mid := A.run a (start,bank)
      mid.1=.ready ∧ A.step mid=none ∧
        (∀ side v, mid.2 (la.address (macComparePort side v))=
          macPackedTape (if side then ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ else
            ⟨(PublicFactorInputCodec.paddedCoefficients low).reverse,
              PublicFactorInputCodec.paddedCoefficients high⟩) v) ∧
        ∀ j, la.select j=none → mid.2 j=bank j)
    (P : ∀ v, bank (ports.address (coldSubPort 2 v))=
      prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (H : ∀ v, bank (ports.address (coldSubPort 3 v))=Tape.mk₁ []) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        ((MACAlignMode ⊕ ColdPackedSubPhase) ⊕ PublicHigherDerivativeTrim.Phase) N)
        (kept : List (ZMod p)),
      j ≤ a+
        gs.length*(1+(diffCost w+1))+3+
        PublicRemainderDecision.tailCost w ((w+1)*(low++high).length) (low++high).length ∧
      (denseMACBRFirstCutCore ports).runToHalt j (.inl (.inl start),bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨ (PublicFactorInputCodec.CanonicalDense kept ∧
        PublicFactorOutputCodec.ofDense kept≠0 ∧ out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense (low++high.zipWith (· - ·) gs) ∧
      (∀ v, out.2 (ports.address (coldSubPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (ports.address (coldSubPort 1 v))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v) ∧
      (∀ a, ports.select a=none → out.2 a=bank a) ∧ DenseMACBRCutLoans p ports out.2 ∧
      (out.1=.inr .done → DenseMACPositiveTrimVisit Sum.inr
        (denseMACBRFirstCutCore ports) (.inl (.inl start),bank) kept.length) ∧
      ∃ (t : Nat) (dst : FixedBitMultitape.Config (MACAlignMode ⊕ ColdPackedSubPhase) N),
        (denseMACBRAlignedSub ports).runToHalt t (.inl start,bank)=some (t,dst) ∧ dst.1=.inr .ready ∧
        ∀ v, dst.2 ((coldSubTargetPorts ports).address (finTwoEquiv.symm v))=
          macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients (low++high.zipWith (· - ·) gs)).reverse,[]⟩ v := by
  intro w
  let C := @PublicFactorInputCodec.paddedCoefficients p
  let u := low++high.zipWith (· - ·) gs
  let la := macBRCutAlignPorts ports
  let A := residentTapeMachine la denseMACAlign
  let B := residentTapeMachine ports coldPackedSubtract
  let AB := denseMACBRAlignedSub ports
  let s : FixedBitMultitape.Config MACAlignMode N := (start,bank)
  let mid := A.run a s
  have CE (a b : List (ZMod p)) : C (a++b)=C a++C b := by
    simp only [C,PublicFactorInputCodec.paddedCoefficients,framedWords,List.map_append,List.flatMap_append]
  obtain ⟨AT,AH,Placed,AFrame⟩ := Align
  have Alive : macBRAligned mid.1=true := by rw [AT]; rfl
  obtain ⟨i,I,Enter⟩ := macPaidThen_first A B macBRAligned .choose s mid a rfl AH Alive
  let r : WordHead := ⟨[],canonicalBits w p⟩
  let h : WordHead := ⟨[],[]⟩
  let b : FixedBitMultitape.Config ColdPackedSubPhase N := (.choose,mid.2)
  have Init : residentTapeView ports b=coldSubView .choose false ⟨(C low).reverse,C high⟩ ⟨[],C gs⟩ r h := by
    refine Prod.ext rfl (funext fun j => ?_)
    rw [←coldSubNumber.symm_apply_apply j]
    change mid.2 (ports.address (coldSubPort (coldSubNumber j).1 (coldSubNumber j).2))=
      (coldSubView .choose false ⟨(C low).reverse,C high⟩ ⟨[],C gs⟩ r h).2
        (coldSubPort (coldSubNumber j).1 (coldSubNumber j).2)
    rw [coldSubViewAt]
    generalize (coldSubNumber j).1=d
    generalize (coldSubNumber j).2=v
    fin_cases d
    · have E := Placed false v
      change mid.2 ((macBRCutAlignPorts ports).address (macComparePort false v))=_ at E
      rw [macBRCutAlignAt] at E
      exact E
    · have E := Placed true v
      change mid.2 ((macBRCutAlignPorts ports).address (macComparePort true v))=_ at E
      rw [macBRCutAlignAt] at E
      exact E
    · change mid.2 (ports.address (coldSubPort 2 v))=macPackedTape (coldDiffWord r) v
      rw [show macPackedTape (coldDiffWord r) v=prepackedWordTape [] (canonicalBits w p) v from
        coldSubWordTape _ _ _]
      exact (AFrame _ (macBRCutAlignRuler ports 2 (.inl rfl) v)).trans (P v)
    · change mid.2 (ports.address (coldSubPort 3 v))=macPackedTape (coldDiffWord h) v
      exact (AFrame _ (macBRCutAlignRuler ports 3 (.inr rfl) v)).trans (H v)
  have Padded (l : List (ZMod p)) : packets w (l.map ZMod.val)=C l :=
    (mac_origin FactorizationAlgebra.PublicRemainderCancel
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel.paddedPackets) l
  have D : packets w (zipSub p (high.map ZMod.val) (gs.map ZMod.val))=C (high.zipWith (· - ·) gs) := by
    rw [(mac_origin FactorizationAlgebra.PublicRemainderCancel
      PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderCancel.mapped_diff) high gs]
    exact Padded (high.zipWith (· - ·) gs)
  have V (l : List (ZMod p)) : ∀ n ∈ l.map ZMod.val, n<p := by
    intro n E
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp E
    exact ZMod.val_lt c
  obtain ⟨q,Q,Sub⟩ := coldSubStream w p (high.map ZMod.val) (gs.map ZMod.val)
    (by simpa only [List.length_map] using L) (Fact.out : p.Prime).pos
    (PublicNonmonicPowerIngress.mountedWidth_fits p) (V high) (V gs) (C low).reverse [] [] []
  have Pure : coldSubLive q
      (coldSubView .choose false ⟨(C low).reverse,C high⟩ ⟨[],C gs⟩ r h)
      (coldSubView .choose false ⟨(C u).reverse,[]⟩ ⟨(C gs).reverse,[]⟩ r h) := by
    have H' := Sub
    simp only [Padded,D,List.append_nil] at H'
    simpa only [u,CE,List.reverse_append,r,h] using H'
  have Body := coldSubLive_join Pure (coldSubReady (C u).reverse (C gs).reverse r h)
  let dst := B.run (q+1) b
  have View : residentTapeView ports dst=
      coldSubView .ready false ⟨(C u).reverse,[]⟩ ⟨(C gs).reverse,[]⟩ r h :=
    (residentTapeRun ports coldPackedSubtract b (q+1)).1.trans
      ((congrArg (coldPackedSubtract.run (q+1)) Init).trans Body.1)
  have Ready : dst.1=.ready := congrArg Prod.fst View
  have Whole : AB.run (i+(q+1)) (.inl start,bank)=(.inr .ready,dst.2) := by
    change (macPaidThen A B macBRAligned .choose).run (i+(q+1)) (.inl start,bank)=_
    rw [FixedBitMultitape.run_add,Enter]
    have K := macPaidThen_last A B macBRAligned .choose (q+1) b
    change (macPaidThen A B macBRAligned .choose).run (q+1) (.inr .choose,mid.2)=
      (.inr dst.1,dst.2) at K
    rw [K,Ready]
  have Halt : AB.step (.inr .ready,dst.2)=none := rfl
  obtain ⟨t,T,Trace⟩ := AB.runToHalt_of_run (.inl start,bank) (i+(q+1)) (Whole.symm ▸ Halt)
  have First := (mac_origin CSLibReciprocalSeedTransfer
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedFirstHaltFuel) AB
      (.inl start,bank) _ _ t Trace
  rw [Whole] at First
  have OnZ (v : Bool) : dst.2 ((coldSubTargetPorts ports).address (finTwoEquiv.symm v))=
      macPackedTape ⟨(C u).reverse,[]⟩ v := by
    have E := congrFun (congrArg Prod.snd View) (coldSubPort 0 v)
    change dst.2 (ports.address (coldSubPort 0 v))=_ at E
    rw [coldSubViewAt] at E
    change dst.2 (ports.address (coldSubPort 0 (finTwoEquiv (finTwoEquiv.symm v))))=_
    rw [Equiv.apply_symm_apply]
    exact E
  obtain ⟨j,out,kept,J,Done,Shape,Value,Read,TFrame,Visit⟩ :=
    mountedDenseMACTrimCanonicalNonzeroWithVisit AB (coldSubTargetPorts ports) macBRSubReady
      (.inl start,bank) (.inr .ready,dst.2) t u First rfl OnZ
  refine ⟨j,out,kept,?_,Done,Shape,Value,?_,?_,?_,?_,Visit,
    ⟨t,(.inr .ready,dst.2),First,rfl,OnZ⟩⟩
  · have U : u.length=(low++high).length := by simp [u,List.length_zipWith,L]
    change j ≤ t+1+PublicRemainderDecision.tailCost w ((w+1)*u.length) u.length at J
    rw [U] at J
    simp only [List.length_map, L] at Q
    change i ≤ a+1 at I
    omega
  · intro v
    have E := Read v
    change out.2 (ports.address (coldSubPort 0 (finTwoEquiv (finTwoEquiv.symm v))))=_ at E
    rwa [Equiv.apply_symm_apply] at E
  · intro v
    have A0 (u : Bool) : ports.address (coldSubPort 1 v)≠ports.address (coldSubPort 0 u) := by
      intro E
      have K := congrArg Prod.fst (coldSubNumber.symm.injective (macAddressInj ports E))
      exact (by decide : (1 : Fin 4)≠0) K
    have B0 := TFrame _ (macBRCutTrimOff ports _ A0)
    have E := congrFun (congrArg Prod.snd View) (coldSubPort 1 v)
    change dst.2 (ports.address (coldSubPort 1 v))=_ at E
    rw [coldSubViewAt] at E
    exact B0.trans E
  · intro v H
    have A0 (w : Bool) : v≠ports.address (coldSubPort 0 w) := by
      intro E
      rw [E,ports.selected] at H
      cases H
    exact (TFrame _ (macBRCutTrimOff ports _ A0)).trans
      (((residentTapeRun ports coldPackedSubtract b (q+1)).2 v H).trans
        (AFrame v (macBRCutAlignFrame ports v H)))
  · constructor
    · intro v
      have E := congrFun (congrArg Prod.snd View) (coldSubPort 2 v)
      change dst.2 (ports.address (coldSubPort 2 v))=_ at E
      rw [coldSubViewAt] at E
      change dst.2 (ports.address (coldSubPort 2 v))=macPackedTape (coldDiffWord r) v at E
      rw [show macPackedTape (coldDiffWord r) v=prepackedWordTape [] (canonicalBits w p) v from
        coldSubWordTape _ _ _] at E
      exact (TFrame _ (macBRCutTrimOff ports _ (macBRCutRoleNe ports (by decide : (2 : Fin 4)≠0) v))).trans E
    · intro v
      have E := congrFun (congrArg Prod.snd View) (coldSubPort 3 v)
      change dst.2 (ports.address (coldSubPort 3 v))=_ at E
      rw [coldSubViewAt] at E
      change dst.2 (ports.address (coldSubPort 3 v))=macPackedTape (coldDiffWord h) v at E
      have B : macPackedTape (coldDiffWord h) v=Tape.mk₁ [] := by cases v <;> rfl
      exact (TFrame _ (macBRCutTrimOff ports _ (macBRCutRoleNe ports (by decide : (3 : Fin 4)≠0) v))).trans
        (E.trans B)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem mountedDenseMACBRFirstCutCoreWithLoansAndVisit {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 8 N) (bank : Fin N → Tape Bool) (low high gs : List (ZMod p))
    (L : high.length=gs.length)
    (X : ∀ v, bank (ports.address (coldSubPort 0 v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients (low++high)).reverse,[]⟩ v)
    (G : ∀ v, bank (ports.address (coldSubPort 1 v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v)
    (P : ∀ v, bank (ports.address (coldSubPort 2 v))=
      prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (H : ∀ v, bank (ports.address (coldSubPort 3 v))=Tape.mk₁ []) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        ((MACAlignMode ⊕ ColdPackedSubPhase) ⊕ PublicHigherDerivativeTrim.Phase) N)
        (kept : List (ZMod p)),
      j ≤ 2*((PublicFactorInputCodec.paddedCoefficients gs).length+1)+
        gs.length*(1+(diffCost w+1))+3+
        PublicRemainderDecision.tailCost w ((w+1)*(low++high).length) (low++high).length ∧
      (denseMACBRFirstCutCore ports).runToHalt j (.inl (.inl .seekDivisor),bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨ (PublicFactorInputCodec.CanonicalDense kept ∧
        PublicFactorOutputCodec.ofDense kept≠0 ∧ out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense (low++high.zipWith (· - ·) gs) ∧
      (∀ v, out.2 (ports.address (coldSubPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (ports.address (coldSubPort 1 v))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v) ∧
      (∀ a, ports.select a=none → out.2 a=bank a) ∧ DenseMACBRCutLoans p ports out.2 ∧
      (out.1=.inr .done → DenseMACPositiveTrimVisit Sum.inr
        (denseMACBRFirstCutCore ports) (.inl (.inl .seekDivisor),bank) kept.length) := by
  let C := @PublicFactorInputCodec.paddedCoefficients p
  let la := macBRCutAlignPorts ports
  have CE (a b : List (ZMod p)) : C (a++b)=C a++C b := by
    simp only [C,PublicFactorInputCodec.paddedCoefficients,framedWords,List.map_append,List.flatMap_append]
  have AlignOn (side v : Bool) : bank (la.address (macComparePort side v))=
      macPackedTape (if side then ⟨[],C gs⟩ else ⟨(C low++C high).reverse,[]⟩) v := by
    change bank ((macBRCutAlignPorts ports).address (macComparePort side v))=_
    rw [macBRCutAlignAt]
    cases side
    · simpa only [macBRCutAlignRole,Bool.false_eq_true,ite_false,←CE] using X v
    · exact G v
  have Len : (C high).length=(C gs).length := by simp only [C,macComparePaddedLength,L]
  obtain ⟨j,out,kept,J,Run,Shape,Value,Read,Div,Park,Loans,Visit,_⟩ :=
    mountedDenseMACBRFirstCutCoreOfAlign ports bank low high gs L .seekDivisor
      (2*((C gs).length+1)) (macBRAlignFromRight la bank (C low) (C high) (C gs) Len AlignOn) P H
  exact ⟨j,out,kept,J,Run,Shape,Value,Read,Div,Park,Loans,Visit⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem mountedDenseMACBRFirstCutCoreFromSplitWithLoansAndVisit {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 8 N) (bank : Fin N → Tape Bool) (low high gs : List (ZMod p))
    (L : high.length=gs.length)
    (ap ar bp br : List PackedCell)
    (TA : ar.reverse++ap=(PublicFactorInputCodec.paddedCoefficients high).reverse++
      (PublicFactorInputCodec.paddedCoefficients low).reverse)
    (TB : br.reverse++bp=(PublicFactorInputCodec.paddedCoefficients gs).reverse)
    (X : ∀ v, bank (ports.address (coldSubPort 0 v))=macPackedTape ⟨ap,ar⟩ v)
    (G : ∀ v, bank (ports.address (coldSubPort 1 v))=macPackedTape ⟨bp,br⟩ v)
    (P : ∀ v, bank (ports.address (coldSubPort 2 v))=
      prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (H : ∀ v, bank (ports.address (coldSubPort 3 v))=Tape.mk₁ []) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        ((MACAlignMode ⊕ ColdPackedSubPhase) ⊕ PublicHigherDerivativeTrim.Phase) N)
        (kept : List (ZMod p)),
      j ≤ (ar.length+1)+(br.length+1)+((PublicFactorInputCodec.paddedCoefficients gs).length+1)+
        gs.length*(1+(diffCost w+1))+3+
        PublicRemainderDecision.tailCost w ((w+1)*(low++high).length) (low++high).length ∧
      (denseMACBRFirstCutCore ports).runToHalt j (.inl (.inl .seekTarget),bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨ (PublicFactorInputCodec.CanonicalDense kept ∧
        PublicFactorOutputCodec.ofDense kept≠0 ∧ out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense (low++high.zipWith (· - ·) gs) ∧
      (∀ v, out.2 (ports.address (coldSubPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (ports.address (coldSubPort 1 v))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v) ∧
      (∀ a, ports.select a=none → out.2 a=bank a) ∧ DenseMACBRCutLoans p ports out.2 ∧
      (out.1=.inr .done → DenseMACPositiveTrimVisit Sum.inr
        (denseMACBRFirstCutCore ports) (.inl (.inl .seekTarget),bank) kept.length) ∧
      ∃ (t : Nat) (dst : FixedBitMultitape.Config (MACAlignMode ⊕ ColdPackedSubPhase) N),
        (denseMACBRAlignedSub ports).runToHalt t (.inl .seekTarget,bank)=some (t,dst) ∧ dst.1=.inr .ready ∧
        ∀ v, dst.2 ((coldSubTargetPorts ports).address (finTwoEquiv.symm v))=
          macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients (low++high.zipWith (· - ·) gs)).reverse,[]⟩ v := by
  let C := @PublicFactorInputCodec.paddedCoefficients p
  let la := macBRCutAlignPorts ports
  have AlignOn (side v : Bool) : bank (la.address (macComparePort side v))=
      macPackedTape (if side then ⟨bp,br⟩ else ⟨ap,ar⟩) v := by
    change bank ((macBRCutAlignPorts ports).address (macComparePort side v))=_
    rw [macBRCutAlignAt]
    cases side
    · exact X v
    · exact G v
  have Len : (C high).length=(C gs).length := by simp only [C,macComparePaddedLength,L]
  exact mountedDenseMACBRFirstCutCoreOfAlign ports bank low high gs L .seekTarget
    ((ar.length+1)+(br.length+1)+((C gs).length+1))
    (macBRAlignFromSplit la bank ap ar bp br (C low) (C high) (C gs) TA TB Len AlignOn) P H

/-- The existing loaned cut receipt, omitting only the intermediate visit. -/
theorem mountedDenseMACBRFirstCutCoreWithLoans {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 8 N) (bank : Fin N → Tape Bool) (low high gs : List (ZMod p))
    (L : high.length=gs.length)
    (X : ∀ v, bank (ports.address (coldSubPort 0 v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients (low++high)).reverse,[]⟩ v)
    (G : ∀ v, bank (ports.address (coldSubPort 1 v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v)
    (P : ∀ v, bank (ports.address (coldSubPort 2 v))=
      prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (H : ∀ v, bank (ports.address (coldSubPort 3 v))=Tape.mk₁ []) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        ((MACAlignMode ⊕ ColdPackedSubPhase) ⊕ PublicHigherDerivativeTrim.Phase) N)
        (kept : List (ZMod p)),
      j ≤ 2*((PublicFactorInputCodec.paddedCoefficients gs).length+1)+
        gs.length*(1+(diffCost w+1))+3+
        PublicRemainderDecision.tailCost w ((w+1)*(low++high).length) (low++high).length ∧
      (denseMACBRFirstCutCore ports).runToHalt j (.inl (.inl .seekDivisor),bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨ (PublicFactorInputCodec.CanonicalDense kept ∧
        PublicFactorOutputCodec.ofDense kept≠0 ∧ out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense (low++high.zipWith (· - ·) gs) ∧
      (∀ v, out.2 (ports.address (coldSubPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (ports.address (coldSubPort 1 v))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v) ∧
      (∀ a, ports.select a=none → out.2 a=bank a) ∧ DenseMACBRCutLoans p ports out.2 := by
  intro w
  obtain ⟨j,out,kept,J,Trace,Shape,Value,Read,Gread,Park,Loans,_⟩ :=
    mountedDenseMACBRFirstCutCoreWithLoansAndVisit ports bank low high gs L X G P H
  exact ⟨j,out,kept,J,Trace,Shape,Value,Read,Gread,Park,Loans⟩

/-- Original first-cut projection, without the post-cut loan readbacks. -/
theorem mountedDenseMACBRFirstCutCore {p N : Nat} [Fact p.Prime]
    (ports : ResidentTapeLanes 8 N) (bank : Fin N → Tape Bool) (low high gs : List (ZMod p))
    (L : high.length=gs.length)
    (X : ∀ v, bank (ports.address (coldSubPort 0 v))=
      macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients (low++high)).reverse,[]⟩ v)
    (G : ∀ v, bank (ports.address (coldSubPort 1 v))=
      macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients gs⟩ v)
    (P : ∀ v, bank (ports.address (coldSubPort 2 v))=
      prepackedWordTape [] (canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p) v)
    (H : ∀ v, bank (ports.address (coldSubPort 3 v))=Tape.mk₁ []) :
    let w := PublicNonmonicPowerIngress.mountedWidth p
    ∃ (j : Nat) (out : FixedBitMultitape.Config
        ((MACAlignMode ⊕ ColdPackedSubPhase) ⊕ PublicHigherDerivativeTrim.Phase) N)
        (kept : List (ZMod p)),
      j ≤ 2*((PublicFactorInputCodec.paddedCoefficients gs).length+1)+
        gs.length*(1+(diffCost w+1))+3+
        PublicRemainderDecision.tailCost w ((w+1)*(low++high).length) (low++high).length ∧
      (denseMACBRFirstCutCore ports).runToHalt j (.inl (.inl .seekDivisor),bank)=some (j,out) ∧
      ((kept=[] ∧ out.1=.inr .tail) ∨ (PublicFactorInputCodec.CanonicalDense kept ∧
        PublicFactorOutputCodec.ofDense kept≠0 ∧ out.1=.inr .done)) ∧
      PublicFactorOutputCodec.ofDense kept=PublicFactorOutputCodec.ofDense (low++high.zipWith (· - ·) gs) ∧
      (∀ v, out.2 (ports.address (coldSubPort 0 v))=
        macPackedTape ⟨[],PublicFactorInputCodec.paddedCoefficients kept⟩ v) ∧
      (∀ v, out.2 (ports.address (coldSubPort 1 v))=
        macPackedTape ⟨(PublicFactorInputCodec.paddedCoefficients gs).reverse,[]⟩ v) ∧
      ∀ a, ports.select a=none → out.2 a=bank a := by
  intro w
  obtain ⟨j,out,kept,J,Trace,Shape,Value,Read,Gread,Park,_⟩ :=
    mountedDenseMACBRFirstCutCoreWithLoans ports bank low high gs L X G P H
  exact ⟨j,out,kept,J,Trace,Shape,Value,Read,Gread,Park⟩

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
