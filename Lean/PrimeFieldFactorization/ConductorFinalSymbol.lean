import PrimeFieldFactorization.ConductorPacketBootstrap
import PrimeFieldFactorization.ConductorQuotientExponentTape

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorFinalSymbol
open ConductorScalarSymbolTape (Snap)
open ConductorFixedScalarTape (Saved ReadyPower affineSlot clearAffine)
open ConductorRemainderTape (classify)
open ConductorPowerReclaim (Keep)
open ConductorPowerReclaim.Sweep (Work)
open ResultReissue (exponentFold)

abbrev Carry := ConductorRepeatedPacketClock.Carry
abbrev Source := ConductorAffineIngress.Source
abbrev Masters := ConductorAffineRepeat.Masters
abbrev Banks := ConductorLiveAccumulation.Banks
abbrev Reader := ConductorPacketBootstrap.Cursor
abbrev Rem := ConductorRemainderTape.State
abbrev Boot := ConductorPacketBootstrap.State
abbrev FinalPower := ConductorQuotientExponentTape.Bank

/-- Existing literal q input, at its left anchor, and the actual
zero-residue divider rows for r. No runtime numeral encoding here. -/
structure DivInput where
  q : WordHead
  r : Rem

structure Seed where
  keep : Keep
  work : Work

def Seed.start (f : CycleFrame) : Seed :=
  let t := selectRoles f.roles f.tapes
  ⟨⟨f.roles,t.t0,f.modulus,f.multiplier⟩,⟨.forward,.retire t.t1 true,t.t2,f.left,f.here⟩⟩

def Seed.finish (s : Seed) : Option CycleFrame :=
  match s.work.source with
  | .retire m _ => some ((s.keep.issue m s.work.dest).frame s.work)
  | _ => none

private def fill (r : CycleFrame) (h : WordHead) : CycleFrame :=
  {r with tapes := issuePhysical r.roles {selectRoles r.roles r.tapes with t0 := h}}
private theorem fill_clear (r : CycleFrame) : fill (clearAffine r) (affineSlot r)=r := by
  rcases r with ⟨roles,⟨a,b,c⟩,m,k,l,d⟩
  cases roles <;> rfl
private def noBase (s : Snap) : Snap := {s with base := ⟨[],[]⟩}

structure Retained where
  masters : Masters
  source : Source
  savedAffine : Saved
  expL : ConductorPowerReclaim.Cursor
  expR : ConductorPowerReclaim.Cursor
  commands : ConductorRepeatedPacketClock.Commands
  setupSuffix : Reader
structure Parked where
  kept : Retained
  banks : Banks
structure Pending where
  divider : DivInput
  baseL : WordHead
  baseR : WordHead
  expL : List Bool
  expR : List Bool
structure Receipt where
  kept : Retained
  banks : Banks
  divider : Rem
  q : WordHead
  left : Snap
  right : Snap

inductive State where
  | folding (s : Boot) (d : DivInput)
  | seedL (a b : Seed) (p : Pending) (h : Parked)
  | seedR (a : CycleFrame) (b : Seed) (p : Pending) (h : Parked)
  | symbol (s : ConductorQuotientExponentTape.State) (h : Parked)
  | done (b : Bool) (r : Receipt)

def retain (c : Carry) (s : Reader) : Retained :=
  ⟨c.masters,c.source,⟨fill c.affine.left c.left.base,fill c.affine.right c.right.base⟩,
    c.expL,c.expR,c.commands,s⟩

private def park (c : Carry) (s : Reader) : Parked :=
  ⟨retain c s,⟨clearAffine c.banks.left,clearAffine c.banks.right⟩⟩
private def pending (c : Carry) (d : DivInput) : Pending :=
  ⟨d,affineSlot c.banks.left,affineSlot c.banks.right,c.left.exponent.past,c.right.exponent.past⟩

/-- Start the final symbol after the literal packet stop. The two
folded coordinate heads are lent to the final powers. The previously
held affine bases are returned to their original affine frames. Their
old power/quotient workspace roles, not their data, will then rotate. -/
def launch (c : Carry) (s : Reader) (d : DivInput) : State :=
  .seedL (Seed.start c.left.frame) (Seed.start c.right.frame) (pending c d) (park c s)

private def leftFinish (b : Seed) (p : Pending) (h : Parked) (s : Seed) : State :=
  match s.finish with
  | some a => .seedR a b p h
  | none => .seedL s b p h
private def rightFinish (a : CycleFrame) (p : Pending) (h : Parked) (s : Seed) : State :=
  match s.finish with
  | some b => .symbol (ConductorQuotientExponentTape.withBanks p.divider.q p.divider.r p.expL p.expR
      ⟨a,p.baseL⟩ ⟨b,p.baseR⟩) h
  | none => .seedR a s p h
private def symbolFinish (h : Parked) (s : ConductorQuotientExponentTape.State) : State :=
  match s with
  | .running r q (.done b a₀ a₁) => .done b ⟨h.kept,
      ⟨fill h.banks.left a₀.base,fill h.banks.right a₁.base⟩,r,q,noBase a₀,noBase a₁⟩
  | _ => .symbol s h

/-- The divider creates both exponent words directly in the retained
power exponent positions. The old packet exponent streams and all
post-stop framing stay parked, and the folded bases are returned to
their original resident frames after the final compare. -/
def tick : State → State × List Bool
  | .folding (.running (.stopped c) s) d => (launch c s d,[])
  | .folding s d => (.folding (ConductorPacketBootstrap.tick s).1 d,[])
  | .seedL a b p h =>
    if a.work.mode=.ready then (leftFinish b p h a,[])
    else (.seedL {a with work := (ConductorPowerReclaim.Sweep.tick a.work).1} b p h,[])
  | .seedR a b p h =>
    if b.work.mode=.ready then (rightFinish a p h b,[])
    else (.seedR a {b with work := (ConductorPowerReclaim.Sweep.tick b.work).1} p h,[])
  | .symbol (s@(.running _ _ (.done _ _ _))) h => (symbolFinish h s,[])
  | .symbol s h => (.symbol (ConductorQuotientExponentTape.tick s).1 h,[])
  | s@(.done _ _) => (s,[])

private def coldPower (r : CycleFrame) (n q : Nat) : Prop :=
  ∃ (roles : TapeRoles) (a : Nat) (pa py po pm seen : List Bool), a<q ∧
    r=cycleFrameAt roles n 1 a q pa py po pm seen []

private theorem eqX (n a x q : Nat) : (encode n a x q).map Digit.x=canonicalBits n a := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _
private theorem eqY (n a x q : Nat) : (encode n a x q).map Digit.y=canonicalBits n x := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _
private theorem eqQ (n a x q : Nat) : (encode n a x q).map Digit.p=canonicalBits n q := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _

private theorem seed_old (s : Snap) (n q : Nat) (H : ReadyPower s n q) :
    ∃ z : Work, ∃ f : CycleFrame, coldPower f n q ∧ z.mode=.ready ∧
      ({Seed.start s.frame with work := z} : Seed).finish=some f ∧
      execute ConductorPowerReclaim.Sweep.tick (ConductorPowerReclaim.Sweep.cost n) (Seed.start s.frame).work=(z,[]) := by
  obtain ⟨r,a,x,pa,py,po,pm,seen,ha,hx,R,_⟩ := H
  let old : WordHead := ⟨py,canonicalBits n x⟩
  let mate : WordHead := ⟨(canonicalBits n x).reverse++py,[]⟩
  let one : WordHead := ⟨po,canonicalBits n 1⟩
  let z : Work := ⟨.ready,.retire mate (canonicalBits n x).isEmpty,one,[.start],[]⟩
  let f := cycleFrameAt r.next n 1 a q po pa ((canonicalBits n x).reverse++py) pm seen []
  have W := ConductorPowerReclaim.Sweep.seed old n po (by simp [old,canonicalBits,encode_length])
  refine ⟨z,f,⟨r.next,a,po,pa,(canonicalBits n x).reverse++py,pm,seen,ha,rfl⟩,rfl,?_,?_⟩
  · simp only [Seed.finish,Seed.start,R,cycleFrameAt,select_issue,eqX,eqQ,z,one,mate,
      ConductorPowerReclaim.Keep.issue,ConductorPowerReclaim.Bank.frame,f,Option.some.injEq,eqY]
    cases r <;> rfl
  · simpa only [Seed.start,R,cycleFrameAt,select_issue,eqY,z,one,mate,old] using W

private theorem word_value (n a : Nat) (fit : a<2^n) : represented id (canonicalBits n a)=a := by
  simpa only [canonicalBits,represented_map,id_eq] using
    (encode_read n a 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem power_on_cold (r : CycleFrame) (base : WordHead) (ep bs : List Bool) (n q x : Nat)
    (H : coldPower r n q) (X : base.rest=canonicalBits n x) (qfit : q<2^n) (qbig : 1<q) (hx : x<q) :
    ∃ (s : Snap) (out : List Bool), s.base=base ∧ s.exponent=⟨bs.reverse++ep,[]⟩ ∧
      s.word.rest=canonicalBits n (x^(exponentFold bs 0)%q) ∧
      ChargedSegment ResultReissue.powerTick (.scan r base ⟨ep,bs⟩) (.done s.frame s.base s.exponent)
        out (ResultReissue.powerBudget n bs) := by
  obtain ⟨roles,a,pa,py,po,pm,seen,ha,F⟩ := H
  rw [F]
  obtain ⟨s,o,_,V,U,E,R⟩ := ConductorFixedScalarTape.mounted_power_ready roles n q a x pa py po pm seen
    ep bs base X qfit qbig ha hx
  exact ⟨s,o,U,E,V,R⟩

private theorem relay {X : Type} (f : X → X × List Bool) (start stop : X → State) (done : X → Bool)
    (idle : ∀ a, done a=true → f a=(a,[]))
    (go : ∀ a, done a=false → tick (start a)=(start (f a).1,[]))
    (fin : ∀ a, done a=true → tick (start a)=(stop a,[]))
    {a z : X} {C : Nat} {out : List Bool} (H : ChargedSegment f a z out C) (Z : done z=true) :
    ChargedSegment tick (start a) (stop z) [] (C+1) := by
  obtain ⟨n,hn,E⟩ := H
  have run (a z : X) (n : Nat) (E : (execute f n a).1=z) (Z : done z=true) :
      ChargedSegment tick (start a) (stop z) [] (n+1) := by
    induction n generalizing a with
    | zero =>
      change a=z at E
      subst a
      exact ⟨1,Nat.le_refl _,by simp [execute,fin z Z]⟩
    | succ n ih =>
      cases K : done a with
      | true =>
        have F (j : Nat) : execute f j a=(a,[]) := by
          induction j with
          | zero => rfl
          | succ j ih' => simp only [execute.eq_2,idle a K,ih',List.nil_append]
        rw [F] at E
        change a=z at E
        subst a
        exact ⟨1,by omega,by simp [execute,fin z Z]⟩
      | false =>
        rw [execute.eq_2] at E
        have N : (execute f n (f a).1).1=z := E
        obtain ⟨j,hj,F⟩ := ih (f a).1 N
        exact ⟨j+1,by omega,by simp only [execute.eq_2,go a K,F,List.nil_append]⟩
  obtain ⟨k,hk,F⟩ := run a z n (congrArg Prod.fst E) Z
  exact ⟨k,by omega,F⟩

private def workDone (w : Work) : Bool := decide (w.mode=.ready)
private def symbolDone : ConductorQuotientExponentTape.State → Bool
  | .running _ _ (.done _ _ _) => true
  | _ => false
private def foldDone : Boot → Bool
  | .running (.stopped _) _ => true
  | _ => false
private def foldFinish (d : DivInput) : Boot → State
  | .running (.stopped c) s => launch c s d
  | s => .folding s d

def cost (n w : Nat) (bits : List Bool) :=
  (ConductorPowerReclaim.Sweep.cost w+1)+(ConductorPowerReclaim.Sweep.cost w+1)+
    ((ConductorQuotientExponentTape.prepareCost n w+ConductorScalarSymbolTape.cost w bits)+1)

def answer (q r x y : Nat) : Bool :=
  let A := x^((q-1)/r)%q
  let B := y^((q-1)/r)%q
  decide (A≠0 ∧ B≠0 ∧ A≠B)

def finished (c : Carry) (s : Reader) (d : DivInput) (n w q m : Nat) (tail : List Cell)
    (bits : List Bool) (f : Receipt) : Prop :=
  bits.length=w ∧ exponentFold bits 0=(q-1)/m ∧
  f.kept=retain c s ∧ f.banks=c.banks ∧ f.q=d.q ∧
  f.left.exponent=⟨bits.reverse++c.left.exponent.past,[]⟩ ∧
  f.right.exponent=⟨bits.reverse++c.right.exponent.past,[]⟩ ∧
  ∃ (rows : List Digit), rows.length=n ∧ represented Digit.p rows=m ∧ represented Digit.x rows=1 ∧
    f.divider=⟨.done .one,[],[.start],rows.map .raw++ .stop::tail⟩

/-- The actual final symbol on the *folded resident* coordinates. No
packet exponent is replaced by this final exponent. q and r are the
literal supplied authenticated inputs; their already-mounted format is
explicit. The quotient is authored once, onto both retained exponent
cursors. Both old power banks and both accumulated base heads are used
in place; the resident frames are restored exactly at the end. -/
theorem finish (c : Carry) (s : Reader) (d : DivInput) (n w q m x y : Nat) (acc : Nat × Nat)
    (rawTail divTail : List Cell) (pmL pmR : List Bool)
    (S : ConductorRepeatedPacketClock.Stable c w q x y acc rawTail pmL pmR)
    (Q : d.q=⟨[],(canonicalBits w q).reverse⟩)
    (R : d.r=ConductorRemainderTape.ready .zero [] (encode n 0 0 m) divTail)
    (qfit : q<2^w) (mfit : m<2^n) (mp : 0<m) (qbig : 1<q) (congruent : q%m=1)
    (h₀ : acc.1<q) (h₁ : acc.2<q) :
    ∃ bits f, finished c s d n w q m divTail bits f ∧
      ChargedSegment tick (launch c s d) (.done (answer q m acc.1 acc.2) f) [] (cost n w bits) := by
  let l := Seed.start c.left.frame
  let r := Seed.start c.right.frame
  let p := pending c d
  let h := park c s
  obtain ⟨lw,lf,LForm,Lready,Lend,LE⟩ := seed_old c.left w q S.powL
  obtain ⟨rwork,rf,RForm,Rready,Rend,RE⟩ := seed_old c.right w q S.powR
  have E₀ : ChargedSegment ConductorPowerReclaim.Sweep.tick l.work lw [] (ConductorPowerReclaim.Sweep.cost w) :=
    ⟨_,Nat.le_refl _,LE⟩
  have E₁ : ChargedSegment ConductorPowerReclaim.Sweep.tick r.work rwork [] (ConductorPowerReclaim.Sweep.cost w) :=
    ⟨_,Nat.le_refl _,RE⟩
  have T₀' := relay ConductorPowerReclaim.Sweep.tick (fun a => .seedL {l with work := a} r p h)
    (fun a => leftFinish r p h {l with work := a}) workDone
    (by intro a H; simp [ConductorPowerReclaim.Sweep.tick,of_decide_eq_true H])
    (by intro a H; simp [tick,of_decide_eq_false H])
    (by intro a H; simp [tick,of_decide_eq_true H]) E₀ (decide_eq_true Lready)
  have T₀ : ChargedSegment tick (launch c s d) (.seedR lf r p h) [] (ConductorPowerReclaim.Sweep.cost w+1) := by
    change ChargedSegment tick (.seedL l r p h) (.seedR lf r p h) [] _
    simpa only [leftFinish,Lend,l] using T₀'
  let u : FinalPower := ⟨lf,affineSlot c.banks.left⟩
  let v : FinalPower := ⟨rf,affineSlot c.banks.right⟩
  let entry := ConductorQuotientExponentTape.withBanks d.q d.r c.left.exponent.past c.right.exponent.past u v
  have T₁' := relay ConductorPowerReclaim.Sweep.tick (fun b => .seedR lf {r with work := b} p h)
    (fun b => rightFinish lf p h {r with work := b}) workDone
    (by intro a H; simp [ConductorPowerReclaim.Sweep.tick,of_decide_eq_true H])
    (by intro a H; simp [tick,of_decide_eq_false H])
    (by intro a H; simp [tick,of_decide_eq_true H]) E₁ (decide_eq_true Rready)
  have T₁ : ChargedSegment tick (.seedR lf r p h) (.symbol entry h) [] (ConductorPowerReclaim.Sweep.cost w+1) := by
    simpa only [rightFinish,Rend,r,p,pending,u,v,entry] using T₁'
  obtain ⟨bits,rows,L,Qexp,W,VR,RR,Boot⟩ := ConductorQuotientExponentTape.quotient_at d.q d.r u v
    c.left.exponent.past c.right.exponent.past n w q m divTail Q R qfit mfit mp
  have EV : exponentFold bits 0=(q-1)/m :=
    Qexp.trans (ConductorQuotientExponentTape.conductor_exponent q m mp congruent)
  let rr : Rem := ⟨.done .one,[],[.start],rows.map .raw++ .stop::divTail⟩
  let startSym := ConductorScalarSymbolTape.State.left (u.arm ⟨c.left.exponent.past,bits⟩)
    (v.arm ⟨c.right.exponent.past,bits⟩)
  rw [congruent] at Boot RR
  have G₀ : ChargedSegment ConductorQuotientExponentTape.tick entry (.running rr d.q startSym) bits
      (ConductorQuotientExponentTape.prepareCost n w) := Boot
  obtain ⟨bl,_,blEq⟩ := S.bankL
  obtain ⟨br,_,brEq⟩ := S.bankR
  have B₀ : (affineSlot c.banks.left).rest=canonicalBits w acc.1 := by
    simp only [blEq,ConductorLiveAccumulation.Layout.frame,cycleFrameAt,affineSlot,select_issue,eqX]
  have B₁ : (affineSlot c.banks.right).rest=canonicalBits w acc.2 := by
    simp only [brEq,ConductorLiveAccumulation.Layout.frame,cycleFrameAt,affineSlot,select_issue,eqX]
  obtain ⟨a,emL,aBase,aExp,aVal,A⟩ := power_on_cold lf (affineSlot c.banks.left) c.left.exponent.past bits
    w q acc.1 LForm B₀ qfit qbig h₀
  obtain ⟨b,emR,bBase,bExp,bVal,B⟩ := power_on_cold rf (affineSlot c.banks.right) c.right.exponent.past bits
    w q acc.2 RForm B₁ qfit qbig h₁
  let X := acc.1^((q-1)/m)%q
  let Y := acc.2^((q-1)/m)%q
  have aw : a.word.rest=canonicalBits w X := by rw [aVal,EV]
  have bw : b.word.rest=canonicalBits w Y := by rw [bVal,EV]
  have al : a.word.rest.length=w := by simp [aw,canonicalBits,encode_length]
  have blen : b.word.rest.length=w := by simp [bw,canonicalBits,encode_length]
  have av : represented id a.word.rest=X := by rw [aw,word_value w X (Nat.lt_trans (Nat.mod_lt _ (by omega)) qfit)]
  have bv : represented id b.word.rest=Y := by rw [bw,word_value w Y (Nat.lt_trans (Nat.mod_lt _ (by omega)) qfit)]
  obtain ⟨a',b',a'Ret,b'Ret,a'Exp,b'Exp,Sym⟩ := ConductorScalarSymbolTape.symbol_from_powers a b w X Y
    _ _ emL emR al blen av bv A B
  let finalSym := ConductorScalarSymbolTape.State.done (answer q m acc.1 acc.2) a' b'
  obtain ⟨t,ht,Sym⟩ := Sym
  have SS := ConductorQuotientExponentTape.symbol_projection startSym rr d.q t
  change execute ConductorScalarSymbolTape.tick t startSym=(finalSym,[]) at Sym
  rw [Sym] at SS
  have G₁ : ChargedSegment ConductorQuotientExponentTape.tick (.running rr d.q startSym)
      (.running rr d.q finalSym) [] (ConductorScalarSymbolTape.cost w bits) := ⟨t,ht,SS⟩
  have G : ChargedSegment ConductorQuotientExponentTape.tick entry (.running rr d.q finalSym) bits
      (ConductorQuotientExponentTape.prepareCost n w+ConductorScalarSymbolTape.cost w bits) := by
    simpa only [List.append_nil] using G₀.join G₁
  have T₂' := relay ConductorQuotientExponentTape.tick (.symbol · h) (symbolFinish h) symbolDone
    (by intro g H; cases g with
        | running r q a => cases a <;> first | rfl | cases H
        | _ => cases H)
    (by intro g H; cases g with
        | running r q a => cases a <;> first | rfl | cases H
        | _ => rfl)
    (by intro g H; cases g with
        | running r q a => cases a <;> first | rfl | cases H
        | _ => cases H) G rfl
  let f : Receipt := ⟨retain c s,c.banks,rr,d.q,noBase a',noBase b'⟩
  have T₂ : ChargedSegment tick (.symbol entry h) (.done (answer q m acc.1 acc.2) f) []
      ((ConductorQuotientExponentTape.prepareCost n w+ConductorScalarSymbolTape.cost w bits)+1) := by
    cases G : c.banks with
    | mk l r =>
      simpa only [symbolFinish,finalSym,h,park,G,a'Ret,b'Ret,aBase,bBase,fill_clear,f] using T₂'
  refine ⟨bits,f,⟨L,EV,rfl,rfl,rfl,?_,?_,rows,W,VR,RR,rfl⟩,(T₀.join T₁).join T₂⟩
  · exact a'Exp.trans aExp
  · exact b'Exp.trans bExp

private theorem relay_fold {a : Boot} {c : Carry} {s : Reader} {C : Nat} (d : DivInput)
    (H : ChargedSegment ConductorPacketBootstrap.tick a (.running (.stopped c) s) [] C) :
    ChargedSegment tick (.folding a d) (launch c s d) [] (C+1) :=
  relay ConductorPacketBootstrap.tick (.folding · d) (foldFinish d) foldDone
    (by intro a H; cases a with
        | running z s => cases z <;> first | rfl | cases H
        | loading _ _ => cases H)
    (by intro a H; cases a with
        | running z s => cases z <;> first | rfl | cases H
        | loading _ _ => rfl)
    (by intro a H; cases a with
        | running z s => cases z <;> first | rfl | cases H
        | loading _ _ => cases H) H rfl

/-- Append the final symbol computation to the actual cold/tagged
trace. The literal packet stop is consumed once and its suffix is
retained in the genuine terminal receipt. -/
theorem finish_after_stream (a : Boot) (c : Carry) (s : Reader) (d : DivInput) (costBefore : Nat)
    (commands : List ConductorRepeatedPacketClock.Command) (Stop : c.commands.rest=.stop::commands)
    (n w q m x y : Nat) (acc : Nat × Nat) (rawTail divTail : List Cell) (pmL pmR : List Bool)
    (E : ChargedSegment ConductorPacketBootstrap.tick a (.running (.ready c) s) [] costBefore)
    (S : ConductorRepeatedPacketClock.Stable c w q x y acc rawTail pmL pmR)
    (Q : d.q=⟨[],(canonicalBits w q).reverse⟩)
    (R : d.r=ConductorRemainderTape.ready .zero [] (encode n 0 0 m) divTail)
    (qfit : q<2^w) (mfit : m<2^n) (mp : 0<m) (qbig : 1<q) (congruent : q%m=1)
    (h₀ : acc.1<q) (h₁ : acc.2<q) :
    let c' := {c with commands := ⟨.stop::c.commands.past,commands⟩}
    ∃ bits f, finished c' s d n w q m divTail bits f ∧
      ChargedSegment tick (.folding a d) (.done (answer q m acc.1 acc.2) f) [] ((costBefore+1+1)+cost n w bits) := by
  let c' := {c with commands := ⟨.stop::c.commands.past,commands⟩}
  have T₀ : ChargedSegment ConductorPacketBootstrap.tick (.running (.ready c) s) (.running (.stopped c') s) [] 1 :=
    ⟨1,Nat.le_refl _,by simp [execute,ConductorPacketBootstrap.tick,ConductorRepeatedPacketClock.tick,Stop,c']⟩
  have S' : ConductorRepeatedPacketClock.Stable c' w q x y acc rawTail pmL pmR :=
    ⟨S.raw,S.rootL,S.rootR,S.affL,S.affR,S.powL,S.powR,S.bankL,S.bankR⟩
  obtain ⟨bits,f,F,U⟩ := finish c' s d n w q m x y acc rawTail divTail pmL pmR S' Q R qfit mfit mp qbig congruent h₀ h₁
  exact ⟨bits,f,F,(relay_fold d (E.join T₀)).join U⟩

private theorem fold_range (ps : List ConductorRepeatedPacketClock.Packet) (q x y : Nat)
    (a : Nat × Nat) (qp : 0<q) (L : a.1<q) (R : a.2<q) :
    (ConductorRepeatedPacketClock.fold q x y ps a).1<q ∧
      (ConductorRepeatedPacketClock.fold q x y ps a).2<q := by
  induction ps generalizing a with
  | nil => exact ⟨L,R⟩
  | cons p ps ih =>
    exact ih (p.update q x y a) (Nat.mod_lt _ qp) (Nat.mod_lt _ qp)

/-- The actual cold setup and repeatable signed list lead straight to
the final exponent and scalar symbol. Only the authenticated framed
inputs and literal, already-mounted q/r division input remain supplied.
There is no second affine, power, or accumulator bank in this entry. -/
theorem cold_to_symbol (past setupRest : List ConductorPacketBootstrap.Token)
    (history : ConductorPacketBootstrap.Port → List Bool) (rawTail divTail : List Cell)
    (n w q m x y : Nat) (h : ConductorPacketBootstrap.Header)
    (ps : List ConductorRepeatedPacketClock.Packet) (ends : ConductorRepeatedPacketClock.Tails)
    (F : h.framed (ends.stream ps)) (commands : List ConductorRepeatedPacketClock.Command)
    (Stop : ends.commands=.stop::commands) (d : DivInput)
    (Q : d.q=⟨[],(canonicalBits w q).reverse⟩)
    (R : d.r=ConductorRemainderTape.ready .zero [] (encode n 0 0 m) divTail)
    (qfit : q<2^w) (mfit : m<2^n) (mp : 0<m) (qbig : 1<q) (congruent : q%m=1)
    (hx : x<q) (hy : y<q) :
    let input := ConductorPacketBootstrap.columns w q x y
    let setup : Reader := ⟨.close::(input.reverse++past),setupRest⟩
    let acc := ConductorRepeatedPacketClock.fold q x y ps (1,1)
    ∃ c bits f, ConductorRepeatedPacketClock.Framed c ends ∧
      finished {c with commands := ⟨.stop::c.commands.past,commands⟩} setup d n w q m divTail bits f ∧
      ChargedSegment tick (.folding (.loading (ConductorPacketBootstrap.startSetup
        ⟨past,input++ .close::setupRest⟩ history rawTail) h) d) (.done (answer q m acc.1 acc.2) f) []
        (((ConductorPacketBootstrap.bootCost w+1)+ConductorRepeatedPacketClock.streamCost w ps+1+1)+cost n w bits) := by
  obtain ⟨c,S,G,_,E⟩ := ConductorPacketBootstrap.run_from_setup past setupRest history rawTail w q x y h ps ends F qfit qbig hx hy
  have K : c.commands.rest=.stop::commands := G.2.2.2.trans Stop
  have ⟨L,H⟩ := fold_range ps q x y (1,1) (by omega) qbig qbig
  obtain ⟨bits,f,Hf,TF⟩ := finish_after_stream _ c _ d _ commands K n w q m x y _ rawTail divTail _ _
    E S Q R qfit mfit mp qbig congruent L H
  exact ⟨c,bits,f,G,Hf,TF⟩

end PrimeFieldTapeLedger.ReducedAddTape.ConductorFinalSymbol
