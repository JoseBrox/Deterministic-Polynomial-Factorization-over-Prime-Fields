import PrimeFieldFactorization.ConductorUniformSignedIngress
import PrimeFieldFactorization.ConductorLiveAccumulation

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorAffineIngress
open ConductorFixedScalarTape (Lane CoefficientPorts)

structure BlankPair where
  left : List Bool
  right : List Bool
structure Blanks where
  a : BlankPair
  b : BlankPair
structure Pair where
  left : WordHead
  right : WordHead
structure Ports where
  a : Pair
  b : Pair

structure Meta where
  cursor : ConductorUniformSignedIngress.Cursor
  sign : List Bool
  magnitude : List Bool
  quotientL : List Bool
  quotientR : List Bool
structure Source where
  history : Meta
  core : ConductorRemainderTape.State

def Source.arm (s : Source) (p : BlankPair) : ConductorUniformSignedIngress.State :=
  .await s.history.cursor s.core s.history.sign s.history.magnitude ⟨s.history.quotientL,s.history.quotientR,p.left,p.right⟩

private def capture (c : ConductorUniformSignedIngress.Cursor) (s : ConductorSignedCoefficientTape.Retained) : Meta :=
  ⟨c,s.sign.past,s.divider.qPast,s.divider.expLeft,s.divider.expRight⟩
private def rewindRows (s : ConductorSignedCoefficientTape.Retained) : ConductorUniformSignedIngress.Reset.State :=
  ⟨.forward,s.divider.core.left,s.divider.core.right⟩
private def reopen (s : Meta) (rows : ConductorUniformSignedIngress.Reset.State) : Source :=
  ⟨s,⟨.ready .zero,[],rows.left,rows.right⟩⟩

inductive State where
  | first (s : ConductorUniformSignedIngress.State) (b : BlankPair)
  | between (s : Meta) (rows : ConductorUniformSignedIngress.Reset.State) (a : Pair) (b : BlankPair)
  | second (s : ConductorUniformSignedIngress.State) (a : Pair)
  | finish (s : Meta) (rows : ConductorUniformSignedIngress.Reset.State) (p : Ports)
  | ready (s : Source) (p : Ports)
  | recycle (s : Source) (p : Ports)

def start (s : Source) (b : Blanks) : State := .first (s.arm b.a) b.b

/-- The two existing coefficient egress heads are selected from four
physical heads. Park the first pair without advancing it; the same
remaining seven ingress heads are used for the second field (one raw,
sign, magnitude and ruler head, one modular row head, two quotient
heads). The finite selector does not copy or relabel tape contents.
There is no number-to-word encoding in this controller. -/
def tick (pause : Bool) : State → State × List Bool
  | .first (.emitted c s l r) b => (.between (capture c s) (rewindRows s) ⟨l,r⟩ b,[])
  | .first s b => (.first (ConductorUniformSignedIngress.stepping true s).1 b,[])
  | .between s rows a b =>
    if rows.mode = .ready then (.second ((reopen s rows).arm b) a,[])
    else (.between s (ConductorUniformSignedIngress.Reset.tick rows).1 a b,[])
  | .second (.emitted c s l r) a => (.finish (capture c s) (rewindRows s) ⟨a,⟨l,r⟩⟩,[])
  | .second s a => (.second (ConductorUniformSignedIngress.stepping true s).1 a,[])
  | .finish s rows p =>
    if rows.mode = .ready then (.ready (reopen s rows) p,[])
    else (.finish s (ConductorUniformSignedIngress.Reset.tick rows).1 p,[])
  | t@(.ready s p) => if pause then (t,[]) else (.recycle s p,[])
  | t@(.recycle s p) =>
    match p.a.left.rest,p.a.right.rest,p.b.left.rest,p.b.right.rest with
    | [],[],[],[] => (start s ⟨⟨p.a.left.past,p.a.right.past⟩,⟨p.b.left.past,p.b.right.past⟩⟩,[])
    | a::as,b::bs,c::cs,d::ds =>
      (.recycle s ⟨⟨p.a.left.advance a as,p.a.right.advance b bs⟩,
        ⟨p.b.left.advance c cs,p.b.right.advance d ds⟩⟩,[])
    | _,_,_,_ => (t,[])

private theorem relay {X Y : Type} (f : X → X × List Bool) (g : Y → Y × List Bool)
    (wrap next : X → Y) (done : X → Bool)
    (idle : ∀ a, done a=true → f a=(a,[]))
    (go : ∀ a, done a=false → g (wrap a)=(wrap (f a).1,[]))
    (stop : ∀ a, done a=true → g (wrap a)=(next a,[]))
    {a z : X} {C : Nat} (H : ChargedSegment f a z [] C) (Z : done z=true) :
    ChargedSegment g (wrap a) (next z) [] (C+1) := by
  obtain ⟨n,hn,E⟩ := H
  have run (a z : X) (n : Nat) (E : (execute f n a).1=z) (Z : done z=true) :
      ChargedSegment g (wrap a) (next z) [] (n+1) := by
    induction n generalizing a with
    | zero =>
      change a=z at E
      subst a
      exact ⟨1,Nat.le_refl _,by simp [execute,stop z Z]⟩
    | succ n ih =>
      cases K : done a with
      | true =>
        have P (j : Nat) : execute f j a=(a,[]) := by
          induction j with
          | zero => rfl
          | succ j ih' => simp only [execute.eq_2,idle a K,ih',List.nil_append]
        rw [P] at E
        change a=z at E
        subst a
        exact ⟨1,by omega,by simp [execute,stop z Z]⟩
      | false =>
        rw [execute.eq_2] at E
        have N : (execute f n (f a).1).1=z := E
        obtain ⟨j,hj,F⟩ := ih _ N
        exact ⟨j+1,by omega,by simp only [execute.eq_2,go a K,F,List.nil_append]⟩
  obtain ⟨k,hk,F⟩ := run a z n (congrArg Prod.fst E) Z
  exact ⟨k,by omega,F⟩

private def emitted : ConductorUniformSignedIngress.State → Bool
  | .emitted _ _ _ _ => true
  | _ => false
private def resetDone (s : ConductorUniformSignedIngress.Reset.State) : Bool := decide (s.mode=.ready)
private def firstAfter (b : BlankPair) : ConductorUniformSignedIngress.State → State
  | .emitted c s l r => .between (capture c s) (rewindRows s) ⟨l,r⟩ b
  | s => .first s b
private def secondAfter (a : Pair) : ConductorUniformSignedIngress.State → State
  | .emitted c s l r => .finish (capture c s) (rewindRows s) ⟨a,⟨l,r⟩⟩
  | s => .second s a

private theorem firstRelay (pause : Bool) (b : BlankPair) {s z : ConductorUniformSignedIngress.State} {C : Nat}
    (H : ChargedSegment (ConductorUniformSignedIngress.stepping true) s z [] C) (Z : emitted z=true) :
    ChargedSegment (tick pause) (.first s b) (firstAfter b z) [] (C+1) :=
  relay (ConductorUniformSignedIngress.stepping true) (tick pause) (.first · b) (firstAfter b) emitted
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H) H Z

private theorem secondRelay (pause : Bool) (a : Pair) {s z : ConductorUniformSignedIngress.State} {C : Nat}
    (H : ChargedSegment (ConductorUniformSignedIngress.stepping true) s z [] C) (Z : emitted z=true) :
    ChargedSegment (tick pause) (.second s a) (secondAfter a z) [] (C+1) :=
  relay (ConductorUniformSignedIngress.stepping true) (tick pause) (.second · a) (secondAfter a) emitted
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H) H Z

private theorem betweenRelay (pause : Bool) (s : Meta) (a : Pair) (b : BlankPair)
    {x z : ConductorUniformSignedIngress.Reset.State} {C : Nat}
    (H : ChargedSegment ConductorUniformSignedIngress.Reset.tick x z [] C) (Z : resetDone z=true) :
    ChargedSegment (tick pause) (.between s x a b) (.second ((reopen s z).arm b) a) [] (C+1) :=
  relay ConductorUniformSignedIngress.Reset.tick (tick pause) (.between s · a b) (fun d => .second ((reopen s d).arm b) a) resetDone
    (by intro t h; simp [ConductorUniformSignedIngress.Reset.tick,of_decide_eq_true h])
    (by intro t h; simp [tick,of_decide_eq_false h])
    (by intro t h; simp [tick,of_decide_eq_true h]) H Z

private theorem finishRelay (pause : Bool) (s : Meta) (p : Ports) {x z : ConductorUniformSignedIngress.Reset.State} {C : Nat}
    (H : ChargedSegment ConductorUniformSignedIngress.Reset.tick x z [] C) (Z : resetDone z=true) :
    ChargedSegment (tick pause) (.finish s x p) (.ready (reopen s z) p) [] (C+1) :=
  relay ConductorUniformSignedIngress.Reset.tick (tick pause) (.finish s · p) (fun d => .ready (reopen s d) p) resetDone
    (by intro t h; simp [ConductorUniformSignedIngress.Reset.tick,of_decide_eq_true h])
    (by intro t h; simp [tick,of_decide_eq_false h])
    (by intro t h; simp [tick,of_decide_eq_true h]) H Z

def after (past rest : List ConductorUniformSignedIngress.Token) (f : ConductorUniformSignedIngress.Field) : ConductorUniformSignedIngress.Cursor :=
  ⟨.endField::((canonicalBits f.width f.magnitude).map .bit++ .sign f.negative::past),rest⟩

def residual (q : Nat) (f : ConductorUniformSignedIngress.Field) : Nat :=
  ConductorSignedCoefficientTape.value q f.magnitude f.negative

def Ports.ofFields (n q : Nat) (b : Blanks) (f g : ConductorUniformSignedIngress.Field) : Ports :=
  ⟨⟨⟨b.a.left,canonicalBits n (residual q f)⟩,⟨b.a.right,canonicalBits n (residual q f)⟩⟩,
    ⟨⟨b.b.left,canonicalBits n (residual q g)⟩,⟨b.b.right,canonicalBits n (residual q g)⟩⟩⟩

def mount (n q : Nat) (tail : List Cell) (c : ConductorUniformSignedIngress.Cursor) (sp mp ql qr : List Bool) : Source :=
  ⟨⟨c,sp,mp,ql,qr⟩,ConductorUniformSignedIngress.zeroCore n q tail⟩

def afterPair (n q : Nat) (tail : List Cell) (past rest : List ConductorUniformSignedIngress.Token) (f g : ConductorUniformSignedIngress.Field)
    (sp mp ql qr o₀ o₁ : List Bool) : Source :=
  let c := after (after past (g.encode++rest) f).past rest g
  mount n q tail c (g.negative::f.negative::sp)
    (canonicalBits g.width g.magnitude++(canonicalBits f.width f.magnitude++mp))
    (o₁.reverse++(o₀.reverse++ql)) (o₁.reverse++(o₀.reverse++qr))

def pairCost (n w z : Nat) := (ConductorUniformSignedIngress.emitCost n w+1)+(ConductorUniformSignedIngress.Reset.cost n+1)+(ConductorUniformSignedIngress.emitCost n z+1)+(ConductorUniformSignedIngress.Reset.cost n+1)

/-- A tagged coefficient pair reaches the four *actual* affine input
heads. Both reductions use the same physical modulus workspace and the
same sign, magnitude, and auxiliary quotient heads. The second raw
field starts after the first residue, not from a host-mounted copy;
a later raw field has not been read. -/
theorem load_pair (pause : Bool) (n q : Nat) (tail : List Cell) (past rest : List ConductorUniformSignedIngress.Token) (f g : ConductorUniformSignedIngress.Field)
    (sp mp ql qr : List Bool) (b : Blanks) (hq : q<2^n) (qp : 0<q) :
    ∃ o₀ o₁ : List Bool, o₀.length=f.width ∧ o₁.length=g.width ∧
      ChargedSegment (tick pause) (start (mount n q tail ⟨past,f.encode++(g.encode++rest)⟩ sp mp ql qr) b)
        (.ready (afterPair n q tail past rest f g sp mp ql qr o₀ o₁) (Ports.ofFields n q b f g)) []
        (pairCost n f.width g.width) := by
  let rest₀ := g.encode++rest
  let c₀ := after past rest₀ f
  let z : ConductorUniformSignedIngress.Reset.State := ⟨.ready,[.start],(encode n 0 0 q).map .raw++ .stop::tail⟩
  let p := Ports.ofFields n q b f g
  obtain ⟨o₀,row₀,ok₀,W₀,Q₀,E₀⟩ := ConductorUniformSignedIngress.acquire_field true n f.width q f.magnitude f.negative tail sp mp
    ⟨ql,qr,b.a.left,b.a.right⟩ past rest₀ hq f.fits qp
  let s₀ : Meta := ⟨c₀,f.negative::sp,canonicalBits f.width f.magnitude++mp,o₀.reverse++ql,o₀.reverse++qr⟩
  let d₀ : ConductorUniformSignedIngress.Reset.State := ⟨.forward,[.start],row₀.map .raw++ .stop::tail⟩
  let source₁ := reopen s₀ z
  have P₀ := firstRelay pause b.b E₀ rfl
  have B₀ : ChargedSegment ConductorUniformSignedIngress.Reset.tick d₀ z [] (ConductorUniformSignedIngress.Reset.cost n) :=
    ⟨_,Nat.le_refl _,ConductorUniformSignedIngress.Reset.reuse n q row₀ tail W₀ Q₀⟩
  have R₀ := betweenRelay pause s₀ p.a b.b B₀ rfl
  obtain ⟨o₁,row₁,ok₁,W₁,Q₁,E₁⟩ := ConductorUniformSignedIngress.acquire_field true n g.width q g.magnitude g.negative tail
    s₀.sign s₀.magnitude ⟨s₀.quotientL,s₀.quotientR,b.b.left,b.b.right⟩ c₀.past rest hq g.fits qp
  let s₁ := (afterPair n q tail past rest f g sp mp ql qr o₀ o₁).history
  let d₁ : ConductorUniformSignedIngress.Reset.State := ⟨.forward,[.start],row₁.map .raw++ .stop::tail⟩
  have P₁ := secondRelay pause p.a E₁ rfl
  have B₁ : ChargedSegment ConductorUniformSignedIngress.Reset.tick d₁ z [] (ConductorUniformSignedIngress.Reset.cost n) :=
    ⟨_,Nat.le_refl _,ConductorUniformSignedIngress.Reset.reuse n q row₁ tail W₁ Q₁⟩
  have R₁ := finishRelay pause s₁ p B₁ rfl
  have P : ChargedSegment (tick pause) (start (mount n q tail ⟨past,f.encode++(g.encode++rest)⟩ sp mp ql qr) b)
      (.between s₀ d₀ p.a b.b) [] (ConductorUniformSignedIngress.emitCost n f.width+1) := by
    first
    | exact P₀
    | simpa [start,mount,Source.arm,ConductorUniformSignedIngress.Field.encode,firstAfter,capture,rewindRows,
        s₀,d₀,p,Ports.ofFields,after,residual,c₀,rest₀] using P₀
  have S : ChargedSegment (tick pause) (.second (source₁.arm b.b) p.a) (.finish s₁ d₁ p) [] (ConductorUniformSignedIngress.emitCost n g.width+1) := by
    change ChargedSegment (tick pause)
      (.second (.await ⟨c₀.past,g.encode++rest⟩ (ConductorUniformSignedIngress.zeroCore n q tail) s₀.sign s₀.magnitude
        ⟨s₀.quotientL,s₀.quotientR,b.b.left,b.b.right⟩) p.a) (.finish s₁ d₁ p) [] _
    exact P₁
  exact ⟨o₀,o₁,ok₀,ok₁,((P.join R₀).join S).join R₁⟩

def atWords (b : Blanks) (a₀ a₁ b₀ b₁ : List Bool) : Ports :=
  ⟨⟨⟨b.a.left,a₀⟩,⟨b.a.right,a₁⟩⟩,⟨⟨b.b.left,b₀⟩,⟨b.b.right,b₁⟩⟩⟩
def behind (b : Blanks) (a₀ a₁ b₀ b₁ : List Bool) : Blanks :=
  ⟨⟨a₀.reverse++b.a.left,a₁.reverse++b.a.right⟩,⟨b₀.reverse++b.b.left,b₁.reverse++b.b.right⟩⟩

private theorem drain (s : Source) (p : Blanks) (xs ys zs ws : List Bool)
    (Y : ys.length=xs.length) (Z : zs.length=xs.length) (W : ws.length=xs.length) :
    execute (tick false) (xs.length+1) (.recycle s (atWords p xs ys zs ws)) =
      (start s (behind p xs ys zs ws),[]) := by
  induction xs generalizing p ys zs ws with
  | nil =>
    have y : ys=[] := List.length_eq_zero_iff.mp Y
    have z : zs=[] := List.length_eq_zero_iff.mp Z
    have w : ws=[] := List.length_eq_zero_iff.mp W
    subst ys zs ws
    cases p with | mk a b => cases a; cases b; rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at Y
    | cons y ys =>
      cases zs with
      | nil => simp at Z
      | cons z zs =>
        cases ws with
        | nil => simp at W
        | cons w ws =>
          let p' : Blanks := ⟨⟨x::p.a.left,y::p.a.right⟩,⟨z::p.b.left,w::p.b.right⟩⟩
          have E : tick false (.recycle s (atWords p (x::xs) (y::ys) (z::zs) (w::ws))) =
              (.recycle s (atWords p' xs ys zs ws),[]) := rfl
          rw [List.length_cons,execute.eq_2,E]
          change execute (tick false) (xs.length+1) (.recycle s (atWords p' xs ys zs ws)) = _
          rw [ih p' ys zs ws (by simpa using Y) (by simpa using Z) (by simpa using W)]
          simp [behind,p',List.reverse_cons,List.append_assoc]

/-- When the four ports are released unchanged, moving all four heads
past their words re-arms the exact same physical blank positions for
the next packet. This does not claim the affine evaluator performs
that release or reclaims its own arithmetic workspace. -/
theorem release (s : Source) (p : Blanks) (xs ys zs ws : List Bool) (n : Nat)
    (X : xs.length=n) (Y : ys.length=n) (Z : zs.length=n) (W : ws.length=n) :
    ChargedSegment (tick false) (.ready s (atWords p xs ys zs ws))
      (start s (behind p xs ys zs ws)) [] (n+2) := by
  have E := drain s p xs ys zs ws (Y.trans X.symm) (Z.trans X.symm) (W.trans X.symm)
  rw [X] at E
  have T : tick false (.ready s (atWords p xs ys zs ws))=(.recycle s (atWords p xs ys zs ws),[]) := rfl
  exact ⟨n+2,Nat.le_refl _,by rw [execute.eq_2,T]; exact E⟩

/-- Give up sole control of the four current words. The same source
framing and claimed scratch are retained, but this controller does not
pretend that an evaluator's mutable ports are released unchanged. -/
inductive Running where
  | loading (front : State) (coeffs : CoefficientPorts) (banks : ConductorLiveAccumulation.Banks)
  | arithmetic (live : ConductorLiveAccumulation.State) (source : Source)

def Ports.attach (p : Ports) (e : CoefficientPorts) : ConductorFixedScalarTape.State :=
  e.attach p.a.left p.a.right p.b.left p.b.right

def runTick : Running → Running × List Bool
  | .loading (.ready s p) coeffs banks => (.arithmetic (.eval (p.attach coeffs) banks) s,[])
  | .loading st coeffs banks => (.loading (tick true st).1 coeffs banks,[])
  | .arithmetic live s =>
    let t := ConductorLiveAccumulation.tick live
    (.arithmetic t.1 s,t.2)

private def ready : State → Bool
  | .ready _ _ => true
  | _ => false
private def handoff (coeffs : CoefficientPorts) (banks : ConductorLiveAccumulation.Banks) : State → Running
  | .ready s p => .arithmetic (.eval (p.attach coeffs) banks) s
  | st => .loading st coeffs banks

private theorem relayPacket {a : State} {C : Nat} (s : Source) (p : Ports) (coeffs : CoefficientPorts)
    (banks : ConductorLiveAccumulation.Banks) (H : ChargedSegment (tick true) a (.ready s p) [] C) :
    ChargedSegment runTick (.loading a coeffs banks) (.arithmetic (.eval (p.attach coeffs) banks) s) [] (C+1) :=
  relay (tick true) runTick (.loading · coeffs banks) (handoff coeffs banks) ready
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H) H rfl

private theorem liftArith (s : Source) (a : ConductorLiveAccumulation.State) (n : Nat) :
    execute runTick n (.arithmetic a s) =
      let t := execute ConductorLiveAccumulation.tick n a
      (.arithmetic t.1 s,t.2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,runTick,ih]

private theorem relayArith (s : Source) {a z : ConductorLiveAccumulation.State} {C : Nat}
    (H : ChargedSegment ConductorLiveAccumulation.tick a z [] C) :
    ChargedSegment runTick (.arithmetic a s) (.arithmetic z s) [] C := by
  obtain ⟨k,h,E⟩ := H
  exact ⟨k,h,by rw [liftArith,E]⟩

private theorem residual_lt (q : Nat) (f : ConductorUniformSignedIngress.Field) (qp : 0<q) : residual q f < q := by
  have H := Nat.mod_lt f.magnitude qp
  dsimp [residual,ConductorSignedCoefficientTape.value]
  split
  · rename_i h
    have H' : f.magnitude%q ≠ 0 := by
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.2
    omega
  · exact H

/-- From two literal signed tagged fields to the actual powered affine
outputs and then both existing resident accumulators. The routed words
are the actual heads authored by the signed remainder machine. The
caller still supplies the named split-root, exponent and affine/power
work ports, and must handle their post-evaluation reclaim. No further
raw token is consumed, no other accumulation bank is supplied, and
there is no appeal to a host arithmetic callback. -/
theorem tagged_to_live_accumulation (L R : Lane) (l r : ConductorLiveAccumulation.Layout)
    (n q x y a₀ a₁ : Nat) (neg : Bool) (bs lp rp : List Bool)
    (tail : List Cell) (past rest : List ConductorUniformSignedIngress.Token) (f g : ConductorUniformSignedIngress.Field)
    (sp mp ql qr : List Bool) (hq : q<2^n) (qbig : 1<q) (hx : x<q) (hy : y<q) (h₀ : a₀<q) (h₁ : a₁<q) :
    let a := residual q f
    let b := residual q g
    let X := ((a+(if neg then y else x)*b)%q)^(ResultReissue.exponentFold bs 0)%q
    let Y := ((a+(if neg then x else y)*b)%q)^(ResultReissue.exponentFold bs 0)%q
    let blanks : Blanks := ⟨⟨L.accPast,R.accPast⟩,⟨L.coeffPast,R.coeffPast⟩⟩
    let old := start (mount n q tail ⟨past,f.encode++(g.encode++rest)⟩ sp mp ql qr) blanks
    let banks : ConductorLiveAccumulation.Banks := ⟨l.frame n q a₀ lp,r.frame n q a₁ rp⟩
    ∃ (o₀ o₁ : List Bool) (l' r' : ConductorLiveAccumulation.Layout) (s : ConductorLiveAccumulation.Receipt),
      l'.companion<q ∧ r'.companion<q ∧ s.left.word.rest=canonicalBits n X ∧ s.right.word.rest=canonicalBits n Y ∧
      l'.multiplierPast=(canonicalBits n X).reverse++l.multiplierPast ∧
      r'.multiplierPast=(canonicalBits n Y).reverse++r.multiplierPast ∧
      ChargedSegment runTick (.loading old (ConductorFixedScalarTape.coefficientPorts L R n q x y neg bs) banks)
        (.arithmetic (.ready ⟨l'.frame n q ((a₀*X)%q) lp,r'.frame n q ((a₁*Y)%q) rp⟩ s)
          (afterPair n q tail past rest f g sp mp ql qr o₀ o₁)) []
        ((pairCost n f.width g.width+1)+ConductorLiveAccumulation.applyCost n (ConductorFixedScalarTape.cost n bs)) := by
  let blanks : Blanks := ⟨⟨L.accPast,R.accPast⟩,⟨L.coeffPast,R.coeffPast⟩⟩
  let ports := Ports.ofFields n q blanks f g
  let coeffs := ConductorFixedScalarTape.coefficientPorts L R n q x y neg bs
  let banks : ConductorLiveAccumulation.Banks := ⟨l.frame n q a₀ lp,r.frame n q a₁ rp⟩
  have qp : 0<q := by omega
  obtain ⟨o₀,o₁,_,_,E⟩ := load_pair true n q tail past rest f g sp mp ql qr blanks hq qp
  let source := afterPair n q tail past rest f g sp mp ql qr o₀ o₁
  have F := relayPacket source ports coeffs banks E
  obtain ⟨l',r',s,hl,hr,X,Y,PL,PR,G⟩ := ConductorLiveAccumulation.signed_packet_reuses L R l r n q
    (residual q f) (residual q g) x y a₀ a₁ neg bs lp rp ports.a.left ports.a.right ports.b.left ports.b.right
    rfl rfl rfl rfl hq qbig (residual_lt q f qp) (residual_lt q g qp) hx hy h₀ h₁
  exact ⟨o₀,o₁,l',r',s,hl,hr,X,Y,PL,PR,F.join (relayArith source G)⟩

end PrimeFieldTapeLedger.ReducedAddTape.ConductorAffineIngress
