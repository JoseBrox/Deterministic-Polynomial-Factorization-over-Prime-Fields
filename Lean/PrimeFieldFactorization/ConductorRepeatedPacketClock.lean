import PrimeFieldFactorization.ConductorAffineRepeat
import PrimeFieldFactorization.ConductorPowerReclaim

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorRepeatedPacketClock
open ConductorScalarSymbolTape (Snap)
open ConductorFixedScalarTape (Saved AffineHeld ReadyPower affineSlot clearAffine)

abbrev Masters := ConductorAffineRepeat.Masters
abbrev Source := ConductorAffineIngress.Source
abbrev ExpCursor := ConductorPowerReclaim.Cursor
abbrev Banks := ConductorLiveAccumulation.Banks
abbrev Product := ConductorLiveAccumulation.Product

inductive Command where | packet (negative : Bool) | stop
  deriving DecidableEq
structure Commands where
  past : List Command
  rest : List Command

/-- The living boundary after a packet. Affine result slots are holes:
their actual heads are the base slots of the two powered frames. -/
structure Carry where
  masters : Masters
  source : Source
  affine : Saved
  left : Snap
  right : Snap
  banks : Banks
  expL : ExpCursor
  expR : ExpCursor
  commands : Commands

structure Active where
  negative : Bool
  commands : Commands
  banks : Banks
structure Archive where
  masters : Masters
  source : Source
  affine : Saved
  commands : Commands
structure Return where
  archive : Archive
  expL : ExpCursor
  expR : ExpCursor

private def orient (m : Masters) (neg : Bool) : Masters :=
  if neg then ⟨m.right,m.left⟩ else m
private theorem orient_twice (m : Masters) (b : Bool) : orient (orient m b) b=m := by
  cases b <;> cases m <;> rfl

private def noBase (s : Snap) : Snap := {s with base := ⟨[],[]⟩}
private def noResult (s : Snap) : Snap := {s with frame := clearAffine s.frame}
private theorem restore (s : Snap) : (noResult s).place s.word=s := by
  rcases s with ⟨⟨r,⟨a,b,c⟩,m,k,l,d⟩,u,v⟩
  cases r <;> rfl

inductive State where
  | ready (c : Carry)
  | affine (s : ConductorAffineRepeat.State) (l r : Snap) (eL eR : ExpCursor) (k : Active)
  | powerL (l r : ConductorPowerReclaim.State) (b : Banks) (a : Archive)
  | powerR (l : Snap) (eL : ExpCursor) (r : ConductorPowerReclaim.State) (b : Banks) (a : Archive)
  | productL (l : Product) (r : CycleFrame) (lHole rPower : Snap) (p : Return)
  | productR (l : CycleFrame) (r : Product) (lPower rHole : Snap) (p : Return)
  | stopped (c : Carry)

private def launch (c : Carry) (neg : Bool) (remaining : List Command) : State :=
  .affine (ConductorAffineRepeat.start c.source c.affine c.left.base c.right.base (orient c.masters neg))
    (noBase c.left) (noBase c.right) c.expL c.expR
    ⟨neg,⟨.packet neg::c.commands.past,remaining⟩,c.banks⟩

private def afterAffine (l r : Snap) (eL eR : ExpCursor) (k : Active) : ConductorAffineRepeat.State → State
  | .done a b m s => .powerL (ConductorPowerReclaim.start l (affineSlot a) eL)
      (ConductorPowerReclaim.start r (affineSlot b) eR) k.banks
      ⟨orient m k.negative,s,⟨clearAffine a,clearAffine b⟩,k.commands⟩
  | s => .affine s l r eL eR k

private def afterPowerL (r : ConductorPowerReclaim.State) (b : Banks) (a : Archive) : ConductorPowerReclaim.State → State
  | .done l eL _ => .powerR l eL r b a
  | l => .powerL l r b a
private def afterPowerR (l : Snap) (eL : ExpCursor) (b : Banks) (a : Archive) : ConductorPowerReclaim.State → State
  | .done r eR _ => .productL (.start b.left l.word) b.right (noResult l) r ⟨a,eL,eR⟩
  | r => .powerR l eL r b a
private def afterProductL (r : CycleFrame) (lHole rPower : Snap) (p : Return) : Product → State
  | .done l word => .productR l (.start r rPower.word) (lHole.place word) (noResult rPower) p
  | l => .productL l r lHole rPower p
private def afterProductR (l : CycleFrame) (lPower rHole : Snap) (p : Return) : Product → State
  | .done r word => .ready ⟨p.archive.masters,p.archive.source,p.archive.affine,lPower,rHole.place word,
      ⟨l,r⟩,p.expL,p.expR,p.archive.commands⟩
  | r => .productR l r lPower rHole p

/-- A single finite control for repeatable tagged packets. The actual
command reads the sign. Old bases move only to affine reclaim; new
bases move only to their resident power banks. Powered words are lent
one at a time to the old resident accumulators and returned to their
same owning result cursors. No phase remounts a mathematical value. -/
def tick : State → State × List Bool
  | .ready c =>
    match c.commands.rest with
    | .packet neg::cs => (launch c neg cs,[])
    | .stop::cs => (.stopped {c with commands := ⟨.stop::c.commands.past,cs⟩},[])
    | [] => (.ready c,[])
  | .affine (s@(.done _ _ _ _)) l r eL eR k => (afterAffine l r eL eR k s,[])
  | .affine s l r eL eR k => (.affine (ConductorAffineRepeat.tick s).1 l r eL eR k,[])
  | .powerL (l@(.done _ _ _)) r b a => (afterPowerL r b a l,[])
  | .powerL l r b a => (.powerL (ConductorPowerReclaim.tick l).1 r b a,[])
  | .powerR l eL (r@(.done _ _ _)) b a => (afterPowerR l eL b a r,[])
  | .powerR l eL r b a => (.powerR l eL (ConductorPowerReclaim.tick r).1 b a,[])
  | .productL (l@(.done _ _)) r u v p => (afterProductL r u v p l,[])
  | .productL l r u v p => (.productL (ConductorLiveAccumulation.productTick l).1 r u v p,[])
  | .productR l (r@(.done _ _)) u v p => (afterProductR l u v p r,[])
  | .productR l r u v p => (.productR l (ConductorLiveAccumulation.productTick r).1 u v p,[])
  | s@(.stopped _) => (s,[])

private def affineDone : ConductorAffineRepeat.State → Bool
  | .done _ _ _ _ => true
  | _ => false
private def powerDone : ConductorPowerReclaim.State → Bool
  | .done _ _ _ => true
  | _ => false
private def productDone : Product → Bool
  | .done _ _ => true
  | _ => false

private theorem relay {X : Type} (f : X → X × List Bool) (init stop : X → State) (done : X → Bool)
    (idle : ∀ a, done a=true → f a=(a,[]))
    (go : ∀ a, done a=false → tick (init a)=(init (f a).1,[]))
    (fin : ∀ a, done a=true → tick (init a)=(stop a,[]))
    {a z : X} {C : Nat} (H : ChargedSegment f a z [] C) (Z : done z=true) :
    ChargedSegment tick (init a) (stop z) [] (C+1) := by
  obtain ⟨n,hn,E⟩ := H
  have run (a z : X) (n : Nat) (E : (execute f n a).1=z) (Z : done z=true) :
      ChargedSegment tick (init a) (stop z) [] (n+1) := by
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
        obtain ⟨j,hj,F⟩ := ih _ N
        exact ⟨j+1,by omega,by simp only [execute.eq_2,go a K,F,List.nil_append]⟩
  obtain ⟨k,hk,F⟩ := run a z n (congrArg Prod.fst E) Z
  exact ⟨k,by omega,F⟩

structure Packet where
  negative : Bool
  a : ConductorUniformSignedIngress.Field
  b : ConductorUniformSignedIngress.Field
  exponent : List Bool

def Packet.leftRoot (p : Packet) (x y : Nat) := if p.negative then y else x
def Packet.rightRoot (p : Packet) (x y : Nat) := if p.negative then x else y

def Packet.affineValue (p : Packet) (q root : Nat) :=
  (ConductorAffineIngress.residual q p.a + root*ConductorAffineIngress.residual q p.b)%q

def Packet.factor (p : Packet) (q root : Nat) :=
  (p.affineValue q root)^(ResultReissue.exponentFold p.exponent 0)%q

def Packet.update (p : Packet) (q x y : Nat) (acc : Nat × Nat) : Nat × Nat :=
  ((acc.1*p.factor q (p.leftRoot x y))%q,(acc.2*p.factor q (p.rightRoot x y))%q)

structure Tails where
  raw : List ConductorUniformSignedIngress.Token
  left : List ConductorPowerReclaim.Token
  right : List ConductorPowerReclaim.Token
  commands : List Command

def Tails.push (rest : Tails) (p : Packet) : Tails :=
  ⟨p.a.encode++(p.b.encode++rest.raw),p.exponent.map .bit++ .close::rest.left,
    p.exponent.map .bit++ .close::rest.right,.packet p.negative::rest.commands⟩

def Framed (c : Carry) (t : Tails) : Prop :=
  c.source.history.cursor.rest=t.raw ∧ c.expL.rest=t.left ∧ c.expR.rest=t.right ∧ c.commands.rest=t.commands

/-- A repeatable physical layout. Both held bases actually belong to
the affine frames; the owned arithmetic banks are not witnesses for
newly mounted replacement frames. The original modulus archives are
parameters of the invariant, unchanged after each update. -/
structure Stable (c : Carry) (n q x y : Nat) (acc : Nat × Nat)
    (tail : List Cell) (pmL pmR : List Bool) : Prop where
  raw : c.source.core=ConductorUniformSignedIngress.zeroCore n q tail
  rootL : c.masters.left.rest=canonicalBits n x
  rootR : c.masters.right.rest=canonicalBits n y
  affL : AffineHeld c.affine.left c.left.base n q
  affR : AffineHeld c.affine.right c.right.base n q
  powL : ReadyPower c.left n q
  powR : ReadyPower c.right n q
  bankL : ∃ l : ConductorLiveAccumulation.Layout, l.companion<q ∧ c.banks.left=l.frame n q acc.1 pmL
  bankR : ∃ r : ConductorLiveAccumulation.Layout, r.companion<q ∧ c.banks.right=r.frame n q acc.2 pmR

private theorem source_mounted (s : Source) (n q : Nat) (tail : List Cell)
    (bits : List ConductorUniformSignedIngress.Token) (C : s.core=ConductorUniformSignedIngress.zeroCore n q tail)
    (B : s.history.cursor.rest=bits) :
    s=ConductorAffineIngress.mount n q tail ⟨s.history.cursor.past,bits⟩ s.history.sign s.history.magnitude
      s.history.quotientL s.history.quotientR := by
  rcases s with ⟨⟨⟨p,raw⟩,sp,mp,ql,qr⟩,core⟩
  change core=ConductorUniformSignedIngress.zeroCore n q tail at C
  change raw=bits at B
  cases C
  cases B
  rfl

private theorem exponent_mounted (e : ExpCursor) (r : List ConductorPowerReclaim.Token) (H : e.rest=r) :
    e=⟨e.past,r⟩ := by cases e; cases H; rfl

def cost (n : Nat) (p : Packet) :=
  1+(ConductorAffineRepeat.cost n p.a.width p.b.width+1)+
    (ConductorPowerReclaim.cost n p.exponent+1)+(ConductorPowerReclaim.cost n p.exponent+1)+
    (ConductorLiveAccumulation.productCost n+1)+(ConductorLiveAccumulation.productCost n+1)

/-- One complete next tagged packet on one shared transition clock.
Every phase is a certified trace of the existing executable subsystem.
The postcondition is the same repeatable held-base/bank invariant,
not a fresh mounting certificate for another copy of the machine. -/
theorem advance (c : Carry) (p : Packet) (rest : Tails) (n q x y : Nat) (acc : Nat × Nat)
    (tail : List Cell) (pmL pmR : List Bool)
    (S : Stable c n q x y acc tail pmL pmR) (F : Framed c (rest.push p))
    (hq : q<2^n) (qbig : 1<q) (hx : x<q) (hy : y<q) (ha : acc.1<q) (hb : acc.2<q) :
    ∃ d : Carry, Stable d n q x y (p.update q x y acc) tail pmL pmR ∧ Framed d rest ∧
      d.masters=c.masters ∧ d.commands.past=.packet p.negative::c.commands.past ∧
      d.left.exponent.past=p.exponent.reverse++c.left.exponent.past ∧
      d.right.exponent.past=p.exponent.reverse++c.right.exponent.past ∧
      ChargedSegment tick (.ready c) (.ready d) [] (cost n p) := by
  obtain ⟨CR,CL,CE,CC⟩ := F
  have C : c.commands.rest=.packet p.negative::rest.commands := CC
  let cmd : Commands := ⟨.packet p.negative::c.commands.past,rest.commands⟩
  let k : Active := ⟨p.negative,cmd,c.banks⟩
  let roots := orient c.masters p.negative
  let oldL := noBase c.left
  let oldR := noBase c.right
  let A := p.affineValue q (p.leftRoot x y)
  let B := p.affineValue q (p.rightRoot x y)
  let X := p.factor q (p.leftRoot x y)
  let Y := p.factor q (p.rightRoot x y)
  have qp : 0<q := by omega
  have rootL : roots.left.rest=canonicalBits n (p.leftRoot x y) := by
    cases N : p.negative
    · simpa [roots,orient,Packet.leftRoot,N] using S.rootL
    · simpa [roots,orient,Packet.leftRoot,N] using S.rootR
  have rootR : roots.right.rest=canonicalBits n (p.rightRoot x y) := by
    cases N : p.negative
    · simpa [roots,orient,Packet.rightRoot,N] using S.rootR
    · simpa [roots,orient,Packet.rightRoot,N] using S.rootL
  have hx' : p.leftRoot x y<q := by cases N : p.negative <;> simp [Packet.leftRoot,N,hx,hy]
  have hy' : p.rightRoot x y<q := by cases N : p.negative <;> simp [Packet.rightRoot,N,hx,hy]
  let af := ConductorAffineRepeat.start c.source c.affine c.left.base c.right.base roots
  have launchTick : tick (.ready c)=(launch c p.negative rest.commands,[]) := by simp only [tick,C]
  have E₀ : execute tick 1 (.ready c)=(launch c p.negative rest.commands,[]) := by
    simp only [execute.eq_2,launchTick,execute.eq_1,List.nil_append]
  have T₀ : ChargedSegment tick (.ready c) (.affine af oldL oldR c.expL c.expR k) [] 1 :=
    ⟨1,Nat.le_refl _,E₀⟩
  let h := c.source.history
  obtain ⟨a,b,o₀,o₁,AL,BR,AH,BH,U⟩ := ConductorAffineRepeat.next_pair c.affine c.left.base c.right.base roots
    n q (p.leftRoot x y) (p.rightRoot x y) tail h.cursor.past rest.raw p.a p.b h.sign h.magnitude
    h.quotientL h.quotientR S.affL S.affR rootL rootR hq hx' hy'
  have CM := source_mounted c.source n q tail (p.a.encode++(p.b.encode++rest.raw)) S.raw CR
  rw [← CM] at U
  let src := ConductorAffineIngress.afterPair n q tail h.cursor.past rest.raw p.a p.b h.sign h.magnitude
    h.quotientL h.quotientR o₀ o₁
  let archive : Archive := ⟨c.masters,src,⟨clearAffine a,clearAffine b⟩,cmd⟩
  let pL := ConductorPowerReclaim.start oldL (affineSlot a) c.expL
  let pR := ConductorPowerReclaim.start oldR (affineSlot b) c.expR
  have U₀ := relay ConductorAffineRepeat.tick (.affine · oldL oldR c.expL c.expR k)
    (afterAffine oldL oldR c.expL c.expR k) affineDone
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h) U rfl
  have T₁ : ChargedSegment tick (.affine af oldL oldR c.expL c.expR k)
      (.powerL pL pR c.banks archive) [] (ConductorAffineRepeat.cost n p.a.width p.b.width+1) := by
    simpa only [afterAffine,k,roots,orient_twice,archive,pL,pR,af,src,h] using U₀
  obtain ⟨u,uReady,uVal,uBase,uExp,V⟩ := ConductorPowerReclaim.restart_power oldL n q A (affineSlot a)
    c.expL.past rest.left p.exponent S.powL AL hq qbig (Nat.mod_lt _ qp)
  obtain ⟨v,vReady,vVal,vBase,vExp,W⟩ := ConductorPowerReclaim.restart_power oldR n q B (affineSlot b)
    c.expR.past rest.right p.exponent S.powR BR hq qbig (Nat.mod_lt _ qp)
  have XL := exponent_mounted c.expL (p.exponent.map .bit++ .close::rest.left) CL
  have XR := exponent_mounted c.expR (p.exponent.map .bit++ .close::rest.right) CE
  rw [← XL] at V
  rw [← XR] at W
  let el : ExpCursor := ⟨.close::((p.exponent.map .bit).reverse++c.expL.past),rest.left⟩
  let er : ExpCursor := ⟨.close::((p.exponent.map .bit).reverse++c.expR.past),rest.right⟩
  let changeBack : Return := ⟨archive,el,er⟩
  have T₂ : ChargedSegment tick (.powerL pL pR c.banks archive) (.powerR u el pR c.banks archive)
      [] (ConductorPowerReclaim.cost n p.exponent+1) :=
    relay ConductorPowerReclaim.tick (.powerL · pR c.banks archive) (afterPowerL pR c.banks archive) powerDone
      (by intro w h; cases w <;> first | rfl | cases h)
      (by intro w h; cases w <;> first | rfl | cases h)
      (by intro w h; cases w <;> first | rfl | cases h) V rfl
  have T₃ : ChargedSegment tick (.powerR u el pR c.banks archive)
      (.productL (.start c.banks.left u.word) c.banks.right (noResult u) v changeBack)
      [] (ConductorPowerReclaim.cost n p.exponent+1) :=
    relay ConductorPowerReclaim.tick (.powerR u el · c.banks archive) (afterPowerR u el c.banks archive) powerDone
      (by intro w h; cases w <;> first | rfl | cases h)
      (by intro w h; cases w <;> first | rfl | cases h)
      (by intro w h; cases w <;> first | rfl | cases h) W rfl
  obtain ⟨bl,_,blEq⟩ := S.bankL
  obtain ⟨br,_,brEq⟩ := S.bankR
  obtain ⟨nl,nL,_,H⟩ := ConductorLiveAccumulation.product_reuses bl n q acc.1 X pmL u.word
    hq ha (Nat.mod_lt _ qp) uVal
  obtain ⟨nr,nR,_,J⟩ := ConductorLiveAccumulation.product_reuses br n q acc.2 Y pmR v.word
    hq hb (Nat.mod_lt _ qp) vVal
  rw [← blEq] at H
  rw [← brEq] at J
  let bl' := nl.frame n q ((acc.1*X)%q) pmL
  let br' := nr.frame n q ((acc.2*Y)%q) pmR
  have K₀ := relay ConductorLiveAccumulation.productTick (.productL · c.banks.right (noResult u) v changeBack)
    (afterProductL c.banks.right (noResult u) v changeBack) productDone
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h) H rfl
  have T₄ : ChargedSegment tick (.productL (.start c.banks.left u.word) c.banks.right (noResult u) v changeBack)
      (.productR bl' (.start c.banks.right v.word) u (noResult v) changeBack)
      [] (ConductorLiveAccumulation.productCost n+1) := by
    simpa only [afterProductL,bl',restore] using K₀
  let d : Carry := ⟨c.masters,src,archive.affine,u,v,⟨bl',br'⟩,el,er,cmd⟩
  have K₁ := relay ConductorLiveAccumulation.productTick (.productR bl' · u (noResult v) changeBack)
    (afterProductR bl' u (noResult v) changeBack) productDone
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h) J rfl
  have T₅ : ChargedSegment tick (.productR bl' (.start c.banks.right v.word) u (noResult v) changeBack)
      (.ready d) [] (ConductorLiveAccumulation.productCost n+1) := by
    simpa only [afterProductR,d,br',changeBack,archive,restore] using K₁
  have D : Stable d n q x y (p.update q x y acc) tail pmL pmR :=
    ⟨rfl,S.rootL,S.rootR,⟨a,AH,rfl,uBase⟩,⟨b,BH,rfl,vBase⟩,uReady,vReady,⟨nl,nL,rfl⟩,⟨nr,nR,rfl⟩⟩
  have eL : d.left.exponent.past=p.exponent.reverse++c.left.exponent.past := congrArg WordHead.past uExp
  have eR : d.right.exponent.past=p.exponent.reverse++c.right.exponent.past := congrArg WordHead.past vExp
  exact ⟨d,D,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,eL,eR,(((((T₀.join T₁).join T₂).join T₃).join T₄).join T₅)⟩

def Tails.stream (rest : Tails) : List Packet → Tails
  | [] => rest
  | p::ps => (rest.stream ps).push p

def fold (q x y : Nat) : List Packet → Nat × Nat → Nat × Nat
  | [],a => a
  | p::ps,a => fold q x y ps (p.update q x y a)

def streamCost (n : Nat) : List Packet → Nat
  | [] => 0
  | p::ps => cost n p+streamCost n ps

/-- The same controller repeats for arbitrary finite well-framed input,
including a third packet, without adding a bank or wrapping another
caller-mounted affine evaluator. At the endpoint the entire untouched
suffix lies on the same four input cursors, and the same masters are live. -/
theorem run_stream (c : Carry) (ps : List Packet) (rest : Tails) (n q x y : Nat) (acc : Nat × Nat)
    (tail : List Cell) (pmL pmR : List Bool)
    (S : Stable c n q x y acc tail pmL pmR) (F : Framed c (rest.stream ps))
    (hq : q<2^n) (qbig : 1<q) (hx : x<q) (hy : y<q) (ha : acc.1<q) (hb : acc.2<q) :
    ∃ d : Carry, Stable d n q x y (fold q x y ps acc) tail pmL pmR ∧ Framed d rest ∧ d.masters=c.masters ∧
      ChargedSegment tick (.ready c) (.ready d) [] (streamCost n ps) := by
  induction ps generalizing c acc with
  | nil => exact ⟨c,S,F,rfl,0,Nat.le_refl _,rfl⟩
  | cons p ps ih =>
    obtain ⟨first,K,J,M,_,_,_,E⟩ := advance c p (rest.stream ps) n q x y acc tail pmL pmR S F hq qbig hx hy ha hb
    have H : 0<q := by omega
    obtain ⟨d,W,WF,N,V⟩ := ih first (p.update q x y acc) K J (Nat.mod_lt _ H) (Nat.mod_lt _ H)
    exact ⟨d,W,WF,N.trans M,E.join V⟩

theorem read_stop (c : Carry) (rest : List Command) (H : c.commands.rest=.stop::rest) :
    ChargedSegment tick (.ready c) (.stopped {c with commands := ⟨.stop::c.commands.past,rest⟩}) [] 1 :=
  ⟨1,Nat.le_refl _,by simp [execute,tick,H]⟩

end PrimeFieldTapeLedger.ReducedAddTape.ConductorRepeatedPacketClock
