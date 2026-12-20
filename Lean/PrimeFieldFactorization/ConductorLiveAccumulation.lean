import PrimeFieldFactorization.ConductorFixedScalarTape

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorLiveAccumulation
open ConductorScalarSymbolTape (Snap)
open ConductorFixedScalarTape (Saved Lane CoefficientPorts affineSlot clearAffine affineCost)

/-- The selected live result, a live companion, and a blank append port
on the same bank. This is a specification of a mounted boundary, never
called by the controller to manufacture a post-multiplication frame. -/
structure Layout where
  roles : TapeRoles
  companion : Nat
  accPast : List Bool
  companionPast : List Bool
  blankPast : List Bool
  multiplierPast : List Bool

def Layout.frame (l : Layout) (n q a : Nat) (modPast : List Bool) : CycleFrame :=
  cycleFrameAt l.roles n a l.companion q l.accPast l.companionPast l.blankPast modPast l.multiplierPast []

structure Banks where
  left : CycleFrame
  right : CycleFrame

inductive Product where
  | route (work : ResultReissue.Work)
  | multiply (a : MultiplierState) (factor : WordHead)
  | done (a : CycleFrame) (factor : WordHead)

def Product.start (a : CycleFrame) (factor : WordHead) : Product :=
  .route (ResultReissue.begin .fixed a factor)

/-- A fixed-factor multiplication uses the previous halted work bank
itself. The reissue phase writes the new zero and multiplier words and
rewinds the factor head before the original closed multiplier starts. -/
def productTick : Product → Product × List Bool
  | .route r =>
    if r.mode = .ready then (.multiply (.boundary (ResultReissue.issue r)) r.base,[])
    else (.route (ResultReissue.tick r).1,[])
  | .multiply (.halted a) factor => (.done a factor,[])
  | .multiply a factor => (.multiply (multiplierTick a).1 factor,[])
  | p@(.done _ _) => (p,[])

private theorem phase {A S : Type} (f : A → A × List Bool) (g : S → S × List Bool)
    (wrap next : A → S) (done : A → Bool)
    (idle : ∀ a, done a=true → f a=(a,[]))
    (go : ∀ a, done a=false → g (wrap a)=(wrap (f a).1,[]))
    (stop : ∀ a, done a=true → g (wrap a)=(next a,[]))
    (a z : A) (n : Nat) (H : (execute f n a).1=z) (Z : done z=true) :
    ChargedSegment g (wrap a) (next z) [] (n+1) := by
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

private theorem widen {S : Type} {tick : S → S × List Bool} {a z : S} {k n : Nat}
    (H : ChargedSegment tick a z [] k) (B : k≤n) : ChargedSegment tick a z [] n := by
  obtain ⟨j,hj,E⟩ := H
  exact ⟨j,Nat.le_trans hj B,E⟩

private def workDone (r : ResultReissue.Work) : Bool := decide (r.mode=.ready)
private def mulDone : MultiplierState → Bool
  | .halted _ => true
  | _ => false
private def afterMul (factor : WordHead) : MultiplierState → Product
  | .halted a => .done a factor
  | a => .multiply a factor

private theorem canonical_len (n a : Nat) : (canonicalBits n a).length=n := by
  simp [canonicalBits,encode_length]

private theorem word_value (n a : Nat) (fit : a<2^n) : represented id (canonicalBits n a)=a := by
  simpa only [canonicalBits,represented_map,id_eq] using
    (encode_read n a 0 0 fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem fold_value (q a x : Nat) (bs : List Bool) (ha : a<q) :
    residueFold q bs a x=(a+x*represented id bs)%q := by
  induction bs generalizing a x with
  | nil => simp [residueFold,represented,Nat.mod_eq_of_lt ha]
  | cons b bs ih =>
    let v := represented id bs
    have H : (a+bitN b*x)%q<q := Nat.mod_lt _ (by omega)
    rw [residueFold,ih _ _ H,Nat.mod_add_mod]
    change (a+bitN b*x+((x+x)%q)*v)%q=(a+x*(bitN b+2*v))%q
    rw [Nat.add_mod_eq_add_mod_left (a+bitN b*x) (Nat.mod_mul_mod (x+x) v q)]
    rw [show x*(bitN b+2*v)=bitN b*x+(x+x)*v by
      rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_two,Nat.mul_comm x (bitN b)],Nat.add_assoc]

private theorem mult_layout (r : Layout) (n q a : Nat) (pm bs : List Bool)
    (hq : q<2^n) (ha : a<q) (hx : r.companion<q) :
    ∃ t : Layout, t.companion<q ∧ t.multiplierPast=bs.reverse++r.multiplierPast ∧
      runFramed n bs.length (cycleFrameAt r.roles n a r.companion q r.accPast r.companionPast
        r.blankPast pm r.multiplierPast bs) = t.frame n q (residueFold q bs a r.companion) pm := by
  induction bs generalizing r a with
  | nil => exact ⟨r,hx,rfl,rfl⟩
  | cons b bs ih =>
    let d := (a+bitN b*r.companion)%q
    let y := (r.companion+r.companion)%q
    let rr := Layout.mk r.roles.next y r.blankPast ((canonicalBits n a).reverse++r.accPast)
      ((canonicalBits n r.companion).reverse++r.companionPast) (b::r.multiplierPast)
    have D : d<q := Nat.mod_lt _ (by omega)
    have Y : y<q := Nat.mod_lt _ (by omega)
    obtain ⟨t,ht,his,E⟩ := ih rr d D Y
    refine ⟨t,ht,?_,?_⟩
    · rw [his]
      simp [rr,List.reverse_cons,List.append_assoc]
    · change runFramed n bs.length (nextCycle n
        (cycleFrameAt r.roles n a r.companion q r.accPast r.companionPast r.blankPast pm r.multiplierPast (b::bs))) =
          t.frame n q (residueFold q bs d y) pm
      rw [framedCycleNext r.roles n a r.companion q r.accPast r.companionPast r.blankPast pm
        r.multiplierPast b bs hq ha hx]
      exact E

def productCost (n : Nat) := (2*n+3)+(affineCost n+1)

/-- One required contribution times the old live accumulator. The exact
post-state is again a reusable mounted boundary. The original source
factor is returned to precisely the same head position. In particular,
the multiplier history appends the factor's actual bits instead of
resetting the bank; the original modulus head remains in place. -/
theorem product_reuses (r : Layout) (n q a x : Nat) (pm : List Bool) (factor : WordHead)
    (hq : q<2^n) (ha : a<q) (hx : x<q) (H : factor.rest=canonicalBits n x) :
    ∃ t : Layout, t.companion<q ∧ t.multiplierPast=factor.rest.reverse++r.multiplierPast ∧
      ChargedSegment productTick (.start (r.frame n q a pm) factor)
        (.done (t.frame n q ((a*x)%q) pm) factor) [] (productCost n) := by
  let bits := canonicalBits n x
  let z := Layout.mk r.roles.next a r.blankPast r.accPast
    ((canonicalBits n r.companion).reverse++r.companionPast) r.multiplierPast
  let M := cycleFrameAt z.roles n 0 z.companion q z.accPast z.companionPast z.blankPast pm z.multiplierPast bits
  have FF : factor = ⟨factor.past,bits⟩ := by cases factor; simp_all [bits]
  have qpos : 0<q := by omega
  obtain ⟨w,W,hw,wb,wi⟩ := ResultReissue.remount .fixed r.roles n a r.companion q x
    r.accPast r.companionPast r.blankPast pm r.multiplierPast factor.past
  have W' : execute ResultReissue.tick (2*n+2) (ResultReissue.begin .fixed (r.frame n q a pm) factor) = (w,[]) := by
    rw [FF]; exact W
  have wb' : w.base=factor := by rw [FF]; exact wb
  have wi' : ResultReissue.issue w=M := wi
  have P := phase ResultReissue.tick productTick Product.route
    (fun s => .multiply (.boundary (ResultReissue.issue s)) s.base) workDone
    (by intro s h; simp [ResultReissue.tick,of_decide_eq_true h])
    (by intro s h; simp [productTick,of_decide_eq_false h])
    (by intro s h; simp [productTick,of_decide_eq_true h])
    (ResultReissue.begin .fixed (r.frame n q a pm) factor) w (2*n+2) (congrArg Prod.fst W') (decide_eq_true hw)
  rw [wb',wi'] at P
  obtain ⟨t,ht,TP,T⟩ := mult_layout z n q 0 pm bits hq qpos ha
  have V : residueFold q bits 0 z.companion = (a*x)%q := by
    rw [fold_value q 0 z.companion bits qpos,Nat.zero_add]
    change (a*represented id bits)%q=(a*x)%q
    rw [word_value n x (Nat.lt_trans hx hq)]
  obtain ⟨k,hk,out,E⟩ := closedMultiplier z.roles n 0 z.companion q z.accPast z.companionPast
    z.blankPast pm z.multiplierPast bits hq qpos ha
  change execute multiplierTick k (.boundary M)=(.halted (runFramed n bits.length M),out) at E
  change runFramed n bits.length M=t.frame n q (residueFold q bits 0 z.companion) pm at T
  rw [T,V] at E
  let j := t.frame n q ((a*x)%q) pm
  have R := phase multiplierTick productTick (fun s => .multiply s factor) (afterMul factor) mulDone
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (.boundary M) (.halted j) k (congrArg Prod.fst E) rfl
  have Q : ChargedSegment productTick (.multiply (.boundary M) factor) (.done j factor) [] (affineCost n+1) := by
    apply widen R
    have B : bits.length=n := canonical_len n x
    rw [B] at hk
    simp only [affineCost]
    omega
  exact ⟨t,ht,by simpa only [H,bits,z] using TP,P.join Q⟩

structure Receipt where
  affine : Saved
  left : Snap
  right : Snap

private def stash (s : Snap) : Snap := {s with frame := clearAffine s.frame}
private theorem restore (s : Snap) : (stash s).place s.word=s := by
  rcases s with ⟨⟨r,⟨a,b,c⟩,m,k,l,d⟩,u,v⟩
  cases r <;> rfl

inductive State where
  | eval (a : ConductorFixedScalarTape.State) (banks : Banks)
  | left (p : Product) (right : CycleFrame) (f : WordHead) (save : Receipt)
  | right (left : CycleFrame) (p : Product) (save : Receipt)
  | ready (banks : Banks) (save : Receipt)

/-- The affine kernel takes its live operand heads. Its exact powered
output is lent to the appropriate accumulator bank, not staged as a
number or substituted for the old accumulator. The borrowed output
returns to the same evaluator cursor, so the evaluator owner can
reclaim its own bank separately. -/
def tick : State → State × List Bool
  | .eval (.done s u v) banks =>
    (.left (.start banks.left u.word) banks.right v.word ⟨s,stash u,stash v⟩,[])
  | .eval s banks => (.eval (ConductorFixedScalarTape.tick s).1 banks,[])
  | .left (.done l u) r v save =>
    (.right l (.start r v) {save with left := save.left.place u},[])
  | .left s r v save => (.left (productTick s).1 r v save,[])
  | .right l (.done r v) save => (.ready ⟨l,r⟩ {save with right := save.right.place v},[])
  | .right l s save => (.right l (productTick s).1 save,[])
  | s@(.ready _ _) => (s,[])

private def evalDone : ConductorFixedScalarTape.State → Bool
  | .done _ _ _ => true
  | _ => false
private def productDone : Product → Bool
  | .done _ _ => true
  | _ => false
private def afterEval (b : Banks) : ConductorFixedScalarTape.State → State
  | .done s u v => .left (.start b.left u.word) b.right v.word ⟨s,stash u,stash v⟩
  | a => .eval a b
private def afterLeft (r : CycleFrame) (v : WordHead) (s : Receipt) : Product → State
  | .done l u => .right l (.start r v) {s with left := s.left.place u}
  | p => .left p r v s
private def afterRight (l : CycleFrame) (s : Receipt) : Product → State
  | .done r v => .ready ⟨l,r⟩ {s with right := s.right.place v}
  | p => .right l p s

def applyCost (n C : Nat) := (C+1)+(productCost n+1)+(productCost n+1)

/-- This packet's actual affine/power outputs feed the live list
accumulators. No list of accumulation work banks is an input. Both
actual post-banks have the same continuation interface, including their
unchanged q heads and their now-longer physical multiplier prefixes. -/
theorem packet_reuses {a : ConductorFixedScalarTape.State} {s : Saved} {u v : Snap} {C : Nat}
    (l r : Layout) (n q a₀ a₁ x y : Nat) (lp rp : List Bool)
    (hq : q<2^n) (h₀ : a₀<q) (h₁ : a₁<q) (hx : x<q) (hy : y<q)
    (X : u.word.rest=canonicalBits n x) (Y : v.word.rest=canonicalBits n y)
    (eval : ChargedSegment ConductorFixedScalarTape.tick a (.done s u v) [] C) :
    ∃ l' r' : Layout, l'.companion<q ∧ r'.companion<q ∧
      l'.multiplierPast=u.word.rest.reverse++l.multiplierPast ∧
      r'.multiplierPast=v.word.rest.reverse++r.multiplierPast ∧
      ChargedSegment tick (.eval a ⟨l.frame n q a₀ lp,r.frame n q a₁ rp⟩)
        (.ready ⟨l'.frame n q ((a₀*x)%q) lp,r'.frame n q ((a₁*y)%q) rp⟩ ⟨s,u,v⟩) [] (applyCost n C) := by
  let B : Banks := ⟨l.frame n q a₀ lp,r.frame n q a₁ rp⟩
  let S : Receipt := ⟨s,stash u,stash v⟩
  obtain ⟨l',hl,HL,PL⟩ := product_reuses l n q a₀ x lp u.word hq h₀ hx X
  obtain ⟨r',hr,HR,PR⟩ := product_reuses r n q a₁ y rp v.word hq h₁ hy Y
  let L := l'.frame n q ((a₀*x)%q) lp
  let R := r'.frame n q ((a₁*y)%q) rp
  obtain ⟨e,he,E⟩ := eval
  obtain ⟨i,hi,I⟩ := PL
  obtain ⟨j,hj,J⟩ := PR
  have A := phase ConductorFixedScalarTape.tick tick (.eval · B) (afterEval B) evalDone
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H)
    a (.done s u v) e (congrArg Prod.fst E) rfl
  have U := phase productTick tick (.left · B.right v.word S) (afterLeft B.right v.word S) productDone
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H)
    (.start B.left u.word) (.done L u.word) i (congrArg Prod.fst I) rfl
  have V := phase productTick tick (.right L · ⟨s,u,stash v⟩) (afterRight L ⟨s,u,stash v⟩) productDone
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H)
    (by intro a H; cases a <;> first | rfl | cases H)
    (.start B.right v.word) (.done R v.word) j (congrArg Prod.fst J) rfl
  have A' : ChargedSegment tick (.eval a B) (.left (.start B.left u.word) B.right v.word S) [] (C+1) :=
    widen A (by omega)
  have U' : ChargedSegment tick (.left (.start B.left u.word) B.right v.word S)
      (.right L (.start B.right v.word) ⟨s,u,stash v⟩) [] (productCost n+1) := by
    simpa only [afterLeft,S,restore] using widen U (by omega : i+1≤productCost n+1)
  have V' : ChargedSegment tick (.right L (.start B.right v.word) ⟨s,u,stash v⟩)
      (.ready ⟨L,R⟩ ⟨s,u,v⟩) [] (productCost n+1) := by
    simpa only [afterRight,restore] using widen V (by omega : j+1≤productCost n+1)
  exact ⟨l',r',hl,hr,HL,HR,(A'.join U').join V'⟩

/-- Live heads can be fed directly to the existing signed evaluator; the
word values below are proof data. Their physical preparation/link to a
particular tagged input stream is an obligation of the caller. -/
theorem signed_packet_reuses (L R : Lane) (l r : Layout) (n q a b x y a₀ a₁ : Nat)
    (neg : Bool) (bs lp rp : List Bool) (aL aR bL bR : WordHead)
    (AL : aL=⟨L.accPast,canonicalBits n a⟩) (AR : aR=⟨R.accPast,canonicalBits n a⟩)
    (BL : bL=⟨L.coeffPast,canonicalBits n b⟩) (BR : bR=⟨R.coeffPast,canonicalBits n b⟩)
    (hq : q<2^n) (qbig : 1<q) (ha : a<q) (hb : b<q) (hx : x<q) (hy : y<q)
    (h₀ : a₀<q) (h₁ : a₁<q) :
    let X := ((a+(if neg then y else x)*b)%q)^(ResultReissue.exponentFold bs 0)%q
    let Y := ((a+(if neg then x else y)*b)%q)^(ResultReissue.exponentFold bs 0)%q
    let work := (ConductorFixedScalarTape.coefficientPorts L R n q x y neg bs).attach aL aR bL bR
    ∃ (l' r' : Layout) (s : Receipt), l'.companion<q ∧ r'.companion<q ∧
      s.left.word.rest=canonicalBits n X ∧ s.right.word.rest=canonicalBits n Y ∧
      l'.multiplierPast=(canonicalBits n X).reverse++l.multiplierPast ∧
      r'.multiplierPast=(canonicalBits n Y).reverse++r.multiplierPast ∧
      ChargedSegment tick (.eval work ⟨l.frame n q a₀ lp,r.frame n q a₁ rp⟩)
        (.ready ⟨l'.frame n q ((a₀*X)%q) lp,r'.frame n q ((a₁*Y)%q) rp⟩ s) []
        (applyCost n (ConductorFixedScalarTape.cost n bs)) := by
  dsimp only
  rw [AL,AR,BL,BR,ConductorFixedScalarTape.attach_is_mounted]
  obtain ⟨s,u,v,U,V,E⟩ := ConductorFixedScalarTape.signed_packet L R n q a b x y neg bs hq qbig ha hb hx hy
  obtain ⟨l',r',hl,hr,HL,HR,T⟩ := packet_reuses l r n q a₀ a₁ _ _ lp rp hq h₀ h₁
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) U V E
  exact ⟨l',r',⟨s,u,v⟩,hl,hr,U,V,by rw [← U]; exact HL,by rw [← V]; exact HR,T⟩

end PrimeFieldTapeLedger.ReducedAddTape.ConductorLiveAccumulation
