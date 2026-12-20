import PrimeFieldFactorization.SetupComputedBetaSymbol

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorBetaListTape
open ConductorFixedScalarTape (Lane Saved attached_product productShell issueProduct affineSlot clearAffine affineCost)
open ConductorScalarSymbolTape (Snap)
open PrimeFieldSetupLedger.ComputedBetaSymbol (Archive freeze)

inductive Command where | next | stop
  deriving DecidableEq

structure Cursor where
  past : List Command
  rest : List Command
  deriving DecidableEq

structure Heads where
  left : WordHead
  right : WordHead

structure Packet where
  eval : ConductorFixedScalarTape.State
  left : CycleFrame
  right : CycleFrame

structure Receipt where
  eval : Archive
  left : CycleFrame
  right : CycleFrame

structure Retained where
  cursor : Cursor
  unused : List Packet
  receipts : List Receipt

inductive State where
  | scan (acc : Heads) (r : Retained)
  | eval (a : ConductorFixedScalarTape.State) (l h : CycleFrame) (acc : Heads) (r : Retained)
  | left (a : MultiplierState) (h : CycleFrame) (eval : Archive) (r : Retained)
  | right (l : CycleFrame) (a : MultiplierState) (eval : Archive) (r : Retained)
  | done (acc : Heads) (r : Retained)
  | bad (acc : Heads) (r : Retained)

/-- A finite-bank reference clock: for a fixed finite packet count each
packet already occupies its own sequentially selected work banks. The
literal next/end cursor advances one cell per selection. This is not a
uniform constant-tape encoding or a charged packet-loading procedure.
Each actual scalar evaluation and modular product is fully executed.
Consumed frames are archived under their old owners; only the two new
accumulator heads continue. -/
def tick : State → State × List Bool
  | .scan acc r =>
    match r.cursor.rest,r.unused with
    | .next::cs,p::ps =>
      (.eval p.eval p.left p.right acc ⟨⟨.next::r.cursor.past,cs⟩,ps,r.receipts⟩,[])
    | .stop::cs,_ => (.done acc {r with cursor := ⟨.stop::r.cursor.past,cs⟩},[])
    | _,_ => (.bad acc r,[])
  | .eval (.done s u v) l h acc r =>
    (.left (.boundary (issueProduct l acc.left u.word)) (issueProduct h acc.right v.word) (freeze s u v) r,[])
  | .eval a l h acc r => (.eval (ConductorFixedScalarTape.tick a).1 l h acc r,[])
  | .left (.halted a) h s r => (.right a (.boundary h) s r,[])
  | .left a h s r => (.left (multiplierTick a).1 h s r,[])
  | .right l (.halted h) s r =>
    (.scan ⟨affineSlot l,affineSlot h⟩ {r with receipts := ⟨s,clearAffine l,clearAffine h⟩::r.receipts},[])
  | .right l a s r => (.right l (multiplierTick a).1 s r,[])
  | s@(.done _ _) | s@(.bad _ _) => (s,[])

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

private def evalDone : ConductorFixedScalarTape.State → Bool
  | .done _ _ _ => true
  | _ => false

private def mulDone : MultiplierState → Bool
  | .halted _ => true
  | _ => false

private def afterEval (l h : CycleFrame) (acc : Heads) (r : Retained) :
    ConductorFixedScalarTape.State → State
  | .done s u v =>
    .left (.boundary (issueProduct l acc.left u.word)) (issueProduct h acc.right v.word) (freeze s u v) r
  | a => .eval a l h acc r

private def afterLeft (h : CycleFrame) (s : Archive) (r : Retained) : MultiplierState → State
  | .halted a => .right a (.boundary h) s r
  | a => .left a h s r

private def afterRight (l : CycleFrame) (s : Archive) (r : Retained) : MultiplierState → State
  | .halted h => .scan ⟨affineSlot l,affineSlot h⟩ {r with receipts := ⟨s,clearAffine l,clearAffine h⟩::r.receipts}
  | a => .right l a s r

private theorem widen {a z : State} {m n : Nat} (H : ChargedSegment tick a z [] m) (N : m≤n) :
    ChargedSegment tick a z [] n := by
  obtain ⟨j,hj,E⟩ := H
  exact ⟨j,Nat.le_trans hj N,E⟩

def packetCost (n evalCost : Nat) := 1+(evalCost+1)+(affineCost n+1)+(affineCost n+1)

/-- One literal packet selection, followed by its actual arithmetic,
and two actual modular products into the already-live accumulator
words. Old operand cursors are retained in the corresponding recorded
frames. Arbitrary unopened banks and unread header suffix are untouched. -/
theorem accumulate {a : ConductorFixedScalarTape.State} {s : Saved} {u v : Snap} {C : Nat}
    (l h : Lane) (n q a₀ a₁ x y : Nat) (acc : Heads)
    (older : List Receipt) (past rest : List Command) (tail : List Packet)
    (qfit : q<2^n) (h₀ : a₀<q) (h₁ : a₁<q) (hx : x<q) (hy : y<q)
    (A₀ : acc.left.rest=canonicalBits n a₀) (A₁ : acc.right.rest=canonicalBits n a₁)
    (X : u.word.rest=canonicalBits n x) (Y : v.word.rest=canonicalBits n y)
    (eval : ChargedSegment ConductorFixedScalarTape.tick a (.done s u v) [] C) :
    ∃ l' h' : CycleFrame,
      (affineSlot l').rest=canonicalBits n ((a₀*x)%q) ∧
      (affineSlot h').rest=canonicalBits n ((a₁*y)%q) ∧
      l'.multiplier.past=acc.left.rest.reverse++acc.left.past ∧
      h'.multiplier.past=acc.right.rest.reverse++acc.right.past ∧
      ChargedSegment tick
        (.scan acc ⟨⟨past,.next::rest⟩,⟨a,productShell l n q,productShell h n q⟩::tail,older⟩)
        (.scan ⟨affineSlot l',affineSlot h'⟩
          ⟨⟨.next::past,rest⟩,tail,⟨freeze s u v,clearAffine l',clearAffine h'⟩::older⟩)
        [] (packetCost n C) := by
  let L := productShell l n q
  let R := productShell h n q
  let r : Retained := ⟨⟨.next::past,rest⟩,tail,older⟩
  let f := freeze s u v
  let li := issueProduct L acc.left u.word
  let ri := issueProduct R acc.right v.word
  have P : ChargedSegment tick
      (.scan acc ⟨⟨past,.next::rest⟩,⟨a,L,R⟩::tail,older⟩) (.eval a L R acc r) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  obtain ⟨i,hi,E⟩ := eval
  obtain ⟨l',LV,LF,_,j,hj,_,J⟩ := attached_product l n q a₀ x acc.left u.word qfit h₀ hx A₀ X
  obtain ⟨h',RV,RF,_,k,hk,_,K⟩ := attached_product h n q a₁ y acc.right v.word qfit h₁ hy A₁ Y
  have E' := phase ConductorFixedScalarTape.tick (.eval · L R acc r) (afterEval L R acc r) evalDone
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    a (.done s u v) i (congrArg Prod.fst E) rfl
  have J' := phase multiplierTick (.left · ri f r) (afterLeft ri f r) mulDone
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (.boundary li) (.halted l') j (congrArg Prod.fst J) rfl
  have K' := phase multiplierTick (.right l' · f r) (afterRight l' f r) mulDone
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (.boundary ri) (.halted h') k (congrArg Prod.fst K) rfl
  have Q : ChargedSegment tick (.eval a L R acc r) (.left (.boundary li) ri f r) [] (C+1) :=
    widen E' (by omega)
  have S : ChargedSegment tick (.left (.boundary li) ri f r) (.right l' (.boundary ri) f r) [] (affineCost n+1) :=
    widen J' (by omega)
  have T : ChargedSegment tick (.right l' (.boundary ri) f r)
      (.scan ⟨affineSlot l',affineSlot h'⟩ {r with receipts := ⟨f,clearAffine l',clearAffine h'⟩::older})
      [] (affineCost n+1) := widen K' (by omega)
  exact ⟨l',h',LV,RV,LF,RF,((P.join Q).join S).join T⟩

theorem stop (acc : Heads) (past rest : List Command) (unused : List Packet) (old : List Receipt) :
    ChargedSegment tick (.scan acc ⟨⟨past,.stop::rest⟩,unused,old⟩)
      (.done acc ⟨⟨.stop::past,rest⟩,unused,old⟩) [] 1 :=
  ⟨1,Nat.le_refl _,rfl⟩

end PrimeFieldTapeLedger.ReducedAddTape.ConductorBetaListTape
