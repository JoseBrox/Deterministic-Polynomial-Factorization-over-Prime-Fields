import PrimeFieldFactorization.ConductorAffineIngress
import PrimeFieldFactorization.ConductorAffineReclaim

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorAffineRepeat
open ConductorFixedScalarTape (Saved AffineHeld HaltedAffine affineSlot affineCost)

structure Masters where
  left : WordHead
  right : WordHead

abbrev Reclaim := ConductorAffineReclaim.Work
abbrev Source := ConductorAffineIngress.Source
abbrev Ingress := ConductorAffineIngress.State

def blanks (l r : CycleFrame) : ConductorAffineIngress.Blanks :=
  ⟨⟨(affineSlot l).past,(affineSlot r).past⟩,⟨l.multiplier.past,r.multiplier.past⟩⟩

inductive State where
  | leftReclaim (l r : Reclaim) (s : Source)
  | rightReclaim (l r : Reclaim) (s : Source)
  | load (l r : CycleFrame) (masters : Masters) (s : Ingress)
  | left (l : MultiplierState) (r : CycleFrame) (m : Masters) (s : Source)
  | right (l : CycleFrame) (r : MultiplierState) (m : Masters) (s : Source)
  | done (l r : CycleFrame) (m : Masters) (s : Source)

def start (s : Source) (old : Saved) (l r : WordHead) (m : Masters) : State :=
  .leftReclaim (ConductorAffineReclaim.start old.left l m.left)
    (ConductorAffineReclaim.start old.right r m.right) s

private def afterReclaims (l r : Reclaim) (s : Source) : State :=
  let a := ConductorAffineReclaim.issue l
  let b := ConductorAffineReclaim.issue r
  .load (ConductorAffineReclaim.lend a) (ConductorAffineReclaim.lend b)
    ⟨l.master,r.master⟩ (ConductorAffineIngress.start s (blanks a b))

/-- Physically reclaim both previous affine frames, then let the
literal tagged ingress write the new coefficient words on the same
blank ports. Each actual multiplier uses the reproduced root and both
new coefficient words. No caller-mounted second affine bank. -/
def tick : State → State × List Bool
  | .leftReclaim l r s =>
    if l.mode=.ready then (.rightReclaim l r s,[]) else (.leftReclaim (ConductorAffineReclaim.tick l).1 r s,[])
  | .rightReclaim l r s =>
    if r.mode=.ready then (afterReclaims l r s,[]) else (.rightReclaim l (ConductorAffineReclaim.tick r).1 s,[])
  | .load l r m (.ready s p) =>
    (.left (.boundary (ConductorAffineReclaim.attach l p.a.left p.b.left))
      (ConductorAffineReclaim.attach r p.a.right p.b.right) m s,[])
  | .load l r m s => (.load l r m (ConductorAffineIngress.tick true s).1,[])
  | .left (.halted l) r m s => (.right l (.boundary r) m s,[])
  | .left l r m s => (.left (multiplierTick l).1 r m s,[])
  | .right l (.halted r) m s => (.done l r m s,[])
  | .right l r m s => (.right l (multiplierTick r).1 m s,[])
  | s@(.done _ _ _ _) => (s,[])

private theorem relay {X : Type} (f : X → X × List Bool) (init stop : X → State) (done : X → Bool)
    (idle : ∀ a, done a=true → f a=(a,[]))
    (go : ∀ a, done a=false → tick (init a)=(init (f a).1,[]))
    (fin : ∀ a, done a=true → tick (init a)=(stop a,[]))
    {a z : X} {C : Nat} {out : List Bool} (H : ChargedSegment f a z out C) (Z : done z=true) :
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

private def reclaimed (w : Reclaim) : Bool := decide (w.mode=.ready)
private def loaded : Ingress → Bool
  | .ready _ _ => true
  | _ => false
private def halted : MultiplierState → Bool
  | .halted _ => true
  | _ => false
private def afterLoad (l r : CycleFrame) (m : Masters) : Ingress → State
  | .ready s p => .left (.boundary (ConductorAffineReclaim.attach l p.a.left p.b.left))
      (ConductorAffineReclaim.attach r p.a.right p.b.right) m s
  | s => .load l r m s
private def afterLeft (r : CycleFrame) (m : Masters) (s : Source) : MultiplierState → State
  | .halted l => .right l (.boundary r) m s
  | l => .left l r m s
private def afterRight (l : CycleFrame) (m : Masters) (s : Source) : MultiplierState → State
  | .halted r => .done l r m s
  | r => .right l r m s

def cost (n w z : Nat) := (ConductorAffineReclaim.cost n+1)+(ConductorAffineReclaim.cost n+1)+
  (ConductorAffineIngress.pairCost n w z+1)+(affineCost n+1)+(affineCost n+1)

/-- The actual next affine pair, on the previous evaluator's owned
tapes. The master roots are fixed authenticated inputs: the transition
returns the very same heads, not just roots with equal values. All
new coefficient bits are produced from the next tagged fields. -/
theorem next_pair (old : Saved) (u v : WordHead) (m : Masters) (n q x y : Nat)
    (tail : List Cell) (past rest : List ConductorUniformSignedIngress.Token)
    (f g : ConductorUniformSignedIngress.Field) (sp mp ql qr : List Bool)
    (L : AffineHeld old.left u n q) (R : AffineHeld old.right v n q)
    (ML : m.left.rest=canonicalBits n x) (MR : m.right.rest=canonicalBits n y)
    (hq : q<2^n) (hx : x<q) (hy : y<q) :
    let A := ConductorAffineIngress.residual q f
    let B := ConductorAffineIngress.residual q g
    let src := ConductorAffineIngress.mount n q tail ⟨past,f.encode++(g.encode++rest)⟩ sp mp ql qr
    ∃ (l r : CycleFrame) (o₀ o₁ : List Bool),
      (affineSlot l).rest=canonicalBits n ((A+x*B)%q) ∧ (affineSlot r).rest=canonicalBits n ((A+y*B)%q) ∧
      HaltedAffine l n q ∧ HaltedAffine r n q ∧
      ChargedSegment tick (start src old u v m) (.done l r m (ConductorAffineIngress.afterPair n q tail past rest
        f g sp mp ql qr o₀ o₁)) [] (cost n f.width g.width) := by
  let src := ConductorAffineIngress.mount n q tail ⟨past,f.encode++(g.encode++rest)⟩ sp mp ql qr
  let l₀ := ConductorAffineReclaim.start old.left u m.left
  let r₀ := ConductorAffineReclaim.start old.right v m.right
  obtain ⟨l,lr,lm,lk,E⟩ := ConductorAffineReclaim.reclaim old.left u m.left n q x L ML
  obtain ⟨r,rr,rm,rk,F⟩ := ConductorAffineReclaim.reclaim old.right v m.right n q y R MR
  let lf := ConductorAffineReclaim.issue l
  let rf := ConductorAffineReclaim.issue r
  have P₀ : ChargedSegment ConductorAffineReclaim.tick l₀ l [] (ConductorAffineReclaim.cost n) := ⟨_,Nat.le_refl _,E⟩
  have P₁ : ChargedSegment ConductorAffineReclaim.tick r₀ r [] (ConductorAffineReclaim.cost n) := ⟨_,Nat.le_refl _,F⟩
  have P := relay ConductorAffineReclaim.tick (.leftReclaim · r₀ src) (fun d => .rightReclaim d r₀ src) reclaimed
    (by intro w h; simp [ConductorAffineReclaim.tick,of_decide_eq_true h])
    (by intro w h; simp [tick,of_decide_eq_false h])
    (by intro w h; simp [tick,of_decide_eq_true h]) P₀ (decide_eq_true lr)
  have Q₀ := relay ConductorAffineReclaim.tick (.rightReclaim l · src) (fun d => afterReclaims l d src) reclaimed
    (by intro w h; simp [ConductorAffineReclaim.tick,of_decide_eq_true h])
    (by intro w h; simp [tick,of_decide_eq_false h])
    (by intro w h; simp [tick,of_decide_eq_true h]) P₁ (decide_eq_true rr)
  let blank := blanks lf rf
  let p := ConductorAffineIngress.Ports.ofFields n q blank f g
  let tag := ConductorAffineIngress.start src blank
  let m' : Masters := ⟨l.master,r.master⟩
  have M : m'=m := by cases m; simp_all [m']
  let ll := ConductorAffineReclaim.lend lf
  let rl := ConductorAffineReclaim.lend rf
  have Q : ChargedSegment tick (.rightReclaim l r₀ src) (.load ll rl m tag) [] (ConductorAffineReclaim.cost n+1) := by
    rw [← M]
    exact Q₀
  obtain ⟨o₀,o₁,_,_,U⟩ := ConductorAffineIngress.load_pair true n q tail past rest f g sp mp ql qr blank hq (by omega)
  let s := ConductorAffineIngress.afterPair n q tail past rest f g sp mp ql qr o₀ o₁
  have H := relay (ConductorAffineIngress.tick true) (.load ll rl m ·) (afterLoad ll rl m) loaded
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h) U rfl
  let A := ConductorAffineIngress.residual q f
  let B := ConductorAffineIngress.residual q g
  have res (j : ConductorUniformSignedIngress.Field) : ConductorAffineIngress.residual q j<q := by
    have H := Nat.mod_lt j.magnitude (show 0<q by omega)
    dsimp [ConductorAffineIngress.residual,ConductorSignedCoefficientTape.value]
    split
    · rename_i h
      have N : j.magnitude%q ≠ 0 := by simp only [Bool.and_eq_true,decide_eq_true_eq] at h; exact h.2
      omega
    · exact H
  obtain ⟨l',lo,lv,lt,I⟩ := ConductorAffineReclaim.attached lf p.a.left p.b.left n q A B x lk
    rfl rfl rfl rfl hq (res f) (res g) hx
  obtain ⟨r',ro,rv,rt,J⟩ := ConductorAffineReclaim.attached rf p.a.right p.b.right n q A B y rk
    rfl rfl rfl rfl hq (res f) (res g) hy
  let li := ConductorAffineReclaim.attach lf p.a.left p.b.left
  let ri := ConductorAffineReclaim.attach rf p.a.right p.b.right
  have V := relay multiplierTick (.left · ri m s) (afterLeft ri m s) halted
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h) I rfl
  have W := relay multiplierTick (.right l' · m s) (afterRight l' m s) halted
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h)
    (by intro w h; cases w <;> first | rfl | cases h) J rfl
  have H₀ : ChargedSegment tick (.load ll rl m tag)
      (.left (.boundary (ConductorAffineReclaim.attach ll p.a.left p.b.left))
        (ConductorAffineReclaim.attach rl p.a.right p.b.right) m s) []
      (ConductorAffineIngress.pairCost n f.width g.width+1) := H
  have H' : ChargedSegment tick (.load ll rl m tag) (.left (.boundary li) ri m s) []
      (ConductorAffineIngress.pairCost n f.width g.width+1) := by
    simpa only [ll,rl,ConductorAffineReclaim.attach_lent,li,ri] using H₀
  exact ⟨l',r',o₀,o₁,lv,rv,lt,rt,((((P.join Q).join H').join V).join W)⟩

end PrimeFieldTapeLedger.ReducedAddTape.ConductorAffineRepeat
