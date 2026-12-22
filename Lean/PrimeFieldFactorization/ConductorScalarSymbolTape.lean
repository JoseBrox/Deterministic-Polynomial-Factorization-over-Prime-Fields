import PrimeFieldFactorization.MultiplierResultReissue

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorScalarSymbolTape
open ResultReissue (PowerState powerTick exponentFold powerBudget)

structure Mount where
  role : TapeRoles
  pa : List Bool
  py : List Bool
  po : List Bool
  pm : List Bool
  seen : List Bool
  bp : List Bool
  ep : List Bool

def Mount.power (u : Mount) (w q x : Nat) (bs : List Bool) : PowerState :=
  .scan (cycleFrameAt u.role w 1 0 q u.pa u.py u.po u.pm u.seen [])
    ⟨u.bp,canonicalBits w x⟩ ⟨u.ep,bs⟩

structure Snap where
  frame : CycleFrame
  base : WordHead
  exponent : WordHead

def Snap.word (s : Snap) : WordHead := (selectRoles s.frame.roles s.frame.tapes).t0

def Snap.place (s : Snap) (h : WordHead) : Snap :=
  {s with frame := {s.frame with tapes := issuePhysical s.frame.roles {selectRoles s.frame.roles s.frame.tapes with t0 := h}}}

@[simp] private theorem word_place (s : Snap) (h : WordHead) : (s.place h).word = h := by
  simp [Snap.place,Snap.word,select_issue]

@[simp] private theorem place_place (s : Snap) (h j : WordHead) : (s.place h).place j = s.place j := by
  simp [Snap.place,select_issue]

private theorem place_self (s : Snap) : s.place s.word = s := by
  rcases s with ⟨⟨q,⟨a,b,c⟩,m,k,l,d⟩,u,v⟩
  cases q <;> rfl

inductive State where
  | left (a b : PowerState)
  | right (a : Snap) (b : PowerState)
  | compare (a b : Snap) (nzA nzB diff : Bool)
  | done (answer : Bool) (a b : Snap)
  | malformed (a b : Snap)

/-- The reference symbol computes both actual modular powers, then scans
their physical result heads once, checking both nonzero and unequal.
The scan consumes only those two heads and retains the consumed bits.
The powers' internal emissions are not symbol replies. -/
def tick : State → State × List Bool
  | .left (.done r a e) b => (.right ⟨r,a,e⟩ b,[])
  | .left a b => (.left (powerTick a).1 b,[])
  | .right a (.done r b e) => (.compare a ⟨r,b,e⟩ false false false,[])
  | .right a b => (.right a (powerTick b).1,[])
  | .compare a b f g h =>
    match a.word.rest,b.word.rest with
    | [],[] => (.done (f && g && h) a b,[])
    | x::xs,y::ys => (.compare
        (a.place (a.word.advance x xs)) (b.place (b.word.advance y ys))
        (f || x) (g || y) (h || decide (x≠y)),[])
    | _,_ => (.malformed a b,[])
  | s@(.done _ _ _) | s@(.malformed _ _) => (s,[])

private def different : List Bool → List Bool → Bool
  | [],[] => false
  | a::as,b::bs => decide (a≠b) || different as bs
  | _,_ => true

private theorem neq_values (as bs : List Bool) (h : as.length=bs.length) :
    different as bs = true ↔ represented id as ≠ represented id bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [different,represented]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have H := ih bs (by simpa using h)
      have V : (bitN a+2*represented id as ≠ bitN b+2*represented id bs) ↔
          (a≠b ∨ represented id as ≠ represented id bs) := by
        cases a <;> cases b <;> simp [bitN] <;> omega
      simpa only [different,Bool.or_eq_true,decide_eq_true_eq,H,represented,id_eq] using V.symm

private theorem nonzero (as : List Bool) : as.any id = true ↔ represented id as ≠ 0 := by
  induction as with
  | nil => simp [represented]
  | cons a as ih => cases a <;> simp [represented,bitN,ih] <;> omega

private theorem scan (a b : Snap) (xs ys lp rp : List Bool) (f g h : Bool)
    (len : xs.length=ys.length) :
    let ans := (f || xs.any id) && (g || ys.any id) && (h || different xs ys)
    execute tick (xs.length+1) (.compare (a.place ⟨lp,xs⟩) (b.place ⟨rp,ys⟩) f g h) =
      (.done ans (a.place ⟨xs.reverse++lp,[]⟩) (b.place ⟨ys.reverse++rp,[]⟩),[]) := by
  induction xs generalizing ys lp rp f g h with
  | nil =>
    cases ys with
    | nil => simp [execute,tick,different]
    | cons => simp at len
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      have J : tick (.compare (a.place ⟨lp,x::xs⟩) (b.place ⟨rp,y::ys⟩) f g h) =
          (.compare (a.place ⟨x::lp,xs⟩) (b.place ⟨y::rp,ys⟩)
            (f||x) (g||y) (h||decide (x≠y)),[]) := by simp [tick,WordHead.advance]
      rw [List.length_cons,execute.eq_2,J]
      simp [ih _ _ _ _ _ _ (by simpa using len),different,List.reverse_cons,List.append_assoc,Bool.or_assoc]

theorem compare_residues (a b : Snap) (w : Nat) (A B : Nat)
    (la : a.word.rest.length=w) (lb : b.word.rest.length=w)
    (va : represented id a.word.rest=A) (vb : represented id b.word.rest=B) :
    let ans := decide (A≠0 ∧ B≠0 ∧ A≠B)
    execute tick (w+1) (.compare a b false false false) =
      (.done ans (a.place ⟨a.word.rest.reverse++a.word.past,[]⟩)
        (b.place ⟨b.word.rest.reverse++b.word.past,[]⟩),[]) := by
  let x := a.word
  let y := b.word
  have K : (x.rest.any id && y.rest.any id && different x.rest y.rest) =
      decide (A≠0 ∧ B≠0 ∧ A≠B) := by
    apply Bool.eq_iff_iff.mpr
    change (x.rest.any id && y.rest.any id && different x.rest y.rest) = true ↔
      decide (A≠0 ∧ B≠0 ∧ A≠B) = true
    change represented id x.rest=A at va
    change represented id y.rest=B at vb
    rw [Bool.and_eq_true,Bool.and_eq_true,nonzero,nonzero,
      neq_values x.rest y.rest (la.trans lb.symm),va,vb,decide_eq_true_eq]
    exact and_assoc
  have R := scan a b x.rest y.rest x.past y.past false false false (la.trans lb.symm)
  change execute tick (x.rest.length+1) (.compare (a.place x) (b.place y) false false false) = _ at R
  rw [la,place_self,place_self] at R
  simp only [Bool.false_or] at R
  rw [K] at R
  exact R

private def powerDone : PowerState → Bool
  | .done _ _ _ => true
  | _ => false

private theorem power_idle {p : PowerState} (H : powerDone p=true) (n : Nat) :
    execute powerTick n p=(p,[]) := by
  cases p with
  | done =>
    induction n with
    | zero => rfl
    | succ n ih => simp only [execute.eq_2,powerTick,ih,List.nil_append]
  | _ => cases H

private theorem power_phase (wrap next : PowerState → State)
    (go : ∀ s, powerDone s=false → tick (wrap s)=(wrap (powerTick s).1,[]))
    (stop : ∀ s, powerDone s=true → tick (wrap s)=(next s,[]))
    (s z : PowerState) (n : Nat) (E : (execute powerTick n s).1=z) (Z : powerDone z=true) :
    ChargedSegment tick (wrap s) (next z) [] (n+1) := by
  induction n generalizing s with
  | zero =>
    change s=z at E
    subst s
    exact ⟨1,Nat.le_refl _,by simp [execute,stop z Z]⟩
  | succ n ih =>
    cases H : powerDone s with
    | true =>
      rw [power_idle H] at E
      change s=z at E
      subst s
      exact ⟨1,by omega,by simp [execute,stop z Z]⟩
    | false =>
      rw [execute.eq_2] at E
      have N : (execute powerTick n (powerTick s).1).1=z := E
      obtain ⟨k,hk,F⟩ := ih _ N
      exact ⟨k+1,by omega,by simp only [execute.eq_2,go s H,F,List.nil_append]⟩

private def nextLeft (b : PowerState) (a : PowerState) : State :=
  match a with | .done r x e => .right ⟨r,x,e⟩ b | _ => .left a b

private def nextRight (a : Snap) (b : PowerState) : State :=
  match b with | .done r y e => .compare a ⟨r,y,e⟩ false false false | _ => .right a b

/-- Finish the original scalar comparator from two actual power traces.
Their source base and exponent cursors are not remounted during the
comparison, which reads only the two actual result heads. -/
theorem symbol_from_powers {u v : PowerState} (a b : Snap) (w A B c₀ c₁ : Nat) (e₀ e₁ : List Bool)
    (la : a.word.rest.length=w) (lb : b.word.rest.length=w)
    (va : represented id a.word.rest=A) (vb : represented id b.word.rest=B)
    (P : ChargedSegment powerTick u (.done a.frame a.base a.exponent) e₀ c₀)
    (Q : ChargedSegment powerTick v (.done b.frame b.base b.exponent) e₁ c₁) :
    ∃ s t : Snap, s.base=a.base ∧ t.base=b.base ∧ s.exponent=a.exponent ∧ t.exponent=b.exponent ∧
      ChargedSegment tick (.left u v) (.done (decide (A≠0 ∧ B≠0 ∧ A≠B)) s t) [] ((c₀+1)+(c₁+1)+(w+1)) := by
  obtain ⟨na,ha,Ea⟩ := P
  obtain ⟨nb,hb,Eb⟩ := Q
  have X := power_phase (.left · v) (nextLeft v)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    u (.done a.frame a.base a.exponent) na (congrArg Prod.fst Ea) rfl
  have Y := power_phase (.right a ·) (nextRight a)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    v (.done b.frame b.base b.exponent) nb (congrArg Prod.fst Eb) rfl
  have X' : ChargedSegment tick (.left u v) (.right a v) [] (c₀+1) := by
    obtain ⟨k,h,E⟩ := X
    exact ⟨k,by omega,by cases a; exact E⟩
  have Y' : ChargedSegment tick (.right a v) (.compare a b false false false) [] (c₁+1) := by
    obtain ⟨k,h,E⟩ := Y
    exact ⟨k,by omega,by cases b; exact E⟩
  have R := compare_residues a b w A B la lb va vb
  let s := a.place ⟨a.word.rest.reverse++a.word.past,[]⟩
  let t := b.place ⟨b.word.rest.reverse++b.word.past,[]⟩
  exact ⟨s,t,rfl,rfl,rfl,rfl,(X'.join Y').join ⟨w+1,Nat.le_refl _,R⟩⟩

def mounted (u v : Mount) (w q x y : Nat) (bs : List Bool) : State :=
  .left (u.power w q x bs) (v.power w q y bs)

def cost (w : Nat) (bs : List Bool) := (powerBudget w bs+1)+(powerBudget w bs+1)+(w+1)

/-- Decode only the just-read result word, not the older tape suffix. -/
def Snap.consumedValue (s : Snap) (w : Nat) : Nat :=
  represented id (s.word.past.take w).reverse

theorem consumedValue_place (s : Snap) (w A : Nat)
    (hlen : s.word.rest.length = w) (hval : represented id s.word.rest = A) :
    (s.place ⟨s.word.rest.reverse ++ s.word.past, []⟩).consumedValue w = A := by
  simp only [Snap.consumedValue, word_place]
  rw [← hlen]
  simpa using hval

theorem mounted_symbol_values (u v : Mount) (w q x y : Nat) (bs : List Bool)
    (qfit : q<2^w) (qbig : 1<q) (hx : x<q) (hy : y<q) :
    let A := x^(exponentFold bs 0)%q
    let B := y^(exponentFold bs 0)%q
    ∃ a b, a.word.rest = [] ∧ b.word.rest = [] ∧
      a.consumedValue w = A ∧ b.consumedValue w = B ∧ ChargedSegment tick (mounted u v w q x y bs)
      (.done (decide (A≠0 ∧ B≠0 ∧ A≠B)) a b) [] (cost w bs) := by
  obtain ⟨ra,oa,la,va,Ha⟩ := ResultReissue.square_and_multiply u.role w q x
    u.pa u.py u.po u.pm u.seen u.bp u.ep bs qfit qbig hx
  obtain ⟨rb,ob,lb,vb,Hb⟩ := ResultReissue.square_and_multiply v.role w q y
    v.pa v.py v.po v.pm v.seen v.bp v.ep bs qfit qbig hy
  let a : Snap := ⟨ra,⟨u.bp,canonicalBits w x⟩,⟨bs.reverse++u.ep,[]⟩⟩
  let b : Snap := ⟨rb,⟨v.bp,canonicalBits w y⟩,⟨bs.reverse++v.ep,[]⟩⟩
  obtain ⟨na,ha,Ea⟩ := Ha
  obtain ⟨nb,hb,Eb⟩ := Hb
  have P := power_phase (.left · (v.power w q y bs)) (nextLeft (v.power w q y bs))
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (u.power w q x bs) (.done a.frame a.base a.exponent) na (congrArg Prod.fst Ea) rfl
  have Q := power_phase (.right a ·) (nextRight a)
    (by intro s h; cases s <;> first | rfl | cases h)
    (by intro s h; cases s <;> first | rfl | cases h)
    (v.power w q y bs) (.done b.frame b.base b.exponent) nb (congrArg Prod.fst Eb) rfl
  have P' : ChargedSegment tick (mounted u v w q x y bs) (.right a (v.power w q y bs)) [] (powerBudget w bs+1) := by
    obtain ⟨k,hk,F⟩ := P
    exact ⟨k,by omega,F⟩
  have Q' : ChargedSegment tick (.right a (v.power w q y bs)) (.compare a b false false false) [] (powerBudget w bs+1) := by
    obtain ⟨k,hk,F⟩ := Q
    exact ⟨k,by omega,F⟩
  have R := compare_residues a b w _ _ la lb va vb
  let sa := a.place ⟨a.word.rest.reverse ++ a.word.past, []⟩
  let sb := b.place ⟨b.word.rest.reverse ++ b.word.past, []⟩
  refine ⟨sa, sb, by simp [sa], by simp [sb], ?_, ?_,
    (P'.join Q').join ⟨w+1,Nat.le_refl _,R⟩⟩
  · exact consumedValue_place a w _ la va
  · exact consumedValue_place b w _ lb vb

theorem mounted_symbol (u v : Mount) (w q x y : Nat) (bs : List Bool)
    (qfit : q<2^w) (qbig : 1<q) (hx : x<q) (hy : y<q) :
    let A := x^(exponentFold bs 0)%q
    let B := y^(exponentFold bs 0)%q
    ∃ a b, ChargedSegment tick (mounted u v w q x y bs)
      (.done (decide (A≠0 ∧ B≠0 ∧ A≠B)) a b) [] (cost w bs) := by
  obtain ⟨a,b,_,_,_,_,h⟩ := mounted_symbol_values u v w q x y bs qfit qbig hx hy
  exact ⟨a,b,h⟩

end PrimeFieldTapeLedger.ReducedAddTape.ConductorScalarSymbolTape
