import FactorizationAlgebra.PublicHigherCutoffBase

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffSquarePrep

/-- Two occupied-bit pairs share the same copy/rewind clock. Neither
needs a supplied ruler, and a zero digit with its occupation bit set
is copied as data. -/
inductive CopyPhase where
  | forward
  | back (left right : FlatBaseWipeLanePhase)

structure Copy where
  phase : CopyPhase
  left : BaseBitPair
  right : BaseBitPair

def copyTick (s : Copy) : Copy × List Bool :=
  ((match s.phase with
    | .forward =>
        if (s.left false).current then
          ⟨.forward,wordBitKeep s.left .right,wordBitMove s.right (wordBitCode (s.left true).current) .right⟩
        else ⟨.back .rewindStart .rewindStart,s.left,s.right⟩
    | .back a b =>
        let l := (flatBaseWipeLaneTick ⟨a,s.left⟩).1
        let r := (flatBaseWipeLaneTick ⟨b,s.right⟩).1
        ⟨.back l.phase r.phase,l.pair,r.pair⟩),[])

private theorem copy_forward (a b : BaseBitPair) (past xs : List Bool)
    (X : WordBitView a ⟨past,xs⟩) (Y : WordBitView b ⟨past,[]⟩) :
    ∃ l r, execute copyTick (xs.length+1) ⟨.forward,a,b⟩ =
        (⟨.back .rewindStart .rewindStart,l,r⟩,[]) ∧
      WordBitView l ⟨xs.reverse++past,[]⟩ ∧ WordBitView r ⟨xs.reverse++past,[]⟩ := by
  induction xs generalizing a b past with
  | nil =>
      exact ⟨a,b,by simp [execute,copyTick,X.current false,wordBitRead],X,Y⟩
  | cons x xs ih =>
      let a' := wordBitKeep a .right
      let b' := wordBitMove b (wordBitCode x) .right
      have E : copyTick ⟨.forward,a,b⟩ = (⟨.forward,a',b'⟩,[]) := by
        simp [copyTick,X.current false,X.current true,wordBitRead,wordBitCode,a',b']
      obtain ⟨l,r,H,A,B⟩ := ih a' b' (x::past)
        (wordBitView_gather _ _ _ _ X) (wordBitView_writeRight _ ⟨past,[]⟩ _ Y)
      refine ⟨l,r,?_,?_,?_⟩
      · rw [show (x::xs).length+1 = (xs.length+1)+1 by rfl, execute.eq_2,E]
        exact H
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using A
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using B

private theorem twin_rewind (a b : FlatBaseWipeLane) (n : ℕ) :
    execute copyTick n ⟨.back a.phase b.phase,a.pair,b.pair⟩ =
      let l := (execute flatBaseWipeLaneTick n a).1
      let r := (execute flatBaseWipeLaneTick n b).1
      (⟨.back l.phase r.phase,l.pair,r.pair⟩,[]) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
      let l := (flatBaseWipeLaneTick a).1
      let r := (flatBaseWipeLaneTick b).1
      have E : copyTick ⟨.back a.phase b.phase,a.pair,b.pair⟩ =
          (⟨.back l.phase r.phase,l.pair,r.pair⟩,[]) := by cases a; cases b; rfl
      simp only [execute.eq_2,E,ih,List.nil_append,l,r]

/-- Copy the exact ordinary operand into a truly blank pair and rewind
both through their actual left-blank probes. -/
theorem copy_ordinary_exact (a b : BaseBitPair) (xs : List Bool)
    (X : WordBitView a ⟨[],xs⟩) (Y : WordBitView b ⟨[],[]⟩) :
    ∃ l r, execute copyTick (2*xs.length+3) ⟨.forward,a,b⟩ =
        (⟨.back .ready .ready,l,r⟩,[]) ∧ WordBitView l ⟨[],xs⟩ ∧ WordBitView r ⟨[],xs⟩ := by
  obtain ⟨a',b',C,A,B⟩ := copy_forward a b [] xs X Y
  simp only [List.append_nil] at A B
  obtain ⟨l,L,hL⟩ := flatBaseWipeRewindRun a' xs.reverse A
  obtain ⟨r,R,hR⟩ := flatBaseWipeRewindRun b' xs.reverse B
  simp only [List.length_reverse] at L R
  simp only [List.reverse_reverse] at hL hR
  refine ⟨l,r,?_,hL,hR⟩
  rw [show 2*xs.length+3 = (xs.length+1)+(xs.length+2) by omega,execute_add,C]
  have H := twin_rewind ⟨.rewindStart,a'⟩ ⟨.rewindStart,b'⟩ (xs.length+2)
  rw [L,R] at H
  exact H

/-- Logical schoolbook ports on the same six physical pairs: the two
copies, new blank product, and the three proven blank work ports. -/
def squareOrder : Fin 6 ↪ Fin 6 :=
  ⟨![2,3,4,0,1,5],by decide⟩

private def put {k : ℕ} {Lane : Type} [DecidableEq Lane]
    (s : WiredSchoolbookState k Lane) (j : Lane) (p : BaseBitPair) : WiredSchoolbookState k Lane :=
  {s with bank := Function.update s.bank j p}
@[simp] private theorem put_at {k : ℕ} {Lane : Type} [DecidableEq Lane]
    (s : WiredSchoolbookState k Lane) (j : Lane) (p : BaseBitPair) : (put s j p).bank j = p := by simp [put]
private theorem put_other {k : ℕ} {Lane : Type} [DecidableEq Lane]
    (s : WiredSchoolbookState k Lane) (i j : Lane) (p : BaseBitPair) (h : i ≠ j) :
    (put s j p).bank i = s.bank i := by simp [put,Function.update_of_ne h]
@[simp] private theorem put_self {k : ℕ} {Lane : Type} [DecidableEq Lane]
    (s : WiredSchoolbookState k Lane) (j : Lane) : put s j (s.bank j) = s := by simp [put]
@[simp] private theorem put_twice {k : ℕ} {Lane : Type} [DecidableEq Lane]
    (s : WiredSchoolbookState k Lane) (j : Lane) (p q : BaseBitPair) :
    put (put s j p) j q = put s j q := by simp [put,Function.update_idem]

private def putBoth {k : ℕ} {Lane : Type} [DecidableEq Lane]
    (s : WiredSchoolbookState k Lane) (i j : Lane) (p q : BaseBitPair) := put (put s i p) j q
private theorem putBoth_twice {k : ℕ} {Lane : Type} [DecidableEq Lane]
    (s : WiredSchoolbookState k Lane) (i j : Lane) (p q a b : BaseBitPair) :
    putBoth (putBoth s i j p q) i j a b = putBoth s i j a b := by
  cases s with
  | mk phase bank stack depth =>
    have H : ∀ z, (Function.update (Function.update (Function.update (Function.update bank i p) j q) i a) j b) z =
        (Function.update (Function.update bank i a) j b) z := by
      intro z
      by_cases hj : z = j
      · subst z; simp
      · by_cases hi : z = i
        · subst z; simp [Function.update_of_ne hj]
        · simp [Function.update_of_ne hj,Function.update_of_ne hi]
    simp only [putBoth,put,funext H]

private def clearReady : FlatBaseWipeLanePhase → Bool
  | .ready => true
  | _ => false
private def copyReady : CopyPhase → Bool
  | .back .ready .ready => true
  | _ => false

inductive Phase where
  | clear (first : Bool) (q : FlatBaseWipeLanePhase)
  | copy (q : CopyPhase)
  | done

structure State (k : ℕ) (Lane : Type) where
  phase : Phase
  board : WiredSchoolbookState k Lane

private def clearSlot (first : Bool) : Fin 6 := if first then 0 else 1

/-- Only the departed copies are erased. The live base stays on its
own pair and is duplicated to a disjoint, previously blank pair. -/
def step {k : ℕ} {Lane : Type} [DecidableEq Lane] (freezeCopy : Bool) (b : Fin 6 ↪ Lane)
    (s : State k Lane) : State k Lane × List Bool :=
  let w := s.board
  ((match s.phase with
  | .clear first q =>
      if clearReady q then
        ⟨if first then .clear false .gather else .copy .forward,w⟩
      else
        let j := b (clearSlot first)
        let a := (flatBaseWipeLaneTick ⟨q,w.bank j⟩).1
        ⟨.clear first a.phase,put w j a.pair⟩
  | .copy q =>
      if freezeCopy then s
      else if copyReady q then ⟨.done,{w with phase := .seed .left}⟩
      else
        let a := (copyTick ⟨q,w.bank (b 2),w.bank (b 3)⟩).1
        ⟨.copy a.phase,putBoth w (b 2) (b 3) a.left a.right⟩
  | .done => s),[])

/-- Ordinary preparation proceeds through the copy phase. The reset-only
caller selects the same rows with a frozen copy phase. -/
def tick {k : ℕ} {Lane : Type} [DecidableEq Lane] (b : Fin 6 ↪ Lane) :=
  step (k := k) false b

private theorem lift_first {A S : Type} (stop : A → Bool) (f : A → A × List Bool)
    (g : S → S × List Bool) (wrap : A → S)
    (nil : ∀ a, (f a).2 = [])
    (idle : ∀ a, stop a = true → f a = (a,[]))
    (go : ∀ a, stop a = false → g (wrap a) = (wrap (f a).1,[]))
    (n : ℕ) (a z : A) (H : execute f n a = (z,[])) :
    ∃ k ≤ n, execute g k (wrap a) = (wrap z,[]) := by
  induction n generalizing a with
  | zero =>
      have E : a = z := congrArg Prod.fst H
      subst a
      exact ⟨0,Nat.zero_le _,rfl⟩
  | succ n ih =>
      cases Q : stop a with
      | true =>
          have h : ∀ m, execute f m a = (a,[]) := by
            intro m
            induction m with
            | zero => rfl
            | succ m ih => simp only [execute.eq_2,idle a Q,ih,List.nil_append]
          rw [h] at H
          have E : a = z := congrArg Prod.fst H
          subst a
          exact ⟨0,Nat.zero_le _,rfl⟩
      | false =>
          have hnext : execute f n (f a).1 = (z,[]) := by
            simp only [execute.eq_2,nil,List.nil_append] at H
            exact H
          obtain ⟨m,hm,hM⟩ := ih (f a).1 hnext
          exact ⟨m+1,by omega,by simp only [execute.eq_2,go a Q,hM,List.nil_append]⟩

private theorem erase_one {k : ℕ} {Lane : Type} [DecidableEq Lane] (freezeCopy : Bool) (b : Fin 6 ↪ Lane)
    (s : WiredSchoolbookState k Lane) (first : Bool) (xs : List Bool)
    (H : WordBitView (s.bank (b (clearSlot first))) ⟨[],xs⟩) :
    ∃ a, ChargedSegment (step freezeCopy b) ⟨.clear first .gather,s⟩
        ⟨.clear first .ready,put s (b (clearSlot first)) a⟩ [] (eraseCost [] xs) ∧
      WordBitView a ⟨[],[]⟩ := by
  let j := b (clearSlot first)
  let wrap (q : FlatBaseWipeLane) : State k Lane := ⟨.clear first q.phase,put s j q.pair⟩
  obtain ⟨a,E,V⟩ := flatBaseWipeEraseRun (s.bank j) [] xs H
  have I (q : FlatBaseWipeLane) (h : clearReady q.phase = true) : flatBaseWipeLaneTick q = (q,[]) := by
    cases q with
    | mk phase p => cases phase <;> simp_all [clearReady,flatBaseWipeLaneTick]
  have G (q : FlatBaseWipeLane) (h : clearReady q.phase = false) :
      step freezeCopy b (wrap q) = (wrap (flatBaseWipeLaneTick q).1,[]) := by
    simp [wrap,step,h,j]
  obtain ⟨n,hn,J⟩ := lift_first (fun a : FlatBaseWipeLane => clearReady a.phase) flatBaseWipeLaneTick
    (step freezeCopy b) wrap (fun _ => rfl) I G _ _ _ E
  exact ⟨a,⟨n,hn,by simpa only [wrap,put_self] using J⟩,V⟩

private theorem copy_two {k : ℕ} {Lane : Type} [DecidableEq Lane] (b : Fin 6 ↪ Lane)
    (s : WiredSchoolbookState k Lane) (xs : List Bool)
    (X : WordBitView (s.bank (b 2)) ⟨[],xs⟩) (Y : WordBitView (s.bank (b 3)) ⟨[],[]⟩) :
    ∃ l r, ChargedSegment (tick b) ⟨.copy .forward,s⟩
      ⟨.copy (.back .ready .ready),putBoth s (b 2) (b 3) l r⟩ [] (2*xs.length+3) ∧
      WordBitView l ⟨[],xs⟩ ∧ WordBitView r ⟨[],xs⟩ := by
  let wrap (q : Copy) : State k Lane := ⟨.copy q.phase,putBoth s (b 2) (b 3) q.left q.right⟩
  obtain ⟨l,r,H,L,R⟩ := copy_ordinary_exact _ _ xs X Y
  have ne : b 2 ≠ b 3 := fun e => (by decide : (2 : Fin 6) ≠ 3) (b.injective e)
  have I (q : Copy) (h : copyReady q.phase = true) : copyTick q = (q,[]) := by
    cases q with
    | mk phase a b =>
        cases phase with
        | forward => simp [copyReady] at h
        | back u v => cases u <;> cases v <;> simp_all [copyReady,copyTick,flatBaseWipeLaneTick]
  have G (q : Copy) (h : copyReady q.phase = false) :
      tick b (wrap q) = (wrap (copyTick q).1,[]) := by
    have L0 : (putBoth s (b 2) (b 3) q.left q.right).bank (b 2) = q.left := by
      simp only [putBoth,put_other _ _ _ _ ne,put_at]
    have R0 : (putBoth s (b 2) (b 3) q.left q.right).bank (b 3) = q.right := by
      simp only [putBoth,put_at]
    simp only [wrap,tick,step,h,Bool.false_eq_true,ite_false,L0,R0,putBoth_twice]
  obtain ⟨n,hn,J⟩ := lift_first (fun q : Copy => copyReady q.phase) copyTick (tick b) wrap
    (fun _ => rfl) I G _ _ _ H
  exact ⟨l,r,⟨n,hn,by simpa only [wrap,putBoth,put_self] using J⟩,L,R⟩

private theorem one {k : ℕ} {Lane : Type} [DecidableEq Lane] (b : Fin 6 ↪ Lane) {s z : State k Lane}
    (H : tick b s = (z,[])) : ChargedSegment (tick b) s z [] 1 :=
  ⟨1,by decide,by simp [execute,H]⟩

def prepBudget (x y m : ℕ) : ℕ := (2*x+2)+1+(2*y+2)+1+(2*m+3)+1

/-- The shared paid reset removes only the two retired copies. A caller
can stop before the copy phase to load a different second operand. -/
theorem clear_retired_using {k : ℕ} {Lane : Type} [DecidableEq Lane] (freezeCopy : Bool) (b : Fin 6 ↪ Lane)
    (s : WiredSchoolbookState k Lane) (xs ys : List Bool)
    (X : WordBitView (s.bank (b 0)) ⟨[],xs⟩) (Y : WordBitView (s.bank (b 1)) ⟨[],ys⟩) :
    ∃ z, WordBitView (z.bank (b 0)) ⟨[],[]⟩ ∧ WordBitView (z.bank (b 1)) ⟨[],[]⟩ ∧
      z.stack = s.stack ∧ z.depth = s.depth ∧
      (∀ j, j ≠ b 0 → j ≠ b 1 → z.bank j = s.bank j) ∧
      ChargedSegment (step freezeCopy b) ⟨.clear true .gather,s⟩ ⟨.copy .forward,z⟩ []
        ((2*xs.length+2)+1+(2*ys.length+2)+1) := by
  have ne {i j : Fin 6} (h : i ≠ j) : b i ≠ b j := fun e => h (b.injective e)
  obtain ⟨p,hP,pV⟩ := erase_one freezeCopy b s true xs X
  let u := put s (b 0) p
  have Y' : WordBitView (u.bank (b 1)) ⟨[],ys⟩ := by
    rw [show u.bank (b 1) = s.bank (b 1) from put_other _ _ _ _ (ne (by decide))]
    exact Y
  obtain ⟨q,hQ,qV⟩ := erase_one freezeCopy b u false ys Y'
  let v := put u (b 1) q
  have E₁ : WordBitView (v.bank (b 0)) ⟨[],[]⟩ := by
    rw [show v.bank (b 0) = u.bank (b 0) from put_other _ _ _ _ (ne (by decide))]
    simpa only [u,put_at] using pV
  have E₂ : WordBitView (v.bank (b 1)) ⟨[],[]⟩ := by simpa only [v,put_at] using qV
  have eP : ChargedSegment (step freezeCopy b) ⟨.clear true .ready,u⟩ ⟨.clear false .gather,u⟩ [] 1 :=
    ⟨1,by decide,rfl⟩
  have eQ : ChargedSegment (step freezeCopy b) ⟨.clear false .ready,v⟩ ⟨.copy .forward,v⟩ [] 1 :=
    ⟨1,by decide,rfl⟩
  refine ⟨v,E₁,E₂,rfl,rfl,?_,?_⟩
  · intro j h₀ h₁
    simp only [v,u,put_other _ _ _ _ h₁,put_other _ _ _ _ h₀]
  · have K := ((hP.join eP).join hQ).join eQ
    simpa only [List.nil_append,eraseCost,List.length_nil,Nat.zero_add,clearSlot,ite_true,
      Bool.false_eq_true,ite_false] using K

/-- The same paid clear prefix in the ordinary square controller. -/
theorem clear_retired {k : ℕ} {Lane : Type} [DecidableEq Lane] (b : Fin 6 ↪ Lane)
    (s : WiredSchoolbookState k Lane) (xs ys : List Bool)
    (X : WordBitView (s.bank (b 0)) ⟨[],xs⟩) (Y : WordBitView (s.bank (b 1)) ⟨[],ys⟩) :
    ∃ z, WordBitView (z.bank (b 0)) ⟨[],[]⟩ ∧ WordBitView (z.bank (b 1)) ⟨[],[]⟩ ∧
      z.stack = s.stack ∧ z.depth = s.depth ∧
      (∀ j, j ≠ b 0 → j ≠ b 1 → z.bank j = s.bank j) ∧
      ChargedSegment (tick b) ⟨.clear true .gather,s⟩ ⟨.copy .forward,z⟩ []
        ((2*xs.length+2)+1+(2*ys.length+2)+1) :=
  clear_retired_using false b s xs ys X Y

/-- The measured source really becomes two standard multiplier
operands, and the other four selected slots are blank at reseeding.
The scope is square preparation, not the subsequent multiplication. -/
theorem prepare_square {k : ℕ} {Lane : Type} [DecidableEq Lane] (b : Fin 6 ↪ Lane)
    (s : WiredSchoolbookState k Lane) (xs ys bits : List Bool)
    (X : WordBitView (s.bank (b 0)) ⟨[],xs⟩) (Y : WordBitView (s.bank (b 1)) ⟨[],ys⟩)
    (V : WordBitView (s.bank (b 2)) ⟨[],bits⟩)
    (A : WordBitView (s.bank (b 3)) ⟨[],[]⟩) (B : WordBitView (s.bank (b 4)) ⟨[],[]⟩)
    (C : WordBitView (s.bank (b 5)) ⟨[],[]⟩) :
    ∃ z, z.phase = .seed .left ∧
      WordBitView (z.bank ((squareOrder.trans b) 0)) ⟨[],bits⟩ ∧
      WordBitView (z.bank ((squareOrder.trans b) 1)) ⟨[],bits⟩ ∧
      (∀ j : Fin 4, WordBitView (z.bank ((squareOrder.trans b) (Fin.natAdd 2 j))) ⟨[],[]⟩) ∧
      z.stack = s.stack ∧ z.depth = s.depth ∧
      (∀ j, (∀ i, j ≠ b i) → z.bank j = s.bank j) ∧
      ChargedSegment (tick b) ⟨.clear true .gather,s⟩ ⟨.done,z⟩ [] (prepBudget xs.length ys.length bits.length) := by
  have ne {i j : Fin 6} (h : i ≠ j) : b i ≠ b j := fun e => h (b.injective e)
  obtain ⟨v,putP,putQ,hSt,hDe,K,hClear⟩ := clear_retired b s xs ys X Y
  have keep (i : Fin 6) (h₁ : i ≠ 0) (h₂ : i ≠ 1) : v.bank (b i) = s.bank (b i) :=
    K _ (ne h₁) (ne h₂)
  have V' : WordBitView (v.bank (b 2)) ⟨[],bits⟩ := by rw [keep 2 (by decide) (by decide)]; exact V
  have A' : WordBitView (v.bank (b 3)) ⟨[],[]⟩ := by rw [keep 3 (by decide) (by decide)]; exact A
  obtain ⟨l,r,hC,lV,rV⟩ := copy_two b v bits V' A'
  let o := putBoth v (b 2) (b 3) l r
  let z : WiredSchoolbookState k Lane := {o with phase := .seed .left}
  have eC := one b (s := ⟨.copy (.back .ready .ready),o⟩) (z := ⟨.done,z⟩) rfl
  have off (i : Fin 6) (h₂ : i ≠ 2) (h₃ : i ≠ 3) : o.bank (b i) = v.bank (b i) :=
    (put_other _ _ _ _ (ne h₃)).trans (put_other _ _ _ _ (ne h₂))
  refine ⟨z,rfl,?_,?_,?_,hSt,hDe,?_,?_⟩
  · have E : o.bank (b 2) = l := by
      change (put (put v (b 2) l) (b 3) r).bank (b 2) = l
      rw [put_other _ _ _ _ (ne (by decide)),put_at]
    change WordBitView (o.bank (b 2)) ⟨[],bits⟩
    rwa [E]
  · change WordBitView (o.bank (b 3)) ⟨[],bits⟩
    simpa only [o,putBoth,put_at] using rV
  · intro j
    fin_cases j
    · change WordBitView (o.bank (b 4)) ⟨[],[]⟩
      rw [off 4 (by decide) (by decide),keep 4 (by decide) (by decide)]
      exact B
    · change WordBitView (o.bank (b 0)) ⟨[],[]⟩
      rw [off 0 (by decide) (by decide)]
      exact putP
    · change WordBitView (o.bank (b 1)) ⟨[],[]⟩
      rw [off 1 (by decide) (by decide)]
      exact putQ
    · change WordBitView (o.bank (b 5)) ⟨[],[]⟩
      rw [off 5 (by decide) (by decide),keep 5 (by decide) (by decide)]
      exact C
  · intro j h
    change o.bank j = s.bank j
    rw [show o.bank j = v.bank j from (put_other _ _ _ _ (h 3)).trans (put_other _ _ _ _ (h 2))]
    exact K j (h 0) (h 1)
  · simpa only [List.nil_append,prepBudget] using (hClear.join hC).join eC

end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffSquarePrep
