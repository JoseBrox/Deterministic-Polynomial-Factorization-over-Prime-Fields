import FactorizationAlgebra.PublicHigherCutoffFourth

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffScale

open PublicHigherNormalizeRows (Row)
open PublicHigherCutoffOperands (Work)
open PublicHigherCutoffSquarePrep (squareOrder)
open PublicHigherCutoffFourth (FourthReady fourthBits)
open PrimeFieldFactorization.PublicFactorOutputCodec (width readCanonicalBits)
open UnaryIndexTape (ready)

def constantWord (C : ℕ) : List Bool := canonicalBits (width C) C

theorem constantWord_value (C : ℕ) : represented id (constantWord C) = C :=
  readCanonicalBits (width C) C (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)

inductive ROMPhase (C : ℕ) where
  | write (pos : Fin ((constantWord C).length+1))
  | back (phase : FlatBaseWipeLanePhase)

structure ROM (C : ℕ) where
  phase : ROMPhase C
  pair : BaseBitPair

/-- The index ranges over fixed finite control for C, not a supplied
binary packet. Every written coefficient and head move is charged. -/
def romTick {C : ℕ} (a : ROM C) : ROM C × List Bool :=
  ((match a.phase with
    | .write i =>
        if h : i.val < (constantWord C).length then
          ⟨.write ⟨i.val+1,by omega⟩,wordBitMove a.pair (wordBitCode (constantWord C)[i.val]) .right⟩
        else ⟨.back .rewindStart,a.pair⟩
    | .back q =>
        let z := (flatBaseWipeLaneTick ⟨q,a.pair⟩).1
        ⟨.back z.phase,z.pair⟩),[])

private theorem rom_forward (C k i : ℕ) (H : i+k = (constantWord C).length) (a : BaseBitPair)
    (V : WordBitView a ⟨((constantWord C).take i).reverse,[]⟩) :
    ∃ b, execute (romTick (C := C)) (k+1) ⟨.write ⟨i,by omega⟩,a⟩ =
      (⟨.back .rewindStart,b⟩,[]) ∧ WordBitView b ⟨(constantWord C).reverse,[]⟩ := by
  induction k generalizing i a with
  | zero =>
      have hi : i = (constantWord C).length := by omega
      refine ⟨a,?_,?_⟩
      · simp [execute,romTick,hi]
      · simpa only [List.take_of_length_le (l := constantWord C) (by omega : (constantWord C).length ≤ i)] using V
  | succ k ih =>
      have hi : i < (constantWord C).length := by omega
      let x := (constantWord C)[i]'hi
      let b := wordBitMove a (wordBitCode x) .right
      have E : romTick (C := C) ⟨.write ⟨i,by omega⟩,a⟩ =
          (⟨.write ⟨i+1,by omega⟩,b⟩,[]) := by simp [romTick,hi,x,b]
      have W : WordBitView b ⟨((constantWord C).take (i+1)).reverse,[]⟩ := by
        rw [List.take_succ_eq_append_getElem hi]
        simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,List.tail_nil,x,b] using
          wordBitView_writeRight a ⟨((constantWord C).take i).reverse,[]⟩ x V
      obtain ⟨z,hz,hV⟩ := ih (i+1) (by omega) b W
      refine ⟨z,?_,hV⟩
      rw [show k.succ+1 = (k+1)+1 by rfl,execute.eq_2,E]
      exact hz

private theorem rom_back (C n : ℕ) (a : FlatBaseWipeLane) :
    execute (romTick (C := C)) n ⟨.back a.phase,a.pair⟩ =
      let z := execute flatBaseWipeLaneTick n a
      (⟨.back z.1.phase,z.1.pair⟩,z.2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      let s := (flatBaseWipeLaneTick a).1
      have H : romTick (C := C) ⟨.back a.phase,a.pair⟩ = (⟨.back s.phase,s.pair⟩,[]) := by cases a; rfl
      have E : flatBaseWipeLaneTick a = (s,[]) := rfl
      simp only [execute.eq_2,H,E,ih,List.nil_append]

def writeCost (C : ℕ) := 2*(constantWord C).length+3

/-- The constant is written to genuinely blank work, then physically
rewound. For C=0 the occupied zero still has its own write. -/
theorem rom_exact (C : ℕ) (a : BaseBitPair) (V : WordBitView a ⟨[],[]⟩) :
    ∃ b, execute romTick (writeCost C) (⟨.write 0,a⟩ : ROM C) = (⟨.back .ready,b⟩,[]) ∧
      WordBitView b ⟨[],constantWord C⟩ := by
  obtain ⟨p,hP,P⟩ := rom_forward C (constantWord C).length 0 (Nat.zero_add _) a V
  have zero : (⟨0,Nat.zero_lt_succ _⟩ : Fin ((constantWord C).length+1)) = 0 := by
    apply Fin.ext
    simp
  rw [zero] at hP
  obtain ⟨b,hB,B⟩ := flatBaseWipeRewindRun p (constantWord C).reverse P
  simp only [List.length_reverse] at hB
  have H := rom_back C ((constantWord C).length+2) ⟨.rewindStart,p⟩
  rw [hB] at H
  refine ⟨b,?_,?_⟩
  · rw [show writeCost C = ((constantWord C).length+1)+((constantWord C).length+2) by unfold writeCost; omega,
      execute_add,hP]
    exact H
  · simpa only [List.reverse_reverse] using B

def powerWire : Fin 6 ↪ Fin 6 := squareOrder.trans squareOrder
def thresholdWire : Fin 6 ↪ Fin 6 := squareOrder.trans powerWire

/-- The existing work pair returned blank by the cutoff multiplication. -/
abbrev TagPairBlank {k : ℕ} (z : WiredSchoolbookState k (Fin 6)) : Prop :=
  WordBitView (z.bank (thresholdWire 3)) ⟨[],[]⟩

/-- Literal physical word layout after the scaled cutoff multiplication:
two retained operands, its original product, and three blank work pairs. -/
def scaleWord (C : ℕ) (bits product : List Bool) (i : Fin 6) : WordHead :=
  ⟨[],(![[],bits,constantWord C,product,[],[]] : Fin 6 → List Bool) i⟩

def ScaleViews (C : ℕ) (bits product : List Bool)
    {k : ℕ} (z : WiredSchoolbookState k (Fin 6)) : Prop :=
  ∀ i, WordBitView (z.bank i) (scaleWord C bits product i)

/-- The same fixed cutoff table, except for the tag pair that only
the subsequent ordinary writer owns. This is proof-only. -/
def RetainedScale (C : ℕ) {k : ℕ} (z : WiredSchoolbookState k (Fin 6)) : Prop :=
  ∃ bits, ∀ i, i≠thresholdWire 3 →
    WordBitView (z.bank i) (scaleWord C bits (flatBaseMixedProduct bits (constantWord C)) i)

/-- Keep a proof about the very same retired fourth-power word through a
phase that may borrow only the tag pair. No runtime owner is changed. -/
def RetainedScaleWithin (C : ℕ) {k : ℕ} (z : WiredSchoolbookState k (Fin 6))
    (valid : List Bool → Prop) : Prop :=
  ∃ bits, valid bits ∧ ∀ i, i≠thresholdWire 3 →
    WordBitView (z.bank i) (scaleWord C bits (flatBaseMixedProduct bits (constantWord C)) i)

theorem RetainedScaleWithin.forget {C k : ℕ} {z : WiredSchoolbookState k (Fin 6)}
    {valid : List Bool → Prop} (H : RetainedScaleWithin C z valid) :
    RetainedScale C z := by
  obtain ⟨bits,_,W⟩ := H
  exact ⟨bits,W⟩

/-- At the comparison exit, the designated fourth-power operand is still
literally the input word to the cutoff multiplication. -/
theorem ScaleViews.retainWithinAfterCompare {C k : ℕ} {a z : WiredSchoolbookState k (Fin 6)}
    {bits : List Bool} {valid : List Bool → Prop}
    (V : ScaleViews C bits (flatBaseMixedProduct bits (constantWord C)) a)
    (product : WordBitView (z.bank (thresholdWire 2)) ⟨[],flatBaseMixedProduct bits (constantWord C)⟩)
    (keep : ∀ i, i≠thresholdWire 2 → z.bank i=a.bank i) (hv : valid bits) :
    RetainedScaleWithin C z valid := by
  refine ⟨bits,hv,?_⟩
  intro i _
  by_cases E : i=thresholdWire 2
  · subst i
    exact product
  · rw [keep _ E]
    exact V i

/-- The cutoff comparison provides the actual restored product pair
and leaves every other pair untouched. -/
theorem ScaleViews.retainAfterCompare {C k : ℕ} {a z : WiredSchoolbookState k (Fin 6)}
    {bits : List Bool}
    (V : ScaleViews C bits (flatBaseMixedProduct bits (constantWord C)) a)
    (product : WordBitView (z.bank (thresholdWire 2)) ⟨[],flatBaseMixedProduct bits (constantWord C)⟩)
    (keep : ∀ i, i≠thresholdWire 2 → z.bank i=a.bank i) :
    RetainedScale C z :=
  (V.retainWithinAfterCompare (valid := fun _ => True) product keep trivial).forget

private theorem ScaleViews.ofProduct {C k : ℕ} {a z : WiredSchoolbookState k (Fin 6)}
    {bits : List Bool} (M : WiredSchoolbookReceipt thresholdWire a z bits (constantWord C)) :
    ScaleViews C bits (flatBaseMixedProduct bits (constantWord C)) z := by
  intro i
  fin_cases i
  · exact M.clean 1
  · exact M.left
  · exact M.right
  · exact M.product
  · exact M.clean 0
  · exact M.clean 2

private def putConst {k : ℕ} (s : WiredSchoolbookState k (Fin 6)) (a : BaseBitPair) : WiredSchoolbookState k (Fin 6) :=
  {s with bank := Function.update s.bank (powerWire 3) a}

@[simp] private theorem put_at {k : ℕ} (s : WiredSchoolbookState k (Fin 6)) (a : BaseBitPair) :
    (putConst s a).bank (powerWire 3) = a := by simp [putConst]
@[simp] private theorem put_self {k : ℕ} (s : WiredSchoolbookState k (Fin 6)) :
    putConst s (s.bank (powerWire 3)) = s := by simp [putConst]
@[simp] private theorem put_twice {k : ℕ} (s : WiredSchoolbookState k (Fin 6)) (a b : BaseBitPair) :
    putConst (putConst s a) b = putConst s b := by simp [putConst,Function.update_idem]

inductive State (C k : ℕ) where
  | prior (s : PublicHigherCutoffFourth.State k)
  | clearing (r : Row) (d w : UnaryIndexTape.State) (s : PublicHigherCutoffSquarePrep.State k (Fin 6))
  | loading (r : Row) (d w : UnaryIndexTape.State) (s : WiredSchoolbookState k (Fin 6)) (p : ROMPhase C)
  | running (r : Row) (d w : UnaryIndexTape.State) (s : WiredSchoolbookState k (Fin 6))

private def clearReady {k : ℕ} (s : PublicHigherCutoffSquarePrep.State k (Fin 6)) : Bool :=
  match s.phase with | .copy .forward => true | _ => false
private def romReady {C : ℕ} (s : ROM C) : Bool :=
  match s.phase with | .back .ready => true | _ => false
private def powReady {k : ℕ} : PublicHigherCutoffFourth.State k → Bool
  | .powered _ _ _ _ => true
  | _ => false

def tick {C k : ℕ} : State C k → State C k × List Bool
  | .prior s =>
      match s with
      | .powered r d w b => (.clearing r d w ⟨.clear true .gather,b⟩,[])
      | _ =>
          let a := PublicHigherCutoffFourth.tick s
          (.prior a.1,a.2)
  | .clearing r d w s =>
      if clearReady s then (.loading r d w s.board (.write 0),[])
      else
        let a := PublicHigherCutoffSquarePrep.step true powerWire s
        (.clearing r d w a.1,a.2)
  | .loading r d w s p =>
      let q : ROM C := ⟨p,s.bank (powerWire 3)⟩
      if romReady q then (.running r d w {s with phase := .seed .left},[])
      else
        let a := romTick q
        (.loading r d w (putConst s a.1.pair) a.1.phase,a.2)
  | .running r d w s =>
      let a := wiredSchoolbookTick thresholdWire s
      (.running r d w a.1,a.2)

private theorem one {C k : ℕ} {s z : State C k} (H : tick s = (z,[])) :
    ChargedSegment tick s z [] 1 := ⟨1,by decide,by simp [execute,H]⟩

private theorem mul_lift {C k : ℕ} (n : ℕ) (r : Row) (d w : UnaryIndexTape.State)
    (b : WiredSchoolbookState k (Fin 6)) :
    execute (tick (C := C)) n (.running r d w b) =
      let a := execute (wiredSchoolbookTick thresholdWire) n b
      (.running r d w a.1,a.2) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

def scaleBudget (C x y m : ℕ) :=
  1+((2*x+2)+1+(2*y+2)+1)+1+writeCost C+1+flatBaseMixedPhysicalBudget m (constantWord C).length

open PublicHigherCutoffFourth (before_switch)

theorem scale_on_bank_with_views (C : ℕ) {k : ℕ} (r : Row) (d w : UnaryIndexTape.State) (s : WiredSchoolbookState k (Fin 6))
    (xs ys bits : List Bool)
    (X : WordBitView (s.bank (powerWire 0)) ⟨[],xs⟩) (Y : WordBitView (s.bank (powerWire 1)) ⟨[],ys⟩)
    (V : WordBitView (s.bank (powerWire 2)) ⟨[],bits⟩)
    (A : WordBitView (s.bank (powerWire 3)) ⟨[],[]⟩) (B : WordBitView (s.bank (powerWire 4)) ⟨[],[]⟩)
    (F : WordBitView (s.bank (powerWire 5)) ⟨[],[]⟩) :
    ∃ z, (∃ lanes, z.phase = .wipe .ready lanes) ∧
      WordBitView (z.bank (thresholdWire 2)) ⟨[],flatBaseMixedProduct bits (constantWord C)⟩ ∧
      represented id (flatBaseMixedProduct bits (constantWord C)) = C * represented id bits ∧
      z.stack = s.stack ∧ z.depth = s.depth ∧
      ChargedSegment (tick (C := C)) (.prior (.powered r d w s)) (.running r d w z) []
        (scaleBudget C xs.length ys.length bits.length) ∧
      ScaleViews C bits (flatBaseMixedProduct bits (constantWord C)) z := by
  obtain ⟨u,u0,u1,hSt,hDe,K,hClear⟩ :=
    PublicHigherCutoffSquarePrep.clear_retired_using true powerWire s xs ys X Y
  have ne {i j : Fin 6} (h : i ≠ j) : powerWire i ≠ powerWire j := fun e => h (powerWire.injective e)
  have keep (i : Fin 6) (h₁ : i ≠ 0) (h₂ : i ≠ 1) : u.bank (powerWire i) = s.bank (powerWire i) :=
    K _ (ne h₁) (ne h₂)
  have A' : WordBitView (u.bank (powerWire 3)) ⟨[],[]⟩ := by rw [keep 3 (by decide) (by decide)]; exact A
  have cIdle (q : PublicHigherCutoffSquarePrep.State k (Fin 6)) (h : clearReady q = true) :
      PublicHigherCutoffSquarePrep.step true powerWire q = (q,[]) := by
    cases q with
    | mk phase bank =>
        cases phase with
        | clear a b => simp [clearReady] at h
        | copy a => cases a <;> simp_all [clearReady,PublicHigherCutoffSquarePrep.step]
        | done => rfl
  obtain ⟨i,hi,hiE⟩ := hClear
  obtain ⟨j,hj,hJ⟩ := before_switch clearReady (PublicHigherCutoffSquarePrep.step true powerWire)
    (tick (C := C)) (State.clearing r d w) cIdle (by intro a h; simp [tick,h]) _ _ _ _ hiE
  have clear : ChargedSegment (tick (C := C)) (.clearing r d w ⟨.clear true .gather,s⟩)
      (.clearing r d w ⟨.copy .forward,u⟩) [] ((2*xs.length+2)+1+(2*ys.length+2)+1) := ⟨j,by omega,hJ⟩
  obtain ⟨p,hP,hV⟩ := rom_exact C (u.bank (powerWire 3)) A'
  let wrap (q : ROM C) : State C k := .loading r d w (putConst u q.pair) q.phase
  have rIdle (q : ROM C) (h : romReady q = true) : romTick q = (q,[]) := by
    cases q with
    | mk phase pair =>
        cases phase with
        | write i => simp [romReady] at h
        | back a => cases a <;> simp_all [romReady,romTick,flatBaseWipeLaneTick]
  have rGo (q : ROM C) (h : romReady q = false) : tick (wrap q) = (wrap (romTick q).1,(romTick q).2) := by
    simp only [wrap,tick,put_at,h,Bool.false_eq_true,ite_false,put_twice]
  obtain ⟨n,hn,hN⟩ := before_switch romReady romTick tick wrap rIdle rGo _ _ _ _ hP
  let v := putConst u p
  have load : ChargedSegment tick (.loading r d w u (.write 0))
      (.loading r d w v (.back .ready)) [] (writeCost C) :=
    ⟨n,hn,by simpa only [wrap,v,put_self] using hN⟩
  let seed : WiredSchoolbookState k (Fin 6) := {v with phase := .seed .left}
  have e0 := one (s := State.prior (C := C) (.powered r d w s))
    (z := State.clearing r d w ⟨.clear true .gather,s⟩) rfl
  have e1 := one (s := State.clearing (C := C) r d w ⟨.copy .forward,u⟩)
    (z := State.loading r d w u (.write 0)) rfl
  have e2 := one (s := State.loading (C := C) r d w v (.back .ready))
    (z := State.running r d w seed) rfl
  have off (i : Fin 6) (h : i ≠ 3) : v.bank (powerWire i) = u.bank (powerWire i) := by
    simp [v,putConst,Function.update_of_ne (ne h)]
  have lV : WordBitView (seed.bank (thresholdWire 0)) ⟨[],bits⟩ := by
    change WordBitView (v.bank (powerWire 2)) _
    rw [off 2 (by decide),keep 2 (by decide) (by decide)]
    exact V
  have rV : WordBitView (seed.bank (thresholdWire 1)) ⟨[],constantWord C⟩ := by
    change WordBitView (v.bank (powerWire 3)) _
    simpa only [v,put_at] using hV
  have blank (j : Fin 4) : WordBitView (seed.bank (thresholdWire (Fin.natAdd 2 j))) ⟨[],[]⟩ := by
    fin_cases j
    · change WordBitView (v.bank (powerWire 4)) _
      rw [off 4 (by decide),keep 4 (by decide) (by decide)]
      exact B
    · change WordBitView (v.bank (powerWire 0)) _
      rw [off 0 (by decide)]
      exact u0
    · change WordBitView (v.bank (powerWire 1)) _
      rw [off 1 (by decide)]
      exact u1
    · change WordBitView (v.bank (powerWire 5)) _
      rw [off 5 (by decide),keep 5 (by decide) (by decide)]
      exact F
  obtain ⟨z,M⟩ := mountedWiredSchoolbookProduct thresholdWire seed bits (constantWord C) rfl lV rV blank
  obtain ⟨m,hm,hM⟩ := M.steps
  have mul : ChargedSegment (tick (C := C)) (.running r d w seed) (.running r d w z) []
      (flatBaseMixedPhysicalBudget bits.length (constantWord C).length) := ⟨m,hm,by rw [mul_lift,hM]⟩
  have val := M.value
  rw [constantWord_value,Nat.mul_comm] at val
  have Run := ((((e0.join clear).join e1).join load).join e2).join mul
  exact ⟨z,M.phase,M.product,val,M.stack.trans hSt,M.depth.trans hDe,Run,ScaleViews.ofProduct M⟩

theorem scale_on_bank (C : ℕ) {k : ℕ} (r : Row) (d w : UnaryIndexTape.State) (s : WiredSchoolbookState k (Fin 6))
    (xs ys bits : List Bool)
    (X : WordBitView (s.bank (powerWire 0)) ⟨[],xs⟩) (Y : WordBitView (s.bank (powerWire 1)) ⟨[],ys⟩)
    (V : WordBitView (s.bank (powerWire 2)) ⟨[],bits⟩)
    (A : WordBitView (s.bank (powerWire 3)) ⟨[],[]⟩) (B : WordBitView (s.bank (powerWire 4)) ⟨[],[]⟩)
    (F : WordBitView (s.bank (powerWire 5)) ⟨[],[]⟩) :
    ∃ z, (∃ lanes, z.phase = .wipe .ready lanes) ∧
      WordBitView (z.bank (thresholdWire 2)) ⟨[],flatBaseMixedProduct bits (constantWord C)⟩ ∧
      represented id (flatBaseMixedProduct bits (constantWord C)) = C * represented id bits ∧
      z.stack = s.stack ∧ z.depth = s.depth ∧
      ChargedSegment (tick (C := C)) (.prior (.powered r d w s)) (.running r d w z) []
        (scaleBudget C xs.length ys.length bits.length) ∧ TagPairBlank z := by
  obtain ⟨z,P,V,A,S,D,R,views⟩ := scale_on_bank_with_views C r d w s xs ys bits X Y V A B F
  exact ⟨z,P,V,A,S,D,R,views (thresholdWire 3)⟩

private theorem powIdle {k : ℕ} (s : PublicHigherCutoffFourth.State k) (h : powReady s = true) :
    PublicHigherCutoffFourth.tick s = (s,[]) := by cases s <;> simp_all [powReady,PublicHigherCutoffFourth.tick]

private theorem powGo {C k : ℕ} (s : PublicHigherCutoffFourth.State k) (h : powReady s = false) :
    tick (C := C) (.prior s) = (.prior (PublicHigherCutoffFourth.tick s).1,(PublicHigherCutoffFourth.tick s).2) := by
  cases s <;> first | rfl | simp [powReady] at h

/-- Start scaling from the actual fourth-power receipt. C is a fixed
machine parameter and all its occupied cells are written by this run. -/
theorem from_fourth_with_views (C : ℕ) {k : ℕ} (s : PublicHigherCutoffFourth.State k)
    (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))
    (bits out : List Bool) (t : ℕ) (R : FourthReady b bits)
    (H : ChargedSegment PublicHigherCutoffFourth.tick s (.powered r d w b) out t) :
    ∃ z, (∃ lanes, z.phase = .wipe .ready lanes) ∧
      WordBitView (z.bank (thresholdWire 2)) ⟨[],flatBaseMixedProduct (fourthBits bits) (constantWord C)⟩ ∧
      represented id (flatBaseMixedProduct (fourthBits bits) (constantWord C)) =
        C * represented id (fourthBits bits) ∧
      z.stack = b.stack ∧ z.depth = b.depth ∧
      ChargedSegment (tick (C := C)) (.prior s) (.running r d w z) out
        (t+scaleBudget C (flatBaseMixedProduct bits bits).length (flatBaseMixedProduct bits bits).length
          (fourthBits bits).length) ∧
      ScaleViews C (fourthBits bits) (flatBaseMixedProduct (fourthBits bits) (constantWord C)) z := by
  obtain ⟨i,hi,hE⟩ := H
  obtain ⟨j,hj,hJ⟩ := before_switch powReady PublicHigherCutoffFourth.tick (tick (C := C)) State.prior
    powIdle powGo _ _ _ _ hE
  have prior : ChargedSegment (tick (C := C)) (.prior s) (.prior (.powered r d w b)) out t := ⟨j,by omega,hJ⟩
  obtain ⟨z,p,V,val,hSt,hDe,hScale,views⟩ :=
    scale_on_bank_with_views C r d w b _ _ _ R.left R.right R.product (R.clean 0) (R.clean 1) (R.clean 2)
  exact ⟨z,p,V,val,hSt,hDe,by simpa only [List.append_nil] using prior.join hScale,views⟩

theorem from_fourth (C : ℕ) {k : ℕ} (s : PublicHigherCutoffFourth.State k)
    (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))
    (bits out : List Bool) (t : ℕ) (R : FourthReady b bits)
    (H : ChargedSegment PublicHigherCutoffFourth.tick s (.powered r d w b) out t) :
    ∃ z, (∃ lanes, z.phase = .wipe .ready lanes) ∧
      WordBitView (z.bank (thresholdWire 2)) ⟨[],flatBaseMixedProduct (fourthBits bits) (constantWord C)⟩ ∧
      represented id (flatBaseMixedProduct (fourthBits bits) (constantWord C)) =
        C * represented id (fourthBits bits) ∧
      z.stack = b.stack ∧ z.depth = b.depth ∧
      ChargedSegment (tick (C := C)) (.prior s) (.running r d w z) out
        (t+scaleBudget C (flatBaseMixedProduct bits bits).length (flatBaseMixedProduct bits bits).length
          (fourthBits bits).length) ∧ TagPairBlank z := by
  obtain ⟨z,P,V,A,S,D,R,views⟩ := from_fourth_with_views C s r d w b bits out t R H
  exact ⟨z,P,V,A,S,D,R,views (thresholdWire 3)⟩

section Raw

open PublicHigherNormalizeRows (packetResult rowBudget)
variable {p k : ℕ} [Fact p.Prime]

def fromRaw (C p : ℕ) (src : List Bool) (a b : BaseBitPair) (w : Work k) : State C k :=
  .prior (PublicHigherCutoffFourth.fromRaw p src a b w)

theorem raw_cutoff_threshold (C : ℕ) (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      let bits := PublicHigherCutoffBase.baseBits (flatBaseMixedProduct xs ys)
      let threshold := flatBaseMixedProduct (fourthBits bits) (constantWord C)
      r.output = ⟨[],packetResult pre lead⟩ ∧
      r.frame.modulus = ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      (∃ lanes, z.phase = .wipe .ready lanes) ∧
      WordBitView (z.bank (thresholdWire 2)) ⟨[],threshold⟩ ∧
      represented id threshold = C * (PrimeFieldFactorization.PublicDispatcher.sizeB p pre.length)^4 ∧
      z.stack = w.stack ∧ z.depth = w.depth ∧
      ChargedSegment tick (fromRaw C p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (.running r (ready [] xs) (ready [] ys) z) out
        (rowBudget pre lead e+6*pre.length+6+(6*PublicNonmonicPowerIngress.mountedWidth p-1)
          +(2*(xs.length+ys.length)+9)+1+flatBaseMixedPhysicalBudget xs.length ys.length
          +(2*(flatBaseMixedProduct xs ys).length+14)+PublicHigherCutoffFourth.fourthBudget xs.length ys.length bits
          +scaleBudget C (flatBaseMixedProduct bits bits).length (flatBaseMixedProduct bits bits).length
            (fourthBits bits).length) := by
  obtain ⟨e,r,out,xs,ys,seed,hOut,hMod,R,J,hS,hD,K⟩ :=
    PublicHigherCutoffFourth.raw_cutoff_fourth_ready pre lead h hl a b w X Y B
  obtain ⟨z,hPhase,hView,hVal,hs,hd,hRun,_⟩ := from_fourth C _ r (ready [] xs) (ready [] ys) seed _ out _ R K
  rw [J] at hVal
  exact ⟨e,r,out,xs,ys,z,hOut,hMod,hPhase,hView,hVal,hs.trans hS,hd.trans hD,hRun⟩

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffScale

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffScale

namespace ModulusCopy

open PublicHigherNormalizeRows (Row)

inductive Phase where
  | forward
  | back (q : FlatBaseWipeLanePhase)

structure State where
  phase : Phase
  source : WordHead
  pair : BaseBitPair

private def pop (s : WordHead) : WordHead :=
  match s.past with
  | [] => s
  | b::bs => ⟨bs,b::s.rest⟩

/-- After the destination first steps left from its right blank, it is
one cell behind the source. Its occupied digits pay for exactly the
source's left moves. At the final blank the source is already rewound. -/
def tick (s : State) : State × List Bool :=
  match s.phase with
  | .forward =>
    match s.source.rest with
    | [] => ({s with phase := .back .rewindStart},[])
    | b::bs => (⟨.forward,s.source.advance b bs,
        wordBitMove s.pair (wordBitCode b) .right⟩,[])
  | .back q =>
    let z := (flatBaseWipeLaneTick ⟨q,s.pair⟩).1
    let src := match q with
      | .rewind => if (s.pair false).current then pop s.source else s.source
      | _ => s.source
    (⟨.back z.phase,src,z.pair⟩,[])

private theorem forward (a : BaseBitPair) (past rs : List Bool)
    (V : WordBitView a ⟨past,[]⟩) :
    ∃ b, execute tick (rs.length+1) ⟨.forward,⟨past,rs⟩,a⟩ =
      (⟨.back .rewindStart,⟨rs.reverse++past,[]⟩,b⟩,[]) ∧
      WordBitView b ⟨rs.reverse++past,[]⟩ := by
  induction rs generalizing a past with
  | nil => exact ⟨a,rfl,V⟩
  | cons x rs ih =>
    let a' := wordBitMove a (wordBitCode x) .right
    obtain ⟨b,E,B⟩ := ih a' (x::past) (wordBitView_writeRight a ⟨past,[]⟩ x V)
    have T : tick ⟨.forward,⟨past,x::rs⟩,a⟩=(⟨.forward,⟨x::past,rs⟩,a'⟩,[]) := rfl
    refine ⟨b,?_,?_⟩
    · rw [List.length_cons,execute.eq_2,T]
      simpa only [List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append] using E
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using B

private theorem rewind_step (a : BaseBitPair) (past rs : List Bool) (b : Bool)
    (H : (a false).current=true) :
    tick ⟨.back .rewind,⟨b::past,rs⟩,a⟩ =
      (⟨.back .rewind,⟨past,b::rs⟩,wordBitKeep a .left⟩,[]) := by
  simp [tick,flatBaseWipeLaneTick,H,pop]

private theorem rewind (a : BaseBitPair) (past rs : List Bool) (b : Bool)
    (V : WordBitView a ⟨past,b::rs⟩) :
    ∃ q, execute tick (past.length+2) ⟨.back .rewind,⟨b::past,rs⟩,a⟩ =
      (⟨.back .ready,⟨[],past.reverse++b::rs⟩,q⟩,[]) ∧
      WordBitView q ⟨[],past.reverse++b::rs⟩ := by
  induction past generalizing a b rs with
  | nil =>
    let z := wordBitKeep a .left
    let q := wordBitKeep z .right
    have I : (z false).current=false := congrFun (wordBitView_probeEmpty a (b::rs) V) false
    have U : tick ⟨.back .rewind,⟨[],b::rs⟩,z⟩=(⟨.back .ready,⟨[],b::rs⟩,q⟩,[]) := by
      simp [tick,flatBaseWipeLaneTick,I,q]
    refine ⟨q,?_,wordBitView_restoreEmpty a (b::rs) V⟩
    change execute tick (1+1) ⟨.back .rewind,⟨b::[],rs⟩,a⟩=_
    rw [execute.eq_2,rewind_step a [] rs b (V.current false)]
    change execute tick (0+1) ⟨.back .rewind,⟨[],b::rs⟩,z⟩ = _
    rw [execute.eq_2,U]
    rfl
  | cons x past ih =>
    obtain ⟨q,E,W⟩ := ih (wordBitKeep a .left) (b::rs) x (wordBitView_moveLeft a past (b::rs) x V)
    refine ⟨q,?_,?_⟩
    · rw [show (x::past).length+2 = (past.length+2)+1 by simp,execute.eq_2,
        rewind_step a (x::past) rs b (V.current false)]
      simpa only [List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append] using E
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using W

theorem copy_exact (a : BaseBitPair) (bits : List Bool) (A : WordBitView a ⟨[],[]⟩) :
    ∃ q, execute tick (2*bits.length+3) ⟨.forward,⟨[],bits⟩,a⟩ =
      (⟨.back .ready,⟨[],bits⟩,q⟩,[]) ∧ WordBitView q ⟨[],bits⟩ := by
  obtain ⟨v,E,V⟩ := forward a [] bits A
  simp only [List.append_nil] at E V
  have T : tick ⟨.back .rewindStart,⟨bits.reverse,[]⟩,v⟩ =
      (⟨.back .rewind,⟨bits.reverse,[]⟩,wordBitKeep v .left⟩,[]) := rfl
  have B : ∃ q, execute tick (bits.reverse.length+2)
      ⟨.back .rewindStart,⟨bits.reverse,[]⟩,v⟩ =
      (⟨.back .ready,⟨[],bits.reverse.reverse⟩,q⟩,[]) ∧ WordBitView q ⟨[],bits.reverse.reverse⟩ := by
    generalize K : bits.reverse = ps at V T ⊢
    cases ps with
    | nil =>
      let z := wordBitKeep v .left
      let q := wordBitKeep z .right
      have I : (z false).current=false := congrFun (wordBitView_probeEmpty v [] V) false
      have U : tick ⟨.back .rewind,⟨[],[]⟩,z⟩=(⟨.back .ready,⟨[],[]⟩,q⟩,[]) := by
        simp [tick,flatBaseWipeLaneTick,I,q]
      refine ⟨q,?_,wordBitView_restoreEmpty v [] V⟩
      change execute tick (1+1) ⟨.back .rewindStart,⟨[],[]⟩,v⟩=_
      rw [execute.eq_2,T]
      change execute tick (0+1) ⟨.back .rewind,⟨[],[]⟩,z⟩ = _
      rw [execute.eq_2,U]
      rfl
    | cons b ps =>
      obtain ⟨q,Q,W⟩ := rewind (wordBitKeep v .left) ps [] b (wordBitView_moveLeft v ps [] b V)
      refine ⟨q,?_,?_⟩
      · rw [show (b::ps).length+2=(ps.length+2)+1 by simp,execute.eq_2,T]
        simpa only [List.nil_append,List.reverse_cons,List.singleton_append] using Q
      · simpa only [List.reverse_cons,List.singleton_append] using W
  obtain ⟨q,Q,W⟩ := B
  simp only [List.length_reverse,List.reverse_reverse] at Q W
  refine ⟨q,?_,W⟩
  rw [show 2*bits.length+3=(bits.length+1)+(bits.length+2) by omega,execute_add,E]
  change execute tick (bits.length+2) ⟨.back .rewindStart,⟨bits.reverse,[]⟩,v⟩ = _
  exact Q

/-- Only physical pair 2 is reused; in cutoff coordinates this is
the old right operand (the fixed cutoff constant, not the threshold). -/
def wire : Fin 6 := thresholdWire 1

theorem wire_eq : wire = 2 := by decide

def putPair {k : ℕ} (z : WiredSchoolbookState k (Fin 6)) (a : BaseBitPair) :
    WiredSchoolbookState k (Fin 6) :=
  {z with bank := Function.update z.bank wire a}

private def putSource (r : Row) (w : WordHead) : Row :=
  {r with frame := {r.frame with modulus := w}}

@[simp] theorem readPair {k : ℕ} (z : WiredSchoolbookState k (Fin 6)) (a : BaseBitPair) :
    (putPair z a).bank wire=a := by simp [putPair]

@[simp] private theorem putPair_self {k : ℕ} (z : WiredSchoolbookState k (Fin 6)) :
    putPair z (z.bank wire)=z := by simp [putPair]

@[simp] private theorem putPair_twice {k : ℕ} (z : WiredSchoolbookState k (Fin 6)) (a b : BaseBitPair) :
    putPair (putPair z a) b=putPair z b := by simp [putPair,Function.update_idem]

@[simp] private theorem readSource (r : Row) (w : WordHead) :
    (putSource r w).frame.modulus=w := rfl

@[simp] private theorem putSource_self (r : Row) : putSource r r.frame.modulus=r := rfl

@[simp] private theorem putSource_twice (r : Row) (v w : WordHead) :
    putSource (putSource r v) w=putSource r w := rfl

inductive Mounted (k : ℕ) where
  | wiping (r : Row) (z : WiredSchoolbookState k (Fin 6)) (q : FlatBaseWipeLanePhase)
  | copying (r : Row) (z : WiredSchoolbookState k (Fin 6)) (q : Phase)

def mountedTick {k : ℕ} : Mounted k → Mounted k × List Bool
  | .wiping r z .ready => (.copying r z .forward,[])
  | .wiping r z q =>
    let t := flatBaseWipeLaneTick ⟨q,z.bank wire⟩
    (.wiping r (putPair z t.1.pair) t.1.phase,t.2)
  | .copying r z q =>
    let t := tick ⟨q,r.frame.modulus,z.bank wire⟩
    (.copying (putSource r t.1.source) (putPair z t.1.pair) t.1.phase,t.2)

private def wipeReady (s : FlatBaseWipeLane) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem actualWipe {k : ℕ} (r : Row) (z : WiredSchoolbookState k (Fin 6))
    (old : List Bool) (V : WordBitView (z.bank wire) ⟨[],old⟩) :
    ∃ a, WordBitView a ⟨[],[]⟩ ∧ ChargedSegment mountedTick
      (.wiping r z .gather) (.copying r (putPair z a) .forward) [] (eraseCost [] old+1) := by
  obtain ⟨a,E,A⟩ := flatBaseWipeEraseRun (z.bank wire) [] old V
  let wrap (s : FlatBaseWipeLane) : Mounted k := .wiping r (putPair z s.pair) s.phase
  have I (s : FlatBaseWipeLane) (H : wipeReady s=true) :
      flatBaseWipeLaneTick s=(s,[]) := by
    rcases s with ⟨q,p⟩
    cases q <;> first | rfl | cases H
  have G (s : FlatBaseWipeLane) (H : wipeReady s=false) :
      mountedTick (wrap s)=(wrap (flatBaseWipeLaneTick s).1,(flatBaseWipeLaneTick s).2) := by
    rcases s with ⟨q,p⟩
    cases q with
    | ready => cases H
    | _ => simp only [wrap,mountedTick,readPair,putPair_twice]
  obtain ⟨n,hn,N⟩ := PublicHigherCutoffFourth.before_switch wipeReady flatBaseWipeLaneTick
    mountedTick wrap I G _ _ _ _ E
  have W : ChargedSegment mountedTick (.wiping r z .gather) (.wiping r (putPair z a) .ready)
      [] (eraseCost [] old) := ⟨n,hn,by simpa only [wrap,putPair_self] using N⟩
  have S : ChargedSegment mountedTick (.wiping r (putPair z a) .ready)
      (.copying r (putPair z a) .forward) [] 1 := ⟨1,by decide,rfl⟩
  exact ⟨a,A,by simpa only [List.nil_append] using W.join S⟩

private theorem copyLift {k : ℕ} (r : Row) (z : WiredSchoolbookState k (Fin 6)) (s : State)
    (n : ℕ) :
    execute mountedTick n (.copying (putSource r s.source) (putPair z s.pair) s.phase) =
      let t := execute tick n s
      (.copying (putSource r t.1.source) (putPair z t.1.pair) t.1.phase,t.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases s
    simp only [execute.eq_2,mountedTick,readSource,readPair,putPair_twice,putSource_twice,ih]

/-- The borrower runs on the original modulus field of the row and
the single cutoff pair. No other word, frame, or stack lane is moved. -/
theorem mounted_exact {k : ℕ} (r : Row) (z : WiredSchoolbookState k (Fin 6)) (bits old : List Bool)
    (source : r.frame.modulus=⟨[],bits⟩) (retired : WordBitView (z.bank wire) ⟨[],old⟩) :
    ∃ q, WordBitView q ⟨[],bits⟩ ∧
      ChargedSegment mountedTick (.wiping r z .gather) (.copying r (putPair z q) (.back .ready))
        [] (eraseCost [] old+1+(2*bits.length+3)) ∧
      (∀ j, j≠wire → (putPair z q).bank j=z.bank j) ∧
      (putPair z q).phase=z.phase ∧ (putPair z q).stack=z.stack ∧ (putPair z q).depth=z.depth := by
  obtain ⟨a,A,W⟩ := actualWipe r z old retired
  obtain ⟨q,E,Q⟩ := copy_exact a bits A
  have I : putSource r ⟨[],bits⟩=r := by rw [← source,putSource_self]
  have C : ChargedSegment mountedTick (.copying r (putPair z a) .forward)
      (.copying r (putPair z q) (.back .ready)) [] (2*bits.length+3) := by
    have H := copyLift r z ⟨.forward,⟨[],bits⟩,a⟩ (2*bits.length+3)
    rw [E] at H
    exact ⟨_,Nat.le_refl _,by simpa only [I] using H⟩
  exact ⟨q,Q,by simpa only [List.nil_append] using W.join C,
    fun j h => by simp [putPair,Function.update_of_ne h],rfl,rfl,rfl⟩

end ModulusCopy

end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffScale
