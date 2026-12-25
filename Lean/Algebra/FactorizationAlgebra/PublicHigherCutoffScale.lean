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
  exact ⟨z,M.phase,M.product,val,M.stack.trans hSt,M.depth.trans hDe,Run,M.clean 0⟩

private theorem powIdle {k : ℕ} (s : PublicHigherCutoffFourth.State k) (h : powReady s = true) :
    PublicHigherCutoffFourth.tick s = (s,[]) := by cases s <;> simp_all [powReady,PublicHigherCutoffFourth.tick]

private theorem powGo {C k : ℕ} (s : PublicHigherCutoffFourth.State k) (h : powReady s = false) :
    tick (C := C) (.prior s) = (.prior (PublicHigherCutoffFourth.tick s).1,(PublicHigherCutoffFourth.tick s).2) := by
  cases s <;> first | rfl | simp [powReady] at h

/-- Start scaling from the actual fourth-power receipt. C is a fixed
machine parameter and all its occupied cells are written by this run. -/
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
  obtain ⟨i,hi,hE⟩ := H
  obtain ⟨j,hj,hJ⟩ := before_switch powReady PublicHigherCutoffFourth.tick (tick (C := C)) State.prior
    powIdle powGo _ _ _ _ hE
  have prior : ChargedSegment (tick (C := C)) (.prior s) (.prior (.powered r d w b)) out t := ⟨j,by omega,hJ⟩
  obtain ⟨z,p,V,val,hSt,hDe,hScale,tag⟩ :=
    scale_on_bank C r d w b _ _ _ R.left R.right R.product (R.clean 0) (R.clean 1) (R.clean 2)
  exact ⟨z,p,V,val,hSt,hDe,by simpa only [List.append_nil] using prior.join hScale,tag⟩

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
