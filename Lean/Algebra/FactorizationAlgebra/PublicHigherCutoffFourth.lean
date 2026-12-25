import FactorizationAlgebra.PublicHigherCutoffSquarePrep

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffFourth

open PublicHigherNormalizeRows (Row)
open PublicHigherCutoffOperands (Work)
open PublicHigherCutoffSquarePrep (squareOrder prepBudget)
open UnaryIndexTape (ready)

theorem before_switch {A S : Type} (stop : A → Bool) (f : A → A × List Bool)
    (g : S → S × List Bool) (wrap : A → S)
    (idle : ∀ a, stop a = true → f a = (a,[]))
    (go : ∀ a, stop a = false → g (wrap a) = (wrap (f a).1,(f a).2))
    (n : ℕ) (a z : A) (out : List Bool) (H : execute f n a = (z,out)) :
    ∃ k ≤ n, execute g k (wrap a) = (wrap z,out) := by
  induction n generalizing a out with
  | zero =>
      have E : a = z ∧ [] = out := Prod.mk.inj H
      obtain ⟨rfl,rfl⟩ := E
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
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj H
          exact ⟨0,Nat.zero_le _,rfl⟩
      | false =>
          let b := f a
          let d := execute f n b.1
          have HA : (d.1,b.2++d.2) = (z,out) := H
          obtain ⟨Z,O⟩ := Prod.mk.inj HA
          obtain ⟨m,hm,hmE⟩ := ih b.1 d.2 (Prod.ext Z rfl)
          refine ⟨m+1,by omega,?_⟩
          simp only [execute.eq_2,go a Q]
          change ((execute g m (wrap b.1)).1,b.2++(execute g m (wrap b.1)).2) = _
          rw [hmE]
          exact Prod.ext rfl O

private theorem one {S : Type} (f : S → S × List Bool) {s z : S} (H : f s = (z,[])) :
    ChargedSegment f s z [] 1 := ⟨1,by decide,by simp [execute,H]⟩

private def prepDone {k : ℕ} (a : PublicHigherCutoffSquarePrep.State k (Fin 6)) : Bool :=
  match a.phase with
  | .done => true
  | _ => false

inductive Pass (k : ℕ) where
  | prep (s : PublicHigherCutoffSquarePrep.State k (Fin 6))
  | mult (s : WiredSchoolbookState k (Fin 6))

/-- A square is multiplication, not aliasing. Its preparation makes
a second real copy and pays to clear the retired operand pairs. -/
def passTick {k : ℕ} (b : Fin 6 ↪ Fin 6) : Pass k → Pass k × List Bool
  | .prep s =>
      if prepDone s then (.mult s.board,[])
      else
        let a := PublicHigherCutoffSquarePrep.tick b s
        (.prep a.1,a.2)
  | .mult s =>
      let a := wiredSchoolbookTick (squareOrder.trans b) s
      (.mult a.1,a.2)

private theorem passMult {k : ℕ} (b : Fin 6 ↪ Fin 6) (n : ℕ)
    (s : WiredSchoolbookState k (Fin 6)) :
    execute (passTick b) n (.mult s) =
      let a := execute (wiredSchoolbookTick (squareOrder.trans b)) n s
      (.mult a.1,a.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,passTick,ih]

def squareCost (x y m : ℕ) : ℕ := prepBudget x y m + 1 + flatBaseMixedPhysicalBudget m m

/-- On one physical bank, pay for alias-free preparation and then run
one exact unsigned square while retaining stack and depth. -/
theorem square_pass_exact {k : ℕ} (b : Fin 6 ↪ Fin 6)
    (s : WiredSchoolbookState k (Fin 6)) (xs ys bits : List Bool)
    (X : WordBitView (s.bank (b 0)) ⟨[],xs⟩) (Y : WordBitView (s.bank (b 1)) ⟨[],ys⟩)
    (V : WordBitView (s.bank (b 2)) ⟨[],bits⟩)
    (A : WordBitView (s.bank (b 3)) ⟨[],[]⟩) (B : WordBitView (s.bank (b 4)) ⟨[],[]⟩)
    (C : WordBitView (s.bank (b 5)) ⟨[],[]⟩) :
    ∃ seed z, WiredSchoolbookReceipt (squareOrder.trans b) seed z bits bits ∧
      z.stack = s.stack ∧ z.depth = s.depth ∧
      ChargedSegment (passTick b) (.prep ⟨.clear true .gather,s⟩) (.mult z) []
        (squareCost xs.length ys.length bits.length) := by
  obtain ⟨seed,ph,hX,hY,hB,hSt,hDe,_,H⟩ :=
    PublicHigherCutoffSquarePrep.prepare_square b s xs ys bits X Y V A B C
  obtain ⟨t,ht,hPrep⟩ := H
  have stop (s : PublicHigherCutoffSquarePrep.State k (Fin 6)) (h : prepDone s = true) :
      PublicHigherCutoffSquarePrep.tick b s = (s,[]) := by
    cases s with
    | mk phase bank => cases phase <;> simp_all [prepDone,PublicHigherCutoffSquarePrep.tick,PublicHigherCutoffSquarePrep.step]
  obtain ⟨i,hi,hStart⟩ := before_switch prepDone (PublicHigherCutoffSquarePrep.tick b)
    (passTick b) Pass.prep stop (by intro a h; simp [passTick,h]) _ _ _ _ hPrep
  obtain ⟨z,M⟩ := mountedWiredSchoolbookProduct (squareOrder.trans b) seed bits bits ph hX hY hB
  obtain ⟨j,hj,hRun⟩ := M.steps
  have hPrefix : ChargedSegment (passTick b) (.prep ⟨.clear true .gather,s⟩)
      (.prep ⟨.done,seed⟩) [] (prepBudget xs.length ys.length bits.length) := ⟨i,by omega,hStart⟩
  have enter := one (passTick b) (s := Pass.prep ⟨.done,seed⟩) (z := Pass.mult seed) rfl
  have run : ChargedSegment (passTick b) (.mult seed) (.mult z) []
      (flatBaseMixedPhysicalBudget bits.length bits.length) := ⟨j,hj,by rw [passMult,hRun]⟩
  exact ⟨seed,z,M,M.stack.trans hSt,M.depth.trans hDe,(hPrefix.join enter).join run⟩

def layout (second : Bool) : Fin 6 ↪ Fin 6 := if second then squareOrder else Function.Embedding.refl _

inductive State (k : ℕ) where
  | prior (s : PublicHigherCutoffBase.State k)
  | pass (second : Bool) (r : Row) (d w : UnaryIndexTape.State) (s : Pass k)
  | powered (r : Row) (d w : UnaryIndexTape.State) (s : WiredSchoolbookState k (Fin 6))

private def baseReady {k : ℕ} : PublicHigherCutoffBase.State k → Bool
  | .adding _ _ _ _ (.rewind .ready) => true
  | _ => false

private def passReady {k : ℕ} : Pass k → Bool
  | .mult s =>
      match s.phase with
      | .wipe .ready _ => true
      | _ => false
  | _ => false

def tick {k : ℕ} : State k → State k × List Bool
  | .prior s =>
      match s with
      | .adding r d w b (.rewind .ready) => (.pass false r d w (.prep ⟨.clear true .gather,b⟩),[])
      | _ =>
          let a := PublicHigherCutoffBase.tick s
          (.prior a.1,a.2)
  | .pass second r d w s =>
      if passReady s then
        match s with
        | .mult b =>
            if second then (.powered r d w b,[])
            else (.pass true r d w (.prep ⟨.clear true .gather,b⟩),[])
        | .prep _ => (.pass second r d w s,[])
      else
        let a := passTick (layout second) s
        (.pass second r d w a.1,a.2)
  | s@(.powered _ _ _ _) => (s,[])

private theorem baseReadyIdle {k : ℕ} (a : PublicHigherCutoffBase.State k) (h : baseReady a = true) :
    PublicHigherCutoffBase.tick a = (a,[]) := by
  cases a with
  | prior s => simp [baseReady] at h
  | adding r d w b q =>
      cases q with
      | rewind p =>
          cases p <;> simp only [baseReady,Bool.false_eq_true] at h
          change (PublicHigherCutoffBase.State.adding r d w
            {b with bank := Function.update b.bank 2 (b.bank 2)} (.rewind .ready),[]) = _
          simp
      | _ => simp [baseReady] at h

private theorem baseRun {k : ℕ} (a : PublicHigherCutoffBase.State k) (h : baseReady a = false) :
    tick (.prior a) = (.prior (PublicHigherCutoffBase.tick a).1,(PublicHigherCutoffBase.tick a).2) := by
  cases a with
  | prior s => rfl
  | adding r d w b q =>
      cases q with
      | rewind p => cases p <;> first | rfl | simp [baseReady] at h
      | _ => rfl

private theorem passReadyIdle {k : ℕ} (b : Fin 6 ↪ Fin 6) (s : Pass k) (h : passReady s = true) :
    passTick b s = (s,[]) := by
  cases s with
  | prep s => simp [passReady] at h
  | mult s =>
      cases E : s.phase with
      | wipe q lanes =>
          cases F : q with
          | ready =>
              have H := wiredSchoolbookReadyIdle (squareOrder.trans b) s lanes (by simpa only [F] using E)
              simp only [passTick,H]
          | _ => simp [passReady,E,F] at h
      | _ => simp [passReady,E] at h

private theorem lift_pass {k : ℕ} (second : Bool) (r : Row) (d w : UnaryIndexTape.State)
    (s z : Pass k) (t : ℕ) (H : ChargedSegment (passTick (layout second)) s z [] t) :
    ChargedSegment tick (.pass second r d w s) (.pass second r d w z) [] t := by
  obtain ⟨n,hn,hN⟩ := H
  obtain ⟨m,hm,hM⟩ := before_switch passReady (passTick (layout second)) tick (State.pass second r d w)
    (passReadyIdle (layout second)) (by intro q h; simp [tick,h]) _ _ _ _ hN
  exact ⟨m,by omega,hM⟩

def fourthBits (xs : List Bool) : List Bool :=
  let sq := flatBaseMixedProduct xs xs
  flatBaseMixedProduct sq sq

def fourthBudget (x y : ℕ) (bits : List Bool) :=
  let m := bits.length
  let n := (flatBaseMixedProduct bits bits).length
  1 + squareCost x y m + 1 + squareCost m m n + 1

/-- The actual squared-twice bank exposes its terminal phase and the
two real (retired) input copies, as well as output and clean work pairs. -/
structure FourthReady {k : ℕ} (z : WiredSchoolbookState k (Fin 6)) (bits : List Bool) : Prop where
  phase : ∃ lanes, z.phase = .wipe .ready lanes
  left : WordBitView (z.bank ((squareOrder.trans squareOrder) 0)) ⟨[],flatBaseMixedProduct bits bits⟩
  right : WordBitView (z.bank ((squareOrder.trans squareOrder) 1)) ⟨[],flatBaseMixedProduct bits bits⟩
  product : WordBitView (z.bank ((squareOrder.trans squareOrder) 2)) ⟨[],fourthBits bits⟩
  clean : ∀ j : Fin 3, WordBitView (z.bank ((squareOrder.trans squareOrder) (Fin.natAdd 3 j))) ⟨[],[]⟩

/-- Starting from the actual mounted base, charge two genuine
reseeded squares, reusing clean live roles by composition of wiring. -/
theorem from_base_ready {k : ℕ} (s : PublicHigherCutoffBase.State k) (t : ℕ)
    (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))
    (xs ys bits out : List Bool)
    (X : WordBitView (b.bank 0) ⟨[],xs⟩) (Y : WordBitView (b.bank 1) ⟨[],ys⟩)
    (V : WordBitView (b.bank 2) ⟨[],bits⟩)
    (A : WordBitView (b.bank 3) ⟨[],[]⟩) (B : WordBitView (b.bank 4) ⟨[],[]⟩)
    (C : WordBitView (b.bank 5) ⟨[],[]⟩)
    (H : ChargedSegment PublicHigherCutoffBase.tick s (.adding r d w b (.rewind .ready)) out t) :
    ∃ z, FourthReady z bits ∧
      represented id (fourthBits bits) = represented id bits ^ 4 ∧
      z.stack = b.stack ∧ z.depth = b.depth ∧
      ChargedSegment tick (.prior s) (.powered r d w z) out (t+fourthBudget xs.length ys.length bits) := by
  obtain ⟨i,hi,H⟩ := H
  obtain ⟨j,hj,J⟩ := before_switch baseReady PublicHigherCutoffBase.tick tick State.prior
    baseReadyIdle baseRun _ _ _ _ H
  have hPrior : ChargedSegment tick (.prior s) (.prior (.adding r d w b (.rewind .ready))) out t := ⟨j,by omega,J⟩
  let idWire := layout false
  obtain ⟨_,u,M,U1,U2,P⟩ := square_pass_exact idWire b xs ys bits X Y V A B C
  let sq := flatBaseMixedProduct bits bits
  have c0 : WordBitView (u.bank (squareOrder 0)) ⟨[],bits⟩ := M.left
  have c1 : WordBitView (u.bank (squareOrder 1)) ⟨[],bits⟩ := M.right
  have c2 : WordBitView (u.bank (squareOrder 2)) ⟨[],sq⟩ := M.product
  have c3 : WordBitView (u.bank (squareOrder 3)) ⟨[],[]⟩ := M.clean 0
  have c4 : WordBitView (u.bank (squareOrder 4)) ⟨[],[]⟩ := M.clean 1
  have c5 : WordBitView (u.bank (squareOrder 5)) ⟨[],[]⟩ := M.clean 2
  obtain ⟨_,z,N,Z1,Z2,Q⟩ := square_pass_exact squareOrder u bits bits sq c0 c1 c2 c3 c4 c5
  let s0 : State k := .pass false r d w (.prep ⟨.clear true .gather,b⟩)
  let s1 : State k := .pass true r d w (.prep ⟨.clear true .gather,u⟩)
  have e0 := one tick (s := State.prior (.adding r d w b (.rewind .ready))) (z := s0) rfl
  have e1 : ChargedSegment tick (.pass false r d w (.mult u)) s1 [] 1 := by
    apply one
    obtain ⟨q,hq⟩ := M.phase
    simp [tick,passReady,hq,s1]
  have e2 : ChargedSegment tick (.pass true r d w (.mult z)) (.powered r d w z) [] 1 := by
    apply one
    obtain ⟨q,hq⟩ := N.phase
    simp [tick,passReady,hq]
  have R₁ := (hPrior.join e0).join (lift_pass false r d w _ _ _ P)
  have R₂ := (R₁.join e1).join (lift_pass true r d w _ _ _ Q)
  have Run := R₂.join e2
  have val := N.value
  change represented id (fourthBits bits) = represented id sq * represented id sq at val
  rw [show represented id sq = represented id bits * represented id bits from M.value] at val
  have E : represented id (fourthBits bits) = represented id bits ^ 4 := by rw [val]; ring
  refine ⟨z,⟨N.phase,N.left,N.right,N.product,N.clean⟩,E,Z1.trans U1,Z2.trans U2,?_⟩
  simpa only [List.append_nil,fourthBudget,sq,Nat.add_assoc] using Run

/-- Project the output-only interface without forgetting that both passes ran. -/
theorem from_base {k : ℕ} (s : PublicHigherCutoffBase.State k) (t : ℕ)
    (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))
    (xs ys bits out : List Bool)
    (X : WordBitView (b.bank 0) ⟨[],xs⟩) (Y : WordBitView (b.bank 1) ⟨[],ys⟩)
    (V : WordBitView (b.bank 2) ⟨[],bits⟩)
    (A : WordBitView (b.bank 3) ⟨[],[]⟩) (B : WordBitView (b.bank 4) ⟨[],[]⟩)
    (C : WordBitView (b.bank 5) ⟨[],[]⟩)
    (H : ChargedSegment PublicHigherCutoffBase.tick s (.adding r d w b (.rewind .ready)) out t) :
    ∃ z, WordBitView (z.bank ((squareOrder.trans squareOrder) 2)) ⟨[],fourthBits bits⟩ ∧
      represented id (fourthBits bits) = represented id bits ^ 4 ∧
      z.stack = b.stack ∧ z.depth = b.depth ∧
      ChargedSegment tick (.prior s) (.powered r d w z) out (t+fourthBudget xs.length ys.length bits) := by
  obtain ⟨z,Q,J,U,V,K⟩ := from_base_ready s t r d w b xs ys bits out X Y V A B C H
  exact ⟨z,Q.product,J,U,V,K⟩

section Raw

open PublicHigherNormalizeRows (packetResult rowBudget)
variable {p k : ℕ} [Fact p.Prime]

def fromRaw (p : ℕ) (src : List Bool) (a b : BaseBitPair) (w : Work k) : State k :=
  .prior (PublicHigherCutoffBase.fromRaw p src a b w)

/-- The mounted raw higher path reaches the fourth power of the
actual cutoff base. The fixed multiplier C₀ and final order comparison
are separate, unpaid by this receipt. -/
theorem raw_cutoff_fourth_ready (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      r.output = ⟨[],packetResult pre lead⟩ ∧
      r.frame.modulus = ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      FourthReady z (PublicHigherCutoffBase.baseBits (flatBaseMixedProduct xs ys)) ∧
      represented id (fourthBits (PublicHigherCutoffBase.baseBits (flatBaseMixedProduct xs ys))) =
        (20+(pre.length+1)*PublicNonmonicPowerIngress.mountedWidth p)^4 ∧
      z.stack = w.stack ∧ z.depth = w.depth ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (.powered r (ready [] xs) (ready [] ys) z) out
        (rowBudget pre lead e+6*pre.length+6+(6*PublicNonmonicPowerIngress.mountedWidth p-1)
          +(2*(xs.length+ys.length)+9)+1+flatBaseMixedPhysicalBudget xs.length ys.length
          +(2*(flatBaseMixedProduct xs ys).length+14)
          +fourthBudget xs.length ys.length (PublicHigherCutoffBase.baseBits (flatBaseMixedProduct xs ys))) := by
  obtain ⟨e,r,out,xs,ys,seed,_,_,_,hOut,hMod,_,_,_,hX,hY,hV,hVal,hClean,hStack,hDepth,V⟩ :=
    PublicHigherCutoffBase.raw_cutoff_base pre lead h hl a b w X Y B
  obtain ⟨z,W,J,hS,hD,K⟩ := from_base_ready _ _ r (ready [] xs) (ready [] ys) seed xs ys _ out
    hX hY hV (hClean 0) (hClean 1) (hClean 2) V
  rw [hVal] at J
  exact ⟨e,r,out,xs,ys,z,hOut,hMod,W,J,hS.trans hStack,hD.trans hDepth,K⟩

/-- Original fourth-power view. -/
theorem raw_cutoff_fourth (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      r.output = ⟨[],packetResult pre lead⟩ ∧
      r.frame.modulus = ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      WordBitView (z.bank ((squareOrder.trans squareOrder) 2))
        ⟨[],fourthBits (PublicHigherCutoffBase.baseBits (flatBaseMixedProduct xs ys))⟩ ∧
      represented id (fourthBits (PublicHigherCutoffBase.baseBits (flatBaseMixedProduct xs ys))) =
        (20+(pre.length+1)*PublicNonmonicPowerIngress.mountedWidth p)^4 ∧
      z.stack = w.stack ∧ z.depth = w.depth ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (.powered r (ready [] xs) (ready [] ys) z) out
        (rowBudget pre lead e+6*pre.length+6+(6*PublicNonmonicPowerIngress.mountedWidth p-1)
          +(2*(xs.length+ys.length)+9)+1+flatBaseMixedPhysicalBudget xs.length ys.length
          +(2*(flatBaseMixedProduct xs ys).length+14)
          +fourthBudget xs.length ys.length (PublicHigherCutoffBase.baseBits (flatBaseMixedProduct xs ys))) := by
  obtain ⟨e,r,out,xs,ys,z,hOut,hMod,W,J,hS,hD,K⟩ :=
    raw_cutoff_fourth_ready pre lead h hl a b w X Y B
  exact ⟨e,r,out,xs,ys,z,hOut,hMod,W.product,J,hS,hD,K⟩

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffFourth
