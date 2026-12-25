import FactorizationAlgebra.PublicSerialResidual
import FactorizationAlgebra.PublicHigherDerivativeRows

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualRows

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicHigherNormalizeRows (Row packets)
open PublicQuotientComplete (Ports bank bankRow)
open PublicSerialResidual (ResidualKeep RestartState restartTick restartRow)
open PublicRemainderSettle (Wipe wipeCost)
open PublicHigherDerivativeRows (enterScan scanBudget products)
open ConductorLiveAccumulation (Layout)
set_option autoImplicit false
variable {C k : ℕ}

inductive State (C k : ℕ) where
  | prior (s : RestartState C k)
  | wipe (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep) (r : Row) (s : Wipe PackedCell)
  | rows (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep) (s : PublicHigherDerivativeRows.State)

private def inlet : RestartState C k → Option (State C k)
  | .guard wire flag d w z h old (.ready false r) =>
    some (.wipe wire flag d w z h r ⟨.begin,old.past,old.rest⟩)
  | _ => none

def tick (live : Lanes) : State C k → State C k × List Bool
  | .prior s =>
    match inlet s with
    | some a => (a,[])
    | none => let a := restartTick live s; (.prior a.1,a.2)
  | .wipe wire flag d w z h r ⟨.done,ps,rs⟩ =>
    (.rows wire flag d w z h (enterScan r ⟨ps,rs⟩),[])
  | .wipe wire flag d w z h r s =>
    let a := PublicRemainderSettle.wipeTick s
    (.wipe wire flag d w z h r a.1,a.2)
  | .rows wire flag d w z h s =>
    let a := PublicHigherDerivativeRows.tick s
    (.rows wire flag d w z h a.1,a.2)

private theorem ready_prior (live : Lanes) (s : RestartState C k)
    (H : (inlet s).isSome = true) : restartTick live s = (s,[]) := by
  cases s with
  | prior _ => simp [inlet] at H
  | guard wire flag d w z h old s => cases s <;> first | rfl | simp [inlet] at H

private def wiped (s : Wipe PackedCell) : Bool :=
  match s.mode with | .done => true | _ => false

private theorem to_rows (live : Lanes) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep) (r : Row) (old : List PackedCell) :
    ChargedSegment (tick (C := C) live)
      (.wipe wire flag d w z h r ⟨.begin,[],old⟩)
      (.rows wire flag d w z h (enterScan r ⟨[],[]⟩)) [] (wipeCost old.length+1) := by
  refine PublicSquarefreeLayerFrame.relayCharged PublicRemainderSettle.wipeTick wiped
    (fun s => State.wipe (C := C) wire flag d w z h r s)
    (fun s => .rows wire flag d w z h (enterScan r ⟨s.past,s.rest⟩))
    ?_ ?_ ?_ _ _ ⟨.done,[],[]⟩ [] (PublicRemainderSettle.wipe_exact old) rfl
  all_goals
    rintro ⟨m,ps,rs⟩ H
    cases m <;> first | rfl | cases H

private theorem on_rows (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep)
    (s : PublicHigherDerivativeRows.State) (t : ℕ) :
    execute (tick (C := C) live) t (.rows wire flag d w z h s)=
      let q := execute PublicHigherDerivativeRows.tick t s
      (.rows wire flag d w z h q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

/-- On the regular branch of the restarted guard, recycle the actual
uncontracted residual head for the derivative packet. The already
contracted polynomial is restored after the shared derivative pass. -/
theorem regular_from_restarted {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : RestartState C k) (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (h : ResidualKeep) (O : Ports)
    (l : Layout) (i : ℕ) (old ys : List (ZMod p)) (a : ZMod p)
    (hist : List Bool) (auth : O.fixed.spentExponent=⟨hist,[]⟩)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (restartTick live) s
      (.guard wire flag d w z h (bank old) (.ready false (restartRow (bankRow (p := p) O l i) (bank (a::ys)))))
      out t) :
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let op := packets n (products p 1 (ys.map ZMod.val))
    ∃ (l' : Layout) (i' : ℕ),
      (ofDense (PublicHigherDerivativeRows.coefficients 1 ys))=(ofDense (a::ys)).derivative ∧
      op=(bank (PublicHigherDerivativeRows.coefficients 1 ys)).rest ∧
      ChargedSegment (tick live) (.prior s)
        (.rows wire flag d w z h (.regular (restartRow (bankRow (p := p) O l' i') (bank (a::ys))) ⟨[],op⟩)) out
        (t+1+(wipeCost (bank old).rest.length+1)+scanBudget n (bank (a::ys)).rest.length ys.length op.length) := by
  dsimp only
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let r := restartRow (bankRow (p := p) O l i) (bank (a::ys))
  let stop : RestartState C k := .guard wire flag d w z h (bank old) (.ready false r)
  obtain ⟨j,hj,J⟩ := H
  obtain ⟨m,hm,K⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (inlet s).isSome) (restartTick live) (tick live)
    State.prior (ready_prior live) (fun s hs => by cases D : inlet s with
      | none => simp [tick,D]
      | some v => simp [D] at hs) j s stop out J
  have front : ChargedSegment (tick live) (.prior s) (.prior stop) out t :=
    ⟨m,hm.trans hj,K⟩
  have gate : ChargedSegment (tick (C := C) live) (.prior stop)
      (.wipe wire flag d w z h r ⟨.begin,[],(bank old).rest⟩) [] 1 :=
    ⟨1,by decide,rfl⟩
  let vals := ys.map ZMod.val
  let op := packets n (products p 1 vals)
  have bound : ∀ a ∈ vals, a<p := by
    intro b hb
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
    exact ZMod.val_lt c
  have P : packets n (a.val::vals)=(bank (a::ys)).rest := by
    change packets n ((a::ys).map ZMod.val)=_
    exact PublicHigherStride.mountedPackets _
  obtain ⟨l',i',q,hq,Q⟩ := PublicHigherDerivativeRows.mounted_from_enterScan l n p i a.val
    O.word O.fixed O.original hist vals (Fact.out : p.Prime).one_lt
    (PublicNonmonicPowerIngress.mountedWidth_fits p) bound auth
  rw [P] at hq Q
  have tail : ChargedSegment (tick (C := C) live) (.rows wire flag d w z h (enterScan r ⟨[],[]⟩))
      (.rows wire flag d w z h (.regular (restartRow (bankRow (p := p) O l' i') (bank (a::ys))) ⟨[],op⟩))
      [] (scanBudget n (bank (a::ys)).rest.length ys.length op.length) := by
    refine ⟨q,by simpa only [vals,List.length_map] using hq,?_⟩
    rw [on_rows]
    exact congrArg (fun x => (State.rows wire flag d w z h x.1,x.2)) Q
  exact ⟨l',i',PublicHigherDerivativeRows.coefficients_exact (a::ys),
    PublicHigherDerivativeRows.products_coefficients_packet ys,
    by simpa only [n,op,List.append_nil] using ((front.join gate).join
    (to_rows (C := C) live wire flag d w z h r (bank old).rest)).join tail⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialResidualRows
