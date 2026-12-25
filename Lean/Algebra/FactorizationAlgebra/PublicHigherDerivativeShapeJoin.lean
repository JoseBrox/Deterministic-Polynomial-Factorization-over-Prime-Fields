import FactorizationAlgebra.PublicHigherDerivativeTrimJoin
import FactorizationAlgebra.PublicInitialDerivativeShape

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeShapeJoin

open PublicHigherNormalizeRows (Row)
open PublicHigherCutoffFourth (before_switch)

structure Lanes where
  work : PackedHead
  cap : WordHead
  bank : PublicRemainderSecond.Workspace

inductive State (C k : ℕ) where
  | prior (s : PublicHigherDerivativeTrimJoin.State C k) (live : Lanes)
  | pure (flag : Bool) (r : Row) (out : PackedHead) (live : Lanes)
      (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
  | shape (flag : Bool) (s : PublicInitialDerivativeShape.State)
      (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))

private def ready {C k : ℕ} : PublicHigherDerivativeTrimJoin.State C k → Bool
  | .trimmed _ (.ready _ _) _ _ _ | .trimmed _ (.pure _ _) _ _ _ => true
  | _ => false

def tick {C k : ℕ} : State C k → State C k × List Bool
  | .prior s live =>
      match s with
      | .trimmed flag (.ready r x) d w z =>
          let a := PublicInitialDerivativeShape.tick (.ready r x live.work live.cap live.bank)
          (.shape flag a.1 d w z,a.2)
      | .trimmed flag (.pure r out) d w z => (.pure flag r out live d w z,[])
      | _ =>
          let a := PublicHigherDerivativeTrimJoin.tick s
          (.prior a.1 live,a.2)
  | .shape flag a d w z =>
      let v := PublicInitialDerivativeShape.tick a
      (.shape flag v.1 d w z,v.2)
  | s@(.pure _ _ _ _ _ _ _) => (s,[])

private theorem ready_idle {C k : ℕ} (s : PublicHigherDerivativeTrimJoin.State C k)
    (H : ready s = true) : PublicHigherDerivativeTrimJoin.tick s = (s,[]) := by
  cases s with
  | prior s => simp [ready] at H
  | trimmed flag a d w z => cases a <;> first | rfl | simp [ready] at H

private theorem ready_go {C k : ℕ} (live : Lanes) (s : PublicHigherDerivativeTrimJoin.State C k)
    (H : ready s = false) :
    tick (.prior s live) = (.prior (PublicHigherDerivativeTrimJoin.tick s).1 live,
      (PublicHigherDerivativeTrimJoin.tick s).2) := by
  cases s with
  | prior s => rfl
  | trimmed flag a d w z => cases a <;> first | rfl | simp [ready] at H

private theorem shape_lift {C k : ℕ} (flag : Bool) (a : PublicInitialDerivativeShape.State)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (n : ℕ) :
    execute (tick (C := C)) n (.shape flag a d w z) =
      let v := execute PublicInitialDerivativeShape.tick n a
      (.shape flag v.1 d w z,v.2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

private theorem pause {C k : ℕ} (start stop : PublicHigherDerivativeTrimJoin.State C k)
    (live : Lanes) (events : List Bool) (t : ℕ)
    (H : ChargedSegment PublicHigherDerivativeTrimJoin.tick start stop events t) :
    ChargedSegment tick (.prior start live) (.prior stop live) events t := by
  obtain ⟨i,hi,hI⟩ := H
  obtain ⟨j,hj,hJ⟩ := before_switch ready PublicHigherDerivativeTrimJoin.tick tick
    (fun s => State.prior s live) ready_idle (ready_go live) _ _ _ _ hI
  exact ⟨j,by omega,hJ⟩

/-- Fuse the first shape row with the switch at the actual ready trim state.
The mounted work/capture ports are the untouched inputs of this wrapper. -/
theorem from_ready {C k : ℕ} (start : PublicHigherDerivativeTrimJoin.State C k)
    (flag : Bool) (r : Row) (x : PackedHead) (live : Lanes)
    (b : PublicInitialDerivativeShape.State)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (events : List Bool) (t u : ℕ)
    (H : ChargedSegment PublicHigherDerivativeTrimJoin.tick start
      (.trimmed flag (.ready r x) d w z) events t)
    (J : ChargedSegment PublicInitialDerivativeShape.tick (.ready r x live.work live.cap live.bank) b [] u)
    (NB : b ≠ .ready r x live.work live.cap live.bank) :
    ChargedSegment tick (.prior start live) (.shape flag b d w z) events (t+u) := by
  have P := pause start _ live events t H
  obtain ⟨v,hv,hV⟩ := J
  cases v with
  | zero =>
      have B : PublicInitialDerivativeShape.State.ready r x live.work live.cap live.bank = b :=
        congrArg Prod.fst hV
      exact (NB B.symm).elim
  | succ v =>
      have F : ChargedSegment (tick (C := C)) (.prior (.trimmed flag (.ready r x) d w z) live)
          (.shape flag b d w z) [] u :=
        ⟨v+1,hv,by
          have K := congrArg (fun q : PublicInitialDerivativeShape.State × List Bool =>
            (State.shape (C := C) flag q.1 d w z,q.2)) hV
          simpa only [execute.eq_2,tick,shape_lift] using K⟩
      simpa only [List.append_nil] using P.join F

/-- The pure-power path does not open any of the shape or Euclidean workspace. -/
theorem from_pure {C k : ℕ} (start : PublicHigherDerivativeTrimJoin.State C k)
    (flag : Bool) (r : Row) (out : PackedHead) (live : Lanes)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (events : List Bool) (t : ℕ)
    (H : ChargedSegment PublicHigherDerivativeTrimJoin.tick start
      (.trimmed flag (.pure r out) d w z) events t) :
    ChargedSegment tick (.prior start live) (.pure flag r out live d w z) events (t+1) := by
  have P := pause start _ live events t H
  have Q : ChargedSegment (tick (C := C)) (.prior (.trimmed flag (.pure r out) d w z) live)
      (.pure flag r out live d w z) [] 1 := ⟨1,by decide,rfl⟩
  simpa only [List.append_nil] using P.join Q

section Singleton

open Polynomial PrimeFieldFactorization PublicFactorInputCodec

variable {p : ℕ} [Fact p.Prime]

/-- At the actual one-record ready state the initial gcd is a unit.
The output is the literal new unit packet, with the old derivative and
normalized input retained; no positive-degree cancellation is invoked. -/
theorem from_singleton {C k : ℕ} (start : PublicHigherDerivativeTrimJoin.State C k)
    (flag : Bool) (r : Row) (a : ZMod p) (ha : a ≠ 0) (live : Lanes)
    (hBlank : live.bank = PublicRemainderSecond.blank)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (events : List Bool) (t : ℕ)
    (H : ChargedSegment PublicHigherDerivativeTrimJoin.tick start
      (.trimmed flag (.ready r ⟨[],paddedCoefficients [a]⟩) d w z) events t) :
    let x : PackedHead := ⟨[],paddedCoefficients [a]⟩
    let j := PublicEuclidRotation.shapeCost (PublicNonmonicPowerIngress.mountedWidth p)
    IsUnit (Polynomial.C a : (ZMod p)[X]) ∧
    ChargedSegment tick (.prior start live)
      (.shape flag (.unit (.ready ⟨r,live.work,x,live.cap,
        ⟨⟨[],paddedCoefficients [(1 : ZMod p)]⟩,⟨[],[]⟩,⟨[],[]⟩⟩⟩)) d w z) events
      (t+(1+j+1+PublicEuclidMonic.unitCost p)) := by
  obtain ⟨A,J⟩ := PublicInitialDerivativeShape.initial_singleton r live.work live.cap a ha
  rw [← hBlank] at J
  exact ⟨A,from_ready start flag r _ live _ d w z events t _ H J (by intro E; cases E)⟩

end Singleton

theorem from_positive {C k : ℕ} (start : PublicHigherDerivativeTrimJoin.State C k)
    (flag : Bool) (r : Row) (bs : List Bool) (a : Bool) (tail : List PackedCell)
    (hb : bs ≠ []) (live : Lanes) (d w : UnaryIndexTape.State)
    (z : WiredSchoolbookState k (Fin 6)) (events : List Bool) (t : ℕ)
    (H : ChargedSegment PublicHigherDerivativeTrimJoin.tick start
      (.trimmed flag (.ready r ⟨[],packet bs ++ PackedCell.data a :: tail⟩) d w z) events t) :
    let x : PackedHead := ⟨[],packet bs ++ PackedCell.data a :: tail⟩
    ChargedSegment tick (.prior start live)
      (.shape flag (.cross (.prior (.ready r x) live.work live.cap) live.bank) d w z) events
      (t+(1+PublicEuclidRotation.shapeCost bs.length+1)) := by
  have J := PublicInitialDerivativeShape.initial_positive r live.work live.cap live.bank bs a tail hb
  exact from_ready start flag r _ live _ d w z events t _ H J (by intro E; cases E)

end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeShapeJoin
