import FactorizationAlgebra.PublicEuclidMonic
import FactorizationAlgebra.PublicHigherCutoffFourth

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicInitialDerivativeShape

open Polynomial PrimeFieldFactorization PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row)
open PublicEuclidRotation (Scan shapeTick shapeCost)
open PublicRemainderSecond (Workspace blank)

inductive State where
  | prior (s : PublicHigherDerivativeTrim.State) (work : PackedHead)
      (cap : WordHead) (bank : Workspace)
  | pure (row : Row) (x work : PackedHead) (cap : WordHead) (bank : Workspace)
  | ready (row : Row) (x work : PackedHead) (cap : WordHead) (bank : Workspace)
  | scanning (row : Row) (work : PackedHead) (cap : WordHead) (bank : Workspace) (scan : Scan)
  | cross (s : PublicRemainderCancel.Call) (bank : Workspace)
  | unit (s : PublicEuclidMonic.State)
  | refused (row : Row) (x work : PackedHead) (cap : WordHead) (bank : Workspace)

/-- This is the initial derivative, not a new remainder. On a positive
shape the blank work packet does not act as the dividend. -/
def tick : State → State × List Bool
  | .prior s work cap w =>
      match s with
      | .ready r x => (.ready r x work cap w,[])
      | .pure r x => (.pure r x work cap w,[])
      | _ => let u := PublicHigherDerivativeTrim.tick s; (.prior u.1 work cap w,u.2)
  | .ready r x work cap w => (.scanning r work cap w ⟨.first false,x⟩,[])
  | .scanning r work cap w s =>
      match s.mode with
      | .done .singleton =>
          (.unit (.unit r work cap w.divisor w.coefficient
            ⟨.write true,s.lane.past,s.lane.rest,w.target.past,w.target.rest⟩),[])
      | .done .positive => (.cross (.prior (.ready r s.lane) work cap) w,[])
      | .done .bad => (.refused r s.lane work cap w,[])
      | _ => (.scanning r work cap w (shapeTick s).1,(shapeTick s).2)
  | .cross s w => let x := PublicRemainderCancel.callTick s; (.cross x.1 w,x.2)
  | .unit s => let x := PublicEuclidMonic.tick s; (.unit x.1,x.2)
  | s@(.refused _ _ _ _ _) | s@(.pure _ _ _ _ _) => (s,[])

def fromTrim (s : PublicHigherDerivativeTrim.State) : State :=
  .prior s ⟨[],[]⟩ ⟨[],[]⟩ blank

private def trimDone : PublicHigherDerivativeTrim.State → Bool
  | .ready _ _ | .pure _ _ => true
  | _ => false

private theorem trim_idle (s : PublicHigherDerivativeTrim.State) (h : trimDone s = true) :
    PublicHigherDerivativeTrim.tick s = (s,[]) := by
  cases s <;> first | rfl | simp [trimDone] at h

private theorem trim_go (s : PublicHigherDerivativeTrim.State) (h : trimDone s = false) :
    tick (fromTrim s) = (fromTrim (PublicHigherDerivativeTrim.tick s).1,
      (PublicHigherDerivativeTrim.tick s).2) := by
  cases s <;> first | rfl | simp [trimDone] at h

theorem reached_trim (s : PublicHigherDerivativeTrim.State) (r : Row) (x : PackedHead)
    (events : List Bool) (t : ℕ)
    (H : ChargedSegment PublicHigherDerivativeTrim.tick s (.ready r x) events t) :
    ChargedSegment tick (fromTrim s) (.ready r x ⟨[],[]⟩ ⟨[],[]⟩ blank) events (t+1) := by
  obtain ⟨i,hi,hI⟩ := H
  obtain ⟨j,hj,hJ⟩ := PublicHigherCutoffFourth.before_switch trimDone PublicHigherDerivativeTrim.tick
    tick fromTrim trim_idle trim_go _ _ _ _ hI
  have P : ChargedSegment tick (fromTrim s) (fromTrim (.ready r x)) events t := ⟨j,by omega,hJ⟩
  have Q : ChargedSegment tick (fromTrim (.ready r x)) (.ready r x ⟨[],[]⟩ ⟨[],[]⟩ blank)
      [] 1 := ⟨1,by decide,rfl⟩
  simpa only [List.append_nil] using P.join Q

private def scanned : Scan → Bool
  | ⟨.done _,_⟩ => true
  | _ => false

private theorem scan_idle (s : Scan) (h : scanned s = true) : shapeTick s = (s,[]) := by
  obtain ⟨mode,lane⟩ := s
  cases mode <;> first | rfl | simp [scanned] at h

private theorem scan_go (r : Row) (g : PackedHead) (b : WordHead) (w : Workspace)
    (s : Scan) (h : scanned s = false) :
    tick (.scanning r g b w s) = (.scanning r g b w (shapeTick s).1,(shapeTick s).2) := by
  obtain ⟨mode,lane⟩ := s
  cases mode <;> first | rfl | simp [scanned] at h

private theorem liftUnit (s : PublicEuclidMonic.State) (n : ℕ) :
    execute tick n (.unit s) = let x := execute PublicEuclidMonic.tick n s; (.unit x.1,x.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

private theorem scanPaid (r : Row) (g : PackedHead) (b : WordHead) (w : Workspace)
    (bs : List Bool) (tail : List PackedCell) (h : bs ≠ []) :
    ChargedSegment tick (.ready r ⟨[],packet bs++tail⟩ g b w)
      (.scanning r g b w ⟨.done (PublicEuclidRotation.tailShape tail),⟨[],packet bs++tail⟩⟩)
      [] (1+shapeCost bs.length) := by
  have E := PublicEuclidRotation.shape_exact bs tail h
  obtain ⟨j,hj,hJ⟩ := PublicHigherCutoffFourth.before_switch scanned shapeTick tick
    (State.scanning r g b w) scan_idle (scan_go r g b w) _ _ _ _ E
  let s : State := .scanning r g b w ⟨.first false,⟨[],packet bs++tail⟩⟩
  have S : ChargedSegment tick (.ready r ⟨[],packet bs++tail⟩ g b w) s [] 1 :=
    ⟨1,by decide,rfl⟩
  exact S.join (⟨j,hj,hJ⟩ : ChargedSegment tick s _ [] _)

theorem initial_positive (r : Row) (work : PackedHead) (cap : WordHead) (w : Workspace)
    (bs : List Bool) (x : Bool) (as : List PackedCell) (h : bs ≠ []) :
    let lane : PackedHead := ⟨[],packet bs++PackedCell.data x::as⟩
    ChargedSegment tick (.ready r lane work cap w)
      (.cross (.prior (.ready r lane) work cap) w) [] (1+shapeCost bs.length+1) := by
  have S := scanPaid r work cap w bs (.data x::as) h
  have U : ChargedSegment tick
      (.scanning r work cap w ⟨.done .positive,⟨[],packet bs++PackedCell.data x::as⟩⟩)
      (.cross (.prior (.ready r ⟨[],packet bs++PackedCell.data x::as⟩) work cap) w)
      [] 1 := ⟨1,by decide,rfl⟩
  exact S.join U

/-- On the reached nonzero constant derivative, one shape scan and the
existing writer return a literal monic unit. Blanks are the caller's
distinct parked workspace; the normalized row and derivative are restored. -/
theorem initial_singleton {p : ℕ} [Fact p.Prime] (r : Row) (work : PackedHead)
    (cap : WordHead) (a : ZMod p) (ha : a ≠ 0) :
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let x : PackedHead := ⟨[],paddedCoefficients [a]⟩
    IsUnit (C a : (ZMod p)[X]) ∧
    ChargedSegment tick (.ready r x work cap blank)
      (.unit (.ready ⟨r,work,x,cap,⟨⟨[],paddedCoefficients [(1 : ZMod p)]⟩,⟨[],[]⟩,⟨[],[]⟩⟩⟩))
      [] (1+shapeCost n+1+PublicEuclidMonic.unitCost p) := by
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let bs := canonicalBits n a.val
  let x : PackedHead := ⟨[],paddedCoefficients [a]⟩
  have unitA : IsUnit (C a : (ZMod p)[X]) := (isUnit_iff_ne_zero.mpr ha).map C
  have L : bs.length = n := canonicalBits_length _ _
  have N : bs ≠ [] := by
    intro E
    rw [E,List.length_nil] at L
    change 0 = Nat.clog 2 p+1 at L
    omega
  have X : packet bs ++ [] = x.rest := by
    rw [List.append_nil]
    change packet (canonicalBits n a.val) = packet (rawWord a ++ [false]) ++ []
    rw [List.append_nil,PublicNonmonicPowerIngress.padded_word]
  have S := scanPaid r work cap blank bs [] N
  rw [X,L] at S
  let A := PublicEuclidMonic.admit (.unit r work x cap blank)
  have G : ChargedSegment tick (.scanning r work cap blank ⟨.done .singleton,x⟩) (.unit A) [] 1 :=
    ⟨1,by decide,rfl⟩
  obtain ⟨j,hj,hJ⟩ := PublicEuclidMonic.unit_actual r work cap a
  refine ⟨unitA,(S.join G).join ?_⟩
  exact ⟨j,hj,by
    change execute PublicEuclidMonic.tick j A = _ at hJ
    simp only [liftUnit,hJ]⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicInitialDerivativeShape
