import FactorizationAlgebra.PublicHigherDerivativeStreamJoin
import FactorizationAlgebra.PublicHigherDerivativeTrim

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrimJoin

open Polynomial PrimeFieldFactorization PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row packets)
open PublicHigherDerivativeGuard (normalizedCoeffs normalized_poly)
open PublicHigherDerivativeRows (products products_packet derivativeCoeffs derivativePacket derivative_packet_exact)
open PublicHigherDerivativeTrim (highestNonzero trailing_zeros canonical_kept extraBudget)
open PublicHigherCutoffFourth (before_switch)

inductive State (C k : ℕ) where
  | prior (s : PublicHigherDerivativeStreamJoin.State C k)
  | trimmed (flag : Bool) (s : PublicHigherDerivativeTrim.State)
      (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))

private def finished (s : PublicHigherDerivativeRows.State) : Bool :=
  (PublicHigherDerivativeTrim.branch s).isSome

def tick {C k : ℕ} : State C k → State C k × List Bool
  | .prior s =>
      match s with
      | .rows flag a d w z =>
          if finished a then
            let v := PublicHigherDerivativeTrim.tick (.prior a)
            (.trimmed flag v.1 d w z,v.2)
          else
            let v := PublicHigherDerivativeStreamJoin.tick s
            (.prior v.1,v.2)
      | _ =>
          let v := PublicHigherDerivativeStreamJoin.tick s
          (.prior v.1,v.2)
  | .trimmed flag a d w z =>
      let v := PublicHigherDerivativeTrim.tick a
      (.trimmed flag v.1 d w z,v.2)

private def ready {C k : ℕ} : PublicHigherDerivativeStreamJoin.State C k → Bool
  | .rows _ a _ _ _ => finished a
  | _ => false

private theorem ready_idle {C k : ℕ} (s : PublicHigherDerivativeStreamJoin.State C k)
    (H : ready s = true) : PublicHigherDerivativeStreamJoin.tick s = (s,[]) := by
  cases s with
  | prior s => simp [ready] at H
  | rows flag a d w z =>
      cases a <;> first | rfl | simp [ready,finished,PublicHigherDerivativeTrim.branch] at H

private theorem ready_go {C k : ℕ} (s : PublicHigherDerivativeStreamJoin.State C k)
    (H : ready s = false) :
    tick (.prior s) = (.prior (PublicHigherDerivativeStreamJoin.tick s).1,
      (PublicHigherDerivativeStreamJoin.tick s).2) := by
  cases s with
  | prior s => rfl
  | rows flag a d w z =>
      change finished a = false at H
      simp only [tick,H,Bool.false_eq_true,ite_false]

private theorem trim_lift {C k : ℕ} (flag : Bool) (a : PublicHigherDerivativeTrim.State)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (n : ℕ) :
    execute (tick (C := C)) n (.trimmed flag a d w z) =
      let v := execute PublicHigherDerivativeTrim.tick n a
      (.trimmed flag v.1 d w z,v.2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

private theorem join_trim {C k : ℕ} (start : PublicHigherDerivativeStreamJoin.State C k)
    (flag : Bool) (a : PublicHigherDerivativeRows.State) (b : PublicHigherDerivativeTrim.State)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (events : List Bool) (t u : ℕ) (R : finished a = true)
    (H : ChargedSegment PublicHigherDerivativeStreamJoin.tick start (.rows flag a d w z) events t)
    (J : ChargedSegment PublicHigherDerivativeTrim.tick (.prior a) b [] u)
    (NB : b ≠ .prior a) :
    ChargedSegment tick (.prior start) (.trimmed flag b d w z) events (t+u) := by
  obtain ⟨i,hi,hI⟩ := H
  obtain ⟨j,hj,hJ⟩ := before_switch ready PublicHigherDerivativeStreamJoin.tick tick State.prior
    ready_idle ready_go _ _ _ _ hI
  have P : ChargedSegment tick (.prior start) (.prior (.rows flag a d w z)) events t :=
    ⟨j,by omega,hJ⟩
  obtain ⟨v,hv,hV⟩ := J
  cases v with
  | zero =>
      have B : PublicHigherDerivativeTrim.State.prior a = b := congrArg Prod.fst hV
      exact (NB B.symm).elim
  | succ v =>
      have F : ChargedSegment (tick (C := C)) (.prior (.rows flag a d w z))
          (.trimmed flag b d w z) [] u :=
        ⟨v+1,hv,by
          have K := congrArg (fun q : PublicHigherDerivativeTrim.State × List Bool =>
            (State.trimmed (C := C) flag q.1 d w z,q.2)) hV
          simpa only [execute.eq_2,tick,R,ite_true,trim_lift] using K⟩
      simpa only [List.append_nil] using P.join F

theorem from_pure {C k : ℕ} (start : PublicHigherDerivativeStreamJoin.State C k)
    (flag : Bool) (r : Row) (out : PackedHead)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (events : List Bool) (t : ℕ)
    (H : ChargedSegment PublicHigherDerivativeStreamJoin.tick start
      (.rows flag (.pure r out) d w z) events t) :
    ChargedSegment tick (.prior start) (.trimmed flag (.pure r out) d w z) events (t+1) := by
  have P : ChargedSegment PublicHigherDerivativeRows.tick (.pure r out) (.pure r out) [] 0 :=
    ⟨0,by decide,rfl⟩
  exact join_trim start flag _ _ d w z events t 1 rfl H
    (PublicHigherDerivativeTrim.preserve_pure _ r out [] 0 P) (by intro E; cases E)

section Raw

variable {p : ℕ} [Fact p.Prime]

/-- On the authentic regular branch, the derivative's nonzero witness comes
from the already recorded cutoff classification and zero flag. -/
theorem classified_nonzero (pre : List (ZMod p)) (lead : ZMod p) (flag zero : Bool)
    (hZero : zero = true ↔ (ofDense (normalizedCoeffs pre lead)).derivative = 0)
    (hLarge : flag = false → zero = false) (hReg : (flag && zero) = false) :
    (ofDense (normalizedCoeffs pre lead)).derivative ≠ 0 := by
  intro E
  have Z := hZero.mpr E
  cases flag
  · have F := hLarge rfl
    simp [F] at Z
  · simp [Z] at hReg

/-- Only terminal zero records of the literal emitted derivative are erased.
The retained row, occupied interior records and threshold board stay in place. -/
theorem from_regular {C k : ℕ} (start : PublicHigherDerivativeStreamJoin.State C k)
    (pre : List (ZMod p)) (lead : ZMod p) (r : Row) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (events : List Bool) (t : ℕ)
    (hnz : (ofDense (normalizedCoeffs pre lead)).derivative ≠ 0)
    (H : ChargedSegment PublicHigherDerivativeStreamJoin.tick start
      (.rows flag (.regular r ⟨[],packets (PublicNonmonicPowerIngress.mountedWidth p)
        (products p 1 ((normalizedCoeffs pre lead).map ZMod.val).tail)⟩) d w z)
      events t) :
    ∃ (earlier : List (ZMod p)) (a : ZMod p) (k₀ : ℕ),
      a ≠ 0 ∧ derivativeCoeffs pre lead = (earlier++[a])++List.replicate k₀ 0 ∧
      readPadded (paddedCoefficients (earlier++[a])) =
        some (earlier.length,(ofDense (normalizedCoeffs pre lead)).derivative) ∧
      ChargedSegment tick (.prior start)
        (.trimmed flag (.ready r ⟨[],paddedCoefficients (earlier++[a])⟩) d w z) events
        (t + extraBudget p (derivativePacket pre lead).length (paddedCoefficients earlier).length k₀) := by
  have G := derivative_packet_exact pre lead
  rw [← normalized_poly pre lead] at G
  obtain ⟨earlier,a,k₀,ha,hk⟩ := highestNonzero (derivativeCoeffs pre lead) (by rwa [G])
  have X : derivativePacket pre lead = paddedCoefficients ((earlier++[a])++List.replicate k₀ 0) := by
    rw [derivativePacket,hk]
  rw [products_packet,X] at H
  let src : PackedHead := ⟨[],paddedCoefficients ((earlier++[a])++List.replicate k₀ 0)⟩
  let q : PublicHigherDerivativeRows.State := .regular r src
  have P : ChargedSegment PublicHigherDerivativeRows.tick q q [] 0 := ⟨0,by decide,rfl⟩
  have Q := PublicHigherDerivativeTrim.mounted_trim q r earlier a ha k₀ [] 0 P
  have S := join_trim start flag q _ d w z events t _ rfl H
    (by simpa only [Nat.zero_add] using Q) (by intro E; cases E)
  rw [← X] at S
  have sem : ofDense (earlier++[a]) = (ofDense (normalizedCoeffs pre lead)).derivative := by
    rw [hk,trailing_zeros] at G
    exact G
  have parse := readPadded_padded (earlier++[a]) (canonical_kept earlier a ha)
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,sem] at parse
  exact ⟨earlier,a,k₀,ha,hk,parse,S⟩

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeTrimJoin
