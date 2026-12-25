import FactorizationAlgebra.PublicHigherCutoffOrder
import FactorizationAlgebra.PublicHigherStride

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffRoute

open Polynomial
open PrimeFieldFactorization.PublicDispatcher (small large_cube_guard)
open PrimeFieldFactorization.PublicFactorOutputCodec (ofDense)
open PublicHigherDerivativeGuard (normalizedCoeffs)
open PublicHigherNormalizeRows (Row packetResult rowBudget)
open PublicHigherCutoffOperands (Work)
open PublicHigherCutoffScale (thresholdWire constantWord)
open PublicHigherCutoffFourth (fourthBits before_switch)
open UnaryIndexTape (ready)

theorem large_degree_lt (C p n : ℕ) (hC : 1 ≤ C) (hn : 0 < n)
    (hlarge : small C p n = false) : n < p := by
  have H := large_cube_guard C p n n hC hlarge (Nat.le_refl n)
  have E : n^1 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
  rw [pow_one] at E
  exact E.trans_lt H

/-- Only the large arm skips the derivative-zero test. Its degree
is too small to vanish in the prime field. No squarefreeness follows. -/
theorem large_normalized_derivative_ne_zero {p : ℕ} [Fact p.Prime] (C : ℕ) (hC : 1 ≤ C)
    (pre : List (ZMod p)) (lead : ZMod p) (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (hlarge : small C p pre.length = false) :
    (ofDense (normalizedCoeffs pre lead)).derivative ≠ 0 := by
  let n := pre.length
  have hn : n < p := large_degree_lt C p n hC (by dsimp [n]; omega) hlarge
  have hc : (ofDense (normalizedCoeffs pre lead)).coeff n = 1 := by
    change ((pre++[lead]).map (fun c => c*lead⁻¹))[pre.length]?.getD 0 = 1
    rw [List.getElem?_map,List.getElem?_append_right (Nat.le_refl pre.length)]
    simp [hl]
  have z : (n : ZMod p) ≠ 0 := by
    intro E
    have H := ZMod.val_natCast_of_lt hn
    rw [E,ZMod.val_zero] at H
    dsimp [n] at H
    omega
  intro E
  have K := congrArg (fun f : (ZMod p)[X] => f.coeff (n-1)) E
  have j : n-1+1 = n := by dsimp [n]; omega
  rw [coeff_derivative,j,hc,one_mul,coeff_zero] at K
  have T := congrArg (fun m : ℕ => (m : ZMod p)) j
  simp only [Nat.cast_add,Nat.cast_one] at T
  exact z (T.symm.trans K)

inductive State (C k : ℕ) where
  | prior (s : PublicHigherCutoffOrder.State C k) (blank : PackedHead)
  | smallPending (s : PublicHigherDerivativeGuard.State) (blank : PackedHead)
      (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))
  | largeRegular (s : PublicHigherStride.State)
      (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))

/-- The existing regular stride entry is valid as soon as the live
flag selects large. The small arm still owes its actual derivative scan. -/
def route {C k : ℕ} (flag : Bool) (out : PackedHead) (r : Row)
    (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6)) : State C k :=
  if flag then .smallPending (.prior (.ready r)) out d w b
  else .largeRegular (PublicHigherStride.leaveGuard (false,r) out) d w b

private def classified {C k : ℕ} : PublicHigherCutoffOrder.State C k → Bool
  | .comparing _ _ _ _ (.rightBack _ .ready) => true
  | _ => false

def tick {C k : ℕ} : State C k → State C k × List Bool
  | .prior s out =>
      match s with
      | .comparing r d w b (.rightBack flag .ready) => (route flag out r d w b,[])
      | _ =>
          let a := PublicHigherCutoffOrder.tick s
          (.prior a.1 out,a.2)
  | s@(.smallPending _ _ _ _ _) | s@(.largeRegular _ _ _ _) => (s,[])

private theorem classified_idle {C k : ℕ} (s : PublicHigherCutoffOrder.State C k)
    (h : classified s = true) : PublicHigherCutoffOrder.tick s = (s,[]) := by
  cases s with
  | prior a => simp [classified] at h
  | comparing r d w b q =>
      cases q with
      | rightBack f phase =>
          cases phase <;> simp only [classified,Bool.false_eq_true] at h
          change (PublicHigherCutoffOrder.State.comparing
            {r with frame := {r.frame with modulus := r.frame.modulus}} d w
            {b with bank := Function.update b.bank (thresholdWire 2) (b.bank (thresholdWire 2))}
            (.rightBack f .ready),[]) = _
          cases r
          simp
      | _ => simp [classified] at h

private theorem classified_go {C k : ℕ} (out : PackedHead) (s : PublicHigherCutoffOrder.State C k)
    (h : classified s = false) :
    tick (.prior s out) = (.prior (PublicHigherCutoffOrder.tick s).1 out,(PublicHigherCutoffOrder.tick s).2) := by
  cases s with
  | prior a => rfl
  | comparing r d w b q =>
      cases q with
      | rightBack f phase => cases phase <;> first | rfl | simp [classified] at h
      | _ => rfl

theorem from_comparison {C k : ℕ} (s : PublicHigherCutoffOrder.State C k) (t : ℕ)
    (r : Row) (d w : UnaryIndexTape.State) (b : WiredSchoolbookState k (Fin 6))
    (flag : Bool) (out : PackedHead) (events : List Bool)
    (H : ChargedSegment PublicHigherCutoffOrder.tick s (.comparing r d w b (.rightBack flag .ready)) events t) :
    ChargedSegment tick (.prior s out) (route flag out r d w b) events (t+1) := by
  obtain ⟨i,hi,hI⟩ := H
  obtain ⟨j,hj,hJ⟩ := before_switch classified PublicHigherCutoffOrder.tick tick (fun s => State.prior s out)
    classified_idle (classified_go out) _ _ _ _ hI
  refine ⟨j+1,by omega,?_⟩
  rw [show j+1 = j+(1:ℕ) by rfl,execute_add,hJ]
  simp [execute,tick]

section Raw

variable {p k : ℕ} [Fact p.Prime]

def fromRaw (C p : ℕ) (src : List Bool) (a b : BaseBitPair) (w : Work k) : State C k :=
  .prior (PublicHigherCutoffOrder.fromRaw C p src a b w) ⟨[],[]⟩

/-- Dispatch the measured class without executing a job. The blank
stride pair is reserved from raw ingress and remains unopened on the
large arm, whose normalized polynomial has a nonzero derivative. -/
theorem raw_cutoff_route (C : ℕ) (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      let bits := PublicHigherCutoffBase.baseBits (flatBaseMixedProduct xs ys)
      let threshold := flatBaseMixedProduct (fourthBits bits) (constantWord C)
      r.output = ⟨[],packetResult pre lead⟩ ∧
      r.frame.modulus = ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) p⟩ ∧
      WordBitView (z.bank (thresholdWire 2)) ⟨[],threshold⟩ ∧
      z.stack = w.stack ∧ z.depth = w.depth ∧
      (small C p pre.length = false → (ofDense (normalizedCoeffs pre lead)).derivative ≠ 0) ∧
      ChargedSegment tick (fromRaw C p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (route (small C p pre.length) ⟨[],[]⟩ r (ready [] xs) (ready [] ys) z) out
        (rowBudget pre lead e+6*pre.length+6+(6*PublicNonmonicPowerIngress.mountedWidth p-1)
          +(2*(xs.length+ys.length)+9)+1+flatBaseMixedPhysicalBudget xs.length ys.length
          +(2*(flatBaseMixedProduct xs ys).length+14)
          +PublicHigherCutoffFourth.fourthBudget xs.length ys.length bits
          +PublicHigherCutoffScale.scaleBudget C (flatBaseMixedProduct bits bits).length
            (flatBaseMixedProduct bits bits).length (fourthBits bits).length
          +1+PublicHigherCutoffOrder.compareCost (PublicNonmonicPowerIngress.mountedWidth p) threshold.length+1) := by
  obtain ⟨e,r,out,xs,ys,z,U,V,W,S,D,K⟩ := PublicHigherCutoffOrder.raw_cutoff_compare C pre lead h hl a b w X Y B
  exact ⟨e,r,out,xs,ys,z,U,V,W,S,D,large_normalized_derivative_ne_zero C hC pre lead h hl,
    from_comparison _ _ r (ready [] xs) (ready [] ys) z (small C p pre.length) ⟨[],[]⟩ out K⟩

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherCutoffRoute
