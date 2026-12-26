import FactorizationAlgebra.PublicHigherDerivativeRoute

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeStrideJoin

open Polynomial
open PrimeFieldFactorization.PublicDispatcher (small)
open PrimeFieldFactorization.PublicFactorOutputCodec (ofDense)
open PublicHigherDerivativeGuard (normalizedCoeffs derivativeSeen)
open PublicHigherNormalizeRows (Row packets)
open PublicHigherCutoffOperands (Work)
open PublicHigherCutoffFourth (before_switch)
open PublicHigherDerivativeRoute (Origin origin_reads scanBudget routeBudget reached)
open UnaryIndexTape (ready)

inductive State (C k : ℕ) where
  | prior (s : PublicHigherDerivativeRoute.State C k)
  | stride (small : Bool) (s : PublicHigherStride.State)
      (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))

/-- The arithmetic class and derivative flag remain separate. Only a
small row with a true derivative-zero flag opens the stride output. -/
def tick {C k : ℕ} : State C k → State C k × List Bool
  | .prior s =>
      match s with
      | .small (.ready zero r) out d w z => (.stride true (.prior (.ready zero r) out) d w z,[])
      | .large a d w z => (.stride false a d w z,[])
      | _ =>
          let a := PublicHigherDerivativeRoute.tick s
          (.prior a.1,a.2)
  | .stride f s d w z =>
      let a := PublicHigherStride.tick s
      (.stride f a.1 d w z,a.2)

private def scanned {C k : ℕ} : PublicHigherDerivativeRoute.State C k → Bool
  | .small (.ready _ _) _ _ _ _ | .large _ _ _ _ => true
  | _ => false

private theorem scanIdle {C k : ℕ} (s : PublicHigherDerivativeRoute.State C k) (h : scanned s = true) :
    PublicHigherDerivativeRoute.tick s = (s,[]) := by
  cases s with
  | prior s => simp [scanned] at h
  | large a d w z => rfl
  | small a out d w z =>
      cases a <;> simp_all [scanned,PublicHigherDerivativeRoute.tick,PublicHigherDerivativeGuard.tick]

private theorem scanGo {C k : ℕ} (s : PublicHigherDerivativeRoute.State C k) (h : scanned s = false) :
    tick (.prior s) = (.prior (PublicHigherDerivativeRoute.tick s).1,(PublicHigherDerivativeRoute.tick s).2) := by
  cases s with
  | prior s => rfl
  | large a d w z => simp [scanned] at h
  | small a out d w z => cases a <;> first | rfl | simp [scanned] at h

private theorem stride_lift {C k : ℕ} (flag : Bool) (s : PublicHigherStride.State) (n : ℕ)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) :
    execute (tick (C := C)) n (.stride flag s d w z) =
      let a := execute PublicHigherStride.tick n s
      (.stride flag a.1 d w z,a.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

def strideWord (n p : ℕ) (xs : List Nat) : List PackedCell :=
  packets n (PublicHigherStride.chosen p 0 xs)

def strideBudget (small zero : Bool) (n p : ℕ) (r : Row) (xs : List Nat) :=
  1+(if small then
    (if zero then PublicHigherStride.extraBudget n r.output.rest.length xs.length (strideWord n p xs).length
     else 1)
    else 0)

def disposition (small zero : Bool) (r : Row) (word : List PackedCell) : PublicHigherStride.State :=
  if small && zero then .done r ⟨[],word⟩ else .regular r ⟨[],[]⟩

private theorem one {C k : ℕ} {s z : State C k} (H : tick s = (z,[])) :
    ChargedSegment tick s z [] 1 := ⟨1,by decide,by simp [execute,H]⟩

/-- Consume the actual classified derivative result. A false result
takes the existing unopened regular path. A true result uses the
existing stride machine on the same row and the same virgin output. -/
theorem from_derivative {C k : ℕ} (s : PublicHigherDerivativeRoute.State C k) (t : ℕ)
    (r : Row) (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (flag zero : Bool) (out : List Bool) (n p : ℕ) (xs : List Nat)
    (hp : 0 < p) (fit : p < 2^n) (ha : ∀ a ∈ xs, a < p)
    (pk : r.output = ⟨[],packets n xs⟩) (hm : r.frame.modulus = ⟨[],canonicalBits n p⟩)
    (blank : (selectRoles r.frame.roles r.frame.tapes).t2.rest = [])
    (H : ChargedSegment PublicHigherDerivativeRoute.tick s (reached flag zero r d w z) out t) :
    ChargedSegment tick (.prior s) (.stride flag (disposition flag zero r (strideWord n p xs)) d w z) out
      (t+strideBudget flag zero n p r xs) := by
  obtain ⟨i,hi,hI⟩ := H
  obtain ⟨j,hj,hJ⟩ := before_switch scanned PublicHigherDerivativeRoute.tick tick State.prior
    scanIdle scanGo _ _ _ _ hI
  have P : ChargedSegment tick (.prior s) (.prior (reached flag zero r d w z)) out t := ⟨j,by omega,hJ⟩
  cases flag with
  | false =>
      have gate := one (s := State.prior (reached false zero r d w z : PublicHigherDerivativeRoute.State C k))
        (z := State.stride false (.regular r ⟨[],[]⟩) d w z) rfl
      simpa only [List.append_nil,disposition,strideBudget,Bool.false_and,Bool.false_eq_true,ite_false,Nat.add_zero]
        using P.join gate
  | true =>
      let s₀ : PublicHigherDerivativeGuard.State := .ready zero r
      let q := PublicHigherStride.State.prior s₀ ⟨[],[]⟩
      have gate := one (s := State.prior (reached true zero r d w z : PublicHigherDerivativeRoute.State C k))
        (z := State.stride true q d w z) rfl
      have norm : ChargedSegment PublicHigherDerivativeGuard.tick s₀ (.ready zero r) [] 0 := ⟨0,by decide,rfl⟩
      cases zero with
      | false =>
          obtain ⟨i,hi,hI⟩ := PublicHigherStride.ready_false s₀ r [] 0 ⟨[],[]⟩ norm
          have R : ChargedSegment (tick (C := C)) (.stride true q d w z) (.stride true (.regular r ⟨[],[]⟩) d w z) [] 1 :=
            ⟨i,hi,by simp only [stride_lift,q,hI]⟩
          simpa only [List.append_nil,disposition,strideBudget,Bool.true_and,Bool.false_eq_true,
            ite_false,ite_true,Nat.add_assoc] using (P.join gate).join R
      | true =>
          let op := strideWord n p xs
          let budget := PublicHigherStride.extraBudget n r.output.rest.length xs.length op.length
          obtain ⟨i,hi,hI⟩ := PublicHigherStride.ready_true s₀ r [] 0 n p xs hp fit ha norm pk hm blank
          have R : ChargedSegment (tick (C := C)) (.stride true q d w z) (.stride true (.done r ⟨[],op⟩) d w z) [] budget :=
            ⟨i,by simpa only [Nat.zero_add,budget,op,strideWord] using hi,by simp only [stride_lift,q,hI,op,strideWord]⟩
          simpa only [List.append_nil,disposition,strideBudget,Bool.true_and,ite_true,Nat.add_assoc,op,budget]
            using (P.join gate).join R

section Raw

variable {p k : ℕ} [Fact p.Prime]

def fromRaw (C p : ℕ) (src : List Bool) (a b : BaseBitPair) (w : Work k) : State C k :=
  .prior (PublicHigherDerivativeRoute.fromRaw C p src a b w)

/-- The authentic higher row reaches either an unopened regular entry
or the exact selected p-stride packet. This does not recurse on that
packet or construct the squarefree job list. -/
theorem raw_stride_route (C : ℕ) (hC : 1 ≤ C) (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0)
    (a b : BaseBitPair) (w : Work k) (X : WordBitView a ⟨[],[]⟩) (Y : WordBitView b ⟨[],[]⟩)
    (B : ∀ j, WordBitView (w.pair j) ⟨[],[]⟩) :
    ∃ (e : List Bool) (r : Row) (out xs ys : List Bool) (z : WiredSchoolbookState k (Fin 6)),
      let ys' := (normalizedCoeffs pre lead).map ZMod.val
      let flag := small C p pre.length
      let zero := !derivativeSeen p 0 ys'
      let n := PublicNonmonicPowerIngress.mountedWidth p
      Origin pre lead e r ∧
      (zero = true ↔ (ofDense (normalizedCoeffs pre lead)).derivative = 0) ∧
      (flag = false → zero = false) ∧
      ChargedSegment tick (fromRaw C p (PublicHigherLeadingCapture.words pre lead).flatten a b w)
        (.stride flag (disposition flag zero r (strideWord n p ys')) (ready [] xs) (ready [] ys) z) out
        (routeBudget pre lead e C xs ys+1+(if flag then scanBudget n r ys' else 0)+strideBudget flag zero n p r ys') ∧
      PublicHigherCutoffScale.TagPairBlank z ∧ PublicHigherCutoffScale.RetainedScaleWithin C z
        (fun bits => bits.length ≤ 4*(pre.length+PublicNonmonicPowerIngress.mountedWidth p+6)) := by
  let ys' := (normalizedCoeffs pre lead).map ZMod.val
  obtain ⟨e,r,out,xs,ys,z,H,hZero,hLarge,R,tag⟩ :=
    PublicHigherDerivativeRoute.raw_derivative_route C hC pre lead h hl a b w X Y B
  obtain ⟨hMod,hP,hBlank⟩ := origin_reads pre lead e r H
  have ha : ∀ a ∈ ys', a < p := by
    intro a ha
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    exact ZMod.val_lt b
  exact ⟨e,r,out,xs,ys,z,H,hZero,hLarge,
    from_derivative _ _ r (ready [] xs) (ready [] ys) z (small C p pre.length) (!derivativeSeen p 0 ys') out _ p ys'
      (Fact.out : p.Prime).pos (PublicNonmonicPowerIngress.mountedWidth_fits p) ha hP hMod hBlank R,tag⟩

/-- Read the literal terminal packet of the joined controller in its pure-power
case. The degree descent is about that very packet, not a second run. -/
theorem reached_pure_reread (pre : List (ZMod p)) (lead : ZMod p)
    (h : 2 ≤ pre.length) (hl : lead ≠ 0) (r : Row) (flag zero : Bool)
    (hZero : zero = true ↔ (ofDense (normalizedCoeffs pre lead)).derivative = 0)
    (hLarge : flag = false → zero = false)
    (hz : (ofDense (normalizedCoeffs pre lead)).derivative = 0) :
    let cs := normalizedCoeffs pre lead
    let ys := PrimeFieldFactorization.denseCoefficientStride p cs
    disposition flag zero r
      (strideWord (PublicNonmonicPowerIngress.mountedWidth p) p (cs.map ZMod.val)) =
        .done r ⟨[],PublicHigherStride.stridePacket pre lead⟩ ∧
    PrimeFieldFactorization.PublicFactorInputCodec.readPadded (PublicHigherStride.stridePacket pre lead) =
      some (ys.length - 1, ofDense ys) ∧
    (ofDense cs = ofDense ys ^ p ∧ (ofDense ys).natDegree < (ofDense cs).natDegree) := by
  have Z := hZero.mpr hz
  have F : flag = true := by
    cases flag
    · simp [Z] at hLarge
    · rfl
  obtain ⟨E,R,D⟩ := PublicHigherStride.stridePacket_semantics pre lead h hl hz
  refine ⟨?_,R,D⟩
  simp only [disposition,F,Z,Bool.true_and,ite_true,strideWord,E]

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeStrideJoin
