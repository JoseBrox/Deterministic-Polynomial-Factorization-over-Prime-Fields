import FactorizationAlgebra.PublicSerialThirdAdmission
namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSerialThirdQuotients

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherDerivativeShapeJoin (Lanes)
open PublicQuotientComplete (Terminal bank saved)
open PublicSquarefreeGcd (InnerAdmission)
open PublicSquarefreeFirstQuotients (Outcome owned ownedCost)
set_option autoImplicit false
variable {C k : ℕ}

inductive State (C k : ℕ) where
  | prior (s : PublicSerialThirdAdmission.State C k)
  | quotient (wire : WordHead) (flag : Bool) (d w : UnaryIndexTape.State)
      (z : WiredSchoolbookState k (Fin 6)) (pad : Bool) (earlier : PackedHead)
      (s : PublicSquarefreeFirstQuotients.State)

private def inlet : PublicSerialThirdAdmission.State C k → Option (State C k)
  | .next (.gcd wire flag d w z pad earlier (.ready r)) =>
    if PublicSquarefreeFirstQuotients.preflight r then
      some (.quotient wire flag d w z pad earlier (PublicSquarefreeFirstQuotients.start r))
    else none
  | _ => none

/-- Only the owned nonunit reply opens the quotient controller.
The existing cutoff bank, including any parked multiplicity pair, is untouched. -/
def tick (live : Lanes) : State C k → State C k × List Bool
  | .prior s =>
    match inlet s with
    | some q => (q,[])
    | none => let q := PublicSerialThirdAdmission.tick live s; (.prior q.1,q.2)
  | .quotient wire flag d w z pad earlier s =>
    let q := PublicSquarefreeFirstQuotients.tick s
    (.quotient wire flag d w z pad earlier q.1,q.2)

private theorem ready_prior (live : Lanes) (s : PublicSerialThirdAdmission.State C k)
    (H : (inlet s).isSome = true) : PublicSerialThirdAdmission.tick live s = (s,[]) := by
  cases s with
  | next s =>
    cases s with
    | gcd wire flag d w z pad earlier s =>
      cases s <;> first | rfl | simp [inlet] at H
    | _ => simp [inlet] at H
  | _ => simp [inlet] at H

private theorem on_gcd (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (earlier : PackedHead) (s : PublicSquarefreeGcd.State) (t : ℕ) :
    execute (PublicSerialThirdAdmission.tick (C := C) live) t
      (.next (.gcd wire flag d w z pad earlier s)) =
      let q := execute PublicSquarefreeGcd.tick t s
      (.next (.gcd wire flag d w z pad earlier q.1),q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    simp only [execute.eq_2,PublicSerialThirdAdmission.tick,PublicSerialNextLayer.tick,ih]

private theorem on_quotient (live : Lanes) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (earlier : PackedHead) (s : PublicSquarefreeFirstQuotients.State) (t : ℕ) :
    execute (tick (C := C) live) t (.quotient wire flag d w z pad earlier s) =
      let q := execute PublicSquarefreeFirstQuotients.tick t s
      (.quotient wire flag d w z pad earlier q.1,q.2) := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih => simp only [execute.eq_2,tick,ih]

/-- Finish the literally admitted third Euclid run and divide both restored
masters by its actual normalized nonunit answer. Stop before any shape,
multiplicity, or output action; the caller owns the same old output cursor. -/
theorem from_admitted {p : ℕ} [Fact p.Prime] (live : Lanes)
    (s : PublicSerialThirdAdmission.State C k) (wire : WordHead) (flag : Bool)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (pad : Bool)
    (earlier : PackedHead) {entry : PublicSquarefreeGcd.State} {W G : (ZMod p)[X]}
    (a : InnerAdmission p entry W G) (nonunit : normalize (EuclideanDomain.gcd W G) ≠ 1)
    (out : List Bool) (t : ℕ)
    (H : ChargedSegment (PublicSerialThirdAdmission.tick live) s
      (.next (.gcd wire flag d w z pad earlier
        (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩))) out t) :
    let Y := normalize (EuclideanDomain.gcd W G)
    ∃ (r : PublicSquarefreeFirstQuotients.Result)
      (ys : List (ZMod p)) (retired : List PackedCell) (e inv ev : List Bool),
      ChargedSegment (tick live) (.prior s) (.quotient wire flag d w z pad earlier (.ready r))
        (out++ev)
        (t+(a.receipt.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1)+1+
          ownedCost p a.ws.length a.cs.length (paddedCoefficients ys).length retired.length inv.length) ∧
      Outcome a.ports Y W G r ∧ r.out.work=PublicRemainderSecond.blank ∧ (W /ₘ Y).Monic ∧
      ys≠[] ∧ ofDense (ys++[1])=Y ∧ (∃ last : Terminal p, r.out=saved a.ports ys last) ∧
      e.length=PublicEuclidMonic.mountedWidth p ∧
      retired.length=(ys.length+1)*(PublicSquarefreeFirstQuotients.mountedWidth p+1) ∧
      inv.length=PublicSquarefreeFirstQuotients.mountedWidth p := by
  have noUnit : normalize (EuclideanDomain.gcd a.left a.right)≠1 := a.gcd_eq ▸ nonunit
  obtain ⟨l,i,ys,retired,b,e,inv,ev,ht,retiredWidth,inverseWidth,hy,Y,P⟩ :=
    PublicSquarefreeFirstQuotients.gcd_owned_metered a.ports a.ws a.cs a.receipt a.auth noUnit
  obtain ⟨e₀,he₀,hWidth,_⟩ := a.auth
  have exponentWidth : e.length=PublicEuclidMonic.mountedWidth p := by
    have same := congrArg (fun h : WordHead => h.past.length) (ht.symm.trans he₀)
    change e.reverse.length=e₀.reverse.length at same
    simpa only [List.length_reverse,hWidth] using same
  have gp := Y.trans a.gcd_eq
  have A : ofDense (ys++[1]) ∣ ofDense (a.ws++[1]) := by
    rw [gp,a.w_eq,normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_left _ _
  have B : ofDense (ys++[1]) ∣ ofDense (a.cs++[1]) := by
    rw [gp,a.c_eq,normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_right _ _
  let r₀ := owned a.ports l i a.ws a.cs ys retired b inv
  let k₀ := a.receipt.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1
  let stop : PublicSerialThirdAdmission.State C k := .next (.gcd wire flag d w z pad earlier (.ready r₀))
  obtain ⟨n,hn,N⟩ := P
  have I : ChargedSegment (PublicSerialThirdAdmission.tick live)
      (.next (.gcd wire flag d w z pad earlier
        (.run (.prior a.chain) ⟨bank (a.ws++[1]),bank (a.cs++[1])⟩))) stop ev k₀ :=
      ⟨n,hn,by rw [on_gcd,N]⟩
  obtain ⟨m,hm,M⟩ := H.join I
  obtain ⟨j,hj,J⟩ := PublicHigherCutoffFourth.before_switch
    (fun s => (inlet s).isSome) (PublicSerialThirdAdmission.tick live) (tick live)
    State.prior (ready_prior live) (fun s hs => by cases D : inlet s with
      | none => simp [tick,D]
      | some v => simp [D] at hs) m s stop (out++ev) M
  have front : ChargedSegment (tick live) (.prior s) (.prior stop) (out++ev) (t+k₀) :=
    ⟨j,hj.trans hm,J⟩
  let q₀ := PublicSquarefreeFirstQuotients.start r₀
  have gate : ChargedSegment (tick live) (.prior stop)
      (.quotient wire flag d w z pad earlier q₀) [] 1 := by
    refine ⟨1,by decide,?_⟩
    have pre := PublicSquarefreeFirstQuotients.owned_preflight a.ports l i a.ws a.cs ys retired b inv
    simp [execute,tick,inlet,stop,r₀,pre,q₀]
  obtain ⟨r,T,Hr,hBlank,hMonic,last,hs⟩ :=
    PublicSquarefreeFirstQuotients.both_from_owned_bounded a.ports l i a.ws a.cs ys hy
      e.reverse ht retired b inv B A
  obtain ⟨v,hv,V⟩ := T
  have tail : ChargedSegment (tick (C := C) live) (.quotient wire flag d w z pad earlier q₀)
      (.quotient wire flag d w z pad earlier (.ready r)) []
      (ownedCost p a.ws.length a.cs.length (paddedCoefficients ys).length retired.length inv.length) :=
    ⟨v,hv,by rw [on_quotient,V]⟩
  rw [a.w_eq,a.c_eq,gp] at Hr
  rw [a.w_eq,gp] at hMonic
  exact ⟨r,ys,retired,e,inv,ev,by simpa only [k₀,List.append_nil] using (front.join gate).join tail,
    Hr,hBlank,hMonic,hy,gp,⟨last,hs⟩,exponentWidth,retiredWidth,inverseWidth⟩

end PrimeFieldTapeLedger.ReducedAddTape.PublicSerialThirdQuotients
