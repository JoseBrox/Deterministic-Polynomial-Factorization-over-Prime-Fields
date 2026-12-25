import FactorizationAlgebra.PublicHigherDerivativeStrideJoin
import FactorizationAlgebra.PublicHigherDerivativeRows

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeStreamJoin

open PublicHigherNormalizeRows (Row Fixed packets fixedRaw)
open PublicHigherDerivativeRoute (Origin originRow origin_reads)
open PublicHigherDerivativeGuard (normalizedCoeffs)
open PublicHigherCutoffFourth (before_switch)
open ConductorLiveAccumulation (Layout)

inductive State (C k : ℕ) where
  | prior (s : PublicHigherDerivativeStrideJoin.State C k)
  | rows (flag : Bool) (s : PublicHigherDerivativeRows.State)
      (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))

private def finished (s : PublicHigherStride.State) : Bool :=
  (PublicHigherDerivativeRows.readyPrior s).isSome

def tick {C k : ℕ} : State C k → State C k × List Bool
  | .prior s =>
      match s with
      | .stride flag a d w z =>
          if finished a then
            let v := PublicHigherDerivativeRows.tick (.prior a)
            (.rows flag v.1 d w z,v.2)
          else
            let v := PublicHigherDerivativeStrideJoin.tick s
            (.prior v.1,v.2)
      | _ =>
          let v := PublicHigherDerivativeStrideJoin.tick s
          (.prior v.1,v.2)
  | .rows flag a d w z =>
      let v := PublicHigherDerivativeRows.tick a
      (.rows flag v.1 d w z,v.2)

private def ready {C k : ℕ} : PublicHigherDerivativeStrideJoin.State C k → Bool
  | .stride _ a _ _ _ => finished a
  | _ => false

private theorem ready_idle {C k : ℕ} (s : PublicHigherDerivativeStrideJoin.State C k)
    (H : ready s = true) : PublicHigherDerivativeStrideJoin.tick s = (s,[]) := by
  cases s with
  | prior s => simp [ready] at H
  | stride flag a d w z =>
      cases a <;> first | rfl | simp [ready,finished,PublicHigherDerivativeRows.readyPrior] at H

private theorem ready_go {C k : ℕ} (s : PublicHigherDerivativeStrideJoin.State C k)
    (H : ready s = false) :
    tick (.prior s) = (.prior (PublicHigherDerivativeStrideJoin.tick s).1,
      (PublicHigherDerivativeStrideJoin.tick s).2) := by
  cases s with
  | prior s => rfl
  | stride flag a d w z =>
      change finished a = false at H
      simp only [tick,H,Bool.false_eq_true,ite_false]

private theorem rows_lift {C k : ℕ} (flag : Bool) (a : PublicHigherDerivativeRows.State)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6)) (n : ℕ) :
    execute (tick (C := C)) n (.rows flag a d w z) =
      let v := execute PublicHigherDerivativeRows.tick n a
      (.rows flag v.1 d w z,v.2) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

private theorem join_rows {C k : ℕ} (start : PublicHigherDerivativeStrideJoin.State C k)
    (flag : Bool) (a : PublicHigherStride.State) (b : PublicHigherDerivativeRows.State)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (events : List Bool) (t u : ℕ) (R : finished a = true)
    (H : ChargedSegment PublicHigherDerivativeStrideJoin.tick start (.stride flag a d w z) events t)
    (J : ChargedSegment PublicHigherDerivativeRows.tick (.prior a) b [] u)
    (NB : b ≠ .prior a) :
    ChargedSegment tick (.prior start) (.rows flag b d w z) events (t+u) := by
  obtain ⟨i,hi,hI⟩ := H
  obtain ⟨j,hj,hJ⟩ := before_switch ready PublicHigherDerivativeStrideJoin.tick tick State.prior
    ready_idle ready_go _ _ _ _ hI
  have P : ChargedSegment tick (.prior start) (.prior (.stride flag a d w z)) events t :=
    ⟨j,by omega,hJ⟩
  obtain ⟨v,hv,hV⟩ := J
  cases v with
  | zero =>
      have B : PublicHigherDerivativeRows.State.prior a = b := congrArg Prod.fst hV
      exact (NB B.symm).elim
  | succ v =>
      have F : ChargedSegment (tick (C := C)) (.prior (.stride flag a d w z))
          (.rows flag b d w z) [] u :=
        ⟨v+1,hv,by
          have K := congrArg (fun q : PublicHigherDerivativeRows.State × List Bool =>
            (State.rows (C := C) flag q.1 d w z,q.2)) hV
          simpa only [execute.eq_2,tick,R,ite_true,rows_lift] using K⟩
      simpa only [List.append_nil] using P.join F

/-- A pure-power result forwards the existing packet, with no derivative
stream or additional read of the normalized input. -/
theorem from_pure {C k : ℕ} (start : PublicHigherDerivativeStrideJoin.State C k)
    (flag : Bool) (r : Row) (out : PackedHead)
    (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (events : List Bool) (t : ℕ)
    (H : ChargedSegment PublicHigherDerivativeStrideJoin.tick start
      (.stride flag (.done r out) d w z) events t) :
    ChargedSegment tick (.prior start) (.rows flag (.pure r out) d w z) events (t+1) := by
  have P : ChargedSegment PublicHigherStride.tick (.done r out) (.done r out) [] 0 :=
    ⟨0,by decide,rfl⟩
  exact join_rows start flag _ _ d w z events t 1 rfl H
    (PublicHigherDerivativeRows.preserve_pure _ r out [] 0 P) (by intro E; cases E)

section Raw

variable {p : ℕ} [Fact p.Prime]

/-- Start the fixed-span derivative writer on the original classified regular row.
The arithmetic classification and cutoff board are forwarded unchanged. -/
theorem from_regular {C k : ℕ} (start : PublicHigherDerivativeStrideJoin.State C k)
    (pre : List (ZMod p)) (lead : ZMod p) (e : List Bool) (r : Row)
    (flag : Bool) (d w : UnaryIndexTape.State) (z : WiredSchoolbookState k (Fin 6))
    (events : List Bool) (t : ℕ) (O : Origin pre lead e r)
    (H : ChargedSegment PublicHigherDerivativeStrideJoin.tick start
      (.stride flag (.regular r ⟨[],[]⟩) d w z) events t) :
    let n := PublicNonmonicPowerIngress.mountedWidth p
    let cs := (normalizedCoeffs pre lead).map ZMod.val
    let word := packets n (PublicHigherDerivativeRows.products p 1 cs.tail)
    ∃ (l : Layout) (v : ℕ),
      ChargedSegment tick (.prior start)
        (.rows flag (.regular {r with frame := l.frame n p v []} ⟨[],word⟩) d w z) events
        (t+PublicHigherDerivativeRows.stageBudget n r.output.rest.length pre.length word.length) := by
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let cs := (normalizedCoeffs pre lead).map ZMod.val
  obtain ⟨_,P,_⟩ := origin_reads pre lead e r O
  obtain ⟨l,last,master,Eq,_,_,_⟩ := O
  have hlen : cs.length = pre.length+1 := by simp [cs,normalizedCoeffs]
  obtain ⟨a,xs,E⟩ : ∃ a xs, cs=a::xs := by cases D : cs <;> first | exact ⟨_,_,rfl⟩ | simp [D] at hlen
  have hx : ∀ c ∈ xs, c<p := by
    intro c hc
    have hc' : c ∈ cs := by rw [E]; exact List.mem_cons_of_mem _ hc
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hc'
    exact ZMod.val_lt c
  change r.output = ⟨[],packets n cs⟩ at P
  rw [E] at P
  let f := fixedRaw pre lead e
  have R : r = ⟨l.frame n p last [],master,r.input,⟨[],packets n (a::xs)⟩,f⟩ := by
    have P' := P
    rw [Eq] at P' ⊢
    change (⟨[],PublicHigherNormalizeRows.packetResult pre lead⟩ : PackedHead) = _ at P'
    simp only [originRow,n,f]
    rw [P']
  have fexp : f.spentExponent=⟨e.reverse,[]⟩ := rfl
  let a₀ : PublicHigherStride.State := .regular r ⟨[],[]⟩
  have P₀ : ChargedSegment PublicHigherStride.tick a₀ (.regular r ⟨[],[]⟩) [] 0 :=
    ⟨0,by decide,rfl⟩
  rw [R] at P₀
  obtain ⟨l',v,J⟩ := PublicHigherDerivativeRows.mounted_regular a₀ l n p last a master f r.input
    e.reverse xs [] 0 (Fact.out : p.Prime).one_lt
    (PublicNonmonicPowerIngress.mountedWidth_fits p) hx fexp P₀
  have R' : ({r with frame := l'.frame n p v []} : Row) =
      ⟨l'.frame n p v [],master,r.input,⟨[],packets n (a::xs)⟩,f⟩ := by
    exact congrArg (fun a : Row => {a with frame := l'.frame n p v []}) R
  have len : xs.length=pre.length := by rw [E,List.length_cons] at hlen; omega
  have tail : cs.tail = xs := by rw [E]; rfl
  have outLen : r.output.rest.length = (packets n (a::xs)).length := by rw [P]
  rw [← R',len,← outLen] at J
  refine ⟨l',v,?_⟩
  rw [show (normalizedCoeffs pre lead |>.map ZMod.val).tail = xs from tail]
  exact join_rows start flag _ _ d w z events t _ rfl H (by simpa only [Nat.zero_add] using J) (by intro E; cases E)

end Raw
end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherDerivativeStreamJoin
