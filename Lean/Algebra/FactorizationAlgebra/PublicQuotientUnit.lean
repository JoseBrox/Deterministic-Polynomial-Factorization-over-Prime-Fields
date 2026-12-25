import FactorizationAlgebra.PublicQuotientRaw

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientUnit

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row)
open PublicRemainderSecond (blank)
open ConductorLiveAccumulation (Layout)
open PublicQuotientComplete (Ports bank bankRow)
open PublicQuotientFresh (fresh)
open PublicQuotientRaw (raw normalized normPrefix rawPorts unitStop)
set_option maxHeartbeats 1500000

abbrev S := PublicQuotientLoop.State
abbrev D := PublicSquarefreeDivision.State
abbrev width := PublicQuotientFresh.mountedWidth

private theorem next {S' : Type} {step : S' → S' × List Bool} {s z t : S'}
    {a b : List Bool} (T : step s=(z,a)) (n : Nat) (E : execute step n z=(t,b)) :
    execute step (n+1) s=(t,a++b) := by simp only [execute.eq_2,T,E]

private def firstBlank : PublicQuotientFirst.State → Bool
  | .prior _ ⟨[],[]⟩ => true
  | _ => false

private def residentBlank : PublicQuotientResident.State → Bool
  | .first s => firstBlank s
  | _ => false

/-- Proof observer only: the original reader is still in its
fresh pre-watch mode on the originally blank quotient lane. -/
def waitingBlank : S → Bool
  | .run s => residentBlank s
  | _ => false

private theorem first_not_return (s : PublicQuotientFirst.State) (H : firstBlank s=false) :
    firstBlank (PublicQuotientFirst.tick s).1=false := by
  cases s with
  | prior d q =>
    simp only [PublicQuotientFirst.tick]
    split
    · rfl
    · have E : firstBlank (.prior (PublicSquarefreeDivision.tick d).1 q)=firstBlank (.prior d q) := by
        rcases q with ⟨l,r⟩
        cases l <;> cases r <;> rfl
      exact E.trans H
  | walking => simp only [PublicQuotientFirst.tick]; split <;> rfl
  | recording => simp only [PublicQuotientFirst.tick]; split <;> rfl
  | _ => rfl

private theorem resident_not_return (s : PublicQuotientResident.State) (H : residentBlank s=false) :
    residentBlank (PublicQuotientResident.tick s).1=false := by
  cases s with
  | first d =>
    simp only [PublicQuotientResident.tick]
    split
    · rename_i z E
      cases d <;> simp only [PublicQuotientResident.firstDone,reduceCtorEq,Option.some.injEq] at E
      subst z
      rfl
    · exact first_not_return d H
  | looking => simp only [PublicQuotientResident.tick]; split <;> rfl
  | walking => simp only [PublicQuotientResident.tick]; split <;> rfl
  | recording => simp only [PublicQuotientResident.tick]; split <;> rfl
  | resume d q => cases d <;> rfl
  | _ => rfl

private theorem routed_not_fresh {s : PublicQuotientResident.State} {z : S}
    (H : PublicQuotientLoop.route s=some z) : waitingBlank z=false := by
  unfold PublicQuotientLoop.route at H
  split at H
  all_goals first | cases (Option.some.inj H); rfl | contradiction

private theorem loop_not_return (s : S) (H : waitingBlank s=false) :
    waitingBlank (PublicQuotientLoop.tick s).1=false := by
  cases s with
  | emit => rfl
  | run r =>
    simp only [PublicQuotientLoop.tick]
    split
    · exact routed_not_fresh (by assumption)
    · exact resident_not_return r H

private theorem no_return_run (s : S) (H : waitingBlank s=false) (n : Nat) :
    waitingBlank (execute PublicQuotientLoop.tick n s).1=false := by
  induction n generalizing s with
  | zero => exact H
  | succ n ih => exact ih _ (loop_not_return _ H)

/-- No earlier tick could have opened the watch or used its lane:
the controller cannot return to this original fresh blank mode once
it leaves. This constrains every literal prefix, not just output. -/
theorem blank_through {s : S} {d : D} {n : Nat} {ev : List Bool}
    (H : execute PublicQuotientLoop.tick n s=(fresh d,ev)) :
    ∀ k≤n, waitingBlank (execute PublicQuotientLoop.tick k s).1=true := by
  intro k hk
  let z := (execute PublicQuotientLoop.tick k s).1
  cases E : waitingBlank z with
  | true => rfl
  | false =>
    have W := no_return_run z E (n-k)
    have X : (execute PublicQuotientLoop.tick (n-k) z).1=fresh d := by
      have N : execute PublicQuotientLoop.tick (k+(n-k)) s=(fresh d,ev) := by
        rwa [Nat.add_sub_of_le hk]
      rw [execute_add] at N
      exact congrArg Prod.fst N
    rw [X] at W
    contradiction

private def isSingleton : D → Bool
  | .singleton .. => true
  | _ => false

private def unitBand : D → Bool
  | .prior .. | .copy .. | .clearG .. | .clearX .. | .clearA .. | .guard .. | .singleton .. => true
  | _ => false

private theorem outside_unit (s : D) (H : unitBand s=false) :
    unitBand (PublicSquarefreeDivision.tick s).1=false := by
  cases s <;> first | rfl | simp [unitBand] at H
  rename_i a
  cases a <;> rfl

private theorem outside_run (s : D) (H : unitBand s=false) (n : Nat) :
    unitBand (execute PublicSquarefreeDivision.tick n s).1=false := by
  induction n generalizing s with
  | zero => exact H
  | succ n ih => exact ih _ (outside_unit _ H)

/-- Lift only until the actual singleton arrives. The old division
is absorbing there, but the outer controller has a real alias
switch instead of spending arbitrarily padded terminal ticks. -/
theorem approach_singleton {s : D} {r : Row} {x c : PackedHead} {b : WordHead}
    {w : PublicRemainderSecond.Workspace} {n : Nat} {ev : List Bool}
    (H : execute PublicSquarefreeDivision.tick n s=(.singleton r x c b w,ev)) :
    ∃ k≤n, execute PublicQuotientLoop.tick k (fresh s)=(fresh (.singleton r x c b w),ev) := by
  induction n generalizing s ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩
    exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    cases I : isSingleton s with
    | true =>
      have stable : PublicSquarefreeDivision.tick s=(s,[]) := by
        cases s <;> first | rfl | simp [isSingleton] at I
      have idle : ∀ k, execute PublicSquarefreeDivision.tick k s=(s,[]) := by
        intro k
        induction k with
        | zero => rfl
        | succ k h => exact next stable k h
      rw [idle] at H
      rcases Prod.mk.inj H with ⟨rfl,rfl⟩
      exact ⟨0,Nat.zero_le _,rfl⟩
    | false =>
      have P : unitBand s=true := by
        cases E : unitBand s with
        | true => rfl
        | false =>
          have N := outside_run s E (n+1)
          rw [H] at N
          contradiction
      have A : PublicQuotientLoop.tick (fresh s)=
          (fresh (PublicSquarefreeDivision.tick s).1,(PublicSquarefreeDivision.tick s).2) := by
        cases s <;> first | rfl | simp [unitBand,isSingleton] at P I
      have X : (execute PublicSquarefreeDivision.tick n
          (PublicSquarefreeDivision.tick s).1).1=.singleton r x c b w := congrArg Prod.fst H
      have Y : (PublicSquarefreeDivision.tick s).2++
          (execute PublicSquarefreeDivision.tick n (PublicSquarefreeDivision.tick s).1).2=ev :=
        congrArg Prod.snd H
      obtain ⟨j,J,B⟩ := ih (Prod.ext X rfl)
      rw [← Y]
      exact ⟨j+1,by omega,next A j B⟩

section Field
variable {p : Nat} [Fact p.Prime]

def unitSaved (O : Ports) (l : Layout) (i : Nat) (fs : List (ZMod p)) (b : WordHead) :
    PublicQuotientTerminal.Saved :=
  ⟨bankRow (p := p) O l i,bank [(1 : ZMod p)],bank (fs++[1]),b,blank⟩

def unitInlet (O : Ports) (l : Layout) (i : Nat) (fs : List (ZMod p)) (b : WordHead) : S :=
  let v := unitSaved O l i fs b
  fresh (.singleton v.row v.x v.g v.b v.work)

/-- Preparation and alias guard after the same scalar has already been
written as monic one. The unit writer is not part of this suffix. -/
def normalizedUnitCost (p records retired : ℕ) :=
  PublicSquarefreeDivision.prepCost records retired (width p+1) 0+
    PublicEuclidRotation.shapeCost (width p)+2

def ownedUnitCost (p records retired : ℕ) :=
  PublicEuclidMonic.unitCost p+1+normalizedUnitCost p records retired

/-- Continue from the literal returned monic unit, without replaying the
copy that produced it. The final quotient alias switch is still unpaid. -/
theorem from_normalized_unit_bounded (O : Ports) (l : Layout) (i : Nat) (fs : List (ZMod p))
    (oldG : List PackedCell) (b : WordHead) (a : ZMod p)
    (hout : O.normalized=bank (fs++[1])) :
    let owned : PublicEuclidMonic.Returned :=
      ⟨bankRow (p := p) O l i,⟨[],oldG⟩,bank [a],b,⟨bank [(1 : ZMod p)],⟨[],[]⟩,⟨[],[]⟩⟩⟩
    ChargedSegment PublicQuotientLoop.tick (fresh (PublicSquarefreeDivision.admit owned))
      (unitInlet O l i fs b) []
      (normalizedUnitCost p (paddedCoefficients (fs++[1])).length oldG.length) := by
  intro owned
  let r := bankRow (p := p) O l i
  have K : r.output=⟨[],paddedCoefficients (fs++[1])⟩ := hout
  obtain ⟨k,hk,E⟩ := PublicSquarefreeDivision.unit_actual (p := p) r
    (paddedCoefficients (fs++[1])) oldG (paddedCoefficients [a]) b [] K
  obtain ⟨t,ht,F⟩ := approach_singleton E
  have L := PublicRemainderFinite.paddedSpan ([a] : List (ZMod p))
  simp only [List.length_cons,List.length_nil,Nat.zero_add,one_mul] at L
  change (paddedCoefficients [a]).length = width p+1 at L
  refine ⟨t,?_,F⟩
  rw [normalizedUnitCost,← L]
  exact ht.trans hk

/-- The literal scalar word is copied to monic c on a disjoint
owned lane, then f is parked and the original singleton guard runs.
The final alias switch has not yet been taken. -/
theorem from_owned_unit_bounded (O : Ports) (l : Layout) (i : Nat) (fs : List (ZMod p))
    (oldG : List PackedCell) (b : WordHead) (a : ZMod p)
    (hout : O.normalized=bank (fs++[1])) :
    ChargedSegment PublicQuotientLoop.tick
      (fresh (.prior (PublicEuclidMonic.admit (unitStop O l i oldG b a))))
      (unitInlet O l i fs b) []
      (ownedUnitCost p (paddedCoefficients (fs++[1])).length oldG.length) := by
  let r := bankRow (p := p) O l i
  let owned : PublicEuclidMonic.Returned := ⟨r,⟨[],oldG⟩,bank [a],b,⟨bank [(1 : ZMod p)],⟨[],[]⟩,⟨[],[]⟩⟩⟩
  have A := PublicEuclidMonic.unit_actual r ⟨[],oldG⟩ b a
  obtain ⟨j,hj,J⟩ := PublicSquarefreeDivision.throughMonic _ _ _ _ A
  have B : ChargedSegment PublicQuotientLoop.tick
      (fresh (.prior (PublicEuclidMonic.admit (unitStop O l i oldG b a))))
      (fresh (PublicSquarefreeDivision.admit owned)) [] (PublicEuclidMonic.unitCost p+1) :=
    ⟨j,hj,PublicQuotientFresh.lift_preparation J (by rfl)⟩
  simpa only [ownedUnitCost,List.nil_append] using B.join (from_normalized_unit_bounded O l i fs oldG b a hout)

/-- The literal scalar word is copied to monic c on a disjoint
owned lane, then f is parked and the original singleton guard runs.
The final alias switch has not yet been taken. -/
theorem from_owned_unit (O : Ports) (l : Layout) (i : Nat) (fs : List (ZMod p))
    (oldG : List PackedCell) (b : WordHead) (a : ZMod p)
    (hout : O.normalized=bank (fs++[1])) :
    ∃ t, execute PublicQuotientLoop.tick t (fresh (.prior (PublicEuclidMonic.admit (unitStop O l i oldG b a))))=
      (unitInlet O l i fs b,[]) := by
  obtain ⟨t,_,H⟩ := from_owned_unit_bounded O l i fs oldG b a hout
  exact ⟨t,H⟩

/-- A positive-degree derivative and unit normalized gcd produce
the genuine unit alias on the old normalized f lane. Every preceding
tick is still fresh with q blank; no quotient word is recorded. -/
theorem from_raw (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree)
    (unitGcd : PublicQuotientRaw.wantGcd (normalized pre a)=1) :
    let fs := normPrefix pre a
    let F := ofDense (fs++[1])
    let start := PublicQuotientLoop.fromRaw p (raw pre a)
    let init := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)
    ∃ (e : List Bool) (m : WordHead) (l : Layout) (i : Nat) (b : WordHead) (t : Nat) (ev : List Bool),
      let O := rawPorts pre a e m
      let out := unitSaved O l i fs b
      execute PublicQuotientLoop.tick t start=(unitInlet O l i fs b,ev) ∧
      (∀ k≤t, waitingBlank (execute PublicQuotientLoop.tick k start).1=true) ∧
      execute PublicQuotientLoop.tick (t+1) start=(.emit (.unit out ⟨[],[]⟩),ev) ∧
      out.g=bank [(1 : ZMod p)] ∧ out.row.output=bank (fs++[1]) ∧
      readCoeffsAt (width p) (fs++[1]).length out.row.output.rest=some (fs++[1],[]) ∧
      init.c=ofDense [(1 : ZMod p)] ∧ init.w=F := by
  dsimp only
  let fs := normPrefix pre a
  let F := ofDense (fs++[1])
  obtain ⟨e,m,ev,_,_,proof⟩ := PublicQuotientRaw.raw_physical_stop pre a ha hn deriv
  rw [unitGcd] at proof
  obtain ⟨l,i,oldG,b,c,t,_,stop⟩ := proof.as_unit
  let O := rawPorts pre a e m
  let u := unitStop O l i oldG b c
  let v := PublicEuclidMonic.admit u
  let start := PublicQuotientLoop.fromRaw p (raw pre a)
  have hout : O.normalized=bank (fs++[1]) := congrArg bank (PublicQuotientRaw.normalized_rows pre a ha)
  have eqF : F=normalized pre a := by
    change ofDense (fs++[1])=_
    rw [← PublicQuotientRaw.normalized_rows pre a ha]
    exact PublicHigherDerivativeGuard.normalized_poly pre a
  have g : ofDense ([(1 : ZMod p)])=normalize (EuclideanDomain.gcd F F.derivative) := by
    rw [eqF]
    change ofDense [(1 : ZMod p)]=PublicQuotientRaw.wantGcd (normalized pre a)
    rw [unitGcd]
    ext j
    change ([(1 : ZMod p)])[j]?.getD 0=(1 : (ZMod p)[X]).coeff j
    rw [coeff_one]
    cases j <;> simp
  have init := PublicSquarefreeDivision.initializer_inputs F _ (PublicSquarefreeDivision.monic_dense fs) g
  have lead : ChargedSegment PublicEuclidMonic.tick (PublicEuclidMonic.fromRaw p (raw pre a)) v ev (t+1) :=
    PublicEuclidMonic.throughChain ⟨t,Nat.le_refl _,stop⟩
  obtain ⟨j,_,J⟩ := lead
  have A : execute PublicQuotientLoop.tick j start=(fresh (.prior v),ev) :=
    PublicQuotientRaw.lift_active_monic J rfl
  obtain ⟨k,K⟩ := from_owned_unit O l i fs oldG b c hout
  have P : execute PublicQuotientLoop.tick (j+k) start=(unitInlet O l i fs b,ev) := by
    simp only [execute_add,A,show execute PublicQuotientLoop.tick k (fresh (.prior v))=
      (unitInlet O l i fs b,[]) from K,List.append_nil]
  have switch : execute PublicQuotientLoop.tick 1 (unitInlet O l i fs b)=
      (.emit (.unit (unitSaved O l i fs b) ⟨[],[]⟩),[]) := rfl
  refine ⟨e,m,l,i,b,j+k,ev,P,blank_through P,?_,rfl,hout,?_,init.1,
    init.2.1.trans (PublicSquarefreeDivision.unit_semantics F).1⟩
  · change execute PublicQuotientLoop.tick (j+k+1) start=
      (.emit (.unit (unitSaved O l i fs b) ⟨[],[]⟩),ev)
    rw [execute_add,P]
    simp only [switch,List.append_nil]
  · change readCoeffsAt (rawWidth p+1) (fs++[1]).length O.normalized.rest=_
    rw [hout]
    simpa only [bank,List.append_nil] using readCoeffs_padded (fs++[1]) []

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientUnit
