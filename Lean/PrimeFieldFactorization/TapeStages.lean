import PrimeFieldFactorization.TapeOverhead

namespace PrimeFieldTapeLedger

universe u v w

/-- A trace of one deterministic transition system with ordered emissions. -/
def execute {State : Type u} {Symbol : Type v}
    (step : State → State × List Symbol) : Nat → State → State × List Symbol
  | 0, s => (s, [])
  | n + 1, s =>
      let a := step s
      let b := execute step n a.1
      (b.1, a.2 ++ b.2)

theorem execute_add {State : Type u} {Symbol : Type v}
    (step : State → State × List Symbol) (m n : Nat) (s : State) :
    execute step (m + n) s =
      (let a := execute step m s
       let b := execute step n a.1
       (b.1, a.2 ++ b.2)) := by
  induction m generalizing s with
  | zero => simp [execute]
  | succ m ih => simp [Nat.succ_add, execute, ih, List.append_assoc]

def ChargedSegment {State : Type u} {Symbol : Type v}
    (step : State → State × List Symbol) (start stop : State)
    (out : List Symbol) (budget : Nat) : Prop :=
  ∃ t ≤ budget, execute step t start = (stop, out)

/-- Only genuinely matching boundary states compose; no conversion or setup is free. -/
theorem ChargedSegment.join {State : Type u} {Symbol : Type v}
    {step : State → State × List Symbol} {s m z : State}
    {x y : List Symbol} {A B : Nat}
    (left : ChargedSegment step s m x A) (right : ChargedSegment step m z y B) :
    ChargedSegment step s z (x ++ y) (A + B) := by
  obtain ⟨l, hl, hleft⟩ := left
  obtain ⟨r, hr, hright⟩ := right
  refine ⟨l + r, Nat.add_le_add hl hr, ?_⟩
  simp [execute_add, hleft, hright]

inductive StagePlan {State : Type u} {Symbol : Type v}
    (step : State → State × List Symbol) :
    State → State → List Symbol → Nat → Prop
  | done (s) : StagePlan step s s [] 0
  | thenDo {s m z x y A B} :
      ChargedSegment step s m x A →
      StagePlan step m z y B →
      StagePlan step s z (x ++ y) (A + B)

theorem StagePlan.toSegment {State : Type u} {Symbol : Type v}
    {step : State → State × List Symbol} {s z : State} {out : List Symbol} {budget : Nat}
    (plan : StagePlan step s z out budget) : ChargedSegment step s z out budget := by
  induction plan with
  | done s => exact ⟨0, by decide, rfl⟩
  | thenDo seg _ ih => exact seg.join ih

/-- Separate semantic contract for the compiled *same* machine from blank startup.
The output re-encoding is part of the simulator's conclusion, not discarded. -/
def BlankSimulationContract {State : Type u} {Symbol : Type v} {Encoded : Type w}
    (step : State → State × List Symbol) (start : State) (halted : State → Prop)
    (encode : Symbol → Encoded) (simResult : Nat → List Encoded → Prop)
    (k : Nat) : Prop :=
  ∀ t, halted (execute step t start).1 →
    ∃ T ≤ HSEnvelope k t, simResult T ((execute step t start).2.map encode)

theorem StagePlan.simulate {State : Type u} {Symbol : Type v} {Encoded : Type w}
    {step : State → State × List Symbol} {start stop : State}
    {halted : State → Prop} {encode : Symbol → Encoded}
    {simResult : Nat → List Encoded → Prop}
    {k budget B a d r : Nat} {out : List Symbol}
    (plan : StagePlan step start stop out budget)
    (finalHalt : halted stop)
    (simulator : BlankSimulationContract step start halted encode simResult k)
    (hB : B ≠ 0) (hr : 0 < r) (cap : budget + 1 ≤ 2 ^ a * B ^ d) :
    ∃ T, simResult T (out.map encode) ∧
      T ^ r ≤ ((80 * k + 2) * (a + d + 1) * r) ^ r * (budget + 1) ^ r * B := by
  obtain ⟨t, hcost, hexec⟩ := plan.toSegment
  have hh : halted (execute step t start).1 := by rw [hexec]; exact finalHalt
  obtain ⟨T, hT, hs⟩ := simulator t hh
  have ht : t + 1 ≤ budget + 1 := Nat.add_le_add_right hcost 1
  refine ⟨T, ?_, ?_⟩
  · simpa only [hexec] using hs
  · refine Nat.le_trans (polynomialInputComposition k t T B a d r hB hr (Nat.le_trans ht cap) hT) ?_
    exact Nat.mul_le_mul_right B
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht r))

example : execute (fun s : Nat => (s + 1, [s])) 3 2 = (5, [2,3,4]) := by decide

end PrimeFieldTapeLedger

