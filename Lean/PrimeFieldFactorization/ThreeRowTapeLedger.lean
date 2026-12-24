import PrimeFieldFactorization.TapeStages

/-! Exact dyadic accounting for the manuscript's three rows.  Rows can
interleave in one deterministic run.  This file supplies no factoring-stage
implementation, analytic input, or simulator. -/

namespace PrimeFieldTapeLedger

structure RowCost where
  arithmetic : Nat
  powering : Nat
  setup : Nat

def RowCost.total (w : RowCost) : Nat := w.arithmetic + w.powering + w.setup

inductive CostRow
  | arithmetic
  | powering
  | setup

def RowCost.add (w : RowCost) (row : CostRow) (n : Nat) : RowCost :=
  match row with
  | .arithmetic => ⟨w.arithmetic + n, w.powering, w.setup⟩
  | .powering => ⟨w.arithmetic, w.powering + n, w.setup⟩
  | .setup => ⟨w.arithmetic, w.powering, w.setup + n⟩

theorem RowCost.total_add (w : RowCost) (row : CostRow) (n : Nat) :
    (w.add row n).total = n + w.total := by
  cases row <;> simp only [add, total] <;> omega

/-- Compose two independently classified charges without moving work to a
different row. -/
def RowCost.combine (a b : RowCost) : RowCost :=
  ⟨a.arithmetic + b.arithmetic, a.powering + b.powering, a.setup + b.setup⟩

theorem RowCost.total_combine (a b : RowCost) :
    (a.combine b).total = a.total + b.total := by
  simp only [combine, total]
  ac_rfl

private theorem RowCost.combine_add (a b : RowCost) (row : CostRow) (n : Nat) :
    (a.add row n).combine b = (a.combine b).add row n := by
  cases row <;> simp [combine, add, Nat.add_right_comm]

universe u v w

/-- Use an externally proved natural tariff only AFTER it bounds a concrete
charged trace at the very same state/output boundary. -/
theorem ChargedSegment.raiseBudget {State : Type u} {Symbol : Type v}
    {step : State → State × List Symbol} {s z : State} {out : List Symbol} {lo hi : Nat}
    (segment : ChargedSegment step s z out lo) (h : lo ≤ hi) :
    ChargedSegment step s z out hi := by
  obtain ⟨t, hcost, htrace⟩ := segment
  exact ⟨t, Nat.le_trans hcost h, htrace⟩

inductive RowPlan {State : Type u} {Symbol : Type v}
    (step : State → State × List Symbol) : State → State → List Symbol → RowCost → Prop
  | done (s) : RowPlan step s s [] ⟨0, 0, 0⟩
  | thenDo (row : CostRow) {s m z x y n ledger} :
      ChargedSegment step s m x n →
      RowPlan step m z y ledger →
      RowPlan step s z (x ++ y) (ledger.add row n)

/-- Join charged fragments only at the very same reached state. In
particular, setup receipts can be composed before simulation without
converting them to an arithmetic charge or charging them twice. -/
theorem RowPlan.append {State : Type u} {Symbol : Type v}
    {step : State → State × List Symbol} {s m z : State}
    {x y : List Symbol} {a b : RowCost}
    (left : RowPlan step s m x a) (right : RowPlan step m z y b) :
    RowPlan step s z (x ++ y) (a.combine b) := by
  induction left with
  | done =>
    simpa [RowCost.combine] using right
  | thenDo row piece _ ih =>
    rw [RowCost.combine_add, List.append_assoc]
    exact .thenDo row piece (ih right)

theorem RowPlan.toStagePlan {State : Type u} {Symbol : Type v}
    {step : State → State × List Symbol} {s z : State} {out : List Symbol} {ledger : RowCost}
    (plan : RowPlan step s z out ledger) : StagePlan step s z out ledger.total := by
  induction plan with
  | done s => exact .done s
  | thenDo row piece _ ih =>
    rw [RowCost.total_add]
    exact .thenDo piece ih

/-- Ceiling the exponent has constant cost. No n or L substitution is made
in the algorithm's branch test.  a,b are exponents of dyadic caps for n,L. -/
def dyadicRow (a b degreePower logPower : Nat) : Nat :=
  2 ^ ((degreePower * a + logPower * b + 91) / 92)

/-- Exponent pairs, in the common denominator 92, are
(621,92), (519,184), (276,368). -/
def rowCaps (a b : Nat) : RowCost :=
  ⟨dyadicRow a b 621 92, dyadicRow a b 519 184, dyadicRow a b 276 368⟩

theorem dyadicRow_rounding (a b A D : Nat) :
    (2 ^ a) ^ A * (2 ^ b) ^ D ≤ (dyadicRow a b A D) ^ 92 ∧
    (dyadicRow a b A D) ^ 92 ≤ 2 ^ 91 * ((2 ^ a) ^ A * (2 ^ b) ^ D) := by
  let z := A*a+D*b
  have ha := Nat.div_add_mod (z+91) 92
  have hb : (z+91) % 92 < 92 := Nat.mod_lt _ (by decide)
  have hlo : z ≤ ((z+91)/92)*92 := by omega
  have hhi : ((z+91)/92)*92 ≤ 91+z := by omega
  have hbase : (2 ^ a) ^ A * (2 ^ b) ^ D = 2 ^ z := by
    dsimp [z]
    simp only [← Nat.pow_mul, ← Nat.pow_add]
    rw [Nat.mul_comm A a, Nat.mul_comm D b]
  have hround : (dyadicRow a b A D) ^ 92 = 2 ^ (((z+91)/92)*92) := by
    simp only [dyadicRow, z, Nat.pow_mul]
  rw [hbase, hround, ← Nat.pow_add]
  exact ⟨Nat.pow_le_pow_right (by decide) hlo, Nat.pow_le_pow_right (by decide) hhi⟩

theorem dyadicRow_polyCap (a b A D : Nat) (ha : A ≤ 644) (hb : D ≤ 644) :
    dyadicRow a b A D ≤ (2 ^ (a+b)) ^ 7 := by
  have g : A*a+D*b ≤ 644*(a+b) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right a ha) (Nat.mul_le_mul_right b hb)
  have g' : (A*a+D*b+91)/92 ≤ (a+b)*7 := by omega
  rw [dyadicRow, ← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) g'

def sourceBudget (a b c loss : Nat) : Nat :=
  2 ^ c * 2 ^ loss * (rowCaps a b).total

def Fits (used : RowCost) (a b c loss : Nat) : Prop :=
  used.arithmetic ≤ 2 ^ c * 2 ^ loss * (rowCaps a b).arithmetic ∧
  used.powering ≤ 2 ^ c * 2 ^ loss * (rowCaps a b).powering ∧
  used.setup ≤ 2 ^ c * 2 ^ loss * (rowCaps a b).setup

theorem Fits.total_le {used : RowCost} {a b c loss : Nat}
    (h : Fits used a b c loss) : used.total ≤ sourceBudget a b c loss := by
  unfold sourceBudget RowCost.total
  rw [Nat.mul_add, Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add h.1 h.2.1) h.2.2

theorem sourceBudget_polyCap (a b c loss : Nat) (hloss : loss ≤ a+b) :
    sourceBudget a b c loss + 1 ≤ 2 ^ (c+2) * (2 ^ (a+b)) ^ 8 := by
  let B := 2 ^ (a+b)
  have hb : 0 < B := Nat.pow_pos (by decide)
  have h1 := dyadicRow_polyCap a b 621 92 (by decide) (by decide)
  have h2 := dyadicRow_polyCap a b 519 184 (by decide) (by decide)
  have h3 := dyadicRow_polyCap a b 276 368 (by decide) (by decide)
  have hr : (rowCaps a b).total ≤ 3 * B ^ 7 := by
    change dyadicRow a b 621 92 + dyadicRow a b 519 184 +
      dyadicRow a b 276 368 ≤ 3 * B ^ 7
    dsimp [B]
    omega
  have hl : 2^loss ≤ B := Nat.pow_le_pow_right (by decide) hloss
  have hc : sourceBudget a b c loss ≤ 3 * (2^c * B^8) := by
    calc
      sourceBudget a b c loss ≤ (2^c * B) * (3 * B^7) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hl) hr
      _ = 3 * (2^c * B^8) := by
        rw [show B^8 = B^7 * B from Nat.pow_succ B 7]
        ac_rfl
  change sourceBudget a b c loss + 1 ≤ 2^(c+2)*B^8
  have hpos : 0 < 2^c * B^8 := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hb)
  have ha : 2^(c+2)*B^8 = 4*(2^c*B^8) := by rw [Nat.pow_add]; simp; ac_rfl
  omega

/-- Once all charged source segments and a blank-start simulation really
exist, apply a single outer tape overhead without coalescing the three
published rows into a monomial. -/
theorem RowPlan.simulateThreeRows {State : Type u} {Symbol : Type v} {Encoded : Type w}
    {step : State → State × List Symbol} {start stop : State}
    {halted : State → Prop} {encode : Symbol → Encoded}
    {result : Nat → List Encoded → Prop}
    {used : RowCost} {out : List Symbol} {a b c loss k r : Nat}
    (plan : RowPlan step start stop out used) (finalHalt : halted stop)
    (simulator : BlankSimulationContract step start halted encode result k)
    (charges : Fits used a b c loss) (lossCap : loss ≤ a+b) (hr : 0 < r) :
    ∃ T, result T (out.map encode) ∧
      T^r ≤ ((80*k+2)*(c+11)*r)^r * (sourceBudget a b c loss + 1)^r * 2^(a+b) := by
  have ht : used.total + 1 ≤ sourceBudget a b c loss + 1 :=
    Nat.add_le_add_right charges.total_le 1
  obtain ⟨T, ho, hc⟩ := plan.toStagePlan.simulate finalHalt simulator
    (B := 2^(a+b)) (a := c+2) (d := 8) (r := r)
    (by have hp : 0 < 2^(a+b) := Nat.pow_pos (by decide); omega) hr
    (Nat.le_trans ht (sourceBudget_polyCap a b c loss lossCap))
  refine ⟨T, ho, Nat.le_trans hc ?_⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht r))

/-- A single envelope for the three caps. This bounds their sum while
leaving the actual row charges separate in the simulation. -/
private theorem sourceBudget_exact_envelope (a b c loss : Nat) :
    sourceBudget a b c loss + 1 ≤ 2 ^ (c+loss+2+((621*(a+b)+91)/92)) := by
  let e := (621*(a+b)+91)/92
  have row (A D : Nat) (hA : A ≤ 621) (hD : D ≤ 621) :
      dyadicRow a b A D ≤ 2^e := by
    have H : A*a+D*b ≤ 621*(a+b) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul_right a hA) (Nat.mul_le_mul_right b hD)
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.div_le_div_right (Nat.add_le_add_right H 91)
  have H := Nat.add_le_add (Nat.add_le_add (row 621 92 (by decide) (by decide))
    (row 519 184 (by decide) (by decide))) (row 276 368 (by decide) (by decide))
  let M := 2^c * 2^loss
  have hM : 0 < M := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  have he : 0 < 2^e := Nat.pow_pos (by decide)
  have hpos : 0 < M * 2^e := Nat.mul_pos hM he
  have hcap : sourceBudget a b c loss ≤ 3*(M*2^e) := by
    unfold sourceBudget
    change M * (dyadicRow a b 621 92 + dyadicRow a b 519 184 + dyadicRow a b 276 368) ≤ _
    calc
      _ ≤ M * (2^e+2^e+2^e) := Nat.mul_le_mul_left M H
      _ = 3*(M*2^e) := by
        rw [Nat.mul_add, Nat.mul_add]
        omega
  have hex : 2^(c+loss+2+e) = 4*(M*2^e) := by
    simp only [Nat.pow_add, M]
    change 2^c * 2^loss * 4 * 2^e = _
    ac_rfl
  change _ ≤ 2^(c+loss+2+e)
  rw [hex]
  omega

/-- Clear the denominator four in the headline exponent on the same
verified run. The separate loss and outer simulation terms remain
explicit; the theorem does not supply the run or any row charge. -/
theorem RowPlan.simulateThreeRows_powerFour {State : Type u} {Symbol : Type v} {Encoded : Type w}
    {step : State → State × List Symbol} {start stop : State}
    {halted : State → Prop} {encode : Symbol → Encoded}
    {result : Nat → List Encoded → Prop}
    {used : RowCost} {out : List Symbol} {a b c loss k r : Nat}
    (plan : RowPlan step start stop out used) (finalHalt : halted stop)
    (simulator : BlankSimulationContract step start halted encode result k)
    (charges : Fits used a b c loss) (lossCap : loss ≤ a+b) (hr : 0 < r) :
    let q := a+b
    ∃ T, result T (out.map encode) ∧
      T^(r*4) ≤ ((80*k+2)*(c+11)*r)^(r*4) *
        2^(r*(27*q+4*(c+loss+2)+3)+4*q) := by
  intro q
  obtain ⟨T, ho, hc⟩ := plan.simulateThreeRows finalHalt simulator charges lossCap hr
  let e := (621*q+91)/92
  let K := (80*k+2)*(c+11)*r
  have HB : sourceBudget a b c loss + 1 ≤ 2^(c+loss+2+e) :=
    sourceBudget_exact_envelope a b c loss
  have H : T^r ≤ K^r * (2^(c+loss+2+e))^r * 2^q :=
    Nat.le_trans hc (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left HB r)))
  have he : 4*e ≤ 27*q+3 := by
    dsimp [e]
    omega
  have hExp : (c+loss+2+e)*r*4+q*4 ≤ r*(27*q+4*(c+loss+2)+3)+4*q := by
    have p : 4*(c+loss+2+e) ≤ 27*q+4*(c+loss+2)+3 := by
      rw [Nat.mul_add]
      omega
    calc
      _ = r*(4*(c+loss+2+e))+4*q := by ac_rfl
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left r p) _
  refine ⟨T, ho, ?_⟩
  calc
    T^(r*4) = (T^r)^4 := Nat.pow_mul _ _ _
    _ ≤ (K^r*(2^(c+loss+2+e))^r*2^q)^4 := Nat.pow_le_pow_left H 4
    _ = K^(r*4) * (2^((c+loss+2+e)*r*4) * 2^(q*4)) := by
      simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
    _ ≤ _ := by
      rw [← Nat.pow_add]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hExp)

/-- Exact rational-loss comparison: integer exponent test, no appeal to a
real-log asymptotic theorem.  q is the base-2 exponent of the dyadic input cap. -/
theorem rationalLossGate (q loss r numerator denominator : Nat)
    (lossFit : denominator * (r*loss + q) ≤ numerator*r*q) :
    ((2 ^ loss) ^ r * 2 ^ q) ^ denominator ≤ (2 ^ q) ^ (numerator*r) := by
  simp only [← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide : 0 < (2 : Nat))
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using lossFit

/-- Apply the exact loss guard to an already authenticated three-row run.
Only an integer comparison of exponents is used. The result is a
conditional budget for this run, not the construction of its driver. -/
theorem RowPlan.simulateThreeRows_epsilon_guard {State : Type u} {Symbol : Type v} {Encoded : Type w}
    {step : State → State × List Symbol} {start stop : State}
    {halted : State → Prop} {encode : Symbol → Encoded}
    {result : Nat → List Encoded → Prop}
    {used : RowCost} {out : List Symbol} {a b c loss k r numerator denominator : Nat}
    (plan : RowPlan step start stop out used) (finalHalt : halted stop)
    (simulator : BlankSimulationContract step start halted encode result k)
    (charges : Fits used a b c loss) (lossCap : loss ≤ a+b) (hr : 0 < r)
    (_hd : 0 < denominator)
    (lossFit : denominator * (r*loss + (a+b)) ≤ numerator*r*(a+b)) :
    let q := a+b
    let C := (80*k+2)*(c+11)*r * 2^(c+3)
    ∃ T, result T (out.map encode) ∧
      T^(r*4*denominator) ≤ C^(r*4*denominator) * (2^q)^(r*(27*denominator+4*numerator)) := by
  intro q C
  obtain ⟨T, ho, hc⟩ := plan.simulateThreeRows_powerFour finalHalt simulator charges lossCap hr
  let K := (80*k+2)*(c+11)*r
  let E := r*(27*q+4*(c+loss+2)+3)+4*q
  have hc' : T^(r*4) ≤ K^(r*4) * 2^E := hc
  have hE : E ≤ (c+3)*(r*4) + (27*q)*r + 4*(r*loss+q) := by
    have H : 27*q+4*(c+loss+2)+3 ≤ (c+3)*4+27*q+4*loss := by omega
    calc
      E ≤ r*((c+3)*4+27*q+4*loss)+4*q :=
        Nat.add_le_add_right (Nat.mul_le_mul_left r H) _
      _ = _ := by
        simp only [Nat.mul_add, Nat.add_mul]
        ac_rfl
  have ht : T^(r*4) ≤ C^(r*4) * (2^(27*q*r)*((2^loss)^r*2^q)^4) := by
    calc
      _ ≤ K^(r*4)*2^((c+3)*(r*4)+(27*q)*r+4*(r*loss+q)) :=
        Nat.le_trans hc' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hE))
      _ = _ := by
        simp only [C, K, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_assoc]
        congr 1
        simp only [Nat.mul_add, Nat.add_mul]
        ac_rfl
  have hg := rationalLossGate q loss r numerator denominator lossFit
  refine ⟨T, ho, ?_⟩
  calc
    T^(r*4*denominator) ≤ (C^(r*4)*(2^(27*q*r)*((2^loss)^r*2^q)^4))^denominator := by
      rw [Nat.pow_mul T (r*4) denominator]
      exact Nat.pow_le_pow_left ht denominator
    _ = C^(r*4*denominator) * (2^(27*q*r*denominator) * ((((2^loss)^r*2^q)^denominator)^4)) := by
      simp only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
      rw [Nat.mul_comm 4 denominator]
    _ ≤ C^(r*4*denominator) * (2^(27*q*r*denominator) * (((2^q)^(numerator*r))^4)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hg 4))
    _ = _ := by
      simp only [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      simp only [Nat.mul_add]
      ac_rfl

/-- Fix the simulation exponent before reading the size of the input.
Half the rational slack pays the certified source loss; the other
half pays the outer simulation. No per-input choice of exponent or
separate loss-cap proof is needed. -/
theorem RowPlan.simulateThreeRows_epsilon_uniform {State : Type u} {Symbol : Type v} {Encoded : Type w}
    {step : State → State × List Symbol} {start stop : State}
    {halted : State → Prop} {encode : Symbol → Encoded}
    {result : Nat → List Encoded → Prop}
    {used : RowCost} {out : List Symbol} {a b c loss k numerator denominator : Nat}
    (plan : RowPlan step start stop out used) (finalHalt : halted stop)
    (simulator : BlankSimulationContract step start halted encode result k)
    (charges : Fits used a b c loss)
    (hn : 0 < numerator) (hn_d : numerator ≤ denominator)
    (halfLoss : 2*denominator*loss ≤ numerator*(a+b)) :
    let q := a+b
    let r := 2*denominator
    let C := (80*k+2)*(c+11)*r * 2^(c+3)
    ∃ T, result T (out.map encode) ∧
      T^(r*4*denominator) ≤ C^(r*4*denominator) * (2^q)^(r*(27*denominator+4*numerator)) := by
  intro q r C
  have hd : 0 < denominator := Nat.lt_of_lt_of_le hn hn_d
  have hr : 0 < r := Nat.mul_pos (by decide) hd
  have hLossCap : loss ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hd
    calc
      denominator*loss ≤ 2*denominator*loss :=
        Nat.mul_le_mul_right loss (Nat.le_mul_of_pos_left denominator (by decide))
      _ ≤ numerator*q := halfLoss
      _ ≤ denominator*q := Nat.mul_le_mul_right q hn_d
  have hAllowance : ∀ t : Nat, r*t ≤ numerator*r*t := fun t =>
    Nat.mul_le_mul_right t (Nat.le_mul_of_pos_left r hn)
  have hSource : 2*denominator*(r*loss) ≤ numerator*r*q := by
    have H := Nat.mul_le_mul_right r halfLoss
    simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using H
  have hBoth : 2*(denominator*(r*loss+q)) ≤ 2*(numerator*r*q) := by
    calc
      _ = 2*denominator*(r*loss) + r*q := by
        dsimp only [r]
        simp only [Nat.mul_add]
        ac_rfl
      _ ≤ numerator*r*q + numerator*r*q := Nat.add_le_add hSource (hAllowance q)
      _ = _ := by omega
  exact plan.simulateThreeRows_epsilon_guard finalHalt simulator charges hLossCap hr hd
    (Nat.le_of_mul_le_mul_left hBoth (by decide))

private def countingStep (s : Nat) : Nat × List Nat := (s + 1, [s])

private theorem countingSegment (s : Nat) : ChargedSegment countingStep s (s+1) [s] 1 :=
  ⟨1, by decide, rfl⟩

example : RowPlan countingStep 2 6 [2,3,4,5] ⟨2,1,1⟩ :=
  .thenDo .arithmetic (countingSegment 2)
    (.thenDo .setup (countingSegment 3)
      (.thenDo .powering (countingSegment 4)
        (.thenDo .arithmetic (countingSegment 5) (.done 6))))

example : (rowCaps 1 1).total = 640 := by decide
example : (rowCaps 2 0).arithmetic = 16384 := by decide

end PrimeFieldTapeLedger
