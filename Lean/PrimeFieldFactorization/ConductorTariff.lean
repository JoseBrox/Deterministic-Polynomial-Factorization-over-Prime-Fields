import PrimeFieldFactorization.ConductorScan

namespace PrimeFieldFactorization.ConductorScan

/-- Separate prices for the gate, primality, split test, and symbol.
Gate includes all exclude, remainder and lookup work. Symbol includes preparing
its exponent and accessing represented, prebatched input. -/
structure Tariff where
  gate : Nat → Nat
  prime : Nat → Nat
  split : Nat → Nat
  symbol : Nat → Nat → Nat

def charge (d : Data) (pb sb : Nat → Bool) (t : Tariff) (ell : Nat) : Nat :=
  t.gate ell + if arithmeticGate d ell then
    t.prime ell + if pb ell then
      t.split ell + if sb ell then t.symbol ell ((ell - 1) / d.r) else 0
    else 0
  else 0

def scanBill (f : Nat → Bool) (debit : Nat → Nat) (step : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => step + debit x + if f x then 0 else scanBill f debit step xs

theorem charge_le (d : Data) (pb sb : Nat → Bool) (t : Tariff) (ell g p s o : Nat)
    (hg : t.gate ell ≤ g)
    (hp : arithmeticGate d ell → t.prime ell ≤ p)
    (hs : arithmeticGate d ell → pb ell = true → t.split ell ≤ s)
    (ho : arithmeticGate d ell → pb ell = true → sb ell = true →
      t.symbol ell ((ell - 1) / d.r) ≤ o) :
    charge d pb sb t ell ≤ g + p + s + o := by
  by_cases h : arithmeticGate d ell
  · cases hpb : pb ell with
    | false =>
        have hp' := hp h
        simp [charge, h, hpb]
        omega
    | true =>
        have hp' := hp h
        have hs' := hs h hpb
        cases hsb : sb ell with
        | false =>
            simp [charge, h, hpb, hsb]
            omega
        | true =>
            have ho' := ho h hpb hsb
            simp [charge, h, hpb, hsb]
            omega
  · simp [charge, h]
    omega

theorem scanBill_le_count_mul (f : Nat → Bool) (debit : Nat → Nat)
    (step cap : Nat) (xs : List Nat) (h : ∀ x ∈ xs, debit x ≤ cap) :
    scanBill f debit step xs ≤ (WitnessScan.scan f xs).2 * (step + cap) := by
  induction xs with
  | nil => simp [scanBill, WitnessScan.scan]
  | cons x xs ih =>
      have hx := h x (by simp)
      have hr := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      cases hf : f x with
      | false =>
        simp [scanBill, WitnessScan.scan, hf, Nat.add_mul]
        omega
      | true =>
        simp [scanBill, WitnessScan.scan, hf]
        omega

/-- The measured/reference cost of this one call is bounded if each charged
operation obeys the corresponding represented bit tariff. Neither those
tariffs nor the analytic witness hypothesis are established here. -/
theorem one_pass_paid (d : Data) (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (prime split : Nat → Prop) (sym : Nat → Nat → Prop)
    (hp : ∀ ell, arithmeticGate d ell → (pb ell = true ↔ prime ell))
    (hs : ∀ ell, arithmeticGate d ell → prime ell → (sb ell = true ↔ split ell))
    (ho : ∀ ell, arithmeticGate d ell → prime ell → split ell →
      (ob ell ((ell - 1) / d.r) = true ↔ sym ell ((ell - 1) / d.r)))
    (bound : Nat)
    (A1 : ∃ ell, 2 ≤ ell ∧ ell ≤ bound ∧ eligible d prime split sym ell)
    (t : Tariff) (prep step finish g p s o : Nat)
    (bg : ∀ ell, 2 ≤ ell → ell ≤ bound → t.gate ell ≤ g)
    (bp : ∀ ell, 2 ≤ ell → ell ≤ bound → arithmeticGate d ell → t.prime ell ≤ p)
    (bs : ∀ ell, 2 ≤ ell → ell ≤ bound → arithmeticGate d ell →
      pb ell = true → t.split ell ≤ s)
    (bo : ∀ ell, 2 ≤ ell → ell ≤ bound → arithmeticGate d ell →
      pb ell = true → sb ell = true → t.symbol ell ((ell - 1) / d.r) ≤ o) :
    ∃ ell, (WitnessScan.scan (test d pb sb ob) (candidates bound)).1 = some ell ∧
      2 ≤ ell ∧ ell ≤ bound ∧ eligible d prime split sym ell ∧
      prep + scanBill (test d pb sb ob) (charge d pb sb t) step (candidates bound)
        + finish ≤ prep + (ell - 1) * (step + (g + p + s + o)) + finish := by
  obtain ⟨⟨ell, hit, lo, hi, he⟩, _⟩ :=
    one_pass d pb sb ob prime split sym hp hs ho bound A1
  refine ⟨ell, hit, lo, hi, he, ?_⟩
  have hc : ∀ x ∈ candidates bound, charge d pb sb t x ≤ g + p + s + o := by
    intro x hx
    obtain ⟨xl, xh⟩ := (mem_candidates bound x).mp hx
    exact charge_le d pb sb t x g p s o (bg x xl xh) (bp x xl xh)
      (bs x xl xh) (bo x xl xh)
  have hec := scanBill_le_count_mul (test d pb sb ob) (charge d pb sb t)
    step (g + p + s + o) (candidates bound) hc
  rw [hit_count _ _ _ hit] at hec
  omega

/-- One operational pass, not an execution of both `test` and `charge`.
The tariff is an instrumentation value, not arithmetic charged to the algorithm. -/
def meteredTest (d : Data) (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (t : Tariff) (ell : Nat) : Bool × Nat :=
  let g := t.gate ell
  if arithmeticGate d ell then
    let gp := g + t.prime ell
    if pb ell then
      let gps := gp + t.split ell
      if sb ell then
        let e := (ell - 1) / d.r
        (ob ell e, gps + t.symbol ell e)
      else (false, gps)
    else (false, gp)
  else (false, g)

theorem meteredTest_eq (d : Data) (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (t : Tariff) (ell : Nat) :
    meteredTest d pb sb ob t ell = (test d pb sb ob ell, charge d pb sb t ell) := by
  by_cases hg : arithmeticGate d ell <;>
    cases hp : pb ell <;> cases hs : sb ell <;>
    simp [meteredTest, test, charge, hg, hp, hs, Nat.add_assoc]

/-- Result, number of probes, and reference bill from a single left-to-right pass. -/
def meteredScan (f : Nat → Bool × Nat) (step : Nat) :
    List Nat → (Option Nat × Nat) × Nat
  | [] => ((none, 0), 0)
  | x :: xs =>
    let q := f x
    if q.1 then ((some x, 1), step + q.2)
    else
      let out := meteredScan f step xs
      ((out.1.1, out.1.2 + 1), step + q.2 + out.2)

theorem meteredScan_eq (f : Nat → Bool) (debit : Nat → Nat) (step : Nat) (xs : List Nat) :
    meteredScan (fun x => (f x, debit x)) step xs =
      (WitnessScan.scan f xs, scanBill f debit step xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases h : f x <;> simp [meteredScan, WitnessScan.scan, scanBill, h, ih]

theorem meteredConductor_eq (d : Data) (pb sb : Nat → Bool) (ob : Nat → Nat → Bool)
    (t : Tariff) (step bound : Nat) :
    meteredScan (meteredTest d pb sb ob t) step (candidates bound) =
      (WitnessScan.scan (test d pb sb ob) (candidates bound),
        scanBill (test d pb sb ob) (charge d pb sb t) step (candidates bound)) := by
  rw [show meteredTest d pb sb ob t =
      (fun ell => (test d pb sb ob ell, charge d pb sb t ell)) from
    funext (meteredTest_eq d pb sb ob t)]
  exact meteredScan_eq _ _ _ _

private def demoTariff : Tariff := ⟨fun _ => 2, fun _ => 3, fun _ => 5, fun _ _ => 11⟩
private def demoPb : Nat → Bool := fun n => decide (n = 7 ∨ n = 13 ∨ n = 19)
private def demoSb : Nat → Bool := fun _ => true
private def demoOb : Nat → Nat → Bool := fun _ e => decide (e = 2)
example : meteredScan (meteredTest toy demoPb demoSb demoOb demoTariff) 1
    (candidates 7) = ((some 7, 6), 37) := by decide
example : meteredScan (meteredTest toy demoPb demoSb demoOb demoTariff) 1
    (candidates 6) = ((none, 5), 15) := by decide
example : meteredScan (meteredTest toy demoPb demoSb demoOb demoTariff) 1
    (candidates 0) = ((none, 0), 0) := by decide

end PrimeFieldFactorization.ConductorScan
