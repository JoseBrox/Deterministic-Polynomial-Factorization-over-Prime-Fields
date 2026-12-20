import FactorizationAlgebra.RestartCoefficientBank

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Closed uniform replacement for any one query's witness bound. Both the
maximum seek distance and the maximum diagonal length are charged, so the
same estimate applies even when either is small. -/
def uniformRawBudget (m D c : Nat) :=
  rawQueryBudget m D D c + (m+3)*D

theorem rawBudgetUniform (m D k w c : Nat) (hk : k ≤ D) (hw : w ≤ c) :
    rawQueryBudget m D k w ≤ uniformRawBudget m D c := by
  have E : directiveSteps (m+1) w (D+1) k ≤ directiveSteps (m+1) c (D+1) D := by
    unfold directiveSteps
    have H := Nat.mul_le_mul (show 2*w+2 ≤ 2*c+2 by omega) (show k+1 ≤ D+1 by omega)
    omega
  have P := Nat.mul_le_mul_left (m+3) (Nat.sub_le D k)
  have L := Nat.mul_le_mul_left (liveTermCap (m+1)) (show k+1 ≤ D+1 by omega)
  simp only [uniformRawBudget,rawQueryBudget]
  simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add,show m+1+2 = m+3 by omega]
  omega

/-- Receipt upper bound after this particular query (request width w). -/
def requestWipeBudget (m D k w : Nat) :=
  2*(w+2*(m+1)+3*rawQueryBudget m D k w)+28

theorem requestWipeUniform (m D k w c : Nat) (hk : k ≤ D) (hw : w ≤ c) :
    2*(w+2*(m+1)+3*rawQueryBudget m D k w)+28 ≤
    2*(c+2*(m+1)+3*uniformRawBudget m D c)+28 := by
  have B := rawBudgetUniform m D k w c hk hw
  omega

/-- Bound on the *next* wipe receipt after a paid query, excluding source
and sink lengths. The request width cap is c. -/
def uniformWipeBudget (m D c : Nat) :=
  2*(c+2*(m+1)+3*uniformRawBudget m D c)+28

theorem retiredSpaceToUniformReceipt (r : CoefficientRecovery) (b : RetiredCoeffBank)
    (m D k w c : Nat) (hk : k ≤ D) (hw : w ≤ c)
    (live : retiredCells b r.result ≤ w+2*(m+1)+3*rawQueryBudget m D k w) :
    wipeCap (wipeRecoveredBank r b) ≤ uniformWipeBudget m D c := by
  have W := wipeRecoveredUpper r b
  have B := rawBudgetUniform m D k w c hk hw
  unfold uniformWipeBudget
  omega

end PrimeFieldTapeLedger.ReducedAddTape
