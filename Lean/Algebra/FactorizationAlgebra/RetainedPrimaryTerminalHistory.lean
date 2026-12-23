module

public import FactorizationAlgebra.RetainedPrimaryTerminal
public import FactorizationAlgebra.RetainedPrimaryPlateauHistory

/-! The terminal depth need not change. At the literal plateau the
same old signed history supplies the aggregate input to terminal
descent on the already-issued owner dividends. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryTerminalHistory
noncomputable section

open PrimaryReachedOwner (Tower Old Next)
open PrimaryReachedDrive (Issued Returned windowCap)

/-- In the manuscript schedule the final transition from n*v to
n*v+1 is a plateau exactly when the positive order e is less than n.
The full-order case e=n cannot use equal-depth transport. -/
theorem depth_at_terminal_iff {e n v : ℕ} (he : 0 < e) (hen : e ≤ n)
    (hv : 0 < v) :
    LevelPairWindow.depth (n*v+1) e n = LevelPairWindow.depth (n*v) e n ↔ e < n := by
  have hn : 0 < n := he.trans_le hen
  have hprev : n*(v-1)+n = n*v := by
    rw [← Nat.mul_succ]
    exact congrArg (n * ·) (show (v-1).succ = v by omega)
  have hNextUpper : LevelPairWindow.depth (n*v+1) e n ≤ v :=
    (LevelPairWindow.depth_le_iff hn).mpr (by omega)
  have hNextLower : ¬ LevelPairWindow.depth (n*v+1) e n ≤ v-1 := by
    rw [LevelPairWindow.depth_le_iff hn]
    omega
  by_cases h : e < n
  · have hOldUpper : LevelPairWindow.depth (n*v) e n ≤ v :=
      (LevelPairWindow.depth_le_iff hn).mpr (by omega)
    have hOldLower : ¬ LevelPairWindow.depth (n*v) e n ≤ v-1 := by
      rw [LevelPairWindow.depth_le_iff hn]
      omega
    exact iff_of_true (by omega) h
  · have hOldUpper : LevelPairWindow.depth (n*v) e n ≤ v-1 :=
      (LevelPairWindow.depth_le_iff hn).mpr (by omega)
    exact iff_of_false (by omega) h

section Live

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "A" => Old T
local notation "B" => Next T
local notation "Q" => (n+1)
local instance terminalHistoryOldDecEq : DecidableEq A := Classical.decEq _
local instance terminalHistoryNextDecEq : DecidableEq B := Classical.decEq _
variable {P : (Old T)[X]} {F : (Next T)[X]} {d s m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial P (n+1)))]
variable [FiniteDimensional (RatFunc (Old T)) (CoverFunctionField P (n+1))]
variable [IsGalois (RatFunc (Old T)) (CoverFunctionField P (n+1))]
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D₀ : SplitKummerInfinityData P (n+1) d) (D : SplitKummerInfinityData F (n+1) d)
variable (hs₀ : P.Separable) (hs : F.Separable)
variable (hq₀ : ((n+1 : ℕ) : Old T) ≠ 0) (hq : ((n+1 : ℕ) : Next T) ≠ 0)
local notation "V" => SplitCoverDivisor F Q
local notation "L" => CoverFunctionField F Q

omit [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))] in
private theorem iterate_sum (D : SplitKummerInfinityData F Q d)
    (j : ℕ) (U : Fin m → V) :
    (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[j] (∑ i, U i) =
      ∑ i, (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[j] (U i) := by
  induction j with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun i _ =>
      (Function.iterate_succ_apply' (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)
        k (U i)).symm

set_option maxHeartbeats 1550000 in
/-- Derive the terminal driver's incoming aggregate Live from the
actual old individual bank history and the very same issued owner
dividends. The product witness uses the transported signed units,
counting each original mark exactly once. No new norm, finite prime
mapping or additional solve is used. -/
theorem live_at_cap_of_history (f : DenseMaskRow B s) (hf : denseCertificatePolynomial f = F)
    (hl : 3 ≤ ell+1) (hCap : ell+1 = windowCap T f)
    (hpUnit : IsUnit ((p : ℕ) : ZMod Q)) (heSmall : orderOf ((p : ℕ) : ZMod Q) < n)
    (origin : K₀[X]) (hP : origin.map (algebraMap K₀ A) = P)
    (hF : origin.map (algebraMap K₀ B) = F)
    (hz₀ : D₀.zeta = algebraMap K₀ A T.zeta)
    (hz₁ : D.zeta = algebraMap K₀ B T.zeta)
    (old : MountedOwnerLoop.Banks A n s m)
    (hist : MountedIndividualLive.IndividualBanks D₀ hs₀ hq₀ old (ell+1-2))
    (U : Fin m → V) (tp : Fin m → B) (hprod : F = ∏ j, (X-C (tp j)))
    (I : ∀ i, Issued T D hs hq (old i).2 (U i) tp) :
    MountedOwnerLive.Live D (ell+1-2) (∑ i, U i) := by
  let _ : Fact (Nat.Prime Q) := ⟨T.prime⟩
  let e := orderOf ((p : ℕ) : ZMod Q)
  let v := F.natDegree.factorization Q
  have hePos : 0 < e := by
    obtain ⟨t,ht⟩ := hpUnit
    change 0 < orderOf ((p : ℕ) : ZMod Q)
    rw [← ht,orderOf_units]
    exact orderOf_pos t
  have hLevel : ell = n*v := by
    have H := hCap
    rw [PrimaryReachedDrive.windowCap_exact,hf,Nat.succ_sub_one] at H
    exact Nat.add_right_cancel H
  have hv : 0 < v := by
    by_contra! h
    have hvz : v = 0 := by omega
    rw [hvz,Nat.mul_zero] at hLevel
    omega
  have he : PrimaryCoefficientHandoff.depth p Q (ell+1) =
      PrimaryCoefficientHandoff.depth p Q ell := by
    change LevelPairWindow.depth (ell+1) e (Q-1) = LevelPairWindow.depth ell e (Q-1)
    rw [hLevel,Nat.succ_sub_one]
    exact (depth_at_terminal_iff hePos heSmall.le hv).mpr heSmall
  have each (i : Fin m) : ∃ c : Lˣ, coverPrincipalFinsupp D c =
      (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[ell+1-2+1] (U i) -
        terminalInfinitySeed D := by
    obtain ⟨_,_,c,_,_,_,hc⟩ := PrimaryPlateauHistory.issued_from_history T D₀ D hs₀ hs hq₀ hq
      he origin hP hF hz₀ hz₁ old i (ell+1-2) hist (U i) tp (I i)
    exact ⟨c,hc⟩
  choose c hc using each
  refine ⟨∏ i, c i,?_⟩
  have hC : F.natDegree = m := by
    rw [hprod,natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (tp j))]
    simp
  have hseed : retainedInfinityAt D F.natDegree 0 = F.natDegree • terminalInfinitySeed D :=
    terminalInfinityChain_normalized D F.natDegree 0 (Nat.zero_le _)
  have hDiv : coverPrincipalFinsupp D (∏ i, c i) = ∑ i, coverPrincipalFinsupp D (c i) :=
    congrArg Multiplicative.toAdd (map_prod (coverPrincipalFinsuppHom D) c Finset.univ)
  rw [hDiv,iterate_sum T D,hseed,hC]
  simp only [hc,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin]

end Live
end
end PrimeFieldFactorization.RiemannRoch.PrimaryTerminalHistory
