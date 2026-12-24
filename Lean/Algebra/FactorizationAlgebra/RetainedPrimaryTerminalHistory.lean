module

public import FactorizationAlgebra.RetainedPrimaryPointwiseLive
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

/-- The ceiling schedule grows at the right endpoint of a coefficient
window, and never skips a depth. Both the plateau and strict successor
come from this one test, including the initial truncated window. -/
theorem depth_succ_eq_test {e n ell : ℕ} (hn : 0 < n) :
    let d := LevelPairWindow.depth ell e n
    LevelPairWindow.depth (ell+1) e n = d + if ell=e+n*d then 1 else 0 := by
  intro d
  let d' := LevelPairWindow.depth (ell+1) e n
  have E : ell≤e+n*d := (LevelPairWindow.depth_le_iff hn).mp (le_refl d)
  have E' : ell+1≤e+n*d' := (LevelPairWindow.depth_le_iff hn).mp (le_refl d')
  have L : d≤d' := (LevelPairWindow.depth_le_iff hn).mpr (by omega)
  have U : d'≤d+1 := (LevelPairWindow.depth_le_iff hn).mpr (by rw [Nat.mul_add,Nat.mul_one]; omega)
  by_cases H : ell=e+n*d
  · have N : ¬d'≤d := by
      rw [LevelPairWindow.depth_le_iff hn]
      omega
    rw [ite_eq_left H]
    change d'=d+1
    omega
  · have V : d'≤d := (LevelPairWindow.depth_le_iff hn).mpr (by omega)
    rw [ite_eq_right H,Nat.add_zero]
    exact le_antisymm V L

/-- Two points in the same scheduled window have every intervening
depth equal. The plateau case requires only endpoint equality. -/
theorem depth_between_eq {e n lo mid hi : ℕ} (hn : 0 < n)
    (L : lo≤mid) (R : mid≤hi)
    (E : LevelPairWindow.depth hi e n=LevelPairWindow.depth lo e n) :
    LevelPairWindow.depth mid e n=LevelPairWindow.depth lo e n := by
  have Upper (j : ℕ) : j≤e+n*LevelPairWindow.depth j e n :=
    (LevelPairWindow.depth_le_iff hn).mp le_rfl
  exact le_antisymm ((LevelPairWindow.depth_le_iff hn).mpr (R.trans (E ▸ Upper hi)))
    ((LevelPairWindow.depth_le_iff hn).mpr (L.trans (Upper mid)))

/-- The terminal plateau is an instance of the same right-endpoint
test; equality cannot be used for full order. -/
theorem depth_at_terminal_iff {e n v : ℕ} (he : 0 < e) (hen : e ≤ n)
    (hv : 0 < v) :
    LevelPairWindow.depth (n*v+1) e n = LevelPairWindow.depth (n*v) e n ↔ e < n := by
  have hn : 0 < n := he.trans_le hen
  have P : n*(v-1)+n = n*v := by
    rw [← Nat.mul_succ]
    exact congrArg (n * ·) (show (v-1).succ = v by omega)
  let d := LevelPairWindow.depth (n*v) e n
  rw [depth_succ_eq_test hn]
  change d + (if n*v=e+n*d then 1 else 0)=d ↔ e<n
  by_cases h : e<n
  · have U : d≤v := (LevelPairWindow.depth_le_iff hn).mpr (by omega)
    have L : ¬d≤v-1 := by rw [LevelPairWindow.depth_le_iff hn]; omega
    have V : d=v := by omega
    rw [V,ite_eq_right (by omega),Nat.add_zero,iff_true_intro rfl]
    exact iff_of_true trivial h
  · have U : d≤v-1 := (LevelPairWindow.depth_le_iff hn).mpr (by omega)
    have D : n*v≤e+n*d := (LevelPairWindow.depth_le_iff hn).mp (le_refl d)
    have M := Nat.mul_le_mul_left n U
    have B : n*v=e+n*d := by omega
    rw [ite_eq_left B]
    exact iff_of_false (by omega) h

/-- For the measured terminal window the exact field-growth split
depends only on whether the residue characteristic has full order.
The cover word computes the level; no authenticated divisor, field
cast, or factorization of the cover polynomial is needed for this test. -/
theorem depth_at_window_cap_iff {K₀ : Type} [Field K₀] [Finite K₀]
    {p n ell s : ℕ} (T : Tower K₀ p n ell) (f : DenseMaskRow (Next T) s)
    (hl : 3 ≤ ell+1) (hCap : ell+1 = windowCap T f)
    (hpUnit : IsUnit ((p : ℕ) : ZMod (n+1))) :
    PrimaryCoefficientHandoff.depth p (n+1) (ell+1) =
      PrimaryCoefficientHandoff.depth p (n+1) ell ↔
      orderOf ((p : ℕ) : ZMod (n+1)) < n := by
  let _ : Fact (Nat.Prime (n+1)) := ⟨T.prime⟩
  let e := orderOf ((p : ℕ) : ZMod (n+1))
  let v := (denseCertificatePolynomial f).natDegree.factorization (n+1)
  have hePos : 0 < e := by
    obtain ⟨t,ht⟩ := hpUnit
    change 0 < orderOf ((p : ℕ) : ZMod (n+1))
    rw [← ht,orderOf_units]
    exact orderOf_pos t
  have hn : 0 < n := by have H := T.prime.one_lt; omega
  have heLe : e ≤ n := Nat.le_of_dvd hn (by
    simpa only [Nat.succ_sub_one] using ZMod.orderOf_dvd_card_sub_one hpUnit.ne_zero)
  have hLevel : ell = n*v := by
    rw [PrimaryReachedDrive.windowCap_exact,Nat.succ_sub_one] at hCap
    exact Nat.add_right_cancel hCap
  have hv : 0 < v := by
    by_contra! h
    have hvz : v = 0 := by omega
    rw [hvz,Nat.mul_zero] at hLevel
    omega
  change LevelPairWindow.depth (ell+1) e ((n+1)-1) =
    LevelPairWindow.depth ell e ((n+1)-1) ↔ e < n
  rw [hLevel,Nat.succ_sub_one]
  exact depth_at_terminal_iff hePos heLe hv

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

set_option maxHeartbeats 1550000 in
/-- Transport the signed histories of the actual issued owner bank once
on a plateau. The individual vector and its aggregate use those same
witnesses, so an input aggregate or an independent norm solve is not
needed. The index is not restricted to the terminal window. -/
theorem live_vector_of_issued_history
    (he : PrimaryCoefficientHandoff.depth p Q (ell+1) =
      PrimaryCoefficientHandoff.depth p Q ell)
    (origin : K₀[X]) (hP : origin.map (algebraMap K₀ A) = P)
    (hF : origin.map (algebraMap K₀ B) = F)
    (hz₀ : D₀.zeta = algebraMap K₀ A T.zeta)
    (hz₁ : D.zeta = algebraMap K₀ B T.zeta)
    (old : MountedOwnerLoop.Banks A n s m)
    (W : Fin m → SplitCoverDivisor P Q)
    (banks : ∀ i, MountedOwnerSeal.RoundedBank D₀ hs₀ hq₀
      (MountedOwnerSeal.aggregatePacket (old i).2) (W i))
    (k : ℕ)
    (hist : ∀ i, MountedOwnerLive.LiveAt D₀ (terminalInfinitySeed D₀) k (W i))
    (U : Fin m → V) (tp : Fin m → B) (hprod : F = ∏ j, (X-C (tp j)))
    (I : ∀ i, Issued T D hs hq (old i).2 (U i) tp) :
    (∀ i, MountedOwnerLive.LiveAt D (terminalInfinitySeed D) k (U i)) ∧
      MountedOwnerLive.Live D k (∑ i, U i) := by
  let _ : Fact (Nat.Prime Q) := ⟨T.prime⟩
  have each (i : Fin m) : ∃ c : Lˣ, coverPrincipalFinsupp D c =
      (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[k+1] (U i) -
        terminalInfinitySeed D := by
    obtain ⟨_,c,_,_,_,hc⟩ := PrimaryPlateauHistory.issued_from_history T D₀ D hs₀ hs hq₀ hq
      he origin hP hF hz₀ hz₁ old i k (W i) (banks i) (hist i) (U i) tp (I i)
    exact ⟨c,hc⟩
  exact ⟨each,PrimaryPointwiseLive.of_product D tp hprod k U each⟩

set_option maxHeartbeats 1550000 in
/-- Derive the terminal driver's incoming aggregate Live from the
actual old individual bank history and the very same issued owner
dividends. The product witness uses the transported signed units,
counting each original mark exactly once. No new norm, finite prime
mapping or additional solve is used. The old aggregate is not an input. -/
theorem live_at_cap_of_history (f : DenseMaskRow B s)
    (hl : 3 ≤ ell+1) (hCap : ell+1 = windowCap T f)
    (hpUnit : IsUnit ((p : ℕ) : ZMod Q)) (heSmall : orderOf ((p : ℕ) : ZMod Q) < n)
    (origin : K₀[X]) (hP : origin.map (algebraMap K₀ A) = P)
    (hF : origin.map (algebraMap K₀ B) = F)
    (hz₀ : D₀.zeta = algebraMap K₀ A T.zeta)
    (hz₁ : D.zeta = algebraMap K₀ B T.zeta)
    (old : MountedOwnerLoop.Banks A n s m)
    (W : Fin m → SplitCoverDivisor P Q)
    (banks : ∀ i, MountedOwnerSeal.RoundedBank D₀ hs₀ hq₀
      (MountedOwnerSeal.aggregatePacket (old i).2) (W i))
    (hist : ∀ i, MountedOwnerLive.LiveAt D₀ (terminalInfinitySeed D₀) (ell+1-2) (W i))
    (U : Fin m → V) (tp : Fin m → B) (hprod : F = ∏ j, (X-C (tp j)))
    (I : ∀ i, Issued T D hs hq (old i).2 (U i) tp) :
    MountedOwnerLive.Live D (ell+1-2) (∑ i, U i) := by
  have he := (depth_at_window_cap_iff T f hl hCap hpUnit).mpr heSmall
  exact (live_vector_of_issued_history T D₀ D hs₀ hs hq₀ hq
    he origin hP hF hz₀ hz₁ old W banks (ell+1-2) hist U tp hprod I).2

end Live
end
section AnchoredTerminal

noncomputable section

open PrimaryWindowChart (chart source tower nativeWord nativeWord_exact)
open PrimaryAnchoredDrive (owners ctx)
open IssuedPowerPreflight (AnchoredObservedOn plateauVector)
open PrimaryReachedOwner (Old Next)
open PrimaryReachedDrive (Slot windowCap)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell d s a : ℕ}
variable [Fact p.Prime] [Fact (Nat.Prime (n+1))] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
local notation "T" => tower A ell
local notation "KK" => Next T
local notation "Q" => (n+1)
local notation "h" => A.original.source
local notation "F" => source A (ell+1)
local notation "D" => chart A (ell+1)
local notation "D₀" => chart A ell
local notation "iI" => PrimaryWindowChart.coverFact A (ell+1)
local notation "iD" => PrimaryWindowChart.coverFiniteDim A (ell+1)
local notation "iG" => PrimaryWindowChart.coverGalois A (ell+1)
local notation "tame" => PrimaryWindowChart.tame A (ell+1)
local instance anchoredTerminalEq : DecidableEq KK := Classical.decEq _
variable [Fintype (Next (tower A ell))] [CharP (Next (tower A ell)) p]

set_option maxHeartbeats 2700000 in
/-- The actual terminal observation can consume only the individual old
signed histories. The original split product supplies the seed count,
and the existing aggregate transport and descent use the same observed
terminal cells, without a second solver call. -/
theorem native_of_plateau_pointwise_observation
    (he : PrimaryCoefficientHandoff.depth p Q (ell+1) = PrimaryCoefficientHandoff.depth p Q ell)
    (f : DenseMaskRow (ZMod p) s) (hf : denseCertificatePolynomial f = h)
    (tp : Fin (a+1) → K₀)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (start : Fin (a+1)) (port : RetainedScalarRootPort KK Q)
    (reader : PrimeFieldScalarReader (K := KK) p)
    (hq3 : 3 ≤ Q) (hWindow : 3 ≤ ell+1 ∧ ell+1 ≤ windowCap T (nativeWord A (ell+1) f))
    (W : Fin (a+1) → SplitCoverDivisor (source A ell) Q)
    (prev : let _ := PrimaryWindowChart.coverFact A ell
      let _ := PrimaryWindowChart.coverFiniteDim A ell
      let _ := PrimaryWindowChart.coverGalois A ell
      ∀ j, MountedOwnerLive.LiveAt D₀ (terminalInfinitySeed D₀) (ell+1-2) (W j))
    (pre : Fin (a+1) → Slot KK n s (a+1))
    (w : Fin Q × Fin Q → ℕ) (free checks : ℕ)
    (cells : ∀ i, MountedOwnerSeal.Sealed KK n s (pre i).2.v d F w)
    (obs : AnchoredObservedOn A f tp hprod start port (ell+1) (windowCap T (nativeWord A (ell+1) f))
      (plateauVector A he W) ⟨pre,.terminal (ell+1) w free checks cells⟩) :
    ∃ reply : SignedOuterNative.NativeOut KK p Q,
      PrimaryTerminal.nativeOf T h A.original.monic (nativeWord A (ell+1) f) (D).zeta port reader
        (.terminal (source := fun j => (pre j).2) (ell+1) w free checks cells) = some reply ∧
      markedNativeReplyProper p h reply.2.2 := by
  let _ := PrimaryWindowChart.coverFact A ell
  let _ := PrimaryWindowChart.coverFiniteDim A ell
  let _ := PrimaryWindowChart.coverGalois A ell
  have P := PrimaryWindowChart.labels A ell tp hprod
  have agg := PrimaryPointwiseLive.of_product D₀
    (owners A ell tp) P (ell+1-2) W prev
  exact PrimaryTerminal.native_of_plateau_observation A he f hf tp hprod start port reader hq3 hWindow
    W agg pre w free checks cells obs

end
end AnchoredTerminal
end PrimeFieldFactorization.RiemannRoch.PrimaryTerminalHistory
