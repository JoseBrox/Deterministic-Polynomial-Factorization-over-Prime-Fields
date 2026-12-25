module

public import FactorizationAlgebra.RetainedPrimaryTerminal
public import RetainedPrimaryPlateauHistoryF19
public import RetainedPrimaryReachedFrameF19
public import FactorizationAlgebra.RetainedMountedOwnerSealF5

/-! Literal F19 degree-three cover has cap 3 on the unchanged field
window, not the former ordinary cap 4. An actual prepared F5 width
stop, even at a cap, does not acquire a terminal seed. The fixture
does not evaluate a complete scheduled terminal branch. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.PrimaryTerminalFixture
noncomputable section

open PrimaryReachedOwner (Old Next scalar)
open PrimaryReachedOwnerF19 (tower)
open PrimaryFirstWindowF19 (denseRow dense_exact oldLabels)
open PrimaryPlateauHistoryF19 (oldPolynomial nextPolynomial nextChart plateau_cover_map)
open PrimaryReachedFrameF19 (nextPort)
open PrimaryReachedDrive (driveAt driveWindow windowCap)

local instance terminalFixtureNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local notation "k" => ZMod 19
local notation "K" => Next tower
local instance terminalFixtureDecEq : DecidableEq K := Classical.decEq _

def oldWord : DenseMaskRow (Old tower) 4 := denseRow

theorem old_word_exact : denseCertificatePolynomial oldWord = oldPolynomial := dense_exact

def nextWord : DenseMaskRow K 4 := FinishedFieldHandoff.mapWord (scalar tower) oldWord

theorem word_exact : denseCertificatePolynomial nextWord = nextPolynomial := by
  rw [nextWord,FinishedFieldHandoff.word_polynomial,old_word_exact]
  exact plateau_cover_map

theorem cap_exact : windowCap tower nextWord = 3 := by
  rw [PrimaryReachedDrive.windowCap_exact,word_exact,nextChart.degree_eq]
  change 2 * Nat.factorization 3 3 + 1 = 3
  rw [(by decide : Nat.Prime 3).factorization_self]

def chart : MountedOwnerLoop.Chart K 2 4 3 :=
  ⟨nextPolynomial,nextWord,nextChart.zeta,1,nextChart.alpha,
    (fun i => algebraMap k K (oldLabels i)),1,nextPort,by decide⟩

theorem literal_at_cap (old : MountedOwnerLoop.Banks (Old tower) 2 4 3) :
    driveWindow tower chart old = driveAt tower chart old 3 3 := by
  have hc : windowCap tower chart.cover = 3 := cap_exact
  have ha : 3 ≤ 2+1 ∧ 2+1 ≤ windowCap tower chart.cover := ⟨le_rfl,by rw [hc]⟩
  rw [driveWindow,PrimaryReachedDrive.driveWindowAtCap,ite_eq_left ha,hc]

local instance terminalFixtureFive : Fact (Nat.Prime 5) := ⟨by decide⟩

open MountedOwnerNormalizeF5 (F roots data packets)

theorem real_width_not_terminal (source : Fin 3 → MountedOwnerTraverse.Captured (ZMod 5) 3) :
    ∃ w g c, MountedOwnerSeal.run F (by decide) data (2 : ZMod 5) 1 2 2 roots packets 0 source =
        some (.widthSplit w g c) ∧ MarkedOriginalSplit F w g c ∧
      PrimaryTerminal.seedOf data (2 : ZMod 5)
        (.widthSplit (d := 1) (s := 4) (F := F) (source := source) w g c) = none := by
  obtain ⟨w,g,c,hr,hChart,_,_,_,_,_,_⟩ := MountedOwnerSealF5.actual_cap_split_bypass source
  exact ⟨w,g,c,hr,hChart,rfl⟩

end
end PrimeFieldFactorization.RiemannRoch.PrimaryTerminalFixture
