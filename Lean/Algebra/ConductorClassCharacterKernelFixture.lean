import FactorizationAlgebra.ConductorClassCharacter
import Mathlib.Tactic.NormNum.Prime

namespace ConductorClassCharacterKernelFixture

open PrimeFieldFactorization ConductorClassCharacter ConductorInputSite
open ConductorPrimaryFinish ConductorClassEquiv ConductorAdmissibleClass ConductorCMOrder
open scoped NumberField

set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
private instance : Fact (Nat.Prime 199) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 53) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

private theorem ha : 3 < 199 := by decide
private theorem hsize : count 199 = 9 := by decide +kernel
private def c : Ix 199 := ⟨2,by rw [hsize]; decide⟩
private def e : Ix 199 := ⟨0,by rw [hsize]; decide⟩

theorem actual_site : chooseRoot 199 53 = some 8 ∧ siteIndex 199 53 8 = some c.val := by
  decide +kernel

theorem actual_route : chooseRoute 199 53 8 3 = some .maximalOrder := by decide +kernel

private theorem actual_powers : unitIndex 199 = some e.val ∧ powerIndex 199 c.val 9 = some e.val ∧
    powerIndex 199 c.val 3 = some 7 := by
  decide +kernel

theorem actual_order_nine :
    Nat.card (ClassGroup (𝓞 (RawCM 199))) = 9 ∧ orderOf (classAt ha c) = 9 := by
  have hcard := Nat.card_congr (Equiv.ofBijective (classAt ha) (classAt_bijective ha))
  have hcard' : Nat.card (ClassGroup (𝓞 (RawCM 199))) = 9 := by
    simpa [Nat.card_fin,hsize] using hcard.symm
  obtain ⟨j,hj,hunit⟩ := unitIndex_sound ha
  have he : j = e := Fin.ext (Option.some.inj (hj.symm.trans actual_powers.1))
  have hE : classAt ha e = 1 := he ▸ hunit
  obtain ⟨i,hi,hvalue⟩ := powerIndex_sound ha c 9
  have hiE : i = e := Fin.ext (Option.some.inj (hi.symm.trans actual_powers.2.1))
  have hc9 : (classAt ha c)^9 = 1 := hvalue.symm.trans (hiE.symm ▸ hE)
  obtain ⟨k,hk,hvalue3⟩ := powerIndex_sound ha c 3
  have hk7 : k.val = 7 := Option.some.inj (hk.symm.trans actual_powers.2.2)
  have hc3 : (classAt ha c)^3 ≠ 1 := by
    intro h
    have hh : k = e := (classAt_bijective ha).1 (hvalue3.trans (h.trans hE.symm))
    exact (by decide : (7 : Nat) ≠ 0) (hk7.symm.trans (congrArg Fin.val hh))
  have hdiv : orderOf (classAt ha c) ∣ 3^2 := orderOf_dvd_of_pow_eq_one hc9
  obtain ⟨m,hm,horder⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hdiv
  have hM : m=2 := by
    by_contra hn
    have hm' : m ≤ 1 := by omega
    apply hc3
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [horder]
    simpa only [pow_one] using (pow_dvd_pow 3 hm')
  rw [hM] at horder
  exact ⟨hcard',horder⟩

private def word : Word 199 3 := Vector.cast hsize.symm #v[0,2,1,2,1,2,1,0,0]

/-- An explicit nonconstant normalized character passes the exact
real multiplication table, not a synthetic cyclic table. -/
theorem actual_row_passes : flag (table 199) c word = true := by
  decide +kernel

/-- The non-normalized row is rejected at the literal selected index. -/
theorem zero_row_rejected :
    flag (table 199) c (Vector.replicate (count 199) (0 : ZMod 3)) = false := by
  decide +kernel

/-- The actual fromSite controller succeeds without any supplied
character, even though its selected class has order 3². -/
theorem actual_producer_reaches :
    ∃ i w, fromSite 199 53 8 3 = some (i,w) := by
  have hr := ((chooseRoot_first 199 53 8).mp actual_site.1).1
  exact (fromSite_iff_maximal ha hr).mpr actual_route

#check actual_site
#check actual_route
#check actual_order_nine
#check actual_row_passes
#check zero_row_rejected
#check actual_producer_reaches
end ConductorClassCharacterKernelFixture
