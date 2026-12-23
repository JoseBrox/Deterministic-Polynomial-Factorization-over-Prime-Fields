module

public import FactorizationAlgebra.RetainedPrimaryReachedNative
public import FactorizationAlgebra.RetainedMountedOwnerSealF5

/-! The established F5 prepared width stop really returns the first
two original roots versus the third. The same readback as in the
literal adjacent-field driver returns the pair. This is a prepared
width-control, not an execution of a scheduled primary coefficient
tower or of the uniform branch. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedNativeF5
noncomputable section

open MountedOwnerNormalizeF5 (K F roots data packets)
open PrimaryReachedNative (earlyWords readEarly readEarly_of_words)
local instance reachedNativeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

def reader : PrimeFieldScalarReader (K := K) 5 :=
  ⟨id,by intro c; change (algebraMap (ZMod 5) (ZMod 5)) c = c; simp⟩

theorem read_self (a : K[X]) : readPrimeFieldPolynomial 5 reader a = a := by
  simpa only [Algebra.algebraMap_self,Polynomial.map_id] using readPrimeFieldPolynomial_map 5 reader a

theorem actual_width_native (source : Fin 3 → MountedOwnerTraverse.Captured K (2+1)) :
    ∃ (w g c b : K[X]),
      MountedOwnerSeal.run F (by decide) data (2 : K) 1 2 2 roots packets 0 source =
        some (.widthSplit w g c) ∧
      readEarly 5 reader (.widthSplit (source := source) (d := 1) (s := 4) (F := F) w g c) =
        some (b,F /ₘ b) ∧ ProperSplit F b (F /ₘ b) ∧
      b.eval 0 = 0 ∧ b.eval 1 = 0 ∧ b.eval 2 ≠ 0 ∧
      (F /ₘ b).eval 0 ≠ 0 ∧ (F /ₘ b).eval 1 ≠ 0 ∧ (F /ₘ b).eval 2 = 0 := by
  obtain ⟨w,g,c,hRun,hLabel,hg₀,hg₁,hg₂,hc₀,hc₁,hc₂⟩ :=
    MountedOwnerSealF5.actual_cap_split_bypass source
  have hm : F.Monic := ((monic_X_sub_C 0).mul (monic_X_sub_C 1)).mul (monic_X_sub_C 2)
  have hs : F.Splits := ((Splits.X_sub_C 0).mul (Splits.X_sub_C 1)).mul (Splits.X_sub_C 2)
  have hF : F = F.map (algebraMap (ZMod 5) K) := by
    rw [Algebra.algebraMap_self,Polynomial.map_id]
  let r : MountedOwnerSeal.Reply K 2 4 3 1 F source := .widthSplit w g c
  obtain ⟨b,hRead,hProper,_⟩ := readEarly_of_words 5 reader F hm hs hF r rfl hLabel
  have he : some (g,c) = some (b,F /ₘ b) := by
    simpa only [readEarly,show earlyWords r = some (w,g,c) from rfl,Option.map_some,read_self] using hRead
  obtain ⟨hb,hc⟩ := Prod.mk.inj (Option.some.inj he)
  exact ⟨w,g,c,b,hRun,hRead,hProper,hb ▸ hg₀,hb ▸ hg₁,hb ▸ hg₂,hc ▸ hc₀,hc ▸ hc₁,hc ▸ hc₂⟩

end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedNativeF5
