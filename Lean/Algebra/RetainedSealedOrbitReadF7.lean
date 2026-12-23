module

public import FactorizationAlgebra.RetainedSealedOrbitRead
public import RetainedSealedMarkedOrdersF7
public import FactorizationAlgebra.RetainedFirstAlternateF7Target

/-! The genuine F7 owner-zero sealed bank is used unchanged with the
identity coefficient map. This tests the same-bank read, not an
assertion about the F7 scheduled coefficient field. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SealedOrbitReadF7
noncomputable section

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows)
open FinishedFieldHandoff (mapState mapWord mapState_id)

local instance sealedOrbitSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance sealedOrbitIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance sealedOrbitFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance sealedOrbitGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local notation "Q" => (2+1)
local notation "sh" => (MountedOwnerSeal.shift 2 1)
local notation "φ" => denseCertificatePolynomial

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

set_option maxHeartbeats 2300000 in
/-- The actual old selected word [1,6,1] and its seal give the same
nonconstant next Hasse target, without a supplied factorization in
the advance proof. No next scalar-root or solver call is made. -/
theorem first_actual_orbit_read :
    ∃ (old : FirstMarkRootedN4Result k Lf 2 3) (W : V)
      (w : (Fin Q × Fin Q) → ℕ)
      (data : MountedFirstShared.Received k 2 4 F w sh)
      (cell : MountedOwnerSeal.Sealed k 2 4 2 1 F w),
      runFirstMarkPostNorm D hsep h3 alternatePort tp F_prod hp alternateMarkedRoot = some (old,W) ∧
      MountedOwnerSeal.sealOwner F fRows (2 : k) 1 0 w data = some cell ∧
      old.roots = #v[1,6,1] ∧ cell.2.selected = 0 ∧ cell.2.r = 0 ∧
      ∃ out target, FinishedFieldHandoff.advance (RingHom.id k) (by decide : 1 < Q) cell.2 =
        some (out,0,target) ∧ out.ready.seed = cell.2.seed ∧
        (φ out.ready.g).rootMultiplicity 0 = 0 ∧
        φ out.ready.g = normalize alternateNextNormPolynomial ∧ φ target = alternateNextNormPolynomial ∧
        ∀ (v : {p : k[X] // Irreducible p}) (p : P),
          p.asIdeal.LiesOver (coverPolynomialPlace v).asIdeal → (¬ v.val ∣ F) →
          coverGaloisPlacePullback (A := k[X]) (coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one) p = p →
          (Q : ℤ) ∣ coverBaseOrder (some v) (algebraMap k[X] Kb (φ target)) := by
  obtain ⟨_,_,_,_,data,cell,old,W,_,hSeal,hStep,hBank,_,_,_⟩ :=
    MountedFirstLiveF7.sourced_first_owner_live
  obtain ⟨old',_,hStep',hRoots,_,_,hR⟩ := alternateFirstIssued_exactRound
  obtain ⟨hOld,hW⟩ := Prod.mk.inj (Option.some.inj (hStep'.symm.trans hStep))
  subst old'
  obtain ⟨old'',W',_,_,_,hStep'',_,_,_,_,_,hAll⟩ :=
    SealedMarkedOrdersF7.first_actual_mark_orders
  have hSameW : W' = W := congrArg Prod.snd (Option.some.inj (hStep''.symm.trans hStep))
  have hr : cell.2.r = 0 := by
    rw [hBank.2.2.2.2.2.1]
    change (nextNormRoundingMultiplicity (postNormOrbitMaximum D (E-divD old.unit))).toNat = 0
    rw [hR]
    rfl
  obtain ⟨_,hCover,hZ,hd,hSel,_,_,hDeg,hAff,hPiv,hAuth⟩ := hBank
  have ht' : F.IsRoot ((RingHom.id k) cell.2.selected) := by
    change F.IsRoot cell.2.selected
    rw [hSel]
    exact ht
  have hMarked : W (.inl (markedAffineCenter (q := Q) hsep ((RingHom.id k) cell.2.selected) ht')) =
      (cell.2.r : ℤ) := by
    rw [hr,Nat.cast_zero,← hSameW]
    exact hAll _ _
  have hF : (φ cell.2.cover).map (RingHom.id k) = F := by
    rw [Polynomial.map_id,hCover,fRows_exact]
  have hζ : (RingHom.id k) cell.2.zeta = D.zeta := hZ
  have hSpan : Submodule.span k[X] (Set.range fun i : Fin Q => DenseRefreshMod.read D hsep h3
      (DenseRefreshPivot.rows (mapState (RingHom.id k) cell.2.seed) i)) =
        (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars k[X] := by
    rw [mapState_id]
    exact hAuth.span
  have hInf (i : Fin Q) : W (.inr i) = cell.2.inf := (hAuth.sheets i).symm
  have hP (i : Fin Q) : ShiftPivot (fun j : Fin Q => j.val*cell.2.d) (DensePivotIdeal.bankColumn cell.2.seed i) i := by
    rw [hd]
    exact hPiv i
  obtain ⟨out,target,j,hRun,hSeed,_,_,_,_,_,hj,hMult,hG,_,_,hTarget,hg,hDiv⟩ :=
    SealedOrbitRead.advance_of_order D hsep h3 (RingHom.id k) (by decide) cell.2 hd hF hζ
      hsplit ht' hP W hAff hDeg hInf hSpan hMarked
  have ho : (RingHom.id k) cell.2.selected = (0:k) := hSel
  have hgNorm := DenseOrbitTarget.normalize_eq_of_orbit D hsep h3 (postNormPrefix D W Q)
    (roundedOrbitPrefix_finite_nonnegative D W hAff Q) (φ out.ready.g) alternateNextNormPolynomial
    hg alternateNextNormPolynomial_ne_zero hDiv (hW ▸ alternateRounded_fullOrbit)
  rw [hr,ho] at hMult hG hTarget
  simp only [pow_zero,mul_one] at hG hTarget
  have hjG : j = normalize alternateNextNormPolynomial := hG.symm.trans hgNorm
  have hLead : alternateNextNormPolynomial.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr alternateNextNormPolynomial_ne_zero
  have hNormalized : normalize alternateNextNormPolynomial =
      alternateNextNormPolynomial * C alternateNextNormPolynomial.leadingCoeff⁻¹ := by
    rw [normalize_apply,Polynomial.coe_normUnit_of_ne_zero alternateNextNormPolynomial_ne_zero]
  have hTarget' : φ target = alternateNextNormPolynomial := by
    rw [hTarget,hjG,hNormalized,eval_mul,eval_C,alternateNextNormPolynomial_zero,one_mul,
      div_inv_eq_mul,one_mul,mul_left_comm,← map_mul,mul_inv_cancel₀ hLead,map_one,mul_one]
  refine ⟨old,W,_,data,cell,hStep,hSeal,hRoots,hSel,hr,out,target,
    (by simpa only [hr] using hRun), (by simpa only [mapState_id] using hSeed), hMult,hgNorm,hTarget',?_⟩
  intro v p hOver hOff hFix
  have hj0 : j.eval 0 ≠ 0 := by simpa only [ho] using hj
  have hScale : φ target = C (1 / j.eval 0) * φ out.ready.g := by
    rw [hG]
    exact hTarget
  exact ⟨W (.inl p), SealedOrbitRead.normalized_fixed_unramified_order D hsep h3 W
    (φ out.ready.g) (φ target) hg.ne_zero _ (div_ne_zero one_ne_zero hj0) hScale hDiv v p hOver hOff hFix⟩

end
end PrimeFieldFactorization.RiemannRoch.SealedOrbitReadF7
