module

public import FactorizationAlgebra.RetainedMarkedNormCocycle
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! The orbit product of the same normalized correction is one.
Cyclic Hilbert 90 then supplies a fixed function of the same norm;
identification and construction of the scheduled fixed field at the
divisor level remain separate. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial hiding map_div
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MarkedNormOrbit
noncomputable section

section Cyclic

variable {H : Type*} [Field H]

private theorem pow_succ_apply' (f : H →+* H) (i : ℕ) (x : H) :
    (f^(i+1)) x = f ((f^i) x) := by
  rw [pow_succ']
  rfl

/-- Kernel-only cyclic Hilbert 90 for the actual finite order, with
no ambient Galois instance or fixed-field identification. -/
theorem exists_cyclic_div (f : H →+* H) (m : ℕ) (hm : 0 < m)
    (ho : orderOf f = m) (b : Hˣ) (hb : ∏ i ∈ Finset.range m, (f^i) (b : H) = 1) :
    ∃ v : Hˣ, f (v : H) / (v : H) = (b : H) := by
  classical
  let p (i : ℕ) := ∏ j ∈ Finset.range i, (f^j) (b : H)
  have hc : f^m = 1 := orderOf_dvd_iff_pow_eq_one.mp (ho.symm ▸ dvd_refl m)
  have hp (i : ℕ) : p i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => (map_ne_zero (f^j)).mpr b.ne_zero)
  have he (i : ℕ) : f (p i) * (b : H) = p (i+1) := by
    unfold p
    rw [map_prod,Finset.prod_range_succ']
    simp only [pow_zero,RingHom.one_def,RingHom.id_apply,pow_succ_apply']
  let c (i : ℕ) (x : H) := (p i)⁻¹ * (f^i) x
  let v (x : H) := ∑ i ∈ Finset.range m, c i x
  have hv : ∃ x, v x ≠ 0 := by
    by_contra! h
    let ψ (i : Fin m) : H →* H := (f^i.val).toMonoidHom
    have hi : Function.Injective ψ := by
      intro i j hh
      apply Fin.ext
      apply pow_injOn_Iio_orderOf (x := f)
      · exact ho.symm ▸ i.isLt
      · exact ho.symm ▸ j.isLt
      · apply RingHom.ext
        intro z
        exact DFunLike.congr_fun hh z
    have hl := (linearIndependent_monoidHom H H).comp ψ hi
    have hsum : (∑ i : Fin m, (p i.val)⁻¹ • (ψ i : H → H)) = 0 := by
      funext x
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      change (∑ i : Fin m, c i.val x) = 0
      rw [Fin.sum_univ_eq_sum_range (fun i => c i x)]
      exact h x
    have hzero := (Fintype.linearIndependent_iff.mp hl) (fun i => (p i.val)⁻¹) hsum ⟨0,hm⟩
    exact (inv_ne_zero (hp 0)) hzero
  obtain ⟨x,hx⟩ := hv
  have hperiod : c m x = c 0 x := by
    have hpm : p m = 1 := hb
    unfold c
    rw [hpm,hc]
    have h₀ : p 0 = 1 := rfl
    rw [h₀,pow_zero]
  have hshift : (∑ i ∈ Finset.range m, c (i+1) x) = ∑ i ∈ Finset.range m, c i x := by
    apply add_right_cancel (b := c 0 x)
    calc
      _ = ∑ i ∈ Finset.range (m+1), c i x := (Finset.sum_range_succ' _ _).symm
      _ = (∑ i ∈ Finset.range m, c i x) + c m x := Finset.sum_range_succ _ _
      _ = _ := by rw [hperiod]
  have hterm (i : ℕ) : f (c i x) = (b : H) * c (i+1) x := by
    have hpi : f (p i) ≠ 0 := (map_ne_zero f).mpr (hp i)
    simp only [c,map_mul,map_inv₀,pow_succ_apply']
    rw [← he i]
    field_simp [hpi,b.ne_zero]
  have hV : f (v x) = (b : H) * v x := by
    rw [show v x = _ from rfl,map_sum]
    simp_rw [hterm]
    rw [← Finset.mul_sum,hshift]
  exact ⟨Units.mk0 (v x) hx,(div_eq_iff hx).mpr hV⟩

end Cyclic

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {n d : ℕ}
local notation "φ" => algebraMap K E
local notation "Q" => (n+1)
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ Q
local notation "V" => SplitCoverDivisor F₀ Q

variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]

variable (D : SplitKummerInfinityData (F.map (algebraMap K E)) (n+1) d)
variable (t : K)
variable (ht : (F.map (algebraMap K E)).IsRoot (algebraMap K E t))
local notation "t₀" => φ t
local notation "hp" => branchRootProof F₀ Q t₀ ht
local notation "R" => BranchRing F₀ Q t₀ hp
local notation "j" => branchFieldMap F₀ Q t₀ hp
local notation "ρ" => localResidue (branchEval F₀ Q t₀ hp)
local notation "σ" => coverKummerGenerator F₀ Q D.zeta D.zeta_pow_eq_one
local notation "divD" => coverPrincipalFinsupp D
local notation "frobField" => CoefficientFrobenius.scheduled E F Q
local notation "m" => Module.finrank K E

omit [Finite E] [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] in
private theorem local_iterate_field (v : Rˣ) (i : ℕ) :
    let δ := (Units.map (MarkedCoefficientFrobenius.localAction E F Q t hp).toMonoidHom)
    j (↑((δ^[i]) v) : R) = (frobField^i) (j (v : R)) := by
  let δ := (Units.map (MarkedCoefficientFrobenius.localAction E F Q t hp).toMonoidHom)
  change j (↑((δ^[i]) v) : R) = _
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ_apply',← ih]
    exact (MarkedCoefficientFrobenius.local_field E F Q t hp _).symm

omit [Finite E] in
/-- The actual local unit of residue 1 gets product 1, because the
divisors telescope around the cycle and the marked residue pins down
the remaining nonzero constant. -/
theorem normalized_orbit_product_one
    (hd : 0 < d) (hq : ((Q : ℕ) : E) ≠ 0) (hF : Squarefree F₀)
    (Ψ : V →+ V) (S : V) (hcycle : (Ψ^[m]) S = S)
    (hdiv : ∀ a : Lˣ, divD (Units.map (frobField).toMonoidHom a) = Ψ (divD a))
    (v : Rˣ) (hv : ρ (v : R) = 1)
    (hV : divD (Units.map (j).toMonoidHom v) = Ψ S-S) :
    ∏ i ∈ Finset.range m, (frobField^i) (j (v : R)) = 1 := by
  let δ := (Units.map (MarkedCoefficientFrobenius.localAction E F Q t hp).toMonoidHom)
  let g (i : ℕ) : Rˣ := (δ^[i]) v
  let P (k : ℕ) : Rˣ := ∏ i ∈ Finset.range k, g i
  have hr (k : ℕ) : ρ (g k : R) = 1 := by
    induction k with
    | zero => exact hv
    | succ k ih =>
      change ρ (↑((δ^[k+1]) v) : R) = 1
      rw [Function.iterate_succ_apply']
      change ρ (MarkedCoefficientFrobenius.localAction E F Q t hp (g k : R)) = _
      rw [MarkedCoefficientFrobenius.local_residue,ih,one_pow]
  have hpR : ρ (P m : R) = 1 := by
    change (↑(Units.map (ρ).toMonoidHom (∏ i ∈ Finset.range m, g i)) : E) = 1
    rw [map_prod,Units.coe_prod]
    exact Finset.prod_eq_one (fun i _ => hr i)
  have hstep (i : ℕ) : divD (Units.map (j).toMonoidHom (g i)) =
      (Ψ^[i+1]) S - (Ψ^[i]) S := by
    induction i with
    | zero => exact hV
    | succ i ih =>
      have he : Units.map (j).toMonoidHom (g (i+1)) =
          Units.map (frobField).toMonoidHom (Units.map (j).toMonoidHom (g i)) := by
        apply Units.ext
        change j (↑((δ^[i+1]) v) : R) = _
        rw [Function.iterate_succ_apply']
        exact (MarkedCoefficientFrobenius.local_field E F Q t hp _).symm
      rw [he,hdiv,ih,map_sub,Function.iterate_succ_apply' _ (i+1),Function.iterate_succ_apply' _ i]
  have hP (k : ℕ) : divD (Units.map (j).toMonoidHom (P k)) = (Ψ^[k]) S - S := by
    induction k with
    | zero =>
      simp only [P,Finset.range_zero,Finset.prod_empty,map_one,Function.iterate_zero_apply,sub_self]
      exact congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))
    | succ k ih =>
      rw [show P (k+1) = P k * g k from Finset.prod_range_succ _ _,map_mul]
      have h := congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D)
        (Units.map (j).toMonoidHom (P k)) (Units.map (j).toMonoidHom (g k)))
      change divD _ = divD (Units.map (j).toMonoidHom (P k)) +
        divD (Units.map (j).toMonoidHom (g k)) at h
      rw [h,ih,hstep]
      abel
  have hzero : divD (Units.map (j).toMonoidHom (P m)) = 0 := by rw [hP,hcycle,sub_self]
  have hj : j (P m : R) = j (↑(1 : Rˣ) : R) := by
    apply MarkedNormCocycle.eq_of_divisor_and_residue D t ht hd hq hF
    · rw [hzero,map_one]
      exact (congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))).symm
    · rw [hpR,Units.val_one,map_one]
  rw [Units.val_one,map_one] at hj
  rw [← hj]
  change _ = (↑(Units.map (j).toMonoidHom (∏ i ∈ Finset.range m, g i)) : L)
  rw [map_prod,Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ => (local_iterate_field t ht v i).symm

/-- Use the same normalized correction returned at the marked seam,
apply cyclic Hilbert 90 once, and correct the original a by the deck
coboundary of that very witness. -/
theorem correct_of_normalized
    (hd : 0 < d) (hq : ((Q : ℕ) : E) ≠ 0) (hF : Squarefree F₀)
    (z₀ : K) (hz₀ : φ z₀ = D.zeta)
    (Ψ : V →+ V) (S : V) (hcycle : (Ψ^[m]) S = S)
    (hdiv : ∀ a : Lˣ, divD (Units.map (frobField).toMonoidHom a) = Ψ (divD a))
    (a : Lˣ) (B : Rˣ) (hB : ρ (B : R) = 1)
    (hV : divD (Units.map (j).toMonoidHom B) = Ψ S-S)
    (hc : frobField (a : L) / (a : L) = σ (j (B : R)) / j (B : R)) :
    ∃ v : Lˣ, frobField (v : L) / (v : L) = j (B : R) ∧
      let a' := (a : L) * (v : L) / σ (v : L)
      a' ≠ 0 ∧ frobField a' = a' ∧
        Algebra.norm (RatFunc E) a' = Algebra.norm (RatFunc E) (a : L) := by
  let b := Units.map (j).toMonoidHom B
  have hb : ∏ i ∈ Finset.range m, (frobField^i) (b : L) = 1 :=
    normalized_orbit_product_one D t ht hd hq hF Ψ S hcycle hdiv B hB hV
  obtain ⟨v,hv⟩ := exists_cyclic_div frobField m Module.finrank_pos
    (CoefficientFrobenius.scheduled_orderOf E F Q) b hb
  have hv' : frobField (v : L) = (b : L) * (v : L) := (div_eq_iff v.ne_zero).mp hv
  have ha : frobField (a : L) = σ (b : L) / (b : L) * (a : L) :=
    (div_eq_iff a.ne_zero).mp hc
  have hfσ (x : L) : frobField (σ x) = σ (frobField x) := by
    let fr := FiniteField.frobeniusAlgHom K E
    have hz : fr D.zeta = D.zeta := by
      rw [← hz₀]
      exact fr.commutes z₀
    exact DFunLike.congr_fun
      (CoefficientFrobenius.commutes_deck E F Q fr D.zeta D.zeta_pow_eq_one hz) x
  have hsV : σ (v : L) ≠ 0 := (map_ne_zero σ).mpr v.ne_zero
  have hsB : σ (b : L) ≠ 0 := (map_ne_zero σ).mpr b.ne_zero
  refine ⟨v,hv,div_ne_zero (mul_ne_zero a.ne_zero v.ne_zero) hsV,?_,?_⟩
  · rw [map_div₀,map_mul,hfσ,hv',ha,map_mul]
    field_simp [hsV,hsB,b.ne_zero]
  · have hn : Algebra.norm (RatFunc E) (v : L) ≠ 0 :=
      Algebra.norm_ne_zero_iff.mpr v.ne_zero
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,Algebra.norm_eq_of_algEquiv,map_mul]
    exact mul_inv_cancel_right₀ hn _

/-- Compose with the same marked normalization and divisor correction,
without selecting any alternative B. The global cycle, divisor
naturality, fixed input, and principal difference are still premises. -/
theorem correct_from_marked
    (hd : 0 < d) (hq : ((Q : ℕ) : E) ≠ 0) (hsep : (F₀).Separable)
    (z₀ : K) (hz₀ : φ z₀ = D.zeta) (Ψ : V →+ V)
    (U S : V) (a b : Lˣ) (w : ℤ) (u : Rˣ)
    (ha : (a : L) = j (u : R) * (j (branchY F₀ Q t₀ hp))^w)
    (hdiva : divD a = U + coverPrincipalFinsuppDeck D S - S)
    (hdivb : divD b = Ψ S - S)
    (hdiv : ∀ a : Lˣ, divD (Units.map (frobField).toMonoidHom a) = Ψ (divD a))
    (hcycle : (Ψ^[m]) S = S) (hfixU : Ψ U = U)
    (hdeckS : Ψ (coverPrincipalFinsuppDeck D S) = coverPrincipalFinsuppDeck D (Ψ S))
    (hmark : Ψ S (.inl (markedAffineCenter (q := Q) hsep t₀ ht)) =
      S (.inl (markedAffineCenter (q := Q) hsep t₀ ht)))
    (N : RatFunc E) (hn : Algebra.norm (RatFunc E) (j (u : R)) = N)
    (hden : N.denom.eval t₀ ≠ 0) (hN : N.num.eval t₀ / N.denom.eval t₀ = 1) :
    ∃ (B : Rˣ) (v : Lˣ), ρ (B : R) = 1 ∧
      divD (Units.map (j).toMonoidHom B) = divD b ∧
      frobField (a : L) / (a : L) = σ (j (B : R)) / j (B : R) ∧
      frobField (v : L) / (v : L) = j (B : R) ∧
      let a' := (a : L) * (v : L) / σ (v : L)
      a' ≠ 0 ∧ frobField a' = a' ∧
        Algebra.norm (RatFunc E) a' = Algebra.norm (RatFunc E) (a : L) := by
  obtain ⟨B,hB,hV,hC⟩ := MarkedNormCocycle.normalized_cocycle D t ht hd hq hsep
    z₀ hz₀ Ψ U S a b w u ha hdiva hdivb (hdiv a) hfixU hdeckS hmark N hn hden hN
  obtain ⟨v,hv,hfin⟩ := correct_of_normalized D t ht hd hq hsep.squarefree z₀ hz₀ Ψ S
    hcycle hdiv a B hB (hV.trans hdivb) hC
  exact ⟨B,v,hB,hV,hC,hv,hfin⟩

end
end PrimeFieldFactorization.RiemannRoch.MarkedNormOrbit
