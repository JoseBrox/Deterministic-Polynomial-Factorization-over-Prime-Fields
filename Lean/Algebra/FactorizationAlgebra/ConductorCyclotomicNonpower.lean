import FactorizationAlgebra.ConductorHomogeneousNonpower
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different

namespace PrimeFieldFactorization.ConductorCyclotomicNonpower

open Polynomial IntermediateField
open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorAdmissibleClass
  ConductorInputSite ConductorTorsionBasis ConductorTorsionPackets ConductorWitnessTransfer
  ConductorAdaptiveCalibration ConductorBetaFirst ConductorAffineOffsets ConductorGaussReduce
  ConductorAffineRadicand
open SharedCMWitness (discriminantSize)

noncomputable section

/-- A root of the given prime binomial in an abelian extension containing
the rth roots of unity would put a primitive root in its degree-r subfield.
Its degree then divides r but is strictly less than r. -/
theorem nonpower_in_abelian {K N : Type*} [Field K] [CharZero K] [Field N] [Algebra K N]
    [IsAbelianGalois K N] {r : ℕ} (hr : r.Prime) {β : K}
    (hβ : ∀ b : K, β ≠ b ^ r) (hK : ∀ ζ : K, ¬ IsPrimitiveRoot ζ r)
    {ζ : N} (hζ : IsPrimitiveRoot ζ r) : ∀ b : N, algebraMap K N β ≠ b ^ r := by
  intro b hb
  let f : K[X] := X ^ r - C β
  have hirr : Irreducible f :=
    irreducible_X_pow_sub_C_of_prime hr (fun c h => hβ c h.symm)
  have heval : aeval b f = 0 := by simp [f, ← hb]
  have hM : minpoly K b = f :=
    (minpoly.eq_of_irreducible_of_monic hirr heval (monic_X_pow_sub_C β hr.ne_zero)).symm
  have hbInt : IsIntegral K b := ⟨f, monic_X_pow_sub_C β hr.ne_zero, heval⟩
  let L : IntermediateField K N := K⟮b⟯
  have hL : Module.finrank K L = r := by
    rw [IntermediateField.adjoin.finrank hbInt, hM]
    exact natDegree_X_pow_sub_C β
  let _ : IsAbelianGalois K L := IsAbelianGalois.tower_bot K L N
  let bL : L := ⟨b, mem_adjoin_simple_self K b⟩
  have hML : minpoly K bL = f := by
    rw [← hM]
    exact (minpoly.algHom_eq L.val L.val.injective bL).symm
  have hsplit : (f.map (algebraMap K L)).Splits := by
    rw [← hML]
    exact IsGalois.splits K bL
  have hroot : ((f.map (algebraMap K L)).map L.val).IsRoot (b * ζ) := by
    rw [Polynomial.map_map]
    change (f.map (algebraMap K N)).IsRoot (b * ζ)
    simp [Polynomial.IsRoot.def, f, mul_pow, hζ.pow_eq_one, hb]
  obtain ⟨c,hc⟩ := hsplit.mem_range_of_isRoot (Polynomial.map_ne_zero hirr.ne_zero) hroot
  have hSecond : b * ζ ∈ L := by
    rw [← hc]
    exact c.property
  have hb0 : b ≠ 0 := by
    intro hz
    have hβ0 : β = 0 := (algebraMap K N).injective (by simpa [hz, hr.ne_zero] using hb)
    exact hβ 0 (by rw [hβ0, zero_pow hr.ne_zero])
  have hζL : ζ ∈ L := by
    have hh := L.mul_mem (L.inv_mem bL.property) hSecond
    change b⁻¹ * (b * ζ) ∈ L at hh
    rwa [← mul_assoc, inv_mul_cancel₀ hb0, one_mul] at hh
  let ζL : L := ⟨ζ,hζL⟩
  have hζL' : IsPrimitiveRoot ζL r := hζ.of_map_of_injective L.val.injective
  have hi : IsIntegral K ζL := (hζL'.isIntegral hr.pos).tower_top
  have hdvd : (minpoly K ζL).natDegree ∣ r := hL ▸ minpoly.degree_dvd hi
  have hcycl : aeval ζL (cyclotomic r K) = 0 :=
    by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← IsRoot.def]
      exact (isRoot_cyclotomic_iff_charZero hr.pos).2 hζL'
  have hlt : (minpoly K ζL).natDegree < r := by
    calc
      _ ≤ (cyclotomic r K).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd K ζL hcycl) (cyclotomic_ne_zero r K)
      _ = r - 1 := by rw [natDegree_cyclotomic, Nat.totient_prime hr]
      _ < r := Nat.sub_lt hr.pos Nat.one_pos
  have hone : (minpoly K ζL).natDegree = 1 := by
    by_contra hn
    have := (hr.dvd_iff_eq hn).mp hdvd
    omega
  have hmin : minpoly K ζL = minpoly K ζ := (minpoly.algHom_eq L.val L.val.injective ζL).symm
  have hzbot : ζ ∈ (⊥ : IntermediateField K N) :=
    finrank_adjoin_simple_eq_one_iff.mp
      (by rw [IntermediateField.adjoin.finrank ((hζ.isIntegral hr.pos).tower_top), ← hmin, hone])
  obtain ⟨u,hu⟩ := IntermediateField.mem_bot.mp hzbot
  exact hK u ((show IsPrimitiveRoot (algebraMap K N u) r from hu.symm ▸ hζ).of_map_of_injective
    (algebraMap K N).injective)

/-- The actual quadratic CM model has no primitive root of odd prime order.
In degree two the only remaining order would be three; its subfield
discriminant would then force three to divide the actual scan discriminant. -/
theorem rawCM_no_primitive {a r : ℕ} [Fact a.Prime] (ha : 3 < a)
    (hr : r.Prime) (hr2 : 2 < r) (ζ : RawCM a) : ¬ IsPrimitiveRoot ζ r := by
  intro hζ
  let _ : NeZero r := ⟨hr.ne_zero⟩
  let L : IntermediateField ℚ (RawCM a) := ℚ⟮ζ⟯
  let _ : IsCyclotomicExtension {r} ℚ L := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hL : Module.finrank ℚ L = r - 1 := by
    rw [IsCyclotomicExtension.Rat.finrank r L, Nat.totient_prime hr]
  have hd := (minpoly.degree_dvd ((hζ.isIntegral hr.pos).tower_top : IsIntegral ℚ ζ))
  rw [← IntermediateField.adjoin.finrank ((hζ.isIntegral hr.pos).tower_top : IsIntegral ℚ ζ)] at hd
  change Module.finrank ℚ L ∣ Module.finrank ℚ (RawCM a) at hd
  rw [hL, QuadraticAlgebra.finrank_eq_two] at hd
  have hle : r - 1 ≤ 2 := Nat.le_of_dvd (by decide) hd
  have heq : r = 3 := by omega
  subst r
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  let _ : NumberField L := IsCyclotomicExtension.numberField {3} ℚ L
  have hdL : NumberField.discr L = -3 := by
    have h := IsCyclotomicExtension.Rat.discr_prime 3 L
    norm_num at h ⊢
    exact h
  have hdK : NumberField.discr L ∣ NumberField.discr (RawCM a) :=
    NumberField.discr_dvd_discr L (RawCM a)
  rw [hdL, cmFieldDiscriminant a ha] at hdK
  have h3 : 3 ∣ discriminantSize a := by
    have hz : (3 : ℤ) ∣ (discriminantSize a : ℤ) := by simpa using hdK
    exact_mod_cast hz
  have h3a : 3 ∣ a := by
    unfold discriminantSize at h3
    split at h3
    · exact h3
    · exact ((show Nat.Prime 3 by decide).dvd_mul.mp h3).resolve_left (by decide)
  have h3eq := ((Fact.out : a.Prime).dvd_iff_eq (by decide : 3 ≠ 1)).mp h3a
  omega

variable {a : ℕ} [Fact a.Prime]

/-- The specified single cyclotomic line is generated over RawCM by a primitive
r²-root, whose rth power is the primitive rth root used in the proof. -/
theorem primitive_cyclotomic_line (r : ℕ) (hr : r.Prime) :
    ∃ τ : CyclotomicField (r*r) (RawCM a), IsPrimitiveRoot τ (r*r) ∧
      IsPrimitiveRoot (τ ^ r) r ∧
      IntermediateField.adjoin (RawCM a) {τ} = ⊤ := by
  let _ : NeZero (r*r) := ⟨mul_ne_zero hr.ne_zero hr.ne_zero⟩
  let _ : NeZero ((r*r : ℕ) : RawCM a) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  obtain ⟨τ,hτ⟩ := (CyclotomicField.isCyclotomicExtension (r*r) (RawCM a)).exists_isPrimitiveRoot
    (n := r*r) (by simp) (NeZero.ne _)
  refine ⟨τ, hτ, hτ.pow (Nat.mul_pos hr.pos hr.pos) rfl, ?_⟩
  rw [← IntermediateField.toSubalgebra_inj,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (hτ.isIntegral (Nat.mul_pos hr.pos hr.pos)).tower_top.isAlgebraic,
    IntermediateField.top_toSubalgebra]
  exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hτ

/-- The literal beta binomial, not a substitute representative, is irreducible
over the actual larger r²-cyclotomic field. This is purely algebraic. -/
theorem irreducible_in_cyclotomic (ha : 3 < a) {r : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (β : RawCM a) (hβ : ∀ b : RawCM a, β ≠ b ^ r) :
    Irreducible (X ^ r - C (algebraMap (RawCM a) (CyclotomicField (r*r) (RawCM a)) β)) := by
  let _ : NeZero ((r*r : ℕ) : RawCM a) := ⟨Nat.cast_ne_zero.mpr (mul_ne_zero hr.ne_zero hr.ne_zero)⟩
  let _ : IsAbelianGalois (RawCM a) (CyclotomicField (r*r) (RawCM a)) :=
    IsCyclotomicExtension.isAbelianGalois {r*r} (RawCM a) _
  obtain ⟨τ,_,hτ,_⟩ := primitive_cyclotomic_line (a := a) r hr
  exact irreducible_X_pow_sub_C_of_prime hr
    (fun b h => nonpower_in_abelian hr hβ (rawCM_no_primitive ha hr hr2) hτ b h.symm)

/-- The actual nonzero reduced coordinate packet of the reached calibration
yields the same irreducible binomial after cyclotomic base change. -/
theorem reached_homogeneous (ha : 3 < a) (d : ConductorScan.Data) [Fact d.r.Prime]
    (hr : 2 < d.r) (es : List Entry) (st : State a) (he : basisPackets a d.r = some (st,es))
    (bound : Nat) (s : CalState) (reach : Reachable a d es bound s) (v : Vector)
    (hv : nextVector es.length s = some v) :
    Irreducible (X ^ d.r - C (algebraMap (RawCM a) (CyclotomicField (d.r*d.r) (RawCM a))
      (globalBeta ha (packet es v)))) :=
  irreducible_in_cyclotomic ha Fact.out hr _
    (ConductorHomogeneousNonpower.reached_nonpower ha d hr es st he bound s reach v hv).2

/-- The actual successful protected solve yields its own literal affine
packet, with no change of the represented scalar in the binomial. -/
theorem reached_affine (ha : 3 < a) (d : ConductorScan.Data)
    [Fact d.p.Prime] [Fact d.r.Prime] (hr : 2 < d.r) (hD : d.D = discriminantSize a)
    (bound u : Nat) (hs : rootFlag a d.p u = true)
    (f : Form) (w : QuadraticConductorBatch.IntPair) (st : State a) (es : List Entry)
    (hb : admissibleBeta a d.p u d.r = some (f,[(w,1)]))
    (he : basisPackets a d.r = some (st,es))
    (s : CalState) (hCal : calibrate a (protectedData a bound (actualWords w es) d) es bound = some s)
    (sol : Solution) (hSol : solvePrepared a d.r es s f w = some sol) :
    Irreducible (X ^ d.r - C (algebraMap (RawCM a) (CyclotomicField (d.r*d.r) (RawCM a))
      (globalBeta ha sol.fixed))) :=
  irreducible_in_cyclotomic ha Fact.out hr _
    (ConductorAffineRadicand.reached_affine ha d (by omega) hD bound u hs f w st es
      hb he s hCal sol hSol).2.2.not_power

end
end PrimeFieldFactorization.ConductorCyclotomicNonpower
