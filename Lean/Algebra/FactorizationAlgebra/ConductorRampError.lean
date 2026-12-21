import FactorizationAlgebra.ConductorSignedAnnulus

namespace PrimeFieldFactorization.ConductorRampError

open NumberField ConductorAnnularError ConductorCompositumSieve ConductorPrimePowerRegroup
  ConductorSignedAnnulus ConductorRecoveredSite
open scoped NumberField

noncomputable section

/-- Error allowances at the three literal endpoints of the tent. -/
structure ErrorTriple where
  full : ℝ
  threeQuarter : ℝ
  half : ℝ

/-- The arithmetic combination in the finite ramp identity. -/
def threeRamp (X u v w : ℝ) : ℝ := (u - 2*v + w)/X

/-- Error propagation through the exact coefficients 1, −2, 1. -/
def rampErrorBudget (X : ℝ) (e : ErrorTriple) : ℝ :=
  (e.full + 2*e.threeQuarter + e.half)/X

/-- Three individual bounds suffice, with the exact quadratic main term.
The statement here is only real arithmetic. -/
theorem threeRamp_abs_error {X : ℝ} (hX : 0 < X) (u v w : ℝ) (e : ErrorTriple)
    (hu : |u-X^2/2| ≤ e.full)
    (hv : |v-(3/4*X)^2/2| ≤ e.threeQuarter)
    (hw : |w-(1/2*X)^2/2| ≤ e.half) :
    |threeRamp X u v w-X/16| ≤ rampErrorBudget X e := by
  have he : threeRamp X u v w-X/16 =
      ((u-X^2/2) - 2*(v-(3/4*X)^2/2) + (w-(1/2*X)^2/2))/X := by
    unfold threeRamp
    field_simp [hX.ne']
    ring
  rw [he, abs_div, abs_of_pos hX, rampErrorBudget]
  apply div_le_div_of_nonneg_right _ hX.le
  obtain ⟨hul,huu⟩ := abs_le.mp hu
  obtain ⟨hvl,hvu⟩ := abs_le.mp hv
  obtain ⟨hwl,hwu⟩ := abs_le.mp hw
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The explicitly supplied integrated Chebyshev error at a single real
argument, for the actual finite prime-power sum of L. -/
def IntegratedChebyshevErrorAt (L : Type*) [Field L] [NumberField L] (t ε : ℝ) : Prop :=
  |integralChebyshev L t-t^2/2| ≤ ε

/-- Exactly the three input inequalities used for L, not a global estimate. -/
def EndpointErrors (L : Type*) [Field L] [NumberField L] (X : ℝ) (e : ErrorTriple) : Prop :=
  IntegratedChebyshevErrorAt L X e.full ∧
  IntegratedChebyshevErrorAt L (3/4*X) e.threeQuarter ∧
  IntegratedChebyshevErrorAt L (1/2*X) e.half

/-- The actual finite tent inherits the bound from precisely those three
input inequalities, via the existing exact integrated identity. -/
theorem tent_abs_error (L : Type*) [Field L] [NumberField L] (X : Nat) (hX : 0 < X)
    (e : ErrorTriple) (he : EndpointErrors L X e) :
    |tentChebyshev L X-(X : ℝ)/16| ≤ rampErrorBudget X e := by
  have h := threeRamp_abs_error (show (0:ℝ) < X by exact_mod_cast hX)
    (integralChebyshev L X) (integralChebyshev L (3/4*(X : ℝ)))
    (integralChebyshev L (1/2*(X : ℝ))) e he.1 he.2.1 he.2.2
  unfold threeRamp at h
  rwa [integralChebyshev_tent L X hX] at h

/-- Each component belongs to the correspondingly named actual field. -/
structure FourErrors where
  base : ErrorTriple
  radical : ErrorTriple
  cyclotomic : ErrorTriple
  ambient : ErrorTriple

/-- Main term for the degree-normalized signed combination 1,−1/r,−1/r,1/r². -/
def signedMain (X r : ℝ) : ℝ := X*(1-1/r)^2/16

/-- The propagated error at those same signed normalizations. -/
def signedErrorBudget (X r : ℝ) (e : FourErrors) : ℝ :=
  rampErrorBudget X e.base + rampErrorBudget X e.radical/r +
    rampErrorBudget X e.cyclotomic/r + rampErrorBudget X e.ambient/r^2

/-- The lower estimate uses lower endpoints for the two positive signs
and upper endpoints for the two negative signs. -/
theorem signed_lower_of_four_bounds (X : ℝ) {r : ℝ} (hr : 0 < r)
    (uE uM uN uF : ℝ) (e : FourErrors)
    (hE : |uE-X/16| ≤ rampErrorBudget X e.base)
    (hM : |uM-X/16| ≤ rampErrorBudget X e.radical)
    (hN : |uN-X/16| ≤ rampErrorBudget X e.cyclotomic)
    (hF : |uF-X/16| ≤ rampErrorBudget X e.ambient) :
    signedMain X r - signedErrorBudget X r e ≤ uE-uM/r-uN/r+uF/r^2 := by
  have hmain : signedMain X r = X/16-(X/16)/r-(X/16)/r+(X/16)/r^2 := by
    unfold signedMain
    field_simp [hr.ne']
    ring
  have hhE := (abs_le.mp hE).1
  have hhM := div_le_div_of_nonneg_right (abs_le.mp hM).2 hr.le
  have hhN := div_le_div_of_nonneg_right (abs_le.mp hN).2 hr.le
  have hhF := div_le_div_of_nonneg_right (abs_le.mp hF).1 (sq_nonneg r)
  rw [sub_div] at hhM hhN hhF
  rw [neg_div] at hhF
  rw [hmain, signedErrorBudget]
  linarith

section Actual

open ConductorCMOrder ConductorAffineRadicand ConductorActualCompositum
open SharedCMWitness (discriminantSize)

variable {a r : Nat} [Fact a.Prime]
variable (β : RawCM a) [Fact (Irreducible (radicalPolynomial β r))]

/-- The only estimate input: twelve explicitly supplied finite
inequalities, at the three points in each of the four carried fields. -/
def CarriedEndpointErrors (hr : r.Prime) (τ : Large a r) (X : Nat) (e : FourErrors) : Prop :=
  let _ : NumberField (Large a r) := large_numberField hr
  let _ : NumberField (Ambient β r) := ambient_numberField β hr
  EndpointErrors (Base τ) X e.base ∧ EndpointErrors (Radical τ β) X e.radical ∧
    EndpointErrors (Large a r) X e.cyclotomic ∧ EndpointErrors (Ambient β r) X e.ambient

/-- Apply the exact ramp identities to the actual carried fields and
their verified relative degrees. No theorem supplies the input errors. -/
theorem carried_signed_lower (hr : r.Prime) {τ : Large a r} (h : TowerReceipt β τ)
    (X : Nat) (hX : 0 < X) (e : FourErrors) (he : CarriedEndpointErrors β hr τ X e) :
    let E := Base τ
    let M := Radical τ β
    let N := Large a r
    let F := Ambient β r
    let _ : NumberField N := large_numberField hr
    let _ : NumberField F := ambient_numberField β hr
    let _ : IsGalois E M := h.radical_galois
    let _ : IsGalois E N := h.cyclotomic_galois
    let _ : IsGalois E F := h.ambient_galois
    signedMain X r - signedErrorBudget X r e ≤ signedTentMass E M N F X := by
  dsimp only
  let E := Base τ
  let M := Radical τ β
  let N := Large a r
  let F := Ambient β r
  let _ : NumberField N := large_numberField hr
  let _ : NumberField F := ambient_numberField β hr
  let _ : IsGalois E M := h.radical_galois
  let _ : IsGalois E N := h.cyclotomic_galois
  let _ : IsGalois E F := h.ambient_galois
  obtain ⟨heE,heM,heN,heF⟩ := he
  have hcast : ((r*r : Nat) : ℝ) = (r : ℝ)^2 := by simp only [Nat.cast_mul, pow_two]
  simp only [signedTentMass, h.radical_degree, h.cyclotomic_degree, h.ambient_degree, hcast]
  exact signed_lower_of_four_bounds X (show (0:ℝ) < r by exact_mod_cast hr.pos)
    (tentChebyshev E X) (tentChebyshev M X) (tentChebyshev N X) (tentChebyshev F X) e
    (tent_abs_error E X hX _ heE) (tent_abs_error M X hX _ heM)
    (tent_abs_error N X hX _ heN) (tent_abs_error F X hX _ heF)

/-- If the supplied three-point error bounds leave strictly more mass
than the verified discard budget, the existing finite selector supplies
a positive retained row and its actual oriented site. This is not a
uniform cutoff or a completion of the original witness predicate. -/
theorem carried_positive_site_of_errors (ha : 3 < a) (hr : r.Prime) {τ : Large a r}
    (h : TowerReceipt β τ) (X : Nat) (hX : 0 < X) (e : FourErrors)
    (he : CarriedEndpointErrors β hr τ X e) (S : Finset Nat) (hS : ∀ q ∈ S, q.Prime)
    (hOff : ∀ q, q.Prime → (q ∣ discriminantSize a ∨ q = r) → q ∈ S)
    (hstrict : discardBudget (Base τ) X S (1/2) < signedMain X r - signedErrorBudget X r e) :
    let E := Base τ
    let M := Radical τ β
    let N := Large a r
    let F := Ambient β r
    let _ : NumberField N := large_numberField hr
    let _ : NumberField F := ambient_numberField β hr
    let _ : IsGalois E M := h.radical_galois
    let _ : IsGalois E N := h.cyclotomic_galois
    let _ : IsGalois E F := h.ambient_galois
    ∃ (Q : Place E) (hQ : Q.asIdeal.inertiaDeg ℤ = 1),
      (Q,1) ∈ normAnnulus E X ∧ rationalPrimeBelow E Q ∉ S ∧
      0 < signedWeight E M N F X (Q,1) ∧
      Nonempty (RecoveredSite ha hr h.primitive Q (q := rationalPrimeBelow E Q) rfl hQ) :=
  carried_positive_site β ha hr h X S hS hOff
    (hstrict.trans_le (carried_signed_lower β hr h X hX e he))

end Actual

end

end PrimeFieldFactorization.ConductorRampError
