module

public import FactorizationAlgebra.CyclicCoverNormalization
public import Mathlib.Tactic.Abel

@[expose] public section

open scoped BigOperators

namespace PrimeFieldFactorization.PrincipalCircuit

variable {G U : Type*} [CommGroup G] [CommGroup U]
variable {D : Type*} [AddCommGroup D]

/-- The order map is an actual marked coordinate of the divisor map; the unit
equation links the same function to its leading unit in the mark localization. -/
structure MarkNode (divisor : G →* Multiplicative D) (order : D →+ ℤ)
    (liftUnit : U →* G) (y : G) where
  value : G
  exponent : ℤ
  lead : U
  expansion : value = y ^ exponent * liftUnit lead
  authentic : order (Multiplicative.toAdd (divisor value)) = exponent

variable {divisor : G →* Multiplicative D} {order : D →+ ℤ}
variable {liftUnit : U →* G} {y : G}

def MarkNode.mul (a b : MarkNode divisor order liftUnit y) :
    MarkNode divisor order liftUnit y where
  value := a.value * b.value
  exponent := a.exponent + b.exponent
  lead := a.lead * b.lead
  expansion := by
    rw [a.expansion, b.expansion, map_mul, zpow_add]
    ac_rfl
  authentic := by
    rw [map_mul]
    change order (Multiplicative.toAdd (divisor a.value) +
      Multiplicative.toAdd (divisor b.value)) = _
    rw [map_add, a.authentic, b.authentic]

def MarkNode.inv (a : MarkNode divisor order liftUnit y) :
    MarkNode divisor order liftUnit y where
  value := a.value⁻¹
  exponent := -a.exponent
  lead := a.lead⁻¹
  expansion := by rw [a.expansion, map_inv, zpow_neg, mul_inv_rev, mul_comm]
  authentic := by
    rw [map_inv]
    change order (-Multiplicative.toAdd (divisor a.value)) = _
    rw [map_neg, a.authentic]

/-- A fixed-mark automorphism acts on a pole by a *negative* power of κ.
The hypotheses are the actual local lift and marked divisor compatibility. -/
def MarkNode.move (a : MarkNode divisor order liftUnit y)
    (σ : G →* G) (σu : U →* U) (κ : U)
    (hy : σ y = y * liftUnit κ)
    (hl : ∀ u, σ (liftUnit u) = liftUnit (σu u))
    (hm : ∀ g, order (Multiplicative.toAdd (divisor (σ g))) =
       order (Multiplicative.toAdd (divisor g))) :
    MarkNode divisor order liftUnit y where
  value := σ a.value
  exponent := a.exponent
  lead := κ ^ a.exponent * σu a.lead
  expansion := by
    rw [a.expansion, map_mul, map_zpow, hy, hl, mul_zpow, map_mul, map_zpow, mul_assoc]
  authentic := by rw [hm, a.authentic]

/-- At the final regular mark the inherited local-unit residue really is
the value of the original circuit, not substitution into individual poles. -/
theorem MarkNode.value_from_zero_order (a : MarkNode divisor order liftUnit y)
    (h : order (Multiplicative.toAdd (divisor a.value)) = 0) :
    a.exponent = 0 ∧ a.value = liftUnit a.lead := by
  have he := a.authentic.symm.trans h
  refine ⟨he,?_⟩
  rw [a.expansion, he, zpow_zero, one_mul]

/-- The principal function at the last successful test:
C is the correction Wred = W + div C, B is the further correction in
Zred = (λD − Wred) + div B, and g is the nonzero RR-section of L(Zred). -/
def principalCorrection (C B g : G) : G := C * (B * g)⁻¹

theorem principal_correction_same_divisor (divisor : G →* Multiplicative D)
    (lambdaD W Wred Zred : D) (C B g : G)
    (hW : Wred = W + Multiplicative.toAdd (divisor C))
    (hZ : Zred = lambdaD - Wred + Multiplicative.toAdd (divisor B))
    (hg : Multiplicative.toAdd (divisor g) = -Zred) :
    Multiplicative.toAdd (divisor (principalCorrection C B g)) = lambdaD - W := by
  have hh : divisor (principalCorrection C B g) =
      divisor C * (divisor B * divisor g)⁻¹ := by simp [principalCorrection]
  rw [hh]
  change Multiplicative.toAdd (divisor C) +
    -(Multiplicative.toAdd (divisor B) + Multiplicative.toAdd (divisor g)) = _
  rw [hg, hZ, hW]
  abel

/-- Two multiplication gates and one inversion, sharing the retained
corrections. Acceptance here uses the actual divisor equalities. -/
def principalNode (C B g : MarkNode divisor order liftUnit y) :
    MarkNode divisor order liftUnit y := C.mul (B.mul g).inv

theorem principal_node_same_divisor_at_mark
    (C B g : MarkNode divisor order liftUnit y)
    (lambdaD W Wred Zred : D)
    (hW : Wred = W + Multiplicative.toAdd (divisor C.value))
    (hZ : Zred = lambdaD - Wred + Multiplicative.toAdd (divisor B.value))
    (hg : Multiplicative.toAdd (divisor g.value) = -Zred)
    (hmark : order (lambdaD - W) = 0) :
    let h := principalNode C B g
    Multiplicative.toAdd (divisor h.value) = lambdaD - W ∧
      h.exponent = 0 ∧ h.value = liftUnit h.lead := by
  let h := principalNode C B g
  have he : Multiplicative.toAdd (divisor h.value) = lambdaD - W :=
    principal_correction_same_divisor divisor _ _ _ _ _ _ _ hW hZ hg
  exact ⟨he, h.value_from_zero_order (he ▸ hmark)⟩

/-- The arithmetic payload seen by one fixed ramification mark: signed
order and a nonzero leading residue. In particular σ uses the old order. -/
theorem move_residue_formula {K : Type*} [Field K] (residue : U →* Kˣ)
    (a : MarkNode divisor order liftUnit y)
    (σ : G →* G) (σu : U →* U) (κ : U)
    (hy : σ y = y * liftUnit κ)
    (hl : ∀ u, σ (liftUnit u) = liftUnit (σu u))
    (hm : ∀ g, order (Multiplicative.toAdd (divisor (σ g))) =
       order (Multiplicative.toAdd (divisor g)))
    (hr : ∀ u, residue (σu u) = residue u) :
    residue (a.move σ σu κ hy hl hm).lead =
      residue κ ^ a.exponent * residue a.lead := by
  change residue (κ ^ a.exponent * σu a.lead) = _
  rw [map_mul, map_zpow, hr]

/-- At the public S2 test the mark is fixed by σ and W is at infinity;
hence the corrected function is regular and nonzero at the original mark. -/
theorem principal_node_fixed_ramification
    (C B g : MarkNode divisor order liftUnit y)
    (D₀ sigmaD W Wred Zred : D)
    (hW : Wred = W + Multiplicative.toAdd (divisor C.value))
    (hZ : Zred = (D₀ - sigmaD) - Wred + Multiplicative.toAdd (divisor B.value))
    (hg : Multiplicative.toAdd (divisor g.value) = -Zred)
    (hfix : order sigmaD = order D₀) (hinf : order W = 0) :
    let h := principalNode C B g
    Multiplicative.toAdd (divisor h.value) = D₀ - sigmaD - W ∧
      h.exponent = 0 ∧ h.value = liftUnit h.lead := by
  apply principal_node_same_divisor_at_mark C B g _ W Wred Zred hW hZ hg
  rw [map_sub, map_sub, hfix, hinf, sub_self, sub_zero]

open FactorizationAlgebra.CyclicCoverMarks in
/-- Literal marked-fraction interface consumed by the row adapter, at one
point. This theorem gives local existence, not a simultaneous bounded
polynomial representation in all marks. -/
theorem zero_order_node_to_local_fraction {A K L : Type*}
    [CommRing A] [Field K] [Field L] (f : A →+* K) (e : MarkLocal f →+* L)
    (divisor : Lˣ →* Multiplicative D) (order : D →+ ℤ) (y : Lˣ)
    (a : MarkNode divisor order (Units.map e.toMonoidHom) y)
    (h : order (Multiplicative.toAdd (divisor a.value)) = 0) :
    ∃ (N : A) (B : markDenominators f), f N ≠ 0 ∧
      e (IsLocalization.mk' (MarkLocal f) N B) = (a.value : L) ∧
      localResidue f (IsLocalization.mk' (MarkLocal f) N B) =
        localResidue f (a.lead : MarkLocal f) := by
  obtain ⟨_, hv⟩ := a.value_from_zero_order h
  obtain ⟨N,B,hNB⟩ := IsLocalization.exists_mk'_eq (markDenominators f) (a.lead : MarkLocal f)
  refine ⟨N,B,?_,?_,congrArg (localResidue f) hNB⟩
  · intro hn
    have hu := (localResidue_ne_zero_iff_unit f (a.lead : MarkLocal f)).mpr a.lead.isUnit
    rw [← hNB, localResidue_fraction, hn, zero_div] at hu
    exact hu rfl
  · rw [hNB, hv]
    rfl

/-- The nonzero degree-zero RR reply represents the negative divisor if
its actual effective remainder has degree zero. Index I is a finite
support containing all the terms, not an enumerated set of roots. -/
theorem effective_degree_zero_forces_principal
    {I : Type*} [Fintype I] (w : I → ℕ) (hw : ∀ i, 0 < w i)
    (Z divg : I → ℤ) (heff : ∀ i, 0 ≤ Z i + divg i)
    (hdeg : ∑ i, (w i : ℤ) * (Z i + divg i) = 0) : divg = -Z := by
  funext i
  have hn (j : I) : 0 ≤ (w j : ℤ) * (Z j + divg j) :=
    mul_nonneg (Int.natCast_nonneg _) (heff j)
  have hl := Finset.single_le_sum (f := fun j => (w j : ℤ) * (Z j + divg j))
    (fun j (_ : j ∈ Finset.univ) => hn j) (Finset.mem_univ i)
  rw [hdeg] at hl
  have h0 := le_antisymm hl (hn i)
  have hp : (w i : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hw i))
  have hi := (mul_eq_zero.mp h0).resolve_left hp
  change divg i = - Z i
  omega

end PrimeFieldFactorization.PrincipalCircuit

