module

public import FactorizationAlgebra.BranchWeightFuel
public import FactorizationAlgebra.CyclicCoverPrincipalNorm

@[expose] public section

open scoped Polynomial
open Polynomial WithZero IsDedekindDomain PrimeFieldFactorization

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

variable {K : Type} [Field K]
variable (F : K[X]) (q : ℕ) [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

/-- At the original mark, the same Hilbert–90 witness may have a pole.
Its signed order enters with a minus in the phase, because the stored
field identity is b/σ(b)=h/γ. The value on the left is literal h(P)/γ. -/
theorem branchS2_signed_phase (ζ γ : K) (hζ : ζ ^ q = 1) (hγ : γ ≠ 0)
    (t : K) (ht : F.IsRoot t) (hsep : F.Separable)
    (h b : CoverFunctionField F q) (hb : b ≠ 0)
    (hcob : b / coverKummerGenerator F q ζ hζ b =
      h / algebraMap (RatFunc K) (CoverFunctionField F q) (coverConstant γ))
    (u : (BranchRing F q t (branchRootProof F q t ht))ˣ)
    (hu : h = branchFieldMap F q t (branchRootProof F q t ht) u) :
    ∃ (m : ℤ),
      stripMarkValuation F q hsep t ht b = exp (-m) ∧
      localResidue (branchEval F q t (branchRootProof F q t ht)) (u : BranchRing F q t _) / γ =
        ζ ^ (-m) := by
  let hp := branchRootProof F q t ht
  let R := BranchRing F q t hp
  let e := branchFieldMap F q t hp
  let ρ := localResidue (branchEval F q t hp)
  let y := branchY F q t hp
  let c : K →+* R := (algebraMap (Chart F q) R).comp (algebraMap K (Chart F q))
  have hec : e (c γ) = algebraMap (RatFunc K) (CoverFunctionField F q) (coverConstant γ) := by
    change branchFieldMap F q t hp
      (algebraMap (Chart F q) R (AdjoinRoot.of _ (C γ))) = _
    rw [coverMarkFieldMap_on_chart, coverChartMap_of]
    rfl
  have hργ : ρ (c γ) = γ := by
    change localResidue _ (algebraMap (Chart F q) R (algebraMap K (Chart F q) γ)) = γ
    rw [localResidue_map]
    exact (evalPoint F q t 0 hp).commutes γ
  have hs := stripRootDerivative F hsep t ht
  obtain ⟨m,v,hv⟩ := branchSignedUnit_exists F q t hp ht hs b hb
  obtain ⟨w, hw, _, hρw⟩ := branchSignedUnit_deck F q t hp ht hs ζ hζ b m v hv
  change b = e v * e y ^ m at hv
  change coverKummerGenerator F q ζ hζ b = e w * e y ^ m at hw
  change ρ (w : R) = ζ ^ m * ρ (v : R) at hρw
  have hy : e y ≠ 0 := (map_ne_zero_iff e (branchFieldMap_injective F q t hp)).mpr
    (branchY_ne_zero F q t hp hs)
  have hew : e (w : R) ≠ 0 := (w.isUnit.map e).ne_zero
  have hc : e (c γ) ≠ 0 := by
    rw [hec]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) (CoverFunctionField F q)).injective).mpr
      ((map_ne_zero_iff _ (coverConstant (k := K)).injective).mpr hγ)
  have hh : e v / e w = e u / e (c γ) := by
    rw [hw, hv, hu, ← hec, mul_div_mul_right _ _ (zpow_ne_zero _ hy)] at hcob
    exact hcob
  have hprod : (v : R) * c γ = (u : R) * (w : R) := by
    apply branchFieldMap_injective F q t hp
    simpa only [map_mul] using (div_eq_div_iff hew hc).mp hh
  have hfield : ρ (v : R) * γ = ρ (u : R) * (ζ ^ m * ρ (v : R)) := by
    simpa only [map_mul, hργ, hρw] using congrArg ρ hprod
  have hvρ : ρ (v : R) ≠ 0 := (v.isUnit.map ρ).ne_zero
  have hz : ζ ≠ 0 := by
    intro hz
    rw [hz, zero_pow (NeZero.ne q)] at hζ
    exact zero_ne_one hζ
  refine ⟨m, (branchValuation_of_signedUnit F q t hp ht hs b m v hv).1, ?_⟩
  change ρ (u : R) / γ = ζ ^ (-m)
  rw [zpow_neg, div_eq_iff hγ, eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero _ hz)]
  apply mul_right_cancel₀ hvρ
  linear_combination -hfield


section Readout

variable [Fintype K] [DecidableEq K]

/-- Use the exact scheduled cardinality to form the inverse power. -/
def branchS2NormalizedAtCard (cardK : ℕ) (γ : K) (N D : K[X][X]) : MarkAlgebra F :=
  AdjoinRoot.mk F (N.coeff 0) * AdjoinRoot.mk F (D.coeff 0) ^ (cardK - 2) *
    AdjoinRoot.of F γ⁻¹

def branchS2Normalized (γ : K) (N D : K[X][X]) : MarkAlgebra F :=
  branchS2NormalizedAtCard F (Fintype.card K) γ N D

def branchS2PhaseMaskAtCard (cardK : ℕ) (ζ : K) (z : MarkAlgebra F) (j : Fin q) : MarkAlgebra F :=
  1 - (z - AdjoinRoot.of F (ζ ^ j.val)) ^ (cardK - 1)

def branchS2PhaseMask (ζ : K) (z : MarkAlgebra F) (j : Fin q) : MarkAlgebra F :=
  branchS2PhaseMaskAtCard F q (Fintype.card K) ζ z j

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem branchS2PhaseMask_specializes (ζ : K) (z : MarkAlgebra F) (j : Fin q)
    (t : K) (ht : F.IsRoot t) :
    markSpecialization F t ht (branchS2PhaseMask F q ζ z j) =
      if markSpecialization F t ht z = ζ ^ j.val then 1 else 0 := by
  have hc : Fintype.card K - 1 ≠ 0 := by have := Fintype.one_lt_card (α := K); omega
  have he : markSpecialization F t ht (AdjoinRoot.of F ζ) = ζ := by
    simp [markSpecialization]
  simp only [branchS2PhaseMask, branchS2PhaseMaskAtCard, map_sub, map_pow, map_one, he]
  split
  · rename_i h
    rw [h, sub_self, zero_pow hc, sub_zero]
  · rename_i h
    rw [FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.mpr h), sub_self]

/-- The S2 caller, with the early split preserved as its own exact outcome.
The regular case applies the existing valuation-plus-phase convolution
over the original one-variable mark algebra, not over a list of roots. -/
def callBranchS2 (ζ γ : K) (valuationMasks : Fin q → MarkAlgebra F) (N D : K[X][X]) :
    Option ((K[X] × K[X]) ⊕ (Fin q → MarkAlgebra F)) :=
  (branchWeightedRegularOrSplit F q N D).map fun
    | .split g c => .inl (g,c)
    | .regular A B => .inr
      (ramificationLabelTest valuationMasks (branchS2PhaseMask F q ζ (branchS2Normalized F γ A B)))

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- The caller really preserves the mixed-order split. On this exact
same-function representative h=1, gamma and the mask input are never read. -/
theorem callBranchS2_mixed_root_splits (hm : F.Monic) (hs : F.Splits)
    (hsep : F.Separable) (a b : K) (ha : F.IsRoot a) (hb : F.IsRoot b) (hba : b ≠ a)
    (ζ γ : K) (valuationMasks : Fin q → MarkAlgebra F) :
    let P : K[X][X] := C (X - C a)
    callBranchS2 F q ζ γ valuationMasks P P = some (.inl (X - C a,F /ₘ (X - C a))) ∧
      ProperSplit F (X - C a) (F /ₘ (X - C a)) := by
  let P : K[X][X] := C (X - C a)
  obtain ⟨he,hp⟩ := branchRegularOrSplit_mixed_root_splits F q hm hs hsep a b ha hb hba
    (branchRowWeight q P)
  refine ⟨?_,hp⟩
  unfold callBranchS2 branchWeightedRegularOrSplit
  rw [he]
  rfl

omit [DecidableEq K] in
theorem branchS2Normalized_specializes {h : CoverFunctionField F q}
    (γ : K) (N D : K[X][X]) (r : CommonBranchFraction F q h)
    (hN : r.numerator = branchChartMk F q N) (hD : r.denominator = branchChartMk F q D)
    (t : K) (ht : F.IsRoot t) :
    markSpecialization F t ht (branchS2Normalized F γ N D) =
      markSpecialization F t ht (commonBranchResidue F q r) / γ := by
  have he : markSpecialization F t ht (AdjoinRoot.of F γ⁻¹) = γ⁻¹ := by
    simp [markSpecialization]
  unfold branchS2Normalized branchS2NormalizedAtCard commonBranchResidue commonBranchInverse
  rw [hN,hD]
  simp only [branchChartMk, commonAffineMark_mk, map_mul, he, div_eq_mul_inv]

end Readout

section Caller

variable [Fintype K] [DecidableEq K]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- The genuine finite coefficient of the retained divisor at the original mark.
No local order or newly chosen divisor may replace this entry. -/
def branchS2DivisorCoeff (hsep : F.Separable) (D : SplitCoverDivisor F q)
    (t : K) (ht : F.IsRoot t) : ℤ :=
  D (Sum.inl (branchGlobalPlace F q t (branchRootProof F q t ht) ht
    (stripRootDerivative F hsep t ht)))

/-- The actual scalar-stage caller is total on the authenticated input.
The supplied common scalar is constrained by the norm of the same h.
The literal local value and the proof-only Hilbert–90 witness share that
h, not independently supplied labels or a separate function per mark. -/
theorem callBranchS2_exact
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (ζ γ : K) (hζ : IsPrimitiveRoot ζ q)
    (h : CoverFunctionField F q) (hh : h ≠ 0)
    (Div W : SplitCoverDivisor F q)
    (hW : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q), Sum.inl p ∉ W.support)
    (hdiv : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      coverAffinePrincipalCoeff F q h p =
        Div (Sum.inl p) -
        Div (Sum.inl (coverGaloisPlacePullback (A := K[X])
          (coverKummerGenerator F q ζ hζ.pow_eq_one) p)) -
        W (Sum.inl p))
    (hγ : Algebra.norm (RatFunc K) h = coverConstant (γ ^ q))
    (valuationMasks : Fin q → MarkAlgebra F)
    (hmasks : ∀ t (ht : F.IsRoot t) (v : Fin q),
      markSpecialization F t ht (valuationMasks v) =
        if v.val = (branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val then 1 else 0)
    (N D : K[X][X]) (hNr : N.natDegree < q) (hDr : D.natDegree < q)
    (hd : branchCoverMk F q D ≠ 0)
    (hrep : branchCoverMk F q N = h * branchCoverMk F q D) :
    (∃ g c, callBranchS2 F q ζ γ valuationMasks N D = some (.inl (g,c)) ∧ ProperSplit F g c) ∨
    (∃ masks, callBranchS2 F q ζ γ valuationMasks N D = some (.inr masks) ∧ γ ≠ 0 ∧
      ∃ b : (CoverFunctionField F q)ˣ,
        (b : CoverFunctionField F q) / coverKummerGenerator F q ζ hζ.pow_eq_one b =
          h / algebraMap (RatFunc K) (CoverFunctionField F q) (coverConstant γ) ∧
        ∀ t (ht : F.IsRoot t),
          ∃ (u : (BranchRing F q t (branchRootProof F q t ht))ˣ)
            (m : ℤ) (phase : Fin q) (v : Fin q),
            h = branchFieldMap F q t (branchRootProof F q t ht) u ∧
            stripMarkValuation F q hsep t ht (b : CoverFunctionField F q) = exp (-m) ∧
            localResidue (branchEval F q t (branchRootProof F q t ht)) (u : BranchRing F q t _) / γ =
              ζ ^ phase.val ∧ ζ ^ phase.val = ζ ^ (-m) ∧
            v.val = (branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val ∧
            ∀ j, markSpecialization F t ht (masks j) = if v + phase = j then 1 else 0) := by
  have hunit (t : K) (ht : F.IsRoot t) :=
    branchCorrectingValue_of_divisor F q t (branchRootProof F q t ht) ht
      (stripRootDerivative F hsep t ht) ζ hζ.pow_eq_one h hh Div W hW hdiv
  obtain ⟨out, hout, hspec⟩ :=
    branchWeightedRegularOrSplit_checked F q hm hs hsep hpos h
      (fun t ht => (hunit t ht).1) N D hNr hDr hd hrep
  cases out with
  | split g c =>
    exact .inl ⟨g,c,by simp [callBranchS2,hout],hspec⟩
  | regular A B =>
    obtain ⟨r,hA,hB⟩ := hspec
    let L := CoverFunctionField F q
    let σ := coverKummerGenerator F q ζ hζ.pow_eq_one
    have H : Irreducible (coverKummerPolynomial F q) := Fact.out
    have hgen : ∀ τ, τ ∈ Subgroup.zpowers σ := coverKummer_selected_generator F H ζ hζ
    let : IsCyclic (L ≃ₐ[RatFunc K] L) := ⟨⟨σ,hgen⟩⟩
    have hdeg := (coverKummer_galois_degree F (NeZero.ne q) H ζ hζ).2
    have hc : γ ^ q ≠ 0 := by
      intro hz
      have hzero : Algebra.norm (RatFunc K) h = 0 := by simpa only [hz,map_zero] using hγ
      exact hh (Algebra.norm_eq_zero_iff.mp hzero)
    obtain ⟨hγ0,b,hb⟩ :=
      labels_common_norm_hilbert90 (coverConstant (k := K)) σ hgen hdeg hc hγ rfl
    let phases := branchS2PhaseMask F q ζ (branchS2Normalized F γ A B)
    refine .inr ⟨ramificationLabelTest valuationMasks phases, by simp [callBranchS2,hout,phases],
      hγ0,b,hb,?_⟩
    intro t ht
    obtain ⟨u,hu,_⟩ := (hunit t ht).2
    obtain ⟨m,hmorder,hphase⟩ := branchS2_signed_phase F q ζ γ hζ.pow_eq_one hγ0 t ht hsep
      h (b : CoverFunctionField F q) (Units.ne_zero b) hb u hu
    have hz : (ζ ^ (-m)) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    obtain ⟨j,hj,hjz⟩ := hζ.eq_pow_of_pow_eq_one hz
    let phase : Fin q := ⟨j,hj⟩
    let v : Fin q := ⟨(branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val, ZMod.val_lt _⟩
    have he := (commonBranchResidue_matches_unit F q r hm hs hsep t ht u hu).1
    have hproj : markSpecialization F t ht (branchS2Normalized F γ A B) = ζ ^ phase.val := by
      rw [branchS2Normalized_specializes F q γ A B r hA hB t ht, he, hphase]
      exact hjz.symm
    refine ⟨u,m,phase,v,hu,hmorder,hphase.trans hjz.symm,hjz,rfl,?_⟩
    intro k
    apply ramification_label_test_map _ _ _ v phase k
    · intro a
      rw [hmasks]
      simp only [show (a = v) ↔ a.val = (branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val from Fin.ext_iff]
    · intro a
      change markSpecialization F t ht (branchS2PhaseMask F q ζ (branchS2Normalized F γ A B) a) = _
      rw [branchS2PhaseMask_specializes, hproj]
      have hiff : ζ ^ phase.val = ζ ^ a.val ↔ a = phase := by
        constructor
        · intro h'
          exact Fin.ext ((hζ.pow_inj phase.isLt a.isLt h').symm)
        · rintro rfl
          rfl
      simp only [hiff]

end Caller
end
end FactorizationAlgebra.CyclicCoverMarks
