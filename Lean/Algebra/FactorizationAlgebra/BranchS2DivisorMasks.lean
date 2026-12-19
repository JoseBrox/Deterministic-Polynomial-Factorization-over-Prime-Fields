module
public import FactorizationAlgebra.BranchS2Caller

@[expose] public section
open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization WithZero IsDedekindDomain
namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (F : K[X]) (q : ℕ)

def fieldRootScan : Finset K := Finset.univ.filter fun t => F.eval t = 0

theorem mem_fieldRootScan (t : K) : t ∈ fieldRootScan F ↔ F.IsRoot t := by
  simp [fieldRootScan, Polynomial.IsRoot]

/-- Pull back the signed finite divisor coefficient on the original marks,
then group the genuinely computed residues by their value. -/
def valuationBucket (v : {t // t ∈ fieldRootScan F} → Fin q) (j : Fin q) : K[X] :=
  ∏ t ∈ (fieldRootScan F).attach.filter (fun t => v t = j), (X - C t.val)

theorem valuationBucket_eval_zero (v : {t // t ∈ fieldRootScan F} → Fin q)
    (j : Fin q) (t : K) (ht : t ∈ fieldRootScan F) :
    (valuationBucket F q v j).eval t = 0 ↔ v ⟨t,ht⟩ = j := by
  rw [valuationBucket, eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a,ha,he⟩
    have hz : t = a.val := by simpa [sub_eq_zero] using he
    have hs : a = ⟨t,ht⟩ := Subtype.ext hz.symm
    rw [← hs]
    exact (Finset.mem_filter.mp ha).2
  · intro hv
    exact ⟨⟨t,ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hv⟩,by simp⟩

theorem valuationBucket_monic (v : {t // t ∈ fieldRootScan F} → Fin q) (j : Fin q) :
    (valuationBucket F q v j).Monic :=
  monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t.val

theorem valuationBucket_product (v : {t // t ∈ fieldRootScan F} → Fin q)
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) :
    (∏ j, valuationBucket F q v j) = F := by
  unfold valuationBucket
  rw [Finset.prod_fiberwise, Finset.prod_attach _ (fun x : K => X - C x)]
  have he : fieldRootScan F = F.roots.toFinset := by
    ext x
    rw [mem_fieldRootScan, Multiset.mem_toFinset, mem_roots hm.ne_zero]
  rw [he, ← Multiset.toFinset_eq (nodup_roots hsep), Finset.prod_mk]
  exact (hs.eq_prod_roots_of_monic hm).symm

theorem valuationBucket_coprime (v : {t // t ∈ fieldRootScan F} → Fin q)
    {i j : Fin q} (hij : i ≠ j) :
    IsCoprime (valuationBucket F q v i) (valuationBucket F q v j) := by
  unfold valuationBucket
  apply IsCoprime.prod_left
  intro a ha
  apply IsCoprime.prod_right
  intro b hb
  refine isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr ?_).isUnit
  intro he
  have H : a = b := Subtype.ext he
  exact hij ((Finset.mem_filter.mp ha).2.symm.trans ((congrArg v H).trans (Finset.mem_filter.mp hb).2))

/-- A single finite-field equality test at each root of the original chart.
Only quotient-ring arithmetic is used after a bucket has been built. -/
def valuationBucketMask (P : K[X]) : MarkAlgebra F :=
  1 - AdjoinRoot.mk F P ^ (Fintype.card K - 1)

theorem valuationBucketMask_eval (P : K[X]) (t : K) (ht : F.IsRoot t) :
    markSpecialization F t ht (valuationBucketMask F P) =
      if P.eval t = 0 then 1 else 0 := by
  have hc : Fintype.card K - 1 ≠ 0 := by have := Fintype.one_lt_card (α := K); omega
  unfold valuationBucketMask
  rw [map_sub,map_one,map_pow,mark_specialization_mk]
  split
  · rename_i h; rw [h,zero_pow hc,sub_zero]
  · rename_i h; rw [FiniteField.pow_card_sub_one_eq_one _ h,sub_self]

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]

def divisorBucketIndex (hsep : F.Separable) (D : SplitCoverDivisor F q)
    (t : {t // t ∈ fieldRootScan F}) : Fin q :=
  ⟨(branchS2DivisorCoeff F q hsep D t.val ((mem_fieldRootScan F _).mp t.property) : ZMod q).val,
    ZMod.val_lt _⟩

/-- Computes the S2 valuation masks from the actual divisor argument, not
from previously supplied labels or a second choice of finite divisor. -/
def divisorValuationMasks (hsep : F.Separable) (D : SplitCoverDivisor F q) (j : Fin q) :
    MarkAlgebra F :=
  valuationBucketMask F (valuationBucket F q (divisorBucketIndex F q hsep D) j)

theorem divisorValuationMasks_exact (hsep : F.Separable) (D : SplitCoverDivisor F q)
    (t : K) (ht : F.IsRoot t) (v : Fin q) :
    markSpecialization F t ht (divisorValuationMasks F q hsep D v) =
      if v.val = (branchS2DivisorCoeff F q hsep D t ht : ZMod q).val then 1 else 0 := by
  rw [divisorValuationMasks, valuationBucketMask_eval]
  have h := valuationBucket_eval_zero F q (divisorBucketIndex F q hsep D) v t
    ((mem_fieldRootScan F t).mpr ht)
  have he : (valuationBucket F q (divisorBucketIndex F q hsep D) v).eval t = 0 ↔
      v.val = (branchS2DivisorCoeff F q hsep D t ht : ZMod q).val := by
    rw [h, Fin.ext_iff]
    exact eq_comm
  simp only [he]

def callBranchS2FromDivisor (hsep : F.Separable) (Div : SplitCoverDivisor F q)
    (ζ γ : K) (N D : K[X][X]) :=
  callBranchS2 F q ζ γ (divisorValuationMasks F q hsep Div) N D

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

theorem callBranchS2FromDivisor_exact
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
    (N D : K[X][X]) (hNr : N.natDegree < q) (hDr : D.natDegree < q)
    (hd : branchCoverMk F q D ≠ 0)
    (hrep : branchCoverMk F q N = h * branchCoverMk F q D) :
    (∃ g c, callBranchS2FromDivisor F q hsep Div ζ γ N D = some (.inl (g,c)) ∧ ProperSplit F g c) ∨
    (∃ masks, callBranchS2FromDivisor F q hsep Div ζ γ N D = some (.inr masks) ∧ γ ≠ 0 ∧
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
            ∀ j, markSpecialization F t ht (masks j) = if v + phase = j then 1 else 0) :=
  callBranchS2_exact F q hm hs hsep hpos ζ γ hζ h hh Div W hW hdiv hγ
    _ (divisorValuationMasks_exact F q hsep Div) N D hNr hDr hd hrep

end
end FactorizationAlgebra.CyclicCoverMarks
