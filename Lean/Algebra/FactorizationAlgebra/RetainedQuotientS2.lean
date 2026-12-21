module

public import FactorizationAlgebra.RetainedQuotientOrderMasks

/-! Feed the pointwise first Hasse weight in the original mark
quotient directly to the real selected fraction/scalar continuation.
There is no original root list, factorization, or extension enumeration. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (F : K[X]) {q d v : ℕ} [NeZero q]

/-- The selected level contributes its actual unpadded dense columns;
the existing correction, scalar call, and early split are unchanged. -/
def callFactorFreeQuotientScalar (cardK d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (hm : F.Monic)
    (port : RetainedScalarRootPort K q) :
    Option (ℕ × AffineSupportFractionPacket K q × Option (PreparedScalarS2Reply F q)) :=
  callFactorFreeRetainedScalar d ζ f A N hm port
    (fun s => quotientOrderMask F cardK (A s).affine.finiteBasis)

variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "Lf" => CoverFunctionField F q
local notation "Dv" => SplitCoverDivisor F q
local notation "FP" => HeightOneSpectrum (CoverAffineIntegral F q)

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)

theorem quotientOrderMask_from_level
    (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (hq : (q : K) ≠ 0) (hsep : F.Separable)
    (a : RetainedFactorFreeLevel K q) (Div Tgt : Dv)
    (auth : RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree a Div Tgt)
    (t : K) (ht : F.IsRoot t) (j : Fin q) :
    markSpecialization F t ht (quotientOrderMask F cardK a.affine.finiteBasis j) =
      if j.val = (branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val then 1 else 0 := by
  rw [quotientOrderMask_exact F cardK hcard,
    ← denseMarkedOrder_from_level D hz hq hsep a Div Tgt auth t ht,
    Int.cast_natCast,ZMod.val_natCast]
  by_cases H : j.val = denseMarkedOrder a.affine.finiteBasis t % q <;> simp [H,eq_comm]

omit [Fintype K] [DecidableEq K] [FiniteDimensional (RatFunc K) Lf] in
private theorem quotientInfinityChain_finite (N s : ℕ) (Wlast : Dv)
    (hW : ∀ a : FP, Wlast (.inl a) = 0) (a : FP) :
    principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast s (.inl a) = 0 := by
  unfold principalInfinityChain
  generalize N-1-s = j
  induction j generalizing a with
  | zero => exact hW a
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    let w := (principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom)^[j] Wlast
    change w (.inl a) - coverPrincipalFinsuppDeck D w (.inl a) = 0
    rw [coverPrincipalFinsuppDeck_apply]
    change w (.inl a) - w (.inl _) = 0
    exact sub_eq_zero.mpr ((ih a).trans (ih _).symm)

set_option maxHeartbeats 1500000 in
/-- Without providing any enumeration, each original chart root has
the correct label on the same returned principal function and the same
nonzero scalar norm root. Early proper splits still return immediately. -/
theorem callFactorFreeQuotientScalar_selected_labels
    (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (hq : (q : K) ≠ 0) (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (hpos : 0 < F.natDegree)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (port : RetainedScalarRootPort K q)
    (Div : ℕ → Dv) (Wlast : Dv) (hW : ∀ a : FP, Wlast (.inl a) = 0)
    (hdegW : splitCoverDivisorDegree Wlast = 0) (reduce : ℕ → Lfˣ)
    (hchain : ∀ t, t+1 < N → Div t =
      principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (Div (t+1)) +
        coverPrincipalFinsupp D (reduce t))
    (auth : ∀ t < N, RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree (A t) (Div t)
      (preparedS2Target D (retainedPrincipalTarget D N Div Wlast)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.infinityCorrection)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.reductionCorrection) t))
    {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runFactorFreeRetainedCorrection d D.zeta f A N = some (s,a)) :
    let run := callFactorFreeQuotientScalar F cardK d D.zeta f A N hm port
    (∃ g c, run = some (s,a,some (.inl (g,c))) ∧ ProperSplit F g c) ∨
    (∃ (u : Lfˣ) (γ : K) (M : Fin q → MarkAlgebra F),
      run = some (s,a,some (.inr (γ,M))) ∧ γ ≠ 0 ∧
      correctionRowValue F q a.rows = (u : Lf) ∧
      coverPrincipalFinsupp D u = retainedPrincipalTarget D N Div Wlast s ∧
      Algebra.norm (RatFunc K) (u : Lf) = coverConstant (γ ^ q) ∧
      ∀ t (ht : F.IsRoot t),
        ∃ (unit : (BranchRing F q t (branchRootProof F q t ht))ˣ)
          (phase w : Fin q),
          (u : Lf) = branchFieldMap F q t (branchRootProof F q t ht) unit ∧
          localResidue (branchEval F q t (branchRootProof F q t ht))
            (unit : BranchRing F q t _) / γ = D.zeta ^ phase.val ∧
          w.val = (branchS2DivisorCoeff F q hsep (Div s) t ht : ZMod q).val ∧
          ∀ j, markSpecialization F t ht (M j) = if w + phase = j then 1 else 0) := by
  dsimp only
  let masks := quotientOrderMask F cardK (A s).affine.finiteBasis
  let W := principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast s
  have hw (r : FP) : Sum.inl r ∉ W.support :=
    Finsupp.notMem_support_iff.mpr (quotientInfinityChain_finite F D N s Wlast hW r)
  obtain ⟨hslt,_,hNr,hDr,hn,hd,⟨u,hu,hdiv,_,_,_⟩,_⟩ :=
    (runFactorFreeRetainedCorrection_exact D hz hq hsep.squarefree f hf A N Div Wlast
      hW hdegW reduce hchain auth).2 s a hout
  change coverPrincipalFinsupp D u =
    principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (Div s)-W at hdiv
  have hcall : callFactorFreeQuotientScalar F cardK d D.zeta f A N hm port =
      some (s,a,callFactorFreeCorrection hm port D.zeta masks a) := by
    rw [callFactorFreeQuotientScalar,callFactorFreeRetainedScalar,hout,Option.map_some]
  rcases callFactorFreeCorrection_norm D hz hs hsep hpos port masks
    (Div s) W hw a hn hd u hu hdiv with ⟨g,c,hOut,hP⟩ | ⟨γ,hγ,hnorm,hjoin⟩
  · exact .inl ⟨g,c,by rw [hcall,hOut],hP⟩
  have hval (r : FP) :
      coverAffinePrincipalCoeff F q (u : Lf) r =
        Div s (.inl r) - Div s (.inl (coverGaloisPlacePullback (A := K[X])
          (coverKummerGenerator F q D.zeta hz.pow_eq_one) r)) - W (.inl r) := by
    have H := congrArg (fun z : Dv => z (.inl r)) hdiv
    change coverAffinePrincipalCoeff F q (u : Lf) r = _ at H
    rw [sub_apply,principalLambda,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_apply] at H
    change _ = Div s (.inl r) - coverPrincipalFinsuppDeck D (Div s) (.inl r) - W (.inl r) at H
    rw [coverPrincipalFinsuppDeck_apply] at H
    exact H
  have hrep : branchCoverMk F q a.rows.num = (u : Lf) * branchCoverMk F q a.rows.den := by
    rw [← hu,correctionRowValue,div_mul_cancel₀ _ hd]
  rw [hu] at hnorm
  have hmasks := quotientOrderMask_from_level F D hz cardK hcard hq hsep (A s) (Div s) _ (auth s hslt)
  rcases callBranchS2_exact F q hm hs hsep hpos D.zeta γ hz
      (u : Lf) u.ne_zero (Div s) W hw hval hnorm masks hmasks
      a.rows.num a.rows.den hNr hDr hd hrep with
    ⟨g,c,hOut,hP⟩ | ⟨M,hOut,_,_,_,hlabels⟩
  · refine .inl ⟨g,c,?_,hP⟩
    rw [hcall,hjoin,hOut]
    rfl
  · refine .inr ⟨u,γ,M,?_,hγ,hu,hdiv,hnorm,?_⟩
    · rw [hcall,hjoin,hOut]
      rfl
    · intro t ht
      obtain ⟨localUnit,_,phase,w,he,_,hres,_,hw,hm⟩ := hlabels t ht
      exact ⟨localUnit,phase,w,he,hres,hw,hm⟩

end
end PrimeFieldFactorization.RiemannRoch
