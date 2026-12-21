module

public import FactorizationAlgebra.RetainedNativeListedMasks

/-! The actual factor-free selected packet flows through the same
one-pass regularization, root port, masks and native factor reader.
Only its valuation-mask callback is replaced by the original native
mark table applied to the reached dense basis. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (p : ℕ) [Fact (Nat.Prime p)] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X]) {b q d v : ℕ} [NeZero q]
local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map (algebraMap (ZMod p) K))

/-- One actual last-success run, with no supplied valuation masks.
The original finite rows and mark list enter the regular branch verbatim. -/
def callFactorFreeListedScalar (d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (hm : h.Monic)
    (port : RetainedScalarRootPort K q) (marks : Fin b → ZMod p) :
    Option (ℕ × AffineSupportFractionPacket K q × Option (PreparedScalarS2Reply HF q)) :=
  callFactorFreeRetainedScalar d ζ f A N (hm.map φ) port
    (fun s => nativeListedBasisMaskLift p h marks (A s).affine.finiteBasis)

/-- No repeated solve, scalar read, mask scan or gcd: consume the
same listed scalar return in the existing native reader. -/
def callFactorFreeListedPrimeField [CharP K p] (d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (hm : h.Monic)
    (port : RetainedScalarRootPort K q) (marks : Fin b → ZMod p)
    (R : PrimeFieldScalarReader (K := K) p) :
    Option (ℕ × AffineSupportFractionPacket K q × Option (PreparedPrimeFieldReply K p q)) :=
  (callFactorFreeListedScalar p h d ζ f A N hm port marks).map fun (t,a,reply) =>
    (t,a,(reply.bind (finishPreparedScalarS2 (hm.map φ))).map (readPreparedPrimeFieldReply p h R))

section PureInfinity
variable {F : K[X]}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "V" => SplitCoverDivisor F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

omit [Fintype K] [DecidableEq K] in
private theorem listedInfinityChain_finite (D : SplitKummerInfinityData F q d)
    (N s : ℕ) (Wlast : V) (hW : ∀ a : P, Wlast (.inl a) = 0) (a : P) :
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
end PureInfinity

variable [Fact (Irreducible (coverKummerPolynomial (h.map (algebraMap (ZMod p) K)) q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]
variable [IsGalois (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]
local notation "Lf" => CoverFunctionField (h.map (algebraMap (ZMod p) K)) q
local notation "Dv" => SplitCoverDivisor (h.map (algebraMap (ZMod p) K)) q
local notation "FP" => HeightOneSpectrum (CoverAffineIntegral (h.map (algebraMap (ZMod p) K)) q)

variable (D : SplitKummerInfinityData (h.map (algebraMap (ZMod p) K)) q d) (hz : IsPrimitiveRoot D.zeta q)

set_option maxHeartbeats 1200000 in
/-- The selected original correction, its literal scalar root, and
its returned masks are joined at every index of the unchanged original
prime-field mark list. The local unit and phase are verifier observations
of the returned correction, not per-mark inputs. -/
theorem callFactorFreeListedScalar_selected_labels
    (hq : (q : K) ≠ 0) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (marks : Fin b → ZMod p) (hmarks : h = ∏ j, (X-C (marks j)))
    (f : Fin v → K) (hf : denseCertificatePolynomial f = HF)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (port : RetainedScalarRootPort K q)
    (Div : ℕ → Dv) (Wlast : Dv) (hW : ∀ a : FP, Wlast (.inl a) = 0)
    (hdegW : splitCoverDivisorDegree (F := HF) (q := q) Wlast = 0) (reduce : ℕ → Lfˣ)
    (hchain : ∀ t, t+1 < N → Div t =
      principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (Div (t+1)) +
        coverPrincipalFinsupp (F := HF) (q := q) D (reduce t))
    (auth : ∀ t < N, RetainedFactorFreeLevel.Authentic D hz hq
      (hsep.map (f := φ)).squarefree (A t) (Div t)
      (preparedS2Target D (retainedPrincipalTarget D N Div Wlast)
        (fun i => factorFreePacketUnit (F := HF) (A i).affine.infinityCorrection)
        (fun i => factorFreePacketUnit (F := HF) (A i).affine.reductionCorrection) t))
    {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runFactorFreeRetainedCorrection d D.zeta f A N = some (s,a)) :
    let run := callFactorFreeListedScalar p h d D.zeta f A N hm port marks
    (∃ g c, run = some (s,a,some (.inl (g,c))) ∧ ProperSplit HF g c) ∨
    (∃ (u : Lfˣ) (γ : K) (M : Fin q → MarkAlgebra HF),
      run = some (s,a,some (.inr (γ,M))) ∧ γ ≠ 0 ∧
      correctionRowValue HF q a.rows = (u : Lf) ∧
      coverPrincipalFinsupp (F := HF) (q := q) D u = retainedPrincipalTarget D N Div Wlast s ∧
      Algebra.norm (RatFunc K) (u : Lf) = coverConstant (γ ^ q) ∧
      ∀ i : Fin b,
        let t := φ (marks i)
        let ht := nativeListedMarks_lifted_root p h marks hmarks i (K := K)
        ∃ (unit : (BranchRing HF q t (branchRootProof HF q t ht))ˣ)
          (phase w : Fin q),
          (u : Lf) = branchFieldMap HF q t (branchRootProof HF q t ht) unit ∧
          localResidue (branchEval HF q t (branchRootProof HF q t ht))
            (unit : BranchRing HF q t _) / γ = D.zeta ^ phase.val ∧
          w.val = (branchS2DivisorCoeff HF q (hsep.map (f := φ)) (Div s) t ht : ZMod q).val ∧
          ∀ j, markSpecialization HF t ht (M j) = if w + phase = j then 1 else 0) := by
  dsimp only
  let hdsep := hsep.map (f := φ)
  let masks := nativeListedBasisMaskLift p h marks (A s).affine.finiteBasis
  let W := principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast s
  have hw (r : FP) : Sum.inl r ∉ W.support :=
    Finsupp.notMem_support_iff.mpr (listedInfinityChain_finite D N s Wlast hW r)
  obtain ⟨hslt,_,hNr,hDr,hn,hd,⟨u,hu,hdiv,_,_,_⟩,_⟩ :=
    (runFactorFreeRetainedCorrection_exact D hz hq hdsep.squarefree f hf A N Div Wlast
      hW hdegW reduce hchain auth).2 s a hout
  have hpos : 0 < (HF).natDegree := by
    rw [natDegree_map]
    exact Nat.pos_of_ne_zero (fun he => hne (hm.natDegree_eq_zero.mp he))
  change coverPrincipalFinsupp (F := HF) (q := q) D u =
    principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (Div s)-W at hdiv
  have hcall : callFactorFreeListedScalar p h d D.zeta f A N hm port marks =
      some (s,a,callFactorFreeCorrection (hm.map φ) port D.zeta masks a) := by
    rw [callFactorFreeListedScalar,callFactorFreeRetainedScalar,hout,Option.map_some]
  rcases callFactorFreeCorrection_norm D hz (hs.map φ) hdsep hpos port masks
    (Div s) W hw a hn hd u hu hdiv with ⟨g,c,hOut,hP⟩ | ⟨γ,hγ,hnorm,hjoin⟩
  · exact .inl ⟨g,c,by rw [hcall,hOut],hP⟩
  have hval (r : FP) :
      coverAffinePrincipalCoeff HF q (u : Lf) r =
        Div s (.inl r) - Div s (.inl (coverGaloisPlacePullback (A := K[X])
          (coverKummerGenerator HF q D.zeta hz.pow_eq_one) r)) - W (.inl r) := by
    have H := congrArg (fun z : Dv => z (.inl r)) hdiv
    change coverAffinePrincipalCoeff HF q (u : Lf) r = _ at H
    rw [sub_apply, principalLambda, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_apply]
      at H
    change _ = Div s (.inl r) - coverPrincipalFinsuppDeck D (Div s) (.inl r) - W (.inl r) at H
    rw [coverPrincipalFinsuppDeck_apply] at H
    exact H
  have hrep : branchCoverMk HF q a.rows.num = (u : Lf) * branchCoverMk HF q a.rows.den := by
    rw [← hu,correctionRowValue,div_mul_cancel₀ _ hd]
  rw [hu] at hnorm
  have hmasks := nativeListedBasisMask_from_level p h D hz hq hsep marks hmarks
    (A s) (Div s) _ (auth s hslt)
  have H := callBranchS2_exact HF q (hm.map φ) (hs.map φ) hdsep hpos D.zeta γ hz
    (u : Lf) u.ne_zero (Div s) W hw hval hnorm masks hmasks
    a.rows.num a.rows.den hNr hDr hd hrep
  rcases H with ⟨g,c,hOut,hP⟩ | ⟨M,hOut,_,_,_,hlabels⟩
  ·
      refine .inl ⟨g,c,?_,hP⟩
      rw [hcall,hjoin,hOut]
      rfl
  ·
      refine .inr ⟨u,γ,M,?_,hγ,hu,hdiv,hnorm,?_⟩
      · rw [hcall,hjoin,hOut]
        rfl
      · intro i
        obtain ⟨localUnit,_,phase,w,he,_,hres,_,hw,hm⟩ :=
          hlabels (φ (marks i)) (nativeListedMarks_lifted_root p h marks hmarks i)
        exact ⟨localUnit,phase,w,he,hres,hw,hm⟩

end
end PrimeFieldFactorization.RiemannRoch
