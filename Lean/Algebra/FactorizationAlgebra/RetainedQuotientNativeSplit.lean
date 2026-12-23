module

public import FactorizationAlgebra.RetainedQuotientNativeRead

/-! The quotient S2 return is consumed by the literal first-gcd
selector and native reader on the same polynomial. The existing
working gcd and quotient are retained by the consumer, not recomputed. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X]) {q d v : ℕ} [NeZero q]
local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map (algebraMap (ZMod p) K))

/-- The selected original correction, scalar and first passing
mask gcd are retained by the original native reader. -/
def callFactorFreeQuotientNative (cardK d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (hm : h.Monic)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p) :
    Option (ℕ × AffineSupportFractionPacket K q × Option (PreparedPrimeFieldReply K p q)) :=
  (callFactorFreeQuotientScalar HF cardK d ζ f A N (hm.map φ) port).map fun (t,a,reply) =>
    (t,a,(reply.bind (finishPreparedScalarS2 (hm.map φ))).map (readPreparedPrimeFieldReply p h R))

/-- On the represented working field only the numerical field size
and the actual coefficient-zero read are used, not supplied ports
for mask production or coefficient recognition. -/
def callFactorFreeQuotientWorkingNative {e : ℕ} (M : ExecutableWorking.Modulus p e)
    (d : ℕ) (ζ : ExecutableWorking.E M) (f : Fin v → ExecutableWorking.E M)
    (A : ℕ → RetainedFactorFreeLevel (ExecutableWorking.E M) q) (N : ℕ)
    (hm : h.Monic) (port : RetainedScalarRootPort (ExecutableWorking.E M) q) :
    Option (ℕ × AffineSupportFractionPacket (ExecutableWorking.E M) q ×
      Option (PreparedPrimeFieldReply (ExecutableWorking.E M) p q)) :=
  callFactorFreeQuotientNative p h (p^e) d ζ f A N hm port (executableWorkingPrimeFieldReader M)

omit [Fintype K] [DecidableEq K] [NeZero q] [CharP K p] in
theorem originalQuotientNativeGcd_root (a : (ZMod p)[X]) (x : ZMod p) (hx : h.IsRoot x)
    (M : MarkAlgebra HF)
    (ha : φ (a.eval x) = markSpecialization HF (φ x) (nativeRoot_in_originalChart p h x hx) M) :
    (normalize (EuclideanDomain.gcd h (1-a))).IsRoot x ↔
      markSpecialization HF (φ x) (nativeRoot_in_originalChart p h x hx) M = 1 := by
  rw [← dvd_iff_isRoot,dvd_normalize_iff,dvd_iff_isRoot,isRoot_gcd_iff_isRoot_left_right,
    and_iff_right hx]
  change (1-a).eval x = 0 ↔ _
  rw [eval_sub,eval_one,sub_eq_zero,← ha]
  constructor
  · intro H
    rw [← H,map_one]
  · intro H
    exact (φ).injective (by rw [map_one,H])

variable [Fact (Irreducible (coverKummerPolynomial (h.map (algebraMap (ZMod p) K)) q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]
variable [IsGalois (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]
local notation "Lf" => CoverFunctionField (h.map (algebraMap (ZMod p) K)) q
local notation "Dv" => SplitCoverDivisor (h.map (algebraMap (ZMod p) K)) q
local notation "FP" => HeightOneSpectrum (CoverAffineIntegral (h.map (algebraMap (ZMod p) K)) q)

variable (D : SplitKummerInfinityData (h.map (algebraMap (ZMod p) K)) q d)
variable (hz : IsPrimitiveRoot D.zeta q)

set_option maxHeartbeats 1500000 in
/-- Same-call native descent. All returned masks are read in the
original chart, with exact evaluation on its original roots. Whenever
the actual first-passing selector returns, the native output is the
image-inverse of that exact gcd and quotient, with the same label. If
the continuation instead produced an early pair, it is read unchanged. -/
theorem callFactorFreeQuotientNative_selected_labels
    (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (hq : (q : K) ≠ 0) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = HF)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (port : RetainedScalarRootPort K q)
    (R : PrimeFieldScalarReader (K := K) p)
    (Div : ℕ → Dv) (Wlast : Dv) (hW : ∀ a : FP, Wlast (.inl a) = 0)
    (hdegW : splitCoverDivisorDegree Wlast = 0) (reduce : ℕ → Lfˣ)
    (hchain : ∀ t, t+1 < N → Div t =
      principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (Div (t+1)) +
        coverPrincipalFinsupp D (reduce t))
    (auth : ∀ t < N, RetainedFactorFreeLevel.Authentic D hz hq
      (hsep.map (f := φ)).squarefree (A t) (Div t)
      (preparedS2Target D (retainedPrincipalTarget D N Div Wlast)
        (fun i => factorFreePacketUnit (F := HF) (A i).affine.infinityCorrection)
        (fun i => factorFreePacketUnit (F := HF) (A i).affine.reductionCorrection) t))
    {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runFactorFreeRetainedCorrection d D.zeta f A N = some (s,a)) :
    let run := callFactorFreeQuotientNative p h cardK d D.zeta f A N hm port R
    let scalar := callFactorFreeQuotientScalar HF cardK d D.zeta f A N (hm.map φ) port
    (∃ g c : (ZMod p)[X],
      scalar = some (s,a,some (.inl (g.map φ,c.map φ))) ∧
      run = some (s,a,some (.inl (g,c))) ∧ ProperSplit h g c) ∨
    (∃ (γ : K) (M : Fin q → MarkAlgebra HF),
      scalar = some (s,a,some (.inr (γ,M))) ∧
      (∀ j,
        let a₀ := readOriginalQuotientMask p h hm R (M j)
        a₀.map φ = AdjoinRoot.modByMonicHom (hm.map φ) (M j) ∧
        ∀ x (hx : h.IsRoot x),
          φ (a₀.eval x) = markSpecialization HF (φ x) (nativeRoot_in_originalChart p h x hx) (M j)) ∧
      (∀ j g, selectPreparedMaskGcd HF (hm.map φ) M = some (j,g) →
        let a₀ := readOriginalQuotientMask p h hm R (M j)
        let g₀ := normalize (EuclideanDomain.gcd h (1-a₀))
        g₀.map φ = g ∧ (h /ₘ g₀).map φ = HF /ₘ g ∧
        run = some (s,a,some (.inr (γ,j,g₀,h /ₘ g₀))) ∧ ProperSplit h g₀ (h /ₘ g₀) ∧
        ∀ x (hx : h.IsRoot x),
          g₀.IsRoot x ↔
            markSpecialization HF (φ x) (nativeRoot_in_originalChart p h x hx) (M j) = 1)) := by
  dsimp only
  have hpos : 0 < (HF).natDegree := by
    rw [natDegree_map]
    exact Nat.pos_of_ne_zero (fun he => hne (hm.natDegree_eq_zero.mp he))
  have H := callFactorFreeQuotientScalar_selected_labels HF D hz cardK hcard hq
    (hm.map φ) (hs.map φ) (hsep.map (f := φ)) hpos f hf A N port Div Wlast hW hdegW
    reduce hchain auth hout
  rcases H with ⟨g,c,hS,hProper⟩ | ⟨u,γ,M,hS,_,_,_,_,hlabels⟩
  · obtain ⟨g₀,hP,hg,hc⟩ := split_native_proper_pair_descends p h hm hs g c hProper
    rw [← hg,← hc] at hS
    refine .inl ⟨g₀,h /ₘ g₀,hS,?_,hP⟩
    rw [callFactorFreeQuotientNative,hS]
    simp only [Option.map_some,Option.bind_some,finishPreparedScalarS2,
      readPreparedPrimeFieldReply,readPrimeFieldPolynomial_map]
  have hread (j : Fin q) := readOriginalQuotientMask_exact p h hm hs hsep hne R (M j) (by
    intro t ht
    obtain ⟨localUnit,phase,w,_,_,_,hM⟩ := hlabels t ht
    rw [hM j]
    split <;> simp)
  refine .inr ⟨γ,M,hS,hread,?_⟩
  intro j g hSel
  let a₀ := readOriginalQuotientMask p h hm R (M j)
  let g₀ := normalize (EuclideanDomain.gcd h (1-a₀))
  have hg : g₀.map φ = g :=
    (marked_selected_gcd_map p h a₀ _ (hread j).1).trans
      (selectPreparedMaskGcd_sound (hm.map φ) M j g hSel).1.symm
  have hProper := selectPreparedMaskGcd_proper (hm.map φ) M j g hSel
  have hm₀ : g₀.Monic := monic_of_injective (φ).injective (hg.symm ▸ hProper.leftMonic)
  have hc : (h /ₘ g₀).map φ = HF /ₘ g := by rw [map_divByMonic _ hm₀,hg]
  have hP : ProperSplit h g₀ (h /ₘ g₀) := by
    refine properSplit_of_degree_test hm hm₀ ?_ ?_ ?_
    · apply Polynomial.map_injective φ (φ).injective
      rw [Polynomial.map_mul,hg,hc]
      exact hProper.factorization
    · simpa only [← hg,natDegree_map] using hProper.leftPositive
    · simpa only [← hg,natDegree_map] using hProper.leftStrict
  refine ⟨hg,hc,?_,hP,?_⟩
  · rw [callFactorFreeQuotientNative,hS]
    simp only [Option.map_some,Option.bind_some,finishPreparedScalarS2]
    change some (s,a,((selectPreparedMaskGcd HF (hm.map φ) M).map _).map _) = _
    rw [hSel,Option.map_some,Option.map_some,← hc,← hg]
    simp only [readPreparedPrimeFieldReply,readPrimeFieldPolynomial_map]
    rfl
  · intro x hx
    exact originalQuotientNativeGcd_root p h a₀ x hx (M j) ((hread j).2 x hx)

section Terminal
variable [Fact (Nat.Prime q)]

local notation "cap" => (1+(q-1)*Nat.factorization (Polynomial.natDegree HF) q)
local notation "Wt" => terminalInfinityDivisor (F := HF) (q := q) (Polynomial.natDegree HF)

set_option maxHeartbeats 1500000 in
/-- Under the actual terminal chain hypotheses the same root-free
controller does not merely preserve an existing selection: it returns a
proper native split. At no legal index does the real call use a divisor
mask callback. The outside-cap extension below is proof-only. -/
theorem callFactorFreeQuotientNative_terminal_proper
    (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (hq : (q : K) ≠ 0) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = HF)
    (A : ℕ → RetainedFactorFreeLevel K q) (port : RetainedScalarRootPort K q)
    (R : PrimeFieldScalarReader (K := K) p)
    (Div : ℕ → Dv) (reduce : ℕ → Lfˣ)
    (hchain : ∀ t, t+1 < cap → Div t =
      principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (Div (t+1)) +
        coverPrincipalFinsupp D (reduce t))
    (hDegLast : splitCoverDivisorDegree (Div (cap-1)) = 0)
    (auth : ∀ t < cap, RetainedFactorFreeLevel.Authentic D hz hq
      (hsep.map (f := φ)).squarefree (A t) (Div t)
      (preparedS2Target D (retainedPrincipalTarget D cap Div Wt)
        (fun i => factorFreePacketUnit (F := HF) (A i).affine.infinityCorrection)
        (fun i => factorFreePacketUnit (F := HF) (A i).affine.reductionCorrection) t))
    {s : ℕ} {a : AffineSupportFractionPacket K q}
    (hout : runFactorFreeRetainedCorrection d D.zeta f A cap = some (s,a)) :
    let run := callFactorFreeQuotientNative p h cardK d D.zeta f A cap hm port R
    let scalar := callFactorFreeQuotientScalar HF cardK d D.zeta f A cap (hm.map φ) port
    (∃ g c : (ZMod p)[X],
      scalar = some (s,a,some (.inl (g.map φ,c.map φ))) ∧
      run = some (s,a,some (.inl (g,c))) ∧ ProperSplit h g c) ∨
    (∃ (γ : K) (M : Fin q → MarkAlgebra HF) (j : Fin q) (g : (ZMod p)[X]),
      scalar = some (s,a,some (.inr (γ,M))) ∧
      selectPreparedMaskGcd HF (hm.map φ) M = some (j,g.map φ) ∧
      (h /ₘ g).map φ = HF /ₘ (g.map φ) ∧
      run = some (s,a,some (.inr (γ,j,g,h /ₘ g))) ∧ ProperSplit h g (h /ₘ g)) := by
  dsimp only
  let hdsep := hsep.map (f := φ)
  let extMask (t : ℕ) : Fin q → MarkAlgebra HF :=
    if t < cap then quotientOrderMask HF cardK (A t).affine.finiteBasis
    else divisorValuationMasks HF q hdsep (Div t)
  have hext (i : ℕ) (t : K) (ht : (HF).IsRoot t) (j : Fin q) :
      markSpecialization HF t ht (extMask i j) =
        if j.val = (branchS2DivisorCoeff HF q hdsep (Div i) t ht : ZMod q).val then 1 else 0 := by
    unfold extMask
    split
    · rename_i hi
      exact quotientOrderMask_from_level HF D hz cardK hcard hq hdsep (A i) (Div i) _ (auth i hi) t ht j
    · exact divisorValuationMasks_exact HF q hdsep (Div i) t ht j
  have hslt := (runFactorFreeRetainedCorrection_exact D hz hq hdsep.squarefree f hf A cap Div Wt
    (terminalInfinityDivisor_affine_zero _) (terminalInfinityDivisor_degree_zero _)
    reduce hchain auth).2 s a hout |>.1
  have hscalar : callFactorFreeQuotientScalar HF cardK d D.zeta f A cap (hm.map φ) port =
      callFactorFreeRetainedScalar d D.zeta f A cap (hm.map φ) port extMask := by
    simp only [callFactorFreeQuotientScalar,callFactorFreeRetainedScalar,hout,Option.map_some,
      extMask,ite_eq_left hslt]
  have hnative : callFactorFreeQuotientNative p h cardK d D.zeta f A cap hm port R =
      callFactorFreeRetainedPrimeField p h d D.zeta f A cap hm port extMask R := by
    rw [callFactorFreeQuotientNative,callFactorFreeRetainedPrimeField,hscalar]
  rw [hscalar,hnative]
  exact callFactorFreeRetainedPrimeField_exact p h D hz hq hm hs hsep hne
    f hf A port R Div reduce hchain hDegLast auth extMask hext hout

end Terminal

end
end PrimeFieldFactorization.RiemannRoch
