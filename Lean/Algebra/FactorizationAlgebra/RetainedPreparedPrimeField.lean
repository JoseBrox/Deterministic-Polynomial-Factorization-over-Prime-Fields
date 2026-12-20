module

public import FactorizationAlgebra.RetainedPreparedNativeSplit

/-! Native descent of the actual returned monic factors, including an
early factor. The essential input is splitting over the original prime
field, not a purported descent of arbitrary working-field factors. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K]
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]

local notation "φ" => (algebraMap (ZMod p) K)

/-- Every working-field root of a monic divisor of a completely split
native polynomial is already native. The product of its linear
factors is therefore fixed by prime-field Frobenius. Root enumeration
is used only in the proof. -/
theorem split_native_monic_factor_frobenius
    (h : (ZMod p)[X]) (hm : h.Monic) (hs : h.Splits) (g : K[X])
    (hg : g.Monic) (hdiv : g ∣ h.map φ) : ∀ i, g.coeff i ^ p = g.coeff i := by
  let ψ := frobenius K p
  have hgs := (hs.map φ).of_dvd (hm.map φ).ne_zero hdiv
  have hr (x : K) (hx : x ∈ g.roots) : ψ x = x := by
    have H := ((mem_roots hg.ne_zero).mp hx).dvd hdiv
    exact (pow_prime_eq_self_iff_scalar p K x).mpr (hs.mem_range_of_isRoot hm.ne_zero H)
  have he : g.map ψ = g := by
    have hprod := hgs.eq_prod_roots_of_monic hg
    conv_lhs => rw [hprod]
    change mapRingHom ψ ((g.roots.map (fun x => X - C x)).prod) = g
    rw [map_multiset_prod,Multiset.map_map]
    refine Eq.trans (congrArg Multiset.prod (Multiset.map_congr rfl ?_)) hprod.symm
    intro x hx
    simp [Polynomial.map_sub, hr x hx]
  intro i
  exact (coeff_map ψ i).symm.trans (congrArg (fun r : K[X] => r.coeff i) he)

/-- The literal working factor and its literal complementary factor
descend at a split prime-node input. In particular no association,
orbit norm, or extension-field recursion is needed in this scope. -/
theorem split_native_proper_pair_descends
    (h : (ZMod p)[X]) (hm : h.Monic) (hs : h.Splits) (g c : K[X])
    (hc : ProperSplit (h.map φ) g c) :
    ∃ a : (ZMod p)[X], ProperSplit h a (h /ₘ a) ∧ a.map φ = g ∧ (h /ₘ a).map φ = c := by
  have hd : g ∣ h.map φ := ⟨c,hc.factorization.symm⟩
  have hlt : g.natDegree < h.natDegree := hc.leftStrict.trans_eq (natDegree_map φ)
  have hfix := split_native_monic_factor_frobenius p h hm hs g hc.leftMonic hd
  obtain ⟨a,ha,hproper,hcq⟩ :=
    (proper_factor_descends_iff_frobenius p K h hm g hc.leftMonic hd hc.leftPositive hlt).mp hfix
  refine ⟨a,hproper,ha,hcq.trans ?_⟩
  rw [← hc.factorization, mul_divByMonic_cancel_left _ hc.leftMonic]

/-- A reader for the constant scalar coordinate of the represented
working field. Only a left inverse on native scalars is required;
no claim is made about recognizing arbitrary coefficients. -/
structure PrimeFieldScalarReader where
  read : K → ZMod p
  onNative : ∀ c, read (φ c) = c

/-- Literal coefficient-zero reader for the public power-basis
representation k=Fp[u]/m(u). The unreduced assumption is only
positive degree of the actual monic modulus; irreducibility supplies
the field instance, not the recovery proof. -/
def adjoinRootPrimeFieldScalarReader {m : (ZMod p)[X]} [Fact (Irreducible m)]
    (hm : m.Monic) (hpos : 0 < m.natDegree) :
    PrimeFieldScalarReader (K := AdjoinRoot m) p where
  read x := (AdjoinRoot.modByMonicHom hm x).coeff 0
  onNative c := by
    change (AdjoinRoot.modByMonicHom hm (AdjoinRoot.mk m (C c))).coeff 0 = c
    rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hm).mpr, coeff_C_zero]
    exact (degree_C_le).trans_lt ((natDegree_pos_iff_degree_pos).mp hpos)

/-- Copy only the scalar coordinate of each actual polynomial
coefficient. The support traversal does not enumerate any roots or
perform an additional factorization. -/
def readPrimeFieldPolynomial (R : PrimeFieldScalarReader (K := K) p) (g : K[X]) :
    (ZMod p)[X] :=
  g.sum (fun i a => monomial i (R.read a))

omit [CharP K p] in
@[simp] theorem readPrimeFieldPolynomial_map
    (R : PrimeFieldScalarReader (K := K) p) (g : (ZMod p)[X]) :
    readPrimeFieldPolynomial p R (g.map φ) = g := by
  unfold readPrimeFieldPolynomial
  rw [sum_def,support_map_of_injective _ (algebraMap (ZMod p) K).injective]
  simp only [coeff_map,R.onNative]
  exact sum_monomial_eq g

section NativeCaller

variable [Fintype K] [DecidableEq K]
variable (h : (ZMod p)[X]) {q d : ℕ} [NeZero q]
local notation "HF" => (h.map (algebraMap (ZMod p) K))
local notation "L" => CoverFunctionField HF q
local notation "V" => SplitCoverDivisor HF q

variable [Fact (Irreducible (coverKummerPolynomial (h.map (algebraMap (ZMod p) K)) q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]
variable [IsGalois (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]

abbrev PreparedPrimeFieldReply (K : Type) (p q : ℕ) :=
  ((ZMod p)[X] × (ZMod p)[X]) ⊕ (K × Fin q × (ZMod p)[X] × (ZMod p)[X])

/-- Read the native factors in the same actual output branch. Both
branches perform only coefficient recovery, not a second solver,
mask scan, gcd or quotient. -/
def readPreparedPrimeFieldReply
    (R : PrimeFieldScalarReader (K := K) p) :
    PreparedScalarS2FactorReply HF q → PreparedPrimeFieldReply K p q
  | .inl (g,c) => .inl (readPrimeFieldPolynomial p R g,readPrimeFieldPolynomial p R c)
  | .inr (γ,j,g,c) => .inr (γ,j,readPrimeFieldPolynomial p R g,readPrimeFieldPolynomial p R c)

def callPreparedBinaryScalarS2PrimeField
    (D : SplitKummerInfinityData HF q d) (hz : IsPrimitiveRoot D.zeta q)
    (hq : (q : K) ≠ 0) (hF : Squarefree HF)
    (T : ℕ → V) (basis : PreparedPrincipalBases T)
    (N : ℕ) (hm : h.Monic) (port : RetainedScalarRootPort K q)
    (masks : ℕ → Fin q → MarkAlgebra HF) (Crows Brows : ℕ → CorrectionRows K)
    (R : PrimeFieldScalarReader (K := K) p) : Option (ℕ × Option (PreparedPrimeFieldReply K p q)) :=
  (callPreparedBinaryScalarS2Factor D hz hq hF T basis N
    (hm.map φ) port masks Crows Brows).map
      (fun (s,result) => (s,result.map (readPreparedPrimeFieldReply p h R)))

variable [Fact (Nat.Prime q)]
local notation "cap" => (1+(q-1)*Nat.factorization (Polynomial.natDegree HF) q)
local notation "Wt" => terminalInfinityDivisor (F := HF) (q := q) (Polynomial.natDegree HF)

set_option maxHeartbeats 1500000 in
/-- Both tags now return a verified native proper split of the original
completely split prime-node input. The early working result is read
without solving or changing its factor. The regular result keeps the
exact same scalar and first passing mask index; its native factors are
the normalized gcd of that native reduced mask and the exact quotient.
Prepared geometry, scalar-port certification and successful selection
remain explicit. -/
theorem callPreparedBinaryScalarS2PrimeField_exact
    (D : SplitKummerInfinityData HF q d) (hz : IsPrimitiveRoot D.zeta q)
    (hq : (q : K) ≠ 0) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (port : RetainedScalarRootPort K q) (R : PrimeFieldScalarReader (K := K) p)
    (Div : ℕ → V) (correction : ℕ → Lˣ)
    (hchain : ∀ t, t+1 < cap → Div t =
      principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (Div (t+1)) +
        coverPrincipalFinsupp D (correction t))
    (hDegLast : splitCoverDivisorDegree (Div (cap-1)) = 0)
    (Cval Bval : ℕ → Lˣ) (Crows Brows : ℕ → CorrectionRows K)
    (hC : ∀ t, correctionRowValue HF q (Crows t) = (Cval t : L))
    (hB : ∀ t, correctionRowValue HF q (Brows t) = (Bval t : L))
    (basis : PreparedPrincipalBases
      (preparedS2Target D (retainedPrincipalTarget D cap Div Wt) Cval Bval))
    (masks : ℕ → Fin q → MarkAlgebra HF)
    (hV : ∀ i t (ht : (HF).IsRoot t) (j : Fin q),
      markSpecialization HF t ht (masks i j) =
        if j.val = (branchS2DivisorCoeff HF q (hsep.map (f := φ)) (Div i) t ht : ZMod q).val then 1 else 0) :
    let T := preparedS2Target D (retainedPrincipalTarget D cap Div Wt) Cval Bval
    let hF : Squarefree HF := (hsep.map (f := φ)).squarefree
    ∀ v, runPreparedPrincipalFamily D hz hq hF T basis cap = some v →
      (∃ g c : (ZMod p)[X],
        callPreparedBinaryScalarS2Factor D hz hq hF T basis cap (hm.map φ)
          port masks Crows Brows = some (v.1, some (.inl (g.map φ,c.map φ))) ∧
        callPreparedBinaryScalarS2PrimeField p h D hz hq hF T basis cap hm
          port masks Crows Brows R = some (v.1, some (.inl (g,c))) ∧
        ProperSplit h g c) ∨
      (∃ (γ : K) (M : Fin q → MarkAlgebra HF) (j : Fin q) (a : (ZMod p)[X]),
        a.map φ = AdjoinRoot.modByMonicHom (hm.map φ) (M j) ∧
        let gd := normalize (EuclideanDomain.gcd h (1-a))
        callPreparedBinaryScalarS2 D hz hq hF T basis cap (hm.map φ)
          port masks Crows Brows = some (v.1, some (.inr (γ,M))) ∧
        selectPreparedMaskGcd HF (hm.map φ) M = some (j,gd.map φ) ∧
        callPreparedBinaryScalarS2PrimeField p h D hz hq hF T basis cap hm
          port masks Crows Brows R = some (v.1, some (.inr (γ,j,gd,h /ₘ gd))) ∧
        ProperSplit h gd (h /ₘ gd)) := by
  dsimp only
  intro v hv
  have H := callPreparedBinaryScalarS2Factor_native_or_early p h D hz hq hm hs hsep hne
    port Div correction hchain hDegLast Cval Bval Crows Brows hC hB basis masks hV v hv
  rcases H with ⟨g,c,hOut,hP⟩ | ⟨γ,M,j,g,a,hOnce,hSelect,hOut,_,ha,hProper,hgd,hcd⟩
  · obtain ⟨gd,hgd,hgm,hcm⟩ := split_native_proper_pair_descends p h hm hs g c hP
    rw [← hgm,← hcm] at hOut
    refine .inl ⟨gd,(h /ₘ gd),hOut,?_,hgd⟩
    rw [callPreparedBinaryScalarS2PrimeField,hOut]
    simp only [Option.map_some,readPreparedPrimeFieldReply,readPrimeFieldPolynomial_map]
  · rw [← hgd] at hSelect
    rw [← hcd,← hgd] at hOut
    refine .inr ⟨γ,M,j,a,ha,hOnce,hSelect,?_,hProper⟩
    rw [callPreparedBinaryScalarS2PrimeField,hOut]
    simp only [Option.map_some,readPreparedPrimeFieldReply,readPrimeFieldPolynomial_map]

end NativeCaller
end
end PrimeFieldFactorization.RiemannRoch
