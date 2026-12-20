module

public import FactorizationAlgebra.RetainedUniformLabel
public import FactorizationAlgebra.RetainedChartDescent

/-! The exact scalar/mask caller is followed by a single ordered scan of
its returned masks. A selected working gcd is kept for the exact
quotient, and both are identified with native prime-field polynomials. -/

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]

/-- Normalize the gcd on the actual reduced representative in the
original chart, not on a rebuilt mask or a padded chart. -/
def preparedMaskGcd (F : K[X]) (hm : F.Monic) (M : MarkAlgebra F) : K[X] :=
  normalize (EuclideanDomain.gcd F (1 - AdjoinRoot.modByMonicHom hm M))

/-- The scan uses the canonical index order and retains the successful
gcd, so the subsequent quotient does not recompute it. -/
def selectPreparedMaskGcd {q : ℕ} (F : K[X]) (hm : F.Monic)
    (M : Fin q → MarkAlgebra F) : Option (Fin q × K[X]) :=
  (List.finRange q).findSome? fun j =>
    let g := preparedMaskGcd F hm (M j)
    if 0 < g.natDegree ∧ g.natDegree < F.natDegree then some (j,g) else none

theorem selectPreparedMaskGcd_sound {F : K[X]} {q : ℕ} (hm : F.Monic)
    (M : Fin q → MarkAlgebra F) (j : Fin q) (g : K[X])
    (h : selectPreparedMaskGcd F hm M = some (j,g)) :
    g = preparedMaskGcd F hm (M j) ∧ 0 < g.natDegree ∧ g.natDegree < F.natDegree := by
  obtain ⟨i,_,hi⟩ := List.exists_of_findSome?_eq_some h
  dsimp only at hi
  split_ifs at hi with hh
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hi)
    exact ⟨rfl,hh⟩

/-- The selected working pair is itself a proper split with its
actual monic quotient. This fact is independent of descent. -/
theorem selectPreparedMaskGcd_proper {F : K[X]} {q : ℕ} (hm : F.Monic)
    (M : Fin q → MarkAlgebra F) (j : Fin q) (g : K[X])
    (h : selectPreparedMaskGcd F hm M = some (j,g)) :
    ProperSplit F g (F /ₘ g) := by
  obtain ⟨hg,hp,hl⟩ := selectPreparedMaskGcd_sound hm M j g h
  have hd : g ∣ F := by
    rw [hg,preparedMaskGcd]
    exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hgm : g.Monic := by
    rw [hg,preparedMaskGcd]
    exact monic_normalize (fun hz => hm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp hz).1)
  have hprod := modByMonic_add_div F g
  rw [(modByMonic_eq_zero_iff_dvd hgm).mpr hd,zero_add] at hprod
  exact properSplit_of_degree_test hm hgm hprod hp hl

/-- Two original values 1 and 0 give respectively a root in the
normalized gcd and a root outside it. Thus the scanner cannot fail. -/
theorem preparedMaskGcd_mixed_degree {F : K[X]} (hm : F.Monic)
    (M : MarkAlgebra F) (t u : K) (ht : F.IsRoot t) (hu : F.IsRoot u)
    (h1 : markSpecialization F t ht M = 1) (h0 : markSpecialization F u hu M = 0) :
    let g := preparedMaskGcd F hm M
    0 < g.natDegree ∧ g.natDegree < F.natDegree := by
  dsimp only
  let r := AdjoinRoot.modByMonicHom hm M
  let g := preparedMaskGcd F hm M
  have heval (x : K) (hx : F.IsRoot x) :
      r.eval x = markSpecialization F x hx M := by
    calc
      _ = markSpecialization F x hx (AdjoinRoot.mk F r) :=
        (mark_specialization_mk _ _ _ _).symm
      _ = _ := congrArg (markSpecialization F x hx) (AdjoinRoot.mk_leftInverse hm M)
  have he1 := (heval t ht).trans h1
  have he0 := (heval u hu).trans h0
  have hg : g.Monic := monic_normalize (fun h => hm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h).1)
  have hdF : g ∣ F := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hdr : g ∣ 1-r := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have hlin : X - C t ∣ g := by
    apply dvd_normalize_iff.mpr
    apply EuclideanDomain.dvd_gcd
    · exact dvd_iff_isRoot.mpr ht
    · apply dvd_iff_isRoot.mpr
      change (1-r).eval t = 0
      rw [eval_sub,eval_one,he1,sub_self]
  refine ⟨?_,?_⟩
  · have H := natDegree_le_of_dvd hlin hg.ne_zero
    rw [natDegree_X_sub_C] at H
    exact H
  · by_contra! hge
    have hFg : F = g := eq_of_monic_of_dvd_of_natDegree_le hg hm hdF hge
    have hz : (1-r).eval u = 0 :=
      dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr hu).trans (hFg.symm ▸ hdr))
    rw [eval_sub,eval_one,he0,sub_zero] at hz
    exact one_ne_zero hz

theorem selectPreparedMaskGcd_some_of_mixed {F : K[X]} {q : ℕ} (hm : F.Monic)
    (M : Fin q → MarkAlgebra F) (k : Fin q) (t u : K) (ht : F.IsRoot t) (hu : F.IsRoot u)
    (h1 : markSpecialization F t ht (M k) = 1) (h0 : markSpecialization F u hu (M k) = 0) :
    ∃ j g, selectPreparedMaskGcd F hm M = some (j,g) := by
  cases h : selectPreparedMaskGcd F hm M with
  | none =>
    have H := (List.findSome?_eq_none_iff.mp h) k (List.mem_finRange k)
    simp only [ite_eq_left (preparedMaskGcd_mixed_degree hm (M k) t u ht hu h1 h0)] at H
    contradiction
  | some out =>
    exact ⟨out.1,out.2,rfl⟩

abbrev PreparedScalarS2FactorReply (_F : K[X]) (q : ℕ) :=
  (K[X] × K[X]) ⊕ (K × Fin q × K[X] × K[X])

/-- The early split is returned untouched, with its own tag. In the
regular branch the working-field quotient uses the retained gcd. -/
def finishPreparedScalarS2 {F : K[X]} {q : ℕ} (hm : F.Monic) :
    PreparedScalarS2Reply F q → Option (PreparedScalarS2FactorReply F q)
  | .inl out => some (.inl out)
  | .inr (γ,M) => (selectPreparedMaskGcd F hm M).map
      (fun (j,g) => .inr (γ,j,g,F /ₘ g))

section Caller

variable [Fintype K]
variable {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Direct continuation of one prepared scalar call. There is no
additional selection of a Hermite vector or invocation of the norm port. -/
def callPreparedBinaryScalarS2Factor
    (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
    (hq : (q : K) ≠ 0) (hF : Squarefree F)
    (T : ℕ → SplitCoverDivisor F q) (basis : PreparedPrincipalBases T)
    (N : ℕ) (hm : F.Monic) (port : RetainedScalarRootPort K q)
    (masks : ℕ → Fin q → MarkAlgebra F) (Crows Brows : ℕ → CorrectionRows K) :
    Option (ℕ × Option (PreparedScalarS2FactorReply F q)) :=
  (callPreparedBinaryScalarS2 D hz hq hF T basis N hm port masks Crows Brows).map
    (fun (s,result) => (s,result.bind (finishPreparedScalarS2 hm)))

end Caller

section Native

variable [Fintype K]
variable (p : ℕ) [Fact (Nat.Prime p)] [CharP K p] [Algebra (ZMod p) K]
variable (h : (ZMod p)[X]) {q d : ℕ} [NeZero q] [Fact (Nat.Prime q)]

local notation "φ" => (algebraMap (ZMod p) K)
local notation "HF" => (h.map (algebraMap (ZMod p) K))
local notation "L" => CoverFunctionField HF q
local notation "V" => SplitCoverDivisor HF q
local notation "cap" => (1+(q-1)*Nat.factorization (Polynomial.natDegree HF) q)
local notation "Wt" => terminalInfinityDivisor (F := HF) (q := q) (Polynomial.natDegree HF)

variable [Fact (Irreducible (coverKummerPolynomial (h.map (algebraMap (ZMod p) K)) q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]
variable [IsGalois (RatFunc K) (CoverFunctionField (h.map (algebraMap (ZMod p) K)) q)]

set_option maxHeartbeats 1500000 in
/-- The actual ordered continuation returns either the original early
proper split over the working field, or a normalized gcd and exact
quotient from one of the returned regular masks. The regular pair
is literally the base extension of the corresponding native proper
prime-field split. The coefficient descent uses the original completely
split separable input; early-branch descent is not asserted. -/
theorem callPreparedBinaryScalarS2Factor_native_or_early
    (D : SplitKummerInfinityData HF q d) (hz : IsPrimitiveRoot D.zeta q)
    (hq : (q : K) ≠ 0) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable) (hne : h ≠ 1)
    (port : RetainedScalarRootPort K q)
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
      (∃ g c, callPreparedBinaryScalarS2Factor D hz hq hF T basis cap
        (hm.map φ) port masks Crows Brows = some (v.1, some (.inl (g,c))) ∧ ProperSplit HF g c) ∨
      (∃ (γ : K) (M : Fin q → MarkAlgebra HF) (j : Fin q) (g : K[X]) (a : (ZMod p)[X]),
        callPreparedBinaryScalarS2 D hz hq hF T basis cap
          (hm.map φ) port masks Crows Brows = some (v.1, some (.inr (γ,M))) ∧
        selectPreparedMaskGcd HF (hm.map φ) M = some (j,g) ∧
        callPreparedBinaryScalarS2Factor D hz hq hF T basis cap
          (hm.map φ) port masks Crows Brows = some (v.1, some (.inr (γ,j,g,HF /ₘ g))) ∧
        ProperSplit HF g (HF /ₘ g) ∧ a.map φ = AdjoinRoot.modByMonicHom (hm.map φ) (M j) ∧
        let gd := normalize (EuclideanDomain.gcd h (1-a))
        ProperSplit h gd (h /ₘ gd) ∧ gd.map φ = g ∧ (h /ₘ gd).map φ = HF /ₘ g) := by
  dsimp only
  intro v hv
  let T := preparedS2Target D (retainedPrincipalTarget D cap Div Wt) Cval Bval
  let hsep' := hsep.map (f := φ)
  let hF := hsep'.squarefree
  let hm' := hm.map φ
  have hpos : 0 < (HF).natDegree := by
    rw [natDegree_map]
    exact Nat.pos_of_ne_zero (fun hz => hne (hm.natDegree_eq_zero.mp hz))
  have H := callPreparedBinaryScalarS2_mixed_or_early D hz hq (hs.map φ)
    hsep' hpos port Div correction hchain hDegLast Cval Bval Crows Brows hC hB basis masks hV v hv
  rcases H with ⟨g,c,hcall,hproper⟩ | ⟨γ,M,k,t,u,ht,hu,hcall,hlegacy,_,h1,h0⟩
  · refine .inl ⟨g,c,?_,hproper⟩
    rw [callPreparedBinaryScalarS2Factor,hcall]
    rfl
  obtain ⟨j,g,hsel⟩ := selectPreparedMaskGcd_some_of_mixed hm' M k t u ht hu h1 h0
  obtain ⟨hg,hp,hl⟩ := selectPreparedMaskGcd_sound hm' M j g hsel
  have hV' (x : ZMod p) (hx : (HF).IsRoot (φ x)) :
      ∃ s : Fin q, ∀ j,
        markSpecialization HF (φ x) hx (masks v.1 j) = if j = s then 1 else 0 := by
    let z := (branchS2DivisorCoeff HF q hsep' (Div v.1) (φ x) hx : ZMod q)
    refine ⟨⟨z.val,ZMod.val_lt _⟩,?_⟩
    intro k
    rw [hV]
    congr 1
    exact propext ((@Fin.ext_iff q k ⟨z.val,ZMod.val_lt _⟩).symm)
  obtain ⟨a,ha,ha'⟩ := binarySelectedMasks_descend q p
    (preparedPrincipalWidth D hz hq hF T basis)
    (preparedPrincipalOrder D hz hq hF T basis)
    (preparedPrincipalJets D hz hq hF T basis)
    h hm hs hsep hne cap D.zeta (fun _ => γ) masks Crows Brows
    (preparedBinaryDenominator T) (preparedBinaryRowColumns D hz hq hF T basis)
    v hv M hlegacy hV' j
  have hp' : 0 < (preparedMaskGcd HF hm' (M j)).natDegree := by rwa [← hg]
  have hl' : (preparedMaskGcd HF hm' (M j)).natDegree < (HF).natDegree := by rwa [← hg]
  have hfactor := ha' hp' hl'
  refine .inr ⟨γ,M,j,g,a,hcall,hsel,?_,selectPreparedMaskGcd_proper hm' M j g hsel,ha,?_⟩
  · rw [callPreparedBinaryScalarS2Factor,hcall]
    change some (v.1, (selectPreparedMaskGcd HF hm' M).map _) = _
    rw [hsel]
    rfl
  · rw [hg]
    exact hfactor

end Native
end
end PrimeFieldFactorization.RiemannRoch
