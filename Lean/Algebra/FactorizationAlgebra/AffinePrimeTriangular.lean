module

public import FactorizationAlgebra.AffineFiberPrime
public import FactorizationAlgebra.AffinePrimeProductStage

/-! The two authenticated generators of one finite prime have an explicit
q-column polynomial basis. Runtime generates dense columns of that basis
directly from the downstairs polynomial and the lower coefficient lifts
of the monic residue factor. No proposed basis or span witnesses are used.
-/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d u v w : ℕ}

/-- Width includes the constant leading coefficient of the monic lift. -/
def affinePrimeTriangularWidth (u v : ℕ) : ℕ := max 1 (max u v)

/-- Exact coefficient of a monic Y lift encoded by its lower dense rows. -/
def denseAffineMonicLiftRead (a : Fin d → Fin v → K) (j : ℕ) (k : Fin w) : K :=
  if j = d then
    if k.val = 0 then 1 else 0
  else if h : j < d then denseCertificateRead (a ⟨j,h⟩) k.val else 0

/-- Literal coefficient table for πY^j (j<d) or lift(φ)Y^(j−d) (j≥d).
Its q columns can seed the certified prime-product stage directly. -/
def denseAffinePrimeTriangular (p : Fin u → K) (a : Fin d → Fin v → K) :
    Fin q → Fin q → Fin (affinePrimeTriangularWidth u v) → K :=
  fun i j k =>
    if j.val < d then
      if i = j then denseCertificateRead p k.val else 0
    else if j.val-d ≤ i.val then denseAffineMonicLiftRead a (i.val-(j.val-d)) k else 0

noncomputable section

/-- Proof-only polynomial represented by canonical Y rows. -/
def affineRowsPolynomial {n : ℕ} (a : Fin n → K[X]) : K[X][X] :=
  ∑ j : Fin n, monomial j.val (a j)

private theorem affineRowsPolynomial_coeff {n : ℕ} (a : Fin n → K[X]) (i : ℕ) :
    (affineRowsPolynomial a).coeff i = if h : i < n then a ⟨i,h⟩ else 0 := by
  unfold affineRowsPolynomial
  rw [finsetSum_coeff]
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨i,h⟩ : Fin n)]
    · simp [coeff_monomial]
    · intro j _ hj
      have hh : j.val ≠ i := fun e => hj (Fin.ext e)
      simp [coeff_monomial, hh]
    · simp
  · apply Finset.sum_eq_zero
    intro j _
    have hh : j.val ≠ i := by have := j.isLt; omega
    simp [coeff_monomial, hh]

private theorem affineRowsPolynomial_natDegree_lt {n : ℕ} (hn : 0 < n) (a : Fin n → K[X]) :
    (affineRowsPolynomial a).natDegree < n := by
  have H : (affineRowsPolynomial a).natDegree ≤ n-1 :=
    (natDegree_le_iff_coeff_eq_zero).mpr (fun i hi => by
      rw [affineRowsPolynomial_coeff, dite_eq_right (by omega)])
  omega

/-- Monic degree-d lift, with no trailing Y rows supplied by the caller. -/
def affinePrimeMonicLift (a : Fin d → Fin v → K) : K[X][X] :=
  X^d + affineRowsPolynomial (fun j => denseCertificatePolynomial (a j))

theorem affinePrimeMonicLift_coeff (a : Fin d → Fin v → K) (j : ℕ) :
    (affinePrimeMonicLift a).coeff j =
      if j = d then 1 else if h : j < d then denseCertificatePolynomial (a ⟨j,h⟩) else 0 := by
  rw [affinePrimeMonicLift, coeff_add, coeff_X_pow, affineRowsPolynomial_coeff]
  by_cases hj : j=d
  · simp [hj]
  · simp [hj]

theorem affinePrimeMonicLift_monic_degree (a : Fin d → Fin v → K) :
    (affinePrimeMonicLift a).Monic ∧ (affinePrimeMonicLift a).natDegree = d := by
  have H : (affinePrimeMonicLift a).natDegree ≤ d :=
    (natDegree_le_iff_coeff_eq_zero).mpr (fun j hj => by
      rw [affinePrimeMonicLift_coeff, ite_eq_right (by omega), dite_eq_right (by omega)])
  have E : (affinePrimeMonicLift a).coeff d = 1 := by simp [affinePrimeMonicLift_coeff]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one d H E,
    natDegree_eq_of_le_of_coeff_ne_zero H (E ▸ one_ne_zero)⟩

/-- It suffices to certify each lifted lower coefficient modulo π. The
leading 1 and the vanishing higher coefficients are produced uniformly. -/
theorem affinePrimeMonicLift_map {S : Type} [CommRing S] (f : K[X] →+* S)
    (a : Fin d → Fin v → K) (g : S[X]) (hm : g.Monic) (hd : g.natDegree = d)
    (ha : ∀ j : Fin d, f (denseCertificatePolynomial (a j)) = g.coeff j.val) :
    (affinePrimeMonicLift a).map f = g := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [coeff_map, affinePrimeMonicLift_coeff]
  by_cases h : j=d
  · rw [ite_eq_left h, map_one, h, ← hd, coeff_natDegree, hm.leadingCoeff]
  · rw [ite_eq_right h]
    by_cases hj : j<d
    · rw [dite_eq_left hj]; exact ha ⟨j,hj⟩
    · rw [dite_eq_right hj, map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

private theorem densePrimePad (a : Fin u → K) (huw : u ≤ w) :
    denseCertificatePolynomial (fun k : Fin w => denseCertificateRead a k.val) =
      denseCertificatePolynomial a := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  rw [denseCertificatePolynomial_coeff, denseCertificatePolynomial_coeff]
  by_cases hk : k < w
  · simp [denseCertificateRead, hk]
  · have hu : ¬ k < u := by omega
    simp [denseCertificateRead, hk, hu]

private theorem densePrimeOne (hw : 0 < w) :
    denseCertificatePolynomial (fun k : Fin w => if k.val=0 then (1:K) else 0) = 1 := by
  have E (k : Fin w) :
      (if k.val=0 then (1:K) else 0) = denseCertificateRead (fun _ : Fin 1 => 1) k.val := by
    simp [denseCertificateRead]
  simp_rw [E]
  rw [densePrimePad _ hw]
  simp [denseCertificatePolynomial]

private theorem denseAffineMonicLiftRead_eq (a : Fin d → Fin v → K) (hvw : v ≤ w)
    (hw : 0 < w) (j : ℕ) :
    denseCertificatePolynomial (denseAffineMonicLiftRead (w := w) a j) =
      (affinePrimeMonicLift a).coeff j := by
  rw [affinePrimeMonicLift_coeff]
  unfold denseAffineMonicLiftRead
  by_cases h : j=d
  · simp only [h, ite_true]
    exact densePrimeOne hw
  · simp only [h, ite_false]
    by_cases hj : j<d
    · simp only [hj, dite_true]
      exact densePrimePad _ hvw
    · simp [hj, denseCertificatePolynomial]

/-- The dense output represents these actual q polynomial columns. -/
def affinePrimeTriangularRaw (π : K[X]) (lift : K[X][X]) (d : ℕ) (j : Fin q) : K[X][X] :=
  if j.val<d then C π * X^j.val else lift * X^(j.val-d)

theorem denseAffinePrimeTriangular_coeff (p : Fin u → K) (a : Fin d → Fin v → K)
    (i j : Fin q) :
    denseCertificatePolynomial (denseAffinePrimeTriangular p a i j) =
      (affinePrimeTriangularRaw (denseCertificatePolynomial p) (affinePrimeMonicLift a) d j).coeff i.val := by
  unfold denseAffinePrimeTriangular affinePrimeTriangularRaw
  by_cases hj : j.val<d
  · simp only [hj, ite_true, coeff_C_mul_X_pow]
    by_cases h : i=j
    · subst i
      simp only [ite_true]
      exact densePrimePad _ (by unfold affinePrimeTriangularWidth; omega)
    · have h' : i.val ≠ j.val := fun H => h (Fin.ext H)
      simp [h,h',denseCertificatePolynomial]
  · simp only [hj, ite_false, coeff_mul_X_pow']
    by_cases hi : j.val-d ≤ i.val
    · simp only [hi, ite_true]
      apply denseAffineMonicLiftRead_eq a
      · unfold affinePrimeTriangularWidth
        omega
      · unfold affinePrimeTriangularWidth
        omega
    · simp [hi,denseCertificatePolynomial]

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)
local notation "b₀" => affineMonomialBasis (F := F) ζ hz hq hF
local notation "V" => affinePrimeRawHom (F := F) ζ hz hq hF

private theorem affinePrimeRawHom_repr (a : K[X][X]) (ha : a.natDegree < q) (i : Fin q) :
    (b₀).repr (V a) i = a.coeff i.val := by
  change (b₀).repr (affinePresentationValue ζ hz hq hF a) i = _
  rw [affinePresentationValue_repr]
  have hm : (equation F q).Monic := monic_X_pow_sub_C _ (NeZero.ne _)
  have H := degree_lt_degree (show a.natDegree < (equation F q).natDegree by
    rw [natDegree_X_pow_sub_C]; exact ha)
  rw [(modByMonic_eq_self_iff hm).mpr H]

omit [NeZero q] in
private theorem affinePrimeTriangularRaw_natDegree_le (π : K[X]) (a : Fin d → Fin v → K)
    (j : Fin q) :
    (affinePrimeTriangularRaw π (affinePrimeMonicLift a) d j).natDegree ≤ j.val := by
  unfold affinePrimeTriangularRaw
  split_ifs with hj
  · exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  · exact (natDegree_mul_le).trans (by
      rw [(affinePrimeMonicLift_monic_degree a).2, natDegree_X_pow]
      omega)

theorem denseAffinePrimeTriangular_repr (p : Fin u → K) (a : Fin d → Fin v → K)
    (i j : Fin q) :
    denseCertificatePolynomial (denseAffinePrimeTriangular p a i j) =
      (b₀).repr (V (affinePrimeTriangularRaw (denseCertificatePolynomial p)
        (affinePrimeMonicLift a) d j)) i := by
  rw [denseAffinePrimeTriangular_coeff, affinePrimeRawHom_repr ζ hz hq hF]
  exact (affinePrimeTriangularRaw_natDegree_le _ _ _).trans_lt j.isLt

private theorem affinePrimeRowsPolynomial_value (x : B) :
    V (affineRowsPolynomial (fun i => (b₀).repr x i)) = x := by
  apply (b₀).equivFun.injective
  funext i
  rw [show (b₀).equivFun (V (affineRowsPolynomial (fun k => (b₀).repr x k))) i =
      (b₀).repr (V (affineRowsPolynomial (fun k => (b₀).repr x k))) i from rfl,
    affinePrimeRawHom_repr ζ hz hq hF _ (affineRowsPolynomial_natDegree_lt (NeZero.pos _) _) i,
    affineRowsPolynomial_coeff, dite_eq_left i.isLt]
  rfl

private theorem affinePrimeRawHom_mul_monomial (g : K[X][X]) (a : K[X]) (k : ℕ) :
    V (g * monomial k a) = a • V (g * X^k) := by
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, map_mul, affinePrimeRawHom_C, Algebra.smul_def]

/-- Every element of the literal residue kernel is a polynomial combination
of the displayed triangular columns. The proof divides canonical Y rows
by the monic lift and removes the downstairs π from the low remainder. -/
theorem affinePrimeTriangular_span (π : K[X]) [Fact (Irreducible π)]
    (a : Fin d → Fin v → K) (φ : (AdjoinRoot π)[X])
    (hlift : (affinePrimeMonicLift a).map (AdjoinRoot.mk π) = φ)
    (hφ : φ ∣ (equation F q).map (AdjoinRoot.mk π)) :
    Submodule.span K[X] (Set.range (fun j : Fin q =>
      V (affinePrimeTriangularRaw π (affinePrimeMonicLift a) d j))) =
        affineIdealModule (affineFiberGenIdeal ζ hz hq hF π (affinePrimeMonicLift a)) := by
  let g := affinePrimeMonicLift a
  let col := fun j : Fin q => V (affinePrimeTriangularRaw π g d j)
  let T := Submodule.span K[X] (Set.range col)
  let I := affineFiberGenIdeal ζ hz hq hF π g
  let θ := AdjoinRoot.mk π
  have hm := (affinePrimeMonicLift_monic_degree a).1
  have hd : g.natDegree = d := (affinePrimeMonicLift_monic_degree a).2
  have hdq : d ≤ q := by
    have H := natDegree_le_of_dvd hφ (show ((equation F q).map θ) ≠ 0 from
      ((monic_X_pow_sub_C _ (NeZero.ne _)).map θ).ne_zero)
    rw [show φ.natDegree = d by rw [← hlift, hm.natDegree_map, hd],
      (monic_X_pow_sub_C _ (NeZero.ne q)).natDegree_map, natDegree_X_pow_sub_C] at H
    exact H
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change col j ∈ I
    have h₁ : V (C π) ∈ I := Ideal.subset_span (by simp)
    have h₂ : V g ∈ I := Ideal.subset_span (by simp)
    unfold col affinePrimeTriangularRaw
    split_ifs
    · rw [map_mul]
      exact I.mul_mem_right _ h₁
    · rw [map_mul]
      exact I.mul_mem_right _ h₂
  · intro x hx
    change x ∈ T
    let W := affineRowsPolynomial (fun i => (b₀).repr x i)
    have hW : W.natDegree < q := affineRowsPolynomial_natDegree_lt (NeZero.pos _) _
    have hWval : V W = x := affinePrimeRowsPolynomial_value ζ hz hq hF x
    have hdiv : φ ∣ W.map θ := by
      change x ∈ affineFiberGenIdeal ζ hz hq hF π g at hx
      rw [← affineFiberPrimeGenerators_ker ζ hz hq hF π φ hφ g hlift, ← hWval,
        RingHom.mem_ker, affineFiberResidue_value, AdjoinRoot.mk_eq_zero] at hx
      exact hx
    let Q := W /ₘ g
    let R := W %ₘ g
    have hgr : R + g*Q = W := modByMonic_add_div _ _
    have hRmap : R.map θ = 0 := by
      change (W %ₘ g).map θ = 0
      rw [map_modByMonic θ hm, hlift]
      exact (modByMonic_eq_zero_iff_dvd (hlift ▸ hm.map θ)).mpr hdiv
    have hRcoeff (i : ℕ) : π ∣ R.coeff i := by
      apply AdjoinRoot.mk_eq_zero.mp
      rw [← coeff_map θ, hRmap, coeff_zero]
    obtain ⟨S,hS⟩ := (C_dvd_iff_dvd_coeff π R).mpr hRcoeff
    have h₁ : V (C π*S) ∈ T := by
      by_cases hS0 : S=0
      · simp [hS0]
      · have hgd : g ≠ 1 := by
          intro h
          have : R=0 := by simp [R,h]
          exact hS0 (by rw [this, zero_eq_mul] at hS; exact
            hS.resolve_left (C_ne_zero.mpr (Fact.out : Irreducible π).ne_zero))
        have hSd : S.natDegree < d := by
          have H := natDegree_modByMonic_lt W hm hgd
          change R.natDegree < g.natDegree at H
          rwa [hS, natDegree_C_mul (Fact.out : Irreducible π).ne_zero, hd] at H
        have HS := congrArg (fun z => V (C π*z)) S.as_sum_range
        rw [HS]
        rw [Finset.mul_sum,map_sum]
        apply T.sum_mem
        intro i hi
        have hi' := Finset.mem_range.mp hi
        have hid : i<d := by omega
        let j : Fin q := ⟨i, by omega⟩
        rw [affinePrimeRawHom_mul_monomial]
        apply T.smul_mem
        have E : col j = V (C π * X^i) := by
          unfold col affinePrimeTriangularRaw
          exact congrArg V (ite_eq_left hid)
        rw [← E]
        exact Submodule.subset_span (Set.mem_range_self _)
    have h₂ : V (g*Q) ∈ T := by
      by_cases hQ0 : Q=0
      · simp [hQ0]
      · have hQd : Q.natDegree + d < q := by
          have hge : g.degree ≤ W.degree := le_of_not_gt fun h =>
            hQ0 ((divByMonic_eq_zero_iff hm).mpr h)
          have E := degree_add_divByMonic hm hge
          rw [degree_eq_natDegree hm.ne_zero, degree_eq_natDegree hQ0,
            degree_eq_natDegree (fun h => hQ0 (h ▸ zero_divByMonic _)), hd] at E
          exact_mod_cast (show (Q.natDegree : WithBot ℕ) + d < q by
            rw [add_comm, E]; exact_mod_cast hW)
        have HQ := congrArg (fun z => V (g*z)) Q.as_sum_range
        rw [HQ]
        rw [Finset.mul_sum,map_sum]
        apply T.sum_mem
        intro i hi
        have hi' := Finset.mem_range.mp hi
        let j : Fin q := ⟨i+d, by omega⟩
        rw [affinePrimeRawHom_mul_monomial]
        apply T.smul_mem
        have E : col j = V (g * X^i) := by
          unfold col affinePrimeTriangularRaw
          rw [ite_eq_right (show ¬ j.val < d by dsimp [j]; omega)]
          simp [j]
        rw [← E]
        exact Submodule.subset_span (Set.mem_range_self _)
    rw [← hWval, ← hgr, hS, map_add]
    exact T.add_mem h₁ h₂

theorem denseAffinePrimeTriangular_basis (p : Fin u → K)
    [Fact (Irreducible (denseCertificatePolynomial p))]
    (a : Fin d → Fin v → K) (φ : (AdjoinRoot (denseCertificatePolynomial p))[X])
    (hlift : (affinePrimeMonicLift a).map (AdjoinRoot.mk (denseCertificatePolynomial p)) = φ)
    (hφ : φ ∣ (equation F q).map (AdjoinRoot.mk (denseCertificatePolynomial p))) :
    let I := affineFiberGenIdeal ζ hz hq hF (denseCertificatePolynomial p) (affinePrimeMonicLift a)
    let M := denseAffinePrimeTriangular (q := q) p a
    denseAffinePacketSpan ζ hz hq hF (fun j i => M i j) = I ∧
      ∃ b : Module.Basis (Fin q) K[X] ↥(affineIdealModule I),
        affineIdealMatrix ζ hz hq hF b = denseCertificateMatrix M := by
  let π := denseCertificatePolynomial p
  let g := affinePrimeMonicLift a
  let I := affineFiberGenIdeal ζ hz hq hF π g
  let M := denseAffinePrimeTriangular (q := q) p a
  let N := denseCertificateMatrix M
  let col := fun j : Fin q => V (affinePrimeTriangularRaw π g d j)
  let f₀ := Fintype.linearCombination K[X] col
  have Hspan : LinearMap.range f₀ = affineIdealModule I := by
    rw [Fintype.range_linearCombination]
    exact affinePrimeTriangular_span ζ hz hq hF π a φ hlift hφ
  let f : (Fin q → K[X]) →ₗ[K[X]] ↥(affineIdealModule I) :=
    f₀.codRestrict _ (fun u => Hspan ▸ ⟨u,rfl⟩)
  have HM (u : Fin q → K[X]) : (b₀).equivFun (f₀ u) = N *ᵥ u := by
    rw [Fintype.linearCombination_apply]
    have H := map_sum (b₀).equivFun.toLinearMap (fun j => u j • col j) Finset.univ
    change (b₀).equivFun (∑ j, u j • col j) = ∑ j, (b₀).equivFun (u j • col j) at H
    rw [H]
    funext i
    rw [Finset.sum_apply]
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    rw [LinearEquiv.map_smul]
    change u j * (b₀).repr (col j) i = denseCertificatePolynomial (M i j) * u j
    rw [denseAffinePrimeTriangular_repr ζ hz hq hF (F := F)]
    exact mul_comm _ _
  have hdet : N.det ≠ 0 := by
    have hu : N.IsUpperTriangular := by
      intro i j hij
      change denseCertificatePolynomial (M i j) = 0
      rw [denseAffinePrimeTriangular_coeff]
      exact coeff_eq_zero_of_natDegree_lt
        ((affinePrimeTriangularRaw_natDegree_le _ _ _).trans_lt hij)
    apply hu.det_ne_zero_iff.mpr
    intro j
    change denseCertificatePolynomial (M j j) ≠ 0
    rw [denseAffinePrimeTriangular_coeff, affinePrimeTriangularRaw]
    by_cases hj : j.val<d
    · simpa [hj,coeff_C_mul_X_pow] using (Fact.out : Irreducible π).ne_zero
    · rw [ite_eq_right hj, coeff_mul_X_pow', ite_eq_left (by omega),
        show j.val-(j.val-d)=d by omega, affinePrimeMonicLift_coeff, ite_eq_left rfl]
      exact one_ne_zero
  have hfi : Function.Injective f := by
    intro x y he
    have hh : N *ᵥ x = N *ᵥ y :=
      (HM x).symm.trans ((congrArg (fun z : ↥(affineIdealModule I) => (b₀).equivFun z.val) he).trans (HM y))
    apply sub_eq_zero.mp
    by_contra hn
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp
      ⟨x-y,hn,by rw [Matrix.mulVec_sub,hh,sub_self]⟩)
  have hfs : Function.Surjective f := by
    intro x
    have hx : x.val ∈ LinearMap.range f₀ := Hspan.symm ▸ x.property
    obtain ⟨u,hu⟩ := hx
    exact ⟨u,Subtype.ext hu⟩
  let b := Module.Basis.ofEquivFun (LinearEquiv.ofBijective f ⟨hfi,hfs⟩).symm
  have hb : affineIdealMatrix ζ hz hq hF b = N := by
    have H (u : Fin q → K[X]) : affineIdealMatrix ζ hz hq hF b *ᵥ u = N *ᵥ u := by
      rw [affineIdealMatrix_mulVec]
      exact HM u
    apply Matrix.ext
    intro i j
    have E := H (Pi.single j 1)
    simp only [Matrix.mulVec_single, MulOpposite.op_one, one_smul] at E
    exact congrFun E i
  have hc (j : Fin q) : affinePresentationValue ζ hz hq hF
      (denseAffineRawPolynomial (fun i => M i j)) = col j := by
    apply (b₀).equivFun.injective
    funext i
    change (b₀).repr (affinePresentationValue ζ hz hq hF
      (denseAffineRawPolynomial (fun k => M k j))) i = (b₀).repr (col j) i
    rw [denseAffineRawPolynomial_value, (b₀).repr_sum_self]
    exact denseAffinePrimeTriangular_repr ζ hz hq hF p a i j
  refine ⟨?_, b,hb⟩
  change Ideal.span (Set.range (fun j => affinePresentationValue ζ hz hq hF
    (denseAffineRawPolynomial (fun i => M i j)))) = I
  simp_rw [hc]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change col j ∈ affineIdealModule I
    rw [← Hspan, Fintype.range_linearCombination]
    exact Submodule.subset_span (Set.mem_range_self _)
  · intro x hx
    have E : x ∈ LinearMap.range f₀ := Hspan.symm ▸ hx
    obtain ⟨u,rfl⟩ := E
    rw [Fintype.linearCombination_apply]
    apply Ideal.sum_mem
    intro j _
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self j))

/-- Direct bootstrapping of the q-column product stage for the actual
place specified by a certified monic residue factor. No span witness
matrices or general HNF/basis producer are needed for this first ideal. -/
theorem denseAffinePrimeTriangular_actualPlace (p : Fin u → K)
    [Fact (Irreducible (denseCertificatePolynomial p))]
    (a : Fin d → Fin v → K) (φ : (AdjoinRoot (denseCertificatePolynomial p))[X])
    (hi : Irreducible φ) (hm : φ.Monic) (hd : φ.natDegree = d)
    (ha : ∀ j : Fin d, AdjoinRoot.mk (denseCertificatePolynomial p)
      (denseCertificatePolynomial (a j)) = φ.coeff j.val)
    (hφ : φ ∣ (equation F q).map (AdjoinRoot.mk (denseCertificatePolynomial p))) :
    ∃ r : P,
      r.asIdeal.under K[X] = Ideal.span {denseCertificatePolynomial p} ∧
      let M := denseAffinePrimeTriangular (q := q) p a
      denseAffinePacketSpan ζ hz hq hF (fun j i => M i j) =
        effectiveAffineIdeal (Finsupp.single r 1) ∧
        ∃ b : Module.Basis (Fin q) K[X] ↥(affineIdealModule r.asIdeal),
          affineIdealMatrix ζ hz hq hF b = denseCertificateMatrix M := by
  have E := affinePrimeMonicLift_map (AdjoinRoot.mk (denseCertificatePolynomial p)) a φ hm hd ha
  obtain ⟨r,hr,hπ⟩ := affineFiberFactor_actualPlace ζ hz hq hF _ φ hi hφ _ E
  refine ⟨r,hπ,?_⟩
  rw [effectiveAffineIdeal_single_exponent, pow_one, hr]
  exact denseAffinePrimeTriangular_basis ζ hz hq hF p a φ E hφ

end
end PrimeFieldFactorization.RiemannRoch
