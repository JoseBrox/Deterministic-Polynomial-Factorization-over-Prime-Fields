module

public import FactorizationAlgebra.RetainedMarkedLevelPacket

/-! Explicit original affine rows for any finite collection of distinct
ramified marks. Dense polynomial products replace a proposed HNF. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial PrimeFieldFactorization IsDedekindDomain
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}

def mergedMarkWidth : List (K × ℕ) → ℕ
  | [] => 1
  | a :: l => a.2 + 2 + mergedMarkWidth l

/-- At each step the checked convolution materializes the product in a
vector, so later coefficient access does not rerun previous products. -/
def denseMergedMarkCoordinate (i : Fin q) : (l : List (K × ℕ)) → DenseMaskRow K (mergedMarkWidth l)
  | [] => fun _ => 1
  | a :: l =>
    let p : DownstairsScalarPacket K := ⟨a.2+2, Vector.ofFn (denseMarkedLevelBasis a.1 a.2 i i)⟩
    let r : DownstairsScalarPacket K := ⟨mergedMarkWidth l, Vector.ofFn (denseMergedMarkCoordinate i l)⟩
    (p.mul r).coeffs.get

/-- The diagonal matrix in the original power basis, not in new local coordinates. -/
def denseMergedMarkBasis (l : List (K × ℕ)) :
    Fin q → Fin q → DenseMaskRow K (mergedMarkWidth l) :=
  fun i j => if i = j then denseMergedMarkCoordinate i l else 0

noncomputable def mergedMarkLinearPower (i : Fin q) (a : K × ℕ) : K[X] :=
  (X-C a.1) ^ markedLevelExponent a.2 i

noncomputable def mergedMarkCoordinatePoly (i : Fin q) (l : List (K × ℕ)) : K[X] :=
  (l.map (mergedMarkLinearPower i)).prod

local notation "poly" => denseCertificatePolynomial

omit [Field K] in
private theorem mergedMarkVectorGet {n : ℕ} (a : Fin n → K) : (Vector.ofFn a).get = a := by
  funext j
  change (Vector.ofFn a)[j.val] = a j
  simp

theorem denseMergedMarkCoordinate_exact (i : Fin q) (l : List (K × ℕ)) :
    poly (denseMergedMarkCoordinate i l) = mergedMarkCoordinatePoly i l := by
  induction l with
  | nil =>
    change poly (fun _ : Fin 1 => (1 : K)) = 1
    rw [denseCertificatePolynomial,Fin.sum_univ_one]
    simp
  | cons a l ih =>
    let p : DownstairsScalarPacket K := ⟨a.2+2, Vector.ofFn (denseMarkedLevelBasis a.1 a.2 i i)⟩
    let r : DownstairsScalarPacket K := ⟨mergedMarkWidth l, Vector.ofFn (denseMergedMarkCoordinate i l)⟩
    change (p.mul r).poly = mergedMarkLinearPower i a * mergedMarkCoordinatePoly i l
    rw [DownstairsScalarPacket.mul_value]
    have hp : p.poly = mergedMarkLinearPower i a := by
      change poly (Vector.ofFn (denseMarkedLevelBasis a.1 a.2 i i)).get = _
      rw [mergedMarkVectorGet]
      simpa [mergedMarkLinearPower] using denseMarkedLevelBasis_exact a.1 a.2 i i
    have hr : r.poly = mergedMarkCoordinatePoly i l := by
      change poly (Vector.ofFn (denseMergedMarkCoordinate i l)).get = _
      rw [mergedMarkVectorGet]
      exact ih
    rw [hp,hr]

theorem denseMergedMarkBasis_exact (l : List (K × ℕ)) (i j : Fin q) :
    poly (denseMergedMarkBasis l i j) = if i = j then mergedMarkCoordinatePoly i l else 0 := by
  by_cases h : i = j
  · simp [denseMergedMarkBasis,h,denseMergedMarkCoordinate_exact]
  · simp [denseMergedMarkBasis,h,denseCertificatePolynomial]

section Geometry
variable [DecidableEq K] [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F q
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L

variable (hsep : F.Separable) (l : List (K × ℕ))
variable (hroot : ∀ a ∈ l, F.IsRoot a.1)
local notation "S" => {a // a ∈ l.toFinset}

noncomputable def mergedMarkPlace (a : S) : P :=
  markedAffineCenter (q := q) hsep a.val.1 (hroot a.val (List.mem_toFinset.mp a.property))

noncomputable def mergedMarkExponent : P →₀ ℕ :=
  ∑ a : S, Finsupp.single (mergedMarkPlace (q := q) hsep l hroot a) a.val.2

variable (hnd : (l.map Prod.fst).Nodup)

include hnd in
private theorem mergedMarkPlace_injective :
    Function.Injective (mergedMarkPlace (q := q) hsep l hroot) := by
  intro a b hab
  have H := congrArg (fun p : P => p.asIdeal.under K[X]) hab
  rw [mergedMarkPlace,mergedMarkPlace,markedAffineCenter_under,markedAffineCenter_under] at H
  have E := Polynomial.eq_of_monic_of_associated (monic_X_sub_C a.val.1) (monic_X_sub_C b.val.1)
    (Ideal.span_singleton_eq_span_singleton.mp H)
  have E' := congrArg (fun p : K[X] => p.coeff 0) E
  have hEq : a.val.1 = b.val.1 := by simpa [coeff_sub,coeff_C] using E'
  exact Subtype.ext (List.inj_on_of_nodup_map hnd (List.mem_toFinset.mp a.property)
    (List.mem_toFinset.mp b.property) hEq)

include hnd in
theorem mergedMarkExponent_at (a : S) :
    mergedMarkExponent (q := q) hsep l hroot (mergedMarkPlace (q := q) hsep l hroot a) = a.val.2 := by
  classical
  unfold mergedMarkExponent
  rw [sum_apply,Finset.sum_eq_single a]
  · simp
  · intro j _ hj
    have H := mergedMarkPlace_injective (q := q) hsep l hroot hnd
    exact Finsupp.single_eq_of_ne (fun he => hj ((H he).symm))
  · simp

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem mergedMarkExponent_off (p : P)
    (hp : ∀ a : S, mergedMarkPlace (q := q) hsep l hroot a ≠ p) :
    mergedMarkExponent hsep l hroot p = 0 := by
  classical
  unfold mergedMarkExponent
  rw [sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  exact Finsupp.single_eq_of_ne (Ne.symm (hp a))

include hnd in
omit [NeZero q] in
private theorem mergedMarkCoordinatePoly_finset (i : Fin q) :
    mergedMarkCoordinatePoly i l = ∏ a ∈ l.toFinset, mergedMarkLinearPower i a := by
  exact (List.prod_toFinset (mergedMarkLinearPower i) (List.Nodup.of_map Prod.fst hnd)).symm

include hnd in
omit [NeZero q] in
private theorem mergedMarkCoordinate_dvd_iff (i : Fin q) (x : K[X]) :
    mergedMarkCoordinatePoly i l ∣ x ↔ ∀ a ∈ l.toFinset, mergedMarkLinearPower i a ∣ x := by
  rw [mergedMarkCoordinatePoly_finset l hnd]
  constructor
  · intro h a ha
    exact (Finset.dvd_prod_of_mem _ ha).trans h
  · apply Finset.prod_dvd_of_coprime
    intro a ha b hb hab
    have H : a.1 ≠ b.1 := fun e => hab
      (List.inj_on_of_nodup_map hnd (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) e)
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne H).isUnit).pow

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0)
local notation "b₀" => affineMonomialBasis D.zeta hz hq hsep.squarefree
local notation "exps" => mergedMarkExponent (q := q) hsep l hroot
local notation "I" => effectiveAffineIdeal exps

include hnd in
/-- Membership in the actual merged prime-power ideal, including zero and
components with zero exponent, is simultaneous coordinate divisibility. -/
theorem effectiveAffineMergedMark_mem (x : B) :
    x ∈ I ↔ ∀ i, mergedMarkCoordinatePoly i l ∣ (b₀).repr x i := by
  classical
  rw [effectiveAffineIdeal_mem_iff_pow]
  constructor
  · intro h i
    apply (mergedMarkCoordinate_dvd_iff l hnd i _).mpr
    intro a ha
    let j : S := ⟨a,ha⟩
    have H := h (mergedMarkPlace (q := q) hsep l hroot j)
    rw [mergedMarkExponent_at hsep l hroot hnd] at H
    exact ((markedPrimePow_mem_rows D hz hq hsep a.1 (hroot a (List.mem_toFinset.mp ha)) a.2 x).mp H) i
  · intro h p
    by_cases H : ∃ a : S, mergedMarkPlace (q := q) hsep l hroot a = p
    · obtain ⟨a,rfl⟩ := H
      rw [mergedMarkExponent_at hsep l hroot hnd]
      apply (markedPrimePow_mem_rows D hz hq hsep a.val.1
        (hroot a.val (List.mem_toFinset.mp a.property)) a.val.2 x).mpr
      intro i
      exact (mergedMarkCoordinate_dvd_iff l hnd i _).mp (h i) a.val a.property
    · rw [mergedMarkExponent_off hsep l hroot p (fun a h => H ⟨a,h⟩),pow_zero,Ideal.one_eq_top]
      simp

include hnd in
/-- The materialized columns are the matrix of a genuine basis of that ideal. -/
theorem denseMergedMarkBasis_auth :
    ∃ b : Module.Basis (Fin q) K[X] ↥(affineIdealModule I),
      denseCertificateMatrix (denseMergedMarkBasis l) = affineIdealMatrix D.zeta hz hq hsep.squarefree b := by
  let c (i : Fin q) := mergedMarkCoordinatePoly i l
  let g (i : Fin q) := c i • b₀ i
  let lin := Fintype.linearCombination K[X] g
  have hc (i : Fin q) : c i ≠ 0 := by
    change mergedMarkCoordinatePoly i l ≠ 0
    rw [mergedMarkCoordinatePoly_finset l hnd]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (X_sub_C_ne_zero a.1)
  have he (u : Fin q → K[X]) (i : Fin q) : (b₀).repr (lin u) i = c i * u i := by
    let r := (b₀).repr.toLinearMap
    change r (lin u) i = _
    rw [show lin u = ∑ j, u j • g j from Fintype.linearCombination_apply _ _ _,map_sum r,sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [r,g,smul_smul,Module.Basis.repr_self,mul_comm]
    · intro j _ hj
      simp [r,g,smul_smul,Module.Basis.repr_self,hj]
    · simp
  let f : (Fin q → K[X]) →ₗ[K[X]] ↥(affineIdealModule I) := lin.codRestrict _ (fun u => by
    change lin u ∈ I
    rw [effectiveAffineMergedMark_mem hsep l hroot hnd D hz hq]
    intro i
    rw [he]
    exact dvd_mul_right _ _)
  have hInj : Function.Injective f := by
    intro x y heq
    have H := congrArg Subtype.val heq
    change lin x = lin y at H
    funext j
    apply mul_left_cancel₀ (hc j)
    simpa only [he] using congrArg (fun z => (b₀).repr z j) H
  have hSur : Function.Surjective f := by
    intro x
    have hx : ∀ i, c i ∣ (b₀).repr (x : B) i :=
      (effectiveAffineMergedMark_mem hsep l hroot hnd D hz hq x).mp x.property
    choose u hu using hx
    refine ⟨u,Subtype.ext ?_⟩
    change lin u = (x : B)
    apply (b₀).repr.injective
    apply Finsupp.ext
    intro i
    exact (he _ i).trans (hu i).symm
  let E := LinearEquiv.ofBijective f ⟨hInj,hSur⟩
  let b := (Pi.basisFun K[X] (Fin q)).map E
  refine ⟨b,?_⟩
  apply Matrix.ext
  intro i j
  rw [affineIdealMatrix,LinearMap.toMatrix_apply,Module.Basis.map_apply]
  change poly (denseMergedMarkBasis l i j) = (b₀).repr (lin ((Pi.basisFun K[X] (Fin q)) j)) i
  rw [he,denseMergedMarkBasis_exact]
  simp only [Pi.basisFun_apply,Pi.single_apply]
  by_cases hij : i = j
  · simp [hij,c]
  · simp [hij]

end Geometry

/-- The selected runner reads each correction fraction unchanged. The
literal signed sheet entries include C−B and W−λD in that order. -/
def mergedMarkLevelPacket (l : List (K × ℕ)) (N s : ℕ)
    (inf last c b : Fin q → ℤ) (C B : AffineSupportFractionPacket K q) :
    RetainedFactorFreeLevel K q where
  affine := ⟨mergedMarkWidth l, denseMergedMarkBasis l, C, B⟩
  req := fun j => c j - b j - (markedSheetLambda inf j - markedSheetChain N last s j)

section PacketGeometry
variable [DecidableEq K] [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F q
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L

variable (hsep : F.Separable) (l : List (K × ℕ))
variable (hroot : ∀ a ∈ l, F.IsRoot a.1)
local notation "S" => {a // a ∈ l.toFinset}
local notation "exps" => mergedMarkExponent (q := q) hsep l hroot

def mergedMarkFiniteEmbedding : P ↪ CoverPrincipalPlace F q := ⟨Sum.inl,Sum.inl_injective⟩

/-- The original divisor with the merged effective finite part and
the input signed infinity vector, with no supplied lattice. -/
noncomputable def mergedMarkDivisor (inf : Fin q → ℤ) : V :=
  Finsupp.embDomain mergedMarkFiniteEmbedding ((mergedMarkExponent (q := q) hsep l hroot).mapRange ((↑) : ℕ → ℤ) rfl) +
    infinityDivisorOfSheets inf

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem mergedMarkDivisor_affine (inf : Fin q → ℤ) (p : P) :
    mergedMarkDivisor hsep l hroot inf (.inl p) = (exps p : ℤ) := by
  rw [mergedMarkDivisor,add_apply,infinityDivisorOfSheets_affine,add_zero]
  exact Finsupp.embDomain_apply_self mergedMarkFiniteEmbedding _ p

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem mergedMarkDivisor_infinity (inf : Fin q → ℤ) (j : Fin q) :
    mergedMarkDivisor hsep l hroot inf (.inr j) = inf j := by
  rw [mergedMarkDivisor,add_apply,infinityDivisorOfSheets_infinity,Finsupp.embDomain_of_notMem_range,zero_add]
  rintro ⟨a,h⟩
  exact Sum.inl_ne_inr h

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- These coordinates include the literal weighted merge of the public
first ramification lifts, not merely a linearly equivalent divisor. -/
theorem mergedMarkDivisor_lifts :
    mergedMarkDivisor hsep l hroot (fun j => if j = 0 then -(∑ a : S, (a.val.2 : ℤ)) else 0) =
      ∑ a : S, a.val.2 • firstRamificationLift (q := q) hsep a.val.1
        (hroot a.val (List.mem_toFinset.mp a.property)) := by
  classical
  apply Finsupp.ext
  intro u
  rw [sum_apply]
  cases u with
  | inl p =>
    rw [mergedMarkDivisor_affine,mergedMarkExponent,sum_apply,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro a _
    have E : firstRamificationLift (q := q) hsep a.val.1
        (hroot a.val (List.mem_toFinset.mp a.property)) (.inl p) =
        if p = mergedMarkPlace (q := q) hsep l hroot a then 1 else 0 := by
      by_cases hp : p = mergedMarkPlace (q := q) hsep l hroot a
      · rw [ite_eq_left hp,hp]
        simp [firstRamificationLift,mergedMarkPlace]
      · rw [ite_eq_right hp,firstRamificationLift,sub_apply]
        unfold mergedMarkPlace at hp
        rw [Finsupp.single_eq_of_ne (Sum.inl_injective.ne hp),
          Finsupp.single_eq_of_ne Sum.inl_ne_inr,sub_zero]
    rw [smul_apply,E]
    by_cases h : p = mergedMarkPlace (q := q) hsep l hroot a
    · rw [ite_eq_left h,h,Finsupp.single_eq_same]
      simp
    · rw [ite_eq_right h,Finsupp.single_eq_of_ne h]
      simp
  | inr j =>
    rw [mergedMarkDivisor_infinity]
    by_cases h : j = 0
    · subst j
      simp [firstRamificationLift,Finset.sum_neg_distrib]
    · simp [firstRamificationLift,h]

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0)
variable (hnd : (l.map Prod.fst).Nodup)
local notation "lamD" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

omit [FiniteDimensional (RatFunc K) L] in
private theorem mergedMarkDivisor_lambda_infinity (inf : Fin q → ℤ) (j : Fin q) :
    (lamD (mergedMarkDivisor hsep l hroot inf)) (.inr j) = markedSheetLambda inf j := by
  rw [principalLambda,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_apply,markedSheetLambda]
  change mergedMarkDivisor hsep l hroot inf (.inr j) -
    (coverPrincipalFinsuppDeck D) (mergedMarkDivisor hsep l hroot inf) (.inr j) = _
  rw [coverPrincipalFinsuppDeck_apply]
  change mergedMarkDivisor hsep l hroot inf (.inr j) -
    mergedMarkDivisor hsep l hroot inf (.inr ((finRotate q).symm j)) = _
  rw [mergedMarkDivisor_infinity,mergedMarkDivisor_infinity]

include hnd in
/-- At each retained level the generated matrix and signed target satisfy
the existing factor-free caller. Acquisition of nonunit C/B themselves,
their sheet orders and the last divisor are separate. -/
theorem mergedMarkLevelPacket_auth (N s : ℕ) (inf last c b : Fin q → ℤ)
    (Cpack Bpack : ℕ → AffineSupportFractionPacket K q) (Div : ℕ → V)
    (hDiv : Div s = mergedMarkDivisor hsep l hroot inf)
    (hc : correctionRowValue F q (Cpack s).rows ≠ 0)
    (hb : correctionRowValue F q (Bpack s).rows ≠ 0)
    (hC : ∀ j, c j = coverPrincipalFinsupp D (factorFreePacketUnit (F := F) (Cpack s)) (.inr j))
    (hB : ∀ j, b j = coverPrincipalFinsupp D (factorFreePacketUnit (F := F) (Bpack s)) (.inr j)) :
    RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree
      (mergedMarkLevelPacket l N s inf last c b (Cpack s) (Bpack s)) (Div s)
      (preparedS2Target D (retainedPrincipalTarget D N Div (infinityDivisorOfSheets last))
        (fun i => factorFreePacketUnit (F := F) (Cpack i))
        (fun i => factorFreePacketUnit (F := F) (Bpack i)) s) := by
  obtain ⟨basis,hbasis⟩ := denseMergedMarkBasis_auth hsep l hroot hnd D hz hq
  refine ⟨⟨exps,basis,hbasis,?_⟩,hc,hb,?_⟩
  · intro p
    rw [hDiv,mergedMarkDivisor_affine]
  · funext j
    change c j - b j - (markedSheetLambda inf j - markedSheetChain N last s j) = _
    rw [preparedPrincipalInfinity,preparedS2Target,sub_apply,sub_apply,retainedPrincipalTarget,sub_apply,
      hDiv,mergedMarkDivisor_lambda_infinity hsep l hroot D,markedSheetChain_value D,hC,hB]

end PacketGeometry
end PrimeFieldFactorization.RiemannRoch
