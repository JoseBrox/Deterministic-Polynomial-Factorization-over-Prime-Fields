module

public import FactorizationAlgebra.BranchS2Caller
public import FactorizationAlgebra.PrincipalCircuit
public import FactorizationAlgebra.HermiteInfinityMeet

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain PrimeFieldFactorization

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

variable {K : Type} [Field K]
variable (F : K[X]) (q : ℕ) [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]

/-- Raw affine rows for one fraction. Neither row is evaluated at a mark
until after the entire signed correction has been assembled. -/
structure CorrectionRows (K : Type) [Field K] where
  num : K[X][X]
  den : K[X][X]

/-- The three leaves of the actual signed correction formula, not a
claim that the public test already produces such a payload. -/
structure RetainedCorrectionRows (K : Type) [Field K] where
  infinityCorrection : CorrectionRows K
  reductionCorrection : CorrectionRows K
  sectionFunction : CorrectionRows K

def correctionRowValue (P : CorrectionRows K) : CoverFunctionField F q :=
  branchCoverMk F q P.num / branchCoverMk F q P.den

def correctionReduce (P : K[X][X]) : K[X][X] :=
  P %ₘ equation F q

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem correctionReduce_image (P : K[X][X]) :
    branchCoverMk F q (correctionReduce F q P) = branchCoverMk F q P := by
  change coverChartMap F q (AdjoinRoot.mk (equation F q) (P %ₘ equation F q)) = _
  apply congrArg (coverChartMap F q)
  have he := congrArg (AdjoinRoot.mk (equation F q)) (modByMonic_add_div P (equation F q))
  simpa only [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero] using he

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem correctionReduce_reduced (P : K[X][X]) :
    (correctionReduce F q P).natDegree < q := by
  have hm : (equation F q).Monic := monic_X_pow_sub_C _ (NeZero.ne q)
  have hd : (equation F q).natDegree = q := natDegree_X_pow_sub_C F
  have h1 : equation F q ≠ 1 := by
    intro he
    rw [he, natDegree_one] at hd
    exact (NeZero.ne q) hd.symm
  simpa only [correctionReduce, hd] using natDegree_modByMonic_lt P hm h1

theorem correctionReduce_nonzero_iff (P : K[X][X]) :
    correctionReduce F q P ≠ 0 ↔ branchCoverMk F q P ≠ 0 := by
  rw [← correctionReduce_image F q P]
  apply not_congr
  change _ ↔ coverChartMap F q (AdjoinRoot.mk (equation F q) (correctionReduce F q P)) = 0
  have hm : (equation F q).Monic := monic_X_pow_sub_C _ (NeZero.ne q)
  have he : correctionReduce F q P %ₘ equation F q = correctionReduce F q P := by
    apply (modByMonic_eq_self_iff hm).mpr
    apply degree_lt_degree
    rw [show (equation F q).natDegree = q from natDegree_X_pow_sub_C F]
    exact correctionReduce_reduced F q P
  rw [← map_zero (coverChartMap F q), (coverChartMap_injective F (NeZero.ne q)).eq_iff,
    AdjoinRoot.mk_eq_zero, ← modByMonic_eq_zero_iff_dvd hm, he]

/-- Two multiplication gates and one inversion, as fraction arithmetic.
Monic remainders between products keep all intermediate outputs q-reduced.
In particular the old denominator of the section g goes to the numerator. -/
def retainedCircuitRows (r : RetainedCorrectionRows K) : CorrectionRows K :=
  let C := r.infinityCorrection
  let B := r.reductionCorrection
  let g := r.sectionFunction
  ⟨correctionReduce F q (C.num * correctionReduce F q (B.den * g.den)),
   correctionReduce F q (C.den * correctionReduce F q (B.num * g.num))⟩

/-- The actual field value of the same three leaves. This is the
field-group specialization of PrincipalCircuit.principalCorrection
when all three leaves are nonzero. -/
def retainedCorrectionValue (r : RetainedCorrectionRows K) : CoverFunctionField F q :=
  correctionRowValue F q r.infinityCorrection *
    (correctionRowValue F q r.reductionCorrection *
      correctionRowValue F q r.sectionFunction)⁻¹

omit [NeZero q] in
theorem retainedCorrectionValue_principalCorrection (r : RetainedCorrectionRows K)
    (hc : correctionRowValue F q r.infinityCorrection ≠ 0)
    (hb : correctionRowValue F q r.reductionCorrection ≠ 0)
    (hg : correctionRowValue F q r.sectionFunction ≠ 0) :
    retainedCorrectionValue F q r =
      (↑(PrincipalCircuit.principalCorrection (G := (CoverFunctionField F q)ˣ)
        (Units.mk0 _ hc) (Units.mk0 _ hb) (Units.mk0 _ hg)) : CoverFunctionField F q) := by
  simp [retainedCorrectionValue, PrincipalCircuit.principalCorrection]

omit [NeZero q] in
private theorem branchCoverMk_mul (A B : K[X][X]) :
    branchCoverMk F q (A * B) = branchCoverMk F q A * branchCoverMk F q B :=
  map_mul ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q))) A B

/-- The two normalized rows alone detect whether all six represented leaf rows
are nonzero in the actual Kummer field. The positive branch supplies the
cross-multiplied identity required by the weighted S2 caller, not an input. -/
theorem retainedCircuitRows_exact (r : RetainedCorrectionRows K)
    (hn : (retainedCircuitRows F q r).num ≠ 0) (hd : (retainedCircuitRows F q r).den ≠ 0) :
    let p := retainedCircuitRows F q r
    p.num.natDegree < q ∧ p.den.natDegree < q ∧
    branchCoverMk F q p.den ≠ 0 ∧
    branchCoverMk F q p.num = retainedCorrectionValue F q r * branchCoverMk F q p.den ∧
    correctionRowValue F q r.infinityCorrection ≠ 0 ∧
    correctionRowValue F q r.reductionCorrection ≠ 0 ∧
    correctionRowValue F q r.sectionFunction ≠ 0 ∧ retainedCorrectionValue F q r ≠ 0 := by
  have hden : branchCoverMk F q (retainedCircuitRows F q r).den ≠ 0 := by
    rw [retainedCircuitRows, correctionReduce_image]
    rw [retainedCircuitRows, correctionReduce_nonzero_iff] at hd
    exact hd
  simp only [retainedCircuitRows, correctionReduce_nonzero_iff] at hn hd
  have hnf := hn
  have hdf := hd
  simp only [branchCoverMk_mul, correctionReduce_image] at hnf hdf
  have Cn := (mul_ne_zero_iff.mp hnf).1
  have Cd := (mul_ne_zero_iff.mp hdf).1
  have Bd := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hnf).2).1
  have gd := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hnf).2).2
  have Bn := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hdf).2).1
  have gn := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hdf).2).2
  have hc := div_ne_zero Cn Cd
  have hb := div_ne_zero Bn Bd
  have hg := div_ne_zero gn gd
  refine ⟨correctionReduce_reduced F q _, correctionReduce_reduced F q _,
    hden, ?_, hc,hb,hg,
    mul_ne_zero hc (inv_ne_zero (mul_ne_zero hb hg))⟩
  simp only [retainedCircuitRows, correctionReduce_image, branchCoverMk_mul,
    retainedCorrectionValue, correctionRowValue]
  field_simp


section MeetRows

variable {I : Type*} [Fintype I]

/-- At the Hermite meet, use the actual supplied kernel vector and the
same multipliers as sectionValue. The columns have a shared scalar
polynomial denominator, so the resulting section uses it just once. -/
def meetSectionCorrectionRows (den : K[X]) (columns : I → K[X][X]) (width : I → ℕ)
    (u : RiemannRoch.CoeffIndex width → K) : CorrectionRows K :=
  ⟨∑ i, C (RiemannRoch.multipliers width u i) * columns i, C den⟩

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem branchCoverMk_C (P : K[X]) :
    branchCoverMk F q (C P) =
      algebraMap (RatFunc K) (CoverFunctionField F q) (algebraMap K[X] (RatFunc K) P) := by
  exact coverChartMap_of F q P

omit [NeZero q] in
private theorem branchCoverMk_C_eq_aeval (P : K[X]) :
    branchCoverMk F q (C P) = aeval (branchCoverMk F q (C X)) P := by
  let e : K[X] →+* CoverFunctionField F q :=
    ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q))).comp C
  have he : e = (aeval (branchCoverMk F q (C X))).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      change branchCoverMk F q (C (C a)) = (aeval (branchCoverMk F q (C X))) (C a)
      rw [aeval_C, branchCoverMk_C]
      change algebraMap (RatFunc K) (CoverFunctionField F q)
        (algebraMap K[X] (RatFunc K) (algebraMap K K[X] a)) = _
      rw [← IsScalarTower.algebraMap_apply K K[X] (RatFunc K),
        ← IsScalarTower.algebraMap_apply K (RatFunc K) (CoverFunctionField F q)]
    · change branchCoverMk F q (C X) = (aeval (branchCoverMk F q (C X))) X
      rw [aeval_X]
  exact RingHom.congr_fun he P

omit [NeZero q] in
/-- No separately supplied section function or equality to it appears in
the finite extraction: the fraction is proved to evaluate to the very
same checked sectionValue, not just another member of the RR space. -/
theorem meetSectionCorrectionRows_value (den : K[X]) (columns : I → K[X][X])
    (basis : I → CoverFunctionField F q)
    (hcolumns : ∀ i, branchCoverMk F q (columns i) =
      basis i * branchCoverMk F q (C den))
    (hden : den ≠ 0) (width : I → ℕ) (u : RiemannRoch.CoeffIndex width → K) :
    correctionRowValue F q (meetSectionCorrectionRows den columns width u) =
      RiemannRoch.sectionValue (branchCoverMk F q (C X)) basis width u := by
  have hd : branchCoverMk F q (C den) ≠ 0 := by
    rw [branchCoverMk_C]
    exact (map_ne_zero_iff _ (algebraMap (RatFunc K) (CoverFunctionField F q)).injective).mpr
      ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hden)
  change branchCoverMk F q (∑ i, C (RiemannRoch.multipliers width u i) * columns i) /
    branchCoverMk F q (C den) = _
  rw [div_eq_iff hd]
  rw [RiemannRoch.sectionValue, RiemannRoch.hermiteEval, Finset.sum_mul]
  change ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q))) (∑ i, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change branchCoverMk F q (C (RiemannRoch.multipliers width u i) * columns i) = _
  rw [branchCoverMk_mul, branchCoverMk_C_eq_aeval, hcolumns, mul_assoc]

/-- Build the same three-leaf payload directly from the finite meet
coordinates and the two supplied correction fractions. -/
def retainedRowsFromMeet (C B : CorrectionRows K) (den : K[X]) (columns : I → K[X][X])
    (width : I → ℕ) (u : RiemannRoch.CoeffIndex width → K) : RetainedCorrectionRows K :=
  ⟨C,B,meetSectionCorrectionRows den columns width u⟩

omit [NeZero q] in
theorem retainedRowsFromMeet_value (C B : CorrectionRows K) (den : K[X])
    (columns : I → K[X][X]) (basis : I → CoverFunctionField F q)
    (hcolumns : ∀ i, branchCoverMk F q (columns i) =
      basis i * branchCoverMk F q (Polynomial.C den))
    (hden : den ≠ 0) (width : I → ℕ) (u : RiemannRoch.CoeffIndex width → K) :
    retainedCorrectionValue F q (retainedRowsFromMeet C B den columns width u) =
      correctionRowValue F q C *
        (correctionRowValue F q B *
          RiemannRoch.sectionValue (branchCoverMk F q (Polynomial.C X)) basis width u)⁻¹ := by
  unfold retainedCorrectionValue retainedRowsFromMeet
  simp only [meetSectionCorrectionRows_value F q den columns basis hcolumns hden width u]

end MeetRows

section Divisor

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local instance : IsDedekindDomain (CoverAffineIntegral F q) :=
  integralClosure.isDedekindDomain K[X] (RatFunc K) (CoverFunctionField F q)

local instance : IsFractionRing (CoverAffineIntegral F q) (CoverFunctionField F q) :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) (CoverFunctionField F q)

omit [NeZero q] in
/-- Same signs as the public correction: div(C/(Bg)) = div C - div B - div g. -/
theorem retainedCorrectionCoeff (r : RetainedCorrectionRows K)
    (hc : correctionRowValue F q r.infinityCorrection ≠ 0)
    (hb : correctionRowValue F q r.reductionCorrection ≠ 0)
    (hg : correctionRowValue F q r.sectionFunction ≠ 0)
    (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
    coverAffinePrincipalCoeff F q (retainedCorrectionValue F q r) p =
      coverAffinePrincipalCoeff F q (correctionRowValue F q r.infinityCorrection) p -
      coverAffinePrincipalCoeff F q (correctionRowValue F q r.reductionCorrection) p -
      coverAffinePrincipalCoeff F q (correctionRowValue F q r.sectionFunction) p := by
  let v := p.valuation (CoverFunctionField F q)
  have hc' := (_root_.map_ne_zero v).mpr hc
  have hb' := (_root_.map_ne_zero v).mpr hb
  have hg' := (_root_.map_ne_zero v).mpr hg
  change -log (v (_ * (_ * _)⁻¹)) = -log (v _) - -log (v _) - -log (v _)
  rw [← div_eq_mul_inv, map_div₀, map_mul, log_div hc' (mul_ne_zero hb' hg'), log_mul hb' hg']
  omega

end Divisor

section Call

variable [Fintype K] [DecidableEq K]

/-- Consume exactly the optional correction payload at the caller boundary.
Refusal is not a negative principality decision. -/
def callRetainedCircuitS2 (ζ γ : K) (valuationMasks : Fin q → MarkAlgebra F)
    (reply : Option (RetainedCorrectionRows K)) :
    Option ((K[X] × K[X]) ⊕ (Fin q → MarkAlgebra F)) :=
  reply.bind fun r =>
    let p := retainedCircuitRows F q r
    if p.num ≠ 0 ∧ p.den ≠ 0 then callBranchS2 F q ζ γ valuationMasks p.num p.den
    else none

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem callRetainedCircuitS2_missing (ζ γ : K) (valuationMasks : Fin q → MarkAlgebra F) :
    callRetainedCircuitS2 F q ζ γ valuationMasks none = none := rfl

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem callRetainedCircuitS2_zero (ζ γ : K) (valuationMasks : Fin q → MarkAlgebra F)
    (r : RetainedCorrectionRows K)
    (hz : (retainedCircuitRows F q r).num = 0 ∨ (retainedCircuitRows F q r).den = 0) :
    callRetainedCircuitS2 F q ζ γ valuationMasks (some r) = none := by
  rcases hz with h | h <;> simp only [callRetainedCircuitS2, Option.bind_some, h, ne_eq, not_true,
    false_and, and_false, ite_false]

omit [Fintype K] [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F q))] in
private theorem correctionReduce_eq (P : K[X][X]) (h : P.natDegree < q) :
    correctionReduce F q P = P := by
  apply (modByMonic_eq_self_iff (monic_X_pow_sub_C _ (NeZero.ne q))).mpr
  apply degree_lt_degree
  rwa [show (equation F q).natDegree = q from natDegree_X_pow_sub_C F]

omit [Fintype K] [DecidableEq K] [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- A pole in B and a zero in g are not evaluated independently. The
actual two rows are Y/Y, presented to the weighted regularizer. -/
theorem retainedCircuit_pole_zero_rows (hq : 1 < q) :
    retainedCircuitRows F q (⟨⟨1,1⟩,⟨1,X⟩,⟨X,1⟩⟩ : RetainedCorrectionRows K) =
      ⟨X,X⟩ := by
  have hx : correctionReduce F q (X : K[X][X]) = X :=
    correctionReduce_eq F q X (by simpa only [natDegree_X])
  simp only [retainedCircuitRows, mul_one, one_mul, hx]

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
/-- Exact early factor through the new wrapper, not merely through its
downstream caller. Both rows of C are X-a and B=g=1, so the caller
retains the mixed-order split without consulting gamma or the masks. -/
theorem callRetainedCircuitS2_mixed (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (a b : K) (ha : F.IsRoot a) (hb : F.IsRoot b) (hba : b ≠ a)
    (ζ γ : K) (valuationMasks : Fin q → MarkAlgebra F) :
    let P : K[X][X] := C (X - C a)
    callRetainedCircuitS2 F q ζ γ valuationMasks (some ⟨⟨P,P⟩,⟨1,1⟩,⟨1,1⟩⟩) =
      some (.inl (X - C a,F /ₘ (X - C a))) ∧ ProperSplit F (X - C a) (F /ₘ (X - C a)) := by
  let P : K[X][X] := C (X - C a)
  have he : correctionReduce F q P = P :=
    correctionReduce_eq F q P (by simpa only [P,natDegree_C] using (NeZero.pos q))
  have hone : correctionReduce F q (1 : K[X][X]) = 1 :=
    correctionReduce_eq F q 1 (by simpa only [natDegree_one] using (NeZero.pos q))
  have hn : P ≠ 0 := by
    intro hz
    have e := congrArg (fun Q : K[X][X] => (Q.coeff 0).eval b) hz
    simp [P,sub_eq_zero,hba] at e
  have heq : retainedCircuitRows F q (⟨⟨P,P⟩,⟨1,1⟩,⟨1,1⟩⟩ : RetainedCorrectionRows K) =
      ⟨P,P⟩ := by simp only [retainedCircuitRows, mul_one, hone, he]
  obtain ⟨h,hp⟩ := callBranchS2_mixed_root_splits F q hm hs hsep a b ha hb hba ζ γ valuationMasks
  refine ⟨?_,hp⟩
  change callRetainedCircuitS2 F q ζ γ valuationMasks (some ⟨⟨P,P⟩,⟨1,1⟩,⟨1,1⟩⟩) = _
  unfold callRetainedCircuitS2
  rw [Option.bind_some, heq, ite_eq_left (And.intro hn hn)]
  exact h

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Output of a supplied authentic three-leaf correction payload, evaluated
by the actual S2 caller, with no free principal-function rows or same-h
certificate. Divisor equalities below refer to the values of the very
same leaves used by the row program. Acquisition and last-success
selection of such a payload are not asserted by this theorem. -/
theorem callRetainedCircuitS2_exact
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (ζ γ : K) (hζ : IsPrimitiveRoot ζ q)
    (r : RetainedCorrectionRows K)
    (hn : (retainedCircuitRows F q r).num ≠ 0)
    (hd : (retainedCircuitRows F q r).den ≠ 0)
    (Div W Wred Zred : SplitCoverDivisor F q)
    (hW : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q), Sum.inl p ∉ W.support)
    (hWred : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      Wred (Sum.inl p) = W (Sum.inl p) +
        coverAffinePrincipalCoeff F q (correctionRowValue F q r.infinityCorrection) p)
    (hZred : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      Zred (Sum.inl p) = Div (Sum.inl p) -
        Div (Sum.inl (coverGaloisPlacePullback (A := K[X])
          (coverKummerGenerator F q ζ hζ.pow_eq_one) p)) -
        Wred (Sum.inl p) +
        coverAffinePrincipalCoeff F q (correctionRowValue F q r.reductionCorrection) p)
    (hsection : ∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      coverAffinePrincipalCoeff F q (correctionRowValue F q r.sectionFunction) p = -Zred (Sum.inl p))
    (hγ : Algebra.norm (RatFunc K) (retainedCorrectionValue F q r) = coverConstant (γ ^ q))
    (valuationMasks : Fin q → MarkAlgebra F)
    (hmasks : ∀ t (ht : F.IsRoot t) (v : Fin q),
      markSpecialization F t ht (valuationMasks v) =
        if v.val = (branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val then 1 else 0) :
    (∃ g c, callRetainedCircuitS2 F q ζ γ valuationMasks (some r) = some (.inl (g,c)) ∧
      ProperSplit F g c) ∨
    (∃ masks, callRetainedCircuitS2 F q ζ γ valuationMasks (some r) = some (.inr masks) ∧ γ ≠ 0 ∧
      ∀ t (ht : F.IsRoot t),
        ∃ (u : (BranchRing F q t (branchRootProof F q t ht))ˣ) (phase v : Fin q),
          retainedCorrectionValue F q r = branchFieldMap F q t (branchRootProof F q t ht) u ∧
          localResidue (branchEval F q t (branchRootProof F q t ht)) (u : BranchRing F q t _) / γ =
            ζ ^ phase.val ∧
          v.val = (branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val ∧
          ∀ j, markSpecialization F t ht (masks j) = if v + phase = j then 1 else 0) := by
  obtain ⟨hNr,hDr,hden,hrep,hc,hb,hg,hh⟩ := retainedCircuitRows_exact F q r hn hd
  let p := retainedCircuitRows F q r
  have hr : callRetainedCircuitS2 F q ζ γ valuationMasks (some r) =
      callBranchS2 F q ζ γ valuationMasks p.num p.den := by
    unfold callRetainedCircuitS2
    rw [Option.bind_some, ite_eq_left ⟨hn,hd⟩]
  have hdiv (a : HeightOneSpectrum (CoverAffineIntegral F q)) :
      coverAffinePrincipalCoeff F q (retainedCorrectionValue F q r) a =
        Div (Sum.inl a) -
        Div (Sum.inl (coverGaloisPlacePullback (A := K[X])
          (coverKummerGenerator F q ζ hζ.pow_eq_one) a)) -
        W (Sum.inl a) := by
    rw [retainedCorrectionCoeff F q r hc hb hg, hsection, hZred, hWred]
    abel
  rw [hr]
  rcases callBranchS2_exact F q hm hs hsep hpos ζ γ hζ _ hh Div W hW hdiv hγ
    valuationMasks hmasks p.num p.den hNr hDr hden hrep with split | ⟨M,hM,hγ0,b,_,hlocal⟩
  · exact .inl split
  · refine .inr ⟨M,hM,hγ0,?_⟩
    intro t ht
    obtain ⟨u,_,phase,v,hu,_,hp,_,hv,hM⟩ := hlocal t ht
    exact ⟨u,phase,v,hu,hp,hv,hM⟩

end Call
end
end FactorizationAlgebra.CyclicCoverMarks
