module

public import FactorizationAlgebra.RetainedTerminalInverse
public import FactorizationAlgebra.RetainedGlobalBranchLabel

@[expose] public section

open scoped Polynomial BigOperators Nat
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

section Sheets
variable (q : ℕ) [NeZero q]

/-- Inclusive prefix sums, with the last coefficient equal to zero
when the target has total coefficient zero. This is the integral
primitive for the convention (λu)_j = u_j−u_(j−1). -/
def infinitySheetPreimage (w : Fin q → ℤ) (i : Fin q) : ℤ :=
  ∑ j ∈ Finset.range (i.val+1), w (Fin.ofNat q j)

private theorem full_prefix_sum (w : Fin q → ℤ) :
    (∑ j ∈ Finset.range q, w (Fin.ofNat q j)) = ∑ j : Fin q, w j := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => w (Fin.ofNat q j))]
  simp

private theorem rotate_predecessor_zero_size :
    ((finRotate q).symm (0 : Fin q)).val + 1 = q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  have he : (finRotate (n+1)).symm (0 : Fin (n+1)) = Fin.last n :=
    (finRotate (n+1)).symm_apply_eq.mpr finRotate_last.symm
  rw [he,Fin.val_last,Nat.succ_eq_add_one]

theorem infinitySheetPreimage_exact (w : Fin q → ℤ) (hw : (∑ j : Fin q, w j) = 0) :
    terminalSheetLambda q (infinitySheetPreimage q w) = w := by
  funext i
  change (∑ j ∈ Finset.range (i.val+1), w (Fin.ofNat q j)) -
    (∑ j ∈ Finset.range (((finRotate q).symm i).val+1), w (Fin.ofNat q j)) = w i
  by_cases hi : i = 0
  · subst i
    rw [rotate_predecessor_zero_size,full_prefix_sum,hw,sub_zero]
    simp
  · rw [coe_finRotate_symm_of_ne_zero hi, show i.val-1+1 = i.val by
      have := Fin.val_ne_zero_iff.mpr hi; omega, Finset.sum_range_succ, Fin.ofNat_val_eq_self]
    exact add_sub_cancel_left _ _

/-- The sign of the degree residue is fixed by the deck orientation:
the moment of u−σu is minus the mass of u. -/
theorem infinitySheetLambda_moment (u : Fin q → ℤ) :
    terminalSheetMoment q (terminalSheetLambda q u) =
      -(↑(∑ j : Fin q, u j) : ZMod q) := by
  rw [terminalSheetLambda,map_sub]
  have hw (i : Fin q) : ((finRotate q i).val : ZMod q) = (i.val : ZMod q) + 1 := by
    rw [finRotate_apply]
    change (((i.val + (1 : Fin q).val) % q : ℕ) : ZMod q) = _
    rw [ZMod.natCast_mod,Nat.cast_add,Fin.val_one',ZMod.natCast_mod,Nat.cast_one]
  have H : terminalSheetMoment q (terminalSheetShift q u) =
      terminalSheetMoment q u + (↑(∑ j : Fin q, u j) : ZMod q) := by
    change (∑ i, (i.val : ZMod q) * (u ((finRotate q).symm i) : ZMod q)) =
      (∑ i, (i.val : ZMod q) * (u i : ZMod q)) + (∑ i, u i : ℤ)
    calc
      _ = ∑ i : Fin q, ((finRotate q i).val : ZMod q) * (u i : ZMod q) :=
        (Fintype.sum_equiv (finRotate q) _ _ fun i => by simp).symm
      _ = _ := by simp only [hw,add_mul,one_mul,Finset.sum_add_distrib,Int.cast_sum]
  rw [H]
  abel

private theorem sheetLambda_mass_zero (v : Fin q → ℤ) :
    (∑ j : Fin q, terminalSheetLambda q v j) = 0 := by
  change (∑ j : Fin q, (v j - v ((finRotate q).symm j))) = 0
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (Fintype.sum_equiv (finRotate q) _ _ fun i => by simp)

end Sheets

section Divisor

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Embed a coefficient row at the actual named infinity places. -/
def infinityDivisorOfSheets (v : Fin q → ℤ) : SplitCoverDivisor F q :=
  ∑ j : Fin q, Finsupp.single (Sum.inr j) (v j)

/-- Read the actual named infinity coordinates, with no affine rescaling. -/
def infinityDivisorSheets (w : SplitCoverDivisor F q) : Fin q → ℤ := fun i => w (Sum.inr i)

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
@[simp] theorem infinityDivisorOfSheets_affine (v : Fin q → ℤ)
    (p : HeightOneSpectrum (CoverAffineIntegral F q)) :
    infinityDivisorOfSheets (F := F) v (Sum.inl p) = 0 := by
  classical
  rw [infinityDivisorOfSheets,_root_.sum_apply]
  simp only [Finsupp.single_apply,reduceCtorEq,ite_false,Finset.sum_const_zero]

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
@[simp] theorem infinityDivisorOfSheets_infinity (v : Fin q → ℤ) (i : Fin q) :
    infinityDivisorOfSheets (F := F) v (Sum.inr i) = v i := by
  classical
  rw [infinityDivisorOfSheets,_root_.sum_apply]
  simp [Finsupp.single_apply]

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] in
@[simp] theorem infinityDivisorSheets_leftInv (v : Fin q → ℤ) :
    infinityDivisorSheets (infinityDivisorOfSheets (F := F) v) = v :=
  funext (infinityDivisorOfSheets_infinity v)

omit [NeZero q] [IsGalois (RatFunc K) (CoverFunctionField F q)] in
theorem infinityDivisorOfSheets_degree (v : Fin q → ℤ) :
    splitCoverDivisorDegree (infinityDivisorOfSheets (F := F) v) = ∑ i, v i := by
  classical
  rw [infinityDivisorOfSheets,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (Finsupp.single (Sum.inr i) (v i) : SplitCoverDivisor F q).sum
    (fun p c => coverPlaceDegree p * c) = _
  rw [Finsupp.sum_single_index (mul_zero _)]
  exact one_mul _

private theorem lambda_infinityDivisorOfSheets (Inf : SplitKummerInfinityData F q d)
    (v : Fin q → ℤ) :
    principalLambda (coverPrincipalFinsuppDeck Inf).toAddMonoidHom (infinityDivisorOfSheets v) =
      infinityDivisorOfSheets (terminalSheetLambda q v) := by
  ext p
  have H : (principalLambda (coverPrincipalFinsuppDeck Inf).toAddMonoidHom
      (infinityDivisorOfSheets v)) p = infinityDivisorOfSheets v p -
      infinityDivisorOfSheets v (coverPrincipalDeckIndex Inf p) := by
    rw [principalLambda,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_apply]
    change _ - (coverPrincipalFinsuppDeck Inf) _ _ = _
    rw [coverPrincipalFinsuppDeck_apply]
  rw [H]
  cases p with
  | inl p =>
    change infinityDivisorOfSheets v (Sum.inl p) -
      infinityDivisorOfSheets v (Sum.inl _) = infinityDivisorOfSheets (terminalSheetLambda q v) (Sum.inl p)
    simp
  | inr i =>
    change infinityDivisorOfSheets v (Sum.inr i) -
      infinityDivisorOfSheets v (Sum.inr ((finRotate q).symm i)) =
      infinityDivisorOfSheets (terminalSheetLambda q v) (Sum.inr i)
    simp only [infinityDivisorOfSheets_infinity,terminalSheetLambda,terminalSheetShift,Pi.sub_apply]

private theorem iterate_lambda_infinityDivisorOfSheets (Inf : SplitKummerInfinityData F q d)
    (k : ℕ) (v : Fin q → ℤ) :
    (principalLambda (coverPrincipalFinsuppDeck Inf).toAddMonoidHom)^[k] (infinityDivisorOfSheets v) =
      infinityDivisorOfSheets ((terminalSheetLambda q)^[k] v) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih,lambda_infinityDivisorOfSheets,Function.iterate_succ_apply']

/-- The actual zero-based W_s from the prime cyclotomic terminal
vector, with the manuscript's number of retained test levels. -/
def retainedInfinityAt (Inf : SplitKummerInfinityData F q d) (n s : ℕ) : SplitCoverDivisor F q :=
  principalInfinityChain (coverPrincipalFinsuppDeck Inf).toAddMonoidHom
    (1+(q-1)*n.factorization q) (terminalInfinityDivisor (F := F) (q := q) n) s

private theorem retainedInfinityAt_coordinates (Inf : SplitKummerInfinityData F q d) (n s : ℕ) :
    retainedInfinityAt Inf n s =
      infinityDivisorOfSheets ((terminalSheetLambda q)^[(q-1)*n.factorization q-s]
        (terminalSheetVector q n)) := by
  unfold retainedInfinityAt principalInfinityChain
  rw [show 1+(q-1)*n.factorization q-1-s = (q-1)*n.factorization q-s by omega]
  exact iterate_lambda_infinityDivisorOfSheets Inf _ _

/-- Canonical integral infinity-only W₀ whose λ-image is the actual W_s. -/
def retainedInfinityAntecedent (Inf : SplitKummerInfinityData F q d) (n s : ℕ) : SplitCoverDivisor F q :=
  infinityDivisorOfSheets (infinitySheetPreimage q (infinityDivisorSheets (retainedInfinityAt Inf n s)))

theorem retainedInfinityAntecedent_exact (Inf : SplitKummerInfinityData F q d) (n s : ℕ) :
    principalLambda (coverPrincipalFinsuppDeck Inf).toAddMonoidHom
      (retainedInfinityAntecedent Inf n s) = retainedInfinityAt Inf n s ∧
    (∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      (retainedInfinityAntecedent Inf n s) (Sum.inl p) = 0) ∧
    (∀ p : HeightOneSpectrum (CoverAffineIntegral F q),
      Sum.inl p ∉ (retainedInfinityAt Inf n s).support) ∧
    (↑(splitCoverDivisorDegree (retainedInfinityAntecedent Inf n s)) : ZMod q) =
      -terminalSheetMoment q (infinityDivisorSheets (retainedInfinityAt Inf n s)) := by
  let z := (terminalSheetLambda q)^[(q-1)*n.factorization q-s] (terminalSheetVector q n)
  have hW : retainedInfinityAt Inf n s = infinityDivisorOfSheets z :=
    retainedInfinityAt_coordinates Inf n s
  have hbase : (∑ i : Fin q, terminalSheetVector q n i) = 0 := by
    rw [← infinityDivisorOfSheets_degree (F := F)]
    exact terminalInfinityDivisor_degree_zero n
  have hm : (∑ i : Fin q, z i) = 0 := by
    dsimp only [z]
    cases (q-1)*n.factorization q-s with
    | zero => exact hbase
    | succ k => rw [Function.iterate_succ_apply']; exact sheetLambda_mass_zero q _
  have hpre := infinitySheetPreimage_exact q z hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [retainedInfinityAntecedent, hW, infinityDivisorSheets_leftInv,
      lambda_infinityDivisorOfSheets,hpre]
  · intro p
    exact infinityDivisorOfSheets_affine _ p
  · intro p
    rw [hW]
    exact Finsupp.notMem_support_iff.mpr (infinityDivisorOfSheets_affine _ p)
  · rw [retainedInfinityAntecedent,hW,infinityDivisorSheets_leftInv,infinityDivisorOfSheets_degree]
    have h := infinitySheetLambda_moment q (infinitySheetPreimage q z)
    rw [hpre] at h
    rw [h,neg_neg]

/-- Before the terminal level, W_s itself is a lambda image of the
degree-zero W_(s+1). The canonical prefix antecedent consequently
has degree zero modulo q, although its integer degree need not vanish. -/
theorem retainedInfinityAntecedent_preterminal_degree (Inf : SplitKummerInfinityData F q d)
    (n s : ℕ) (hs : s < (q-1)*n.factorization q) :
    (↑(splitCoverDivisorDegree (retainedInfinityAntecedent Inf n s)) : ZMod q) = 0 := by
  let k := (q-1)*n.factorization q-(s+1)
  have he : (q-1)*n.factorization q-s = k+1 := by dsimp [k]; omega
  have H := (retainedInfinityAntecedent_exact Inf n s).2.2.2
  rw [H,retainedInfinityAt_coordinates,infinityDivisorSheets_leftInv,he,Function.iterate_succ_apply',
    infinitySheetLambda_moment]
  have hmass : (∑ i : Fin q, ((terminalSheetLambda q)^[k] (terminalSheetVector q n)) i) = 0 := by
    cases k with
    | zero =>
      change (∑ i : Fin q, terminalSheetVector q n i) = 0
      rw [← infinityDivisorOfSheets_degree (F := F)]
      exact terminalInfinityDivisor_degree_zero n
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact sheetLambda_mass_zero q _
  rw [hmass,Int.cast_zero,neg_zero,neg_zero]

/-- At the terminal level the antecedent degree has the exact
negative moment of Wlast. In particular its residue is nonzero
for the positive input degrees of the retained driver. -/
theorem retainedInfinityAntecedent_terminal_degree (Inf : SplitKummerInfinityData F q d)
    (n : ℕ) [Fact (Nat.Prime q)] :
    let s := (q-1)*n.factorization q
    (↑(splitCoverDivisorDegree (retainedInfinityAntecedent Inf n s)) : ZMod q) =
      -((((n / q ^ n.factorization q : ℕ) : ZMod q) * ((q-1)! : ZMod q) ^ n.factorization q)) := by
  dsimp only
  let s := (q-1)*n.factorization q
  have hlast : retainedInfinityAt Inf n s = terminalInfinityDivisor (F := F) (q := q) n := by
    rw [retainedInfinityAt_coordinates]
    change infinityDivisorOfSheets ((terminalSheetLambda q)^[s-s] (terminalSheetVector q n)) = _
    rw [Nat.sub_self]
    rfl
  rw [(retainedInfinityAntecedent_exact Inf n s).2.2.2,hlast]
  change -terminalSheetMoment q
    (fun i => (terminalInfinityDivisor (F := F) (q := q) n) (Sum.inr i)) = _
  rw [terminalInfinityDivisor_moment]

theorem retainedInfinityAntecedent_terminal_degree_ne_zero (Inf : SplitKummerInfinityData F q d)
    (n : ℕ) (hn : n ≠ 0) [Fact (Nat.Prime q)] :
    (↑(splitCoverDivisorDegree (retainedInfinityAntecedent Inf n ((q-1)*n.factorization q))) :
      ZMod q) ≠ 0 := by
  rw [retainedInfinityAntecedent_terminal_degree, neg_ne_zero]
  have hp : q.Prime := Fact.out
  have hnq : ((n / q ^ n.factorization q : ℕ) : ZMod q) ≠ 0 :=
    fun h => (Nat.not_dvd_ordCompl hp hn) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have hU (a : ℕ) (ha : a < q) : (a ! : ZMod q) ≠ 0 := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.factorial_succ,Nat.cast_mul]
      refine mul_ne_zero (fun hz => ?_) (ih (by omega))
      exact (not_le.mpr ha) (Nat.le_of_dvd (Nat.succ_pos a)
        ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  exact mul_ne_zero hnq (pow_ne_zero _ (hU (q-1) (by have := hp.pos; omega)))

/-- The arithmetic B₀ and B∞ used in the T₁ degree correction.
Both are pure degree-zero infinity divisors. This proves their exact
lambda identities without identifying a base pullback or a Picard class. -/
theorem retainedInfinityAntecedent_degree_corrections (Inf : SplitKummerInfinityData F q d)
    (n s : ℕ) :
    ∃ B₀ Binf : SplitCoverDivisor F q,
      (∀ p : HeightOneSpectrum (CoverAffineIntegral F q), B₀ (Sum.inl p) = 0 ∧ Binf (Sum.inl p) = 0) ∧
      splitCoverDivisorDegree B₀ = 0 ∧ splitCoverDivisorDegree Binf = 0 ∧
      principalLambda (coverPrincipalFinsuppDeck Inf).toAddMonoidHom B₀ =
        retainedInfinityAt Inf n s +
          splitCoverDivisorDegree (retainedInfinityAntecedent Inf n s) • terminalInfinitySeed Inf ∧
      principalLambda (coverPrincipalFinsuppDeck Inf).toAddMonoidHom Binf =
        (q : ℤ) • terminalInfinitySeed Inf := by
  let e₀ : SplitCoverDivisor F q := Finsupp.single (Sum.inr 0) 1
  let allInf : SplitCoverDivisor F q := infinityDivisorOfSheets (fun _ : Fin q => 1)
  let W₀ := retainedInfinityAntecedent Inf n s
  let m := splitCoverDivisorDegree W₀
  let lam := principalLambda (coverPrincipalFinsuppDeck Inf).toAddMonoidHom
  have hl : lam W₀ = retainedInfinityAt Inf n s := (retainedInfinityAntecedent_exact Inf n s).1
  have ha (p : HeightOneSpectrum (CoverAffineIntegral F q)) : W₀ (Sum.inl p) = 0 :=
    (retainedInfinityAntecedent_exact Inf n s).2.1 p
  have h₀ (p : HeightOneSpectrum (CoverAffineIntegral F q)) : e₀ (Sum.inl p) = 0 := by
    classical
    simp [e₀]
  have h1 : splitCoverDivisorDegree e₀ = 1 := by
    change (Finsupp.single (Sum.inr 0) (1 : ℤ) : SplitCoverDivisor F q).sum
      (fun p c => coverPlaceDegree p * c) = 1
    rw [Finsupp.sum_single_index (mul_zero _)]
    rfl
  have hq : splitCoverDivisorDegree allInf = (q : ℤ) := by
    rw [infinityDivisorOfSheets_degree]
    simp
  have hle : lam e₀ = -terminalInfinitySeed Inf := by
    change e₀ - coverPrincipalFinsuppDeck Inf e₀ = -(coverPrincipalFinsuppDeck Inf e₀-e₀)
    rw [neg_sub]
  have hla : lam allInf = 0 := by
    change principalLambda (coverPrincipalFinsuppDeck Inf).toAddMonoidHom
      (infinityDivisorOfSheets (fun _ : Fin q => 1)) = 0
    rw [lambda_infinityDivisorOfSheets]
    ext p
    cases p with
    | inl p => simp
    | inr i => simp [terminalSheetLambda,terminalSheetShift]
  refine ⟨W₀ - m • e₀, allInf - (q : ℤ) • e₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    simp only [sub_apply,smul_apply,ha p,h₀ p,smul_zero,sub_zero]
    exact ⟨True.intro,infinityDivisorOfSheets_affine _ p⟩
  · rw [map_sub,map_zsmul,h1]
    change m - m • (1 : ℤ) = 0
    simp
  · rw [map_sub,map_zsmul,h1,hq]
    simp
  · change lam (W₀ - m • e₀) = _
    rw [map_sub,map_zsmul,hl,hle,smul_neg,sub_neg_eq_add]
  · change lam (allInf - (q : ℤ) • e₀) = _
    rw [map_sub,map_zsmul,hla,hle,smul_neg,sub_neg_eq_add,zero_add]

end Divisor
end
end PrimeFieldFactorization.RiemannRoch

namespace FactorizationAlgebra.CyclicCoverMarks
noncomputable section

open PrimeFieldFactorization PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Instantiate the actual retained circuit at a level of the real
terminal chain. Neither an infinity antecedent nor the absence of
affine support for the chain is a separate premise. The remaining
geometric step is to identify the resulting invariant E with its
weighted base pullback plus the marked branch remainder in T₁. -/
theorem callRetainedCircuitS2_terminal_invariant
    (Inf : SplitKummerInfinityData F q d) (n s : ℕ)
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (γ : K) (hζ : IsPrimitiveRoot Inf.zeta q)
    (r : RetainedCorrectionRows K)
    (hn : (retainedCircuitRows F q r).num ≠ 0)
    (hd : (retainedCircuitRows F q r).den ≠ 0)
    (Div : SplitCoverDivisor F q)
    (hsame : (∃ h : (CoverFunctionField F q)ˣ, retainedCorrectionValue F q r = (h : CoverFunctionField F q) ∧
      coverPrincipalFinsupp Inf h =
        principalLambda (coverPrincipalFinsuppDeck Inf).toAddMonoidHom Div - retainedInfinityAt Inf n s))
    (hDegD : splitCoverDivisorDegree Div = 0)
    (hγ : Algebra.norm (RatFunc K) (retainedCorrectionValue F q r) = coverConstant (γ ^ q))
    (V : Fin q → MarkAlgebra F)
    (hV : ∀ t (ht : F.IsRoot t) (v : Fin q),
      markSpecialization F t ht (V v) =
        if v.val = (branchS2DivisorCoeff F q hsep Div t ht : ZMod q).val then 1 else 0) :
    (∃ g c, callRetainedCircuitS2 F q Inf.zeta γ V (some r) = some (.inl (g,c)) ∧ ProperSplit F g c) ∨
    (∃ (M : Fin q → MarkAlgebra F) (b : (CoverFunctionField F q)ˣ),
      callRetainedCircuitS2 F q Inf.zeta γ V (some r) = some (.inr M) ∧
      γ ≠ 0 ∧
      (b : CoverFunctionField F q) / coverKummerGenerator F q Inf.zeta hζ.pow_eq_one b =
        retainedCorrectionValue F q r / algebraMap (RatFunc K) (CoverFunctionField F q) (coverConstant γ) ∧
      let E := Div - coverPrincipalFinsupp Inf b - retainedInfinityAntecedent Inf n s
      coverPrincipalFinsuppDeck Inf E = E ∧
      splitCoverDivisorDegree E = -splitCoverDivisorDegree (retainedInfinityAntecedent Inf n s) ∧
      ∀ t (ht : F.IsRoot t) (j : Fin q),
        markSpecialization F t ht (M j) =
          if j.val = (branchS2DivisorCoeff F q hsep E t ht : ZMod q).val then 1 else 0) := by
  obtain ⟨hl,ha,hw,_⟩ := retainedInfinityAntecedent_exact Inf n s
  exact callRetainedCircuitS2_invariant_divisor F q Inf hm hs hsep hpos γ hζ r hn hd
    Div (retainedInfinityAt Inf n s) (retainedInfinityAntecedent Inf n s) hsame hw ha hl hDegD hγ V hV

end
end FactorizationAlgebra.CyclicCoverMarks
