module

public import FactorizationAlgebra.RetainedInvariantPullback
public import FactorizationAlgebra.RetainedPreparedScalarCaller

/-! The uniform-label case of the T₁ argument needs no abstract Picard
quotient: absorb the common marked remainder by the actual function
Y and the finite base pullback by its explicit rational witness. -/

@[expose] public section

open scoped Polynomial BigOperators Classical
open Polynomial IsDedekindDomain PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

variable (D : SplitKummerInfinityData F q d)
local notation "δ" => coverPrincipalFinsuppDeck D
local notation "lamD" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

private theorem markedCenter_eq_of_same (hsep : F.Separable) (t u : K)
    (ht : F.IsRoot t) (hu : F.IsRoot u)
    (he : markedAffineCenter (q := q) hsep t ht = markedAffineCenter hsep u hu) : t = u := by
  have H := congrArg (fun p : P => p.asIdeal.under K[X]) he
  rw [markedAffineCenter_under,markedAffineCenter_under] at H
  have hm : (X-C u) ∈ affineBaseIdeal (X-C t) := H.symm ▸ Ideal.subset_span (by simp)
  have hz := dvd_iff_isRoot.mp (Ideal.mem_span_singleton.mp hm)
  simpa only [Polynomial.IsRoot,eval_sub,eval_X,eval_C,sub_eq_zero] using hz

private theorem markedOriginal_support_coeff (hm : F.Monic) (hsep : F.Separable)
    (p : P) :
    actualBranchDivisor (q := q) hm hsep (.inl p) =
      if ∃ (t : K) (ht : F.IsRoot t), p = markedAffineCenter hsep t ht then 1 else 0 := by
  unfold actualBranchDivisor
  rw [_root_.sum_apply]
  by_cases hp : ∃ (t : K) (ht : F.IsRoot t), p = markedAffineCenter hsep t ht
  · obtain ⟨t,ht,he⟩ := hp
    let x : F.roots.toFinset := ⟨t, Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr ht)⟩
    rw [ite_eq_left ⟨t,ht,he⟩, Finset.sum_eq_single x]
    · simp [x,he]
    · intro a _ ha
      apply Finsupp.single_eq_of_ne'
      intro h
      have hh := markedCenter_eq_of_same hsep a.val t
        ((mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp a.property)) ht
        ((Sum.inl.inj h).trans he)
      exact ha (Subtype.ext hh)
    · simp
  · rw [ite_eq_right hp]
    apply Finset.sum_eq_zero
    intro a _
    apply Finsupp.single_eq_of_ne'
    intro h
    exact hp ⟨a.val,(mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp a.property),
      (Sum.inl.inj h).symm⟩

/-- Equal labels on the original ramification points give a literal
multiple of the exact marked Finsupp, with [0,q) representatives. -/
theorem invariantMarkedRemainder_of_uniform (hs : F.Splits) (hsep : F.Separable)
    (E : V) (c : ZMod q)
    (hc : ∀ t (ht : F.IsRoot t), (E (.inl (markedAffineCenter hsep t ht)) : ZMod q) = c) :
    invariantMarkedRemainder E = c.val • actualBranchDivisor (q := q) D.monic hsep := by
  ext p
  cases p with
  | inr j =>
    rw [invariantMarkedRemainder_infinity,smul_apply]
    have h : actualBranchDivisor (q := q) D.monic hsep (.inr j) = 0 := by
      simp [actualBranchDivisor,_root_.sum_apply]
    rw [h,smul_zero]
  | inl p =>
    rw [smul_apply,markedOriginal_support_coeff]
    split_ifs with hp
    · obtain ⟨t,ht,rfl⟩ := hp
      rw [invariantMarkedRemainder_at_mark hsep,← ZMod.val_intCast,hc t ht,nsmul_eq_mul,mul_one]
    · apply not_ne_iff.mp
      intro hn
      obtain ⟨t,ht,he,_,_⟩ := invariantMarkedRemainder_support D
        hs hsep E (.inl p) hn
      exact hp ⟨t,ht,Sum.inl.inj he⟩

private theorem lambda_pullback_infinity_zero (hq : (q : K) ≠ 0) :
    lamD (baseInfinityPullback D hq (splitInfinity_primitive D)) = 0 := by
  have he : δ (baseInfinityPullback D hq (splitInfinity_primitive D)) =
      baseInfinityPullback D hq (splitInfinity_primitive D) := by
    rw [baseInfinityPullback_eq_all]
    ext p
    rw [coverPrincipalFinsuppDeck_apply]
    cases p <;> simp only [coverPrincipalDeckIndex,infinityDivisorOfSheets_affine,infinityDivisorOfSheets_infinity]
  change baseInfinityPullback D hq (splitInfinity_primitive D) -
    δ (baseInfinityPullback D hq (splitInfinity_primitive D)) = 0
  rw [he,sub_self]

omit [NeZero q] in
private theorem principal_mul_exact (u v : Lˣ) :
    coverPrincipalFinsupp D (u*v) =
      coverPrincipalFinsupp D u + coverPrincipalFinsupp D v :=
  congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) u v)

omit [NeZero q] in
private theorem principal_div_exact (u v : Lˣ) :
    coverPrincipalFinsupp D (u/v) =
      coverPrincipalFinsupp D u - coverPrincipalFinsupp D v :=
  congrArg Multiplicative.toAdd (map_div (coverPrincipalFinsuppHom D) u v)

/-- Lift the uniform case to literal divisors: the same Hilbert–90
unit b, the authenticated base rational function, and Y^c absorb all
finite terms. The remaining pure infinity divisor has degree zero
and its lambda image is the unmodified selected W. -/
theorem retainedUniform_infinity_representative
    (hq : (q : K) ≠ 0) (hs : F.Splits) (hsep : F.Separable)
    (Div : V) (hDeg : splitCoverDivisorDegree Div = 0)
    (b : Lˣ) (n s : ℕ) (c : ZMod q) :
    let E := Div - coverPrincipalFinsupp D b - retainedInfinityAntecedent D n s
    δ E = E →
    (∀ t (ht : F.IsRoot t), (E (.inl (markedAffineCenter hsep t ht)) : ZMod q) = c) →
    ∃ (g : Lˣ) (U : V), Div = coverPrincipalFinsupp D g + U ∧
      (∀ p : P, U (.inl p) = 0) ∧ splitCoverDivisorDegree U = 0 ∧
      lamD U = retainedInfinityAt D n s := by
  dsimp only
  intro hE hc
  let W₀ := retainedInfinityAntecedent D n s
  let E := Div - coverPrincipalFinsupp D b - W₀
  let Iinf := baseInfinityPullback D hq (splitInfinity_primitive D)
  let a := invariantBaseDivisorDegree E
  let u := Units.map (algebraMap (RatFunc K) L).toMonoidHom (invariantBaseRational E)
  let Y := Units.mk0 (coverBranchCoordinate (F := F) (q := q)) (coverBranchCoordinate_ne_zero D.monic)
  let U := W₀ + a • Iinf + c.val • (d • Iinf)
  have hline := invariantDivisor_baseLine D hq hs hsep E hE
  have hrem := invariantMarkedRemainder_of_uniform D hs hsep E c hc
  have hy : coverPrincipalFinsupp D Y =
      actualBranchDivisor (q := q) D.monic hsep - d • Iinf :=
    coverBranchCoordinate_divisor D hq (splitInfinity_primitive D) hs hsep
  have hy' : actualBranchDivisor (q := q) D.monic hsep =
      coverPrincipalFinsupp D Y + d • Iinf := by rw [hy,sub_add_cancel]
  have hpow : coverPrincipalFinsupp D (Y ^ c.val) = c.val • coverPrincipalFinsupp D Y :=
    congrArg Multiplicative.toAdd (map_pow (coverPrincipalFinsuppHom D) Y c.val)
  rw [hrem,hy',smul_add,← hpow] at hline
  have hD' : Div = coverPrincipalFinsupp D (b*u*Y^c.val) + U := by
    unfold U
    rw [principal_mul_exact,principal_mul_exact]
    change E = coverPrincipalFinsupp D (Y ^ c.val) + c.val • (d • Iinf) +
      coverPrincipalFinsupp D u + a • Iinf at hline
    change Div - coverPrincipalFinsupp D b - W₀ = _ at hline
    rw [sub_sub] at hline
    rw [sub_eq_iff_eq_add] at hline
    rw [hline]
    abel
  have hW := retainedInfinityAntecedent_exact D n s
  refine ⟨b*u*Y^c.val,U,hD',?_,?_,?_⟩
  · intro p
    simp [U,W₀,hW.2.1 p,Iinf,baseInfinityPullback_eq_all]
  · have H := congrArg splitCoverDivisorDegree hD'
    simpa only [hDeg, map_add, splitCoverDegree_principal,zero_add] using H.symm
  · change lamD (W₀ + a • Iinf + c.val • (d • Iinf)) = _
    rw [map_add,map_add,map_zsmul,map_nsmul,map_nsmul,lambda_pullback_infinity_zero,
      smul_zero,smul_zero,smul_zero,add_zero,add_zero]
    exact hW.1

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem pureInfinity_eq (U : V) (hU : ∀ p : P, U (.inl p) = 0) :
    U = infinityDivisorOfSheets (fun j => U (.inr j)) := by
  ext p
  cases p with
  | inl p => rw [infinityDivisorOfSheets_affine,hU]
  | inr j => rw [infinityDivisorOfSheets_infinity]

omit [FiniteDimensional (RatFunc K) L] in
/-- λ is injective on the degree-zero pure infinity subgroup,
not on all divisors. No abstract injectivity premise is needed. -/
theorem infinity_lambda_eq_of_degree_zero (U W : V)
    (hU : ∀ p : P, U (.inl p) = 0) (hW : ∀ p : P, W (.inl p) = 0)
    (hu : splitCoverDivisorDegree U = 0) (hw : splitCoverDivisorDegree W = 0)
    (hLam : lamD U = lamD W) : U = W := by
  let R := U-W
  have ha (p : P) : R (.inl p) = 0 := by rw [show R = U-W from rfl,sub_apply,hU,hW,sub_zero]
  have hl : lamD R = 0 := by rw [show R = U-W from rfl,map_sub,hLam,sub_self]
  have hδ : δ R = R := (sub_eq_zero.mp hl).symm
  have he : R = infinityDivisorOfSheets (fun _ : Fin q => R (.inr 0)) := by
    calc
      R = infinityDivisorOfSheets (fun j => R (.inr j)) := pureInfinity_eq R ha
      _ = _ := congrArg infinityDivisorOfSheets (funext (invariantInfinity_coeff_eq D R hδ))
  have hz : splitCoverDivisorDegree R = 0 := by rw [map_sub,hu,hw,sub_zero]
  rw [he,infinityDivisorOfSheets_degree,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at hz
  have hz' : R (.inr 0) = 0 := (smul_eq_zero.mp hz).resolve_left (NeZero.ne q)
  have H : R = 0 := by
    rw [he]
    ext p
    cases p <;> simp [hz']
  exact sub_eq_zero.mp H

section Last
variable [Fact (Nat.Prime q)]

local notation "cnt" => F.natDegree
local notation "cap" => (1+(q-1)*Nat.factorization (Polynomial.natDegree F) q)
local notation "Wt" => terminalInfinityDivisor (F := F) (q := q) cnt

/-- A uniform labelling would either contradict integrality of the
actual terminal chain or construct an exact witness at the successor
of the retained index. The earlier-stage relation uses the original
reduction witness with the manuscript's sign. -/
theorem retainedLast_uniform_impossible
    (hq : (q : K) ≠ 0) (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (Div : ℕ → V) (C : ℕ → Lˣ) (s : ℕ)
    (hslt : s < cap)
    (hchain : ∀ t, t+1 < cap → Div t = lamD (Div (t+1)) + coverPrincipalFinsupp D (C t))
    (hDeg : splitCoverDivisorDegree (Div s) = 0)
    (hmax : ∀ t, s < t → t < cap → ¬ ∃ h : Lˣ,
      coverPrincipalFinsupp D h = retainedPrincipalTarget D cap Div Wt t)
    (b : Lˣ) :
    let E := Div s - coverPrincipalFinsupp D b - retainedInfinityAntecedent D cnt s
    δ E = E →
      ∀ c : ZMod q, ¬ ∀ t (ht : F.IsRoot t), (E (.inl (markedAffineCenter hsep t ht)) : ZMod q) = c := by
  dsimp only
  intro hE c hc
  obtain ⟨g,U,hrep,hU,hUdeg,hLam⟩ :=
    retainedUniform_infinity_representative D hq hs hsep (Div s) hDeg b cnt s c hE hc
  by_cases hlt : s+1 < cap
  · have hLam' : lamD (retainedInfinityAt D cnt (s+1)) = retainedInfinityAt D cnt s :=
      (principalInfinityChain_step (AddEquiv.toAddMonoidHom δ) cap Wt s hlt).symm
    have hsupp (p : P) : retainedInfinityAt D cnt (s+1) (.inl p) = 0 :=
      Finsupp.notMem_support_iff.mp ((retainedInfinityAntecedent_exact D cnt (s+1)).2.2.1 p)
    have hdeg : splitCoverDivisorDegree (retainedInfinityAt D cnt (s+1)) = 0 :=
      splitCoverDegree_infinityChain D cap Wt (terminalInfinityDivisor_degree_zero cnt) (s+1)
    have hUW := infinity_lambda_eq_of_degree_zero D U (retainedInfinityAt D cnt (s+1))
      hU hsupp hUdeg hdeg (hLam.trans hLam'.symm)
    apply hmax (s+1) (by omega) hlt
    refine ⟨g / C s,?_⟩
    rw [principal_div_exact,retainedPrincipalTarget]
    have H := (hchain s hlt).symm.trans hrep
    rw [hUW] at H
    change coverPrincipalFinsupp D g - coverPrincipalFinsupp D (C s) =
      lamD (Div (s+1)) - retainedInfinityAt D cnt (s+1)
    exact sub_eq_sub_iff_add_eq_add.mpr H.symm
  · have hterm : retainedInfinityAt D cnt s = Wt := by
      unfold retainedInfinityAt principalInfinityChain
      rw [show cap-1-s = 0 by omega]
      rfl
    have hsum : ∑ j : Fin q, U (.inr j) = 0 := by
      rw [← infinityDivisorOfSheets_degree (F := F), ← pureInfinity_eq U hU]
      exact hUdeg
    exact terminalInfinityDivisor_not_lambda D cnt (Nat.ne_of_gt hpos) U hsum (hLam.trans hterm)

section Prepared
variable [Fintype K] [DecidableEq K]

set_option maxHeartbeats 1500000 in
/-- The actual one-pass prepared solver returns either its existing
early proper split, or a mixed mask on the original (unpadded)
marked chart. The terminal exclusion and absence of a witness above
the returned index are not premises. Geometry inputs are the
authenticated bases, divisor reduction chain including terminal
degree zero, C/B row representations and input valuation masks;
the supplied scalar port is invoked only by the actual caller. -/
theorem callPreparedBinaryScalarS2_mixed_or_early
    (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0)
    (hs : F.Splits) (hsep : F.Separable) (hpos : 0 < F.natDegree)
    (port : RetainedScalarRootPort K q)
    (Div : ℕ → V) (correction : ℕ → Lˣ)
    (hchain : ∀ t, t+1 < cap → Div t = lamD (Div (t+1)) + coverPrincipalFinsupp D (correction t))
    (hDegLast : splitCoverDivisorDegree (Div (cap-1)) = 0)
    (Cval Bval : ℕ → Lˣ) (Crows Brows : ℕ → CorrectionRows K)
    (hC : ∀ t, correctionRowValue F q (Crows t) = (Cval t : L))
    (hB : ∀ t, correctionRowValue F q (Brows t) = (Bval t : L))
    (basis : PreparedPrincipalBases
      (preparedS2Target D (retainedPrincipalTarget D cap Div Wt) Cval Bval))
    (masks : ℕ → Fin q → MarkAlgebra F)
    (hV : ∀ i t (ht : F.IsRoot t) (j : Fin q),
      markSpecialization F t ht (masks i j) =
        if j.val = (branchS2DivisorCoeff F q hsep (Div i) t ht : ZMod q).val then 1 else 0) :
    let T := preparedS2Target D (retainedPrincipalTarget D cap Div Wt) Cval Bval
    ∀ v, runPreparedPrincipalFamily D hz hq hsep.squarefree T basis cap = some v →
      (∃ g c, callPreparedBinaryScalarS2 D hz hq hsep.squarefree T basis cap
        D.monic port masks Crows Brows = some (v.1, some (.inl (g,c))) ∧ ProperSplit F g c) ∨
      (∃ (γ : K) (M : Fin q → MarkAlgebra F) (k : Fin q) (t u : K)
        (ht : F.IsRoot t) (hu : F.IsRoot u),
        callPreparedBinaryScalarS2 D hz hq hsep.squarefree T basis cap
          D.monic port masks Crows Brows = some (v.1, some (.inr (γ,M))) ∧
        callPreparedBinaryS2 D hz hq hsep.squarefree T basis cap
          (fun _ => γ) masks Crows Brows = some (v.1, some (.inr M)) ∧
        γ ≠ 0 ∧ markSpecialization F t ht (M k) = 1 ∧ markSpecialization F u hu (M k) = 0) := by
  dsimp only
  intro v hv
  let T := preparedS2Target D (retainedPrincipalTarget D cap Div Wt) Cval Bval
  let r := preparedBinaryMeetRows D hz hq hsep.squarefree T basis Crows Brows v
  have hw : splitCoverDivisorDegree Wt = 0 := terminalInfinityDivisor_degree_zero cnt
  have hwfin := terminalInfinityDivisor_affine_zero (F := F) (q := q) cnt
  have H := callPreparedBinaryScalarS2_exact D hz hq hsep.squarefree cap D.monic hs hsep hpos
    port Div Wt hw hwfin correction hchain Cval Bval Crows Brows hC hB basis masks hV v hv
  rcases H with ⟨g,c,hgc,hproper⟩ | ⟨γ,M,hcall,hlegacy,hγ₀,hnorm,_⟩
  · exact .inl ⟨g,c,hgc,hproper⟩
  obtain ⟨hlt, hn, hd, ⟨g,h,_,_,_,hr,hdiv⟩, hmax⟩ :=
    runPreparedReducedS2_rows_exact D hz hq hsep.squarefree cap Div Wt hw correction
      hchain Cval Bval Crows Brows hC hB basis v hv
  have hDeg : splitCoverDivisorDegree (Div v.1) = 0 := by
    by_cases hlt' : v.1+1 < cap
    · rw [hchain v.1 hlt',map_add,splitCoverDegree_lambda,splitCoverDegree_principal,add_zero]
    · have hlast : v.1 = cap-1 := by omega
      exact hlast ▸ hDegLast
  have hregular : callRetainedCircuitS2 F q D.zeta γ (masks v.1) (some r) = some (.inr M) := by
    rw [callRetainedCircuitS2, Option.bind_some, ite_eq_left (And.intro hn hd)]
    rw [callPreparedBinaryS2_selected D hz hq hsep.squarefree T basis cap
      (fun _ => γ) masks Crows Brows v hv (And.intro hn hd)] at hlegacy
    exact congrArg Prod.snd (Option.some.inj hlegacy)
  have HI := callRetainedCircuitS2_terminal_invariant D cnt v.1 D.monic hs hsep hpos
    γ hz r hn hd (Div v.1) ⟨h,hr,hdiv⟩ hDeg hnorm (masks v.1) (hV v.1)
  rcases HI with ⟨g',c',hOut,_⟩ | ⟨M',b,hM',_,_,hE,_,hlabel⟩
  · rw [hregular] at hOut
    cases hOut
  have hMM : M' = M := Sum.inr.inj (Option.some.inj (hM'.symm.trans hregular))
  subst M'
  let E := Div v.1 - coverPrincipalFinsupp D b - retainedInfinityAntecedent D cnt v.1
  let marks := {t : K // F.IsRoot t}
  let label (i : marks) : ZMod q := E (.inl (markedAffineCenter hsep i.val i.property))
  have hne : ∃ i j : marks, label i ≠ label j := by
    by_contra! h
    have H := retainedLast_uniform_impossible D hq hs hsep hpos Div correction v.1
      hlt hchain hDeg hmax b hE
    by_cases hp : Nonempty marks
    · obtain ⟨i⟩ := hp
      exact H (label i) (fun t ht => h ⟨t,ht⟩ i)
    · exact H 0 (fun t ht => (hp ⟨⟨t,ht⟩⟩).elim)
  obtain ⟨i,j,hij⟩ := hne
  let k : Fin q := ⟨(label i).val,ZMod.val_lt _⟩
  have hi : markSpecialization F i.val i.property (M k) = 1 := by
    rw [hlabel]
    exact ite_eq_left rfl
  have hj : markSpecialization F j.val j.property (M k) = 0 := by
    rw [hlabel]
    apply ite_eq_right
    exact fun h => hij (ZMod.val_injective q h)
  exact .inr ⟨γ,M,k,i.val,j.val,i.property,j.property,hcall,hlegacy,hγ₀,hi,hj⟩

end Prepared
end Last
end
end PrimeFieldFactorization.RiemannRoch
