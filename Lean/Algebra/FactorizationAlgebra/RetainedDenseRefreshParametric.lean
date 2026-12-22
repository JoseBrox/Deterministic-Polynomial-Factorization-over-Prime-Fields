module

public import FactorizationAlgebra.RetainedDenseRefreshKernel

/-! The finite refresh requires the literal shared denominator and exact
signed-lattice semantics of the grades, not a particular producer for
them. The executable kernel and projection map remain unchanged. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace DenseRefreshMod

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s u v z : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "σ" => coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A (RatFunc K) L B σ
local notation "ι" => algebraMap B L
local notation "base" => algebraMap A B
local instance refreshDenModDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

theorem checkRefreshAt_iff_of_den {l : ℕ} (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0) (b : J)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (rows : J → J → DenseReducedGrades.Entry K Q)
    (hden : ∀ i b : J, φ (rows i b).1.den = C (((n+1 : ℕ) : K)) * (F * φ g))
    (hRows : DenseReducedGrades.Semantics D hs W rows)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : DensePivotCancel.Rows K Q z) (hbr : read D hs hq br ≠ 0) :
    firstRoundedNumeratorPrefix D (read D hs hq a) (Q-b.val) * read D hs hq x ∈
        Ideal.span {firstRoundedNumeratorPrefix D (read D hs hq br) (Q-b.val)} *
          carriedNormPrefixIdeal D I (Q-b.val) ↔
      ∃ (e : ℕ) (w : J → Fin e → K), checkRefreshAt hn f g D.zeta b a br x rows w = true := by
  let A₁ := orbitRows f D.zeta a (Q-b.val)
  let B₁ := orbitRows f D.zeta br (Q-b.val)
  let H := modulus f g D.zeta br
  obtain ⟨hH,hm⟩ := modulus_mem D hs hq f hf g hg br hbr W hW I hI hgDiv
  have hm' := hm (Q-b.val) (Nat.sub_le ..)
  rw [← orbit_read D hs hq f hf br] at hm'
  rw [← orbit_read D hs hq f hf a,← orbit_read D hs hq f hf br]
  rw [prefixCriterion D hs hq hn f hf H b I W hI hW hsplit (φ g) hg hgDiv rows hRows (fun i => by simpa only [Nat.cast_add,Nat.cast_one] using hden i b) A₁ B₁ x hm']
  apply exists_congr fun e => exists_congr fun w => ?_
  unfold checkRefreshAt
  rw [checkPrefix_exact _ _ _ _ _ _ _ _ _ _ _ (hf.symm ▸ D.monic.ne_zero) hH,hf]

theorem returnedPreimage_iff_of_den {l : ℕ} (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (rows : J → J → DenseReducedGrades.Entry K Q)
    (hden : ∀ i b : J, φ (rows i b).1.den = C (((n+1 : ℕ) : K)) * (F * φ g))
    (hRows : DenseReducedGrades.Semantics D hs W rows)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : DensePivotCancel.Rows K Q z) (o : DenseN4Refresh.Output B L V)
    (ha : read D hs hq a = o.numerator) (hb : read D hs hq br = o.denominator)
    (hbr : o.denominator ≠ 0) (hcross : ι o.numerator = ι o.denominator * (o.unit : L)) :
    read D hs hq x ∈ effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit))) ↔
      ∀ b : J, b ≠ 0 → ∃ (e : ℕ) (w : J → Fin e → K),
        checkRefreshAt hn f g D.zeta b a br x rows w = true := by
  rw [← ha,← hb] at hcross
  have hb' : read D hs hq br ≠ 0 := hb.symm ▸ hbr
  rw [DenseN4Refresh.idealTest_exact D W hW I hI _ _ _ hb' o.unit hcross]
  let Jp (b : J) := firstRoundedNumeratorPrefix D (read D hs hq a) (Q-b.val) * read D hs hq x ∈
        Ideal.span {firstRoundedNumeratorPrefix D (read D hs hq br) (Q-b.val)} *
          carriedNormPrefixIdeal D I (Q-b.val)
  have he (b : J) : Jp b ↔ ∃ (e : ℕ) (w : J → Fin e → K),
      checkRefreshAt hn f g D.zeta b a br x rows w = true :=
    checkRefreshAt_iff_of_den D hs hq hn f hf g hg b I W hI hW hsplit hgDiv
      rows hden hRows a br x hb'
  simp_rw [← he]
  constructor
  · intro H b hb0
    have Hlt : Q-b.val < Q := by
      have ht : 0 < b.val := Nat.pos_of_ne_zero (fun he => hb0 (Fin.ext he))
      omega
    exact H ⟨Q-b.val,Hlt⟩
  · intro H j
    by_cases hj : j = 0
    · subst j
      simp [firstRoundedNumeratorPrefix,carriedNormPrefixIdeal]
    · have hJ : 0 < j.val := Nat.pos_of_ne_zero (fun he => hj (Fin.ext he))
      let b : J := ⟨Q-j.val,by omega⟩
      have hb0 : b ≠ 0 := by
        intro he
        have hbad := congrArg Fin.val he
        change Q-j.val = 0 at hbad
        exact (Nat.not_le_of_lt j.isLt) (Nat.sub_eq_zero_iff_le.mp hbad)
      have hs' : Q-b.val = j.val := by dsimp [b]; omega
      simpa only [Jp,hs'] using H b hb0

end
end DenseRefreshMod
namespace DenseRefreshMatrix
open DenseRefreshMod
variable {K : Type} [Field K] [DecidableEq K] {n s u v z w l e h : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

noncomputable section

variable {F : K[X]} {d r : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "ι" => algebraMap B L
local notation "base" => algebraMap A B
local notation "dec" => DenseRefreshMod.read D hs hq
local instance refreshDenMatrixDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

theorem returned_projection_iff_of_den (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (rows : J → J → DenseReducedGrades.Entry K Q)
    (hden : ∀ i b : J, φ (rows i b).1.den = C (((n+1 : ℕ) : K)) * (F * φ g))
    (hRows : DenseReducedGrades.Semantics D hs W rows)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : J → Fin (denseMaskDegree (literalModulus f g D.zeta br)) → K)
    (o : DenseN4Refresh.Output B L V)
    (ha : dec a = o.numerator) (hb : dec br = o.denominator)
    (hbr : o.denominator ≠ 0) (hcross : ι o.numerator = ι o.denominator * (o.unit : L)) :
    dec x ∈ effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit))) ↔
      ∃ z, xWord z = x ∧
        (matrix (literalModulus f g D.zeta br) hn f D.zeta a br rows).mulVec z = 0 := by
  obtain ⟨hH,_⟩ := modulus_mem D hs hq f hf g hg br (hb.symm ▸ hbr) W hW I hI hgDiv
  exact (returnedPreimage_iff_of_den D hs hq hn f hf g hg I W hI hW hsplit hgDiv
    rows hden hRows a br x o ha hb hbr hcross).trans
      (project_iff hn f g D.zeta a br rows (hf.symm ▸ D.monic.ne_zero) hH x).symm

theorem returned_reduced_projection_iff_of_den (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (rows : J → J → DenseReducedGrades.Entry K Q)
    (hden : ∀ i b : J, φ (rows i b).1.den = C (((n+1 : ℕ) : K)) * (F * φ g))
    (hRows : DenseReducedGrades.Semantics D hs W rows)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (x : DensePivotCancel.Rows K Q z)
    (o : DenseN4Refresh.Output B L V)
    (ha : dec a = o.numerator) (hb : dec br = o.denominator)
    (hbr : o.denominator ≠ 0) (hcross : ι o.numerator = ι o.denominator * (o.unit : L)) :
    dec x ∈ effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit))) ↔
      ∃ z, xWord z = (fun i => remainder (literalModulus f g D.zeta br) (x i)) ∧
        (matrix (literalModulus f g D.zeta br) hn f D.zeta a br rows).mulVec z = 0 := by
  let M := literalModulus f g D.zeta br
  let rx := fun i => remainder M (x i)
  let E := effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit)))
  have hb' : dec br ≠ 0 := hb.symm ▸ hbr
  obtain ⟨hH,_⟩ := modulus_mem D hs hq f hf g hg br hb' W hW I hI hgDiv
  have hM : (φ M).Monic := by
    unfold M
    rw [literalModulus_exact f g D.zeta br (hf.symm ▸ D.monic.ne_zero) hH]
    exact monic_normalize (mul_ne_zero (hf.symm ▸ D.monic.ne_zero) hH)
  have hc : base (φ M) ∈ E :=
    returned_contains_modulus D hs hq f hf g hg I W hI hW hgDiv a br o ha hb hbr hcross
  obtain ⟨y,hy⟩ := read_remainder_dvd D hs hq M hM x
  have hd : dec rx-dec x ∈ E := by
    change dec (fun i => remainder M (x i))-dec x ∈ E
    rw [hy]
    exact Ideal.mul_mem_right _ _ hc
  change dec x ∈ E ↔ _
  have E' : dec x ∈ E ↔ dec rx ∈ E := by
    constructor
    · intro hx
      exact sub_add_cancel (dec rx) (dec x) ▸ E.add_mem hd hx
    · intro hx
      exact sub_sub_cancel (dec rx) (dec x) ▸ E.sub_mem hx hd
  exact E'.trans (returned_projection_iff_of_den D hs hq hn f hf g hg I W hI hW hsplit hgDiv
    rows hden hRows a br rx o ha hb hbr hcross)

end
end DenseRefreshMatrix
namespace DenseRefreshKernel
open DenseRefreshMod DenseRefreshMatrix
variable {K : Type} [Field K] [DecidableEq K] {n t s l u v w : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

noncomputable section

variable {F : K[X]} {d r : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "ι" => algebraMap B L
local notation "dec" => DenseRefreshMod.read D hs hq
local instance refreshDenKernelDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

theorem returned_words_span_of_den (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (rows : J → J → DenseReducedGrades.Entry K Q)
    (hden : ∀ i b : J, φ (rows i b).1.den = C (((n+1 : ℕ) : K)) * (F * φ g))
    (hRows : DenseReducedGrades.Semantics D hs W rows)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (o : DenseN4Refresh.Output B L V) (ha : dec a = o.numerator) (hb : dec br = o.denominator)
    (hbr : o.denominator ≠ 0) (hcross : ι o.numerator = ι o.denominator * (o.unit : L))
    (k : Output K n (s+(l+orbitWidth v s Q))) (hk : run hn f g D.zeta a br rows = some k) :
    Submodule.span A (Set.range fun i : k.Generator => dec (k.words i)) =
      (effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit)))).restrictScalars A := by
  obtain ⟨native,hNative,rfl⟩ := run_parts hn f g D.zeta a br rows k hk
  let M := literalModulus f g D.zeta br
  obtain ⟨hH,_⟩ := modulus_mem D hs hq f hf g hg br (hb.symm ▸ hbr) W hW I hI hgDiv
  have hM : (φ M).Monic := by
    unfold M
    rw [literalModulus_exact f g D.zeta br (hf.symm ▸ D.monic.ne_zero) hH]
    exact monic_normalize (mul_ne_zero (hf.symm ▸ D.monic.ne_zero) hH)
  refine words_span D hs hq ⟨M,native⟩ (matrix M hn f D.zeta a br rows) hNative hM _ ?_ ?_ ?_
  · exact returned_contains_modulus D hs hq f hf g hg I W hI hW hgDiv a br o ha hb hbr hcross
  · intro x
    exact returned_projection_iff_of_den D hs hq hn f hf g hg I W hI hW hsplit hgDiv
      rows hden hRows a br x o ha hb hbr hcross
  · intro _ x
    exact returned_reduced_projection_iff_of_den D hs hq hn f hf g hg I W hI hW hsplit hgDiv
      rows hden hRows a br x o ha hb hbr hcross

end
end DenseRefreshKernel

end PrimeFieldFactorization.RiemannRoch
