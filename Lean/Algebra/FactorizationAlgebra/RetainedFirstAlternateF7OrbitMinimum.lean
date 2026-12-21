module

public import FactorizationAlgebra.RetainedFirstAlternateF7VectorWrap
public import FactorizationAlgebra.RetainedFirstMarkPostNorm

/-! No affine place divides all three deck conjugates of the exact fixed
vector of the alternate F7 run. A Fourier combination gives Y²; the
ordinary sum gives an X-polynomial coprime to F. This proof uses neither
an enumeration of affine places nor full orbits of closed points. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.FirstAlternateF7
open FirstMarkPositiveF7 RiemannRoch
noncomputable section

local instance alternateOrbitMinPrime : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance alternateOrbitMinIrred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance alternateOrbitMinFinite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance alternateOrbitMinGalois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance alternateOrbitMinDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf
local instance alternateOrbitMinFraction : IsFractionRing B Lf := integralClosure.isFractionRing_of_finite_extension Kb Lf

local notation "c" => algebraMap k Lf
local notation "cb" => algebraMap k B
local notation "bmap" => algebraMap B Lf

/-- The nonzero vector already checked against the actual issued operator. -/
def alternateVectorUnit : Lfˣ := Units.mk0 alternateVector alternateVector_ne_zero

def alternateConstantPart : Lf := c 6*x^2+x+1
def alternateLinearPart : Lf := c 3*x+c 6

theorem alternateVector_parts :
    alternateVector = alternateConstantPart+alternateLinearPart*y+c 5*y^2 := by
  unfold alternateVector alternateConstantPart alternateLinearPart
  ring

private theorem alternateOrbit_deck_y : σ y = c 2*y := by
  have H := coverKummerGenerator_y F (2+1) D.zeta D.zeta_pow_eq_one
  rw [coverChartMap_y] at H
  exact H

private theorem alternateOrbit_deck_x : σ x = x := AlgEquiv.commutes σ (algebraMap k[X] Kb X)
private theorem alternateOrbit_deck_c (a : k) : σ (c a) = c a :=
  AlgEquiv.commutes σ (algebraMap k Kb a)

private theorem alternateOrbit_deck_A : σ alternateConstantPart = alternateConstantPart := by
  simp only [alternateConstantPart,map_add,map_mul,map_pow,map_one,alternateOrbit_deck_x,alternateOrbit_deck_c]

private theorem alternateOrbit_deck_B : σ alternateLinearPart = alternateLinearPart := by
  simp only [alternateLinearPart,map_add,map_mul,alternateOrbit_deck_x,alternateOrbit_deck_c]

theorem alternateVector_conjugates :
    σ alternateVector = alternateConstantPart+(c 2*alternateLinearPart)*y+c 6*y^2 ∧
    (σ^2) alternateVector = alternateConstantPart+(c 4*alternateLinearPart)*y+c 3*y^2 := by
  have h₁ : σ alternateVector = alternateConstantPart+(c 2*alternateLinearPart)*y+c 6*y^2 := by
    conv_lhs => rw [alternateVector_parts]
    simp only [map_add,map_mul,map_pow,alternateOrbit_deck_A,alternateOrbit_deck_B,
      alternateOrbit_deck_y,alternateOrbit_deck_c]
    have h : c 5 * (c 2)^2 = c 6 := by
      simpa only [map_pow,map_mul] using congrArg c (show (5:k)*2^2=6 by decide)
    calc
      _ = alternateConstantPart+c 2*alternateLinearPart*y+(c 5*(c 2)^2)*y^2 := by ring
      _ = _ := by rw [h]
  refine ⟨h₁,?_⟩
  rw [pow_two,AlgEquiv.mul_apply,h₁]
  simp only [map_add,map_mul,map_pow,alternateOrbit_deck_A,alternateOrbit_deck_B,
    alternateOrbit_deck_y,alternateOrbit_deck_c]
  have h : c 6 * (c 2)^2 = c 3 := by
    simpa only [map_pow,map_mul] using congrArg c (show (6:k)*2^2=3 by decide)
  have h' : (c 2)^2 = c 4 := by
    simpa only [map_pow] using congrArg c (show (2:k)^2=4 by decide)
  calc
    _ = alternateConstantPart+((c 2)^2*alternateLinearPart)*y+(c 6*(c 2)^2)*y^2 := by ring
    _ = _ := by rw [h,h']

set_option maxHeartbeats 650000 in
theorem alternateOrbit_fourier :
    c 5*(alternateVector+σ alternateVector+(σ^2) alternateVector) = alternateConstantPart ∧
    alternateVector+c 2*σ alternateVector+c 4*(σ^2) alternateVector = y^2 := by
  obtain ⟨h₁,h₂⟩ := alternateVector_conjugates
  rw [h₁,h₂]
  have h₀ := alternateVector_parts
  rw [h₀]
  have hc₁ : c 5+c 6+c 3 = 0 := by
    simpa only [map_add,map_zero] using congrArg c (show (5:k)+6+3=0 by decide)
  have hc₂ : 1+c 2+c 4 = 0 := by
    simpa only [map_one,map_add,map_zero] using congrArg c (show (1:k)+2+4=0 by decide)
  have hc₃ : c 5*(1+1+1) = 1 := by
    simpa only [map_one,map_add,map_mul] using congrArg c (show (5:k)*(1+1+1)=1 by decide)
  have hc₄ : 1+(c 2)^2+(c 4)^2 = 0 := by
    simpa only [map_one,map_pow,map_add,map_zero] using congrArg c (show (1:k)+2^2+4^2=0 by decide)
  have hc₅ : c 5+c 2*c 6+c 4*c 3 = 1 := by
    simpa only [map_one,map_add,map_mul] using congrArg c (show (5:k)+2*6+4*3=1 by decide)
  constructor
  · calc
      _ = (c 5*(1+1+1))*alternateConstantPart+
        c 5*(1+c 2+c 4)*alternateLinearPart*y+c 5*(c 5+c 6+c 3)*y^2 := by ring
      _ = _ := by rw [hc₁,hc₂,hc₃]; simp
  · calc
      _ = (1+c 2+c 4)*alternateConstantPart+
        (1+(c 2)^2+(c 4)^2)*alternateLinearPart*y+(c 5+c 2*c 6+c 4*c 3)*y^2 := by ring
      _ = _ := by rw [hc₂,hc₄,hc₅]; simp

theorem alternateConstantPart_coprime :
    alternateConstantPart^2-(x-c 2)*y^3 = 1 := by
  have H : ((C (6:k)*X^2+X+1)^2-(X-C 2)*F : k[X])=1 := by
    simp only [F]
    -- Collect only in X; coefficient arithmetic is in the actual F7.
    have h₀ : (6:k)^2=1 := by decide
    have h₁ : (6:k)+(6:k)=5 := by decide
    have h₂ : (5:k)+1=6 := by decide
    have h₃ : (5:k)+2=0 := by decide
    have h₄ : (6:k)+1=0 := by decide
    have h₅ : (2:k)-(2:k)=0 := by decide
    calc
      _ = C ((6:k)^2-1)*X^4+C (6+6+2:k)*X^3+C (6+6+1+1:k)*X^2+C (2-2:k)*X+1 := by
        simp only [map_add,map_sub,map_pow,map_one]
        rw [show (C (2:k) : k[X]) = 1+1 by
          simpa only [map_add,map_one] using congrArg C (show (2:k)=(1:k)+1 by decide)]
        ring
      _ = _ := by
        rw [h₀,h₁,h₂,h₃,h₄,h₅]; simp
  have H' := congrArg Cpl H
  simp only [map_sub,map_add,map_mul,map_pow,map_one] at H'
  have hy : y^3 = Cpl F := coverBranchCoordinate_pow (F := F) (q := (2+1))
  rw [hy]
  exact H'

private theorem alternateOrbit_integral (n : ℕ) :
    IsIntegral k[X] ((σ^n) alternateVector) :=
  alternateVector_integral.map ((σ^n).restrictScalars k[X]).toAlgHom

private def altInt (x : Lf) (hx : IsIntegral k[X] x) : B := ⟨x,hx⟩

private theorem altInt_const (z : k) : bmap (cb z) = c z := by
  exact (IsScalarTower.algebraMap_apply k B Lf z).symm

private theorem altIntegral_y : IsIntegral k[X] y := by
  let ch := affineChartEquiv D.zeta (splitInfinity_primitive D) h3 hsep.squarefree
  apply (IsIntegralClosure.isIntegral_iff (A := B)).mpr
  refine ⟨ch (yCoord F (2+1)),?_⟩
  rw [affineChartEquiv_value,coverChartMap_y]
  rfl

private theorem altIntegral_x : IsIntegral k[X] x := isIntegral_algebraMap

private theorem altIntegral_A : IsIntegral k[X] alternateConstantPart := by
  have h₆ : IsIntegral k[X] (c 6) := by
    rw [IsScalarTower.algebraMap_apply k k[X] Lf]
    exact isIntegral_algebraMap
  exact (((h₆.mul (altIntegral_x.pow 2)).add altIntegral_x).add isIntegral_one)

set_option maxHeartbeats 800000 in
theorem alternateOrbitMinimum (p : P) :
    (∀ n : ℕ, 0 ≤ (deckD^[n] (divD alternateVectorUnit)) (.inl p)) ∧
    (∃ n < 3, (deckD^[n] (divD alternateVectorUnit)) (.inl p) = 0) := by
  let u (n : ℕ) : B := altInt ((σ^n) alternateVector) (alternateOrbit_integral n)
  let A : B := altInt alternateConstantPart altIntegral_A
  let Xb : B := altInt x altIntegral_x
  let Yb : B := altInt y altIntegral_y
  have inject : Function.Injective bmap := IsFractionRing.injective B Lf
  have h₁ : cb 5*(u 0+u 1+u 2)=A := by
    apply inject
    change bmap (cb 5)*((σ^0) alternateVector+(σ^1) alternateVector+(σ^2) alternateVector)=alternateConstantPart
    rw [altInt_const,pow_zero,pow_one,AlgEquiv.one_apply]
    exact alternateOrbit_fourier.1
  have h₂ : u 0+cb 2*u 1+cb 4*u 2=Yb^2 := by
    apply inject
    change (σ^0) alternateVector+bmap (cb 2)*(σ^1) alternateVector+
      bmap (cb 4)*(σ^2) alternateVector=y^2
    rw [altInt_const,altInt_const,pow_zero,pow_one,AlgEquiv.one_apply]
    exact alternateOrbit_fourier.2
  have h₃ : A^2-(Xb-cb 2)*Yb^3=1 := by
    apply inject
    change alternateConstantPart^2-(x-bmap (cb 2))*y^3=1
    rw [altInt_const]
    exact alternateConstantPart_coprime
  have he (n : ℕ) : (deckD^[n] (divD alternateVectorUnit)) (.inl p) =
      coverAffinePrincipalCoeff F (2+1) ((σ^n) alternateVector) p := by
    rw [← normRankOne_div_deck D,coverPrincipalFinsupp_apply,coverPrincipalCoeff,normRankOne_val_deck D]
    rfl
  have hNZ (n : ℕ) : (σ^n) alternateVector ≠ 0 :=
    (map_ne_zero (σ^n)).mpr alternateVector_ne_zero
  have hn (n : ℕ) : 0 ≤ (deckD^[n] (divD alternateVectorUnit)) (.inl p) := by
    rw [he]
    exact (coverAffine_integral_iff_nonnegative_orders _ (hNZ n)).mp (alternateOrbit_integral n) p
  refine ⟨hn,?_⟩
  by_contra hc
  push Not at hc
  have hMem (n : ℕ) (hn' : n < 3) : u n ∈ p.asIdeal := by
    have hs : 0 < coverAffinePrincipalCoeff F (2+1) ((σ^n) alternateVector) p :=
      he n ▸ lt_of_le_of_ne (hn n) (Ne.symm (hc n hn'))
    apply (p.valuation_lt_one_iff_mem (K := Lf) (u n)).mp
    change p.valuation Lf ((σ^n) alternateVector) < 1
    rw [← coverAffinePrincipalCoeff_value F (2+1) _ (hNZ n) p,← exp_zero,exp_lt_exp]
    omega
  have hA : A ∈ p.asIdeal := h₁ ▸ Ideal.mul_mem_left _ _
    (p.asIdeal.add_mem (p.asIdeal.add_mem (hMem 0 (by decide)) (hMem 1 (by decide))) (hMem 2 (by decide)))
  have hY : Yb^2 ∈ p.asIdeal := h₂ ▸ p.asIdeal.add_mem
    (p.asIdeal.add_mem (hMem 0 (by decide)) (Ideal.mul_mem_left _ _ (hMem 1 (by decide))))
    (Ideal.mul_mem_left _ _ (hMem 2 (by decide)))
  have hY₃ : Yb^3 ∈ p.asIdeal := by
    rw [pow_succ']
    exact Ideal.mul_mem_left _ _ hY
  have Hone : (1 : B) ∈ p.asIdeal := h₃ ▸ p.asIdeal.sub_mem
    (by rw [pow_two]; exact Ideal.mul_mem_left _ _ hA)
    (Ideal.mul_mem_left _ _ hY₃)
  exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ Hone isUnit_one)

end
end PrimeFieldFactorization.FirstAlternateF7
