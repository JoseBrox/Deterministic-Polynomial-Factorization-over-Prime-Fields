module

public import FactorizationAlgebra.RetainedIssuedFiniteOrbitTransport

/-! Signed finite deck differences carried as two ordinary ideals.
Cross multiplication transports the old witness without matching any
old and new primes or asserting an infinity coefficient. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedSignedOrbitTransport
noncomputable section

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

section Pair
variable {K : Type} [Field K] {F : K[X]} {q d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d)
local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => HeightOneSpectrum B
local notation "A" => K[X]
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "dec" => retainedDeckIdeal D
local notation "Io" => fun W : V => effectiveAffineIdeal (roundedOrbitExponents W)

def pair (I : Ideal B) : ℕ → Ideal B × Ideal B
  | 0 => (I,⊤)
  | j+1 => let z := pair I j; (z.1*dec z.2,z.2*dec z.1)

private def divPair (W : V) : ℕ → V × V
  | 0 => (W,0)
  | j+1 => let z := divPair W j; (z.1+deck z.2,z.2+deck z.1)

private theorem divPair_nonnegative (W : V) (hW : ∀ p : P, 0 ≤ W (.inl p)) (j : ℕ) :
    (∀ p : P, 0 ≤ (divPair D W j).1 (.inl p)) ∧ (∀ p : P, 0 ≤ (divPair D W j).2 (.inl p)) := by
  induction j with
  | zero => exact ⟨hW,fun _ => by simp [divPair]⟩
  | succ j ih =>
    let U := (divPair D W j).1
    let V₁ := (divPair D W j).2
    change (∀ p : P, 0 ≤ (U+deck V₁) (.inl p)) ∧ (∀ p : P, 0 ≤ (V₁+deck U) (.inl p))
    constructor <;> intro p <;> rw [add_apply,coverPrincipalFinsuppDeck_apply]
    · exact add_nonneg (ih.1 p) (ih.2 _)
    · exact add_nonneg (ih.2 p) (ih.1 _)

private theorem divPair_difference (W : V) (j : ℕ) :
    (divPair D W j).1 - (divPair D W j).2 = (lam : V → V)^[j] W := by
  induction j with
  | zero => change W-0=W; rw [sub_zero]
  | succ j ih =>
    let U := (divPair D W j).1
    let V₁ := (divPair D W j).2
    change (U+deck V₁)-(V₁+deck U) = _
    rw [Function.iterate_succ_apply',← ih]
    change _ = (U-V₁)-deck (U-V₁)
    rw [map_sub]
    abel

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
local instance signedOrbitDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L
local instance signedOrbitFraction : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L
local notation "FI" => FractionalIdeal (nonZeroDivisors B) L
local notation "ival" => fun p (I : Ideal B) => FractionalIdeal.count L p (I : FI)

private theorem pair_effective (W : V) (hW : ∀ p : P, 0 ≤ W (.inl p)) (j : ℕ) :
    pair D (Io W) j = (Io (divPair D W j).1,Io (divPair D W j).2) := by
  induction j with
  | zero =>
    have hZ : roundedOrbitExponents (0 : V) = 0 := by ext p; rfl
    simp [pair,divPair,hZ,effectiveAffineIdeal]
  | succ j ih =>
    let U := (divPair D W j).1
    let V₁ := (divPair D W j).2
    have H := divPair_nonnegative D W hW j
    rw [pair,ih]
    change (Io U * dec (Io V₁),Io V₁ * dec (Io U)) =
      (Io (U+deck V₁),Io (V₁+deck U))
    have hDU (p : P) : 0 ≤ (deck U) (.inl p) := by
      simpa only [Function.iterate_one] using carriedNormPrefixDeck_nonnegative D U H.1 1 p
    have hDV (p : P) : 0 ≤ (deck V₁) (.inl p) := by
      simpa only [Function.iterate_one] using carriedNormPrefixDeck_nonnegative D V₁ H.2 1 p
    have hp := roundedOrbitExp_add_finite U (deck V₁) H.1 hDV
    have hn := roundedOrbitExp_add_finite V₁ (deck U) H.2 hDU
    dsimp only
    rw [roundedOrbitExp_deck D,roundedOrbitExp_deck D,hp,hn,
      effectiveAffineIdeal_add_exponents,effectiveAffineIdeal_add_exponents]

omit [NeZero q] in
private theorem count_effective (p : P) (v : P →₀ ℕ) :
    FractionalIdeal.count L p ((effectiveAffineIdeal v : Ideal B) : FI) = v p := by
  classical
  let en : P →₀ ℤ := v.mapRange Int.ofNat rfl
  have H : en.support = v.support := by ext i; simp [en,Finsupp.mem_support_iff]
  have hI : ((effectiveAffineIdeal v : Ideal B) : FI) = en.prod
      (fun p z => (p.asIdeal : FI)^z) := by
    change (FractionalIdeal.coeIdealHom (nonZeroDivisors B) L)
      (∏ p ∈ v.support, p.asIdeal ^ v p) = _
    rw [Finsupp.prod,H,map_prod]
    apply Finset.prod_congr rfl
    intro w _
    change (↑(w.asIdeal ^ v w) : FI) = (w.asIdeal : FI)^(en w)
    rw [FractionalIdeal.coeIdeal_pow]
    change (w.asIdeal : FI)^(v w) = (w.asIdeal : FI)^((v w : ℕ) : ℤ)
    exact (zpow_natCast _ _).symm
  change FractionalIdeal.count L p ((effectiveAffineIdeal v : Ideal B) : FI) = _
  rw [hI,FractionalIdeal.count_finsuppProd]
  rfl

/-- The two actual ideals encode the signed finite coefficients of
λ^[j] W, with nonzero ideals on both sides. -/
theorem signed_orders (W : V) (hW : ∀ p : P, 0 ≤ W (.inl p)) (j : ℕ) :
    let R := pair D (Io W) j
    R.1 ≠ ⊥ ∧ R.2 ≠ ⊥ ∧
    ∀ p : P, ival p R.1 - ival p R.2 = ((lam : V → V)^[j] W) (.inl p) := by
  dsimp only
  rw [pair_effective D W hW j]
  refine ⟨effectiveAffineIdeal_ne_bot _,effectiveAffineIdeal_ne_bot _,?_⟩
  obtain ⟨hP,hN⟩ := divPair_nonnegative D W hW j
  intro p
  dsimp only
  rw [count_effective,count_effective,← divPair_difference D W j]
  change (((divPair D W j).1 (.inl p)).toNat : ℤ) - (((divPair D W j).2 (.inl p)).toNat : ℤ) =
     (divPair D W j).1 (.inl p) - (divPair D W j).2 (.inl p)
  rw [Int.toNat_of_nonneg (hP p),Int.toNat_of_nonneg (hN p)]

omit [NeZero q] in
private theorem count_mul (p : P) {I J : Ideal B} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ival p (I*J) = ival p I + ival p J := by
  change FractionalIdeal.count L p (↑(I*J) : FI) = _
  rw [FractionalIdeal.coeIdeal_mul,FractionalIdeal.count_mul L p
    (FractionalIdeal.coeIdeal_ne_zero.mpr hI) (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)]

omit [NeZero q] in
private theorem ideal_eq_of_counts (I J : Ideal B) (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ p : P, ival p I = ival p J) : I = J := by
  apply FractionalIdeal.coeIdeal_injective (K := L)
  change (I : FI) = (J : FI)
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' L (FractionalIdeal.coeIdeal_ne_zero.mpr hI),
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' L (FractionalIdeal.coeIdeal_ne_zero.mpr hJ)]
  exact finprod_congr fun p => congrArg (fun z : ℤ => (p.asIdeal : FI)^z) (h p)

/-- Compare the exact integral numerator and denominator of the old
witness against the unsigned pair. No coprimality is required. -/
theorem cross_of_finite (W : V) (hW : ∀ p : P, 0 ≤ W (.inl p)) (j : ℕ)
    (a b : B) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ p : P, coverAffinePrincipalCoeff F q (algebraMap B L a / algebraMap B L b) p =
      ((lam : V → V)^[j] W) (.inl p)) :
    let R := pair D (Io W) j
    Ideal.span {a} * R.2 = Ideal.span {b} * R.1 := by
  let R := pair D (Io W) j
  have hA : (Ideal.span {a} : Ideal B) ≠ ⊥ := fun h => ha (Ideal.span_singleton_eq_bot.mp h)
  have hB : (Ideal.span {b} : Ideal B) ≠ ⊥ := fun h => hb (Ideal.span_singleton_eq_bot.mp h)
  obtain ⟨hP,hN,hSigned⟩ := signed_orders D W hW j
  change Ideal.span {a} * R.2 = Ideal.span {b} * R.1
  apply ideal_eq_of_counts
    (hI := by rw [← Ideal.zero_eq_bot]; exact mul_ne_zero hA hN)
    (hJ := by rw [← Ideal.zero_eq_bot]; exact mul_ne_zero hB hP)
  intro p
  rw [count_mul p hA hN,count_mul p hB hP]
  have H := h p
  change FractionalIdeal.count L p (↑(Ideal.span {a}) : FI) + FractionalIdeal.count L p (↑R.2 : FI) =
    FractionalIdeal.count L p (↑(Ideal.span {b}) : FI) + FractionalIdeal.count L p (↑R.1 : FI)
  rw [finitePrincipalCoeff_div_factors a b ha hb,
    ← FractionalIdeal.count_coeIdeal L p hA,← FractionalIdeal.count_coeIdeal L p hB,
    ← hSigned p] at H
  change FractionalIdeal.count L p (↑(Ideal.span {a}) : FI) - FractionalIdeal.count L p (↑(Ideal.span {b}) : FI) =
    FractionalIdeal.count L p (↑R.1 : FI) - FractionalIdeal.count L p (↑R.2 : FI) at H
  omega

end Pair

section Extension
variable {K E : Type} [Field K] [Field E] {F : K[X]} {n d u s : ℕ} (e : K →+* E)
local notation "Q" => (n+1)
local notation "F₀" => F.map e
local notation "B" => CoverAffineIntegral F Q
local notation "B₀" => CoverAffineIntegral F₀ Q
local notation "L" => CoverFunctionField F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
variable [source : Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [target : Fact (Irreducible (coverKummerPolynomial (F.map e) (n+1)))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map e) (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (D₀ : SplitKummerInfinityData (F.map e) (n+1) d)
variable (hs₀ : (F.map e).Separable) (hq₀ : ((n+1 : ℕ) : E) ≠ 0)
local notation "ρ" => AffineFieldExtension.affineMap e F Q D.zeta (splitInfinity_primitive D) hq
  (Separable.squarefree hs) D₀.zeta (splitInfinity_primitive D₀) hq₀ (Separable.squarefree hs₀)

theorem map_pair (hz : e D.zeta = D₀.zeta) (I : Ideal B) (j : ℕ) :
    let R := pair D I j
    pair D₀ (I.map ρ) j = (R.1.map ρ,R.2.map ρ) := by
  dsimp only
  induction j with
  | zero => simp [pair,Ideal.map_top]
  | succ j ih =>
    rw [pair,pair,ih]
    simp only [Ideal.map_mul,IssuedFiniteOrbitTransport.ideal_deck_map e D hs hq D₀ hs₀ hq₀ hz]

/-- The actual target pair satisfies the transported cross product from
the source, with the original integral numerator and denominator mapped
literally and no new-prime correspondence. -/
theorem map_cross (hz : e D.zeta = D₀.zeta) (I : Ideal B) (j : ℕ) (a b : B)
    (hc : Ideal.span {a} * (pair D I j).2 = Ideal.span {b} * (pair D I j).1) :
    Ideal.span {ρ a} * (pair D₀ (I.map ρ) j).2 = Ideal.span {ρ b} * (pair D₀ (I.map ρ) j).1 := by
  have H := congrArg (Ideal.map ρ) hc
  rw [map_pair e D hs hq D₀ hs₀ hq₀ hz]
  simpa only [Ideal.map_mul,Ideal.map_span,Set.image_singleton] using H

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
local instance finishedOrbitFraction : IsFractionRing B L :=
  integralClosure.isFractionRing_of_finite_extension (RatFunc K) L
local notation "read" => @DenseRefreshMod.read K _ F n d source D hs hq _
local notation "read₀" => @DenseRefreshMod.read E _ F₀ n d target D₀ hs₀ hq₀ _
local notation "Io" => fun W : V => effectiveAffineIdeal (roundedOrbitExponents W)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

/-- The same actual finished row bank presents the extended ideal,
and the same old LiveAt witness supplies a transported cross product.
This asserts its finite identity only, not a new whole-divisor LiveAt. -/
theorem finished_live_cross (hz : e D.zeta = D₀.zeta)
    (p : FinishedFieldHandoff.Finished K Q u s) (W Einf : V)
    (hSpan : Submodule.span K[X] (Set.range fun i => read (DenseRefreshPivot.rows p.seed i)) =
      (Io W).restrictScalars K[X])
    (hW : ∀ v : P, 0 ≤ W (.inl v)) (hInf : ∀ v : P, Einf (.inl v) = 0)
    (j : ℕ) (c : Lˣ) (hc : coverPrincipalFinsupp D c = (lam : V → V)^[j] W-Einf) :
    let I₀ := (Io W).map ρ
    Submodule.span E[X] (Set.range fun i => read₀ (DenseRefreshPivot.rows
      (FinishedFieldHandoff.mapState e p.seed) i)) = I₀.restrictScalars E[X] ∧
    ∃ a b : B, a ≠ 0 ∧ b ≠ 0 ∧ (c : L) = algebraMap B L a / algebraMap B L b ∧
      Ideal.span {ρ a} * (pair D₀ I₀ j).2 = Ideal.span {ρ b} * (pair D₀ I₀ j).1 := by
  obtain ⟨a,b,hb,hc'⟩ := IsFractionRing.div_surjective B (c : L)
  have ha : a ≠ 0 := by
    intro h
    exact c.ne_zero (hc'.symm.trans (by simp [h]))
  have hB := nonZeroDivisors.ne_zero hb
  have H : Ideal.span {a} * (pair D (Io W) j).2 = Ideal.span {b} * (pair D (Io W) j).1 := by
    apply cross_of_finite D W hW j a b ha hB
    intro v
    rw [hc']
    change coverPrincipalFinsupp D c (.inl v) = _
    rw [hc,sub_apply,hInf,sub_zero]
  exact ⟨AffineFieldExtension.finished_span e D hs hq D₀ hs₀ hq₀ p _ hSpan,
    a,b,ha,hB,hc'.symm,map_cross e D hs hq D₀ hs₀ hq₀ hz _ j a b H⟩

end Extension
end
end PrimeFieldFactorization.RiemannRoch.IssuedSignedOrbitTransport
