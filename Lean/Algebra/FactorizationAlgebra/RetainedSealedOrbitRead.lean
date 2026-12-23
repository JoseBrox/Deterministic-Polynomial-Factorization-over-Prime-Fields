module

public import FactorizationAlgebra.RetainedSealedMarkedOrders
public import FactorizationAlgebra.RetainedValuationPackets
public import FactorizationAlgebra.RetainedIssuedLocalNorm
public import FactorizationAlgebra.RetainedSignedOuterOrbit

/-! The selected order of the retained divisor determines the Hasse
read of the actual monic orbit word. No cofactor or target equality is
an input to the single build and read. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SealedOrbitRead
noncomputable section

open FinishedFieldHandoff (Finished mapWord mapState)
local notation "φ" => denseCertificatePolynomial

section Order

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s v : ℕ}
local notation "Q" => (n+1)
local notation "L" => CoverFunctionField F Q
local notation "V" => SplitCoverDivisor F Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)

/-- The order of a base polynomial at the ramification center is q
times its native multiplicity. Apply the existing exact order theorem
with a proof-only numerator supported in row zero. -/
theorem polynomial_marked_order (t : K) (ht : F.IsRoot t) (g : K[X]) (hg : g ≠ 0) :
    coverAffinePrincipalCoeff F Q (coverPolynomial F Q g) (markedAffineCenter (q := Q) hs t ht) =
      (Q : ℤ) * (g.rootMultiplicity t : ℤ) := by
  let a : Fin Q → K[X] := fun i => if i = 0 then g else 0
  obtain ⟨i,hi,_,hVal⟩ := affineRows_marked_min hs t ht a ⟨0,by simpa [a] using hg⟩
  have hzero : i = 0 := by
    by_contra hn
    simp [a,hn] at hi
  subst i
  have hNum : coverNumerator F Q a = coverPolynomial F Q g := by
    unfold coverNumerator
    rw [Finset.sum_eq_single (0 : Fin Q)]
    · simp [a]
    · intro i _ hi
      simp [a,hi]
    · simp
  rw [hNum,markedTermOrder] at hVal
  have hCoeff := coverAffinePrincipalCoeff_value F Q (coverPolynomial F Q g)
    (basePolynomial_map_ne_zero hg) (markedAffineCenter (q := Q) hs t ht)
  rw [hVal,exp_inj] at hCoeff
  simpa [a] using neg_injective hCoeff

/-- The principal orbit equation for the emitted word determines
the literal root multiplicity, not merely its congruence modulo q. -/
theorem multiplicity_of_orbit (t : K) (ht : F.IsRoot t) (W : V) (r : ℕ)
    (hMarked : W (.inl (markedAffineCenter (q := Q) hs t ht)) = (r : ℤ))
    (g : K[X]) (hg : g ≠ 0)
    (hDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg))) :
    g.rootMultiplicity t = r := by
  have H := congrArg (fun U : V => U (.inl (markedAffineCenter (q := Q) hs t ht))) hDiv
  rw [nextNorm_prefix_at_mark D hs W t ht,hMarked,coverPrincipalFinsupp_apply,coverPrincipalCoeff,
    Units.val_mk0,polynomial_marked_order hs t ht g hg] at H
  have hn : (Q : ℤ) ≠ 0 := by positivity
  exact_mod_cast (mul_left_cancel₀ hn H).symm

/-- Recover the true cofactor and the exact returned normalized
Hasse word, without asserting a target beforehand. -/
theorem read_of_orbit (f : DenseMaskRow K s) (hf : φ f = F) (t : K) (ht : F.IsRoot t)
    (W : V) (r : ℕ) (hMarked : W (.inl (markedAffineCenter (q := Q) hs t ht)) = (r : ℤ))
    (g : DenseMaskRow K v) (hg : (φ g).Monic)
    (hDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg.ne_zero))) :
    ∃ (j : K[X]) (target : DenseMaskRow K v), j.eval t ≠ 0 ∧
      (φ g).rootMultiplicity t = r ∧ φ g = j*(X-C t)^r ∧
      (∀ a < r, denseMarkedHasse g t a = 0) ∧ denseMarkedHasse g t r ≠ 0 ∧
      readRoundedHasseTarget f g t r = some target ∧
      φ target = C (F.derivative.eval t ^ r / j.eval t)*j*(X-C t)^r := by
  have hR := multiplicity_of_orbit D hs t ht W r hMarked (φ g) hg.ne_zero hDiv
  obtain ⟨j,hg',hNot⟩ := (φ g).exists_eq_pow_rootMultiplicity_mul_and_not_dvd hg.ne_zero t
  rw [hR,mul_comm] at hg'
  have hj : j.eval t ≠ 0 := fun h => hNot (dvd_iff_isRoot.mpr h)
  have hC : φ g = C (1:K)*j*(X-C t)^r := by simpa only [map_one,one_mul] using hg'
  obtain ⟨_,hNonzero,target,hRead,hTarget⟩ := readRoundedHasseTarget_exact f g F hf t 1 j r hC one_ne_zero hj
  exact ⟨j,target,hj,hR,hg',(roundedHasseTarget_central g t 1 j r hC).2,hNonzero,hRead,hTarget⟩

include hs in
omit [DecidableEq K] in
/-- On a deck-fixed off-branch finite fibre the unramified base order
of the literal normalized orbit target equals q times the coefficient
of the same carried divisor. Nonzero scalar normalization does not
change this order. -/
theorem normalized_fixed_unramified_order (hq : ((n+1 : ℕ) : K) ≠ 0) (W : V)
    (g target : K[X]) (hg : g ≠ 0) (c : K) (hc : c ≠ 0) (hTarget : target = C c * g)
    (hDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg)))
    (v : {p : K[X] // Irreducible p}) (w : HeightOneSpectrum (CoverAffineIntegral F Q))
    (hOver : w.asIdeal.LiesOver (coverPolynomialPlace v).asIdeal)
    (hOff : ¬ v.val ∣ F)
    (hFix : coverGaloisPlacePullback (A := K[X])
      (coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one) w = w) :
    coverBaseOrder (some v) (algebraMap K[X] (RatFunc K) target) = ((n+1 : ℕ) : ℤ) * W (.inl w) := by
  let : IsDedekindDomain (CoverAffineIntegral F Q) :=
    integralClosure.isDedekindDomain K[X] (RatFunc K) L
  let : IsFractionRing (CoverAffineIntegral F Q) L :=
    integralClosure.isFractionRing_of_finite_extension (RatFunc K) L
  let : Module.IsTorsionFree K[X] L := .trans_faithfulSMul K[X] (RatFunc K) L
  let : Module.IsTorsionFree K[X] (CoverAffineIntegral F Q) := IsIntegralClosure.isTorsionFree K[X] L
  let : w.asIdeal.LiesOver (coverPolynomialPlace v).asIdeal := hOver
  let : Fact (Irreducible v.val) := ⟨v.property⟩
  let w' : (affineBaseIdeal v.val).primesOver (CoverAffineIntegral F Q) :=
    ⟨w.asIdeal,w.isPrime,hOver⟩
  have he : w.asIdeal.ramificationIdx K[X] = 1 :=
    affineOffBranch_ramificationIdx_one D.zeta (splitInfinity_primitive D) hq hs.squarefree hOff w'
  let deckPlace : HeightOneSpectrum (CoverAffineIntegral F Q) →
      HeightOneSpectrum (CoverAffineIntegral F Q) :=
    coverGaloisPlacePullback (A := K[X]) (coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one)
  have hIter (i : ℕ) : deckPlace^[i] w = w := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih]; exact hFix
  have hCoeff : coverAffinePrincipalCoeff F Q (coverPolynomial F Q g) w = ((n+1 : ℕ) : ℤ) * W (.inl w) := by
    have H := congrArg (fun U : V => U (.inl w)) hDiv
    rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff,Units.val_mk0] at H
    rw [← H,signedOuter_prefix_finite_sum D]
    change (∑ i ∈ Finset.range Q, W (.inl (deckPlace^[i] w))) = _
    simp [hIter]
  let p := coverPolynomialPlace v
  have hConst : p.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) (C c)) = 1 := by
    have hn : ¬ v.val ∣ C c :=
      fun h => v.property.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)))
    rw [HeightOneSpectrum.valuation_of_algebraMap,coverPolynomialPlace_intValuation v _ (C_ne_zero.mpr hc),
      multiplicity_eq_zero_of_not_dvd hn]
    simp
  have hScale : p.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) target) =
      p.valuation (RatFunc K) (algebraMap K[X] (RatFunc K) g) := by
    rw [hTarget,map_mul,map_mul,hConst,one_mul]
  have hVal := HeightOneSpectrum.valuation_liesOver L p w (algebraMap K[X] (RatFunc K) g)
  rw [he,pow_one] at hVal
  have hG : algebraMap K[X] (RatFunc K) target ≠ 0 :=
    RatFunc.algebraMap_ne_zero (hTarget.symm ▸ mul_ne_zero (C_ne_zero.mpr hc) hg)
  have h := (coverBaseOrder_valuation_eq_exp_neg v _ hG).symm.trans
    (hScale.trans (hVal.trans (coverAffinePrincipalCoeff_value F Q _
      (basePolynomial_map_ne_zero hg) w).symm))
  rw [hCoeff,exp_inj] at h
  exact neg_injective h

include hs in
omit [DecidableEq K] in
/-- At a genuinely inert off-branch place the same issued
order identity needs only its full relative residue degree.
The actual deck-fixedness follows from the singleton fibre. -/
theorem normalized_inert_unramified_order (hq : ((n+1 : ℕ) : K) ≠ 0) (W : V)
    (g target : K[X]) (hg : g ≠ 0) (c : K) (hc : c ≠ 0) (hTarget : target = C c * g)
    (hDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q g) (basePolynomial_map_ne_zero hg)))
    (v : {p : K[X] // Irreducible p}) (w : HeightOneSpectrum (CoverAffineIntegral F Q))
    (hOver : w.asIdeal.LiesOver (coverPolynomialPlace v).asIdeal)
    (hOff : ¬ v.val ∣ F) (hInert : w.asIdeal.inertiaDeg K[X] = Q) :
    coverBaseOrder (some v) (algebraMap K[X] (RatFunc K) target) = ((n+1 : ℕ) : ℤ) * W (.inl w) := by
  let : Fact (Irreducible v.val) := ⟨v.property⟩
  have hFix : coverGaloisPlacePullback (A := K[X])
      (coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one) w = w :=
    affineOffBranch_inert_pullback_fixed D.zeta (splitInfinity_primitive D) hq hs.squarefree hOff w hOver hInert
  exact normalized_fixed_unramified_order D hs hq W g target hg c hc hTarget hDiv v w hOver hOff hFix

end Order

section Build

variable {K E : Type} [Field K] [DecidableEq K] [Field E] [DecidableEq E]
variable {F : E[X]} {n d u s : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "V" => SplitCoverDivisor F Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : E) ≠ 0)
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F Q)
local notation "dec" => DenseRefreshMod.read D hs hq

/-- Authenticate the existing single actual run from a known rounded
divisor and its exact selected order. No orbit polynomial, cofactor,
or separately proposed Hasse read is supplied. -/
theorem advance_of_order (e : K →+* E) (hn : 1 < Q) (b : Finished K Q u s)
    (hd : b.d = d) (hF : (φ b.cover).map e = F) (hζ : e b.zeta = D.zeta) (hsp : F.Splits)
    (ht : F.IsRoot (e b.selected))
    (hpiv : ∀ i : J, ShiftPivot (fun j : J => j.val*b.d) (DensePivotIdeal.bankColumn b.seed i) i)
    (W : V) (hAff : ∀ p : P, 0 ≤ W (.inl p)) (hDeg : splitCoverDivisorDegree W = 0)
    (hInf : ∀ i : J, W (.inr i) = b.inf)
    (hSpan : Submodule.span E[X] (Set.range fun i => dec (DenseRefreshPivot.rows (mapState e b.seed) i)) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars E[X])
    (hMarked : W (.inl (markedAffineCenter (q := Q) hs (e b.selected) ht)) = (b.r : ℤ)) :
    ∃ out target, ∃ (j : E[X]), FinishedFieldHandoff.advance e hn b = some (out,b.r,target) ∧
      out.ready.seed = mapState e b.seed ∧ out.ready.selected = e b.selected ∧ out.ready.inf = b.inf ∧
      out.stages = n ∧ DenseReducedGrades.Semantics D hs W out.rows ∧
      (∀ a b, φ (out.rows a b).1.den = C (((Q : ℕ) : E))*(F*φ out.ready.g)) ∧
      j.eval (e b.selected) ≠ 0 ∧ (φ out.ready.g).rootMultiplicity (e b.selected) = b.r ∧
      φ out.ready.g = j*(X-C (e b.selected))^b.r ∧
      (∀ a < b.r, denseMarkedHasse out.ready.g (e b.selected) a = 0) ∧
      denseMarkedHasse out.ready.g (e b.selected) b.r ≠ 0 ∧
      φ target = C (F.derivative.eval (e b.selected) ^ b.r / j.eval (e b.selected))*j*(X-C (e b.selected))^b.r ∧
      ∃ hg : (φ out.ready.g).Monic, postNormPrefix D W Q = coverPrincipalFinsupp D
        (Units.mk0 (coverPolynomial F Q (φ out.ready.g)) (basePolynomial_map_ne_zero hg.ne_zero)) := by
  subst d
  let f := mapWord e b.cover
  let t := e b.selected
  let a := mapState e b.seed
  have hPoly : φ f = F := (FinishedFieldHandoff.word_polynomial e b.cover).trans hF
  have hp (i : J) : ShiftPivot (fun j : J => j.val*b.d) (DensePivotIdeal.bankColumn a i) i :=
    FinishedFieldHandoff.pivot_map e b.seed _ i (hpiv i)
  obtain ⟨out,hB,hSteps,_,hSel,hInf',hSeed,_,hRows,hg,hDiv⟩ :=
    DenseOrbitAllGrades.build_exact D hs hq hn f hPoly hsp t b.inf W hAff hDeg hInf a hSpan hp
  obtain ⟨j,target,hj,hR,hG,hLow,hCentral,hRead,hTarget⟩ :=
    read_of_orbit D hs f hPoly t ht W b.r hMarked out.ready.g hg hDiv
  have hRun : FinishedFieldHandoff.advance e hn b = some (out,b.r,target) := by
    dsimp only [f,t,a] at hB hSel hRead
    unfold FinishedFieldHandoff.advance
    dsimp only
    rw [hζ,hB,Option.bind_some,hSel,hRead]
    rfl
  refine ⟨out,target,j,hRun,hSeed,hSel,hInf',hSteps,hRows,?_,hj,hR,hG,hLow,hCentral,hTarget,hg,hDiv⟩
  intro i j
  rw [DenseOrbitAllGrades.build_den hn f D.zeta b.d t b.inf a out hB i j,hPoly]

end Build

section Plateau

open PrimaryReachedOwner (Tower Old Next scalar)
open PrimaryReachedDrive (Issued)
open PrimaryCoefficientHandoff (depth)
open PrimaryPlateauHistory (indexed_geometry retainedDividend)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell : ℕ} (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "K" => Old T
local notation "K'" => Next T
local instance orbitReadOldDecEq : DecidableEq K := Classical.decEq _
local instance orbitReadNewDecEq : DecidableEq K' := Classical.decEq _
variable {P : (Old T)[X]} {F : (Next T)[X]} {d u s m : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial P (n+1)))]
variable [IsGalois (RatFunc (Old T)) (CoverFunctionField P (n+1))]
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D₀ : SplitKummerInfinityData P (n+1) d) (D : SplitKummerInfinityData F (n+1) d)
variable (hs₀ : P.Separable) (hs : F.Separable)
variable (hq₀ : ((n+1 : ℕ) : Old T) ≠ 0) (hq : ((n+1 : ℕ) : Next T) ≠ 0)

/-- At a plateau the actual Issued packet follows from the same retained
bank, exact orders and one unchanged run. Its old cofactor is proof-only
transport of the cofactor of the actual emitted word. -/
theorem issue_from_built (he : depth p Q (ell+1) = depth p Q ell)
    (hP : P.map (scalar T) = F) (hz : scalar T D₀.zeta = D.zeta)
    (b : Finished K Q u s) (W : SplitCoverDivisor P Q)
    (hBank : MountedOwnerSeal.RoundedBank D₀ hs₀ hq₀ (MountedOwnerSeal.aggregatePacket b) W)
    (hOrders : SealedMarkedOrders.Exact hs₀ b W)
    (hCover : φ b.cover = P) (hDeck : b.zeta = D₀.zeta) (hd : b.d = d)
    (hpiv : ∀ i : Fin Q, ShiftPivot (fun j : Fin Q => j.val*b.d) (DensePivotIdeal.bankColumn b.seed i) i)
    (hsp : F.Splits) (ht : F.IsRoot (scalar T b.selected)) (tp : Fin m → K') :
    ∃ I : Issued T D hs hq b (retainedDividend T he hP W) tp,
      (φ I.out.ready.g).rootMultiplicity (scalar T b.selected) = b.r ∧
      (∀ a < b.r, denseMarkedHasse I.out.ready.g (scalar T b.selected) a = 0) ∧
      denseMarkedHasse I.out.ready.g (scalar T b.selected) b.r ≠ 0 := by
  let V' := retainedDividend T he hP W
  obtain ⟨_,hAff,hDeg,hInf,hSpan⟩ :=
    indexed_geometry T D₀ D hs₀ hs hq₀ hq (by rw [he]) he hP hz b W hBank
  have hMarked : V' (.inl (markedAffineCenter (q := Q) hs (scalar T b.selected) ht)) = (b.r : ℤ) := by
    have H := SealedMarkedOrders.indexed T hs₀ hs (by rw [he]) he hP b W hOrders (scalar T b.selected) ht
    change V' (.inl (markedAffineCenter (q := Q) hs (scalar T b.selected) ht)) =
      (if scalar T b.selected = scalar T b.selected then (b.r : ℤ) else 0) at H
    simpa using H
  obtain ⟨out,target,J',hRun,_,_,_,_,hRows,_,hJ,hR,hG,hLow,hCentral,hTarget,hg,hDiv⟩ :=
    advance_of_order D hs hq (scalar T) T.prime.one_lt b hd (hCover ▸ hP) (hDeck ▸ hz)
      hsp ht hpiv V' hAff hDeg hInf hSpan hMarked
  obtain ⟨j,hMap⟩ := Polynomial.map_surjective (scalar T) (IssuedLocalNorm.scalar_plateau_surjective T he) J'
  have hj : j.eval b.selected ≠ 0 := by
    intro H
    apply hJ
    rw [← hMap,eval_map_apply,H,map_zero]
  let P' := (j*(X-C b.selected)^b.r).map (scalar T)
  have hWord : P' = φ out.ready.g := by
    dsimp only [P']
    rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,hMap]
    exact hG.symm
  have hP' : P' ≠ 0 := hWord.symm ▸ hg.ne_zero
  have hPrincipal : postNormPrefix D V' Q = coverPrincipalFinsupp D (Units.mk0
      (coverPolynomial F Q P') (basePolynomial_map_ne_zero hP')) := by
    refine hDiv.trans (congrArg (coverPrincipalFinsupp D) ?_)
    exact Units.ext (congrArg (coverPolynomial F Q) hWord.symm)
  have hDer : F.derivative.eval (scalar T b.selected) =
      scalar T ((φ b.cover).derivative.eval b.selected) := by
    rw [← hP,← hCover,derivative_map,eval_map_apply]
  have hEval : J'.eval (scalar T b.selected) = scalar T (j.eval b.selected) := by
    rw [← hMap,eval_map_apply]
  have hNorm : φ target = (C ((φ b.cover).derivative.eval b.selected ^ b.r / j.eval b.selected) *
      j * (X-C b.selected)^b.r).map (scalar T) := by
    rw [hTarget,hDer,hEval]
    simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
      Polynomial.map_X,map_div₀,map_pow,hMap]
  have hOff (i : Fin m) (hi : F.IsRoot (tp i)) (hne : tp i ≠ scalar T b.selected) :
      V' (.inl (markedAffineCenter (q := Q) hs (tp i) hi)) = 0 := by
    have H := SealedMarkedOrders.indexed T hs₀ hs (by rw [he]) he hP b W hOrders (tp i) hi
    change V' (.inl (markedAffineCenter (q := Q) hs (tp i) hi)) =
      (if tp i = scalar T b.selected then (b.r : ℤ) else 0) at H
    exact H.trans (ite_eq_right hne)
  exact ⟨⟨j,⟨hAff,hDeg,hInf,hSpan,hj,hPrincipal⟩,out,target,hRun,hRows,
    (hg.normalize_eq_self.symm.trans (congrArg normalize hWord).symm),hNorm,hOff⟩,
    hR,hLow,hCentral⟩

end Plateau
end
end PrimeFieldFactorization.RiemannRoch.SealedOrbitRead
