module

public import FactorizationAlgebra.RetainedValuationPackets
public import FactorizationAlgebra.RetainedPreparedInitial

/-! A true ramified-mark prime power has an explicit diagonal lattice in
the original Kummer rows. Construct that lattice from the mark and its
multiplicity, rather than asking for a supplied HNF or basis. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial WithZero IsDedekindDomain PrimeFieldFactorization
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d : ℕ}

def markedLevelExponent (e : ℕ) (i : Fin q) : ℕ :=
  e / q + if i.val < e % q then 1 else 0

/-- This round-up is exact also when the branch residue already
supplies part or all of the requested order. -/
theorem markedLevelExponent_le_iff (e : ℕ) (i : Fin q) (s : ℕ) :
    markedLevelExponent e i ≤ s ↔ e ≤ q*s+i.val := by
  let a := e / q
  let b := e % q
  have hq : 0 < q := Nat.zero_lt_of_lt i.isLt
  have hb : b < q := Nat.mod_lt _ hq
  have he : q*a+b = e := by
    change q*(e/q)+e%q = e
    rw [Nat.add_comm,Nat.mod_add_div]
  unfold markedLevelExponent
  change a + (if i.val < b then 1 else 0) ≤ s ↔ _
  by_cases hi : i.val < b
  · rw [ite_eq_left hi]
    constructor
    · intro h
      have H := Nat.mul_le_mul_left q h
      rw [Nat.mul_succ] at H
      omega
    · intro h
      by_contra! h'
      have H := Nat.mul_le_mul_left q (show s ≤ a by omega)
      omega
  · rw [ite_eq_right hi,add_zero]
    constructor
    · intro h
      have H := Nat.mul_le_mul_left q h
      omega
    · intro h
      by_contra! h'
      have H := Nat.mul_le_mul_left q (show s+1 ≤ a by omega)
      rw [Nat.mul_succ] at H
      have := i.isLt
      omega

/-- Closed dense coefficients of the actual diagonal powers.
The width includes all coefficients without any degree certificate. -/
def denseMarkedLevelBasis (t : K) (e : ℕ) :
    Fin q → Fin q → DenseMaskRow K (e+2) :=
  fun i j k => if i = j then
    ((Nat.choose (markedLevelExponent e i) k.val : ℕ) : K) *
      (-t) ^ (markedLevelExponent e i - k.val)
  else 0

local notation "poly" => denseCertificatePolynomial

theorem denseMarkedLevelBasis_exact (t : K) (e : ℕ) (i j : Fin q) :
    poly (denseMarkedLevelBasis t e i j) =
      if i = j then (X-C t) ^ markedLevelExponent e i else 0 := by
  by_cases h : i = j
  · rw [ite_eq_left h]
    ext k
    rw [denseCertificatePolynomial_coeff,sub_eq_add_neg,← map_neg C,coeff_X_add_C_pow]
    by_cases hk : k < e+2
    · simp [denseCertificateRead,hk,denseMarkedLevelBasis,h,mul_comm]
    · have hExp : markedLevelExponent e i < e+2 := by
        have hle := Nat.div_le_self e q
        unfold markedLevelExponent
        split <;> omega
      simp [denseCertificateRead,hk,Nat.choose_eq_zero_of_lt (show markedLevelExponent e i < k by omega)]
  · simp [denseMarkedLevelBasis,h,denseCertificatePolynomial]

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
local instance : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
local notation "p₀" => markedAffineCenter (q := q) hsep t ht
local notation "b₀" => affineMonomialBasis D.zeta hz hq hsep.squarefree
local notation "val₀" => HeightOneSpectrum.valuation L p₀
local notation "lamD" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

/-- The diagonal divisibility condition is the actual prime-power
membership, not a row-type or rank surrogate. -/
theorem markedPrimePow_mem_rows (e : ℕ) (x : B) :
    x ∈ (p₀).asIdeal ^ e ↔
      ∀ i, (X-C t)^markedLevelExponent e i ∣ (b₀).repr x i := by
  by_cases h0 : x = 0
  · rw [h0]
    constructor
    · intro _ i
      rw [(b₀).repr.map_zero,zero_apply]
      exact dvd_zero _
    · intro _
      exact Submodule.zero_mem _
  have ha : ∃ i, (b₀).repr x i ≠ 0 := by
    by_contra! h
    apply h0
    apply (b₀).repr.injective
    apply Finsupp.ext
    intro i
    rw [(b₀).repr.map_zero,zero_apply]
    exact h i
  obtain ⟨i,hi,hle,hv⟩ := affineRows_marked_min hsep t ht (fun i => (b₀).repr x i) ha
  rw [affineMonomialRows_value] at hv
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem,
    ← HeightOneSpectrum.valuation_of_algebraMap (K := L),hv,exp_le_exp,neg_le_neg_iff]
  have H (j : Fin q) (hj : (b₀).repr x j ≠ 0) :
      ((X-C t)^markedLevelExponent e j ∣ (b₀).repr x j) ↔
        e ≤ markedTermOrder (fun i => (b₀).repr x i) t j := by
    rw [← le_rootMultiplicity_iff hj]
    exact markedLevelExponent_le_iff _ _ _
  constructor
  · intro hn j
    by_cases hj : (b₀).repr x j = 0
    · simp [hj]
    · exact (H j hj).mpr ((by exact_mod_cast hn : e ≤ markedTermOrder (fun i => (b₀).repr x i) t i).trans
        (hle j hj))
  · intro h
    exact_mod_cast ((H i hi).mp (h i))

/-- The dense constructor is a genuine basis for the original
ramified prime power, at every nonnegative multiplicity. -/
theorem denseMarkedLevelBasis_auth (e : ℕ) :
    ∃ b : Module.Basis (Fin q) K[X] ↥(affineIdealModule ((p₀).asIdeal ^ e)),
      denseCertificateMatrix (denseMarkedLevelBasis (q := q) t e) =
        affineIdealMatrix D.zeta hz hq hsep.squarefree b := by
  let I := affineIdealModule ((p₀).asIdeal ^ e)
  let c (i : Fin q) := (X-C t)^markedLevelExponent e i
  let g (i : Fin q) := c i • b₀ i
  let lin := Fintype.linearCombination K[X] g
  have hc (i : Fin q) : c i ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero _)
  have he (u : Fin q → K[X]) (i : Fin q) : (b₀).repr (lin u) i = c i * u i := by
    let r := (b₀).repr.toLinearMap
    change r (lin u) i = _
    rw [show lin u = ∑ j, u j • g j from Fintype.linearCombination_apply _ _ _,
      map_sum r,sum_apply]
    rw [Finset.sum_eq_single i]
    · simp [r,g,smul_smul,Module.Basis.repr_self,mul_comm]
    · intro j _ hj
      simp [r,g,smul_smul,Module.Basis.repr_self,hj]
    · simp
  let f : (Fin q → K[X]) →ₗ[K[X]] ↥I := lin.codRestrict _ (fun u => by
    change lin u ∈ (p₀).asIdeal ^ e
    rw [markedPrimePow_mem_rows D hz hq hsep t ht]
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
      (markedPrimePow_mem_rows D hz hq hsep t ht e x).mp x.property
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
  change denseCertificatePolynomial (denseMarkedLevelBasis t e i j) =
    (b₀).repr (lin ((Pi.basisFun K[X] (Fin q)) j)) i
  rw [he,denseMarkedLevelBasis_exact]
  simp only [Pi.basisFun_apply,Pi.single_apply]
  by_cases hij : i = j
  · simp [hij,c]
  · simp [hij]

end Geometry
section Packet
variable [NeZero q]

/-- The neutral correction is a real one-over-one packet. -/
def markedLevelOne : AffineSupportFractionPacket K q :=
  let one : Fin q → Fin 1 → K := fun i _ => if i.val = 0 then 1 else 0
  ⟨1,1,one,one⟩

def markedSheetLambda (x : Fin q → ℤ) (i : Fin q) : ℤ :=
  x i - x ((finRotate q).symm i)

def markedSheetChain (N : ℕ) (last : Fin q → ℤ) (s : ℕ) : Fin q → ℤ :=
  markedSheetLambda^[N-1-s] last

/-- A genuine one-mark level, using the original named-sheet signs.
With C=B=1 the corrected target is W−λD, not its negative. -/
def markedLevelPacket (t : K) (e N s : ℕ) (inf last : Fin q → ℤ) :
    RetainedFactorFreeLevel K q where
  affine := ⟨e+2,denseMarkedLevelBasis t e,markedLevelOne,markedLevelOne⟩
  req := fun j => markedSheetChain N last s j - markedSheetLambda inf j

variable [DecidableEq K]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum B
local notation "V" => SplitCoverDivisor F q
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain K[X] (RatFunc K) L

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hsep : F.Separable) (t : K) (ht : F.IsRoot t)
local notation "p₀" => markedAffineCenter (q := q) hsep t ht
local notation "lamD" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

/-- The actual prime power exponent plus the original infinity row. -/
noncomputable def markedLevelDivisor (e : ℕ) (inf : Fin q → ℤ) : V :=
  Finsupp.single (.inl p₀) (e : ℤ) + infinityDivisorOfSheets inf

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem markedLevelOne_rows :
    (markedLevelOne (K := K) (q := q)).rows = (⟨1,1⟩ : CorrectionRows K) := by
  let row : Fin q → Fin 1 → K := fun i _ => if i.val = 0 then 1 else 0
  have H : denseAffineRawPolynomial row = (1 : K[X][X]) := by
    unfold denseAffineRawPolynomial
    rw [Finset.sum_eq_single (0 : Fin q)]
    · simp [row,denseCertificatePolynomial]
    · intro j _ hj
      have h : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [row,denseCertificatePolynomial,hj]
    · simp
  change (⟨denseAffineRawPolynomial row,denseAffineRawPolynomial row⟩ : CorrectionRows K) = _
  rw [H]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem markedLevelOne_value :
    correctionRowValue F q (markedLevelOne (K := K) (q := q)).rows = 1 := by
  have H : branchCoverMk F q (1 : K[X][X]) = 1 :=
    map_one ((coverChartMap F q).comp (AdjoinRoot.mk (equation F q)))
  simp [markedLevelOne_rows,correctionRowValue,H]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
private theorem markedSheetLambda_value (W : V) (j : Fin q) :
    (lamD W) (.inr j) = markedSheetLambda (fun i => W (.inr i)) j := by
  rw [principalLambda,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_apply,
    markedSheetLambda]
  change W (.inr j) - (coverPrincipalFinsuppDeck D) W (.inr j) = _
  rw [coverPrincipalFinsuppDeck_apply]
  rfl

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
theorem markedSheetChain_value (N s : ℕ) (last : Fin q → ℤ) (j : Fin q) :
    principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N
      (infinityDivisorOfSheets last) s (.inr j) = markedSheetChain N last s j := by
  unfold principalInfinityChain markedSheetChain
  generalize (N-1-s) = a
  induction a generalizing j with
  | zero => exact infinityDivisorOfSheets_infinity last j
  | succ a ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',markedSheetLambda_value D]
    dsimp only [markedSheetLambda]
    rw [ih,ih]

/-- All four field packets of this level have been generated: the
original basis, both genuine neutral fractions, and the original
infinity requirements. The theorem supplies the existing caller’s
authentication without a proposed basis or independently supplied req. -/
theorem markedLevelPacket_auth (e N s : ℕ) (inf last : Fin q → ℤ) (Div : ℕ → V)
    (hDiv : Div s = markedLevelDivisor hsep t ht e inf) :
    let a := markedLevelPacket t e N s inf last
    RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree a (Div s)
      (preparedS2Target D (retainedPrincipalTarget D N Div (infinityDivisorOfSheets last))
        (fun _ => factorFreePacketUnit (F := F) (markedLevelOne (K := K) (q := q)))
        (fun _ => factorFreePacketUnit (F := F) (markedLevelOne (K := K) (q := q))) s) := by
  dsimp only
  have h1 : correctionRowValue F q (markedLevelOne (K := K) (q := q)).rows ≠ 0 :=
    markedLevelOne_value (F := F) (q := q) ▸ one_ne_zero
  refine ⟨?_,h1,h1,?_⟩
  · let expn : P →₀ ℕ := Finsupp.single p₀ e
    have H := denseMarkedLevelBasis_auth D hz hq hsep t ht e
    have he : effectiveAffineIdeal expn = (p₀).asIdeal ^ e :=
      effectiveAffineIdeal_single_exponent p₀ e
    rw [← he] at H
    obtain ⟨b,hb⟩ := H
    refine ⟨expn,b,hb,?_⟩
    intro p
    rw [hDiv,markedLevelDivisor,add_apply,infinityDivisorOfSheets_affine,add_zero]
    by_cases h : p = p₀
    · subst p
      simp [expn]
    · simp [expn,h]
  · funext j
    rw [preparedPrincipalInfinity,preparedS2Target,sub_self,zero_sub,retainedPrincipalTarget,
      neg_apply,sub_apply,markedSheetChain_value D,markedSheetLambda_value D]
    change markedSheetChain N last s j - markedSheetLambda inf j =
      -(markedSheetLambda (fun i => Div s (.inr i)) j - markedSheetChain N last s j)
    have H : (fun i => Div s (.inr i)) = inf := by
      funext i
      rw [hDiv,markedLevelDivisor,add_apply,infinityDivisorOfSheets_infinity]
      simp
    rw [H]
    ring

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The multiplicity-one balanced input is literally the public
first ramification lift, not a different divisor with the same degree. -/
theorem markedLevelDivisor_first :
    markedLevelDivisor (q := q) hsep t ht 1 (fun j : Fin q => if j = 0 then -1 else 0) =
      firstRamificationLift (q := q) hsep t ht := by
  classical
  apply Finsupp.ext
  intro z
  rw [markedLevelDivisor,firstRamificationLift,add_apply,sub_apply]
  cases z with
  | inl p => rw [infinityDivisorOfSheets_affine]; simp
  | inr j =>
    rw [infinityDivisorOfSheets_infinity]
    by_cases h : j = 0 <;> simp [h]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
/-- The finite marked summand is fixed by the deck, so applying lambda
really keeps only the generated infinity row. -/
theorem markedLevelDivisor_lambda (e : ℕ) (inf : Fin q → ℤ) :
    lamD (markedLevelDivisor hsep t ht e inf) = infinityDivisorOfSheets (markedSheetLambda inf) := by
  let x : CoverPrincipalPlace F q := .inl p₀
  have hfix : coverPrincipalDeckEquiv D x = x := by
    rw [coverPrincipalDeckEquiv_apply,coverPrincipalDeckIndex]
    exact congrArg Sum.inl (branchGlobalPlace_deck_fixed F q t _ ht _ D.zeta D.zeta_pow_eq_one)
  have he (z : CoverPrincipalPlace F q) :
      x = coverPrincipalDeckIndex D z ↔ x = z := by
    rw [← coverPrincipalDeckEquiv_apply]
    constructor
    · intro h
      exact (coverPrincipalDeckEquiv D).injective (hfix.trans h)
    · intro h
      rw [← h,hfix]
  apply Finsupp.ext
  intro z
  cases z with
  | inl p =>
    rw [infinityDivisorOfSheets_affine,principalLambda,AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply,sub_apply]
    change markedLevelDivisor hsep t ht e inf (.inl p) -
      (coverPrincipalFinsuppDeck D) (markedLevelDivisor hsep t ht e inf) (.inl p) = 0
    rw [coverPrincipalFinsuppDeck_apply]
    have hn (p : P) : markedLevelDivisor hsep t ht e inf (.inl p) =
        Finsupp.single x (e : ℤ) (.inl p) := by
      rw [markedLevelDivisor,add_apply,infinityDivisorOfSheets_affine,add_zero]
    let r : P := coverGaloisPlacePullback (A := K[X])
      (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one) p
    change markedLevelDivisor hsep t ht e inf (.inl p) -
      markedLevelDivisor hsep t ht e inf (.inl r) = 0
    rw [hn p,hn r]
    have E := he (.inl p)
    change (x = .inl r) ↔ x = .inl p at E
    classical
    have E' : (Sum.inl r : CoverPrincipalPlace F q) = x ↔ .inl p = x :=
      ⟨fun h => (E.mp h.symm).symm,fun h => (E.mpr h.symm).symm⟩
    simp only [Finsupp.single_apply,E',sub_self]
  | inr j =>
    rw [markedSheetLambda_value D,infinityDivisorOfSheets_infinity]
    have H : (fun i => (markedLevelDivisor hsep t ht e inf) (.inr i)) = inf := by
      funext i
      rw [markedLevelDivisor,add_apply,infinityDivisorOfSheets_infinity]
      simp
    rw [H]

include hz hq hsep ht in
/-- A one-level genuine geometric test, with a nontrivial prime power.
At this exact terminal infinity correction the native retained runner
selects a packet; no principal witness is passed into the solver. -/
theorem markedSingletonRetained_some {v : ℕ} (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (e : ℕ) (inf : Fin q → ℤ) :
    ∃ a : AffineSupportFractionPacket K q,
      runFactorFreeRetainedCorrection d D.zeta f
        (fun s => markedLevelPacket t e 1 s inf (markedSheetLambda inf)) 1 = some (0,a) := by
  let Div : ℕ → V := fun _ => markedLevelDivisor hsep t ht e inf
  let W : V := infinityDivisorOfSheets (markedSheetLambda inf)
  let A : ℕ → RetainedFactorFreeLevel K q :=
    fun s => markedLevelPacket t e 1 s inf (markedSheetLambda inf)
  have hdeg : splitCoverDivisorDegree W = 0 := by
    unfold W
    rw [infinityDivisorOfSheets_degree]
    simp only [markedSheetLambda,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact Fintype.sum_equiv (finRotate q) _ _ (fun j => by simp)
  have hZ : retainedPrincipalTarget D 1 Div W 0 = 0 := by
    rw [retainedPrincipalTarget,principalInfinityChain]
    change lamD (markedLevelDivisor hsep t ht e inf) - W = 0
    rw [markedLevelDivisor_lambda D hsep t ht,sub_self]
  have auth : ∀ s < 1, RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree (A s) (Div s)
      (preparedS2Target D (retainedPrincipalTarget D 1 Div W)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.infinityCorrection)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.reductionCorrection) s) :=
    fun s _ => markedLevelPacket_auth D hz hq hsep t ht e 1 s inf (markedSheetLambda inf) Div rfl
  have H := runFactorFreeRetainedCorrection_exact D hz hq hsep.squarefree f hf A 1 Div W
    (infinityDivisorOfSheets_affine _) hdeg (fun _ => 1) (fun n h => by omega) auth
  cases r : runFactorFreeRetainedCorrection d D.zeta f A 1 with
  | none =>
    have Hn := H.1.mp r 0 Nat.zero_lt_one
    apply (Hn ⟨1,?_⟩).elim
    rw [hZ]
    exact congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))
  | some out =>
    obtain ⟨s,a⟩ := out
    have Hs := (H.2 s a r).1
    have h0 : s = 0 := by omega
    subst s
    exact ⟨a,rfl⟩

end Packet

section NativeOneLevel
variable {p n v : ℕ} [Fact (Nat.Prime p)]
variable {M : ExecutableWorking.Modulus p n} [NeZero q]

/-- End-to-end for this genuine one-level family: construct the original
basis and C/B/signed packets, then choose its section, generate its
valuation masks and read both native factor tags. The remaining scalar
root operation is the same explicit port as in the general caller. -/
def runNativeMarkedSingleton (s : ℕ) (ζ : ExecutableWorking.E M)
    (f : Fin v → ExecutableWorking.E M)
    (t : ExecutableWorking.E M) (e : ℕ) (inf : Fin q → ℤ)
    (port : RetainedScalarRootPort (ExecutableWorking.E M) q) :=
  runNativeWorkingFactorAutoMasks s ζ f
    (fun j => markedLevelPacket t e 1 j inf (markedSheetLambda inf)) 1 port

end NativeOneLevel

end PrimeFieldFactorization.RiemannRoch
