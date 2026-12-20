module

public import FactorizationAlgebra.RetainedRootedCorrection

/-! A true one-point Riemann--Roch reduction of the original full branch
sum. Multiplying the section by Y changes its finite fractional ideal to
the literal ambient affine basis; the genuine shifted infinity bounds
are fed to the existing dense prepared meet. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization IsDedekindDomain
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d v : ℕ}

def originalBranchRRGenus (q degF : ℕ) : ℕ :=
  (q-1)*(degF-2)/2

def originalBranchRRReq (degF d a : ℕ) (j : Fin q) : ℤ :=
  (if j.val = 0 then (degF : ℤ) - a else 0) - d

/-- This includes the edge case a > deg F, where sheet zero allows a
larger pole than the other sheets. -/
def originalBranchRRWidth (degF d a : ℕ) : ℕ :=
  d + (a-degF) + 1

def solveOriginalBranchRR [DecidableEq K] (d a : ℕ) (ζ : K) (f : DenseMaskRow K v) :
    Option (Fin q × Fin (originalBranchRRWidth (retainedDenseDegree f) d a) → K) :=
  let degF := retainedDenseDegree f
  solveAffineJointPrepared degF d 0 0 ζ f (denseAffineUnitPackets (q := q))
    (fun _ : Fin 1 => 1) (originalBranchRRReq degF d a) (originalBranchRRWidth degF d a)

/-- Read the actual returned affine numerator h over the literal Y,
which is the original fractional section, not the normalized h. -/
def originalBranchRRPacket (hq : 1 < q) {w : ℕ} (u : Fin q × Fin w → K) :
    AffineSupportFractionPacket K q :=
  ⟨w,1,fun i k => u (i,k),rootedCorrectionRow [] ⟨1,hq⟩⟩

def runOriginalBranchRR [DecidableEq K] (hq : 1 < q) (d a : ℕ) (ζ : K) (f : DenseMaskRow K v) :
    Option (AffineSupportFractionPacket K q) :=
  (solveOriginalBranchRR (q := q) d a ζ f).map (originalBranchRRPacket hq)

def runOriginalBranchGenusRR [DecidableEq K] (hq : 1 < q) (d : ℕ) (ζ : K) (f : DenseMaskRow K v) :
    Option (AffineSupportFractionPacket K q) :=
  runOriginalBranchRR hq d (originalBranchRRGenus q (retainedDenseDegree f)) ζ f

theorem originalBranchRRWidth_exact_bound (degF d a : ℕ) :
    infinityUniformNumeratorCap (q := q) 0 (originalBranchRRReq degF d a) <
      originalBranchRRWidth degF d a := by
  have H : infinityUniformNumeratorCap (q := q) 0 (originalBranchRRReq degF d a) ≤ d+(a-degF) := by
    unfold infinityUniformNumeratorCap
    apply Finset.sup_le
    intro j _
    unfold originalBranchRRReq
    split_ifs <;> omega
  exact H.trans_lt (Nat.lt_succ_self _)

section Geometry
variable [NeZero q] [Fact (Nat.Prime q)] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
local notation "L" => CoverFunctionField F q
local notation "R" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum R
local notation "V" => SplitCoverDivisor F q
local instance : IsDedekindDomain R := integralClosure.isDedekindDomain K[X] (RatFunc K) L

variable (D : SplitKummerInfinityData F q d)
local notation "hq₁" => Nat.Prime.one_lt (Fact.out : Nat.Prime q)
local notation "Y₀" => coverBranchCoordinate (F := F) (q := q)
local notation "e₀" => (Finsupp.single (Sum.inr 0) 1 : V)
local notation "divisor" => coverPrincipalFinsupp D
local notation "lamD" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

/-- The very same original full-branch first-lift sum, in raw coordinates
before applying any Riemann--Roch reduction. -/
noncomputable def originalBranchRRSource (hsep : F.Separable) : V :=
  actualBranchDivisor D.monic hsep - F.natDegree • e₀

/-- The actual, one-point-shift Riemann--Roch predicate of the manuscript
on this raw original divisor. The section is necessarily nonzero since
it is represented as a unit in the function field. -/
def OriginalBranchRRMember (hsep : F.Separable) (a : ℕ) (r : Lˣ) : Prop :=
  ∀ p : CoverPrincipalPlace F q, 0 ≤ (originalBranchRRSource D hsep + a • e₀ + divisor r) p

variable (hz : IsPrimitiveRoot D.zeta q) (hq : (q : K) ≠ 0)

noncomputable def originalBranchRRYUnit : Lˣ :=
  Units.mk0 Y₀ (coverBranchCoordinate_ne_zero D.monic)

omit [NeZero q] [Fact (Nat.Prime q)] in
private theorem rrPrincipal_mul (u v : Lˣ) : divisor (u*v) = divisor u + divisor v :=
  congrArg Multiplicative.toAdd (map_mul (coverPrincipalFinsuppHom D) u v)

omit [NeZero q] [Fact (Nat.Prime q)] in
private theorem rrPrincipal_div (u v : Lˣ) : divisor (u/v) = divisor u - divisor v :=
  congrArg Multiplicative.toAdd (map_div (coverPrincipalFinsuppHom D) u v)

omit [NeZero q] [Fact (Nat.Prime q)] in
private theorem rrPrincipal_one : divisor (1 : Lˣ) = 0 :=
  congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))

omit [Fact (Nat.Prime q)] in
private theorem originalBranchRRSource_Y (hsep : F.Separable) (hs : F.Splits) :
    originalBranchRRSource D hsep =
      (d • baseInfinityPullback D hq hz - F.natDegree • e₀) + divisor (originalBranchRRYUnit D) := by
  have h := actualBranch_augmentation_principal D hq hz hs hsep
  change originalBranchRRSource D hsep -
     (d • baseInfinityPullback D hq hz - F.natDegree • e₀) = divisor (originalBranchRRYUnit D) at h
  rw [← h]
  abel

include hz hq in
omit [Fact (Nat.Prime q)] in
/-- Multiplication by the actual Y is an exact equivalence between the
unboxed RR space and the integral numerator inequalities used by the
dense reducer, including the sign at the single shifted sheet. -/
theorem originalBranchRRY_member_iff (hsep : F.Separable) (hs : F.Splits) (a : ℕ) (h : Lˣ) :
    OriginalBranchRRMember D hsep a (h / originalBranchRRYUnit D) ↔
      (∀ p : P, 0 ≤ coverAffinePrincipalCoeff F q (h : L) p) ∧
        ∀ j, originalBranchRRReq F.natDegree d a j ≤ coverInfinityOrder D j (h : L) := by
  classical
  let W := d • baseInfinityPullback D hq hz - F.natDegree • e₀
  have E : originalBranchRRSource D hsep + a • e₀ + divisor (h / originalBranchRRYUnit D) =
      W + a • e₀ + divisor h := by
    rw [rrPrincipal_div D,originalBranchRRSource_Y D hz hq hsep hs]
    dsimp [W]
    abel
  have hzero (p : P) : (W + a • e₀) (.inl p) = 0 := by
    unfold W
    rw [baseInfinityPullback_eq_all]
    simp
  have hinf (j : Fin q) : (W + a • e₀) (.inr j) = -originalBranchRRReq F.natDegree d a j := by
    unfold W originalBranchRRReq
    rw [baseInfinityPullback_eq_all,add_apply,sub_apply,smul_apply,smul_apply,smul_apply,
      infinityDivisorOfSheets_infinity]
    simp only [Finsupp.single_apply,Sum.inr.injEq,nsmul_eq_mul]
    by_cases hj : j = 0
    · subst j
      simp only [Fin.val_zero,ite_true,mul_one]
      omega
    · have hval : j.val ≠ 0 := fun he => hj (Fin.ext he)
      simp only [hj,hval,ite_false,mul_zero,mul_one,sub_zero,add_zero,zero_sub,neg_neg]
  unfold OriginalBranchRRMember
  rw [E]
  constructor
  · intro H
    constructor
    · intro p
      have hp := H (.inl p)
      rwa [add_apply,hzero,zero_add,coverPrincipalFinsupp_apply,coverPrincipalCoeff] at hp
    · intro j
      have hj := H (.inr j)
      rw [add_apply,hinf,coverPrincipalFinsupp_apply,coverPrincipalCoeff] at hj
      omega
  · rintro ⟨Hf,Hi⟩ (p|j)
    · rw [add_apply,hzero,zero_add,coverPrincipalFinsupp_apply,coverPrincipalCoeff]
      exact Hf p
    · rw [add_apply,hinf,coverPrincipalFinsupp_apply,coverPrincipalCoeff]
      have hj := Hi j
      omega

omit [NeZero q] [Fact (Nat.Prime q)] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem branchRRClearing_zero : affineNegativeDenominator (F := F) (q := q) 0 = 1 := by
  simp [affineNegativeDenominator,affineBaseDenominator]

include D in
omit [NeZero q] [Fact (Nat.Prime q)] in
private theorem branchRRExponent_zero : correctedAffineExponent (F := F) (q := q) 0 = 0 := by
  ext p
  have H := correctedAffineExponent_eq (F := F) (q := q) 0 p
  rw [branchRRClearing_zero,map_one,zero_apply,add_zero] at H
  have J := congrArg (fun z : V => z (.inl p)) (rrPrincipal_one D)
  rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff,zero_apply] at J
  change coverAffinePrincipalCoeff F q (1 : L) p = 0 at J
  rw [J] at H
  simpa only [zero_apply] using (show correctedAffineExponent (F := F) (q := q) 0 p = 0 by exact_mod_cast H)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem originalBranchRRPacket_value (hsep : F.Separable) {w : ℕ}
    (u : Fin q × Fin w → K) :
    correctionRowValue F q (originalBranchRRPacket hq₁ u).rows =
      affineModularFraction D.zeta hz hq hsep.squarefree (0 : P →₀ ℤ) (fun i k => u (i,k)) / Y₀ := by
  let b := denseAffineRawPolynomial (fun i k => u (i,k))
  have Hb : branchCoverMk F q b =
      algebraMap R L (affinePresentationValue D.zeta hz hq hsep.squarefree b) :=
    (affineChartEquiv_value D.zeta hz hq hsep.squarefree (AdjoinRoot.mk (equation F q) b)).symm
  have Hd : denseAffineRawPolynomial (rootedCorrectionRow ([] : List (K × ℕ)) (⟨1,hq₁⟩ : Fin q)) =
      (X : K[X][X]) := by
    rw [rootedCorrectionRow_exact]
    simp [rootedCorrectionPolynomial]
  change branchCoverMk F q b /
    branchCoverMk F q (denseAffineRawPolynomial (rootedCorrectionRow [] (⟨1,hq₁⟩ : Fin q))) = _
  rw [Hb,Hd,affineModularFraction,affineClearingValue,branchRRClearing_zero,map_one,div_one]
  rw [show branchCoverMk F q (X : K[X][X]) = Y₀ from coverChartMap_y F q]

variable [DecidableEq K]

set_option maxHeartbeats 800000 in
omit [Fact (Nat.Prime q)] in
private theorem solveOriginalBranchRR_normalized_exact (f : DenseMaskRow K v)
    (hf : denseCertificatePolynomial f = F) (hsep : F.Separable) (a : ℕ) :
    let run := solveOriginalBranchRR (q := q) d a D.zeta f
    (∀ x, run = some x →
      let h := affineModularFraction D.zeta hz hq hsep.squarefree (0 : P →₀ ℤ) (fun i k => x (i,k))
      h ≠ 0 ∧ (∀ p : P, 0 ≤ coverAffinePrincipalCoeff F q h p) ∧
        ∀ j, originalBranchRRReq F.natDegree d a j ≤ coverInfinityOrder D j h) ∧
    (run = none ↔ ¬ ∃ h : L, h ≠ 0 ∧ (∀ p : P, 0 ≤ coverAffinePrincipalCoeff F q h p) ∧
      ∀ j, originalBranchRRReq F.natDegree d a j ≤ coverInfinityOrder D j h) := by
  let V₀ : P →₀ ℤ := 0
  let c : Fin 1 → K := fun _ => 1
  have hdeg : F.natDegree = retainedDenseDegree f := hf ▸ (retainedDenseDegree_exact f).symm
  have hg : denseAffinePacketSpan (F := F) D.zeta hz hq hsep.squarefree denseAffineUnitPackets =
      correctedAffineIdeal V₀ := by
    rw [denseAffineUnitPackets_span,correctedAffineIdeal,branchRRExponent_zero D]
  have hc : denseCertificatePolynomial c = affineBaseDenominator (correctedAffineExponent V₀) := by
    rw [branchRRExponent_zero D,affineBaseDenominator]
    simp [c,denseCertificatePolynomial]
  have hd : (denseCertificatePolynomial c).natDegree = 0 := by
    rw [hc,branchRRExponent_zero D,affineBaseDenominator]
    simp
  let req := originalBranchRRReq (q := q) (retainedDenseDegree f) d a
  let w := originalBranchRRWidth (retainedDenseDegree f) d a
  have hw : infinityUniformNumeratorCap (affineNegativeDenominator V₀).natDegree req < w := by
    rw [branchRRClearing_zero,natDegree_one]
    exact originalBranchRRWidth_exact_bound _ _ _
  have H := solveAffineJointPrepared_exact D hz hq hsep.squarefree V₀ f hf hdeg
    denseAffineUnitPackets hg c hc 0 hd req w hw
  dsimp only [solveOriginalBranchRR,V₀,req,w,c] at H ⊢
  rw [branchRRClearing_zero,natDegree_one] at H
  simp only [zero_apply] at H
  rw [hdeg]
  exact H

include hz hq in
/-- The actual solver observes exactly the Riemann--Roch space of the
raw branch divisor shifted by a single a∞₀; its own packet is read as
h/Y. None excludes every nonzero section, not just a finite box. -/
theorem runOriginalBranchRR_exact (f : DenseMaskRow K v) (hf : denseCertificatePolynomial f = F)
    (hsep : F.Separable) (hs : F.Splits) (a : ℕ) :
    (∀ x, runOriginalBranchRR hq₁ d a D.zeta f = some x →
      correctionRowValue F q x.rows ≠ 0 ∧
        OriginalBranchRRMember D hsep a (factorFreePacketUnit (F := F) x)) ∧
    (runOriginalBranchRR hq₁ d a D.zeta f = none ↔
      ¬ ∃ r : Lˣ, OriginalBranchRRMember D hsep a r) := by
  let Y := originalBranchRRYUnit D
  let s := solveOriginalBranchRR (q := q) d a D.zeta f
  have H := solveOriginalBranchRR_normalized_exact D hz hq f hf hsep a
  dsimp only at H
  constructor
  · intro x hx
    change s.map (originalBranchRRPacket hq₁) = some x at hx
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨hn,hf',hi⟩ := H.1 u hu
    let h := affineModularFraction D.zeta hz hq hsep.squarefree (0 : P →₀ ℤ) (fun i k => u (i,k))
    have ev := originalBranchRRPacket_value D hz hq hsep u
    have ne : correctionRowValue F q (originalBranchRRPacket hq₁ u).rows ≠ 0 := by
      rw [ev]
      exact div_ne_zero hn (coverBranchCoordinate_ne_zero D.monic)
    have he : factorFreePacketUnit (F := F) (originalBranchRRPacket hq₁ u) = Units.mk0 h hn / Y := by
      apply Units.ext
      rw [factorFreePacketUnit_value _ ne,ev]
      rfl
    refine ⟨ne,?_⟩
    rw [he,originalBranchRRY_member_iff D hz hq hsep hs]
    exact ⟨hf',hi⟩
  · change s.map (originalBranchRRPacket hq₁) = none ↔ _
    rw [Option.map_eq_none_iff,H.2]
    constructor
    · rintro hnone ⟨r,hr⟩
      let h := r * Y
      have he : h / Y = r := mul_div_cancel_right r Y
      have hv := (originalBranchRRY_member_iff D hz hq hsep hs a h).mp (he.symm ▸ hr)
      exact hnone ⟨(h : L),h.ne_zero,hv⟩
    · rintro hnone ⟨h,hh,hf',hi⟩
      exact hnone ⟨Units.mk0 h hh / Y,(originalBranchRRY_member_iff D hz hq hsep hs a _).mpr ⟨hf',hi⟩⟩


omit [DecidableEq K] [Fact (Nat.Prime q)] in
/-- The selected quotient retains the exact sign in λ=1−σ, on any
infinity target W (in particular the actual canonical initial W₀). -/
theorem originalBranchRR_selected_transport (hsep : F.Separable) (r u : Lˣ) (W : V) :
    divisor u = lamD (originalBranchRRSource D hsep) - W ↔
      divisor (u * initialLambdaUnit D r) =
        lamD (originalBranchRRSource D hsep + divisor r) - W := by
  rw [rrPrincipal_mul D,initialLambdaUnit_divisor,map_add]
  have E : lamD (originalBranchRRSource D hsep) + lamD (divisor r) - W =
      (lamD (originalBranchRRSource D hsep) - W) + lamD (divisor r) := by abel
  rw [E]
  constructor
  · intro h
    rw [h]
  · exact add_right_cancel

include hz hq in
omit [DecidableEq K] [Fact (Nat.Prime q)] in
private theorem originalBranchRRSource_degree (hsep : F.Separable) (hs : F.Splits) :
    splitCoverDivisorDegree (originalBranchRRSource D hsep) = 0 := by
  rw [originalBranchRRSource_Y D hz hq hsep hs,map_add,splitCoverDegree_principal,add_zero]
  exact (actualBranch_augmentation_infinity D hq hz).1

include hz hq in
/-- An actual returned RR packet produces the genus-shift reduction,
with its literal retained correction r, effective translate of exactly
the shift degree, and both directions of the original principal test
after the deck correction. -/
theorem runOriginalBranchRR_reduces (f : DenseMaskRow K v) (hf : denseCertificatePolynomial f = F)
    (hsep : F.Separable) (hs : F.Splits) (a : ℕ) {x : AffineSupportFractionPacket K q}
    (hx : runOriginalBranchRR hq₁ d a D.zeta f = some x) :
    ∃ r : Lˣ, (r : L) = correctionRowValue F q x.rows ∧
      let R₀ := originalBranchRRSource D hsep + divisor r
      splitCoverDivisorDegree R₀ = 0 ∧
      (∀ p : CoverPrincipalPlace F q, 0 ≤ (R₀ + a • e₀) p) ∧
      splitCoverDivisorDegree (R₀ + a • e₀) = (a : ℤ) ∧
      (∀ W : V, (∃ g : Lˣ, divisor g = lamD (originalBranchRRSource D hsep) - W) ↔
        ∃ g : Lˣ, divisor g = lamD R₀ - W) := by
  obtain ⟨hn,hm⟩ := (runOriginalBranchRR_exact D hz hq f hf hsep hs a).1 x hx
  let r := factorFreePacketUnit (F := F) x
  let R₀ := originalBranchRRSource D hsep + divisor r
  have hdeg : splitCoverDivisorDegree R₀ = 0 := by
    rw [show R₀ = originalBranchRRSource D hsep + divisor r from rfl,map_add,
      originalBranchRRSource_degree D hz hq hsep hs,splitCoverDegree_principal,add_zero]
  have h₀ : splitCoverDivisorDegree e₀ = 1 := by
    change (Finsupp.single (Sum.inr 0) 1 : V).sum (fun p c => coverPlaceDegree p * c) = 1
    rw [Finsupp.sum_single_index (mul_zero _)]
    rfl
  refine ⟨r,factorFreePacketUnit_value _ hn,hdeg,?_,?_,?_⟩
  · intro p
    have H := hm p
    simpa only [add_assoc,add_comm,add_left_comm] using H
  · rw [map_add,map_nsmul,hdeg,h₀]
    simp
  · intro W
    constructor
    · rintro ⟨g,hg⟩
      exact ⟨g * initialLambdaUnit D r,(originalBranchRR_selected_transport D hsep r g W).mp hg⟩
    · rintro ⟨g,hg⟩
      let s := g / initialLambdaUnit D r
      have H := (originalBranchRR_selected_transport D hsep r s W).mpr
      exact ⟨s,H ((div_mul_cancel g (initialLambdaUnit D r)).symm ▸ hg)⟩

include hz hq in
/-- A simple existence certificate for the wide-shift regime. The
constant normalized numerator proves nonemptiness only; the solver
still provides the actual section. -/
theorem runOriginalBranchRR_some_of_allowance (f : DenseMaskRow K v) (hf : denseCertificatePolynomial f = F)
    (hsep : F.Separable) (hs : F.Splits) (a : ℕ) (ha : F.natDegree ≤ a+d) :
    ∃ x, runOriginalBranchRR hq₁ d a D.zeta f = some x := by
  apply Option.ne_none_iff_exists'.mp
  intro hn
  have H := (runOriginalBranchRR_exact D hz hq f hf hsep hs a).2.mp hn
  apply H
  refine ⟨1 / originalBranchRRYUnit D,(originalBranchRRY_member_iff D hz hq hsep hs a 1).mpr ⟨?_,?_⟩⟩
  · intro p
    have E := congrArg (fun x : V => x (.inl p)) (rrPrincipal_one D)
    rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff,zero_apply] at E
    rw [E]
  · intro j
    have E := congrArg (fun x : V => x (.inr j)) (rrPrincipal_one D)
    rw [coverPrincipalFinsupp_apply,coverPrincipalCoeff,zero_apply] at E
    rw [E]
    unfold originalBranchRRReq
    split_ifs <;> omega

/-- Away from the degree-three boundary the manuscript's arithmetic
allowance is already in the guaranteed-success range of this chart. -/
theorem originalBranchRRGenus_enough {q d : ℕ} (hprime : Nat.Prime q) (hq : 3 ≤ q) (hn : 5 ≤ q*d) :
    q*d ≤ originalBranchRRGenus q (q*d) + d := by
  unfold originalBranchRRGenus
  by_cases H : q = 3
  · subst q
    omega
  · have h4 : q ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hprime)
    have h5 : 5 ≤ q := by omega
    have hm := Nat.mul_le_mul_right (q*d-2) (show 4 ≤ q-1 by omega)
    omega

include hz hq in
theorem runOriginalBranchGenusRR_some (f : DenseMaskRow K v) (hf : denseCertificatePolynomial f = F)
    (hsep : F.Separable) (hs : F.Splits) (hlarge : 5 ≤ F.natDegree) (hq3 : 3 ≤ q) :
    ∃ x, runOriginalBranchGenusRR hq₁ d D.zeta f = some x := by
  unfold runOriginalBranchGenusRR
  apply runOriginalBranchRR_some_of_allowance D hz hq f hf hsep hs
  rw [retainedDenseDegree_exact,hf,D.degree_eq]
  exact originalBranchRRGenus_enough Fact.out hq3 (D.degree_eq ▸ hlarge)

end Geometry
end PrimeFieldFactorization.RiemannRoch
