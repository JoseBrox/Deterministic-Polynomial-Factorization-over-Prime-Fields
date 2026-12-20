module

public import FactorizationAlgebra.RetainedRootedCorrection

/-! A genuinely nonconstant correction on one actual odd retained link.
For a split cubic, the middle infinity vector is the augmentation
representative, so the original branch sum is the exact Y-translate. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization IsDedekindDomain
open FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]}

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Literal cyclotomic terminal sheets in the cubic case. -/
def cubicAugmentedTerminalSheets : Fin 3 → ℤ := ![-1,0,1]

/-- One step down in the actual cyclotomic infinity chain. -/
def cubicAugmentedMiddleSheets : Fin 3 → ℤ := ![-2,1,1]

def cubicAugmentedNeutral (K : Type) : RootedCorrectionData K 3 := ⟨[],[],0,0⟩
def cubicAugmentedReduction (K : Type) : RootedCorrectionData K 3 := ⟨[],[],1,0⟩

/-- Executable input at the genuine middle index of the cubic chain.
Finite support there is empty, with the original identity lattice.
The nonconstant B leaf is the original Y rather than an RR certificate. -/
def cubicAugmentedLevel (K : Type) [Field K] : RetainedFactorFreeLevel K 3 :=
  rootedMergedMarkLevel [] 1 3 1 cubicAugmentedTerminalSheets cubicAugmentedTerminalSheets
    (cubicAugmentedNeutral K) (cubicAugmentedReduction K)

theorem cubicAugmentedTerminalSheets_exact :
    terminalSheetVector 3 3 = cubicAugmentedTerminalSheets := by
  rw [terminalSheetVector,(show Nat.Prime 3 by decide).factorization_self]
  funext j
  fin_cases j <;> decide

theorem cubicAugmentedMiddleSheets_exact :
    markedSheetLambda cubicAugmentedTerminalSheets = cubicAugmentedMiddleSheets := by
  funext j
  fin_cases j <;> decide

section Geometry
variable [Fact (Irreducible (coverKummerPolynomial F 3))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F 3)]
variable [IsGalois (RatFunc K) (CoverFunctionField F 3)]
local notation "L" => CoverFunctionField F 3
local notation "R" => CoverAffineIntegral F 3
local notation "P" => HeightOneSpectrum R
local notation "V" => SplitCoverDivisor F 3
local instance : IsDedekindDomain R := integralClosure.isDedekindDomain K[X] (RatFunc K) L

variable (D : SplitKummerInfinityData F 3 1)
local notation "Y₀" => coverBranchCoordinate (F := F) (q := 3)
local notation "lamD" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D
local notation "e₀" => (Finsupp.single (Sum.inr 0) 1 : V)
local notation "Wterm" => terminalInfinityDivisor (F := F) (q := 3) 3
local notation "Bunit" => factorFreePacketUnit (F := F) (RootedCorrectionData.packet (cubicAugmentedReduction K))
local notation "Cunit" => factorFreePacketUnit (F := F) (RootedCorrectionData.packet (cubicAugmentedNeutral K))

/-- The downstairs full branch sum over the actual original ramification
points, followed by subtraction of the original infinity reference. -/
noncomputable def cubicAugmentedLowerDivisor (hsep : F.Separable) : V :=
  actualBranchDivisor D.monic hsep - 3 • e₀

/-- Only indices zero and one are part of this link. Later indices are
not asserted to be produced by the original lifting algorithm. -/
noncomputable def cubicAugmentedLinkDivisors (hsep : F.Separable) : ℕ → V
  | 0 => cubicAugmentedLowerDivisor D hsep
  | _+1 => Wterm

open scoped Classical in
omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The lower divisor is the literal sum at the public lift origin. -/
theorem cubicAugmentedLowerDivisor_lifts (hsep : F.Separable) (hs : F.Splits) :
    cubicAugmentedLowerDivisor D hsep =
      ∑ t : F.roots.toFinset, firstRamificationLift (q := 3) hsep t.val
        ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)) := by
  classical
  have E : F.natDegree = 3 := by simpa using D.degree_eq
  rw [cubicAugmentedLowerDivisor,actualBranchDivisor]
  simp only [firstRamificationLift,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots,E]

omit [FiniteDimensional (RatFunc K) L] in
/-- At the original lift origin the initial principal target is zero,
using the actual cyclotomic chain, not a supplied initialization. -/
theorem cubicAugmentedInitialTarget_zero (hsep : F.Separable) (hs : F.Splits) :
    retainedPrincipalTarget D 3 (cubicAugmentedLinkDivisors D hsep) Wterm 0 = 0 := by
  classical
  have E : F.natDegree = 3 := by simpa using D.degree_eq
  have hchain : principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom 3 Wterm 0 =
      retainedInfinityAt D 3 0 := by
    unfold retainedInfinityAt
    rw [(show Nat.Prime 3 by decide).factorization_self]
  rw [retainedPrincipalTarget,hchain]
  change lamD (cubicAugmentedLowerDivisor D hsep) - retainedInfinityAt D 3 0 = 0
  rw [cubicAugmentedLowerDivisor_lifts D hsep hs,map_sum]
  simp only [firstRamificationLift_lambda,Finset.sum_const,Finset.card_univ,Fintype.card_coe]
  rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots,E]
  have H := terminalInfinityChain_normalized D 3 0 (Nat.zero_le _)
  rw [Function.iterate_zero_apply] at H
  change retainedInfinityAt D 3 0 = _ at H
  rw [H,sub_self]

omit [Fact (Irreducible (coverKummerPolynomial F 3))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem cubicAugmentedTerminalDivisor_exact :
    Wterm = (infinityDivisorOfSheets cubicAugmentedTerminalSheets : V) := by
  simp only [terminalInfinityDivisor,cubicAugmentedTerminalSheets_exact,infinityDivisorOfSheets]

omit [FiniteDimensional (RatFunc K) L] in
theorem cubicAugmentedMiddleDivisor_exact :
    retainedInfinityAt D 3 1 = infinityDivisorOfSheets cubicAugmentedMiddleSheets := by
  have E : 1 + (3-1)*Nat.factorization 3 3 = 3 := by
    rw [(show Nat.Prime 3 by decide).factorization_self]
  unfold retainedInfinityAt
  rw [E,cubicAugmentedTerminalDivisor_exact]
  apply Finsupp.ext
  intro z
  cases z with
  | inl p =>
    rw [infinityDivisorOfSheets_affine,principalInfinityChain]
    change (lamD (infinityDivisorOfSheets cubicAugmentedTerminalSheets)) (.inl p) = 0
    rw [principalLambda,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,sub_apply]
    change infinityDivisorOfSheets cubicAugmentedTerminalSheets (.inl p) -
      (coverPrincipalFinsuppDeck D) (infinityDivisorOfSheets cubicAugmentedTerminalSheets) (.inl p) = 0
    rw [coverPrincipalFinsuppDeck_apply]
    change infinityDivisorOfSheets cubicAugmentedTerminalSheets (.inl p) -
      infinityDivisorOfSheets cubicAugmentedTerminalSheets (.inl _) = 0
    rw [infinityDivisorOfSheets_affine,infinityDivisorOfSheets_affine,sub_zero]
  | inr j =>
    rw [infinityDivisorOfSheets_infinity,markedSheetChain_value D]
    change markedSheetLambda cubicAugmentedTerminalSheets j = _
    rw [cubicAugmentedMiddleSheets_exact]

include D in
omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem cubicAugmentedReduction_value :
    (Bunit : L) = Y₀ := by
  rw [factorFreePacketUnit_value _ (rootedCorrectionPacket_ne_zero D.monic _),
    rootedCorrectionPacket_value]
  simp [cubicAugmentedReduction,rootedCorrectionPolynomial,coverPolynomial]

include D in
omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem cubicAugmentedNeutral_unit : Cunit = 1 := by
  apply Units.ext
  rw [factorFreePacketUnit_value _ (rootedCorrectionPacket_ne_zero D.monic _),
    rootedCorrectionPacket_value]
  simp [cubicAugmentedNeutral,rootedCorrectionPolynomial,coverPolynomial]

variable (hz : IsPrimitiveRoot D.zeta 3) (hq : (3 : K) ≠ 0)

private theorem cubicAugmentedMiddle_pullback :
    retainedInfinityAt D 3 1 = baseInfinityPullback D hq hz - 3 • e₀ := by
  classical
  rw [cubicAugmentedMiddleDivisor_exact D,baseInfinityPullback_eq_all]
  apply Finsupp.ext
  intro z
  cases z with
  | inl p => simp [sub_apply]
  | inr j =>
    rw [sub_apply,smul_apply,infinityDivisorOfSheets_infinity,infinityDivisorOfSheets_infinity]
    fin_cases j <;> simp [cubicAugmentedMiddleSheets]

include hz hq in
/-- The genuine augmented normalization link: B is produced as Y,
and the lower original branch sum is the exact B-adjusted representative
of the upper lambda image. This is the actual W₁ of the cubic chain. -/
theorem cubicAugmentedLink_exact (hsep : F.Separable) (hs : F.Splits) :
    cubicAugmentedLinkDivisors D hsep 0 = lamD (cubicAugmentedLinkDivisors D hsep 1) + divisor Bunit ∧
      retainedInfinityAt D 3 1 + divisor Bunit = cubicAugmentedLowerDivisor D hsep := by
  have E : F.natDegree = 3 := by simpa using D.degree_eq
  have H := actualBranch_augmentation_principal D hq hz hs hsep
  dsimp only at H
  rw [E] at H
  have hu : Bunit = Units.mk0 Y₀ (coverBranchCoordinate_ne_zero D.monic) := by
    exact Units.ext (cubicAugmentedReduction_value D)
  rw [← hu] at H
  have HE : cubicAugmentedLowerDivisor D hsep - retainedInfinityAt D 3 1 = divisor Bunit := by
    rw [cubicAugmentedMiddle_pullback D hz hq]
    simpa only [one_smul,cubicAugmentedLowerDivisor] using H
  have HE' : retainedInfinityAt D 3 1 + divisor Bunit = cubicAugmentedLowerDivisor D hsep := by
    rw [← HE]
    abel
  refine ⟨?_,HE'⟩
  change cubicAugmentedLowerDivisor D hsep = lamD Wterm + divisor Bunit
  have Echain : retainedInfinityAt D 3 1 = lamD Wterm := by
    unfold retainedInfinityAt principalInfinityChain
    rw [(show Nat.Prime 3 by decide).factorization_self]
    rfl
  rw [← Echain]
  exact HE'.symm

variable [DecidableEq K]

local notation "A" => cubicAugmentedLevel K
local notation "Div" => cubicAugmentedLinkDivisors D
local notation "Z" => retainedPrincipalTarget D 3
local notation "T" => preparedS2Target D

omit [FiniteDimensional (RatFunc K) L] [DecidableEq K] in
private theorem cubicAugmentedTarget_zero (hsep : F.Separable) :
    Z (Div hsep) Wterm 1 = 0 := by
  change lamD Wterm - lamD Wterm = 0
  exact sub_self _

/-- The original canonical middle S2 target has the executed C and B
packets, and the divisor subtracted on the B side is exactly produced by
the actual augmentation, not a supplied principal correction. -/
theorem cubicAugmentedLevel_auth (hsep : F.Separable) :
    RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree A (Div hsep 1)
      (T (Z (Div hsep) Wterm) (fun _ => Cunit) (fun _ => Bunit) 1) := by
  let l : List (K × ℕ) := []
  have hr : ∀ a ∈ l, F.IsRoot a.1 := by simp [l]
  have hnd : (l.map Prod.fst).Nodup := by simp [l]
  have he : mergedMarkExponent (q := 3) hsep l hr = 0 := by
    ext p
    exact mergedMarkExponent_off hsep l hr p (by
      intro a
      exfalso
      have hh := List.mem_toFinset.mp a.property
      simp [l] at hh)
  have hD : Div hsep 1 = mergedMarkDivisor hsep l hr cubicAugmentedTerminalSheets := by
    rw [show Div hsep 1 = Wterm from rfl,cubicAugmentedTerminalDivisor_exact]
    simp [mergedMarkDivisor,he]
  rw [cubicAugmentedTerminalDivisor_exact]
  exact rootedMergedMarkLevel_auth D hz hq hsep l hr hnd 3 1 cubicAugmentedTerminalSheets
    cubicAugmentedTerminalSheets (fun _ => cubicAugmentedNeutral K)
    (fun _ => cubicAugmentedReduction K) (Div hsep) hD

/-- The literal named chosen-level solver succeeds on this genuine odd
augmentation link. It returns its own numerator over its computed
carrier; its divisor is that of 1/Y. Neither B nor the existence witness
is substituted for the solver's returned numerator. -/
theorem solveCubicAugmentedLevel_exact {v : ℕ} (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (hsep : F.Separable) :
    let run := solveRetainedFactorFree 1 D.zeta (A).affine f (A).req
    (∃ x, run = some x) ∧ (∀ x, run = some x → ∃ g : Lˣ,
      (g : L) =
        algebraMap R L (affinePresentationValue D.zeta hz hq hsep.squarefree
          (denseAffineRawPolynomial (fun i j => x (i,j)))) /
          algebraMap K[X] L ((A).affine.carrier f).poly ∧
      divisor g = divisor (Bunit⁻¹)) := by
  dsimp only
  let U := T (Z (Div hsep) Wterm) (fun _ => Cunit) (fun _ => Bunit) 1
  have hU : U = divisor (Bunit⁻¹) := by
    have H := congrArg Multiplicative.toAdd (map_inv (coverPrincipalFinsuppHom D) Bunit)
    change divisor (Bunit⁻¹) = -divisor Bunit at H
    rw [H]
    unfold U preparedS2Target
    rw [cubicAugmentedTarget_zero D hsep,cubicAugmentedNeutral_unit D]
    have Ho := congrArg Multiplicative.toAdd (map_one (coverPrincipalFinsuppHom D))
    change divisor 1 = 0 at Ho
    rw [Ho,zero_sub,sub_zero]
  have hdeg : splitCoverDivisorDegree U = 0 := by
    rw [hU,splitCoverDegree_principal D]
  have Auth := cubicAugmentedLevel_auth D hz hq hsep
  obtain ⟨e,b,hM,he⟩ := Auth.eBasis
  have hc := factorFreePacketUnit_value (F := F) _ Auth.nonzeroC
  have hb := factorFreePacketUnit_value (F := F) _ Auth.nonzeroB
  have H := solveRetainedFactorFree_exact D hz hq hsep.squarefree (A).affine f hf e b hM
    3 1 (Div hsep) Wterm (terminalInfinityDivisor_affine_zero 3) he
    (fun _ => Cunit) (fun _ => Bunit) hc hb hdeg
  have hreq := Auth.infinity
  dsimp only at H
  rw [← hreq] at H
  constructor
  · have hn : solveRetainedFactorFree 1 D.zeta (A).affine f (A).req ≠ none := by
      intro hx
      exact (H.1.mp hx) ⟨Bunit⁻¹,hU.symm⟩
    exact Option.ne_none_iff_exists'.mp hn
  · intro x hx
    obtain ⟨u,hu,hd⟩ := H.2 x hx
    exact ⟨u,hu,hd.trans hU⟩

end Geometry
end PrimeFieldFactorization.RiemannRoch
