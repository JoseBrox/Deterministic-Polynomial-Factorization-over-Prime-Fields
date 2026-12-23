module

public import FactorizationAlgebra.RetainedIssuedWindowNorm
public import FactorizationAlgebra.RetainedFirstNormPromise
public import FactorizationAlgebra.RetainedFiniteExtensionNorm
public import Mathlib.Algebra.Algebra.ZMod

/-! The first scheduled output is level two. The level-one
reference dividend is not itself a norm call or a finished bank. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FirstWindowNorm
noncomputable section

open IssuedLevelPair (numerator)
open FixedCoverCoordinates (ratMap coverMap)

section ScalarTransfer
variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem targetPolynomial_map (F : K[X]) (t : K) :
    (C (F.derivative.eval t) * (X-C t)).map (algebraMap K E) =
      C ((F.map (algebraMap K E)).derivative.eval ((algebraMap K E) t)) * (X-C ((algebraMap K E) t)) := by
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,Polynomial.map_X,
    derivative_map,eval_map_apply]

/-- The same derivative-normalized linear target in the larger
field. The dense row is handled by firstMarkN4Target_dense. -/
theorem target_map (F : K[X]) (t : K) :
    ratMap (algebraMap K E) (firstMarkN4Target (F := F) t) =
      firstMarkN4Target (F := F.map (algebraMap K E)) (algebraMap K E t) := by
  simp only [firstMarkN4Target,FixedCoverCoordinates.ratMap_polynomial,targetPolynomial_map]

end ScalarTransfer

section Dividend
variable {K E : Type} [fK : Field K] [tK : Fintype K] [fE : Field E] [tE : Finite E] [aKE : Algebra K E]
variable {F : K[X]} {q d : ℕ} [nz : NeZero q]
local notation "φ" => algebraMap K E
local notation "Q" => q
local notation "F₀" => F.map φ
variable [hI : Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) q))]
variable (D : SplitKummerInfinityData (F.map (algebraMap K E)) q d)
variable (hq : (q : E) ≠ 0) (hs : (F.map (algebraMap K E)).Separable)
local notation "DV" => SplitCoverDivisor F₀ Q
local notation "ψ₀" => (@DivisorFrobenius.action K E fK tK fE tE aKE F Q d nz hI D hq hs.squarefree)
local notation "rl" => (@firstRamificationLift E fE F₀ Q nz hI hs)
set_option maxHeartbeats 300000 in
/-- The two genuine atoms of the first dividend are fixed; no
substitution of later-bank geometry is involved. -/
theorem dividend_fixed (t : K) (ht : (F₀).IsRoot (φ t)) :
    (ψ₀).toEquiv.toFun (rl (φ t) ht) = rl (φ t) ht := by
  let v := markedAffineCenter (F := F₀) (q := Q) hs (φ t) ht
  change (ψ₀ : DV → DV) (Finsupp.single (.inl v) 1 - Finsupp.single (.inr 0) 1) = _
  rw [map_sub]
  congr 1
  · rw [DivisorFrobenius.action_single]
    congr 1
    apply (DivisorFrobenius.placeReadout (K := K) (F := F) D hq hs.squarefree).symm_apply_eq.mpr
    rw [DivisorFrobenius.placeReadout_finite,DivisorFrobenius.marked_pullback D hq hs.squarefree t hs ht]
  · rw [DivisorFrobenius.action_single]
    congr 1

end Dividend

section FirstLocalUnit
variable {E : Type} [Field E] [DecidableEq E] {F : E[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "F₀" => F
local notation "L" => CoverFunctionField F (n+1)
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (t₀ : E) (ht : F.IsRoot t₀)
local notation "hroot" => branchRootProof F₀ Q t₀ ht
local notation "Local" => BranchRing F₀ Q t₀ hroot
local notation "j" => branchFieldMap F₀ Q t₀ hroot
local notation "Gₑ" => firstMarkN4Target (F := F₀) t₀

set_option maxHeartbeats 600000 in
/-- The selected first branch has the literal normalized local unit
from the same norm function, with residue-one norm at that mark. -/
theorem local_unit (S : SplitCoverDivisor F Q) (a : Lˣ)
    (he' : firstRamificationLift (q := Q) hs t₀ ht = coverPrincipalFinsupp D a + (S-coverPrincipalFinsuppDeck D S))
    (hn : Algebra.norm (RatFunc E) (a : L) = Gₑ) (ho : Odd Q) :
    let w := firstMarkBranchWeight t₀ t₀
    let N := branchNormUnitPart F₀ Gₑ w
    ∃ (u : Localˣ), (a : L) = j (u : Local) * (j (branchY F₀ Q t₀ hroot))^w ∧
      Algebra.norm (RatFunc E) (j (u : Local)) = N ∧
      N.denom.eval t₀ ≠ 0 ∧ N.num.eval t₀ / N.denom.eval t₀ = 1 := by
  obtain ⟨u,hu,_,_⟩ := firstMarkBranchResidue_from_N0 D hs t₀ ht S a he' hn ho t₀ ht
  let w := firstMarkBranchWeight t₀ t₀
  let N := branchNormUnitPart F₀ Gₑ w
  have hy : j (branchY F₀ Q t₀ hroot) = coverBranchCoordinate (F := F₀) (q := Q) := by
    rw [coverMarkFieldMap_on_chart,coverChartMap_y]
    rfl
  have hy0 := coverBranchCoordinate_ne_zero (q := Q) D.monic
  change (a : L) / (coverBranchCoordinate (F := F₀) (q := Q)) ^ w = j (u : Local) at hu
  have ha : (a : L) = j (u : Local) * (j (branchY F₀ Q t₀ hroot))^w := by
    rw [hy]
    exact (div_eq_iff (zpow_ne_zero _ hy0)).mp hu
  have hnY : Algebra.norm (RatFunc E) (coverBranchCoordinate (F := F₀) (q := Q)) =
      coverRadicand F₀ := by
    rw [show Algebra.norm (RatFunc E) (coverBranchCoordinate (F := F₀) (q := Q)) =
      (-1)^Q * -(coverRadicand F₀) from norm_root_X_pow_sub_C (Nat.succ_ne_zero n),
      ho.neg_one_pow,neg_mul_neg,one_mul]
  have hN : Algebra.norm (RatFunc E) (j (u : Local)) = N := by
    rw [← hu,div_eq_mul_inv,map_mul,Algebra.norm_inv,Algebra.norm_zpow,hn,hnY]
    rw [show N = Gₑ / (coverRadicand F₀)^w from rfl,div_eq_mul_inv]
  obtain ⟨hden,hres⟩ := firstMarkBranchUnitPart_exact hs t₀ ht t₀
  have hres' : N.num.eval t₀ / N.denom.eval t₀ = 1 := by
    change N.num.eval t₀ / N.denom.eval t₀ = firstMarkBranchResidue F₀ t₀ t₀ at hres
    rw [hres,firstMarkBranchResidue,ite_eq_left rfl]
  exact ⟨u,ha,hN,hden,hres'⟩

end FirstLocalUnit

variable {p : ℕ} [Fact p.Prime] {K E : Type} [Field K] [Fintype K] [Field E] [Finite E]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) E] [Algebra K E] [IsScalarTower (ZMod p) K E]
variable (P : (ZMod p)[X]) {F : K[X]} (hBase : P.map (algebraMap (ZMod p) K) = F)
variable {n d : ℕ} [Fact (Nat.Prime (n+1))]
local notation "φ" => algebraMap K E
local notation "Q" => (n+1)
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ Q
local notation "Lk" => CoverFunctionField F Q
local notation "DV" => SplitCoverDivisor F₀ Q

variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable (D : SplitKummerInfinityData (F.map (algebraMap K E)) (n+1) d)
variable (hq : ((n+1 : ℕ) : E) ≠ 0) (hs : (F.map (algebraMap K E)).Separable)
local notation "σ" => coverKummerGenerator F₀ Q (SplitKummerInfinityData.zeta D) (SplitKummerInfinityData.zeta_pow_eq_one D)

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))] [DecidableEq E]
variable (hp : IsUnit (p : ZMod (n+1))) (hsp : P.Splits)
variable (z : K) (hz : algebraMap K E z = D.zeta)
variable (t : K) (ht : (F.map (algebraMap K E)).IsRoot (algebraMap K E t))
local notation "t₀" => φ t
local notation "hroot" => branchRootProof F₀ Q t₀ ht
local notation "Local" => BranchRing F₀ Q t₀ hroot
local notation "j" => branchFieldMap F₀ Q t₀ hroot
local notation "U" => firstRamificationLift (q := Q) hs t₀ ht
local notation "λ₀" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "Gₖ" => firstMarkN4Target (F := F) t
local notation "Gₑ" => firstMarkN4Target (F := F₀) t₀

include hBase hq hp hsp z hz in
/-- The original auxiliary norm word, at the literal first target,
is admitted at level two and descends at precisely the prescribed
window. No previously finished first or later bank is used. -/
theorem norm_at_first_window (hd : 0 < d) (ho : Odd Q)
    (hsize : Module.finrank (ZMod p) K = LevelPairWindow.windowDegree p Q 2)
    (a : Lˣ) (hn : Algebra.norm (RatFunc E) (a : L) = Gₑ) :
    ∃ (x : numerator D 2) (v : Lˣ) (aK : Lkˣ),
      U = λ₀ x.val.1 + coverPrincipalFinsupp D a ∧
      coverMap (E := E) F Q (aK : Lk) = (a : L) * (v : L) / σ (v : L) ∧
      Algebra.norm (RatFunc K) (aK : Lk) = Gₖ := by
  let i : (F₀).roots.toFinset := ⟨t₀,Multiset.mem_toFinset.mpr ((mem_roots D.monic.ne_zero).mpr ht)⟩
  have hRef : firstMarkReferenceDividend D hs i = U := rfl
  have hLive := MountedIndividualLive.reference_initial D hs i
  rw [hRef] at hLive
  obtain ⟨b,hb,hOrbit⟩ := firstNorm_targetOrbit D hs hq i
  rw [hRef] at hOrbit
  obtain ⟨x,hx,hEdge,_⟩ := IssuedLevelPair.admit_norm D hs 2 (by decide) t₀ ht U hLive Gₑ a b hn hb hOrbit
  have he : U = λ₀ x.val.1 + coverPrincipalFinsupp D a := by rw [hx]; exact hEdge
  have he' : U = coverPrincipalFinsupp D a + (x.val.1-coverPrincipalFinsuppDeck D x.val.1) :=
    he.trans (add_comm _ _)
  let w := firstMarkBranchWeight t₀ t₀
  let N := branchNormUnitPart F₀ Gₑ w
  obtain ⟨u,ha,hN,hden,hres'⟩ := local_unit D hs t₀ ht x.val.1 a he' hn ho
  obtain ⟨_,v,aK,_,hv,hNk⟩ := IssuedWindowNorm.norm_at_window P hBase D hq hs hp hsp z hz t ht
    hd 1 hsize x U (dividend_fixed D hq hs t ht) a he w u ha Gₖ
    (hn.trans (target_map F t).symm) N hN hden hres'
  exact ⟨x,v,aK,he,hv,hNk⟩


section AuxExists
variable {p' : ℕ} [Fact p'.Prime] {K' : Type} [Field K'] [Fintype K'] [Algebra (ZMod p') K']
variable (P' : (ZMod p')[X]) {T : K'[X]} (hT : P'.map (algebraMap (ZMod p') K') = T)
variable {m e : ℕ} [Fact (Nat.Prime (m+1))]
local notation "r" => (m+1)

include hT in
/-- Produce the auxiliary norm by the existing proof-only finite
coefficient extension theorem, then descend at the first scheduled
window. No algorithm to find the auxiliary extension is asserted. -/
theorem exists_at_first_window (hsp' : P'.Splits) (hm : T.Monic) (hsep' : T.Separable)
    (hdeg : T.natDegree = r * e) (he : 0 < e) (ho' : Odd r)
    (ζ : K') (hζ : IsPrimitiveRoot ζ r) (s : K') (hr : T.IsRoot s)
    (hsize' : Module.finrank (ZMod p') K' = LevelPairWindow.windowDegree p' r 2) :
    ∃ a : (CoverFunctionField T r)ˣ,
      Algebra.norm (RatFunc K') (a : CoverFunctionField T r) = firstMarkN4Target (F := T) s := by
  classical
  have hp' : Nat.Prime r := Fact.out
  have hq' : ((r : ℕ) : K') ≠ 0 := hζ.neZero'.out
  let A := C (T.derivative.eval s) * (X-C s)
  have hder := stripRootDerivative T hsep' s hr
  let _ : Fact (Irreducible (coverKummerPolynomial T r)) :=
    ⟨cover_kummer_irreducible T hp' s hr hder⟩
  obtain ⟨E',hfin,hI,cols,den,_,_,_,hn⟩ := FiniteExtensionNorm.exists_actual_norm
    T A (1:K'[X]) hp' s hr hder one_ne_zero
  let _ : FiniteDimensional K' E' := hfin
  let _ : Finite E' := Module.finite_of_finite (R := K')
  let _ : Algebra (ZMod p') E' := ZMod.algebraOfModule p' E'
  let _ : IsScalarTower (ZMod p') K' E' := ZMod.instIsScalarTower p' K' E'
  let f := algebraMap K' E'
  let Te := T.map f
  let _ : Fact (Irreducible (coverKummerPolynomial Te r)) := ⟨hI⟩
  let _ : FiniteDimensional (RatFunc E') (CoverFunctionField Te r) := (AdjoinRoot.powerBasis hI.ne_zero).finite
  have hζE := hζ.map_of_injective f.injective
  let _ : IsGalois (RatFunc E') (CoverFunctionField Te r) :=
    (coverKummer_galois_degree Te hp'.ne_zero hI (f ζ) hζE).1
  have hqE : ((r : ℕ) : E') ≠ 0 := hζE.neZero'.out
  have hdegE : Te.natDegree = r*e := by rw [show Te = T.map f from rfl,natDegree_map_eq_of_injective f.injective,hdeg]
  let DE := normalizedKummerInfinityData Te r e (hm.map f) hdegE hqE (f ζ) hζE
  let aE := FiniteExtensionNorm.quotient Te cols den
  have htE : Te.IsRoot (f s) := by change (T.map f).eval (f s) = 0; rw [eval_map_apply,hr,map_zero]
  have hsE : Te.Separable := hsep'.map
  have hne : firstMarkN4Target (F := Te) (f s) ≠ 0 := by
    exact RatFunc.algebraMap_ne_zero (mul_ne_zero
      (C_ne_zero.mpr (stripRootDerivative Te hsE (f s) htE)) (X_sub_C_ne_zero _))
  have hnE : Algebra.norm (RatFunc E') aE = firstMarkN4Target (F := Te) (f s) := by
    change Algebra.norm (RatFunc E') aE =
      algebraMap E'[X] (RatFunc E') (C (Te.derivative.eval (f s)) * (X-C (f s)))
    rw [show Algebra.norm (RatFunc E') aE = _ from hn,Polynomial.map_one,map_one,div_one]
    change algebraMap E'[X] (RatFunc E') ((C (T.derivative.eval s) * (X-C s)).map f) = _
    exact congrArg (algebraMap E'[X] (RatFunc E')) (targetPolynomial_map T s)
  have hanz : aE ≠ 0 := Algebra.norm_ne_zero_iff.mp (by rw [hnE]; exact hne)
  let a := Units.mk0 aE hanz
  obtain ⟨_,_,aK,_,_,hNK⟩ := norm_at_first_window P' hT DE hqE hsE
    (TwistedLevelPair.tame_unit hq') hsp' ζ rfl s htE he ho' hsize' a hnE
  exact ⟨aK,hNK⟩

variable [Fact (Irreducible (coverKummerPolynomial T (m+1)))]
variable [FiniteDimensional (RatFunc K') (CoverFunctionField T (m+1))]
variable [IsGalois (RatFunc K') (CoverFunctionField T (m+1))] [DecidableEq K']

include hT in
/-- The first public norm promise now follows for the same checked
scheduled field and the same original mark on its supplied chart. -/
theorem promise_at_first_window (DK : SplitKummerInfinityData T r e)
    (hsp' : P'.Splits) (hsep' : T.Separable) (he : 0 < e) (ho' : Odd r)
    (i : T.roots.toFinset)
    (hsize' : Module.finrank (ZMod p') K' = LevelPairWindow.windowDegree p' r 2) :
    FirstMarkNormPromise DK hsep' i :=
  (firstMarkNormPromise_iff_norm DK hsep' i).mpr
    (exists_at_first_window P' hT hsp' DK.monic hsep' DK.degree_eq he ho' DK.zeta
      (splitInfinity_primitive DK) i.val (firstMarkReferenceRoot DK i) hsize')

end AuxExists

end
end PrimeFieldFactorization.RiemannRoch.FirstWindowNorm
