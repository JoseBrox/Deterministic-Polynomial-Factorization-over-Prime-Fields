module

public import FactorizationAlgebra.RetainedIssuedLevelPair
public import FactorizationAlgebra.RetainedDivisorFrobeniusDeck
public import FactorizationAlgebra.RetainedMarkedNormOrbit
public import FactorizationAlgebra.RetainedFixedCoverCoordinates

/-! Conditional descent of the original issued norm witness from
the equality of its actual scheduled level class. This does not
prove the supplied class fixedness. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedFixedNorm
noncomputable section

open IssuedLevelPair (numerator levelRelations)
open FixedPairPrincipal (infinityLattice)

variable {K E : Type} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
variable {F : K[X]} {n d : ℕ}
local notation "φ" => algebraMap K E
local notation "Q" => (n+1)
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ Q
local notation "Lk" => CoverFunctionField F Q
local notation "DV" => SplitCoverDivisor F₀ Q
local notation "EndD" => AddMonoid.End DV
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable (D : SplitKummerInfinityData (F.map (algebraMap K E)) (n+1) d)
variable (hq : ((n+1 : ℕ) : E) ≠ 0) (hsep : (F.map (algebraMap K E)).Separable)
variable (z₀ : K) (hz₀ : algebraMap K E z₀ = D.zeta)
local notation "frob" => AddEquiv.toAddMonoidHom (DivisorFrobenius.action D hq hsep.squarefree)
local notation "fr" => FiniteField.frobeniusAlgHom K E
local notation "frobField" => CoefficientFrobenius.scheduled E F Q
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divD" => coverPrincipalFinsupp D
local notation "Λ" => infinityLattice F₀ Q

private theorem pow_apply_end {A : Type*} [AddCommGroup A] (a : AddMonoid.End A)
    (k : ℕ) (x : A) : (a^k) x = (a : A → A)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Function.iterate_succ_apply']
    exact congrArg a ih

omit [Finite E] [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
  [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] in
include D z₀ hz₀ in
theorem cardinal_mod_one : Fintype.card K ≡ 1 [MOD Q] := by
  have H := splitInfinity_primitive D
  rw [← hz₀] at H
  have hp := H.of_map_of_injective (algebraMap K E).injective
  rw [hp.eq_orderOf]
  apply (hp.isOfFinOrder (Nat.succ_ne_zero n)).pow_eq_pow_iff_modEq.mp
  rw [pow_one]
  exact FiniteField.pow_card z₀

include z₀ hz₀ in
theorem scheduled_deck_commutes (x : DV) : frob (deck x) = deck (frob x) := by
  let a : EndD := (coverPrincipalFinsuppDeck D).toAddMonoidHom
  have hqA : a^Q = 1 := by
    apply AddMonoidHom.ext
    intro x
    change (a^Q) x = x
    rw [pow_apply_end]
    exact postNormDeck_period D x
  have hm : a^(Fintype.card K) = a := by
    calc
      a^(Fintype.card K) = a^(Fintype.card K % Q) := pow_eq_pow_mod _ hqA
      _ = a^(1 % Q) := congrArg (fun k : ℕ => a^k) (cardinal_mod_one D z₀ hz₀)
      _ = a := by rw [← pow_eq_pow_mod 1 hqA,pow_one]
  change frob (deck x) = a (frob x)
  rw [← hm,pow_apply_end]
  exact DivisorFrobenius.action_deck_twist D hq hsep.squarefree x

omit [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] in
include z₀ hz₀ in
/-- With the same primitive root in K, all infinity labels are fixed.
The scheduled action consequently fixes the actual infinity lattice,
not arbitrary finite places. -/
theorem scheduled_lattice_fixed (W : DV) (hW : W ∈ Λ) : frob W = W := by
  let s := InfinityPlaceFrobenius.sheetPermutation (K := K) D
  have hζ : fr D.zeta = D.zeta := by rw [← hz₀]; exact (fr).commutes z₀
  have hs (i : Fin Q) : s i = i := by
    apply D.sheets_distinct
    have H := (InfinityPlaceFrobenius.alpha_forward D i).symm
    change D.alpha (s i) = fr (D.alpha i) at H
    rw [H,D.sheet_eq,map_pow,map_inv₀,hζ]
  apply Finsupp.ext
  intro v
  change DivisorFrobenius.action D hq hsep.squarefree W v = W v
  rw [DivisorFrobenius.action_apply]
  cases v with
  | inl v => rw [DivisorFrobenius.placeReadout_finite,hW.1,hW.1]
  | inr i =>
    rw [DivisorFrobenius.placeReadout_infinity]
    have hi : s.symm i = i := s.symm_apply_eq.mpr (hs i).symm
    exact congrArg (fun k => W (.inr k)) hi

/-- The actual scheduled Frobenius image of this admitted pair.
Its second coordinate is kept literally, using the checked equality
with its true scheduled image. -/
def scheduledNumerator (ell : ℕ) (x : numerator D ell) : numerator D ell := by
  have hComm : Function.Commute (frob : DV → DV) lam := by
    intro v
    change frob (v-deck v) = frob v - deck (frob v)
    rw [map_sub,scheduled_deck_commutes D hq hsep z₀ hz₀]
  refine ⟨(frob x.val.1,x.val.2),?_⟩
  obtain ⟨hdeg,hW,c,hc⟩ := x.property
  refine ⟨?_,hW,Units.map (frobField).toMonoidHom c,?_⟩
  · change splitCoverDivisorDegree (DivisorFrobenius.action D hq hsep.squarefree x.val.1) = 0
    rwa [DivisorFrobenius.degree_action]
  · change divD (Units.map (frobField).toMonoidHom c) = lam^[ell] (frob x.val.1) - x.val.2
    rw [DivisorFrobenius.principal_action]
    change frob (divD c) = _
    rw [hc,map_sub,(hComm.iterate_right ell).eq,scheduled_lattice_fixed D hq hsep z₀ hz₀ x.val.2 hW]

theorem scheduledNumerator_val (ell : ℕ) (x : numerator D ell) :
    (scheduledNumerator D hq hsep z₀ hz₀ ell x).val = (frob x.val.1,frob x.val.2) := by
  change (frob x.val.1,x.val.2) = _
  rw [scheduled_lattice_fixed D hq hsep z₀ hz₀ x.val.2 x.property.2.1]

/-- Equality in the existing quotient supplies the literal signed
principal difference of the original admitted first coordinate. -/
theorem principal_difference (ell : ℕ) (x : numerator D ell)
    (hfix : QuotientAddGroup.mk' (levelRelations D ell) (scheduledNumerator D hq hsep z₀ hz₀ ell x) =
      QuotientAddGroup.mk' (levelRelations D ell) x) :
    ∃ c : Lˣ, divD c = frob x.val.1 - x.val.1 := by
  obtain ⟨c,hc⟩ := (IssuedLevelPair.level_same_second_principal D ell
    (scheduledNumerator D hq hsep z₀ hz₀ ell x) x rfl).mp hfix
  exact ⟨c,hc.symm⟩

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable (t : K) (ht : (F.map (algebraMap K E)).IsRoot (algebraMap K E t))
local notation "t₀" => φ t
local notation "hp" => branchRootProof F₀ Q t₀ ht
local notation "Local" => BranchRing F₀ Q t₀ hp
local notation "j" => branchFieldMap F₀ Q t₀ hp
local notation "σ" => coverKummerGenerator F₀ Q D.zeta D.zeta_pow_eq_one
local notation "emb" => FixedCoverCoordinates.coverMap (E := E) F Q
local notation "rat" => FixedCoverCoordinates.ratMap φ

/-- Use the original admitted signed edge and the same issued
unit-part residue normalization. The only class hypothesis is the
fixedness of this exact scheduled image. The single corrected
function descends and has the prescribed original norm in K. -/
theorem norm_of_fixed_issued_class (hd : 0 < d) (ell : ℕ) (x : numerator D ell)
    (hfix : QuotientAddGroup.mk' (levelRelations D ell) (scheduledNumerator D hq hsep z₀ hz₀ ell x) =
      QuotientAddGroup.mk' (levelRelations D ell) x)
    (U : DV) (hU : frob U = U) (a : Lˣ)
    (edge : U = lam x.val.1 + divD a)
    (w : ℤ) (u : Localˣ)
    (ha : (a : L) = j (u : Local) * (j (branchY F₀ Q t₀ hp))^w)
    (G : RatFunc K) (hNorm : Algebra.norm (RatFunc E) (a : L) = rat G)
    (N : RatFunc E) (hn : Algebra.norm (RatFunc E) (j (u : Local)) = N)
    (hden : N.denom.eval t₀ ≠ 0) (hN : N.num.eval t₀ / N.denom.eval t₀ = 1) :
    ∃ (c : Lˣ) (v : Lˣ) (aK : Lkˣ),
      divD c = frob x.val.1 - x.val.1 ∧
      emb (aK : Lk) = (a : L) * (v : L) / σ (v : L) ∧
      Algebra.norm (RatFunc K) (aK : Lk) = G := by
  let S := x.val.1
  obtain ⟨c,hc⟩ := principal_difference D hq hsep z₀ hz₀ ell x hfix
  have hdiva : divD a = U + deck S - S := by
    rw [edge]
    change divD a = S - deck S + divD a + deck S - S
    abel
  have hmark : frob S (.inl (markedAffineCenter (q := Q) hsep t₀ ht)) =
      S (.inl (markedAffineCenter (q := Q) hsep t₀ ht)) :=
    DivisorFrobenius.marked_action D hq hsep.squarefree t hsep ht S
  obtain ⟨_,v,_,_,_,_,hv⟩ := MarkedNormOrbit.correct_from_marked D t ht
    hd hq hsep z₀ hz₀ frob U S a c w u ha hdiva hc
    (DivisorFrobenius.principal_action D hq hsep.squarefree)
    (DivisorFrobenius.action_iterate_period D hq hsep.squarefree S) hU
    (scheduled_deck_commutes D hq hsep z₀ hz₀ S) hmark N hn hden hN
  obtain ⟨aK,hvK,hGK⟩ := FixedCoverCoordinates.descend_corrected F Q D.zeta D.zeta_pow_eq_one a v hv
  exact ⟨c,v,aK,hc,hvK,(rat).injective (hGK.trans hNorm)⟩

end
end PrimeFieldFactorization.RiemannRoch.IssuedFixedNorm
