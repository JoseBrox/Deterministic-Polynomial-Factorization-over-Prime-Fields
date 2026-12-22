module

public import FactorizationAlgebra.RetainedIssuedFixedNorm
public import FactorizationAlgebra.RetainedLevelPairWindow

/-! No scheduled fixedness oracle is needed for the issued norm.
Compare the two coordinates on one radicand before using the existing
single repair and descent. The chosen field, its embedding, and the
original marked normalization still have to be supplied. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedWindowNorm
noncomputable section

open IssuedLevelPair (numerator levelRelations)
open ScheduledAbsoluteFrobenius (tower_polynomial)

variable {p : ℕ} [Fact p.Prime] {K E : Type} [Field K] [Fintype K] [Field E] [Finite E]
variable [Algebra (ZMod p) K] [Algebra (ZMod p) E] [Algebra K E] [IsScalarTower (ZMod p) K E]
variable (P : (ZMod p)[X]) {n d : ℕ} [Fact (Nat.Prime (n+1))]
local notation "Q" => (n+1)
local notation "φK" => algebraMap (ZMod p) K
local notation "φE" => algebraMap (ZMod p) E
local notation "φ" => algebraMap K E
local notation "Fk" => P.map φK
local notation "Fe" => P.map φE

section CommonChart

variable {g : E[X]} (hChart : P.map (algebraMap (ZMod p) E) = g)
variable [Fact (Irreducible (coverKummerPolynomial g (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField g (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField g (n+1))]
variable (D : SplitKummerInfinityData g (n+1) d)
variable (hq : ((n+1 : ℕ) : E) ≠ 0) (hs : g.Separable)
variable (hp : IsUnit (p : ZMod (n+1))) [DecidableEq E]

local notation "sched" => ScheduledAbsoluteFrobenius.action
  ((Eq.trans (tower_polynomial (E := E) (K := K) P) hChart)) D hq (Separable.squarefree hs)

include hp in
/-- The powered numerator has both coordinates of the very same
scheduled image, in the same checked class. The equality of mapped
radicands changes no Hensel chart, index, function, or representative. -/
theorem scheduled_literal (hsp : P.Splits) (t : E) (ht : g.IsRoot t)
    (k : ℕ) (hsize : Module.finrank (ZMod p) K = LevelPairWindow.windowDegree p Q (k+1))
    (z : K) (hz : φ z = D.zeta) (x : numerator D (k+1)) :
    ∃ y : numerator D (k+1),
      y.val = (sched x.val.1,sched x.val.2) ∧
      QuotientAddGroup.mk' (levelRelations D (k+1)) y = QuotientAddGroup.mk' (levelRelations D (k+1)) x := by
  subst g
  let f := TwistedLevelPair.onNumerator D hq hs.squarefree hp (k+1)
  let m := Module.finrank (ZMod p) K
  let y := (f : numerator D (k+1) → _)^[m] x
  let abs := DivisorFrobenius.action D hq hs.squarefree
  have H (j : ℕ) : (((f : numerator D (k+1) → _)^[j]) x).val.1 =
      (abs : SplitCoverDivisor Fe Q → _)^[j] x.val.1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact congrArg abs ih
  have hFirst : y.val.1 = ScheduledAbsoluteFrobenius.action
      (tower_polynomial (E := E) (K := K) P) D hq hs.squarefree x.val.1 :=
    (H m).trans (ScheduledAbsoluteFrobenius.primeField_action_power (K := K) P D hq hs.squarefree x.val.1)
  obtain ⟨hFix,hSecond⟩ := LevelPairWindow.scheduled_receipt D hq hs.squarefree hp hs hsp t ht k hsize z hz x
  exact ⟨y,Prod.ext hFirst hSecond,hFix⟩

end CommonChart

section Issued

variable {F : K[X]} (hBase : P.map (algebraMap (ZMod p) K) = F)
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap K E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap K E)) (n+1))]
variable (D : SplitKummerInfinityData (F.map (algebraMap K E)) (n+1) d)
variable (hq : ((n+1 : ℕ) : E) ≠ 0) (hs : (F.map (algebraMap K E)).Separable)
variable (hp : IsUnit (p : ZMod (n+1))) [DecidableEq E]
variable (hsp : P.Splits) (z : K) (hz : algebraMap K E z = D.zeta)
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ Q
local notation "Lk" => CoverFunctionField F Q
local notation "DV" => SplitCoverDivisor F₀ Q
local notation "frob" => DivisorFrobenius.action D hq (Separable.squarefree hs)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divD" => coverPrincipalFinsupp D

include hBase hp hsp in
/-- The actual old scheduledNumerator, not an alternate point or
a newly solved norm witness, is fixed in the existing quotient. -/
theorem class_fixed (t : K) (ht : (F₀).IsRoot (φ t)) (k : ℕ)
    (hsize : Module.finrank (ZMod p) K = LevelPairWindow.windowDegree p Q (k+1))
    (x : numerator D (k+1)) :
    QuotientAddGroup.mk' (levelRelations D (k+1)) (IssuedFixedNorm.scheduledNumerator D hq hs z hz (k+1) x)
      = QuotientAddGroup.mk' (levelRelations D (k+1)) x := by
  subst F
  have hChart := (tower_polynomial (E := E) (K := K) P).symm
  obtain ⟨y,hy,hFix⟩ := scheduled_literal P hChart D hq hs hp hsp (φ t) ht k hsize z hz x
  have hSame : IssuedFixedNorm.scheduledNumerator D hq hs z hz (k+1) x = y := by
    apply Subtype.ext
    rw [IssuedFixedNorm.scheduledNumerator_val,hy]
    rfl
  rw [hSame]
  exact hFix

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable (t : K) (ht : (F.map (algebraMap K E)).IsRoot (algebraMap K E t))
local notation "t₀" => φ t
local notation "hroot" => branchRootProof F₀ Q t₀ ht
local notation "Local" => BranchRing F₀ Q t₀ hroot
local notation "j" => branchFieldMap F₀ Q t₀ hroot
local notation "σ" => coverKummerGenerator F₀ Q (SplitKummerInfinityData.zeta D) (SplitKummerInfinityData.zeta_pow_eq_one D)
local notation "emb" => FixedCoverCoordinates.coverMap (E := E) F Q
local notation "rat" => FixedCoverCoordinates.ratMap φ

include hBase hp hsp z hz in
/-- At the prescribed field degree the same issued marked correction
descends with the exact original norm. No class fixedness premise and
no second norm solve remains. The marked unit part and its residue
normalization are the original authenticated inputs. -/
theorem norm_at_window (hd : 0 < d) (k : ℕ)
    (hsize : Module.finrank (ZMod p) K = LevelPairWindow.windowDegree p Q (k+1))
    (x : numerator D (k+1)) (U : DV) (hU : frob U = U) (a : Lˣ)
    (edge : U = lam x.val.1 + divD a)
    (w : ℤ) (u : Localˣ)
    (ha : (a : L) = j (u : Local) * (j (branchY F₀ Q t₀ hroot))^w)
    (G : RatFunc K) (hNorm : Algebra.norm (RatFunc E) (a : L) = rat G)
    (N : RatFunc E) (hn : Algebra.norm (RatFunc E) (j (u : Local)) = N)
    (hden : N.denom.eval t₀ ≠ 0) (hN : N.num.eval t₀ / N.denom.eval t₀ = 1) :
    ∃ (c : Lˣ) (v : Lˣ) (aK : Lkˣ),
      divD c = frob x.val.1 - x.val.1 ∧
      emb (aK : Lk) = (a : L) * (v : L) / σ (v : L) ∧
      Algebra.norm (RatFunc K) (aK : Lk) = G :=
  IssuedFixedNorm.norm_of_fixed_issued_class D hq hs z hz t ht hd (k+1) x
    (class_fixed P hBase D hq hs hp hsp z hz t ht k hsize x) U hU a edge w u ha G hNorm N hn hden hN

end Issued
end
end PrimeFieldFactorization.RiemannRoch.IssuedWindowNorm
