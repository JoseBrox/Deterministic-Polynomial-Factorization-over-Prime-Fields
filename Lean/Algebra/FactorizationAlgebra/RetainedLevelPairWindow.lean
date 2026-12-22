module

public import FactorizationAlgebra.RetainedLevelPairGraded
public import FactorizationAlgebra.RetainedLevelSeparated
public import FactorizationAlgebra.RetainedSemilinearPrimeStep
public import FactorizationAlgebra.RetainedScheduledSecondPair

/-! The exact scheduled exponent fixes the existing restricted level
quotient. The proof does not assert fixedness of the ambient pair space
or descent of an individual function. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.LevelPairWindow
noncomputable section

open IssuedLevelPair (numerator levelRelations LevelClass)
open LevelSeparated (layers lambda mem_layers layers_zero layers_mono scalar_lowers character separated)
open SemilinearFiltration (Lowers GradedScalar)

private theorem end_pow_apply {M : Type*} [AddCommGroup M] (a : AddMonoid.End M) (k : ℕ) (x : M) :
    (a^k) x = (a : M → M)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',Function.iterate_succ_apply']
    exact congrArg a ih

/-- Truncated natural form of the paper's ceiling weight. -/
def depth (ell e n : ℕ) : ℕ := (ell-e+(n-1))/n

/-- With n=q−1, this is the least v such that ell≤e+(q−1)v.
For ell≤e it is zero, so the first window has exactly degree e. -/
theorem depth_le_iff {ell e n v : ℕ} (hn : 0 < n) :
    depth ell e n ≤ v ↔ ell ≤ e+n*v := by
  unfold depth
  constructor
  · intro H
    have H' := Nat.mul_le_mul_left n H
    have hmod := Nat.mod_lt (ell-e+(n-1)) hn
    have hdiv := Nat.mod_add_div (ell-e+(n-1)) n
    omega
  · intro H
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    rw [Nat.succ_mul,Nat.mul_comm v n]
    omega

def windowDegree (p q ell : ℕ) : ℕ :=
  let e := orderOf (p : ZMod q)
  e*q^depth ell e (q-1)

section Top
variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "L" => CoverFunctionField F Q
local notation "V" => SplitCoverDivisor F Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d)
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "mk[" ell "]" => QuotientAddGroup.mk' (levelRelations D ell)

private theorem lambda_power_mk (ell k : ℕ) (x : numerator D ell) :
    (lambda D ell ^ k) (mk[ell] x) =
      mk[ell] (((LevelPairBottom.onNumerator D ell : numerator D ell → _)^[k]) x) := by
  rw [end_pow_apply]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    rfl

private theorem lambda_iterate_coordinates (ell k : ℕ) (x : numerator D ell) :
    (((LevelPairBottom.onNumerator D ell : numerator D ell → _)^[k]) x).val =
      ((lam : V → V)^[k] x.val.1,(lam : V → V)^[k] x.val.2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (fun z : V × V => (lam z.1,lam z.2)) ih

/-- Every genuine level-ell representative lands in a defining relation
after ell applications of λ: use its existing principal function and
the original second coordinate itself. -/
theorem layers_top (ell : ℕ) : layers D ell ell = ⊤ := by
  apply AddSubgroup.ext
  intro x
  rw [mem_layers,show (x ∈ (⊤ : AddSubgroup (LevelClass D ell))) ↔ True from
    iff_true_intro (AddSubgroup.mem_top x),iff_true]
  refine Quotient.inductionOn x (fun y => ?_)
  change (lambda D ell ^ ell) (mk[ell] y) = 0
  rw [lambda_power_mk]
  let z := ((LevelPairBottom.onNumerator D ell : numerator D ell → _)^[ell]) y
  change (z : LevelClass D ell) = 0
  apply (QuotientAddGroup.eq_zero_iff z).mpr
  change z.val ∈ FixedPairPrincipal.relations D ell
  rw [lambda_iterate_coordinates]
  obtain ⟨_,hW,c,hc⟩ := y.property
  refine (FixedPairPrincipal.mem_relations_iff D ell _ _).mpr ⟨c,⟨y.val.2,hW⟩,?_,rfl⟩
  exact eq_add_of_sub_eq hc.symm

end Top

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Finite E] [Algebra (ZMod p) E]
variable {F : (ZMod p)[X]} {n d : ℕ} [Fact (Nat.Prime (n+1))]
local notation "Q" => (n+1)
local notation "φ" => algebraMap (ZMod p) E
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ Q
local notation "V" => SplitCoverDivisor F₀ Q
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap (ZMod p) E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap (ZMod p) E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap (ZMod p) E)) (n+1))]
variable (D : SplitKummerInfinityData (F.map (algebraMap (ZMod p) E)) (n+1) d)
variable (hq : ((n+1 : ℕ) : E) ≠ 0) (hF : Squarefree (F.map (algebraMap (ZMod p) E)))
variable (hp : IsUnit (p : ZMod (n+1)))
variable [DecidableEq E] (hs : (F.map (algebraMap (ZMod p) E)).Separable)
variable (hsp : F.Splits) (t : E) (ht : (F.map (algebraMap (ZMod p) E)).IsRoot t)

local notation "e₀" => orderOf (p : ZMod Q)
local notation "b₀" => TwistedLevelPair.inverseExponent p Q
local notation "A[" k "]" => LevelPairGraded.froClass D hq hF hp (k+1)
local notation "T[" k "]" => layers D (k+1)
local notation "lam[" k "]" => lambda D (k+1)
local notation "R[" k "]" => AddMonoid.End (LevelClass D (k+1))

include hs hsp t ht in
theorem gradedScalar (k : ℕ) : GradedScalar (T[k]) (A[k]) (character p Q) := by
  rintro (_|j) hj x hx
  · omega
  · have H := LevelPairGraded.graded_eigenvalue D hq hF hp hs hsp t ht k j x hx
    rw [mem_layers,map_sub,map_zsmul]
    change (lam[k]^j) (A[k] x) - character p Q (j+1) • (lam[k]^j) x = 0
    apply sub_eq_zero.mpr
    rw [character,Nat.succ_sub_one,← Nat.cast_pow]
    exact_mod_cast H

include hs hsp t ht in
private theorem powered_character (k j m : ℕ) (x : LevelClass D (k+1)) (hx : x ∈ T[k] (j+1)) :
    (lam[k]^j) ((A[k]^m) x) = ((b₀^j)^m) • (lam[k]^j) x := by
  have move (y : LevelClass D (k+1)) (hy : y ∈ T[k] (j+1)) :
      (lam[k]^j) (A[k] y) = (b₀^j) • (lam[k]^j) y :=
    LevelPairGraded.graded_eigenvalue D hq hF hp hs hsp t ht k j y hy
  have keep (y : LevelClass D (k+1)) (hy : y ∈ T[k] (j+1)) : A[k] y ∈ T[k] (j+1) := by
    rw [mem_layers,pow_succ'] at hy ⊢
    change lam[k] ((lam[k]^j) (A[k] y)) = 0
    rw [move y (by rw [mem_layers,pow_succ']; exact hy),map_nsmul]
    change lam[k] ((lam[k]^j) y) = 0 at hy
    rw [hy,smul_zero]
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (A[k])]
    change (lam[k]^j) ((A[k]^m) (A[k] x)) = _
    rw [ih (A[k] x) (keep x hx),move x hx,pow_succ (b₀^j),mul_smul]

private theorem inverse_order_mod' (p q : ℕ) :
    TwistedLevelPair.inverseExponent p q ^ orderOf (p : ZMod q) ≡ 1 [MOD q] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ q).mp
  rw [Nat.cast_pow,Nat.cast_one,TwistedLevelPair.inverseExponent,Nat.cast_pow,
    ← pow_mul,Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]

include hs hsp t ht in
private theorem power_sub_lowers_one (k : ℕ) : Lowers (T[k]) (A[k]^e₀-1 : R[k]) 1 := by
  intro j x hx
  cases j with
  | zero =>
    rw [layers_zero,AddSubgroup.mem_bot] at hx
    rw [Nat.zero_sub,layers_zero,AddSubgroup.mem_bot,hx]
    exact map_zero ((A[k]^e₀-(1 : R[k])) : LevelClass D (k+1) →+ LevelClass D (k+1))
  | succ j =>
    have hPrime : Nat.Prime Q := Fact.out
    have hpos : 0 < n := by have H := hPrime.two_le; omega
    let y := (lam[k]^j) x
    have hy : y ∈ T[k] 1 := by
      rw [mem_layers,pow_one]
      rw [mem_layers,pow_succ'] at hx
      exact hx
    have hyq := scalar_lowers D (k+1) hq hs (hsp.map φ) 1 y hy
    rw [show 1-n = 0 by omega,layers_zero,AddSubgroup.mem_bot] at hyq
    change Q • y = 0 at hyq
    let a := (b₀^j)^e₀
    have ha : a % Q = 1 := by
      have H : a ≡ 1 [MOD Q] := by
        dsimp only [a]
        rw [← pow_mul,Nat.mul_comm,pow_mul]
        simpa only [one_pow] using (inverse_order_mod' p Q).pow j
      change a % Q = 1 % Q at H
      simpa only [Nat.mod_eq_of_lt hPrime.one_lt] using H
    have hscalar : a • y = y := by
      have H := Nat.mod_add_div a Q
      conv_lhs => rw [← H,ha,add_nsmul,one_nsmul,Nat.mul_comm Q,mul_smul,hyq,smul_zero,add_zero]
    rw [mem_layers]
    change (lam[k]^(j+1-1)) ((A[k]^e₀) x - x) = 0
    rw [Nat.succ_sub_one,map_sub,powered_character D hq hF hp hs hsp t ht k j e₀ x hx]
    exact sub_eq_zero.mpr hscalar

include hs hsp t ht in
/-- Fixedness at any admitted exponent e q^v reaching the true top level. -/
theorem fixed_at (k v : ℕ) (hfit : k+1 ≤ e₀+v*n) (x : LevelClass D (k+1)) :
    (A[k]^(e₀*Q^v)) x = x := by
  have he : 0 < e₀ := by
    obtain ⟨u,hu⟩ := hp
    rw [← hu,orderOf_units]
    exact orderOf_pos u
  let B : R[k] := A[k]^e₀-1
  have hb : Commute B (A[k]) := by
    have hc : Commute (A[k]^e₀) (A[k]) := (Commute.refl (A[k])).pow_left e₀
    apply AddMonoidHom.ext
    intro z
    change (A[k]^e₀) (A[k] z) - A[k] z = A[k] ((A[k]^e₀) z-z)
    rw [map_sub]
    exact congrArg (· - A[k] z) (DFunLike.congr_fun hc.eq z)
  have hlo : Lowers (T[k]) B e₀ :=
    SemilinearFiltration.lowers_of_separated (T[k]) (A[k]) B (character p Q) he
      (DFunLike.congr_fun hb.eq)
      (gradedScalar D hq hF hp hs hsp t ht k)
      (separated D (k+1) hq hs (hsp.map φ) hp)
      (power_sub_lowers_one D hq hF hp hs hsp t ht k)
  have hPrime : Nat.Prime Q := Fact.out
  have hqL : Lowers (T[k]) ((Q : ℕ) : R[k]) (Q-1) := by
    simpa only [Nat.succ_sub_one] using scalar_lowers D (k+1) hq hs (hsp.map φ)
  have H := SemilinearFiltration.lowers_prime_pow (layers_mono D (k+1)) B hPrime he hlo hqL v
  have hB : 1+B = A[k]^e₀ := by dsimp only [B]; abel
  rw [hB,← pow_mul,Nat.succ_sub_one] at H
  have hx : x ∈ T[k] (k+1) := by rw [layers_top]; trivial
  have h := H (k+1) x hx
  rw [Nat.sub_eq_zero_of_le hfit,layers_zero,AddSubgroup.mem_bot] at h
  exact sub_eq_zero.mp h

include hs hsp t ht in
/-- Fixedness at the prescribed minimal window degree in the manuscript. -/
theorem fixed_window (k : ℕ) (x : LevelClass D (k+1)) :
    (A[k]^windowDegree p Q (k+1)) x = x := by
  have hPrime : Nat.Prime Q := Fact.out
  have hn : 0 < n := by have H := hPrime.two_le; omega
  apply fixed_at D hq hF hp hs hsp t ht k (depth (k+1) e₀ n) _ x
  rw [Nat.mul_comm]
  exact (depth_le_iff hn).mp le_rfl

section PrescribedTower
variable {K : Type} [Field K] [Fintype K] [Algebra (ZMod p) K]
variable [Algebra K E] [IsScalarTower (ZMod p) K E]

include hs hsp t ht in
/-- Fixedness and literal equality of the scheduled second coordinate,
for the same admitted representative in a field of the prescribed degree. -/
theorem scheduled_receipt (k : ℕ) (hsched : Module.finrank (ZMod p) K = windowDegree p Q (k+1))
    (z : K) (hz : algebraMap K E z = D.zeta) (x : numerator D (k+1)) :
    let m := Module.finrank (ZMod p) K
    let y := ((TwistedLevelPair.onNumerator D hq hF hp (k+1) : numerator D (k+1) → _)^[m]) x
    QuotientAddGroup.mk' (levelRelations D (k+1)) y = QuotientAddGroup.mk' (levelRelations D (k+1)) x ∧
    y.val.2 = ScheduledAbsoluteFrobenius.action
      (ScheduledAbsoluteFrobenius.tower_polynomial (E := E) (K := K) F) D hq hF x.val.2 := by
  let f := TwistedLevelPair.onNumerator D hq hF hp (k+1)
  let mk := QuotientAddGroup.mk' (levelRelations D (k+1))
  have H (s : ℕ) : (A[k]^s) (mk x) = mk ((f : numerator D (k+1) → _)^[s] x) := by
    rw [end_pow_apply]
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]; rfl
  refine ⟨?_,ScheduledSecondPair.numerator_iterate_scheduled_second D hq hF z hz hp (k+1) x⟩
  change mk ((f : numerator D (k+1) → _)^[Module.finrank (ZMod p) K] x) = mk x
  rw [← H,hsched]
  exact fixed_window D hq hF hp hs hsp t ht k (mk x)

end PrescribedTower

end
end PrimeFieldFactorization.RiemannRoch.LevelPairWindow
