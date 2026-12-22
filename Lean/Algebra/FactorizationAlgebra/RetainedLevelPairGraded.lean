module

public import FactorizationAlgebra.RetainedLevelPairBottom
public import FactorizationAlgebra.RetainedTwistedLevelPair

/-! Twisted coefficient Frobenius acts on the actual λ-kernel filtration.
No torsion, finite period, or scheduled extension bound is assumed. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.LevelPairGraded
noncomputable section

open IssuedLevelPair (numerator levelRelations LevelClass)
open LevelPairBottom (lambdaClass)
open TwistedLevelPair (inverseExponent deckEnd froEnd lambdaEnd geometric secondAction onLevelClass)

section Additive
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The same polynomial in the actual deck operators, on divisors,
numerator, or the already existing level quotient. -/
def geometricEnd (p b : ℕ) (g : AddMonoid.End M) : AddMonoid.End M :=
  ∑ j ∈ Finset.range b, (g^p)^j

private theorem eval_sum {I : Type*} (s : Finset I) (f : I → AddMonoid.End M) (x : M) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi]; exact congrArg (f i x + ·) ih

private theorem transfer_pow (g : M →+ N) (d : AddMonoid.End M) (e : AddMonoid.End N)
    (h : ∀ x, g (d x) = e (g x)) (k : ℕ) (x : M) :
    g ((d^k) x) = (e^k) (g x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ']
    change g (d ((d^k) x)) = e ((e^k) (g x))
    rw [h,ih]

private theorem transfer_geometric (g : M →+ N) (d : AddMonoid.End M) (e : AddMonoid.End N)
    (h : ∀ x, g (d x) = e (g x)) (p b : ℕ) (x : M) :
    g (geometricEnd p b d x) = geometricEnd p b e (g x) := by
  simp only [geometricEnd,eval_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact transfer_pow g (d^p) (e^p) (transfer_pow g d e h p) i x

private theorem geometric_keeps_fixed (d : AddMonoid.End M) (x : M) (h : d x = x) (p b : ℕ) :
    geometricEnd p b d x = b • x := by
  have H (k : ℕ) : (d^k) x = x := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ']; change d ((d^k) x) = x; rw [ih,h]
  simp only [geometricEnd,eval_sum,← pow_mul,H,Finset.sum_const,Finset.card_range]

end Additive

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [Finite E] [Algebra (ZMod p) E]
variable {F : (ZMod p)[X]} {n d : ℕ}
local notation "Q" => (n+1)
local notation "φ" => algebraMap (ZMod p) E
local notation "F₀" => F.map φ
local notation "L" => CoverFunctionField F₀ Q
local notation "V" => SplitCoverDivisor F₀ Q
local notation "R" => AddMonoid.End V
variable [Fact (Irreducible (coverKummerPolynomial (F.map (algebraMap (ZMod p) E)) (n+1)))]
variable [FiniteDimensional (RatFunc E) (CoverFunctionField (F.map (algebraMap (ZMod p) E)) (n+1))]
variable [IsGalois (RatFunc E) (CoverFunctionField (F.map (algebraMap (ZMod p) E)) (n+1))]
variable (D : SplitKummerInfinityData (F.map (algebraMap (ZMod p) E)) (n+1) d)
variable (hq : ((n+1 : ℕ) : E) ≠ 0) (hF : Squarefree (F.map (algebraMap (ZMod p) E))) (hp : IsUnit (p : ZMod (n+1)))

local notation "b₀" => inverseExponent p Q
local notation "deck" => deckEnd D
local notation "lam" => lambdaEnd D
local notation "fro" => froEnd D hq hF
local notation "v" => geometric D
def lambdaEndClass (ell : ℕ) : AddMonoid.End (LevelClass D ell) := lambdaClass D ell
include hq hF hp in
def froClass (ell : ℕ) : AddMonoid.End (LevelClass D ell) := onLevelClass D hq hF hp ell

local notation "A[" ell "]" => froClass D hq hF hp ell
local notation "ℒ[" ell "]" => lambdaEndClass D ell
local notation "mk[" ell "]" => QuotientAddGroup.mk' (levelRelations D ell)

def numeratorLambda (ell : ℕ) : AddMonoid.End (numerator D ell) :=
  LevelPairBottom.onNumerator D ell

private def deckNum (ell : ℕ) : AddMonoid.End (numerator D ell) := 1-numeratorLambda D ell

/-- Literal geometric polynomial of one minus lambda on the same restricted quotient. -/
def geometricClass (ell : ℕ) : AddMonoid.End (LevelClass D ell) :=
  geometricEnd p b₀ (1-ℒ[ell])

omit [Finite E] in
private theorem geometricClass_mk (ell : ℕ) (x : numerator D ell) :
    geometricClass D ell (mk[ell] x) = mk[ell] (geometricEnd p b₀ (deckNum D ell) x) := by
  symm
  apply transfer_geometric
  intro y
  change mk[ell] (y-LevelPairBottom.onNumerator D ell y) = mk[ell] y - ℒ[ell] (mk[ell] y)
  rw [map_sub]
  rfl

omit [Finite E] in
private theorem deck_geom_coordinates (ell : ℕ) (x : numerator D ell) :
    (geometricEnd p b₀ (deckNum D ell) x).val = (v x.val.1,v x.val.2) := by
  apply Prod.ext
  · exact transfer_geometric ((AddMonoidHom.fst V V).comp (numerator D ell).subtype)
      (deckNum D ell) deck (fun y => by
        change y.val.1-lam y.val.1 = deck y.val.1
        exact sub_sub_cancel _ _) p b₀ x
  · exact transfer_geometric ((AddMonoidHom.snd V V).comp (numerator D ell).subtype)
      (deckNum D ell) deck (fun y => by
        change y.val.2-lam y.val.2 = deck y.val.2
        exact sub_sub_cancel _ _) p b₀ x

private theorem comm_geom_lambda {M : Type*} [AddCommGroup M] (a : AddMonoid.End M) (p b : ℕ) :
    Commute a (geometricEnd p b (1-a)) := by
  apply Commute.sum_right
  intro j _
  exact (((Commute.one_right a).sub_right (Commute.refl a)).pow_right p).pow_right j

set_option maxHeartbeats 620000 in
/-- The real Frobenius intertwines λ with the geometric polynomial on
both coordinates, after taking the already-defined restricted quotient. -/
theorem intertwiner (ell : ℕ) :
    (ℒ[ell] : AddMonoid.End (LevelClass D ell)) * A[ell] =
      geometricClass D ell * A[ell] * ℒ[ell] := by
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x (fun y => ?_)
  let a := TwistedLevelPair.onNumerator D hq hF hp ell
  let l := numeratorLambda D ell
  let z := a (l y)
  let qa : numerator D ell := l (a y)
  let qb : numerator D ell := geometricEnd p b₀ (deckNum D ell) z
  change mk[ell] qa = geometricClass D ell (mk[ell] z)
  have hc : Commute lam v := by
    change Commute (1-deck : R) (∑ j ∈ Finset.range b₀, ((deck : R)^p)^j)
    apply Commute.sum_right
    intro j _
    exact (((Commute.one_left deck).sub_left (Commute.refl deck)).pow_right p).pow_right j
  have hc' : lam * v^ell = v^ell * lam := (hc.pow_right ell).eq
  have hf := TwistedLevelPair.geometric_lambda D hq hF hp
  have hf' : lam * (v^ell * fro) = v * (v^ell * (fro * lam)) :=
    calc
      lam * (v^ell * fro) = v^ell * (lam * fro) :=
        (mul_assoc _ _ _).symm.trans ((congrArg (· * fro) hc').trans (mul_assoc _ _ _))
      _ = v^ell * (v * (fro * lam)) :=
        congrArg (v^ell * ·) (hf.symm.trans (mul_assoc _ _ _))
      _ = v * (v^ell * (fro * lam)) :=
        (mul_assoc _ _ _).symm.trans
          ((congrArg (· * (fro * lam)) ((Commute.refl v).pow_left ell).eq).trans (mul_assoc _ _ _))
  have hqa : qa.val = (lam (fro y.val.1),lam ((v^ell) (fro y.val.2))) := rfl
  have hqb : qb.val = (v (fro (lam y.val.1)),v ((v^ell) (fro (lam y.val.2)))) :=
    deck_geom_coordinates D ell z
  have hh : qa.val = qb.val :=
    hqa.trans ((Prod.ext (DFunLike.congr_fun hf y.val.1).symm
      (DFunLike.congr_fun hf' y.val.2)).trans hqb.symm)
  exact (congrArg (mk[ell]) (Subtype.ext hh)).trans (geometricClass_mk D ell z).symm

omit [Finite E] in
private theorem geom_bottom (ell : ℕ) (x : LevelClass D ell) (hx : ℒ[ell] x = 0) :
    geometricClass D ell x = b₀ • x := by
  apply geometric_keeps_fixed
  change x-ℒ[ell] x = x
  rw [hx,sub_zero]

local notation "I₀" => (Finsupp.single (Sum.inr 0) (1:ℤ) : V)

omit [FiniteDimensional (RatFunc E) L] [IsGalois (RatFunc E) L] in
private theorem fro_origin : froEnd D hq hF I₀ = I₀ := by
  change DivisorFrobenius.action D hq hF I₀ = I₀
  rw [DivisorFrobenius.action_single]
  apply congrArg (fun z => Finsupp.single z (1:ℤ))
  apply (DivisorFrobenius.placeReadout D hq hF).symm_apply_eq.mpr
  rw [DivisorFrobenius.placeReadout_infinity,Sum.inr.injEq]
  symm
  apply (InfinityPlaceFrobenius.sheetPermutation (K := ZMod p) D).symm_apply_eq.mpr
  apply Fin.ext
  rw [InfinityPlaceFrobenius.sheetPermutation_val]
  simp

variable [DecidableEq E] (hs : (F.map (algebraMap (ZMod p) E)).Separable)
local notation "Rts" => Multiset.toFinset (Polynomial.roots (F₀))

/-- A marked atom is fixed when the original prime-field polynomial splits.
The sheet-zero part is fixed literally, not only after projection. -/
theorem fro_atom (hsp : F.Splits) (k : ℕ) (i : Rts) :
    A[k+1] (mk[k+1] (LevelPairBottom.atom D hs k i)) =
      mk[k+1] (LevelPairBottom.atom D hs k i) := by
  let Z := firstRamificationLift (q := Q) hs i.val (firstMarkReferenceRoot D i)
  have fSplit : F ≠ 0 := fun h => D.monic.ne_zero (by simp [h])
  obtain ⟨t,ht⟩ := hsp.mem_range_of_isRoot fSplit (firstMarkReferenceRoot D i)
  have hm : fro (postNormMark (q := Q) hs i.val (firstMarkReferenceRoot D i)) =
      postNormMark (q := Q) hs i.val (firstMarkReferenceRoot D i) := by
    have H (s : E) (h : (F₀).IsRoot s) (he : φ t = s) :
      fro (postNormMark (q := Q) hs s h) = postNormMark (q := Q) hs s h := by
      subst s
      exact TwistedLevelPair.fro_mark D hq hF t hs h
    exact H _ _ ht
  have hZ : fro Z = Z := by
    change fro (postNormMark hs i.val (firstMarkReferenceRoot D i) - I₀) = _
    rw [map_sub,hm,fro_origin D hq hF]
    rfl
  change onLevelClass D hq hF hp (k+1) (mk[k+1] (LevelPairBottom.atom D hs k i)) = _
  rw [TwistedLevelPair.onLevelClass_mk]
  apply congrArg (mk[k+1])
  apply Subtype.ext
  apply Prod.ext
  · exact hZ
  · change secondAction D hq hF (k+1) ((LevelPairBottom.lambdaEnd D ^ (k+1)) Z) =
      (LevelPairBottom.lambdaEnd D ^ (k+1)) Z
    change ((secondAction D hq hF (k+1)) * (lam : R)^(k+1)) Z = ((lam : R)^(k+1)) Z
    rw [TwistedLevelPair.second_lambda D hq hF hp]
    exact congrArg ((lam : R)^(k+1)) hZ

include hs in
theorem fro_bottom (hsp : F.Splits) (t : E) (ht : (F₀).IsRoot t) (k : ℕ)
    (x : LevelClass D (k+1)) (hx : ℒ[k+1] x = 0) : A[k+1] x = x := by
  obtain ⟨a,rfl⟩ := (LevelPairBottom.kernel_normalForm D hs (hsp.map φ) t ht k x).mp hx
  simp only [map_sum,map_zsmul,fro_atom D hq hF hp hs hsp]

omit [DecidableEq E] in
private theorem pow_intertwiner (ell j : ℕ) :
    (ℒ[ell] : AddMonoid.End (LevelClass D ell))^j * A[ell] =
      geometricClass D ell ^j * A[ell] * ℒ[ell]^j := by
  let l : AddMonoid.End (LevelClass D ell) := ℒ[ell]
  let g : AddMonoid.End (LevelClass D ell) := geometricClass D ell
  let a : AddMonoid.End (LevelClass D ell) := A[ell]
  change l^j * a = g^j * a * l^j
  have hc : Commute l g := comm_geom_lambda l p b₀
  have H : l*a = g*a*l := intertwiner D hq hF hp ell
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      l^(j+1)*a = l^j*(l*a) := by rw [pow_succ,mul_assoc]
      _ = g*(l^j*a)*l := by rw [H,← mul_assoc,← mul_assoc,(hc.pow_left j).eq]; simp only [mul_assoc]
      _ = g^(j+1)*a*l^(j+1) := by rw [ih,pow_succ' g,pow_succ l]; simp only [mul_assoc]

omit [DecidableEq E] [Finite E] in
private theorem geom_pow_bottom (ell j : ℕ) (x : LevelClass D ell) (hx : ℒ[ell] x = 0) :
    (geometricClass D ell ^ j) x = b₀^j • x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ' (geometricClass D ell)]
    change geometricClass D ell ((geometricClass D ell ^ j) x) = _
    rw [ih,map_nsmul,geom_bottom D ell x hx,pow_succ b₀,mul_smul]

include hs in
/-- On the successor kernel layer, after the corresponding number of
actual applications of λ, the twisted action has graded eigenvalue b^j.
This asserts neither full quotient annihilation nor a Frobenius period. -/
theorem graded_eigenvalue (hsp : F.Splits) (t : E) (ht : (F₀).IsRoot t) (k j : ℕ)
    (x : LevelClass D (k+1))
    (hx : ((ℒ[k+1] : AddMonoid.End (LevelClass D (k+1)))^(j+1)) x = 0) :
    ((ℒ[k+1] : AddMonoid.End (LevelClass D (k+1)))^j) (A[k+1] x) =
      b₀^j • ((ℒ[k+1] : AddMonoid.End (LevelClass D (k+1)))^j) x := by
  let y := ((ℒ[k+1] : AddMonoid.End (LevelClass D (k+1)))^j) x
  have hy : ℒ[k+1] y = 0 := by
    rw [pow_succ'] at hx
    exact hx
  have H := DFunLike.congr_fun (pow_intertwiner D hq hF hp (k+1) j) x
  change ((ℒ[k+1] : AddMonoid.End (LevelClass D (k+1)))^j) (A[k+1] x) =
    (geometricClass D (k+1)^j) (A[k+1] y) at H
  rw [H,fro_bottom D hq hF hp hs hsp t ht k y hy,geom_pow_bottom D (k+1) j y hy]

end
end PrimeFieldFactorization.RiemannRoch.LevelPairGraded
