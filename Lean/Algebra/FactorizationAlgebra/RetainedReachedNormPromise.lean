module
public import FactorizationAlgebra.RetainedNextNormTarget
public import FactorizationAlgebra.RetainedPostFirstNorm

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks

namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d)
local notation "B" => RatFunc K
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "q" => (n+1)
local notation "σ" => coverKummerGenerator F q D.zeta D.zeta_pow_eq_one
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

private def reachedNormWord (a : Lˣ) : ℕ → Lˣ
  | 0 => 1
  | j+1 => a * coverPrincipalDeckUnits D (reachedNormWord a j)

omit [FiniteDimensional B L] [IsGalois B L] in
private theorem reachedNormWord_val (a : Lˣ) (j : ℕ) :
    (reachedNormWord D a j : L) = n4Twist σ (a : L) j := by
  induction j with
  | zero => simp [reachedNormWord,n4Twist]
  | succ j ih => rw [n4Twist_succ,← ih]; rfl

private theorem reachedNormWord_div (a : Lˣ) (j : ℕ) :
    divisor (reachedNormWord D a j) = postNormPrefix D (divisor a) j := by
  induction j with
  | zero =>
    exact congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom D).map_one)
  | succ j ih =>
    have H (a b : Lˣ) : divisor (a*b) = divisor a + divisor b :=
      congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom D).map_mul a b)
    rw [reachedNormWord,H,coverPrincipalFinsupp_deck,ih]
    rfl

private theorem reachedNormTwist (a : L) :
    n4Twist σ a q = algebraMap B L (Algebra.norm B a) := by
  classical
  have hi : Function.Injective (fun j : Fin q => σ^j.val) := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
    · simpa only [n4Cover_order D,Set.mem_Iio] using i.isLt
    · simpa only [n4Cover_order D,Set.mem_Iio] using j.isLt
  have hb : Function.Bijective (fun j : Fin q => σ^j.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,n4Cover_card D]⟩
  let e := Equiv.ofBijective _ hb
  rw [Algebra.norm_eq_prod_automorphisms]
  change (∏ i ∈ Finset.range q, (σ^i) a) = _
  rw [← Fin.prod_univ_eq_prod_range]
  exact Fintype.prod_equiv e _ _ fun _ => rfl

/-- The sum of the actual deck translates is the principal divisor of the
base norm pulled back to the same curve. -/
theorem reachedNorm_divisor (a b : Lˣ)
    (hb : (b : L) = algebraMap B L (Algebra.norm B (a : L))) :
    postNormPrefix D (divisor a) q = divisor b := by
  rw [← reachedNormWord_div D]
  congr 1
  apply Units.ext
  rw [reachedNormWord_val D, reachedNormTwist D, ← hb]

/-- At fixed dividend and target, the adapted divisor condition is not
a second geometric witness once the cyclic divisor equality is known. -/
theorem reachedNormPromise_of_norm (U : V) (G : B) (b : Lˣ)
    (hU : postNormPrefix D U q = divisor b)
    (hb : (b : L) = algebraMap B L G) (a : Lˣ)
    (ha : Algebra.norm B (a : L) = G) :
    ∃ (E₀ : V) (a : Lˣ), U = divisor a + (E₀ - deck E₀) ∧ Algebra.norm B (a : L) = G := by
  have hc : postNormPrefix D (U - divisor a) q = 0 := by
    change nextNormOrbitSumHom D (U - divisor a) = 0
    rw [map_sub]
    change postNormPrefix D U q - postNormPrefix D (divisor a) q = 0
    rw [hU,reachedNorm_divisor D a b (by rw [ha,hb]),sub_self]
  let E₀ := postNormOrbitMaximum D (U - divisor a)
  have he : lam E₀ = U - divisor a := postNormOrbitMaximum_lambda D _ hc
  change E₀ - deck E₀ = U - divisor a at he
  exact ⟨E₀,a,by rw [he]; abel,ha⟩

section
variable [Fintype K] [DecidableEq K]
variable (hs : F.Separable)

private def reachedConstant (c : Kˣ) : Lˣ :=
  Units.map (((algebraMap B L).comp (coverConstant (k := K))).toMonoidHom) c

omit [DecidableEq K] in
private theorem reachedConstant_div (c : Kˣ) :
    divisor (reachedConstant (F := F) (n := n) c) = 0 := by
  let f := (coverPrincipalFinsuppHom D).comp
    (Units.map (((algebraMap B L).comp (coverConstant (k := K))).toMonoidHom))
  let : Finite Kˣ := Finite.of_injective (fun z : Kˣ => (z : K)) Units.val_injective
  let : Fintype Kˣ := Fintype.ofFinite Kˣ
  have he := f.map_pow c (Fintype.card Kˣ)
  rw [pow_card_eq_one,map_one] at he
  have hz := congrArg Multiplicative.toAdd he.symm
  change Fintype.card Kˣ • Multiplicative.toAdd (f c) = 0 at hz
  exact (smul_eq_zero.mp hz).resolve_left Fintype.card_ne_zero

omit [DecidableEq K] in
/-- The issued polynomial orbit word only needs rescaling by its
literal nonzero normalization. Such scaling does not change its
principal divisor; the norm witness yields the same reached promise. -/
theorem reachedNormPromise_of_scaled_norm (W : V) (P : K[X]) (c : K)
    (b : Lˣ) (hb : (b : L) = algebraMap B L (algebraMap K[X] B P))
    (hOrbit : postNormPrefix D W q = divisor b) (a : Lˣ)
    (ha : Algebra.norm B (a : L) = algebraMap K[X] B (C c * P)) :
    ∃ (E₀ : V) (u : Lˣ), W = divisor u + (E₀ - deck E₀) ∧
      Algebra.norm B (u : L) = algebraMap K[X] B (C c * P) := by
  have hc : c ≠ 0 := by
    intro hz
    exact (Algebra.norm_ne_zero_iff.mpr a.ne_zero) (by rw [ha,hz,C_0,zero_mul,map_zero])
  let u := reachedConstant (F := F) (n := n) (Units.mk0 c hc)
  let bg := u*b
  have hbg : (bg : L) = algebraMap B L (algebraMap K[X] B (C c * P)) := by
    change (u : L) * (b : L) = _
    rw [hb,map_mul,map_mul]
    rfl
  have hdg : divisor bg = divisor b := by
    have H := congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom D).map_mul u b)
    change divisor (u*b) = divisor u + divisor b at H
    rw [H,reachedConstant_div D,zero_add]
  exact reachedNormPromise_of_norm D W _ bg (hOrbit.trans hdg.symm) hbg a ha

/-- After an actual rounded step, the next old-style N0 promise requires
only a norm witness for the target read from the reached dividend. In
particular, no second adapted-divisor search or witness is required. -/
theorem nextReachedNormPromise_of_norm (hq : ((q : ℕ) : K) ≠ 0) (hsp : F.Splits) (t : K) (ht : F.IsRoot t)
    (U : V) (h : Lˣ) (A : V) (hAf : ∀ j : Fin q, A (.inr j) = 0)
    (hA : U-divisor h = lam A) (a : Lˣ)
    (ha : Algebra.norm B (a : L) =
      nextNormTargetFromReached D hs hq t ht (postNormLift D hq (splitInfinity_primitive D) hs t ht U h)) :
    let W := postNormLift D hq (splitInfinity_primitive D) hs t ht U h
    let G := nextNormTargetFromReached D hs hq t ht W
    ∃ (E₀ : V) (a : Lˣ), W = divisor a + (E₀ - deck E₀) ∧ Algebra.norm B (a : L) = G := by
  dsimp only
  let ζ := splitInfinity_primitive D
  let Z := postNormOrbitMaximum D (U-divisor h)
  let r := (nextNormRoundingMultiplicity Z).toNat
  let W := postNormLift D hq ζ hs t ht U h
  let G := nextNormTargetFromReached D hs hq t ht W
  let j := nextNormBasePolynomial D Z
  let c := F.derivative.eval t ^ r / j.eval t
  let f := (X-C t : K[X])^r
  have hG : G = algebraMap K[X] B (C c * (j * f)) := by
    rw [show G = nextNormTarget D t U h from
      nextNormTargetFromReached_eq D hs hq t ht U h A hAf hA]
    change algebraMap K[X] B ((C c * j) * f) = algebraMap K[X] B (C c * (j * f))
    rw [mul_assoc]
  have ha' : Algebra.norm B (a : L) = G := ha
  have hG0 : G ≠ 0 := ha' ▸ (Algebra.norm_ne_zero_iff.mpr a.ne_zero)
  have hc : c ≠ 0 := by
    intro hz
    exact hG0 (by rw [hG,hz,C_0,zero_mul,map_zero])
  obtain ⟨b,hb,hW⟩ := nextNormRoundedOrbit_rawNorm D hs hq hsp t ht U h A hA
  let u := reachedConstant (F := F) (n := n) (Units.mk0 c hc)
  let bg := u*b
  have hbg : (bg : L) = algebraMap B L G := by
    change (u : L) * (b : L) = _
    rw [hb,hG,map_mul,map_mul]
    rfl
  have hdg : divisor bg = divisor b := by
    change divisor (u*b) = _
    have H := congrArg Multiplicative.toAdd ((coverPrincipalFinsuppHom D).map_mul u b)
    change divisor (u*b) = divisor u + divisor b at H
    rw [H,reachedConstant_div D,zero_add]
  exact reachedNormPromise_of_norm D W G bg (hW.trans hdg.symm) hbg a ha

/-- The issued first solver's actual returned pair supplies the prior
rounding identity. The next witness is for its own literal target. -/
theorem runFirstMarkPostNorm_nextPromise_of_norm {m : ℕ}
    (hq : ((q : ℕ) : K) ≠ 0) (port : RetainedScalarRootPort K q) (tp : Fin m → K)
    (hprod : F = ∏ j, (X-C (tp j))) (hp : (n+1).Prime)
    (i : F.roots.toFinset) (hd : 1 ≤ d) (ho : Odd q) (hsp : F.Splits)
    (initial : FirstMarkNormPromise D hs i)
    (p : FirstMarkRootedN4Result K L n m) (W : V)
    (hRun : runFirstMarkPostNorm D hs hq port tp hprod hp i = some (p,W))
    (hNorm : ∃ a : Lˣ, Algebra.norm B (a : L) =
      nextNormTargetFromReached D hs hq i.val (firstMarkReferenceRoot D i) W) :
    ∃ (E₀ : V) (a : Lˣ), W = divisor a + (E₀ - deck E₀) ∧
      Algebra.norm B (a : L) = nextNormTargetFromReached D hs hq i.val (firstMarkReferenceRoot D i) W := by
  obtain ⟨A,_,_,hAf,hA,hW,_,_,_⟩ :=
    runFirstMarkPostNorm_nextTarget_exact D hs hq port tp hprod hp i hd ho hsp initial p W hRun
  obtain ⟨a,ha⟩ := hNorm
  rw [hW] at ha ⊢
  exact nextReachedNormPromise_of_norm D hs hq hsp i.val (firstMarkReferenceRoot D i)
    (firstMarkReferenceDividend D hs i) p.unit A hAf hA a ha

end

end
end PrimeFieldFactorization.RiemannRoch
