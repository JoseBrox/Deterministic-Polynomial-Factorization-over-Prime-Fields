import FactorizationAlgebra.ConductorHomogeneousNonpower
import Mathlib.RingTheory.Frobenius

namespace PrimeFieldFactorization.ConductorLocalizedRatio

open ConductorCMOrder ConductorPrincipalWords ConductorReducedForm ConductorSplitSite
  ConductorResidueIdeal ConductorLocalQuotient ConductorFixedAssembly ConductorAffineRadicand
  ConductorFinalSeparator ConductorWitnessTransfer QuadraticConductorBatch
open scoped NumberField BigOperators

noncomputable section

variable {a : Nat} [Fact a.Prime]

/-- Proof-only common numerator in the full CM integer ring. This uses
exactly the packed scan's signed-factor convention, not a second choice
of generator or an executable preparation step. -/
def numerator (ha : 3 < a) : Fixed → 𝓞 (RawCM a)
  | [] => 1
  | x :: xs => decode a ha (factorWords (wT a) x).1 ^ x.2.natAbs * numerator ha xs

def denominator (ha : 3 < a) (xs : Fixed) : 𝓞 (RawCM a) :=
  conjIntegers a (numerator ha xs)

omit [Fact a.Prime] in
private theorem conjugate_first (x : IntPair × Int) :
    conjugateWord (wT a) (factorWords (wT a) x).1 = (factorWords (wT a) x).2 := by
  unfold factorWords
  split
  · rcases x with ⟨⟨u,v⟩,e⟩
    apply Prod.ext
    · simp only [conjugateWord]
      ring
    · simp [conjugateWord]
  · rfl

private theorem denominator_cons (ha : 3 < a) (x : IntPair × Int) (xs : Fixed) :
    denominator ha (x::xs) =
      decode a ha (factorWords (wT a) x).2 ^ x.2.natAbs * denominator ha xs := by
  rw [denominator,numerator,map_mul,map_pow,conjIntegers_decode ha,conjugate_first]
  rfl

private theorem factor_ratio (ha : 3 < a) (x : IntPair × Int) :
    wordRatio ha x.1 ^ x.2 =
      (decode a ha (factorWords (wT a) x).1 : RawCM a)^x.2.natAbs /
        (decode a ha (factorWords (wT a) x).2 : RawCM a)^x.2.natAbs := by
  unfold factorWords wordRatio
  split
  · rename_i h
    obtain ⟨n,he⟩ := Int.exists_eq_neg_ofNat h.le
    simp only [decode_conjugate a ha,he,Int.natAbs_neg,Int.natAbs_natCast,zpow_neg,
      zpow_natCast,div_pow,inv_div]
  · rename_i h
    obtain ⟨n,he⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ x.2)
    simp only [decode_conjugate a ha,he,Int.natAbs_natCast,zpow_natCast,div_pow]

/-- The same global norm-one word has the displayed integral numerator
and its actual conjugate denominator, before any site is picked. -/
theorem global_fraction (ha : 3 < a) (xs : Fixed) :
    globalBeta ha xs = (numerator ha xs : RawCM a) / (denominator ha xs : RawCM a) := by
  induction xs with
  | nil => simp [globalBeta,numerator,denominator]
  | cons x xs ih =>
    change wordRatio ha x.1 ^ x.2 * globalBeta ha xs =
      (algebraMap (𝓞 (RawCM a)) (RawCM a)) (numerator ha (x::xs)) /
      (algebraMap (𝓞 (RawCM a)) (RawCM a)) (denominator ha (x::xs))
    rw [numerator,denominator_cons,map_mul,map_mul,map_pow,map_pow,← div_mul_div_comm]
    exact congrArg₂ (· * ·) (factor_ratio ha x) ih

variable {q : Nat} [Fact q.Prime]

/-- Reduction of each proof-only factor is ordinary scalar evaluation
at the original left coordinate. -/
theorem numerator_reduce (ha : 3 < a) (s : Site q (wT a) (wN a)) (xs : Fixed) :
    reduceCMAt ha s (numerator ha xs) = evalFixed q (wT a) s.left xs := by
  induction xs with
  | nil => simp [numerator,evalFixed]
  | cons x xs ih =>
    rw [numerator,map_mul,map_pow,reduceCMAt_decode,ih]
    rfl

theorem denominator_reduce (ha : 3 < a) (s : Site q (wT a) (wN a)) (xs : Fixed) :
    reduceCMAt ha s (denominator ha xs) = evalFixed q (wT a) s.right xs := by
  have hc := congrArg Prod.fst (reductions_conjugate ha s (numerator ha xs))
  change reduceCMAt ha s (denominator ha xs) = reduceCMAt ha (opposite s) (numerator ha xs) at hc
  exact hc.trans (numerator_reduce ha (opposite s) xs)

local instance site_isPrime (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    (cmSiteIdeal ha s).IsPrime := cmSiteIdeal_isPrime ha s

/-- Localization at precisely the residue kernel that fixes the
orientation, not at an unspecified prime over the rational address. -/
abbrev SiteLoc (ha : 3 < a) (s : Site q (wT a) (wN a)) :=
  Localization.AtPrime (cmSiteIdeal ha s)

def localField (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    SiteLoc ha s →+* RawCM a :=
  IsLocalization.lift (M := (cmSiteIdeal ha s).primeCompl)
    (g := algebraMap (𝓞 (RawCM a)) (RawCM a)) (fun d => isUnit_iff_ne_zero.mpr (by
      intro hz
      have h0 := NumberField.RingOfIntegers.coe_eq_zero_iff.mp hz
      exact (Ideal.mem_primeCompl_iff.mp d.2) (h0.symm ▸ (cmSiteIdeal ha s).zero_mem)))

def localReduce (ha : 3 < a) (s : Site q (wT a) (wN a)) :
    SiteLoc ha s →+* ZMod q :=
  IsLocalization.lift (M := (cmSiteIdeal ha s).primeCompl)
    (g := reduceCMAt ha s) (fun d => isUnit_iff_ne_zero.mpr (by
      intro hz
      have hD (x : 𝓞 (RawCM a)) (hx : reduceCMAt ha s x = 0) : x ∈ cmSiteIdeal ha s := by
        rw [cmSiteIdeal_eq_kernel]
        exact RingHom.mem_ker.mpr hx
      exact (Ideal.mem_primeCompl_iff.mp d.2) (hD d hz)))

private theorem num_den_nonzero (ha : 3 < a) (s : Site q (wT a) (wN a)) (xs : Fixed)
    (h : OffSupports (wT a) (wN a) xs q) :
    reduceCMAt ha s (numerator ha xs) ≠ 0 ∧ reduceCMAt ha s (denominator ha xs) ≠ 0 := by
  rw [numerator_reduce, denominator_reduce]
  exact supported_nonzero s xs h

private theorem outside_site (ha : 3 < a) (s : Site q (wT a) (wN a))
    (x : 𝓞 (RawCM a)) (h : reduceCMAt ha s x ≠ 0) : x ∉ cmSiteIdeal ha s := by
  rw [cmSiteIdeal_eq_kernel]
  exact fun hx => h (RingHom.mem_ker.mp hx)

def localizedBeta (ha : 3 < a) (s : Site q (wT a) (wN a)) (xs : Fixed)
    (h : OffSupports (wT a) (wN a) xs q) : SiteLoc ha s :=
  IsLocalization.mk' (SiteLoc ha s) (numerator ha xs)
    (⟨denominator ha xs, Ideal.mem_primeCompl_iff.mpr
      (outside_site ha s _ (num_den_nonzero ha s xs h).2)⟩ : (cmSiteIdeal ha s).primeCompl)

/-- The scan's unchanged whole-word guard certifies that both integral
components are units in the same oriented localization. -/
theorem numerator_denominator_units (ha : 3 < a) (s : Site q (wT a) (wN a))
    (xs : Fixed) (h : OffSupports (wT a) (wN a) xs q) :
    IsUnit (algebraMap (𝓞 (RawCM a)) (SiteLoc ha s) (numerator ha xs)) ∧
      IsUnit (algebraMap (𝓞 (RawCM a)) (SiteLoc ha s) (denominator ha xs)) := by
  obtain ⟨hn,hd⟩ := num_den_nonzero ha s xs h
  exact ⟨IsLocalization.map_units (SiteLoc ha s)
      (⟨_,Ideal.mem_primeCompl_iff.mpr (outside_site ha s _ hn)⟩ : (cmSiteIdeal ha s).primeCompl),
    IsLocalization.map_units (SiteLoc ha s)
      (⟨_,Ideal.mem_primeCompl_iff.mpr (outside_site ha s _ hd)⟩ : (cmSiteIdeal ha s).primeCompl)⟩

private theorem lift_fraction {F : Type*} [Field F] (ha : 3 < a) (s : Site q (wT a) (wN a))
    (g : 𝓞 (RawCM a) →+* F) (hg : ∀ d : (cmSiteIdeal ha s).primeCompl, IsUnit (g d))
    (n : 𝓞 (RawCM a)) (d : (cmSiteIdeal ha s).primeCompl) :
    IsLocalization.lift (S := SiteLoc ha s) hg (IsLocalization.mk' (SiteLoc ha s) n d) =
      g n / g d := by
  apply (IsLocalization.lift_mk'_spec hg n (g n/g d) d).mpr
  rw [mul_comm,div_mul_cancel₀ _ (hg d).ne_zero]

/-- The chosen local element embeds as the exact global beta and is a
unit. Both units follow from the reference prepass's whole-word guard. -/
theorem localized_beta_field (ha : 3 < a) (s : Site q (wT a) (wN a)) (xs : Fixed)
    (h : OffSupports (wT a) (wN a) xs q) :
    localField ha s (localizedBeta ha s xs h) = globalBeta ha xs ∧
      IsUnit (localizedBeta ha s xs h) := by
  constructor
  · rw [global_fraction]
    unfold localField localizedBeta
    rw [lift_fraction (F := RawCM a)]
  · unfold localizedBeta
    apply (IsLocalization.AtPrime.isUnit_mk'_iff (SiteLoc ha s) (cmSiteIdeal ha s) _ _).mpr
    exact Ideal.mem_primeCompl_iff.mpr (outside_site ha s _ (num_den_nonzero ha s xs h).1)

theorem localized_beta_ratio (ha : 3 < a) (s : Site q (wT a) (wN a)) (xs : Fixed)
    (h : OffSupports (wT a) (wN a) xs q) :
    localReduce ha s (localizedBeta ha s xs h) =
      evalFixed q (wT a) s.left xs / evalFixed q (wT a) s.right xs := by
  unfold localReduce localizedBeta
  rw [lift_fraction (F := ZMod q)]
  exact congrArg₂ (· / ·) (numerator_reduce ha s xs) (denominator_reduce ha s xs)

theorem localized_prepared_ratio (ha : 3 < a) (s : Site q (wT a) (wN a))
    (rows : List (PrincipalWord a)) (h : OffSupports (wT a) (wN a) (prepare a rows) q) :
    localReduce ha s (localizedBeta ha s (prepare a rows) h) = actualRatio ha s rows :=
  (localized_beta_ratio ha s (prepare a rows) h).trans (actualRatio_eq_prepared ha s rows)

theorem localized_literal_symbol (ha : 3 < a) (s : Site q (wT a) (wN a)) (xs : Fixed)
    (h : OffSupports (wT a) (wN a) xs q) (r : Nat) :
    (localReduce ha s (localizedBeta ha s xs h))^((q-1)/r) = literalSymbol s r xs := by
  rw [localized_beta_ratio]
  rfl

open NumberField (RingOfIntegers)

/-- Clear the fixed literal denominator before using an integral
arithmetic Frobenius. The scaled radical has exactly the stated
integral relation; no existence of a radical or of a place is inferred. -/
theorem integral_cleared_radical {F : Type*} [Field F] (ha : 3 < a)
    (s : Site q (wT a) (wN a)) (xs : Fixed) (h : OffSupports (wT a) (wN a) xs q)
    (r : Nat) (hr : 0 < r) (i : RawCM a →+* F) (α : F)
    (hα : α^r = i (globalBeta ha xs)) :
    ∃ θ : 𝓞 F, (θ : F) = i (denominator ha xs : RawCM a) * α ∧
      θ^r = RingOfIntegers.mapRingHom i (numerator ha xs) *
        (RingOfIntegers.mapRingHom i (denominator ha xs))^(r-1) := by
  let D := denominator ha xs
  let N := numerator ha xs
  have hD0 : D ≠ 0 := by
    intro hz
    exact (num_den_nonzero ha s xs h).2 (by rw [show denominator ha xs = 0 from hz,map_zero])
  have hd : i (D : RawCM a) ≠ 0 := by
    intro he
    exact hD0 (RingOfIntegers.coe_injective (i.injective (by simpa using he)))
  have hp : (i (D : RawCM a)*α)^r = i (N : RawCM a) * (i (D : RawCM a))^(r-1) := by
    rw [mul_pow,hα,global_fraction,map_div₀]
    change (i (D : RawCM a))^r * (i (N : RawCM a)/i (D : RawCM a)) = _
    have hex : (i (D : RawCM a))^r = (i (D : RawCM a))^(r-1) * i (D : RawCM a) := by
      conv_lhs => rw [show r=r-1+1 by omega, pow_succ]
    rw [hex,mul_assoc,mul_comm (i (D : RawCM a)),div_mul_cancel₀ _ hd,mul_comm]
  let n₀ := RingOfIntegers.mapRingHom i N
  let d₀ := RingOfIntegers.mapRingHom i D
  have hInt : IsIntegral ℤ ((i (D : RawCM a)*α)^r) := hp.symm ▸
    (n₀.isIntegral_coe.mul (d₀.isIntegral_coe.pow _))
  let θ : 𝓞 F := ⟨i (D : RawCM a)*α, IsIntegral.of_pow hr hInt⟩
  refine ⟨θ,rfl,?_⟩
  apply RingOfIntegers.coe_injective
  exact hp

attribute [local instance] Ideal.Quotient.field

/-- Pointwise arithmetic Frobenius at a supplied unramified degree-one
place, on the radical of the same literal packet. The embedding
compatibility fixes the orientation; it is not a root-selection oracle. -/
theorem arithmetic_frobenius_ratio {R F : Type*} [CommRing R] [Field F]
    [Algebra R (𝓞 F)] (Q : Ideal (𝓞 F)) [Q.IsMaximal] [Algebra.IsUnramifiedAt R Q]
    (φ : 𝓞 F →ₐ[R] 𝓞 F) (hφ : φ.IsArithFrobAt Q)
    (hDegree : Nat.card (R ⧸ Q.under R) = q)
    (ha : 3 < a) (s : Site q (wT a) (wN a)) (xs : Fixed)
    (h : OffSupports (wT a) (wN a) xs q) (r : Nat) (hr : 0 < r) (hDiv : r ∣ q-1)
    (i : RawCM a →+* F) (α : F) (hα : α^r = i (globalBeta ha xs))
    (j : ZMod q →+* (𝓞 F ⧸ Q))
    (hOrientation : (Ideal.Quotient.mk Q).comp (RingOfIntegers.mapRingHom i) =
      j.comp (reduceCMAt ha s)) :
    ∃ θ : 𝓞 F, (θ : F) = i (denominator ha xs : RawCM a) * α ∧
      Ideal.Quotient.mk Q θ ≠ 0 ∧
      Ideal.Quotient.mk Q (φ θ) / Ideal.Quotient.mk Q θ = j (literalSymbol s r xs) := by
  obtain ⟨θ,hθ,hRoot⟩ := integral_cleared_radical ha s xs h r hr i α hα
  let ρ := Ideal.Quotient.mk Q
  let d : 𝓞 F ⧸ Q := j (reduceCMAt ha s (denominator ha xs))
  let n : 𝓞 F ⧸ Q := j (reduceCMAt ha s (numerator ha xs))
  let t : 𝓞 F ⧸ Q := ρ θ
  obtain ⟨hn₀,hd₀⟩ := num_den_nonzero ha s xs h
  have hd : d ≠ 0 := (map_ne_zero j).2 hd₀
  have hn : n ≠ 0 := (map_ne_zero j).2 hn₀
  have hc (z : 𝓞 (RawCM a)) : ρ (RingOfIntegers.mapRingHom i z) = j (reduceCMAt ha s z) :=
    DFunLike.congr_fun hOrientation z
  have ht : t^r = n*d^(r-1) := by
    change ρ θ ^ r = n*d^(r-1)
    rw [← map_pow,hRoot,map_mul,map_pow,hc,hc]
  have ht0 : t ≠ 0 := by
    intro hz
    rw [hz,zero_pow hr.ne'] at ht
    exact mul_ne_zero hn (pow_ne_zero _ hd) ht.symm
  have hdq : d^(q-1) = 1 := by
    change j (reduceCMAt ha s (denominator ha xs))^(q-1) = 1
    rw [← map_pow,ZMod.pow_card_sub_one_eq_one hd₀,map_one]
  have hdp : d^r = d^(r-1)*d := by
    conv_lhs => rw [show r=r-1+1 by omega, pow_succ]
  have htd : (t/d)^r = n/d := by
    rw [div_pow,ht,hdp,mul_comm (d^(r-1)) d,mul_div_mul_right _ _ (pow_ne_zero _ hd)]
  have hDeg : q-1+1=q := by have hp := (Fact.out : Nat.Prime q).pos; omega
  have hF : ρ (φ θ)/t = t^(q-1) := by
    have hh := hφ.mk_apply θ
    change ρ (φ θ) = t ^ Nat.card (R ⧸ Q.under R) at hh
    calc
      ρ (φ θ)/t = t^q / t := by rw [hh,hDegree]
      _ = t^(q-1) := by nth_rw 1 [← hDeg]; rw [pow_succ,mul_div_cancel_right₀ _ ht0]
  have hm : r*((q-1)/r)=q-1 := by
    rw [Nat.mul_comm,Nat.div_mul_cancel hDiv]
  refine ⟨θ,hθ,ht0,?_⟩
  change ρ (φ θ)/t = j (literalSymbol s r xs)
  calc
    ρ (φ θ)/t = t^(q-1) := hF
    _ = (t/d)^(q-1) := by rw [div_pow,hdq,div_one]
    _ = ((t/d)^r)^((q-1)/r) := by rw [← pow_mul,hm]
    _ = (n/d)^((q-1)/r) := by rw [htd]
    _ = j (literalSymbol s r xs) := by
      unfold literalSymbol
      rw [map_pow,map_div₀,← numerator_reduce ha s xs,← denominator_reduce ha s xs]

/-- If the supplied arithmetic Frobenius acts on the actual extension
field and fixes the embedded base, its Kummer multiplier on the
*original* radical has exactly the selected scan's symbol as residue.
A nontrivial multiplier stays nontrivial in this residue field. -/
theorem arithmetic_frobenius_multiplier {R F : Type*} [CommRing R] [Field F]
    [Algebra R (𝓞 F)] (Q : Ideal (𝓞 F)) [Q.IsMaximal] [Algebra.IsUnramifiedAt R Q]
    (φ : 𝓞 F →ₐ[R] 𝓞 F) (hφ : φ.IsArithFrobAt Q)
    (hDegree : Nat.card (R ⧸ Q.under R) = q)
    (ha : 3 < a) (s : Site q (wT a) (wN a)) (xs : Fixed)
    (h : OffSupports (wT a) (wN a) xs q) (r : Nat) (hr : 0 < r) (hDiv : r ∣ q-1)
    (i : RawCM a →+* F) (α : F) (hα : α^r = i (globalBeta ha xs))
    (j : ZMod q →+* (𝓞 F ⧸ Q))
    (hOrientation : (Ideal.Quotient.mk Q).comp (RingOfIntegers.mapRingHom i) =
      j.comp (reduceCMAt ha s))
    (σ : F →+* F) (hσ : ∀ t : 𝓞 F, (φ t : F) = σ (t : F)) (hFix : σ.comp i = i) :
    ∃ ζ : 𝓞 F, (ζ : F) = σ α / α ∧ ζ^r = 1 ∧
      Ideal.Quotient.mk Q ζ = j (literalSymbol s r xs) ∧
      (ζ ≠ 1 → literalSymbol s r xs ≠ 1) := by
  obtain ⟨θ,hθ,ht0,hF⟩ :=
    arithmetic_frobenius_ratio Q φ hφ hDegree ha s xs h r hr hDiv i α hα j hOrientation
  have hα0 : α ≠ 0 := by
    intro hz
    have hθF : (θ : F) = 0 := by rw [hθ,hz,mul_zero]
    have hθZ := RingOfIntegers.coe_eq_zero_iff.mp hθF
    exact ht0 (by rw [hθZ,map_zero])
  have fix (x : RawCM a) : σ (i x) = i x := DFunLike.congr_fun hFix x
  have hζr : (σ α/α)^r = 1 := by
    rw [div_pow,← map_pow σ,hα,fix,div_self]
    rw [← hα]
    exact pow_ne_zero _ hα0
  let ζ : 𝓞 F := ⟨σ α/α,IsIntegral.of_pow hr (hζr.symm ▸ isIntegral_one)⟩
  have hPower : ζ^r = 1 := RingOfIntegers.coe_injective hζr
  have hMul : φ θ = ζ*θ := by
    apply RingOfIntegers.coe_injective
    change (φ θ : F) = (σ α/α)*(θ:F)
    rw [hσ,hθ,map_mul,fix,mul_left_comm (σ α/α),div_mul_cancel₀ _ hα0]
  have hResidue : Ideal.Quotient.mk Q ζ = j (literalSymbol s r xs) := by
    rw [hMul,map_mul,mul_div_cancel_right₀ _ ht0] at hF
    exact hF
  refine ⟨ζ,rfl,hPower,hResidue,?_⟩
  intro hNonzero hWrong
  have hOne : Ideal.Quotient.mk Q ζ = 1 := hResidue.trans (by rw [hWrong,map_one])
  have hSum : ∑ k ∈ Finset.range r, ζ^k = 0 := by
    have hh := geom_sum_mul ζ r
    rw [hPower,sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hNonzero)
  have he := congrArg (Ideal.Quotient.mk Q) hSum
  rw [map_sum] at he
  simp only [map_pow,hOne,one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,map_zero] at he
  have hrlt : r < q := by
    have hq := (Fact.out : Nat.Prime q).two_le
    exact (Nat.le_of_dvd (by omega) hDiv).trans_lt (by omega)
  have hrNZ : (r : ZMod q) ≠ 0 := by
    intro hh
    have hm := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff r q).mp hh)
    rw [Nat.mod_eq_of_lt hrlt] at hm
    omega
  exact (map_ne_zero j).2 hrNZ (by simpa only [map_natCast] using he)

end

end PrimeFieldFactorization.ConductorLocalizedRatio
