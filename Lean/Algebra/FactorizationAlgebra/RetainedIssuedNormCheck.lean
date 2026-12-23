module

public import FactorizationAlgebra.RetainedIssuedPowerPreflight

/-! Validate the norm of the actual selected affine fraction before
the seal. Neither an independent norm witness nor another solve is
needed for a successful check. Refusal remains a separate outcome. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.IssuedNormCheck

open DenseN4Wrap (Block Fraction)
local notation "φ" => denseCertificatePolynomial

section Words

variable {K : Type} [Field K] [DecidableEq K] {n s u v : ℕ}

/-- Compare the two bounded words, extending coefficients by zero. -/
def sameWord (a : DenseMaskRow K u) (b : DenseMaskRow K v) : Bool :=
  (List.range (max u v)).all fun i => decide (denseCertificateRead a i = denseCertificateRead b i)

theorem sameWord_exact (a : DenseMaskRow K u) (b : DenseMaskRow K v) :
    sameWord a b = true ↔ φ a = φ b := by
  rw [sameWord,List.all_eq_true]
  constructor
  · intro H
    ext i
    simp only [denseCertificatePolynomial_coeff]
    by_cases hi : i < max u v
    · exact of_decide_eq_true (H i (List.mem_range.mpr hi))
    · have h₁ : ¬ i < u := fun h => hi (h.trans_le (le_max_left _ _))
      have h₂ : ¬ i < v := fun h => hi (h.trans_le (le_max_right _ _))
      simp [denseCertificateRead,h₁,h₂]
  · intro H i _
    have h := congrArg (fun (p : K[X]) => p.coeff i) H
    exact decide_eq_true (by simpa only [denseCertificatePolynomial_coeff] using h)

def normWord (f : DenseMaskRow K s) (ζ : K) (a : Block K (n+1)) :
    DenseMaskRow K (DenseN4Central.width a.width a.width s n) :=
  denseMaskFreeze (DenseN4Central.denominatorProduct f ζ a 0)

/-- Only the actual numerator, denominator and target enter. No
normalization, field division, or pointwise phase choice is made. -/
def check (f : DenseMaskRow K s) (ζ : K) (target : DenseMaskRow K v)
    (a : Fraction K (n+1)) : Bool :=
  let den := normWord f ζ a.den
  let num := normWord f ζ a.num
  !sameWord den (Fin.elim0 : DenseMaskRow K 0) &&
    sameWord num (DenseRefreshMod.convolution target den)

theorem check_words (f : DenseMaskRow K s) (ζ : K) (target : DenseMaskRow K v)
    (a : Fraction K (n+1)) :
    check f ζ target a = true ↔
      φ (normWord f ζ a.den) ≠ 0 ∧ φ (normWord f ζ a.num) = φ target * φ (normWord f ζ a.den) := by
  have hz : φ (Fin.elim0 : DenseMaskRow K 0) = 0 := by simp [denseCertificatePolynomial]
  change (!sameWord (normWord f ζ a.den) (Fin.elim0 : DenseMaskRow K 0) &&
    sameWord (normWord f ζ a.num) (DenseRefreshMod.convolution target (normWord f ζ a.den))) = true ↔ _
  rw [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,sameWord_exact,sameWord_exact,
    DenseRefreshMod.convolution_exact,hz]

end Words

noncomputable section Sound

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s v : ℕ}
local notation "Q" => (n+1)
local notation "L" => CoverFunctionField F Q
local notation "G" => algebraMap K[X] (RatFunc K)
local notation "read" => DenseN4Wrap.read (F := F)
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : K) ≠ 0)

include hs hq in
theorem check_exact (f : DenseMaskRow K s) (hf : φ f = F) (target : DenseMaskRow K v)
    (a : Fraction K Q) :
    check f D.zeta target a = true ↔
      read a.den ≠ 0 ∧ Algebra.norm (RatFunc K) (read a.num / read a.den) = G (φ target) := by
  have hNorm (b : Block K Q) :
      G (φ (normWord f D.zeta b)) = Algebra.norm (RatFunc K) (read b) := by
    have hw : normWord f D.zeta b = DenseN4Central.denominatorProduct f D.zeta b 0 :=
      funext (denseMaskFreeze_apply _)
    rw [hw]
    exact DenseN4Central.norm_read D hs hq f hf b
  rw [check_words]
  have he := RatFunc.algebraMap_injective K
  have hDen : φ (normWord f D.zeta a.den) ≠ 0 ↔ read a.den ≠ 0 := by
    rw [← map_ne_zero_iff G he,hNorm,Algebra.norm_ne_zero_iff]
  have hQuot : Algebra.norm (RatFunc K) (read a.num / read a.den) =
      Algebra.norm (RatFunc K) (read a.num) / Algebra.norm (RatFunc K) (read a.den) := by
    rw [div_eq_mul_inv,map_mul,Algebra.norm_inv,div_eq_mul_inv]
  constructor
  · rintro ⟨hd,hcross⟩
    refine ⟨hDen.mp hd,?_⟩
    rw [hQuot,← hNorm,← hNorm,hcross,map_mul,mul_div_cancel_right₀ _ ((map_ne_zero_iff G he).mpr hd)]
  · rintro ⟨hd,hN⟩
    refine ⟨hDen.mpr hd,he ?_⟩
    rw [map_mul,hNorm,hNorm]
    rw [hQuot] at hN
    exact (div_eq_iff (Algebra.norm_ne_zero_iff.mpr hd)).mp hN

include hs hq in
/-- The witness is literally the readback of that affine pair. -/
theorem checked_unit (f : DenseMaskRow K s) (hf : φ f = F) (target : DenseMaskRow K v)
    (hG : φ target ≠ 0) (a : Fraction K Q) (hc : check f D.zeta target a = true) :
    ∃ b : Lˣ, (b : L) = read a.num / read a.den ∧
      Algebra.norm (RatFunc K) (b : L) = G (φ target) := by
  obtain ⟨_,hn⟩ := (check_exact D hs hq f hf target a).mp hc
  have h : read a.num / read a.den ≠ 0 := by
    apply (Algebra.norm_ne_zero_iff (R := RatFunc K)).mp
    rw [hn]
    exact (map_ne_zero_iff G (RatFunc.algebraMap_injective K)).mpr hG
  exact ⟨Units.mk0 _ h,rfl,hn⟩

end Sound

section Receive

open MountedOwnerTraverse (Captured Reply)

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n s a m : ℕ}
local notation "Q" => (n+1)
local notation "Sh" => Fin Q

/-- Only selected raw fractions are checked. Early factor and empty
tags stay unchanged; a failed check reports its actual owner index. -/
def verify (f : DenseMaskRow K s) (ζ : K) (source : Fin a → Captured K Q) (shift : Sh → ℕ)
    (r : Reply K n s a F source shift) : Fin a ⊕ Reply K n s a F source shift :=
  match r with
  | .continued _ _ _ data =>
    match (List.finRange a).findSome? fun i =>
      if check f ζ (source i).target (data i).2.1 then none else some i with
    | none => .inr r
    | some i => .inl i
  | _ => .inr r

theorem verify_continued (f : DenseMaskRow K s) (ζ : K) (source : Fin a → Captured K Q)
    (shift : Sh → ℕ) (w : (Fin Q × Fin Q) → ℕ) (free checks : ℕ)
    (data : ∀ i : Fin a, MountedOwnerWrap.Received K n s (source i).v F w shift) :
    verify f ζ source shift (.continued w free checks data) = .inr (.continued w free checks data) ↔
      ∀ i, check f ζ (source i).target (data i).2.1 = true := by
  unfold verify
  let S := (List.finRange a).findSome? fun i =>
    if check f ζ (source i).target (data i).2.1 then none else some i
  have he : S = none ↔ ∀ i, check f ζ (source i).target (data i).2.1 = true := by
    change (List.finRange a).findSome? (fun i =>
      if check f ζ (source i).target (data i).2.1 then none else some i) = none ↔ _
    rw [List.findSome?_eq_none_iff]
    constructor
    · intro h i
      simpa only [ite_eq_left_iff,Option.some_ne_none,imp_false,not_not] using h i (List.mem_finRange i)
    · intro h i _
      simp [h i]
  rw [← he]
  change ((match S with
    | none => Sum.inr (.continued w free checks data : Reply K n s a F source shift)
    | some i => Sum.inl i) = _) ↔ _
  cases S <;> simp

/-- A successful check keeps the exact old observation. In particular
the caller need not supply a second checked/unchecked pair of replies. -/
theorem verify_keeps (f : DenseMaskRow K s) (ζ : K) (source : Fin a → Captured K Q)
    (shift : Sh → ℕ) {seen accepted : Reply K n s a F source shift}
    (h : verify f ζ source shift seen = .inr accepted) : seen = accepted := by
  cases seen with
  | widthSplit | rank | homogenizer | empty => exact Sum.inr.inj h
  | continued w j checks data =>
    cases he : (List.finRange a).findSome? (fun i =>
        if check f ζ (source i).target (data i).2.1 then none else some i) with
    | none => exact Sum.inr.inj (by simpa only [verify,he] using h)
    | some i =>
      have H : Sum.inl i = Sum.inr accepted := by simpa only [verify,he] using h
      cases H

/-- Observe the unchanged receiver once; a norm refusal is neither
an early split, nor the old empty result, nor an absent receiver. -/
noncomputable def run (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (owner : Fin a → K) (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (start : Fin a)
    (source : Fin a → Captured K Q) (shift : Sh → ℕ) :
    Option (Fin a ⊕ Reply K n s a F source shift) :=
  (MountedOwnerTraverse.run F hn f ζ owner inputs start source shift).map (verify f ζ source shift)

/-- The sole accepted observation determines both the original reply
and every check on its own raw fraction. No old evaluation is an input. -/
theorem run_of_observed_continued (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K)
    (owner : Fin a → K) (inputs : Fin a → DenseReducedN4Leading.Input K Q m s) (start : Fin a)
    (source : Fin a → Captured K Q) (shift : Sh → ℕ) (w : (Fin Q × Fin Q) → ℕ) (free checks : ℕ)
    (data : ∀ i : Fin a, MountedOwnerWrap.Received K n s (source i).v F w shift) :
    run F hn f ζ owner inputs start source shift = some (.inr (.continued w free checks data)) ↔
      MountedOwnerTraverse.run F hn f ζ owner inputs start source shift = some (.continued w free checks data) ∧
      ∀ i, check f ζ (source i).target (data i).2.1 = true := by
  constructor
  · intro h
    obtain ⟨observed,hObserved,hCheck⟩ := Option.map_eq_some_iff.mp h
    have H := verify_keeps f ζ source shift hCheck
    subst observed
    exact ⟨hObserved,(verify_continued f ζ source shift w free checks data).mp hCheck⟩
  · rintro ⟨hObserved,hCheck⟩
    rw [run,hObserved,Option.map_some,Option.some_inj]
    exact (verify_continued f ζ source shift w free checks data).mpr hCheck

end Receive

section Issued

open PrimaryReachedOwner (Tower Old Next scalar)
open FinishedFieldHandoff (Finished mapWord)
open PrimaryReachedDrive (Issued Returned)
open MountedOwnerTraverse (Captured)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell d s m : ℕ}
variable (T : Tower K₀ p n ell)
local notation "KK" => Next T
local notation "Q" => (n+1)
variable [DecidableEq (Next T)]
variable {F : (Next T)[X]}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc (Next T)) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (hq : ((n+1 : ℕ) : Next T) ≠ 0)
local notation "L" => CoverFunctionField F Q
local notation "G" => algebraMap (Next T)[X] (RatFunc (Next T))
local notation "read" => DenseN4Wrap.read (F := F)

/-- A checked literal affine word fills the missing norm field on
the actual issuance, and gives its original adapted N0 promise. -/
theorem returned_of_checked {u : ℕ} (b : Finished (Old T) Q u s)
    (hf : φ (mapWord (scalar T) b.cover) = F) (ht : F.IsRoot (scalar T b.selected))
    (W : SplitCoverDivisor F Q) (tp : Fin m → KK) (I : Issued T D hs hq b W tp)
    (a : Fraction KK Q) (ha : check (mapWord (scalar T) b.cover) D.zeta I.target a = true) :
    ∃ (v : Lˣ) (R : Returned T D hs hq b W tp),
      (v : L) = read a.num / read a.den ∧
      Algebra.norm (RatFunc KK) (v : L) = G (φ I.target) ∧ R.toIssued = I ∧
      ∃ (E₀ : SplitCoverDivisor F Q) (z : Lˣ),
        W = coverPrincipalFinsupp D z + (E₀-coverPrincipalFinsuppDeck D E₀) ∧
        Algebra.norm (RatFunc KK) (z : L) = G (φ I.target) := by
  let t := scalar T b.selected
  let j := I.geom.map (scalar T)
  have hj : j.eval t ≠ 0 := by
    change (I.geom.map (scalar T)).eval (scalar T b.selected) ≠ 0
    rw [eval_map_apply]
    exact (_root_.map_ne_zero (scalar T)).mpr I.geometry.offmark
  have H := ReachedScalarAuth.issued_formula T b hf I.geom I.target I.normalizedTarget
  have hG : φ I.target ≠ 0 :=
    ReachedWindowNorm.formula_ne_zero I.target hs t ht b.r j hj H
  obtain ⟨v,hv,hn⟩ := checked_unit D hs hq (mapWord (scalar T) b.cover) hf I.target hG a ha
  exact ⟨v,⟨I,⟨v,hn⟩⟩,hv,hn,rfl,
    PrimaryReachedFrame.issued_promise T D hs hq b W I.geom I.geometry I.target I.normalizedTarget v hn⟩

set_option maxHeartbeats 850000 in
/-- Consume the one accepted observation of the selected owner's
actual pre-seal fraction, its carried cover, and its captured target.
No second receiver observation; geometry and phase are unchanged. -/
theorem continued_issued_at (hn : 1 < Q)
    (tp : Fin m → KK) (inputs : Fin m → DenseReducedN4Leading.Input KK Q m s) (start : Fin m)
    (source : Fin m → Captured KK Q) (shift : Fin Q → ℕ)
    (w : (Fin Q × Fin Q) → ℕ) (free checks : ℕ)
    (data : ∀ i : Fin m, MountedOwnerWrap.Received KK n s (source i).v F w shift)
    (i : Fin m) {u : ℕ} (b : Finished (Old T) Q u s)
    (hf : φ (mapWord (scalar T) b.cover) = F) (ht : F.IsRoot (scalar T b.selected))
    (W : SplitCoverDivisor F Q) (I : Issued T D hs hq b W tp)
    (hSame : source i = ⟨u,_,I.out,I.target⟩)
    (hAccepted : run F hn (mapWord (scalar T) b.cover) D.zeta tp inputs start source shift =
      some (.inr (.continued w free checks data))) :
    let a := (data i).2.1
    ∃ (v : Lˣ) (R : Returned T D hs hq b W tp),
      (v : L) = read a.num / read a.den ∧
      Algebra.norm (RatFunc KK) (v : L) = G (φ I.target) ∧ R.toIssued = I ∧
      ∃ (E₀ : SplitCoverDivisor F Q) (z : Lˣ),
        W = coverPrincipalFinsupp D z + (E₀-coverPrincipalFinsuppDeck D E₀) ∧
        Algebra.norm (RatFunc KK) (z : L) = G (φ I.target) := by
  let a := (data i).2.1
  let f := mapWord (scalar T) b.cover
  have H := (run_of_observed_continued F hn f D.zeta tp inputs start source shift
    w free checks data).mp hAccepted
  have h := H.2 i
  change check f D.zeta (source i).target a = true at h
  rw [hSame] at h
  exact returned_of_checked T D hs hq b hf ht W tp I a h

end Issued
end PrimeFieldFactorization.RiemannRoch.IssuedNormCheck
