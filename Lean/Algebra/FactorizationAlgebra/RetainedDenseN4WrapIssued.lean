module

public import FactorizationAlgebra.RetainedDenseN4Wrap

/-! Read the selected field word from the actual bounded solve. The
cyclic power uses that word's dense multipliers; its output need only
cross-multiply to the issued N4 unit, not match a normalized fraction. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseN4Wrap

noncomputable section

section Central
variable {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ}
variable (σ : L ≃ₐ[k] L) (G : k)
local notation "Ix" => Fin (n+1)
local notation "e" => algebraMap k L

theorem shift_scale (z : Ix → L) (μ : k) :
    n4CoeffShift σ G (fun j => e μ * z j) = fun j => e μ * n4CoeffShift σ G z j := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · change e G * σ (e μ * z (Fin.last n)) = e μ * (e G * σ (z (Fin.last n)))
    rw [map_mul,AlgEquiv.commutes]
    ring
  · change σ (e μ * z i.castSucc) = e μ * σ (z i.castSucc)
    rw [map_mul,AlgEquiv.commutes]

theorem shift_iterate_scale (z : Ix → L) (μ : k) (t : ℕ) :
    (n4CoeffShift σ G)^[t] (fun j => e μ * z j) =
      fun j => e μ * (n4CoeffShift σ G)^[t] z j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,shift_scale σ G]
    exact (congrArg (fun z' : Ix → L => fun j => e μ * z' j)
      (Function.iterate_succ_apply' (n4CoeffShift σ G) t z)).symm

theorem mul_scale (a b : Ix → L) (μ ν : k) :
    n4CoeffMul σ G (fun j => e μ * a j) (fun j => e ν * b j) =
      fun j => e (μ*ν) * n4CoeffMul σ G a b j := by
  funext j
  simp only [n4CoeffMul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,shift_iterate_scale,
    map_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem positivePower_scale (a : Ix → L) (μ : k) (t : ℕ) :
    n4CoeffPositivePower σ G (fun j => e μ * a j) t =
      fun j => e (μ^(t+1)) * n4CoeffPositivePower σ G a t j := by
  induction t with
  | zero => simp [n4CoeffPositivePower]
  | succ t ih =>
    rw [n4CoeffPositivePower,ih,mul_scale,n4CoeffPositivePower,pow_succ' μ (t+1)]

end Central

variable {K : Type} [Field K] {F : K[X]} {n d s v u : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F (n+1)
local notation "Ix" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial
local notation "P" => coverPolynomial F (n+1)
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one
local notation "G₀" => fun (g : A) => (algebraMap A (RatFunc K)) g

include hs hq in
omit [FiniteDimensional (RatFunc K) L] in
/-- Cancel the actual central scale, not a proof-side normalized
denominator. All n+1 stages are applied to the literal numerator. -/
theorem wrap_scaled (f : Fin s → K) (hf : φ f = F) (G : Fin v → K)
    (a : Cyclic K (n+1)) (c : Ix → L) (Δ : A) (hn : Δ ≠ 0)
    (ha : (fun j => read (F := F) (a j)) = fun j => P Δ * c j) :
    read (F := F) (wrap f D.zeta G a).num / read (F := F) (wrap f D.zeta G a).den =
      n4WrapRead σ (G₀ (φ G)) (n4CoeffPositivePower σ (G₀ (φ G)) c n) := by
  let z := n4CoeffPositivePower σ (G₀ (φ G)) c n
  let μ : RatFunc K := (G₀ Δ)^(n+1)
  let e := algebraMap (RatFunc K) L
  have H := positivePower_read D hs hq f hf G a n
  rw [ha] at H
  have H' : (fun j => read (F := F) (positivePower f D.zeta G a n j)) =
      fun j => e μ * z j :=
    H.trans (positivePower_scale σ (G₀ (φ G)) c (G₀ Δ) n)
  have hμ : e μ ≠ 0 := by
    change e ((G₀ Δ)^(n+1)) ≠ 0
    rw [map_pow]
    exact pow_ne_zero _ (basePolynomial_map_ne_zero hn)
  have hNum : read (F := F) (wrap f D.zeta G a).num =
      e μ * (e (G₀ (φ G)) * σ (z (Fin.last n))) := by
    change read (F := F) (scale G (deck D.zeta (positivePower f D.zeta G a n (Fin.last n)))) = _
    rw [scale_read,deck_read D hs hq,congrFun H' (Fin.last n),map_mul,AlgEquiv.commutes]
    change e (G₀ (φ G)) * (e μ * σ (z (Fin.last n))) = _
    ring
  have hDen : read (F := F) (wrap f D.zeta G a).den = e μ * z 0 := congrFun H' 0
  rw [hNum,hDen,mul_div_mul_left _ _ hμ]
  rfl

section SelectedWord

variable {I JV R : Type} [Fintype I] [Fintype JV] [Fintype R]
variable [DecidableEq I] [DecidableEq JV] [DecidableEq K]
variable (w : I → ℕ) (cf : R → I → A) (qf : R → JV → K)
variable (frame : (I → K) →ₗ[K] Matrix Ix Ix K)

abbrev Word (JV : Type) (w : I → ℕ) (f : A) := BoundedNormVars (J := JV) w f.natDegree → K

/-- Same normalized kernel and selected column, using only the actual
boundary entries required by the solver. Retain the original field word. -/
def selectedObservedWord (boundedC : R → I → A) (boundedQ : R → JV → K)
    (boundary : NormLeadingRow n → I → K) : Option (Word JV w F) := by
  let sz := BoundedNormSize (J := JV) (R := R) (S := NormLeadingRow n) w F.natDegree
  let M : Matrix (Fin sz) (Fin sz) K :=
    boundedNormMatrix w F boundedC boundedQ boundary normLeadingTarget
  let i : Fin sz := boundedNormColIndex (J := JV) (R := R) (S := NormLeadingRow n) w F
    (.inl (boundedNormU (J := JV) w F))
  exact (solveNormalizedNativeKernel M i).map
    (fun x => boundedNormUnpack (J := JV) (R := R) (S := NormLeadingRow n) w F x)

/-- Compatibility entry point for callers that retain a full leading frame. -/
def selectedWord (boundedC : R → I → A) (boundedQ : R → JV → K)
    (boundaryFrame : (I → K) →ₗ[K] Matrix Ix Ix K) : Option (Word JV w F) :=
  selectedObservedWord (F := F) w boundedC boundedQ (normLeadingEntries boundaryFrame)

omit [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem selectedWord_projection
    (cFrame : R → I → A) (qFrame : R → JV → K)
    (bFrame : (I → K) →ₗ[K] Matrix Ix Ix K) :
    (selectedWord (F := F) (n := n) w cFrame qFrame bFrame).map
      (fun x : Word JV w F => (boundedNormT w F x,boundedNormY w F x)) =
      solveBoundedNormRelation w F cFrame qFrame (normLeadingEntries bFrame) normLeadingTarget := by
  simp only [selectedWord,selectedObservedWord,solveBoundedNormRelation,Option.map_map,Function.comp_def]

/-- The arithmetic consumes the actual original packed coordinates;
no polynomial t is made and no independent coefficient vector enters. -/
def fromWord (f : Fin s → K) (ζ : K) (G : Fin v → K) (grade : I → Ix)
    (a : I → DenseMarkedBranchColumn K (n+1))
    (x : Word JV w F) : Fraction K (n+1) :=
  wrap f ζ G (chosen w grade a (fun i k => x (.inl ⟨i,k⟩)))

def run (cFrame : R → I → A) (qFrame : R → JV → K)
    (bFrame : (I → K) →ₗ[K] Matrix Ix Ix K)
    (f : Fin s → K) (ζ : K) (G : Fin v → K) (grade : I → Ix)
    (a : I → DenseMarkedBranchColumn K (n+1)) :
    Option (Word JV w F × Fraction K (n+1)) :=
  (selectedWord (F := F) (n := n) w cFrame qFrame bFrame).map
    (fun x : Word JV w F => (x,fromWord (F := F) w f ζ G grade a x))

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] [Fintype JV] [Fintype R]
  [DecidableEq I] [DecidableEq JV] in
/-- Same bounded field word gives the original base combination scaled
by the literal common polynomial denominator. -/
theorem chosen_read (grade : I → Ix) (a : I → DenseMarkedBranchColumn K (n+1))
    (Δ : A) (hn : Δ ≠ 0) (hΔ : ∀ i, φ (a i).den = Δ)
    (x : Word JV w F) :
    (fun j => read (F := F) (chosen w grade a (fun i k => x (.inl ⟨i,k⟩)) j)) =
      fun j => P Δ *
        n4ChosenBaseCoefficients (F := F) (normCommonPackedCols grade (fun i => denseMarkedBranchValue (F := F) (a i)))
          (boundedNormT (J := JV) w F x) j := by
  have hmul (i : I) : φ (fun k : Fin (w i+1) => x (.inl ⟨i,k⟩)) = boundedNormT (J := JV) w F x i := rfl
  funext j
  simp only [chosen,sum_read,n4ChosenBaseCoefficients,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : grade i = j
  · rw [ite_eq_left hi,scale_read,hmul,normCommonPackedCols,← hi,Pi.single_eq_same]
    change P (boundedNormT (J := JV) w F x i) * read (F := F) ⟨(a i).nWidth,(a i).num⟩ =
      P Δ * (P (boundedNormT (J := JV) w F x i) *
        (read (F := F) ⟨(a i).nWidth,(a i).num⟩ / P (φ (a i).den)))
    rw [hΔ]
    field_simp [basePolynomial_map_ne_zero hn]
  · simp [hi,normCommonPackedCols,Ne.symm hi,read,coverNumerator,denseCertificatePolynomial,coverPolynomial]

set_option maxHeartbeats 2300000 in
include hs hq in
omit [FiniteDimensional (RatFunc K) L] in
/-- If the original run has issued h on the authenticated common
columns, the identical normalized word produces a fraction with
nonzero denominator and the exact cross-multiplication identity. -/
theorem run_exact (cFrame : R → I → A) (qFrame : R → JV → K)
    (bFrame : (I → K) →ₗ[K] Matrix Ix Ix K)
    (f : Fin s → K) (hf : φ f = F) (G : Fin v → K)
    (grade : I → Ix) (a : I → DenseMarkedBranchColumn K (n+1))
    (Δ : A) (hn : Δ ≠ 0) (hΔ : ∀ i, φ (a i).den = Δ)
    (h : Lˣ)
    (hOld : solveBoundedNormN4Power D w cFrame qFrame bFrame (G₀ (φ G))
      (normCommonPackedCols grade (fun i => denseMarkedBranchValue (F := F) (a i))) = some h) :
    ∃ (x : Word JV w F) (value : Fraction K (n+1)),
      selectedWord (F := F) (n := n) w cFrame qFrame bFrame = some x ∧
      run (F := F) w cFrame qFrame bFrame f D.zeta G grade a = some (x,value) ∧
      read (F := F) value.den ≠ 0 ∧
      read (F := F) value.num = (h : L) * read (F := F) value.den := by
  let cols := normCommonPackedCols grade (fun i => denseMarkedBranchValue (F := F) (a i))
  have proj := selectedWord_projection (F := F) w cFrame qFrame bFrame
  cases hx : selectedWord (F := F) (n := n) w cFrame qFrame bFrame with
  | none =>
    rw [hx,Option.map_none] at proj
    simp only [solveBoundedNormN4Power,solveBoundedNormN4,← proj,Option.bind_none] at hOld
    contradiction
  | some x =>
    rw [hx,Option.map_some] at proj
    let value := fromWord (F := F) (JV := JV) w f D.zeta G grade a x
    have he : (h : L) = n4WrapRead σ (G₀ (φ G))
        (n4CoeffPositivePower σ (G₀ (φ G)) (n4ChosenBaseCoefficients cols (boundedNormT w F x)) n) := by
      rw [solveBoundedNormN4Power,solveBoundedNormN4,← proj,Option.bind_some] at hOld
      dsimp only at hOld
      split at hOld
      · exact (congrArg (fun u : Lˣ => (u : L)) (Option.some.inj hOld)).symm
      · contradiction
    have hVal : read (F := F) value.num / read (F := F) value.den = (h : L) :=
      (wrap_scaled D hs hq f hf G _ _ Δ hn (chosen_read w grade a Δ hn hΔ x)).trans he.symm
    have hd : read (F := F) value.den ≠ 0 := by
      intro hz
      rw [hz,div_zero] at hVal
      exact h.ne_zero hVal.symm
    exact ⟨x,value,rfl,by rw [run,hx]; rfl,hd,(div_eq_iff hd).mp hVal⟩

end SelectedWord
end
end PrimeFieldFactorization.RiemannRoch.DenseN4Wrap
