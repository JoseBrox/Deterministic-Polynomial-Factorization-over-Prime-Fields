module

public import FactorizationAlgebra.RetainedDenseRefreshMatrix
public import FactorizationAlgebra.AffineModularSpan

/-! Run the existing native solver on zero padding of the actual
rectangular returned-refresh matrix. Retain the original-coordinate x
part of its literal native columns and append the literal scalar-modulus
multiples. They generate the pre-padding ideal; they are not a reduced
basis, and do not compute the later marked translate. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshKernel
open DenseRefreshMod DenseRefreshMatrix

variable {K : Type} [Field K] [DecidableEq K] {n t s l u v w : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

abbrev Index (n t : ℕ) := Fin 1 ⊕ Vars n t
abbrev size (n t : ℕ) := 1+((n+1)*t+n*((n+1)*t))

/-- The order is one dummy, then x-coordinates, then each grade's
multiplier coordinates. The latter block is also the natural row index. -/
def indexEquiv (n t : ℕ) : Index n t ≃ Fin (size n t) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr finProdFinEquiv
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def take (z : Fin (size n t) → K) : Vars n t → K :=
  fun i => z (indexEquiv n t (.inr i))

def put {K : Type} [Zero K] (z : Vars n t → K) (j : Fin (size n t)) : K :=
  match (indexEquiv n t).symm j with
  | .inl _ => 0
  | .inr i => z i

@[simp] theorem take_put {K : Type} [Zero K] (z : Vars n t → K) : take (put z) = z := by
  funext i
  simp [take,put]

/-- These are zero rows, not new constraints. The genuine entries are
on the entire original grade block and all nondummy columns. -/
def square (m : Matrix (Eqns n t) (Vars n t) K) :
    Matrix (Fin (size n t)) (Fin (size n t)) K :=
  fun i j =>
    match (indexEquiv n t).symm i, (indexEquiv n t).symm j with
    | .inr (.inr a), .inr b => m a b
    | _,_ => 0

omit [DecidableEq K] in
theorem square_mul (m : Matrix (Eqns n t) (Vars n t) K) (z : Fin (size n t) → K)
    (r : Index n t) :
    (square m).mulVec z (indexEquiv n t r) =
      match r with
      | .inr (.inr i) => m.mulVec (take z) i
      | _ => 0 := by
  unfold Matrix.mulVec dotProduct
  rw [← (indexEquiv n t).sum_comp,Fintype.sum_sum_type]
  cases r with
  | inl i => simp [square]
  | inr i => cases i <;> simp [square,take]

omit [DecidableEq K] in
theorem square_kernel (m : Matrix (Eqns n t) (Vars n t) K) (z : Fin (size n t) → K) :
    (square m).mulVec z = 0 ↔ m.mulVec (take z) = 0 := by
  constructor
  · intro h
    funext j
    exact (square_mul m z (.inr (.inr j))).symm.trans (congrFun h _)
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := (indexEquiv n t).surjective j
    rw [square_mul]
    cases i with
    | inl a => rfl
    | inr a => cases a <;> simp [h]

theorem size_pos (n t : ℕ) : 0 < size n t := by unfold size; omega

def solve (m : Matrix (Eqns n t) (Vars n t) K) : Option (FirstPassKernel K (size n t)) :=
  buildFirstPassKernel (square m) (size_pos n t)

theorem solve_total (m : Matrix (Eqns n t) (Vars n t) K) : ∃ o, solve m = some o :=
  buildFirstPassKernel_total _ _

theorem solve_native_mem (m : Matrix (Eqns n t) (Vars n t) K)
    (o : FirstPassKernel K (size n t)) (ho : solve m = some o) (j : Fin (size n t-o.pivots)) :
    m.mulVec (take (o.nativeColumn j)) = 0 :=
  (square_kernel _ _).mp (affineModular_native_mem _ _ o ho j)

theorem solve_native_span (m : Matrix (Eqns n t) (Vars n t) K)
    (o : FirstPassKernel K (size n t)) (ho : solve m = some o) (z : Vars n t → K)
    (hz : m.mulVec z = 0) :
    ∃ c : Fin (size n t-o.pivots) → K, put z = ∑ j, c j • o.nativeColumn j := by
  obtain ⟨c,hc,_⟩ := (buildFirstPassKernel_native_exact _ _ o ho (put z)).mp
    ((square_kernel _ _).mpr (by rwa [take_put]))
  exact ⟨c,hc⟩

/-- Save the same monic word used by the matrix, with its dependent native
rank and the original column index. This is not a second solver result. -/
structure Output (K : Type) [Field K] [DecidableEq K] (n w : ℕ) where
  modulusWord : Fin w → K
  kernel : FirstPassKernel K (size n (denseMaskDegree modulusWord))

abbrev Output.width (o : Output K n w) : ℕ := max w (denseMaskDegree o.modulusWord)
abbrev Output.Generator (o : Output K n w) :=
  Fin (size n (denseMaskDegree o.modulusWord)-o.kernel.pivots) ⊕ J

/-- Native columns read from original slots, or the actual M in one Y
row. The common buffer width only zero-pads. -/
def Output.words (o : Output K n w) : o.Generator → DensePivotCancel.Rows K Q o.width
  | .inl i => fun k => padWord (xWord (take (o.kernel.nativeColumn i)) k) o.width
  | .inr i => fun k j => if k = i then padWord o.modulusWord o.width j else 0

def run (hn : 1 < Q) (f : Fin s → K) (g : Fin l → K) (ζ : K)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (rows : J → J → DenseReducedGrades.Entry K Q) :
    Option (Output K n (s+(l+orbitWidth v s Q))) :=
  let M := literalModulus f g ζ br
  (solve (matrix M hn f ζ a br rows)).map fun o => ⟨M,o⟩

theorem run_total (hn : 1 < Q) (f : Fin s → K) (g : Fin l → K) (ζ : K)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (rows : J → J → DenseReducedGrades.Entry K Q) :
    ∃ o, run hn f g ζ a br rows = some o := by
  let M := literalModulus f g ζ br
  obtain ⟨k,hk⟩ := solve_total (matrix M hn f ζ a br rows)
  refine ⟨⟨M,k⟩,?_⟩
  change (solve (matrix M hn f ζ a br rows)).map (Output.mk M) = some (Output.mk M k)
  exact congrArg (Option.map (Output.mk M)) hk

theorem run_parts (hn : 1 < Q) (f : Fin s → K) (g : Fin l → K) (ζ : K)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (rows : J → J → DenseReducedGrades.Entry K Q) (o : Output K n (s+(l+orbitWidth v s Q)))
    (ho : run hn f g ζ a br rows = some o) :
    ∃ k, solve (matrix (literalModulus f g ζ br) hn f ζ a br rows) = some k ∧
      o = ⟨literalModulus f g ζ br,k⟩ := by
  let M := literalModulus f g ζ br
  change (solve (matrix M hn f ζ a br rows)).map (fun b => Output.mk M b) = some o at ho
  obtain ⟨k,hk,he⟩ := Option.map_eq_some_iff.mp ho
  exact ⟨k,hk,he.symm⟩

noncomputable section

variable {F : K[X]} {d r : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "ι" => algebraMap B L
local notation "dec" => DenseRefreshMod.read D hs hq
local instance refreshKernelDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem read_coord {w' : ℕ} (a : DensePivotCancel.Rows K Q w') (i : J) :
    (β).equivFun (dec a) i = φ (a i) := by
  rw [DenseRefreshMod.read,LinearEquiv.apply_symm_apply]
  rfl

omit [DecidableEq K] in
private theorem poly_add (a b : Fin w → K) : φ (a+b) = φ a + φ b := by
  ext j
  rw [coeff_add]
  simp only [denseCertificatePolynomial_coeff]
  by_cases hj : j < w <;> simp [denseCertificateRead,hj]

omit [DecidableEq K] in
private theorem poly_smul (c : K) (a : Fin w → K) : φ (c • a) = c • φ a := by
  ext j
  rw [Polynomial.smul_eq_C_mul,coeff_C_mul]
  simp only [denseCertificatePolynomial_coeff]
  by_cases hj : j < w <;> simp [denseCertificateRead,hj,smul_eq_mul]

/-- Linear decoding only in the original x block, not in the padded
dummy and multiplier coordinates. -/
def lift (t : ℕ) : (Fin (size n t) → K) →ₗ[K] B where
  toFun z := dec (xWord (take z))
  map_add' x y := by
    let E := (β).equivFun.toLinearMap.restrictScalars K
    have H := E.map_add (dec (xWord (take x))) (dec (xWord (take y)))
    change (β).equivFun (dec (xWord (take x)) + dec (xWord (take y))) =
      (β).equivFun (dec (xWord (take x))) + (β).equivFun (dec (xWord (take y))) at H
    apply (β).equivFun.injective
    rw [H]
    funext j
    simp only [Pi.add_apply,read_coord D hs hq]
    exact poly_add _ _
  map_smul' c x := by
    let E := (β).equivFun.toLinearMap.restrictScalars K
    have H := E.map_smul c (dec (xWord (take x)))
    change (β).equivFun (c • dec (xWord (take x))) =
      c • (β).equivFun (dec (xWord (take x))) at H
    apply (β).equivFun.injective
    rw [RingHom.id_apply,H]
    funext j
    simp only [Pi.smul_apply,read_coord D hs hq]
    exact poly_smul _ _

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem words_decode_left (o : Output K n w) (i : Fin (size n (denseMaskDegree o.modulusWord)-o.kernel.pivots)) :
    dec (o.words (.inl i)) = lift D hs hq _ (o.kernel.nativeColumn i) := by
  apply (β).equivFun.injective
  funext k
  change (β).equivFun (dec _) k = (β).equivFun (dec _) k
  rw [read_coord D hs hq,read_coord D hs hq]
  exact padWord_exact _ _ (le_max_right _ _)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem words_decode_right (o : Output K n w) (i : J) :
    dec (o.words (.inr i)) = φ o.modulusWord • (β) i := by
  apply (β).equivFun.injective
  rw [LinearEquiv.map_smul]
  funext k
  rw [read_coord D hs hq,Pi.smul_apply,Module.Basis.equivFun_apply,
      Module.Basis.repr_self,Finsupp.single_apply]
  by_cases hk : k = i
  · subst k
    simp only [Output.words,ite_true,smul_eq_mul,mul_one]
    exact padWord_exact _ _ (le_max_left _ _)
  · simp [Output.words,hk,denseCertificatePolynomial]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem read_surjective (x : B) : ∃ w' : ℕ, ∃ a : DensePivotCancel.Rows K Q w', dec a = x := by
  let a := denseBranchFractionOfPolys ((β).equivFun x) 1
  refine ⟨a.nWidth,a.num,?_⟩
  apply (β).equivFun.injective
  funext j
  rw [read_coord D hs hq]
  exact (denseBranchFractionOfPolys_exact ((β).equivFun x) 1).1 j

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- Generic polynomial-module lift of this actual native output. The
canonical and untrimmed projection receipts are the two checked matrix
interfaces, and no ideal basis is an input. -/
theorem words_span (o : Output K n w)
    (m : Matrix (Eqns n (denseMaskDegree o.modulusWord)) (Vars n (denseMaskDegree o.modulusWord)) K)
    (ho : solve m = some o.kernel) (hM : (φ o.modulusWord).Monic) (E : Ideal B)
    (hmod : algebraMap A B (φ o.modulusWord) ∈ E)
    (hCanon : ∀ x : J → Fin (denseMaskDegree o.modulusWord) → K,
      dec x ∈ E ↔ ∃ z, xWord z = x ∧ m.mulVec z = 0)
    (hAll : ∀ {w'} (x : DensePivotCancel.Rows K Q w'), dec x ∈ E ↔
      ∃ z, xWord z = (fun i => remainder o.modulusWord (x i)) ∧ m.mulVec z = 0) :
    Submodule.span A (Set.range fun i : o.Generator => dec (o.words i)) = E.restrictScalars A := by
  let S := Submodule.span A (Set.range fun i : o.Generator => dec (o.words i))
  have hsRight (i : J) : φ o.modulusWord • (β) i ∈ S := by
    rw [← words_decode_right D hs hq]
    exact Submodule.subset_span ⟨.inr i,rfl⟩
  have hsLeft (i : Fin (size n (denseMaskDegree o.modulusWord)-o.kernel.pivots)) :
      lift D hs hq _ (o.kernel.nativeColumn i) ∈ S := by
    rw [← words_decode_left D hs hq]
    exact Submodule.subset_span ⟨.inl i,rfl⟩
  change S = E.restrictScalars A
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change dec (o.words i) ∈ E
    cases i with
    | inl i =>
      rw [words_decode_left D hs hq]
      change dec (xWord (take (o.kernel.nativeColumn i))) ∈ E
      exact (hCanon _).mpr ⟨_,rfl,solve_native_mem m o.kernel ho i⟩
    | inr i =>
      rw [words_decode_right D hs hq,Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ hmod
  · intro x hx
    have hxE : x ∈ E := hx
    obtain ⟨_,a,ha⟩ := read_surjective D hs hq x
    have haE : dec a ∈ E := ha.symm ▸ hxE
    let rx := fun i => remainder o.modulusWord (a i)
    obtain ⟨z,hz,hk⟩ := (hAll a).mp haE
    have hlift : lift D hs hq _ (put z) = dec rx := by
      change dec (xWord (take (put z))) = dec rx
      rw [take_put,hz]
    obtain ⟨c,hc⟩ := solve_native_span m o.kernel ho z hk
    have hrs : dec rx ∈ S := by
      rw [← hlift,hc,map_sum]
      apply S.sum_mem
      intro i _
      rw [map_smul,← IsScalarTower.algebraMap_smul A]
      exact S.smul_mem _ (hsLeft i)
    obtain ⟨y,hy⟩ := read_remainder_dvd D hs hq o.modulusWord hM a
    have hyS : algebraMap A B (φ o.modulusWord) * y ∈ S := by
      rw [← Algebra.smul_def,← (β).sum_repr y,Finset.smul_sum]
      apply S.sum_mem
      intro i _
      rw [smul_smul,mul_comm,← smul_smul]
      exact S.smul_mem _ (hsRight i)
    have hX : dec rx - algebraMap A B (φ o.modulusWord) * y = x := by
      rw [← hy,sub_sub_cancel,ha]
    exact hX ▸ S.sub_mem hrs hyS

/-- The actual next return's two authenticated words and same grade
packets produce a redundant dense spanning family of the pre-padding
ideal, with no supplied lattice basis or additional solve. -/
theorem returned_words_span (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (g : Fin l → K) (hg : φ g ≠ 0)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hsplit : F.Splits)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)))
    (d₀ : ℕ) (m : ℤ) (seed : J → DensePivotCancel.Rows K Q r) (maxShift : ℕ)
    (rows : J → J → DenseReducedGrades.Entry K Q) (stages : ℕ)
    (hbuild : DenseReducedGrades.build hn f g D.zeta d₀ m seed maxShift = some (rows,stages))
    (hRows : DenseReducedGrades.Semantics D hs W rows)
    (a : DensePivotCancel.Rows K Q u) (br : DensePivotCancel.Rows K Q v)
    (o : DenseN4Refresh.Output B L V) (ha : dec a = o.numerator) (hb : dec br = o.denominator)
    (hbr : o.denominator ≠ 0) (hcross : ι o.numerator = ι o.denominator * (o.unit : L))
    (k : Output K n (s+(l+orbitWidth v s Q))) (hk : run hn f g D.zeta a br rows = some k) :
    Submodule.span A (Set.range fun i : k.Generator => dec (k.words i)) =
      (effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-coverPrincipalFinsupp D o.unit)))).restrictScalars A := by
  obtain ⟨native,hNative,rfl⟩ := run_parts hn f g D.zeta a br rows k hk
  let M := literalModulus f g D.zeta br
  obtain ⟨hH,_⟩ := modulus_mem D hs hq f hf g hg br (hb.symm ▸ hbr) W hW I hI hgDiv
  have hM : (φ M).Monic := by
    unfold M
    rw [literalModulus_exact f g D.zeta br (hf.symm ▸ D.monic.ne_zero) hH]
    exact monic_normalize (mul_ne_zero (hf.symm ▸ D.monic.ne_zero) hH)
  refine words_span D hs hq ⟨M,native⟩ (matrix M hn f D.zeta a br rows) hNative hM _ ?_ ?_ ?_
  · exact returned_contains_modulus D hs hq f hf g hg I W hI hW hgDiv a br o ha hb hbr hcross
  · intro x
    exact returned_projection_iff D hs hq hn f hf g hg I W hI hW hsplit hgDiv
      d₀ m seed maxShift rows stages hbuild hRows a br x o ha hb hbr hcross
  · intro _ x
    exact returned_reduced_projection_iff D hs hq hn f hf g hg I W hI hW hsplit hgDiv
      d₀ m seed maxShift rows stages hbuild hRows a br x o ha hb hbr hcross

end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshKernel
