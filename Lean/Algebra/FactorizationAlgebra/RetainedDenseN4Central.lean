module

public import FactorizationAlgebra.RetainedDenseN4Wrap

/-! Centralize the affine denominator of the same issued dense wrap.
One conjugate product is shared by the numerator and denominator.
Read the actual zeroth row of the complete product, not a normalized
function-field coordinate or a separately chosen denominator. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseN4Central
open DenseN4Wrap (Block Fraction)

variable {K : Type} [Field K] {n s w : ℕ}
local notation "Ix" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

abbrev complementWidth (u s n : ℕ) := DenseRefreshMod.orbitWidth u s n
abbrev width (u v s n : ℕ) := u+(complementWidth v s n+s)

/-- For q=n+1 the right factor is the product of the n nonidentity
conjugates, in the original cyclic orientation. -/
def complement (f : Fin s → K) (ζ : K) (b : Block K (n+1)) :
    DensePivotCancel.Rows K (n+1) (complementWidth b.width s n) :=
  DenseRefreshMod.orbitRows f ζ (DenseOrbitStage.deckRows ζ b.rows) n

def denominatorProduct (f : Fin s → K) (ζ : K) (b : Block K (n+1)) :
    DensePivotCancel.Rows K (n+1) (width b.width b.width s n) :=
  DenseRefreshMod.productRows f b.rows (complement f ζ b)

/-- Compute the right factor once and reuse it for both sides. The
finished denominator word is the existing row zero, with its width
unchanged and no coefficient trimming. -/
def clear (f : Fin s → K) (ζ : K) (a : Fraction K (n+1)) : DenseMarkedBranchColumn K (n+1) :=
  let c := complement f ζ a.den
  let num := DenseRefreshMod.productRows f a.num.rows c
  let den := DenseRefreshMod.productRows f a.den.rows c
  ⟨_,_,num,den 0⟩

/-- Literal central denominator in the affine row format consumed by
the retained refresh. No field value is read. -/
def scalarRows (a : Fin w → K) : DensePivotCancel.Rows K (n+1) w :=
  fun i j => if i = 0 then a j else 0

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F (n+1)
local notation "B" => CoverAffineIntegral F (n+1)
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one
local notation "τ" => galRestrict A (RatFunc K) L B σ
local notation "ι" => algebraMap B L
local notation "ι₀" => algebraMap (RatFunc K) L
local notation "P" => coverPolynomial F (n+1)
local notation "base" => algebraMap A B
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "read" => DenseN4Wrap.read (F := F)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem rows_embed (a : Block K (n+1)) : ι (dec a.rows) = read a := by
  rw [← affineMonomialRows_value D.zeta (splitInfinity_primitive D) hq hs.squarefree]
  exact congrArg (coverNumerator F (n+1)) ((β).equivFun.apply_symm_apply _)

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem scalarRows_read (a : Fin w → K) : dec (scalarRows a) = base (φ a) := by
  have E : ι (dec (scalarRows (n := n) a)) = P (φ a) := by
    rw [rows_embed D hs hq ⟨w,scalarRows a⟩]
    unfold DenseN4Wrap.read coverNumerator
    rw [Finset.sum_eq_single (0 : Ix)]
    · change P (φ a) * (AdjoinRoot.root (coverKummerPolynomial F (n+1)))^0 = P (φ a)
      rw [pow_zero,mul_one]
    · intro j _ hj
      simp [scalarRows,hj,denseCertificatePolynomial,coverPolynomial]
    · simp
  apply IsIntegralClosure.algebraMap_injective B A L
  rw [E,← IsScalarTower.algebraMap_apply A B L]
  rfl

omit [FiniteDimensional (RatFunc K) L] in
private theorem prefix_deck (a : B) (r : ℕ) :
    firstRoundedNumeratorPrefix D (τ a) r = τ (firstRoundedNumeratorPrefix D a r) := by
  induction r with
  | zero => simp [firstRoundedNumeratorPrefix]
  | succ r ih => rw [firstRoundedNumeratorPrefix,ih,firstRoundedNumeratorPrefix,map_mul]

omit [FiniteDimensional (RatFunc K) L] in
theorem complement_read (f : Fin s → K) (hf : φ f = F) (b : Block K (n+1)) :
    dec (complement f D.zeta b) = τ (firstRoundedNumeratorPrefix D (dec b.rows) n) := by
  unfold complement
  have H := DenseRefreshMod.deck_read D hs hq b.rows 1
  simp only [pow_one] at H
  rw [DenseRefreshMod.orbit_read D hs hq f hf,H,prefix_deck]

omit [FiniteDimensional (RatFunc K) L] in
theorem denominatorProduct_read (f : Fin s → K) (hf : φ f = F) (b : Block K (n+1)) :
    dec (denominatorProduct f D.zeta b) = firstRoundedNumeratorPrefix D (dec b.rows) (n+1) := by
  rw [denominatorProduct,DenseRefreshMod.mul_read D hs hq f hf,complement_read D hs hq f hf]
  rfl

include hs hq in
theorem denominator_rows (f : Fin s → K) (hf : φ f = F) (b : Block K (n+1)) :
    ∀ j k, denominatorProduct f D.zeta b j k = scalarRows (denominatorProduct f D.zeta b 0) j k := by
  let x := denominatorProduct f D.zeta b
  let y := DenseRefreshMod.orbitRows f D.zeta b.rows (n+1)
  have he : dec x = dec y :=
    (denominatorProduct_read D hs hq f hf b).trans (DenseRefreshMod.orbit_read D hs hq f hf b.rows (n+1)).symm
  have hxy : DensePivotCancel.reveal x = DensePivotCancel.reveal y := by
    change (β).equivFun.symm _ = (β).equivFun.symm _ at he
    exact (β).equivFun.symm.injective he
  have h0 : φ (x 0) = φ (y 0) := congrFun hxy 0
  have hbase : dec x = base (φ (x 0)) := by
    rw [he,h0,DenseRefreshMod.orbit_read D hs hq f hf,DenseRefreshMod.orbit_rowZero D hs hq f hf]
  have hrows : DensePivotCancel.reveal x = DensePivotCancel.reveal (scalarRows (x 0)) := by
    apply (β).equivFun.symm.injective
    trans base (φ (x 0))
    · exact hbase
    · exact (scalarRows_read D hs hq (x 0)).symm
  intro j k
  have E := congrArg (fun p : A => p.coeff k.val) (congrFun hrows j)
  simpa only [DensePivotCancel.reveal,denseCertificatePolynomial_coeff,denseCertificateRead,
    dite_eq_left k.isLt] using E

theorem denominator_scalar (f : Fin s → K) (hf : φ f = F) (b : Block K (n+1)) :
    dec (denominatorProduct f D.zeta b) = base (φ (denominatorProduct f D.zeta b 0)) := by
  have H := funext (fun j => funext (denominator_rows D hs hq f hf b j))
  rw [H]
  exact scalarRows_read D hs hq _

omit [FiniteDimensional (RatFunc K) L] in
private theorem field_prefix (b : B) (r : ℕ) :
    ι (firstRoundedNumeratorPrefix D b r) = ∏ j ∈ Finset.range r, (σ^j) (ι b) := by
  induction r with
  | zero => simp [firstRoundedNumeratorPrefix]
  | succ r ih =>
    rw [firstRoundedNumeratorPrefix,map_mul,algebraMap_galRestrict_apply A,ih,map_prod,
      Finset.prod_range_succ',pow_zero,AlgEquiv.one_apply,mul_comm]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [pow_succ',AlgEquiv.mul_apply]

omit [FiniteDimensional (RatFunc K) L] in
theorem complement_field (f : Fin s → K) (hf : φ f = F) (b : Block K (n+1)) :
    ι (dec (complement f D.zeta b)) = ∏ j ∈ Finset.range n, (σ^(j+1)) (read b) := by
  rw [complement_read D hs hq f hf,algebraMap_galRestrict_apply A,field_prefix D,map_prod]
  apply Finset.prod_congr rfl
  intro j _
  rw [rows_embed D hs hq,pow_succ',AlgEquiv.mul_apply]

include hs hq in
theorem norm_read (f : Fin s → K) (hf : φ f = F) (b : Block K (n+1)) :
    algebraMap A (RatFunc K) (φ (denominatorProduct f D.zeta b 0)) = Algebra.norm (RatFunc K) (read b) := by
  classical
  have hi : Function.Injective (fun j : Ix => σ^j.val) := by
    intro i j h
    apply Fin.ext
    apply pow_injOn_Iio_orderOf (x := σ) (x₁ := i.val) (x₂ := j.val) _ _ h
    · simpa only [n4Cover_order D,Set.mem_Iio] using i.isLt
    · simpa only [n4Cover_order D,Set.mem_Iio] using j.isLt
  have hb : Function.Bijective (fun j : Ix => σ^j.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by
      rw [Fintype.card_fin,← Nat.card_eq_fintype_card,n4Cover_card D]⟩
  let e := Equiv.ofBijective _ hb
  apply (ι₀).injective
  change P (φ (denominatorProduct f D.zeta b 0)) = _
  rw [show P (φ (denominatorProduct f D.zeta b 0)) =
      ι (base (φ (denominatorProduct f D.zeta b 0))) by
    rw [← IsScalarTower.algebraMap_apply A B L]; rfl]
  rw [← denominator_scalar D hs hq f hf,denominatorProduct_read D hs hq f hf,
    field_prefix D,← Fin.prod_univ_eq_prod_range,Algebra.norm_eq_prod_automorphisms,rows_embed D hs hq]
  exact Fintype.prod_equiv e _ _ fun _ => rfl

set_option maxHeartbeats 1300000 in
/-- The issued affine pair gives nonzero common-base words for the
same unit. The refresh decoder sees exactly the computed numerator
and zero-extended actual row-zero denominator. -/
theorem clear_exact (f : Fin s → K) (hf : φ f = F) (a : Fraction K (n+1))
    (h : Lˣ) (hb : read a.den ≠ 0) (he : read a.num = (h : L) * read a.den) :
    let out := clear f D.zeta a
    out.nWidth = width a.num.width a.den.width s n ∧
    out.dWidth = width a.den.width a.den.width s n ∧
    algebraMap A (RatFunc K) (φ out.den) = Algebra.norm (RatFunc K) (read a.den) ∧
    φ out.den ≠ 0 ∧ dec (scalarRows out.den) ≠ 0 ∧
    ι (dec out.num) = ι (dec (scalarRows out.den)) * (h : L) ∧
    denseMarkedBranchValue (F := F) out = (h : L) := by
  let out := clear f D.zeta a
  change out.nWidth = _ ∧ out.dWidth = _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  have hn := norm_read D hs hq f hf a.den
  have hP : φ out.den ≠ 0 := by
    intro h0
    apply (Algebra.norm_ne_zero_iff (R := RatFunc K)).mpr hb
    rw [← hn]
    change algebraMap A (RatFunc K) (φ out.den) = 0
    rw [h0,map_zero]
  have hBase : ι (dec (scalarRows out.den)) = P (φ out.den) := by
    rw [scalarRows_read D hs hq,← IsScalarTower.algebraMap_apply A B L]
    rfl
  have hDen : dec (scalarRows out.den) =
      dec (DenseRefreshMod.productRows f a.den.rows (complement f D.zeta a.den)) :=
    (denominator_scalar D hs hq f hf a.den).trans (scalarRows_read D hs hq out.den).symm |>.symm
  have hNZ : dec (scalarRows out.den) ≠ 0 := by
    intro hz
    exact basePolynomial_map_ne_zero hP (by rw [← hBase,hz,map_zero])
  have hCross : ι (dec out.num) = ι (dec (scalarRows out.den)) * (h : L) := by
    rw [hDen,DenseRefreshMod.mul_read D hs hq f hf,map_mul]
    change ι (dec (DenseRefreshMod.productRows f a.num.rows (complement f D.zeta a.den))) = _
    rw [DenseRefreshMod.mul_read D hs hq f hf,map_mul,
      rows_embed D hs hq a.num,rows_embed D hs hq a.den,he]
    ring
  refine ⟨rfl,rfl,hn,hP,hNZ,hCross,?_⟩
  change read ⟨out.nWidth,out.num⟩ / P (φ out.den) = _
  rw [← rows_embed D hs hq ⟨out.nWidth,out.num⟩,hCross,hBase,mul_comm,mul_div_cancel_right₀ _ (basePolynomial_map_ne_zero hP)]

end
end PrimeFieldFactorization.RiemannRoch.DenseN4Central
