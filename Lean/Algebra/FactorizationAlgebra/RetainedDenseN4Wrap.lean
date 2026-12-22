module

public import FactorizationAlgebra.RetainedDenseRefreshMod
public import FactorizationAlgebra.RetainedPostFirstReceivedN4

/-! Literal common-scalar cyclic N4 arithmetic. Only packed affine
rows and the original polynomial norm target enter the arithmetic.
The same central scalar can be cancelled at the final wrap, so no
powers of its denominator are needed in the output. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseN4Wrap

structure Block (K : Type) (q : ℕ) where
  width : ℕ
  rows : Fin q → Fin width → K

abbrev Cyclic (K : Type) (q : ℕ) := Fin q → Block K q

variable {K : Type} [Field K] {n s v u : ℕ}
local notation "J" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

def scale (a : Fin u → K) (b : Block K (n+1)) : Block K (n+1) :=
  ⟨u+b.width,fun i => DenseRefreshMod.convolution a (b.rows i)⟩

def deck (ζ : K) (a : Block K (n+1)) : Block K (n+1) :=
  ⟨a.width,DenseOrbitStage.deckRows ζ a.rows⟩

def product (f : Fin s → K) (a b : Block K (n+1)) : Block K (n+1) :=
  ⟨a.width+(b.width+s),denseAffinePacketMul f a.rows b.rows⟩

def sumBlocks {T : Type} [Fintype T] (a : T → Block K (n+1)) : Block K (n+1) :=
  ⟨Finset.univ.sup fun i => (a i).width,fun j k => ∑ i, denseCertificateRead ((a i).rows j) k.val⟩

def shift (ζ : K) (G : Fin v → K) (a : Cyclic K (n+1)) : Cyclic K (n+1) :=
  Fin.cases (scale G (deck ζ (a (Fin.last n)))) (fun j => deck ζ (a j.castSucc))

def mul (f : Fin s → K) (ζ : K) (G : Fin v → K)
    (a b : Cyclic K (n+1)) : Cyclic K (n+1) :=
  let p := Vector.ofFn fun i : J => (shift ζ G)^[i.val] b
  fun j => sumBlocks fun i : J => product f (a i) (p[i.val] j)

def positivePower (f : Fin s → K) (ζ : K) (G : Fin v → K) (a : Cyclic K (n+1)) :
    ℕ → Cyclic K (n+1)
  | 0 => a
  | m+1 => mul f ζ G a (positivePower f ζ G a m)

structure Fraction (K : Type) (q : ℕ) where
  num : Block K q
  den : Block K q

/-- Only the last and zeroth rows of the actual qth power are read.
No field inversion, common-denominator power, or canonical fraction
normalization is performed. -/
def wrap (f : Fin s → K) (ζ : K) (G : Fin v → K) (a : Cyclic K (n+1)) :
    Fraction K (n+1) :=
  let c := positivePower f ζ G a n
  ⟨scale G (deck ζ (c (Fin.last n))),c 0⟩

/-- Assemble the numerator from the same bounded multipliers, without
interpreting the received word as polynomial or function-field objects. -/
def chosen {I : Type} [Fintype I] (w : I → ℕ) (grade : I → J)
    (a : I → DenseMarkedBranchColumn K (n+1))
    (x : ∀ i : I, Fin (w i+1) → K) : Cyclic K (n+1) :=
  fun j => sumBlocks fun i : I =>
    if grade i = j then scale (x i) ⟨(a i).nWidth,(a i).num⟩
    else ⟨0,fun _ k => k.elim0⟩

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
local notation "emb" => (algebraMap B L)
local notation "σ" => coverKummerGenerator F (n+1) D.zeta D.zeta_pow_eq_one
local notation "P" => coverPolynomial F (n+1)
local notation "G₀" => fun (g : A) => (algebraMap A (RatFunc K)) g

def read (a : Block K (n+1)) : L :=
  coverNumerator F (n+1) (fun j => φ (a.rows j))

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem scale_read (G : Fin v → K) (a : Block K (n+1)) :
    read (F := F) (scale G a) = P (φ G) * read (F := F) a := by
  let m : A →+* L := (AdjoinRoot.of (coverKummerPolynomial F (n+1))).comp (algebraMap A (RatFunc K))
  simp only [read,scale,DenseRefreshMod.convolution_exact,coverNumerator,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change m (φ G * φ (a.rows i)) * _ = m (φ G) * (m (φ (a.rows i)) * _)
  rw [map_mul,mul_assoc]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem read_embed (a : Block K (n+1)) :
    read (F := F) a = emb ((β).equivFun.symm (DensePivotCancel.reveal a.rows)) := by
  rw [← affineMonomialRows_value D.zeta (splitInfinity_primitive D) hq hs.squarefree]
  exact congrArg (coverNumerator F (n+1)) ((β).equivFun.apply_symm_apply _).symm

omit [FiniteDimensional (RatFunc K) L] in
include hs hq in
theorem deck_read (a : Block K (n+1)) :
    read (F := F) (deck D.zeta a) = σ (read (F := F) a) := by
  rw [read_embed D hs hq,read_embed D hs hq]
  simpa only [deck,pow_one] using DenseComplementaryPacket.deck_power_value D hs hq 1 a.rows

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
include D hs hq in
theorem product_read (f : Fin s → K) (hf : φ f = F) (a b : Block K (n+1)) :
    read (F := F) (product f a b) = read (F := F) a * read (F := F) b := by
  simp only [read_embed D hs hq,product,DenseOrbitStage.read_value D hs hq]
  rw [denseAffinePacketMul_value D.zeta (splitInfinity_primitive D) hq hs.squarefree f hf le_rfl,map_mul]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem sum_read {T : Type} [Fintype T] (a : T → Block K (n+1)) :
    read (F := F) (sumBlocks a) = ∑ i, read (F := F) (a i) := by
  have H (j : J) : φ ((sumBlocks a).rows j) = ∑ i, φ ((a i).rows j) := by
    ext k
    simp only [denseCertificatePolynomial_coeff,finsetSum_coeff]
    by_cases h : k < (sumBlocks a).width
    · rw [denseCertificateRead,dite_eq_left h]
      rfl
    · rw [denseCertificateRead,dite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro i _
      have hi : (a i).width ≤ Finset.univ.sup (fun i => (a i).width) :=
        Finset.le_sup (f := fun i => (a i).width) (Finset.mem_univ i)
      rw [denseCertificateRead,dite_eq_right (not_lt.mpr (hi.trans (Nat.le_of_not_gt h)))]
  let m : A →+* L := (AdjoinRoot.of (coverKummerPolynomial F (n+1))).comp (algebraMap A (RatFunc K))
  simp only [read,coverNumerator,H]
  simp_rw [show ∀ f : A, P f = m f from fun _ => rfl,map_sum,Finset.sum_mul]
  exact Finset.sum_comm

omit [FiniteDimensional (RatFunc K) L] in
include hs hq in
theorem shift_read (G : Fin v → K) (a : Cyclic K (n+1)) :
    (fun j => read (F := F) (shift D.zeta G a j)) =
      n4CoeffShift σ (G₀ (φ G)) (fun j => read (F := F) (a j)) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact (scale_read (F := F) G (deck D.zeta (a (Fin.last n)))).trans
      (congrArg (P (φ G) * ·) (deck_read D hs hq (a (Fin.last n))))
  · exact deck_read D hs hq (a k.castSucc)

omit [FiniteDimensional (RatFunc K) L] in
include hs hq in
theorem shift_iterate_read (G : Fin v → K) (a : Cyclic K (n+1)) (k : ℕ) :
    (fun j => read (F := F) ((shift D.zeta G)^[k] a j)) =
      (n4CoeffShift σ (G₀ (φ G)))^[k] (fun j => read (F := F) (a j)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',shift_read D hs hq,ih,Function.iterate_succ_apply']

omit [FiniteDimensional (RatFunc K) L] in
include hs hq in
theorem mul_read (f : Fin s → K) (hf : φ f = F) (G : Fin v → K)
    (a b : Cyclic K (n+1)) :
    (fun j => read (F := F) (mul f D.zeta G a b j)) =
      n4CoeffMul σ (G₀ (φ G)) (fun j => read (F := F) (a j)) (fun j => read (F := F) (b j)) := by
  funext j
  simp only [mul,Vector.getElem_ofFn,sum_read,product_read D hs hq f hf,
    n4CoeffMul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ =>
    congrArg (read (F := F) (a i) * ·) (congrFun (shift_iterate_read D hs hq G b i.val) j))

omit [FiniteDimensional (RatFunc K) L] in
include hs hq in
theorem positivePower_read (f : Fin s → K) (hf : φ f = F) (G : Fin v → K)
    (a : Cyclic K (n+1)) (k : ℕ) :
    (fun j => read (F := F) (positivePower f D.zeta G a k j)) =
      n4CoeffPositivePower σ (G₀ (φ G)) (fun j => read (F := F) (a j)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [positivePower,mul_read D hs hq f hf,ih,n4CoeffPositivePower]

end
end PrimeFieldFactorization.RiemannRoch.DenseN4Wrap
