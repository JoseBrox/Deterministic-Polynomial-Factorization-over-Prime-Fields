module

public import FactorizationAlgebra.RetainedFinishedFieldHandoff
public import FactorizationAlgebra.AffineFiberPrime

/-! Extend the normalized affine chart by a given field embedding.
The physical ordered rows are unchanged except for coefficient
embedding. Ideal extension is not a map to a single prime in general. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.AffineFieldExtension

section Span

variable {A A' B B' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing B']
variable [Algebra A B] [Algebra A' B'] {ι η : Type} [Fintype η]

/-- Passing from the old polynomial span to the new polynomial span
really gives the extended ideal, not just the image as a set. The
new ambient basis consists of images of the old one; hence arbitrary
new-ring multiples of every old ideal member are accounted for. -/
theorem mapped_ordered_span (θ : A →+* A') (ρ : B →+* B')
    (hbase : ∀ a : A, ρ (algebraMap A B a) = algebraMap A' B' (θ a))
    (β : η → B) (β' : Module.Basis η A' B') (hβ : ∀ i, ρ (β i) = β' i)
    (I : Ideal B) (a : ι → B) (ha : Submodule.span A (Set.range a) = I.restrictScalars A) :
    Submodule.span A' (Set.range fun i => ρ (a i)) = (I.map ρ).restrictScalars A' := by
  let S := Submodule.span A' (Set.range fun i => ρ (a i))
  have hImage (x : B) (hx : x ∈ I) : ρ x ∈ S := by
    have H : x ∈ Submodule.span A (Set.range a) := by rwa [ha]
    clear hx
    induction H using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact Submodule.subset_span ⟨i,rfl⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact S.add_mem hx hy
    | smul b x _ hx =>
      rw [Algebra.smul_def,map_mul,hbase,← Algebra.smul_def]
      exact S.smul_mem (θ b) hx
  have hMul (b : B') (x : B) (hx : x ∈ I) : b*ρ x ∈ S := by
    rw [← β'.sum_repr b,Finset.sum_mul]
    apply S.sum_mem
    intro i _
    rw [Algebra.smul_mul_assoc,← hβ i,← map_mul]
    exact S.smul_mem _ (hImage _ (I.mul_mem_left _ hx))
  let J : Ideal B' :=
    { carrier := {x | ∀ b : B', b*x ∈ S}
      zero_mem' := fun b => by rw [mul_zero]; exact S.zero_mem
      add_mem' := fun {x y} hx hy b => by rw [mul_add]; exact S.add_mem (hx b) (hy b)
      smul_mem' := fun c x hx b => by
        change b*(c*x) ∈ S
        rw [← mul_assoc]
        exact hx (b*c) }
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro z ⟨i,rfl⟩
    exact Ideal.mem_map_of_mem ρ (show a i ∈ I.restrictScalars A from ha ▸ Submodule.subset_span ⟨i,rfl⟩)
  · have H : I.map ρ ≤ J := Ideal.map_le_iff_le_comap.mpr (fun x hx b => hMul b x hx)
    intro x hx
    have hx' : ∀ b : B', b*x ∈ S := H hx
    simpa only [one_mul] using hx' 1

end Span

noncomputable section

variable {K K' : Type} [Field K] [Field K']
variable (e : K →+* K') (F : K[X]) (q : ℕ)

theorem equation_map :
    (equation F q).map (Polynomial.mapRingHom e) = equation (F.map e) q := by
  simp [equation]

/-- Scalar extension in the actual monic quotient; Y maps to the
new chart's Y, and X is kept in the same polynomial coordinate. -/
def chartMap : Chart F q →+* Chart (F.map e) q :=
  AdjoinRoot.map (Polynomial.mapRingHom e) (equation F q) (equation (F.map e) q)
    ((equation_map e F q).symm ▸ dvd_rfl)

theorem chartMap_mk (p : K[X][X]) :
    chartMap e F q (AdjoinRoot.mk (equation F q) p) =
      AdjoinRoot.mk (equation (F.map e) q) (p.map (Polynomial.mapRingHom e)) := by
  rw [chartMap,AdjoinRoot.map,AdjoinRoot.lift_mk,← eval₂_map,← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def,AdjoinRoot.aeval_eq]

theorem chartMap_base (p : K[X]) :
    chartMap e F q (algebraMap K[X] (Chart F q) p) =
      algebraMap K'[X] (Chart (F.map e) q) (p.map e) := by
  simp [chartMap,AdjoinRoot.algebraMap_eq]

theorem chartMap_y :
    chartMap e F q (yCoord F q) = yCoord (F.map e) q := by
  simp [chartMap,yCoord]

variable [NeZero q]

theorem chartMap_basis (j : Fin q) :
    chartMap e F q (chartMonomialBasis (F := F) j) = chartMonomialBasis (F := F.map e) j := by
  rw [chartMonomialBasis_pow,chartMonomialBasis_pow,map_pow,chartMap_y]

variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [Fact (Irreducible (coverKummerPolynomial (F.map e) q))]
variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
variable (ζ' : K') (hz' : IsPrimitiveRoot ζ' q) (hq' : (q : K') ≠ 0) (hF' : Squarefree (F.map e))

local notation "B" => CoverAffineIntegral F q
local notation "B'" => CoverAffineIntegral (F.map e) q
local notation "b" => affineMonomialBasis ζ hz hq hF
local notation "b'" => affineMonomialBasis ζ' hz' hq' hF'

/-- The affine integral-closure map is induced by the exact chart
map, not by proposing an arbitrary new ideal or place. -/
def affineMap : B →+* B' :=
  (affineChartEquiv ζ' hz' hq' hF').toRingHom.comp
    ((chartMap e F q).comp (affineChartEquiv ζ hz hq hF).symm.toRingHom)

local notation "ρ" => affineMap e F q ζ hz hq hF ζ' hz' hq' hF'

theorem affineMap_raw (p : K[X][X]) :
    ρ (affinePrimeRawHom ζ hz hq hF p) =
      affinePrimeRawHom ζ' hz' hq' hF' (p.map (Polynomial.mapRingHom e)) := by
  change (affineChartEquiv ζ' hz' hq' hF') (chartMap e F q
    ((affineChartEquiv ζ hz hq hF).symm ((affineChartEquiv ζ hz hq hF)
      (AdjoinRoot.mk (equation F q) p)))) = _
  rw [AlgEquiv.symm_apply_apply,chartMap_mk]
  rfl

theorem affineMap_base (p : K[X]) :
    ρ (algebraMap K[X] B p) = algebraMap K'[X] B' (p.map e) := by
  rw [← affinePrimeRawHom_C ζ hz hq hF,affineMap_raw,Polynomial.map_C,affinePrimeRawHom_C]
  rfl

theorem affineMap_basis (i : Fin q) : ρ (b i) = b' i := by
  simp only [affineMonomialBasis,Module.Basis.map_apply,AlgEquiv.toLinearEquiv_apply]
  change (affineChartEquiv ζ' hz' hq' hF') (chartMap e F q
    ((affineChartEquiv ζ hz hq hF).symm ((affineChartEquiv ζ hz hq hF)
      (chartMonomialBasis i)))) = _
  rw [AlgEquiv.symm_apply_apply,chartMap_basis]

set_option synthInstance.maxHeartbeats 150000 in
theorem affineMap_coords (a : Fin q → K[X]) :
    ρ ((b).equivFun.symm a) = (b').equivFun.symm (fun i => (a i).map e) := by
  rw [Module.Basis.equivFun_symm_apply,Module.Basis.equivFun_symm_apply,map_sum ρ]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.smul_def,Algebra.smul_def,map_mul ρ,affineMap_base,affineMap_basis]

theorem affineMap_markGenerators (t : K) (r : Fin q) :
    (Ideal.span {algebraMap K[X] B (X-C t),b r}).map ρ =
      Ideal.span {algebraMap K'[X] B' (X-C (e t)),b' r} := by
  rw [Ideal.map_span,Set.image_pair,affineMap_base,affineMap_basis]
  simp

end

noncomputable section

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

variable {K K' : Type} [Field K] [Field K'] {n s u d : ℕ}
variable (e : K →+* K') {F : K[X]}
variable [srcIrred : Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [dstIrred : Fact (Irreducible (coverKummerPolynomial (F.map e) (n+1)))]
variable (D : SplitKummerInfinityData F (n+1) d)
variable (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (D' : SplitKummerInfinityData (F.map e) (n+1) d)
variable (hs' : (F.map e).Separable) (hq' : ((n+1 : ℕ) : K') ≠ 0)
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "B" => CoverAffineIntegral F Q
local notation "B'" => CoverAffineIntegral (F.map e) Q
local notation "b" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "b'" => affineMonomialBasis D'.zeta (splitInfinity_primitive D') hq' hs'.squarefree
local notation "ρ" => affineMap e F Q D.zeta (splitInfinity_primitive D) hq hs.squarefree
  D'.zeta (splitInfinity_primitive D') hq' hs'.squarefree
local notation "dec" => @DenseRefreshMod.read K _ F n d srcIrred D hs hq _
local notation "dec'" => @DenseRefreshMod.read K' _ (F.map e) n d dstIrred D' hs' hq' _

/-- Each physical row of the previous field handoff reads as the
affine image of that very same source row. -/
theorem read_mapped_bank (seed : DensePivotRun.State K Q u) (i : J) :
    dec' (DenseRefreshPivot.rows (FinishedFieldHandoff.mapState e seed) i) =
      ρ (dec (DenseRefreshPivot.rows seed i)) := by
  let src : J → K[X] := fun j => denseCertificatePolynomial (DenseRefreshPivot.rows seed i j)
  change (b').equivFun.symm _ = ρ ((b).equivFun.symm src)
  rw [affineMap_coords e F Q D.zeta (splitInfinity_primitive D) hq hs.squarefree
    D'.zeta (splitInfinity_primitive D') hq' hs'.squarefree src]
  apply congrArg ((b').equivFun.symm)
  funext j
  change denseCertificatePolynomial (DenseRefreshPivot.rows (FinishedFieldHandoff.mapState e seed) i j) =
    (denseCertificatePolynomial (DenseRefreshPivot.rows seed i j)).map e
  rw [FinishedFieldHandoff.rows_map,FinishedFieldHandoff.word_polynomial]

/-- This discharges the finite-span interface for an actually extended
ideal, using the same ordered finish packet and no regenerated basis. -/
theorem finished_span (p : FinishedFieldHandoff.Finished K Q u s) (I : Ideal B)
    (hSpan : Submodule.span K[X] (Set.range fun i => dec (DenseRefreshPivot.rows p.seed i)) =
      I.restrictScalars K[X]) :
    Submodule.span K'[X] (Set.range fun i => dec' (DenseRefreshPivot.rows
      (FinishedFieldHandoff.mapState e p.seed) i)) = (I.map ρ).restrictScalars K'[X] := by
  simp_rw [read_mapped_bank e D hs hq D' hs' hq']
  let R : B →+* B' := ρ
  exact mapped_ordered_span (Polynomial.mapRingHom e) R
    (affineMap_base e F Q D.zeta (splitInfinity_primitive D) hq hs.squarefree
      D'.zeta (splitInfinity_primitive D') hq' hs'.squarefree) b b'
    (affineMap_basis e F Q D.zeta (splitInfinity_primitive D) hq hs.squarefree
      D'.zeta (splitInfinity_primitive D') hq' hs'.squarefree) I _ hSpan

/-- The ramified point is the unique same marked prime after
extension, by its literal generators X−t and Y. -/
theorem marked_ideal_map (t : K) (ht : F.IsRoot t) :
    (@markedAffineCenter K _ F Q _ srcIrred hs t ht).asIdeal.map ρ =
      (@markedAffineCenter K' _ (F.map e) Q _ dstIrred hs' (e t) (ht.map e)).asIdeal := by
  have H := affineBranchGlobalPlace_generators (F := F) (q := Q) D.zeta (splitInfinity_primitive D) hq hs.squarefree
    t (branchRootProof F Q t ht) ht (stripRootDerivative F hs t ht)
  have H' := affineBranchGlobalPlace_generators (F := F.map e) (q := Q) D'.zeta (splitInfinity_primitive D') hq' hs'.squarefree
    (e t) (branchRootProof (F.map e) Q (e t) (ht.map e)) (ht.map e)
    (stripRootDerivative (F.map e) hs' (e t) (ht.map e))
  change (@markedAffineCenter K _ F Q _ srcIrred hs t ht).asIdeal = _ at H
  change (@markedAffineCenter K' _ (F.map e) Q _ dstIrred hs' (e t) (ht.map e)).asIdeal = _ at H'
  rw [H,H',affineFiberGenIdeal,affineFiberGenIdeal,Ideal.map_span,Set.image_pair,
    affineMap_raw,affineMap_raw,Polynomial.map_C,Polynomial.map_X]
  simp

theorem padded_ideal_map (t : K) (ht : F.IsRoot t) (I : Ideal B) (r : ℕ) :
    (I*(@markedAffineCenter K _ F Q _ srcIrred hs t ht).asIdeal^r).map ρ =
      I.map ρ * (@markedAffineCenter K' _ (F.map e) Q _ dstIrred hs' (e t) (ht.map e)).asIdeal^r := by
  rw [Ideal.map_mul,Ideal.map_pow,marked_ideal_map e D hs hq D' hs' hq' t ht]


end

noncomputable section RationalFibre

variable {K K' : Type} [Field K] [Field K']

/-- The downstairs rational coordinate is extended unchanged as a
principal generator, whether or not its fibre ideal is prime. -/
def rationalFibre (F : K[X]) (q : ℕ) (t : K) : Ideal (Chart F q) :=
  Ideal.span {algebraMap K[X] (Chart F q) (X-C t)}

def fibrePoly (F : K[X]) (q : ℕ) (t : K) : K[X] := X^q-C (F.eval t)

theorem fibrePoly_exact (F : K[X]) (q : ℕ) (t : K) :
    (equation F q).map (evalRingHom t) = fibrePoly F q t := by simp [equation,fibrePoly]

def rationalResidue (F : K[X]) (q : ℕ) (t : K) : Chart F q →+* AdjoinRoot (fibrePoly F q t) :=
  AdjoinRoot.map (evalRingHom t) (equation F q) (fibrePoly F q t)
    ((fibrePoly_exact F q t).symm ▸ dvd_rfl)

theorem rationalResidue_mk (F : K[X]) (q : ℕ) (t : K) (p : K[X][X]) :
    rationalResidue F q t (AdjoinRoot.mk (equation F q) p) =
      AdjoinRoot.mk (fibrePoly F q t) (p.map (evalRingHom t)) := by
  rw [rationalResidue,AdjoinRoot.map,AdjoinRoot.lift_mk,← eval₂_map,← AdjoinRoot.algebraMap_eq,
    ← Polynomial.aeval_def,AdjoinRoot.aeval_eq]

theorem rationalResidue_surjective (F : K[X]) (q : ℕ) (t : K) :
    Function.Surjective (rationalResidue F q t) := by
  intro z
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨a,rfl⟩ := Polynomial.map_surjective (evalRingHom t) (fun u => ⟨C u,eval_C⟩) p
  exact ⟨AdjoinRoot.mk _ a,rationalResidue_mk F q t a⟩

private theorem evalMap_eq_zero (t : K) (p : K[X][X]) :
    p.map (evalRingHom t) = 0 ↔ C (X-C t) ∣ p := by
  rw [C_dvd_iff_dvd_coeff]
  constructor
  · intro hp i
    apply dvd_iff_isRoot.mpr
    change evalRingHom t (p.coeff i) = 0
    rw [← coeff_map,hp,coeff_zero]
  · intro hp
    ext i
    have H := dvd_iff_isRoot.mp (hp i)
    change evalRingHom t (p.coeff i) = 0 at H
    rw [coeff_map,coeff_zero,H]

/-- This is the kernel on the full affine fibre. It is not replaced
by the kernel of one factor when new rational points appear. -/
theorem rationalResidue_ker (F : K[X]) (q : ℕ) (t : K) :
    RingHom.ker (rationalResidue F q t) = rationalFibre F q t := by
  apply le_antisymm
  · intro z hz
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
    rw [RingHom.mem_ker,rationalResidue_mk,AdjoinRoot.mk_eq_zero] at hz
    obtain ⟨a,ha⟩ := hz
    obtain ⟨b,hb⟩ := Polynomial.map_surjective (evalRingHom t) (fun u => ⟨C u,eval_C⟩) a
    have H : (p-equation F q*b).map (evalRingHom t) = 0 := by
      rw [Polynomial.map_sub,Polynomial.map_mul,hb,fibrePoly_exact,ha,sub_self]
    obtain ⟨c,hc⟩ := (evalMap_eq_zero t _).mp H
    have hd : p = C (X-C t)*c + equation F q*b := sub_eq_iff_eq_add.mp hc
    rw [hd,map_add,map_mul,map_mul,AdjoinRoot.mk_self,zero_mul,add_zero]
    apply Ideal.mul_mem_right
    exact Ideal.subset_span (by simp [AdjoinRoot.algebraMap_eq,AdjoinRoot.mk_C])
  · apply Ideal.span_le.mpr
    intro z hz
    obtain rfl : z = algebraMap K[X] (Chart F q) (X-C t) := by simpa using hz
    change rationalResidue F q t (algebraMap K[X] (Chart F q) (X-C t)) = 0
    rw [AdjoinRoot.algebraMap_eq,rationalResidue,AdjoinRoot.map_of]
    simp

theorem chartMap_rationalFibre (e : K →+* K') (F : K[X]) (q : ℕ) (t : K) :
    (rationalFibre F q t).map (chartMap e F q) = rationalFibre (F.map e) q (e t) := by
  rw [rationalFibre,Ideal.map_span,Set.image_singleton,chartMap_base,rationalFibre]
  simp

/-- Irreducible specialized equation gives a single closed prime. -/
theorem rationalFibre_maximal (F : K[X]) (q : ℕ) (t : K) (h : Irreducible (fibrePoly F q t)) :
    (rationalFibre F q t).IsMaximal := by
  let : Fact (Irreducible (fibrePoly F q t)) := ⟨h⟩
  rw [← rationalResidue_ker]
  exact RingHom.ker_isMaximal_of_surjective _ (rationalResidue_surjective F q t)

def rationalPoint (F : K[X]) (q : ℕ) (t a : K) (h : a^q = F.eval t) : Ideal (Chart F q) :=
  RingHom.ker (evalPoint F q t a h).toRingHom

theorem rationalPoint_maximal (F : K[X]) (q : ℕ) (t a : K) (h : a^q = F.eval t) :
    (rationalPoint F q t a h).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun x => ⟨algebraMap K (Chart F q) x,
    (evalPoint F q t a h).commutes x⟩)

theorem rationalPoint_distinct (F : K[X]) (q : ℕ) (t a b : K) (ha : a^q = F.eval t)
    (hb : b^q = F.eval t) (hab : a ≠ b) :
    rationalPoint F q t a ha ≠ rationalPoint F q t b hb := by
  intro h
  let z := yCoord F q-algebraMap K (Chart F q) a
  have ha₀ : z ∈ rationalPoint F q t a ha := by
    change evalPoint F q t a ha z = 0
    simp [z]
  have hb₀ : z ∈ rationalPoint F q t b hb := h ▸ ha₀
  change evalPoint F q t b hb z = 0 at hb₀
  exact hab (sub_eq_zero.mp (by simpa [z] using hb₀)).symm

/-- A supplied complete two-factor specialization gives the exact
product of the two distinct closed primes, each once. Both primes
are actual point kernels on this chart, not assumed equal to the old
prime before extending the field. -/
theorem rationalFibre_two (F : K[X]) (q : ℕ) (t a b : K) (ha : a^q = F.eval t)
    (hb : b^q = F.eval t) (hab : a ≠ b)
    (hSplit : fibrePoly F q t = (X-C a)*(X-C b)) :
    rationalFibre F q t = rationalPoint F q t a ha * rationalPoint F q t b hb := by
  let Ia := rationalPoint F q t a ha
  let Ib := rationalPoint F q t b hb
  let : Ia.IsMaximal := rationalPoint_maximal F q t a ha
  let : Ib.IsMaximal := rationalPoint_maximal F q t b hb
  have hI : IsCoprime Ia Ib := Ideal.isCoprime_of_isMaximal (rationalPoint_distinct F q t a b ha hb hab)
  rw [← rationalResidue_ker,Ideal.mul_eq_inf_of_isCoprime hI]
  ext z
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective z
  rw [Ideal.mem_inf,RingHom.mem_ker,rationalResidue_mk,AdjoinRoot.mk_eq_zero,hSplit]
  change ((X-C a)*(X-C b)) ∣ p.map (evalRingHom t) ↔
    evalPoint F q t a ha (AdjoinRoot.mk (equation F q) p) = 0 ∧
    evalPoint F q t b hb (AdjoinRoot.mk (equation F q) p) = 0
  have ha' : p.eval₂ (evalRingHom t) a = (p.map (evalRingHom t)).eval a := by rw [eval_map]
  have hb' : p.eval₂ (evalRingHom t) b = (p.map (evalRingHom t)).eval b := by rw [eval_map]
  rw [evalPoint_mk,evalPoint_mk,ha',hb']
  change ((X-C a)*(X-C b)) ∣ p.map (evalRingHom t) ↔
    (p.map (evalRingHom t)).IsRoot a ∧ (p.map (evalRingHom t)).IsRoot b
  rw [← dvd_iff_isRoot,← dvd_iff_isRoot]
  refine ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,fun h => ?_⟩
  exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).mul_dvd h.1 h.2

end RationalFibre
end PrimeFieldFactorization.RiemannRoch.AffineFieldExtension
