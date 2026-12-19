module

public import FactorizationAlgebra.BranchCorrectingValue
public import FactorizationAlgebra.MarkedReplyAdapter

@[expose] public section

open scoped BigOperators Polynomial
open Polynomial
open PrimeFieldFactorization

namespace FactorizationAlgebra.CyclicCoverMarks

noncomputable section

variable {K : Type*} [Field K]
variable (F : K[X]) (q : ℕ) [NeZero q]
theorem branchRootProof (t : K) (ht : F.IsRoot t) : (0 : K) ^ q = F.eval t := by
  rw [zero_pow (NeZero.ne q)]
  exact ht.symm

/-- Single simultaneous evaluation on the actual curve chart at (T,0).
The variable T is the class of X in the original mark algebra. -/
def commonAffineMark : Chart F q →+* MarkAlgebra F :=
  AdjoinRoot.lift (eval₂RingHom (AdjoinRoot.of F) (AdjoinRoot.root F)) 0 (by
    simp [equation, coe_eval₂RingHom, zero_pow (NeZero.ne q), AdjoinRoot.eval₂_root])

theorem commonAffineMark_mk (P : K[X][X]) :
    commonAffineMark F q (AdjoinRoot.mk (equation F q) P) = AdjoinRoot.mk F (P.coeff 0) := by
  rw [commonAffineMark, AdjoinRoot.lift_mk, eval₂_at_zero, coe_eval₂RingHom]
  exact AdjoinRoot.aeval_eq _

theorem commonAffineMark_specializes (t : K) (ht : F.IsRoot t) (z : Chart F q) :
    markSpecialization F t ht (commonAffineMark F q z) =
      branchEval F q t (branchRootProof F q t ht) z := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective z
  rw [commonAffineMark_mk, mark_specialization_mk]
  exact (finite_mark_value F q t (branchRootProof F q t ht) P).symm

variable [Fact (Irreducible (coverKummerPolynomial F q))]

/-- A supplied common fraction is a pair on the one affine chart with
a single cross-multiplied identity in the common function field; no
coordinate is permitted to use a separately rescaled field element. -/
structure CommonBranchFraction (h : CoverFunctionField F q) where
  numerator : Chart F q
  denominator : Chart F q
  sameValue : coverChartMap F q numerator = h * coverChartMap F q denominator
  regular : ∀ t (ht : F.IsRoot t),
    branchEval F q t (branchRootProof F q t ht) denominator ≠ 0

section Finite

variable [Fintype K] [DecidableEq K]

/-- The arithmetic inverse candidate in A, not a tuple of inverses or an
inversion assumption. It needs the local regularity proof below. -/
def commonBranchInverse {h : CoverFunctionField F q} (r : CommonBranchFraction F q h) :
    MarkAlgebra F :=
  (commonAffineMark F q r.denominator) ^ (Fintype.card K - 2)

def commonBranchResidue {h : CoverFunctionField F q} (r : CommonBranchFraction F q h) :
    MarkAlgebra F :=
  commonAffineMark F q r.numerator * commonBranchInverse F q r

theorem commonBranchInverse_spec (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    {h : CoverFunctionField F q} (r : CommonBranchFraction F q h) :
    commonAffineMark F q r.denominator * commonBranchInverse F q r = 1 := by
  apply sub_eq_zero.mp
  apply mark_zero_of_all_specializations F hm hs hsep
  intro t ht
  simp only [map_sub, map_mul, map_one, sub_eq_zero]
  let a := markSpecialization F t ht (commonAffineMark F q r.denominator)
  have han : a ≠ 0 := by
    dsimp [a]
    rw [commonAffineMark_specializes]
    exact r.regular t ht
  have hc : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have he : Fintype.card K - 2 + 1 = Fintype.card K - 1 := by omega
  change a * markSpecialization F t ht
    (commonAffineMark F q r.denominator ^ (Fintype.card K - 2)) = 1
  rw [map_pow]
  change a * a ^ (Fintype.card K - 2) = 1
  rw [← pow_succ', he]
  exact FiniteField.pow_card_sub_one_eq_one a han

theorem commonBranchResidue_specializes {h : CoverFunctionField F q} (r : CommonBranchFraction F q h)
    (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (t : K) (ht : F.IsRoot t) :
    let ev := branchEval F q t (branchRootProof F q t ht)
    markSpecialization F t ht (commonBranchResidue F q r) = ev r.numerator / ev r.denominator := by
  let sp := markSpecialization F t ht
  let ev := branchEval F q t (branchRootProof F q t ht)
  have hi := congrArg sp (commonBranchInverse_spec F q hm hs hsep r)
  rw [map_mul, map_one, commonAffineMark_specializes] at hi
  change ev r.denominator * sp (commonBranchInverse F q r) = 1 at hi
  have hx : sp (commonBranchInverse F q r) = (ev r.denominator)⁻¹ := by
    rw [← one_div, eq_div_iff (r.regular t ht), mul_comm]
    exact hi
  change sp (commonBranchResidue F q r) = _
  rw [commonBranchResidue, map_mul, hx, commonAffineMark_specializes, div_eq_mul_inv]

/-- A projected value is the checked nonzero literal residue of *the same*
actual correcting function in the branch DVR. The witness u is the
order-zero unit supplied by BranchCorrectingValue, not an arbitrary label. -/
theorem commonBranchResidue_matches_unit {h : CoverFunctionField F q}
    (r : CommonBranchFraction F q h) (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (t : K) (ht : F.IsRoot t)
    (u : (BranchRing F q t (branchRootProof F q t ht))ˣ)
    (hu : h = branchFieldMap F q t (branchRootProof F q t ht) u) :
    markSpecialization F t ht (commonBranchResidue F q r) =
        localResidue (branchEval F q t (branchRootProof F q t ht)) (u : BranchRing F q t _) ∧
    markSpecialization F t ht (commonBranchResidue F q r) ≠ 0 := by
  let hp := branchRootProof F q t ht
  let d : markDenominators (branchEval F q t hp) := ⟨r.denominator, r.regular t ht⟩
  have hrep : branchFieldMap F q t hp (IsLocalization.mk' (BranchRing F q t hp) r.numerator d) = h := by
    change IsLocalization.lift _ (IsLocalization.mk' (BranchRing F q t hp) r.numerator d) = h
    apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
    exact r.sameValue.trans (mul_comm _ _)
  have hr := branchValue_matches_representation F q t hp h u hu r.numerator d hrep
  have he := (commonBranchResidue_specializes F q r hm hs hsep t ht).trans hr.symm
  exact ⟨he, he.trans_ne ((localResidue_ne_zero_iff_unit _ _).mpr u.isUnit)⟩


/-- The common mark arithmetic is sufficient to glue a *supplied* finite
cover of regular fractions. Lift each scale by the monic representative
of its class, not by a list of roots. -/
def liftCommonMarkScale (hm : F.Monic) (a : MarkAlgebra F) : Chart F q :=
  AdjoinRoot.of (equation F q) (AdjoinRoot.modByMonicHom hm a)

omit [Fact (Irreducible (coverKummerPolynomial F q))] [Fintype K] [DecidableEq K] in
theorem commonAffineMark_liftScale (hm : F.Monic) (a : MarkAlgebra F) :
    commonAffineMark F q (liftCommonMarkScale F q hm a) = a := by
  rw [liftCommonMarkScale, commonAffineMark, AdjoinRoot.lift_of, coe_eval₂RingHom]
  rw [show (AdjoinRoot.modByMonicHom hm a).eval₂ (AdjoinRoot.of F) (AdjoinRoot.root F) =
      AdjoinRoot.mk F (AdjoinRoot.modByMonicHom hm a) from AdjoinRoot.aeval_eq _]
  exact AdjoinRoot.mk_leftInverse hm a

/-- Each pair (N,D) represents the same h where D is invertible. A zero
denominator at one mark is permitted; the collection must cover all marks.
Weights multiply N and D together and preserve the actual field identity. -/
def patchBranchFractions (hm : F.Monic) :
    List (Chart F q × Chart F q) → Chart F q × Chart F q
  | [] => (0,0)
  | nd :: tail =>
    let d := commonAffineMark F q nd.2
    let a := d ^ (Fintype.card K - 2)
    let b := 1 - a * d
    let rs := patchBranchFractions hm tail
    (liftCommonMarkScale F q hm a * nd.1 + liftCommonMarkScale F q hm b * rs.1,
     liftCommonMarkScale F q hm a * nd.2 + liftCommonMarkScale F q hm b * rs.2)

omit [DecidableEq K] in
theorem patchBranchFractions_sameValue (hm : F.Monic) (h : CoverFunctionField F q)
    (rs : List (Chart F q × Chart F q))
    (hr : ∀ nd ∈ rs, coverChartMap F q nd.1 = h * coverChartMap F q nd.2) :
    coverChartMap F q (patchBranchFractions F q hm rs).1 =
      h * coverChartMap F q (patchBranchFractions F q hm rs).2 := by
  induction rs with
  | nil => simp [patchBranchFractions]
  | cons nd tail ih =>
    have hnd := hr nd (by simp)
    have ht := ih (fun p hp => hr p (List.mem_cons_of_mem _ hp))
    simp only [patchBranchFractions, map_add, map_mul, hnd, ht]
    ring

omit [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem patchBranchFractions_denom_proj (hm : F.Monic)
    (rs : List (Chart F q × Chart F q)) (t : K) (ht : F.IsRoot t)
    (hcover : ∃ nd ∈ rs,
      markSpecialization F t ht (commonAffineMark F q nd.2) ≠ 0) :
    markSpecialization F t ht (commonAffineMark F q (patchBranchFractions F q hm rs).2) = 1 := by
  let sp := markSpecialization F t ht
  induction rs with
  | nil => simp at hcover
  | cons nd tail ih =>
    let d := sp (commonAffineMark F q nd.2)
    have he : Fintype.card K - 2 + 1 = Fintype.card K - 1 := by
      have hc : 2 ≤ Fintype.card K := Fintype.one_lt_card
      omega
    change sp (commonAffineMark F q (patchBranchFractions F q hm (nd :: tail)).2) = 1
    simp only [patchBranchFractions, map_add, map_mul, commonAffineMark_liftScale,
      map_sub, map_pow, map_one]
    change d ^ (Fintype.card K - 2) * d + (1 - d ^ (Fintype.card K - 2) * d) *
      sp (commonAffineMark F q (patchBranchFractions F q hm tail).2) = 1
    by_cases hd : d = 0
    · have htail : ∃ p ∈ tail, sp (commonAffineMark F q p.2) ≠ 0 := by
        obtain ⟨p,hp,hpn⟩ := hcover
        rcases List.mem_cons.mp hp with rfl | hm'
        · exact False.elim (hpn hd)
        · exact ⟨p,hm',hpn⟩
      simp only [hd, mul_zero, sub_zero, one_mul, zero_add]
      exact ih htail
    · rw [← pow_succ, he, FiniteField.pow_card_sub_one_eq_one d hd]
      simp

/-- Build one literal common fraction from supplied same-function pairs
and their coverage certificate. The resulting denominator is exactly
one in A. This is a glue step, not a way to acquire the input pairs. -/
def commonBranchFractionOfCover (hm : F.Monic) (h : CoverFunctionField F q)
    (rs : List (Chart F q × Chart F q))
    (hr : ∀ nd ∈ rs, coverChartMap F q nd.1 = h * coverChartMap F q nd.2)
    (hc : ∀ t (ht : F.IsRoot t), ∃ nd ∈ rs,
      markSpecialization F t ht (commonAffineMark F q nd.2) ≠ 0) :
    CommonBranchFraction F q h where
  numerator := (patchBranchFractions F q hm rs).1
  denominator := (patchBranchFractions F q hm rs).2
  sameValue := patchBranchFractions_sameValue F q hm h rs hr
  regular := by
    intro t ht
    rw [← commonAffineMark_specializes F q t ht, patchBranchFractions_denom_proj F q hm rs t ht (hc t ht)]
    exact one_ne_zero

theorem commonBranchFractionOfCover_denom_one (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable)
    (h : CoverFunctionField F q) (rs : List (Chart F q × Chart F q))
    (hr : ∀ nd ∈ rs, coverChartMap F q nd.1 = h * coverChartMap F q nd.2)
    (hc : ∀ t (ht : F.IsRoot t), ∃ nd ∈ rs,
      markSpecialization F t ht (commonAffineMark F q nd.2) ≠ 0) :
    commonAffineMark F q (commonBranchFractionOfCover F q hm h rs hr hc).denominator = 1 := by
  apply sub_eq_zero.mp
  apply mark_zero_of_all_specializations F hm hs hsep
  intro t ht
  rw [map_sub, map_one]
  rw [show markSpecialization F t ht
      (commonAffineMark F q (commonBranchFractionOfCover F q hm h rs hr hc).denominator) = 1 from
    patchBranchFractions_denom_proj F q hm rs t ht (hc t ht), sub_self]

end Finite

end

end FactorizationAlgebra.CyclicCoverMarks
