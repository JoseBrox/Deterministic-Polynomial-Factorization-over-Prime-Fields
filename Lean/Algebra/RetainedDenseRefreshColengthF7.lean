module

public import FactorizationAlgebra.RetainedDenseRefreshColength
public import RetainedDenseRefreshPivotF7
public import Mathlib.Algebra.Field.ZMod
meta import FactorizationAlgebra.RetainedDenseRefreshColength
meta import RetainedDenseRefreshPivotF7
meta import Mathlib.Algebra.Field.ZMod

/-! The small F7 regression reads the same physical pivot degree sum
and exercises the padding arithmetic only. The genuine symbolic F7
case ties the actual emitted ordered bank to its quotient dimension,
without interpreting the full issued norm lift. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshColengthF7
open DenseRefreshColength
open DenseRefreshPivotF7 (smallModulus smallMatrix smallShift)
open DenseRefreshModF7 (encode read_encode)

local notation "k" => ZMod 7
local instance refreshColengthF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩

def observed : Option (List ℕ × ℕ × ℕ) := do
  let native ← DenseRefreshKernel.solve smallMatrix
  let bank : DenseRefreshKernel.Output k 1 2 := ⟨smallModulus,native⟩
  let .done out _ := DenseRefreshPivot.run bank smallShift | none
  let d := DenseRefreshPivot.degreeSum out
  pure (List.ofFn (DenseRefreshPivot.pivotDegree out), d,paddingFromDegree 2 d)

#eval show IO Unit from do
  let re := observed
  if re ≠ some ([1,0],1,1) then
    throw (IO.userError ("wrong small pivot degrees or arithmetic padding: " ++ reprStr re))
  IO.println (repr re)

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left weights)
open DenseComplementaryPacketF7 (gRows)
open DenseReducedSeedF7 (monicRows monicRows_exact)
open DenseReducedGradesF7 (alphaWords)
open DensePivotIdealF7 (I)

local notation "Q" => (2+1)
local notation "J" => Fin Q
local notation "W" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial
local notation "dec" => DenseRefreshMod.read D hsep h3
local instance refreshColengthF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance refreshColengthF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance refreshColengthF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance refreshColengthF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf

noncomputable section

private theorem fRows_exact : φ fRows = F := by
  unfold denseCertificatePolynomial
  rw [Fin.sum_univ_four]
  simp [fRows,F,← C_mul_X_pow_eq_monomial,show (6 : k) = -1 by decide]
  ring

private theorem wAffine (p : P) : 0 ≤ W (.inl p) := by
  have H := alternateRoundedEffective_nonnegative (.inl p)
  rwa [add_apply,baseInfinityPullback_eq_all,infinityDivisorOfSheets_affine,add_zero] at H

set_option maxHeartbeats 1500000 in
/-- The genuine [1,1,6] issued return's physical pivot bank gives its
exact pre-padding colength. Padding arithmetic is linked to geometric
padding only under the explicit no-infinity observation for this Z. -/
theorem issued_pivot_colength :
    ∃ (frame : DenseReducedN4Frame.Output k Q 3 4)
      (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp W)
      (o : DenseN4Refresh.Output B Lf V),
      DenseReducedN4Frame.run alternatePort (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some frame ∧
      frame.roots = #v[1,1,6] ∧
      DenseReducedN4Leading.mount fRows gRows 1 1 alphaWords frame = some input ∧
      DenseN4Refresh.run D hsep h3 tp row alternateMarkedRoot input = some o ∧
      let num := (encode o.numerator).num
      let den := (encode o.denominator).num
      ∃ bank, DenseRefreshKernel.run (n := 2) (by decide) fRows monicRows (2 : k) num den frame.rows = some bank ∧
        ∃ (out : DensePivotRun.State k Q (DenseRefreshPivot.width bank weights)) (credit : ℕ),
          DenseRefreshPivot.run bank weights = .done out credit ∧
          let Z := postNormOrbitMaximum D (W-divD o.unit)
          let E := effectiveAffineIdeal (roundedOrbitExponents Z)
          Module.Finite k (B ⧸ E) ∧ Module.finrank k (B ⧸ E) = DenseRefreshPivot.degreeSum out ∧
          ((∀ j : J, Z (.inr j) = 0) →
            paddingFromDegree Q (DenseRefreshPivot.degreeSum out) = DenseN4Refresh.padding Z) := by
  obtain ⟨frame,input,row,o,hframe,hroot,hinput,horun,bank,hbank,out,credit,hout,_,hp,_,c,hc⟩ :=
    DenseRefreshPivotF7.issued_full_pivot
  obtain ⟨_,_,_,hb,hcross,_⟩ :=
    DenseN4Refresh.run_parts D hsep h3 tp row alternateMarkedRoot input o horun
  let Z := postNormOrbitMaximum D (W-divD o.unit)
  let E := effectiveAffineIdeal (roundedOrbitExponents Z)
  let num := (encode o.numerator).num
  let den := (encode o.denominator).num
  obtain ⟨native,_,hRaw⟩ := DenseRefreshKernel.run_parts (n := 2) (by decide)
    fRows monicRows (2 : k) num den frame.rows bank hbank
  have hm : bank.modulusWord = DenseRefreshMatrix.literalModulus fRows monicRows (2 : k) den :=
    congrArg DenseRefreshKernel.Output.modulusWord hRaw
  have hg : (φ monicRows).Monic := by
    rw [monicRows_exact]
    exact Polynomial.monic_normalize alternateNextNormPolynomial_ne_zero
  have hgd : postNormPrefix D W Q = divD
      (Units.mk0 (coverPolynomial F Q (φ monicRows)) (basePolynomial_map_ne_zero hg.ne_zero)) := by
    simpa only [monicRows_exact,uniformOrbit_normalize_divisor D _ alternateNextNormPolynomial_ne_zero]
      using alternateRounded_fullOrbit
  have hbr : dec den ≠ 0 := (read_encode _).symm ▸ hb
  obtain ⟨hH,_⟩ := DenseRefreshMod.modulus_mem D hsep h3 fRows fRows_exact monicRows hg.ne_zero
    den hbr W wAffine I rfl hgd
  have hM : (φ bank.modulusWord).Monic := by
    rw [hm,DenseRefreshMatrix.literalModulus_exact fRows monicRows (2 : k) den
      (fRows_exact.symm ▸ D.monic.ne_zero) hH]
    exact monic_normalize (mul_ne_zero (fRows_exact.symm ▸ D.monic.ne_zero) hH)
  have he : algebraMap k[X] B (φ bank.modulusWord) ∈ E := by
    rw [hm]
    exact DenseRefreshMatrix.returned_contains_modulus D hsep h3 fRows fRows_exact monicRows
      hg.ne_zero I W rfl wAffine hgd num den o (read_encode _) (read_encode _) hb hcross
  obtain ⟨hFin,hCol⟩ := pivot_colength D hsep h3 weights E out hp c hc _ hM he
  refine ⟨frame,input,row,o,hframe,hroot,hinput,horun,bank,hbank,out,credit,hout,hFin,hCol,?_⟩
  intro hFinite
  exact padding_from_colength Z (postNormOrbitMaximum_nonnegative D _) hFinite out hFin hCol

end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshColengthF7
