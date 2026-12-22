module

public import FactorizationAlgebra.RetainedDenseRefreshKernel
public import RetainedDenseRefreshMatrixF7
public import RetainedDenseRefreshModF7
public import Mathlib.Algebra.Field.ZMod

/-! Two kernel proofs. The independent small F7 matrix actually enters
the native solver and its constant x-slot is excluded in every emitted
native generator. The authentic issued F7 second norm return obtains an
exact redundant pre-padding spanning packet, with proof-side encoding
of its retained wrap. Neither fixture interprets the full issued solve. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshKernelF7
open DenseRefreshKernel
open DenseRefreshMatrix (xWord)

local notation "k" => ZMod 7
local instance refreshKernelF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- This is the actual checked synthetic 2X-to-X matrix, not an
assumed list of nullspace vectors. A nonzero modulus generator and the
native exclusion are distinct observations. -/
theorem synthetic_emitted :
    ∃ native, solve DenseRefreshMatrixF7.M = some native ∧
      let o : Output k 1 2 := ⟨DenseRefreshMatrixF7.monicWord,native⟩
      (∀ j : Fin (size 1 (denseMaskDegree o.modulusWord)-o.kernel.pivots),
        o.words (.inl j) 0 ⟨0,by unfold Output.width; omega⟩ = 0) ∧
      o.words (.inr (1 : Fin 2)) 1 ⟨1,by unfold Output.width; omega⟩ = 1 := by
  let M := DenseRefreshMatrixF7.monicWord
  obtain ⟨native,hNative⟩ := solve_total DenseRefreshMatrixF7.M
  let out : Output k 1 2 := ⟨M,native⟩
  refine ⟨native,hNative,?_,?_⟩
  · intro j
    let x := take (native.nativeColumn j)
    have hK : DenseRefreshMatrixF7.M.mulVec x = 0 := solve_native_mem _ _ hNative j
    have H : x DenseRefreshMatrixF7.column = 0 := by
      by_contra he
      exact DenseRefreshMatrixF7.rejects_constant x he hK
    change denseCertificateRead (xWord x 0) 0 = 0
    rw [denseCertificateRead,dite_eq_left (show 0 < denseMaskDegree M by
      change 0 < DenseRefreshMatrixF7.degree
      rw [DenseRefreshMatrixF7.actual_degree]
      decide)]
    exact H
  · change denseCertificateRead M 1 = 1
    have H := congrArg (fun p : k[X] => p.coeff 1) DenseRefreshMatrixF7.monic_poly
    rwa [denseCertificatePolynomial_coeff,coeff_X_one] at H

open FirstMarkPositiveF7 FirstAlternateF7
open StreamingPivotBankF7 (fRows left)
open DenseComplementaryPacketF7 (gRows)
open DenseReducedSeedF7 (monicRows monicRows_exact)
open DenseReducedGradesF7 (alphaWords)
open DensePivotIdealF7 (I)
open DenseRefreshModF7 (encode read_encode)

local notation "J" => Fin (2+1)
local notation "Q" => (2+1)
local notation "W" => alternateRoundedSigned
local notation "φ" => denseCertificatePolynomial
local notation "dec" => DenseRefreshMod.read D hsep h3
local instance refreshKernelF7irred : Fact (Irreducible (coverKummerPolynomial F (2+1))) := ⟨hI⟩
local instance refreshKernelF7finite : FiniteDimensional Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).1
local instance refreshKernelF7galois : IsGalois Kb Lf :=
  (coverKummer_hilbert90_hypotheses F hp 0 ht hder' 2 hz).2.1
local instance refreshKernelF7dedekind : IsDedekindDomain B := integralClosure.isDedekindDomain k[X] Kb Lf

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
/-- The selected word, finite frame and original marked return are the
literal previously issued F7 ones. Coverage is of the pre-padding
affine ideal and uses the same fixed orbit packets, not newly proposed
columns. The native output is kernel-certified, not a numerical trace. -/
theorem issued_pre_padding_span :
    ∃ (out : DenseReducedN4Frame.Output k Q 3 4)
      (input : DenseReducedN4Leading.Input k Q 3 4) (row : PostFirstNormRows D hsep tp W)
      (o : DenseN4Refresh.Output B Lf V),
      DenseReducedN4Frame.run alternatePort (n := 2) (by decide)
        fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 = some out ∧
      out.roots = #v[1,1,6] ∧
      DenseReducedN4Leading.mount fRows gRows 1 1 alphaWords out = some input ∧
      DenseN4Refresh.run D hsep h3 tp row alternateMarkedRoot input = some o ∧
      let a := (encode o.numerator).num
      let br := (encode o.denominator).num
      ∃ bank, run (n := 2) (by decide) fRows monicRows (2 : k) a br out.rows = some bank ∧
        Submodule.span k[X] (Set.range fun i : bank.Generator => dec (bank.words i)) =
          (effectiveAffineIdeal
            (roundedOrbitExponents (postNormOrbitMaximum D (W-divD o.unit)))).restrictScalars k[X] := by
  obtain ⟨out,input,row,o,_,hout,hroot,hinput,horun,_,_,_,hb,hcross,_⟩ := DenseN4RefreshF7.issued_refresh
  obtain ⟨_,_,_,pkts,hpkts,hSem,_⟩ := DenseReducedGradesF7.issued_all_grade_semantics
  have H := (DenseReducedN4Frame.run_read alternatePort (n := 2) (by decide)
    fRows monicRows (2 : k) 1 1 left 2 gRows 0 tp 0 pkts 2 hpkts).symm.trans hout
  unfold DenseReducedN4Frame.fromPackets at H
  obtain ⟨xs,_,hxs⟩ := Option.bind_eq_some_iff.mp H
  obtain ⟨_,_,hEq⟩ := Option.map_eq_some_iff.mp hxs
  have hrows : out.rows = pkts :=
    (congrArg (fun a : DenseReducedN4Frame.Output k Q 3 4 => a.rows) hEq).symm
  have hbld : DenseReducedGrades.build (n := 2) (by decide) fRows monicRows (2 : k) 1 1 left 2 =
      some (out.rows,2) := by rw [hrows]; exact hpkts
  have hSem' : DenseReducedGrades.Semantics D hsep W out.rows := hrows.symm ▸ hSem
  let a := (encode o.numerator).num
  let br := (encode o.denominator).num
  obtain ⟨bank,hbank⟩ := run_total (n := 2) (by decide) fRows monicRows (2 : k) a br out.rows
  refine ⟨out,input,row,o,hout,hroot,hinput,horun,bank,hbank,?_⟩
  have hg : (φ monicRows).Monic := by
    rw [monicRows_exact]
    exact Polynomial.monic_normalize alternateNextNormPolynomial_ne_zero
  have hgd : postNormPrefix D W Q = divD
      (Units.mk0 (coverPolynomial F Q (φ monicRows)) (basePolynomial_map_ne_zero hg.ne_zero)) := by
    simpa only [monicRows_exact,uniformOrbit_normalize_divisor D _ alternateNextNormPolynomial_ne_zero]
      using alternateRounded_fullOrbit
  exact returned_words_span D hsep h3 (by decide) fRows fRows_exact monicRows hg.ne_zero
    I W rfl wAffine hsplit hgd 1 1 left 2 out.rows 2 hbld hSem'
    a br o (read_encode _) (read_encode _) hb hcross bank hbank

end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshKernelF7
