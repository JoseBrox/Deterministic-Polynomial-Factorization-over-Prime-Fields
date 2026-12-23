module

public import RetainedPrimaryReachedAuxF19

/-! Inspect the one proof-chosen auxiliary chart of the controlled
F₁₉ multiplicity-two target in the literal cubic coefficient field.
The norm word and its selected normalization are on that same chart;
this test does not supply a transported live dividend. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryReachedCanonicalAuxF19
noncomputable section

open PrimaryFirstWindowF19 (actual originalPolynomial)
open ReachedScalarAuthF19 (target)
open FinishedFieldHandoff (mapWord)
open ReachedWindowNorm (AuxChart)

local instance canonicalAuxNineteen : Fact (Nat.Prime 19) := ⟨by decide⟩
local instance canonicalAuxThree : Fact (Nat.Prime (2+1)) := ⟨by decide⟩
local notation "k" => ZMod 19
local notation "K" => PrimaryFirstWindow.Coefficient actual
local notation "ι" => algebraMap k K
local notation "F" => PrimaryFirstWindow.polynomial actual
local notation "D" => PrimaryFirstWindow.chart actual
local notation "φ" => denseCertificatePolynomial

def auxChart : AuxChart F (2+1) 1 (D).zeta :=
  AuxChart.choose PrimaryReachedAuxF19.literal_multiplicity_two_auxiliary

theorem same_chart_and_mark :
    auxChart.data.zeta = algebraMap K auxChart.E (D).zeta ∧
    auxChart.data.S = normalizedHensel (2+1) (fun j => (auxChart.polynomial).reverse.coeff j) ∧
    auxChart.HasNorm (ι 1) (mapWord ι target) 2 :=
  ⟨auxChart.deckScalar,auxChart.hensel,
    AuxChart.choose_hasNorm PrimaryReachedAuxF19.literal_multiplicity_two_auxiliary⟩

theorem exact_chosen_word :
    let _ := auxChart.irreducibleFact
    ∃ a : (CoverFunctionField auxChart.polynomial (2+1))ˣ,
      Algebra.norm (RatFunc auxChart.E) (a : CoverFunctionField auxChart.polynomial (2+1)) =
        algebraMap auxChart.E[X] (RatFunc auxChart.E)
          (C 4 * (X-C 1)^2) := by
  let _ := auxChart.irreducibleFact
  obtain ⟨_,a,_,ha,_⟩ := same_chart_and_mark.2.2
  have H := FinishedFieldHandoff.word_polynomial (algebraMap K auxChart.E) (mapWord ι target)
  rw [PrimaryReachedDescentF19.actual_mapped_shape] at H
  refine ⟨a,ha.trans ?_⟩
  rw [H,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_X,Polynomial.map_C,map_ofNat,map_one]

end
end PrimeFieldFactorization.RiemannRoch.PrimaryReachedCanonicalAuxF19
