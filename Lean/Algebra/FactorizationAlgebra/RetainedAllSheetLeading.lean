import FactorizationAlgebra.RetainedDenseReducedN4Leading

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace DenseReducedN4Leading

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s z : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => J × J
local notation "φ" => denseCertificatePolynomial

/-- The selected constant uses only the top weighted coefficients;
it does not build even a length-one Hensel prefix. -/
def jetZero (d : ℕ) (p : DenseMarkedBranchColumn K Q) (α : K) : K :=
  let H := denseNormJetHeight d p
  ∑ i : J, if denseNormJetWeight d p i = H then
    denseNormLead (p.num i) * α^i.val else 0

theorem jetZero_eq (f : DenseMaskRow K s) (d : ℕ) (p : DenseMarkedBranchColumn K Q) (α : K) :
    jetZero d p α = denseNormNumeratorJet f d p α 0 := by
  unfold jetZero denseNormNumeratorJet finiteInfinityJetRow
  dsimp only
  apply Finset.sum_congr rfl
  intro i _
  by_cases hzero : denseNormLead (p.num i) = 0
  · have hr : φ (p.num i) = 0 := by rwa [denseNormLead_exact,leadingCoeff_eq_zero] at hzero
    simp [denseNormLead_exact,hr,denseNormReverse_exact]
  · have hr : φ (p.num i) ≠ 0 := fun h => hzero (by rw [denseNormLead_exact,h,leadingCoeff_zero])
    have H : denseNormJetWeight d p i ≤ denseNormJetHeight d p := by
      rw [denseNormJetHeight_exact]
      simpa only [denseNormJetWeight,infinityWeight,denseMaskDegree_exact] using
        weight_le_infinityHeight d (fun i => φ (p.num i)) i hr
    by_cases he : denseNormJetWeight d p i = denseNormJetHeight d p
    · rw [ite_eq_left he]
      have hSub : denseNormJetHeight d p - denseNormJetWeight d p i = 0 := by omega
      simp only [hSub,Nat.zero_le,ite_true,Nat.sub_zero,Finset.HasAntidiagonal.antidiagonal_zero,
        Finset.sum_singleton]
      rw [henselPowCoeff_prefix_eq Q (denseNormReverse f) 1 i.val 0 (by decide),
        PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow,normalizedHensel_const,one_pow,mul_one,
        denseNormReverse_exact,coeff_zero_reverse,← denseNormLead_exact]
    · have hs : ¬ denseNormJetHeight d p - denseNormJetWeight d p i ≤ 0 := by omega
      rw [ite_eq_right he,ite_eq_right hs]

/-- A strictly positive index in a nonzero column must fail on at
least one original sheet. The only required jet on success is index
zero; negative indices and zero numerators return literal zero. -/
def readAllSheets (_f : DenseMaskRow K s) (d : ℕ) (α : J → K)
    (p : DenseMarkedBranchColumn K Q) (m w : ℤ) : Option (J → K) :=
  let den := denseNormLead p.den
  let k := denseNormJetIndex d p m w
  if den = 0 then none
  else if (∀ i, denseNormLead (p.num i) = 0) ∨ k < 0 then some fun _ => 0
  else if k = 0 then some fun j => jetZero d p (α j) / den
  else none

private theorem positiveIndex_bad_sheet (D : SplitKummerInfinityData F Q d)
    (hq : ((Q : ℕ) : K) ≠ 0) (f : DenseMaskRow K s) (hf : φ f = F)
    (p : DenseMarkedBranchColumn K Q) (hz : ¬ ∀ i, denseNormLead (p.num i) = 0) :
    ∃ j, denseNormNumeratorJet f d p (D.alpha j) 0 ≠ 0 := by
  let N := fun i => φ (p.num i)
  have hn : ∃ i, N i ≠ 0 := by
    by_contra! h
    exact hz (fun i => by rw [denseNormLead_exact,show φ (p.num i) = 0 from h i,leadingCoeff_zero])
  obtain ⟨j,hj⟩ := infinityLeading_not_all_roots d N hn D.alpha D.sheets_distinct
  refine ⟨j,?_⟩
  rw [denseNormNumeratorJet_exact D f hf,kummerNumeratorRow_eq_coeff D hq,
    PowerSeries.coeff_zero_eq_constantCoeff_apply,clearedNumerator_constantCoeff]
  simpa [infinitySheet,D.constant_eq,N] using hj

private theorem zero_col_jet (f : DenseMaskRow K s) (d : ℕ) (p : DenseMarkedBranchColumn K Q)
    (hz : ∀ i, denseNormLead (p.num i) = 0) (α : K) (k : ℕ) :
    denseNormNumeratorJet f d p α k = 0 := by
  have H (i : J) : φ (p.num i) = 0 := by
    have := hz i
    rwa [denseNormLead_exact,leadingCoeff_eq_zero] at this
  unfold denseNormNumeratorJet finiteInfinityJetRow
  apply Finset.sum_eq_zero
  intro i _
  split
  · apply Finset.sum_eq_zero
    intro ij _
    simp [denseNormReverse_exact,H i]
  · rfl

/-- The shortcut is only an all-sheet equivalence. If a column is
rejected, it need not have been rejected by each individual reader. -/
theorem readAllSheets_some_iff (D : SplitKummerInfinityData F Q d)
    (hq : ((Q : ℕ) : K) ≠ 0) (f : DenseMaskRow K s) (hf : φ f = F)
    (p : DenseMarkedBranchColumn K Q) (m w : ℤ) :
    (readAllSheets f d D.alpha p m w).isSome ↔
      ∀ j, (denseNormLeadingRead f d p (D.alpha j) m w).isSome := by
  let k := denseNormJetIndex d p m w
  let den := denseNormLead p.den
  have hempty (hk : k ≤ 0) (α : K) :
      ∀ l : Fin k.toNat, denseNormNumeratorJet f d p α l = 0 := by
    intro l
    have h := l.isLt
    omega
  by_cases hd : den = 0
  · change denseNormLead p.den = 0 at hd
    simp only [readAllSheets,denseNormLeadingRead,hd,ite_true,Option.isSome_none]
    exact ⟨fun h => by contradiction,fun h => h 0⟩
  by_cases hz : ∀ i, denseNormLead (p.num i) = 0
  · have H (α : K) : ∀ l : Fin k.toNat, denseNormNumeratorJet f d p α l = 0 :=
      fun l => zero_col_jet f d p hz α l
    simp [readAllSheets,denseNormLeadingRead,show denseNormLead p.den ≠ 0 from hd,hz,H]
  by_cases hk : k ≤ 0
  · have K₀ : denseNormJetIndex d p m w ≤ 0 := hk
    have H (j : J) : ∀ l : Fin (denseNormJetIndex d p m w).toNat,
        denseNormNumeratorJet f d p (D.alpha j) l = 0 := hempty hk _
    by_cases hn : denseNormJetIndex d p m w < 0
    · simp [readAllSheets,denseNormLeadingRead,show denseNormLead p.den ≠ 0 from hd,hz,hn,H]
    · have he : denseNormJetIndex d p m w = 0 := by omega
      simp [readAllSheets,denseNormLeadingRead,show denseNormLead p.den ≠ 0 from hd,hz,he,H]
  · have hp : 0 < denseNormJetIndex d p m w := by omega
    obtain ⟨j,hj⟩ := positiveIndex_bad_sheet D hq f hf p hz
    have hb : ¬ ∀ l : Fin k.toNat, denseNormNumeratorJet f d p (D.alpha j) l = 0 := by
      intro h
      have hpos : 0 < k.toNat := by omega
      exact hj (h ⟨0,hpos⟩)
    have H : ¬ ∀ j, (denseNormLeadingRead f d p (D.alpha j) m w).isSome := by
      intro h
      have hj' := h j
      simp only [denseNormLeadingRead,show denseNormLead p.den ≠ 0 from hd,ite_false,
        show ¬ (∀ l : Fin (denseNormJetIndex d p m w).toNat, denseNormNumeratorJet f d p (D.alpha j) l = 0) from hb,
        Option.isSome_none] at hj'
      contradiction
    simp [readAllSheets,show denseNormLead p.den ≠ 0 from hd,hz,show ¬ denseNormJetIndex d p m w < 0 by omega,
      ne_of_gt hp,H]

/-- Every returned value is the original reader's literal value. -/
theorem readAllSheets_value (f : DenseMaskRow K s) (d : ℕ) (α : J → K)
    (p : DenseMarkedBranchColumn K Q) (m w : ℤ) (v : J → K)
    (h : readAllSheets f d α p m w = some v) (j : J) :
    denseNormLeadingRead f d p (α j) m w = some (v j) := by
  let k := denseNormJetIndex d p m w
  by_cases hd : denseNormLead p.den = 0
  · simp [readAllSheets,hd] at h
  by_cases hz : ∀ i, denseNormLead (p.num i) = 0
  · have E : v = fun _ => 0 := (Option.some.inj (by simpa [readAllSheets,hd,hz] using h)).symm
    have H : ∀ l : Fin k.toNat, denseNormNumeratorJet f d p (α j) l = 0 :=
      fun l => zero_col_jet f d p hz _ _
    subst v
    unfold denseNormLeadingRead denseNormJetResidue
    simp [hd,show ∀ l : Fin (denseNormJetIndex d p m w).toNat, denseNormNumeratorJet f d p (α j) l = 0 from H,
      zero_col_jet f d p hz]
  · by_cases hk : k < 0
    · have hn : denseNormJetIndex d p m w < 0 := hk
      have E : v = fun _ => 0 := (Option.some.inj (by simpa only [readAllSheets,hd,ite_false,hz,
        false_or,hn,ite_true] using h)).symm
      have H : ∀ l : Fin (denseNormJetIndex d p m w).toNat,
          denseNormNumeratorJet f d p (α j) l = 0 := by
        intro l
        have := l.isLt
        omega
      subst v
      simp [denseNormLeadingRead,denseNormJetResidue,hd,hn,H]
    · have hn : ¬ denseNormJetIndex d p m w < 0 := hk
      by_cases he : denseNormJetIndex d p m w = 0
      · have E : v = fun j => denseNormNumeratorJet f d p (α j) 0 / denseNormLead p.den :=
          (Option.some.inj (by simpa [readAllSheets,hd,hz,he,jetZero_eq f] using h)).symm
        have H : ∀ l : Fin (denseNormJetIndex d p m w).toNat,
            denseNormNumeratorJet f d p (α j) l = 0 := by
          intro l
          have := l.isLt
          omega
        subst v
        simp [denseNormLeadingRead,denseNormJetResidue,hd,he,H]
      · simp [readAllSheets,hd,hz,hn,he] at h

/-- Freeze one decision per actual column, before any normalization.
On success the original gauge and matrix normalization consume the
same optional scalar outputs in their original order. -/
def prepareColumnsAllSheets (f : DenseMaskRow K s) (target : DenseMaskRow K z)
    (d : ℕ) (pole : ℤ) (α : J → K) (rows : J → J → DenseReducedGrades.Entry K Q) :
    Option (Ix → Matrix J J K) :=
  let tab := Vector.ofFn fun b : J => Vector.ofFn fun i : J =>
    let e := rows i b
    readAllSheets f d α e.1 (-((e.2 : ℕ) : ℤ)) (-(b.val : ℤ)*pole)
  let cols : Ix → Option (J → K) := fun i => tab[i.1.val][i.2.val]
  if ∀ i, (cols i).isSome then
    some (normalizeColumns target (fun i j => (cols i).map (fun c => c j)))
  else none

/-- Across the distinct actual sheets the shortcut preserves the
entire mounted result, including each failure and each gauged entry. -/
theorem prepareColumnsAllSheets_eq (D : SplitKummerInfinityData F Q d)
    (hq : ((Q : ℕ) : K) ≠ 0) (f : DenseMaskRow K s) (hf : φ f = F)
    (target : DenseMaskRow K z) (pole : ℤ) (rows : J → J → DenseReducedGrades.Entry K Q) :
    prepareColumnsAllSheets f target d pole D.alpha rows =
      prepareColumns f target d pole D.alpha rows := by
  let cols : Ix → Option (J → K) := fun i =>
    readAllSheets f d D.alpha (rows i.2 i.1).1
      (-(((rows i.2 i.1).2 : ℕ) : ℤ)) (-(i.1.val : ℤ)*pole)
  let read := frozen f d pole D.alpha rows
  have E : (∀ i, (cols i).isSome) ↔ ∀ a : Ix × J, (read a.1 a.2).isSome := by
    constructor
    · intro h a
      simp only [read,frozen_exact]
      exact (readAllSheets_some_iff D hq f hf ..).mp (h a.1) a.2
    · intro h i
      apply (readAllSheets_some_iff D hq f hf ..).mpr
      intro j
      have H := h (i,j)
      simp only [read,frozen_exact] at H
      exact H
  unfold prepareColumnsAllSheets prepareColumns
  simp only [Vector.getElem_ofFn]
  by_cases h : ∀ i, (cols i).isSome
  · have H := E.mp h
    rw [ite_eq_left h,ite_eq_left H]
    congr 2
    funext i j
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (h i)
    have hv' : readAllSheets f d D.alpha (rows i.2 i.1).1
        (-(((rows i.2 i.1).2 : ℕ) : ℤ)) (-(i.1.val : ℤ)*pole) = some v := hv
    rw [hv',frozen_exact]
    exact (readAllSheets_value f d D.alpha _ _ _ _ hv' j).symm
  · rw [ite_eq_right h,ite_eq_right (fun H => h (E.mpr H))]

/-- Certified sibling for the actual distinct-sheet chart. The
generic reader remains unchanged for arbitrary coordinate lists. -/
def mountAllSheets (f : DenseMaskRow K s) (target : DenseMaskRow K z)
    (d : ℕ) (pole : ℤ) (α : J → K) {m : ℕ}
    (out : DenseReducedN4Frame.Output K Q m s) : Option (Input K Q m s) :=
  (prepareColumnsAllSheets f target d pole α out.rows).map fun M =>
    ⟨out,Fintype.linearCombination K M⟩

theorem mountAllSheets_eq (D : SplitKummerInfinityData F Q d)
    (hq : ((Q : ℕ) : K) ≠ 0) (f : DenseMaskRow K s) (hf : φ f = F)
    (target : DenseMaskRow K z) (pole : ℤ) {m : ℕ} (out : DenseReducedN4Frame.Output K Q m s) :
    mountAllSheets f target d pole D.alpha out = mount f target d pole D.alpha out := by
  unfold mountAllSheets mount prepare
  rw [prepareColumnsAllSheets_eq D hq f hf,Option.map_map]
  rfl

end DenseReducedN4Leading
end PrimeFieldFactorization.RiemannRoch

namespace PrimeFieldFactorization.RiemannRoch.DenseReducedN4Leading
namespace AllSheetFixture

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private def f : DenseMaskRow (ZMod 7) 4 := ![0,-1,0,1]
private def sheets : Fin 3 → ZMod 7 := ![1,2,4]
private def xy (den : DenseMaskRow (ZMod 7) 2) : DenseMarkedBranchColumn (ZMod 7) 3 :=
  ⟨2,2,fun i => if i = 0 then ![0,1] else if i = 1 then ![-1,0] else ![0,0],den⟩

set_option maxRecDepth 8192 in
/-- The nonzero leading form X−Y vanishes at sheet 1 only. Its
first lower test passes there, while the all-sheet gate refuses. -/
theorem one_sheet_is_not_all :
    (denseNormLeadingRead f 1 (xy ![1,0]) (sheets 0) 0 0).isSome = true ∧
    readAllSheets f 1 sheets (xy ![1,0]) 0 0 = none := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- With denominator X the same column requests index zero.
The three outputs are the literal values 1−α in sheet order. -/
theorem zeroth_values :
    readAllSheets f 1 sheets (xy ![0,1]) 0 0 = some ![0,6,4] := by
  decide +kernel

private def zeroCol (den : DenseMaskRow (ZMod 7) 2) : DenseMarkedBranchColumn (ZMod 7) 3 :=
  ⟨2,2,fun _ => ![0,0],den⟩

set_option maxRecDepth 8192 in
/-- A positive index is permitted for an identically zero numerator,
but a zero denominator is never silently accepted. -/
theorem zero_cases :
    readAllSheets f 1 sheets (zeroCol ![1,0]) (-1) 0 = some ![0,0,0] ∧
    readAllSheets f 1 sheets (zeroCol ![0,0]) (-1) 0 = none := by
  decide +kernel

end AllSheetFixture
end PrimeFieldFactorization.RiemannRoch.DenseReducedN4Leading
