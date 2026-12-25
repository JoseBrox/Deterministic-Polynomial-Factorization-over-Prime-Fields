module

public import FactorizationAlgebra.RetainedFirstPairAssembly
public import FactorizationAlgebra.RetainedQuotientObservedLeading

/-! The leading read of the literal first ramified column is affine
in its selected mark, *before* the original gauge. Two fixed scalar
jet probes determine this affine word without finding any root. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FirstPairLeading

open ExactMonic QuotientBranchResidues
variable {K : Type} [Field K] [DecidableEq K] {n s : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => J × J
local notation "SIdx" => NormLeadingRow n
local notation "φ" => denseCertificatePolynomial

open FirstPairJets (rowScalar rowShift rowLinear literal_column)

def column (hn : 1 < Q) (f : DenseMaskRow K s) (d : ℕ) (ζ t : K) (sb : Ix) :
    DenseMarkedBranchColumn K Q :=
  DenseN4Wrap.firstFraction hn f d ζ t sb.1 sb.2

omit [DecidableEq K] in
private theorem reverseOne : (1 : K[X]).reverse = 1 := by
  simpa only [C_1] using reverse_C (1:K)

omit [DecidableEq K] in
private theorem reverse_linear (t : K) : (X-C t).reverse = 1-C t*X := by
  rw [sub_eq_add_neg,← map_neg,reverse_add_C]
  have hX : (X : K[X]).reverse = 1 := by
    simpa only [one_mul,reverseOne] using reverse_mul_X (1 : K[X])
  simp [sub_eq_add_neg,hX]

omit [DecidableEq K] in
private theorem reverse_column (hn : 1 < Q) (f : DenseMaskRow K s)
    (d : ℕ) (ζ t : K) (sb : Ix) (l : J) :
    (φ ((column hn f d ζ t sb).num l)).reverse =
      C (rowScalar ζ sb.1 sb.2 l) *
        (if rowLinear sb.1 l then 1-C t*X else 1) * (if l.val = 0 then (φ f).reverse else 1) := by
  rw [column,literal_column]
  rw [reverse_mul_of_domain,reverse_mul_of_domain,reverse_mul_X_pow,reverse_C]
  simp only [apply_ite,reverseOne,reverse_linear]
  split <;> rfl

private theorem reverse_affine (hn : 1 < Q) (f : DenseMaskRow K s)
    (d : ℕ) (ζ t : K) (sb : Ix) (l : J) (k : ℕ) :
    denseNormReverse ((column hn f d ζ t sb).num l) k =
      denseNormReverse ((column hn f d ζ 0 sb).num l) k +
        t * (denseNormReverse ((column hn f d ζ 1 sb).num l) k -
          denseNormReverse ((column hn f d ζ 0 sb).num l) k) := by
  simp only [denseNormReverse_exact]
  let P (x : K) := (φ ((column hn f d ζ x sb).num l)).reverse
  have H : P t = P 0 + C t * (P 1-P 0) := by
    dsimp only [P]
    simp only [reverse_column]
    cases rowLinear sb.1 l <;> by_cases hl : l.val = 0 <;> simp [hl] <;> ring
  exact (congrArg (fun a : K[X] => a.coeff k) H).trans (by
    simp only [coeff_add,coeff_C_mul,coeff_sub,P])

private theorem column_lead (hn : 1 < Q) (f : DenseMaskRow K s)
    (d : ℕ) (ζ t : K) (sb : Ix) (l : J) :
    denseNormLead ((column hn f d ζ t sb).num l) =
      denseNormLead ((column hn f d ζ 0 sb).num l) := by
  simp only [denseNormLead_exact,column,literal_column,leadingCoeff_mul]
  cases rowLinear sb.1 l <;> simp

private theorem column_degree (hn : 1 < Q) (f : DenseMaskRow K s) (hm : (φ f).Monic)
    (d : ℕ) (ζ t : K) (sb : Ix) (l : J) :
    denseMaskDegree ((column hn f d ζ t sb).num l) =
      denseMaskDegree ((column hn f d ζ 0 sb).num l) := by
  simp only [denseMaskDegree_exact,column,literal_column]
  let a := rowScalar ζ sb.1 sb.2 l
  let k := rowShift d sb.1 sb.2 l
  change (((C a * X^k) * (if rowLinear sb.1 l then X-C t else 1)) *
    (if l.val = 0 then φ f else 1)).natDegree =
    (((C a * X^k) * (if rowLinear sb.1 l then X-C 0 else 1)) *
    (if l.val = 0 then φ f else 1)).natDegree
  by_cases hz : a = 0
  · simp [hz,a]
  have ha : C a * X^k ≠ (0 : K[X]) := mul_ne_zero (C_ne_zero.mpr hz) (pow_ne_zero _ X_ne_zero)
  have ht : (X-C t : K[X]) ≠ 0 := (monic_X_sub_C t).ne_zero
  have haT : C a * X^k * (X-C t) ≠ 0 := mul_ne_zero ha ht
  have haX : C a * X^k * X ≠ 0 := mul_ne_zero ha X_ne_zero
  cases rowLinear sb.1 l <;> by_cases h₀ : l.val = 0 <;>
    simp [h₀,natDegree_mul,ha,haX,haT,ht,hm.ne_zero]

private theorem weight_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hm : (φ f).Monic)
    (d : ℕ) (ζ t : K) (sb : Ix) (l : J) :
    denseNormJetWeight d (column hn f d ζ t sb) l =
      denseNormJetWeight d (column hn f d ζ 0 sb) l := by
  rw [denseNormJetWeight,denseNormJetWeight,column_degree hn f hm]

private theorem height_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hm : (φ f).Monic)
    (d : ℕ) (ζ t : K) (sb : Ix) :
    denseNormJetHeight d (column hn f d ζ t sb) =
      denseNormJetHeight d (column hn f d ζ 0 sb) := by
  simp only [denseNormJetHeight,column_lead hn f d ζ t]
  rw [funext (weight_exact hn f hm d ζ t sb)]

private theorem den_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hm : (φ f).Monic)
    (d : ℕ) (ζ t : K) (sb : Ix) :
    denseNormLead (column hn f d ζ t sb).den = 1 ∧
    denseMaskDegree (column hn f d ζ t sb).den = 1+(φ f).natDegree := by
  have h : φ (column hn f d ζ t sb).den = (X-C t)*φ f :=
    DenseN4Wrap.firstCentralDen_exact f t
  rw [denseNormLead_exact,denseMaskDegree_exact,h,leadingCoeff_mul,
    (monic_X_sub_C t).leadingCoeff,hm.leadingCoeff,mul_one,
    natDegree_mul (monic_X_sub_C t).ne_zero hm.ne_zero,natDegree_X_sub_C]
  exact ⟨rfl,rfl⟩

theorem index_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hm : (φ f).Monic)
    (d : ℕ) (ζ t : K) (sb : Ix) (m w : ℤ) :
    denseNormJetIndex d (column hn f d ζ t sb) m w =
      denseNormJetIndex d (column hn f d ζ 0 sb) m w := by
  simp only [denseNormJetIndex,height_exact hn f hm d ζ t,(den_exact hn f hm d ζ t sb).2,
    (den_exact hn f hm d ζ 0 sb).2]

theorem jet_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hm : (φ f).Monic)
    (d : ℕ) (ζ t : K) (sb : Ix) (α : K) (k : ℕ) :
    denseNormNumeratorJet f d (column hn f d ζ t sb) α k =
      denseNormNumeratorJet f d (column hn f d ζ 0 sb) α k +
        t * (denseNormNumeratorJet f d (column hn f d ζ 1 sb) α k -
          denseNormNumeratorJet f d (column hn f d ζ 0 sb) α k) := by
  unfold denseNormNumeratorJet finiteInfinityJetRow
  simp only [height_exact hn f hm d ζ t,height_exact hn f hm d ζ 1,
    weight_exact hn f hm d ζ t,weight_exact hn f hm d ζ 1]
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro l _
  split_ifs
  · rw [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ij _
    rw [reverse_affine hn f d ζ t]
    ring
  · ring


structure Sample (K : Type) where
  ok : Bool
  values : K × K

/-- Probe only the literal two columns at the fixed ring constants
0 and 1. The requested Laurent index is shared across the pair. -/
def sample (f : DenseMaskRow K s) (d : ℕ) (u v : DenseMarkedBranchColumn K Q)
    (α : K) (m w : ℤ) : Sample K :=
  let k := denseNormJetIndex d u m w
  let row := fun i => (denseNormNumeratorJet f d u α i,denseNormNumeratorJet f d v α i)
  ⟨decide (denseNormLead u.den ≠ 0) &&
    (List.range k.toNat).all (fun i => let a := row i
      decide (a.1 = 0 ∧ a.2 = 0)),
    if k < 0 then (0,0) else row k.toNat⟩

theorem sample_ok (f : DenseMaskRow K s) (d : ℕ) (u v : DenseMarkedBranchColumn K Q)
    (α : K) (m w : ℤ) :
    (sample f d u v α m w).ok = true ↔ denseNormLead u.den ≠ 0 ∧
      ∀ i < (denseNormJetIndex d u m w).toNat,
        denseNormNumeratorJet f d u α i = 0 ∧ denseNormNumeratorJet f d v α i = 0 := by
  simp only [sample,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]

theorem sample_values (f : DenseMaskRow K s) (d : ℕ) (u v : DenseMarkedBranchColumn K Q)
    (α : K) (m w : ℤ) :
    (sample f d u v α m w).values =
      if denseNormJetIndex d u m w < 0 then (0,0) else
        (denseNormNumeratorJet f d u α (denseNormJetIndex d u m w).toNat,
          denseNormNumeratorJet f d v α (denseNormJetIndex d u m w).toNat) := by
  rfl

def affineValue (a : K × K) (t : K) := a.1 + t*(a.2-a.1)

theorem scalar_read (hn : 1 < Q) (f : DenseMaskRow K s) (hm : (φ f).Monic)
    (d : ℕ) (ζ t : K) (sb : Ix) (α : K) (m w : ℤ)
    (h : (sample f d (column hn f d ζ 0 sb) (column hn f d ζ 1 sb) α m w).ok = true) :
    denseNormLeadingRead f d (column hn f d ζ t sb) α m w =
      some (affineValue (sample f d (column hn f d ζ 0 sb) (column hn f d ζ 1 sb) α m w).values t) := by
  obtain ⟨_,h⟩ := (sample_ok ..).mp h
  have hd := (den_exact hn f hm d ζ t sb).1
  have hg (k : Fin (denseNormJetIndex d (column hn f d ζ t sb) m w).toNat) :
      denseNormNumeratorJet f d (column hn f d ζ t sb) α k.val = 0 := by
    let j := k.val
    have H : j < (denseNormJetIndex d (column hn f d ζ 0 sb) m w).toNat :=
      (congrArg Int.toNat (index_exact hn f hm d ζ t sb m w)) ▸ k.isLt
    obtain ⟨Ha,Hb⟩ := h j H
    change denseNormNumeratorJet f d (column hn f d ζ t sb) α j = 0
    rw [jet_exact hn f hm d ζ t,Ha,Hb,sub_self,mul_zero,add_zero]
  unfold denseNormLeadingRead
  rw [hd,ite_eq_right one_ne_zero,ite_eq_left hg,denseNormJetResidue,
    index_exact hn f hm d ζ t sb,hd,sample_values]
  dsimp only
  split_ifs
  · simp [affineValue]
  · rw [div_one,jet_exact hn f hm d ζ t]
    rfl

section Guard
variable {F : K[X]} (f : DenseMaskRow K s) (hf : φ f = F) (hm : F.Monic)
variable (hs : F.Splits) (hsep : F.Separable) (hd : 1 < F.natDegree)

include hf hm hs hsep hd in
/-- Lower poles are rejected exactly when they occur at one of the
original marks. Checking both fixed affine coefficients neither
chooses nor enumerates those marks. -/
theorem sample_isSome_iff (hn : 1 < Q) (d : ℕ) (ζ : K) (sb : Ix) (α : K) (m w : ℤ) :
    (sample f d (column hn f d ζ 0 sb) (column hn f d ζ 1 sb) α m w).ok = true ↔
      ∀ t, F.IsRoot t → (denseNormLeadingRead f d (column hn f d ζ t sb) α m w).isSome := by
  have hm' : (φ f).Monic := hf.symm ▸ hm
  constructor
  · intro h t _
    rw [scalar_read hn f hm' d ζ t sb α m w h]
    rfl
  · intro H
    refine (sample_ok ..).mpr ⟨by rw [(den_exact hn f hm' d ζ 0 sb).1]; exact one_ne_zero, ?_⟩
    intro k hk
    let a := denseNormNumeratorJet f d (column hn f d ζ 0 sb) α k
    let b := denseNormNumeratorJet f d (column hn f d ζ 1 sb) α k
    let P : K[X] := C a + C (b-a)*X
    have hz : P = 0 := by
      refine FirstPairAssembly.scalar_unique hs hsep (a := P) (b := 0) ?_ ?_ ?_
      · have hb : P.natDegree ≤ 1 := by
          unfold P
          apply (natDegree_add_le _ _).trans
          rw [max_le_iff,natDegree_C]
          exact ⟨by decide,(natDegree_mul_le).trans (by simp)⟩
        exact hb.trans_lt hd
      · simpa only [natDegree_zero] using Nat.zero_lt_one.trans hd
      · intro t ht
        have hK := H t ht
        unfold denseNormLeadingRead at hK
        have hm₀ := (den_exact hn f hm' d ζ t sb).1
        rw [hm₀,ite_eq_right one_ne_zero] at hK
        split at hK
        · rename_i hbelow
          have hkt : k < (denseNormJetIndex d (column hn f d ζ t sb) m w).toNat := by
            rw [index_exact hn f hm' d ζ t sb]
            exact hk
          have hval := hbelow ⟨k,hkt⟩
          rw [jet_exact hn f hm' d ζ t] at hval
          simpa only [P,eval_add,eval_C,eval_mul,eval_X,eval_zero,mul_comm (b-a)] using hval
        · cases hK
    have h0 := congrArg (eval (0 : K)) hz
    have h1 := congrArg (eval (1 : K)) hz
    have ha : a = 0 := by simpa [P] using h0
    have hb : b = 0 := by simpa [P,ha] using h1
    exact ⟨ha,hb⟩


end Guard

section Words
variable {A : Type} (O : CoeffOps A)

def line (C₀ : K → A) (T : A) (a : K × K) : A :=
  O.add (C₀ a.1) (O.mul T (C₀ (a.2-a.1)))

def twist (g : A) : ℕ → J → A
  | 0,_ => O.one
  | b+1,j => O.mul (if j = 0 then g else O.one) (twist g b ((finRotate Q).symm j))

def observe (dest : J → J) (v : J → A) : SIdx → A
  | .inr _ => v 0
  | .inl (i,j) =>
    if j = 0 then O.sub (v i.succ) (v 0) else
      O.sub (if dest i.succ = j then v i.succ else O.zero) (if dest 0 = j then v 0 else O.zero)

variable (R : FibreRead O K)

omit [DecidableEq K] in
theorem line_eval (C₀ : K → A) (T : A) (a : K × K) (hC : ∀ a, R.eval (C₀ a) = a) :
    R.eval (line O C₀ T a) = affineValue a (R.eval T) := by
  simp only [line,R.add,R.mul,hC,affineValue]

omit [DecidableEq K] in
omit [DecidableEq K] in
theorem twist_eval (g : A) (b : ℕ) (j : J) :
    R.eval (twist O g b j) = normGaugeResidueTwist (R.eval g) b j := by
  induction b generalizing j with
  | zero => exact R.one
  | succ b ih =>
    rw [twist,normGaugeResidueTwist,R.mul,ih]
    split <;> simp [R.one]

omit [DecidableEq K] in
theorem observe_eval (dest : J → J) (v : J → A) (s : SIdx) :
    R.eval (observe O dest v s) =
      QuotientObservedLeading.observe dest (fun j => R.eval (v j)) s := by
  cases s with
  | inr j => rfl
  | inl a =>
    obtain ⟨i,j⟩ := a
    by_cases h : j = 0
    · simp [observe,QuotientObservedLeading.observe,h,R.sub]
    · by_cases h₁ : dest i.succ = j <;> by_cases h₀ : dest 0 = j <;>
        simp [observe,QuotientObservedLeading.observe,QuotientObservedLeading.sparse,h,h₁,h₀,R.sub,R.zero]

end Words

def samples (hn : 1 < Q) (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (α : J → K) :
    Ix → J → Sample K :=
  let tab := Vector.ofFn fun b : J => Vector.ofFn fun i : J =>
    let U := column hn f d ζ 0 (b,i)
    let V := column hn f d ζ 1 (b,i)
    let m := -(firstMarkInfinityWidth d b i : ℤ)
    Vector.ofFn fun j : J => sample f d U V (α j) m (firstMarkInfinityWeight b j)
  fun sb j => tab[sb.1.val][sb.2.val][j.val]

theorem samples_exact (hn : 1 < Q) (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (α : J → K)
    (sb : Ix) (j : J) :
    samples hn f d ζ α sb j = sample f d (column hn f d ζ 0 sb) (column hn f d ζ 1 sb)
      (α j) (-(firstMarkInfinityWidth d sb.1 sb.2 : ℤ)) (firstMarkInfinityWeight sb.1 j) := by
  simp only [samples,Vector.getElem_ofFn]

/-- Bounded observed leading entries, using the original chart
coefficients and no owner labels or leading interpolation. -/
def leadingWords (hn : 1 < Q) (f : DenseMaskRow K s) (d₀ d : ℕ) (ζ : K) (α : J → K) :
    Option (SIdx → Ix → DenseMaskRow K d₀) :=
  let raw := samples hn f d ζ α
  if ∀ a : Ix × J, (raw a.1 a.2).ok = true then
    let O := ops f d₀
    let T := markX (K := K) d₀
    let C₀ := scalarWord (K := K) d₀
    let G := hasse O C₀ T f 1
    let g := Vector.ofFn fun b : J => Vector.ofFn fun j : J =>
      (((finRotate Q).symm : J → J)^[b.val] j, twist O G b.val j)
    let a := Vector.ofFn fun b : J => Vector.ofFn fun i : J => Vector.ofFn fun j : J =>
      O.mul (line O C₀ T (raw (b,i) j).values) (g[b.val][j.val]).2
    some fun k i => observe O (fun j => (g[i.1.val][j.val]).1)
      (fun j => a[i.1.val][i.2.val][j.val]) k
  else none

section LeadingExact
variable [Fintype K] {F : K[X]} (f : DenseMaskRow K s) (hf : φ f = F)
variable (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (hd : 1 < F.natDegree)
variable (hn : 1 < n+1) (d : ℕ) (ζ : K) (α : Fin (n+1) → K)

omit [Fintype K] in
include hf hm hs hsep hd in
theorem samples_ready_iff :
    (∀ a : Ix × J, (samples hn f d ζ α a.1 a.2).ok = true) ↔
      ∀ t, F.IsRoot t → ∀ a : Ix × J,
        (MountedFirstFrame.firstRead f d α (MountedFirstFrame.rows hn f d ζ t) a.1 a.2).isSome := by
  constructor
  · intro H t ht a
    have H' := H a
    rw [samples_exact] at H'
    have h := (sample_isSome_iff f hf hm hs hsep hd hn d ζ a.1 (α a.2)
      (-(firstMarkInfinityWidth d a.1.1 a.1.2 : ℤ)) (firstMarkInfinityWeight a.1.1 a.2)).mp H' t ht
    simpa only [MountedFirstFrame.firstRead_exact,MountedFirstFrame.rows_exact,column] using h
  · intro H a
    rw [samples_exact]
    apply (sample_isSome_iff f hf hm hs hsep hd hn d ζ a.1 (α a.2) _
      (firstMarkInfinityWeight a.1.1 a.2)).mpr
    intro t ht
    simpa only [MountedFirstFrame.firstRead_exact,MountedFirstFrame.rows_exact,column] using H t ht a

omit [Fintype K] in
include hf hm hd in
theorem leading_read_exact
    (ready : ∀ a : Ix × J, (samples hn f d ζ α a.1 a.2).ok = true) :
    ∃ B, leadingWords hn f F.natDegree d ζ α = some B ∧
      ∀ t (_ht : F.IsRoot t),
        (MountedFirstFrame.prepareLeading f (firstMarkNormTargetRow f t) d α
          (MountedFirstFrame.rows hn f d ζ t)).map normLeadingEntries =
          some (fun s i => (φ (B s i)).eval t) := by
  unfold leadingWords
  dsimp only
  rw [ite_eq_left ready]
  refine ⟨_,rfl,?_⟩
  intro t ht
  let O := ops f F.natDegree
  let R := model f hf hm hd t ht
  let T := markX (K := K) F.natDegree
  let C₀ := scalarWord (K := K) F.natDegree
  let G := hasse O C₀ T f 1
  let target := firstMarkNormTargetRow f t
  let raw := samples hn f d ζ α
  let rd := MountedFirstFrame.firstRead f d α (MountedFirstFrame.rows hn f d ζ t)
  have hC (a : K) : R.eval (C₀ a) = a := model_scalar f hf hm hd t ht a
  have hT : R.eval T = t := model_mark f hf hm hd t ht
  have hD : R.eval G = denseNormLead target := by
    change R.eval (hasse O C₀ T f 1) = _
    rw [hasse_eval O R C₀ T t hC hT,denseMarkedHasse_exact,hf,taylor_coeff_one,
      denseNormLead_exact,firstMarkNormTargetRow_exact f hf,leadingCoeff_mul,leadingCoeff_C,
      (monic_X_sub_C t).leadingCoeff,mul_one]
  have hRead (i : Ix) (j : J) : rd i j = some (affineValue (raw i j).values t) := by
    have H := ready (i,j)
    change (raw i j).ok = true at H
    rw [show raw i j = _ from samples_exact hn f d ζ α i j]
    change (MountedFirstFrame.firstRead f d α (MountedFirstFrame.rows hn f d ζ t) i j) = _
    rw [MountedFirstFrame.firstRead_exact,MountedFirstFrame.rows_exact]
    rw [show raw i j = _ from samples_exact hn f d ζ α i j] at H
    exact scalar_read hn f (hf.symm ▸ hm) d ζ t i (α j) _ _ H
  have hReady (a : Ix × J) : (rd a.1 a.2).isSome := by rw [hRead]; rfl
  change (MountedFirstFrame.prepareLeading f target d α (MountedFirstFrame.rows hn f d ζ t)).map
    normLeadingEntries = _
  unfold MountedFirstFrame.prepareLeading
  change Option.map normLeadingEntries
    (if ∀ a : Ix × J, (rd a.1 a.2).isSome then
      some (Fintype.linearCombination K (DenseReducedN4Leading.normalizeColumns target rd)) else none) = _
  rw [ite_eq_left hReady,Option.map_some]
  apply congrArg some
  rw [← QuotientObservedLeading.normalizeObserved_exact]
  funext k i
  simp only [Vector.getElem_ofFn]
  have hB (x : DenseMaskRow K F.natDegree) : (φ x).eval t = R.eval x :=
    (QuotientBranchFrame.model_eval f hf hm hd t ht x).symm
  rw [hB]
  change QuotientObservedLeading.normalizeObserved target rd k i =
    R.eval (observe O (fun j => ((finRotate Q).symm : J → J)^[i.1.val] j) (fun j =>
      O.mul (line O C₀ T (raw i j).values) (twist O G i.1.val j)) k)
  rw [observe_eval O R]
  unfold QuotientObservedLeading.normalizeObserved
  simp only [Vector.getElem_ofFn,QuotientObservedLeading.gaugeTable_exact]
  congr 1
  funext j
  rw [R.mul,twist_eval O R,hD,line_eval O R C₀ T _ hC,hT,hRead]
  rfl

end LeadingExact


section Assemble

/-- Use the same leading read and assembly for either finite table. -/
noncomputable def assembleFrom (f : DenseMaskRow K s) (d₀ d : ℕ)
    (ζ : K) (hn : 1 < Q) (α : J → K)
    (finite : Option (Ix → Ix → FirstPairJets.Word K d₀ d₀)) :
    Option (MarkedOuterFrame.Entries K Ix Ix SIdx) := do
  let W ← finite
  let L ← leadingWords hn f d₀ d ζ α
  return ⟨fun sb ij => FirstPairAssembly.decode (W sb ij),fun k i => φ (L k i)⟩

/-- Neither the first finite table nor the first leading table
receives an owner label in the new ingress. -/
noncomputable def assemble (f : DenseMaskRow K s) (p cardK d₀ d : ℕ)
    (ζ : K) (hn : 1 < Q) (α : J → K) : Option (MarkedOuterFrame.Entries K Ix Ix SIdx) :=
  assembleFrom f d₀ d ζ hn α (FirstPairAssembly.finiteWords (n := n) f p cardK d₀ d₀ d ζ)

noncomputable def runAssembled (F : K[X]) (d : ℕ) (ζ : K)
    (entries : Option (MarkedOuterFrame.Entries K Ix Ix SIdx)) :
    Option (MountedOwnerNormalize.Reply K n F) :=
  entries.map fun a =>
    let w := fun i : Ix => firstMarkInfinityWidth d i.1 i.2
    .normalized w a (runMarkedBoundedNormalize w F a.finite (fun r j => C (n2KernelCols ζ r j))
      a.leading (fun s => C (normLeadingTarget s)))

noncomputable def runAtDegree (F : K[X]) (f : DenseMaskRow K s) (p cardK d₀ d : ℕ)
    (ζ : K) (hn : 1 < Q) (α : J → K) : Option (MountedOwnerNormalize.Reply K n F) :=
  runAssembled F d ζ (assemble f p cardK d₀ d ζ hn α)

noncomputable def run (F : K[X]) (f : DenseMaskRow K s) (p cardK d : ℕ)
    (ζ : K) (hn : 1 < Q) (α : J → K) : Option (MountedOwnerNormalize.Reply K n F) :=
  runAtDegree F f p cardK (denseMaskDegree f) d ζ hn α

end Assemble

section Compare
variable [Fintype K] {F : K[X]} (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
variable (hm : F.Monic) (hs : F.Splits) (hsep : F.Separable) (hd : 1 < F.natDegree)
variable {p : ℕ} [Fact p.Prime] (hq : (n+1).Prime)
variable (hE : 1 < orderOf (p : ZMod (n+1))) (fallback : RetainedScalarRootPort K (n+1))
variable (hn : 1 < n+1) (d : ℕ) (ζ : K) (α : Fin (n+1) → K)
variable {m : ℕ} (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
variable (cardK : ℕ)
variable (inputs : Fin m → DenseReducedN4Leading.Input K (n+1) m s)

omit [Fintype K] in
include hf hv hm hs hsep hd hprod in
theorem assemble_replaces_leading (hObs : FirstPairAssembly.OldObservation (p := p) (n := n)
    f hq hE fallback hn d ζ α tp inputs) :
    assemble f p cardK F.natDegree d ζ hn α =
      FirstPairAssembly.assemble f p cardK F.natDegree F.natDegree d ζ hn α tp := by
  let L := fun j => (inputs j).leading
  have hL (j : Fin m) : FirstPairAssembly.leadingOnly hn f d ζ α (tp j) = some (L j) :=
    (FirstPairAssembly.old_parts (FirstPairAssembly.compatiblePolicy hq hE fallback)
      hn f d ζ α (tp j) tp (inputs j) (hObs j)).2.2.2
  have hTraverse := (MountedOwnerTraverse.traverse_exact _ L).mpr hL
  have hReady : ∀ a : Ix × J, (samples hn f d ζ α a.1 a.2).ok = true := by
    apply (samples_ready_iff f hf hm hs hsep hd hn d ζ α).mpr
    intro t ht a
    obtain ⟨j,rfl⟩ := FirstPairAssembly.covers tp hprod t ht
    have H := hL j
    unfold FirstPairAssembly.leadingOnly MountedFirstFrame.prepareLeading at H
    dsimp only at H
    split at H
    next he => exact he a
    next _ => cases H
  obtain ⟨B,hB,hBeval⟩ := leading_read_exact f hf hm hd hn d ζ α hReady
  let P := fun (j : Fin m) (k : SIdx) (i : Ix) => normLeadingEntries (L j) k i
  obtain ⟨ℓ,hℓ,_⟩ := denseBranchCRTAssemble_exact f hf hv hm hsep tp hprod
    (fun j k i => some (P j k i)) P (fun _ _ _ => rfl)
  have he (k : SIdx) (i : Ix) : φ (B k i) = φ (ℓ k i) := by
    obtain ⟨hℓdeg,hℓread⟩ := FirstPairAssembly.crt_read f hf hv hm hsep hd tp hprod _ _ hℓ k i
    apply FirstPairAssembly.scalar_unique hs hsep (FirstPairAssembly.degree_of_word _ (Nat.zero_lt_one.trans hd)) hℓdeg
    intro t ht
    obtain ⟨j,rfl⟩ := FirstPairAssembly.covers tp hprod t ht
    have E := hBeval (tp j) ht
    change (FirstPairAssembly.leadingOnly hn f d ζ α (tp j)).map normLeadingEntries = _ at E
    rw [hL j,Option.map_some] at E
    have EL := congrArg (fun z => z k i) (Option.some.inj E)
    exact EL.symm.trans (Option.some.inj (hℓread j))
  change (FirstPairAssembly.finiteWords f p cardK F.natDegree F.natDegree d ζ).bind (fun W =>
    (leadingWords hn f F.natDegree d ζ α).bind (fun A =>
      some (⟨fun sb ij => FirstPairAssembly.decode (W sb ij),fun k i => φ (A k i)⟩ :
        MarkedOuterFrame.Entries K Ix Ix SIdx))) =
    (FirstPairAssembly.finiteWords f p cardK F.natDegree F.natDegree d ζ).bind (fun W =>
      (MountedOwnerTraverse.traverse (fun j => FirstPairAssembly.leadingOnly hn f d ζ α (tp j))).bind
        (fun L' => (denseBranchCRTAssemble f tp (fun j s i => some (normLeadingEntries (L' j) s i))).bind
          (fun A => some ⟨fun sb ij => FirstPairAssembly.decode (W sb ij),fun k i => φ (A k i)⟩)))
  rw [hB,hTraverse]
  cases hw : FirstPairAssembly.finiteWords (n := n) f p cardK F.natDegree F.natDegree d ζ with
  | none => rfl
  | some W =>
    simp only [Option.bind_some]
    change _ = (denseBranchCRTAssemble f tp (fun j k i => some (P j k i))).bind
      (fun A => some (⟨fun sb ij => FirstPairAssembly.decode (W sb ij),fun k i => φ (A k i)⟩ :
        MarkedOuterFrame.Entries K Ix Ix SIdx))
    rw [hℓ,Option.bind_some]
    apply congrArg some
    exact congrArg (fun L' => MarkedOuterFrame.Entries.mk (fun sb ij => FirstPairAssembly.decode (W sb ij)) L')
      (funext fun k => funext (he k))

omit [Fintype K] in
include hf hv hm hs hsep hd hprod in
theorem run_replaces_leading (hObs : FirstPairAssembly.OldObservation (p := p) (n := n)
    f hq hE fallback hn d ζ α tp inputs) :
    run F f p cardK d ζ hn α = FirstPairAssembly.run F f p cardK d ζ hn α tp := by
  unfold run runAtDegree runAssembled FirstPairAssembly.run
  rw [denseMaskDegree_exact,hf]
  dsimp only
  rw [assemble_replaces_leading f hf hv hm hs hsep hd hq hE fallback hn d ζ α tp hprod cardK inputs hObs]

variable (hcard : cardK = Fintype.card K)
variable (ι : ZMod p →+* K) {G : (ZMod p)[X]} (hF : G.map ι = F) (hG : G.Splits)

include hf hv hm hsep hd hprod hcard hF hG in
/-- Both tables are directly acquired without owner labels. The
identity is with the same original old bounded normalization, not
another certified reply or a second solver invocation. -/
theorem run_exact (hObs : FirstPairAssembly.OldObservation (p := p) (n := n)
    f hq hE fallback hn d ζ α tp inputs) (start : Fin m) :
    run F f p cardK d ζ hn α = MountedOwnerNormalize.run F f ζ tp inputs start :=
  (run_replaces_leading f hf hv hm (hF ▸ hG.map ι) hsep hd hq hE fallback hn d ζ α tp hprod cardK inputs hObs).trans
    (FirstPairAssembly.run_exact f hf hv hm hsep hd ι hF hG hq hE fallback hn d ζ α tp
      hprod cardK hcard inputs hObs start)

end Compare

end PrimeFieldFactorization.RiemannRoch.FirstPairLeading
