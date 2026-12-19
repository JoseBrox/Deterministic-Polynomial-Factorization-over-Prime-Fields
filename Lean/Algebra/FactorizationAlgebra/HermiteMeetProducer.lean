module

public import FactorizationAlgebra.HermiteInfinityMeet
public import FactorizationAlgebra.FirstPassKernel
public import FactorizationAlgebra.ProperSplit
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

open scoped BigOperators Polynomial
open PrimeFieldFactorization.NativeKernel

namespace PrimeFieldFactorization.RiemannRoch
variable {K : Type*} [Field K] [DecidableEq K]
variable {m n : ℕ} (width : Fin m → ℕ) (order : Fin n → ℕ)

abbrev meetDim := (∑ j, order j) + (∑ i, width i)
def meetRows : JetIndex order ⊕ Fin (∑ i, width i) ≃ Fin (meetDim width order) :=
  (Equiv.sumCongr finSigmaFinEquiv (Equiv.refl _)).trans finSumFinEquiv
def meetCols : CoeffIndex width ⊕ Fin (∑ j, order j) ≃ Fin (meetDim width order) :=
  ((Equiv.sumCongr finSigmaFinEquiv (Equiv.refl _)).trans finSumFinEquiv).trans finAddFlip

/-- Zero-pad the rectangular jet table; dummy coordinates are not exported. -/
def meetPad (jet : JetIndex order → CoeffIndex width → K) :
    Matrix (Fin (meetDim width order)) (Fin (meetDim width order)) K :=
  Matrix.of fun i j =>
    match (meetRows width order).symm i, (meetCols width order).symm j with
    | .inl r, .inl a => jet r a
    | _, _ => 0
def meetProject (v : Fin (meetDim width order) → K) (a : CoeffIndex width) : K :=
  v (meetCols width order (.inl a))

omit [DecidableEq K] in
theorem meetPad_kernel (jet : JetIndex order → CoeffIndex width → K)
    (v : Fin (meetDim width order) → K) :
    (meetPad width order jet).mulVec v = 0 ↔
      ∀ r, jetMatrix width order jet (meetProject width order v) r = 0 := by
  have E (i : JetIndex order ⊕ Fin (∑ i, width i)) :
      (meetPad width order jet).mulVec v (meetRows width order i) =
        match i with
        | .inl r => jetMatrix width order jet (meetProject width order v) r
        | .inr _ => 0 := by
    unfold Matrix.mulVec dotProduct
    rw [← (meetCols width order).sum_comp, Fintype.sum_sum_type]
    cases i <;> simp [meetPad, jetMatrix, meetProject]
  constructor
  · intro h r
    exact (E (Sum.inl r)).symm.trans (congrFun h _)
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := (meetRows width order).surjective j
    rw [E]
    cases i <;> simp [h]

/-- Checked finite Gaussian production followed by an actual nonzero
projection in original multiplier order. -/
def solveHermiteMeet (jet : JetIndex order → CoeffIndex width → K) :
    Option (CoeffIndex width → K) :=
  if hn : 0 < meetDim width order then
    (buildFirstPassKernel (meetPad width order jet) hn).bind fun out =>
      (firstCertifiedTest (fun j => ∃ a, meetProject width order (out.nativeColumn j) a ≠ 0)
        (List.finRange (meetDim width order - out.pivots))).map
          (fun j => meetProject width order (out.nativeColumn j))
  else none

private theorem meetNative_mem (jet : JetIndex order → CoeffIndex width → K)
    (hn : 0 < meetDim width order) (out : FirstPassKernel K (meetDim width order))
    (ok : buildFirstPassKernel (meetPad width order jet) hn = some out)
    (j : Fin (meetDim width order - out.pivots)) :
    (meetPad width order jet).mulVec (out.nativeColumn j) = 0 := by
  have hz : (meetPad width order jet).mulVec (0 : Fin (meetDim width order) → K) = 0 := by simp
  obtain ⟨c,_,hu⟩ := (buildFirstPassKernel_native_exact _ hn out ok 0).mp hz
  have hci : c = 0 := (hu 0 (by simp)).symm
  let d₀ : Fin (meetDim width order - out.pivots) → K := Pi.single j 1
  have he : out.nativeColumn j = ∑ i, d₀ i • out.nativeColumn i := by
    simp [d₀, Pi.single_apply, Finset.sum_ite_eq']
  apply (buildFirstPassKernel_native_exact _ hn out ok _).mpr
  refine ⟨d₀, he, ?_⟩
  intro d hd
  have hh : (0 : Fin (meetDim width order) → K) =
      ∑ i, (d - d₀) i • out.nativeColumn i := by
    rw [show (∑ i, (d - d₀) i • out.nativeColumn i) =
      (∑ i, d i • out.nativeColumn i) - (∑ i, d₀ i • out.nativeColumn i) by
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib], ← he, ← hd, sub_self]
  have hzero := hu (d - d₀) hh
  rw [hci] at hzero
  exact sub_eq_zero.mp hzero

theorem solveHermiteMeet_sound (jet : JetIndex order → CoeffIndex width → K)
    (u : CoeffIndex width → K) (ok : solveHermiteMeet width order jet = some u) :
    u ≠ 0 ∧ ∀ r, jetMatrix width order jet u r = 0 := by
  unfold solveHermiteMeet at ok
  split at ok
  · rename_i hn
    cases he : buildFirstPassKernel (meetPad width order jet) hn with
    | none => simp [he] at ok
    | some out =>
      rw [he, Option.bind_some] at ok
      cases hj : firstCertifiedTest
          (fun j => ∃ a, meetProject width order (out.nativeColumn j) a ≠ 0)
          (List.finRange (meetDim width order - out.pivots)) with
      | none => rw [hj] at ok; contradiction
      | some j =>
        simp only [hj, Option.map_some, Option.some.injEq] at ok
        subst u
        obtain ⟨_, a, ha⟩ := firstCertifiedTest_sound _ _ hj
        exact ⟨fun hz => ha (congrFun hz a),
          (meetPad_kernel width order jet _).mp (meetNative_mem width order jet hn out he j)⟩
  · simp at ok

theorem solveHermiteMeet_complete (jet : JetIndex order → CoeffIndex width → K)
    (u : CoeffIndex width → K) (hu : u ≠ 0) (hk : ∀ r, jetMatrix width order jet u r = 0) :
    ∃ v, solveHermiteMeet width order jet = some v := by
  obtain ⟨a,ha⟩ : ∃ a, u a ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  let v : Fin (meetDim width order) → K := fun i =>
    match (meetCols width order).symm i with
    | .inl a => u a
    | .inr _ => 0
  have hp : meetProject width order v = u := by ext a; simp [meetProject,v]
  have hn : 0 < meetDim width order := Nat.zero_lt_of_lt (meetCols width order (.inl a)).isLt
  have hv := (meetPad_kernel width order jet v).mpr (hp.symm ▸ hk)
  obtain ⟨out,hout⟩ := buildFirstPassKernel_total (meetPad width order jet) hn
  obtain ⟨c,hc,_⟩ := (buildFirstPassKernel_native_exact _ hn out hout _).mp hv
  have hit : ∃ j, ∃ a, meetProject width order (out.nativeColumn j) a ≠ 0 := by
    by_contra! h
    apply ha
    rw [← congrFun hp a]
    change v (meetCols width order (.inl a)) = 0
    rw [hc, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    change c j * meetProject width order (out.nativeColumn j) a = 0
    rw [h j a, mul_zero]
  obtain ⟨j,hj⟩ := firstCertifiedTest_complete
    (fun j => ∃ a, meetProject width order (out.nativeColumn j) a ≠ 0)
    (List.finRange (meetDim width order - out.pivots))
    (by obtain ⟨j,hj⟩ := hit; exact ⟨j,List.mem_finRange j,hj⟩)
  refine ⟨meetProject width order (out.nativeColumn j), ?_⟩
  unfold solveHermiteMeet
  rw [dite_eq_left hn, hout, Option.bind_some, hj]
  rfl


/-- At the actual meet, the successful return value is the exact vector
fed to sectionValue. A negative decision needs all the existing geometry
and bounded-expansion obligations, not merely failure of a candidate. -/
theorem solveHermiteMeet_section {F : Type*} [Field F] [Algebra K F]
    (x : F) (basis : Fin m → F) 
    (hfree : ∀ p : Fin m → K[X], hermiteEval x basis p = 0 → p = 0)
    {P : Type*} (finiteVal : P → F → ℤ) (finiteReq : P → ℤ)
    (hfinite : ∀ p : Fin m → K[X], hermiteEval x basis p ≠ 0 →
      ∀ P, finiteReq P ≤ finiteVal P (hermiteEval x basis p))
    (inftyVal : Fin n → F → ℤ) (inftyReq : Fin n → ℤ)
    (shift : Fin n → ℕ)
    (horder : ∀ j, (order j : ℤ) = inftyReq j + shift j)
    (S : Fin n → (CoeffIndex width → K) →ₗ[K] PowerSeries K)
    (jet : JetIndex order → CoeffIndex width → K)
    (hauth : ∀ r a, jet r a = PowerSeries.coeff r.2 (S r.1 (Pi.single a 1)))
    (hS : ∀ u j, sectionValue x basis width u ≠ 0 →
      S j u ≠ 0 ∧ ((S j u).order.toNat : ℤ) =
        inftyVal j (sectionValue x basis width u) + shift j)
    (hbound : ∀ g : F, g ≠ 0 → (∀ P, finiteReq P ≤ finiteVal P g) →
      (∀ j, inftyReq j ≤ inftyVal j g) →
      ∃ p : Fin m → K[X], g = hermiteEval x basis p ∧
        ∀ i e, width i ≤ e → (p i).coeff e = 0) :
    (∀ u, solveHermiteMeet width order jet = some u →
      sectionValue x basis width u ≠ 0 ∧
        (∀ P, finiteReq P ≤ finiteVal P (sectionValue x basis width u)) ∧
        (∀ j, inftyReq j ≤ inftyVal j (sectionValue x basis width u))) ∧
    (solveHermiteMeet width order jet = none ↔
      ¬ ∃ g : F, g ≠ 0 ∧ (∀ P, finiteReq P ≤ finiteVal P g) ∧
        (∀ j, inftyReq j ≤ inftyVal j g)) := by
  have he := meets_existence_iff x basis width hfree finiteVal finiteReq hfinite
    inftyVal inftyReq shift order horder S jet hauth hS hbound
  constructor
  · intro u hu
    obtain ⟨hn,hk⟩ := solveHermiteMeet_sound width order jet u hu
    obtain ⟨g,rfl,hg⟩ := (authentic_meet_section x basis width hfree finiteVal finiteReq hfinite
      inftyVal inftyReq shift order horder S jet hauth hS u hn).mp hk
    exact hg
  · constructor
    · intro hz h
      obtain ⟨u,hn,hk⟩ := he.mpr h
      obtain ⟨v,hv⟩ := solveHermiteMeet_complete width order jet u hn hk
      rw [hz] at hv
      contradiction
    · intro h
      cases hz : solveHermiteMeet width order jet with
      | none => rfl
      | some u =>
        exact (h (he.mp ⟨u, solveHermiteMeet_sound width order jet u hz⟩)).elim


section Controls
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The selected kernel has only dummy directions on this control. -/
theorem solveHermiteMeet_full_column_rank_control :
    solveHermiteMeet (fun _ : Fin 1 => 1) (fun _ : Fin 1 => 1)
      (fun _ _ => (1 : ZMod 5)) = none := by
  let w : Fin 1 → ℕ := fun _ => 1
  let M : JetIndex w → CoeffIndex w → ZMod 5 := fun _ _ => 1
  change solveHermiteMeet w w M = none
  cases h : solveHermiteMeet w w M with
  | none => rfl
  | some v =>
    obtain ⟨hn,hk⟩ := solveHermiteMeet_sound w w M v h
    exfalso
    apply hn
    funext a
    have H := hk (⟨0,0⟩ : JetIndex w)
    have E (b : CoeffIndex w) : b = (⟨0,0⟩ : CoeffIndex w) := by
      obtain ⟨i,e⟩ := b
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact congrArg (fun e : Fin 1 => (⟨0,e⟩ : CoeffIndex w)) (Subsingleton.elim _ _)
    unfold jetMatrix at H
    rw [Finset.sum_eq_single a] at H
    · simpa [M] using H
    · intro b _ hb
      exact (hb ((E b).trans (E a).symm)).elim
    · simp

/-- On this nonuniform constraint the exponent zero is killed and
an actual exponent-one coefficient is returned. -/
theorem solveHermiteMeet_exponent_one_control :
    let w : Fin 1 → ℕ := fun _ => 2
    let o : Fin 1 → ℕ := fun _ => 1
    let M : JetIndex o → CoeffIndex w → ZMod 5 :=
      fun _ a => if a.2.val = 0 then 1 else 0
    ∃ v, solveHermiteMeet w o M = some v ∧ v ⟨0,0⟩ = 0 ∧ v ⟨0,1⟩ ≠ 0 := by
  let w : Fin 1 → ℕ := fun _ => 2
  let o : Fin 1 → ℕ := fun _ => 1
  let M : JetIndex o → CoeffIndex w → ZMod 5 := fun _ a => if a.2.val = 0 then 1 else 0
  let u : CoeffIndex w → ZMod 5 := fun a => if a.2.val = 0 then 0 else 1
  have hn : u ≠ 0 := by
    intro h
    have H := congrFun h (⟨0,1⟩ : CoeffIndex w)
    change (1 : ZMod 5) = 0 at H
    exact one_ne_zero H
  have hk (r : JetIndex o) : jetMatrix w o M u r = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    change (if a.2.val = 0 then 1 else 0) * (if a.2.val = 0 then 0 else 1) = (0 : ZMod 5)
    split <;> simp
  obtain ⟨v,hv⟩ := solveHermiteMeet_complete w o M u hn hk
  obtain ⟨hv0,hvk⟩ := solveHermiteMeet_sound w o M v hv
  have h0 := hvk ⟨0,0⟩
  have hz : v ⟨0,0⟩ = 0 := by
    unfold jetMatrix at h0
    rw [Finset.sum_eq_single (⟨0,0⟩ : CoeffIndex w)] at h0
    · simpa [M] using h0
    · intro a _ ha
      have hh : a.2.val ≠ 0 := by
        intro hz'
        obtain ⟨i,e⟩ := a
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact ha (congrArg (fun e : Fin 2 => (⟨0,e⟩ : CoeffIndex w)) (Fin.ext hz'))
      change (if a.2.val = 0 then 1 else 0) * v a = 0
      rw [ite_eq_right hh, zero_mul]
    · simp
  refine ⟨v,hv,hz,?_⟩
  intro ho
  apply hv0
  funext a
  obtain ⟨i,e⟩ := a
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  have hcases : e = 0 ∨ e = 1 := by
    rcases (show e.val = 0 ∨ e.val = 1 by have := e.isLt; change e.val < 2 at this; omega)
      with h | h
    · exact .inl (Fin.ext h)
    · exact .inr (Fin.ext h)
  change v ⟨0,e⟩ = 0
  rcases hcases with h | h
  · simpa only [h] using hz
  · simpa only [h] using ho

theorem solveHermiteMeet_zero_width_control :
    (solveHermiteMeet (fun _ : Fin 2 => 0) (fun _ : Fin 1 => 1)
      (fun _ _ => (0 : ZMod 5))).isNone = true := by decide

theorem solveHermiteMeet_empty_control :
    (solveHermiteMeet (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 0)
      (fun _ _ => (0 : ZMod 5))).isNone = true := by decide

end Controls
end PrimeFieldFactorization.RiemannRoch
