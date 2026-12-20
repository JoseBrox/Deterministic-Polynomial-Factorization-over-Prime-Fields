module

public import FactorizationAlgebra.AffineModularSpan
public import FactorizationAlgebra.CorrectedIdealPreparedMeet

/-! A single finite field system for a numerator, its modular ideal
witnesses, and its signed infinity jets. The exported vector consists
only of the original numerator coordinates. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
open PrimeFieldFactorization.NativeKernel
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K]

/-- Search the computed native nullspace for a nonzero principal projection,
returning that projection rather than an arbitrary auxiliary column. -/
def solveAffineProjectedKernel {ι : Type} [Fintype ι] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (pick : ι → Fin n) : Option (ι → K) :=
  if hn : 0 < n then
    (buildFirstPassKernel A hn).bind fun out =>
      (firstCertifiedTest (fun j => ∃ a : ι, out.nativeColumn j (pick a) ≠ 0)
        (List.finRange (n-out.pivots))).map (fun j => out.nativeColumn j ∘ pick)
  else none

theorem solveAffineProjectedKernel_sound {ι : Type} [Fintype ι] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (pick : ι → Fin n)
    (u : ι → K) (ok : solveAffineProjectedKernel A pick = some u) :
    u ≠ 0 ∧ ∃ x, A.mulVec x = 0 ∧ x ∘ pick = u := by
  by_cases hn : 0<n
  · obtain ⟨out,hout⟩ := buildFirstPassKernel_total A hn
    unfold solveAffineProjectedKernel at ok
    rw [dite_eq_left hn,hout,Option.bind_some] at ok
    cases hj : firstCertifiedTest (fun j => ∃ a : ι, out.nativeColumn j (pick a) ≠ 0)
      (List.finRange (n-out.pivots)) with
    | none => rw [hj] at ok; contradiction
    | some j =>
      simp only [hj,Option.map_some,Option.some.injEq] at ok
      subst u
      obtain ⟨_,i,hi⟩ := firstCertifiedTest_sound _ _ hj
      exact ⟨fun h => hi (congrFun h i),out.nativeColumn j,
        affineModular_native_mem A hn out hout j,rfl⟩
  · simp [solveAffineProjectedKernel,hn] at ok

theorem solveAffineProjectedKernel_complete {ι : Type} [Fintype ι] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (pick : ι → Fin n) (x : Fin n → K)
    (hx : A.mulVec x = 0) (hnz : x ∘ pick ≠ 0) : ∃ u, solveAffineProjectedKernel A pick = some u := by
  obtain ⟨a,ha⟩ : ∃ a, x (pick a) ≠ 0 := by
    by_contra! h
    exact hnz (funext h)
  have hn := Nat.zero_lt_of_lt (pick a).isLt
  obtain ⟨out,hout⟩ := buildFirstPassKernel_total A hn
  obtain ⟨c,hc,_⟩ := (buildFirstPassKernel_native_exact A hn out hout x).mp hx
  have H : ∃ j, ∃ a, out.nativeColumn j (pick a) ≠ 0 := by
    by_contra! h
    apply ha
    rw [hc,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    simp [Pi.smul_apply,h j a]
  obtain ⟨j,hj⟩ := firstCertifiedTest_complete
    (fun j => ∃ a, out.nativeColumn j (pick a) ≠ 0)
    (List.finRange (n-out.pivots)) (by obtain ⟨j,hj⟩ := H; exact ⟨j,List.mem_finRange j,hj⟩)
  refine ⟨out.nativeColumn j ∘ pick, ?_⟩
  unfold solveAffineProjectedKernel
  rw [dite_eq_left hn,hout,Option.bind_some,hj]
  rfl

variable {q m n w s d t R e : ℕ}

abbrev AffineJointVars (q n m d t : ℕ) :=
  (Fin q × Fin n) ⊕ AffineModularVars m q d t
abbrev AffineJointRows (q R e : ℕ) := (Fin q × Fin R) ⊕ Fin e
abbrev affineJointSize (q n m d t R e : ℕ) :=
  (q*n+(m*d+(q*t+1))) + (q*R+e)

def affineJointColIndex (q n m d t R e : ℕ) :
    AffineJointVars q n m d t ⊕ Fin (q*R+e) ≃ Fin (affineJointSize q n m d t R e) :=
  ((Equiv.sumCongr ((Equiv.sumCongr finProdFinEquiv
    (affineModularVarIndex m q d t)).trans finSumFinEquiv) (Equiv.refl _)).trans finSumFinEquiv)

def affineJointRowIndex (q n m d t R e : ℕ) :
    AffineJointRows q R e ⊕ Fin (q*n+(m*d+(q*t+1))) ≃ Fin (affineJointSize q n m d t R e) :=
  ((Equiv.sumCongr ((Equiv.sumCongr finProdFinEquiv
    (Equiv.refl (Fin e))).trans finSumFinEquiv) (Equiv.refl _)).trans finSumFinEquiv).trans finAddFlip

/-- Finite-order rows have the negative identity in the target numerator
block, the product columns, and the scalar slack columns. Infinity rows
touch only the target block. The unused modular homogenizer is identically zero. -/
def affineJointEntry (G : Fin q → Fin m → Fin w → K) (c : Fin s → K)
    (jet : Fin e → Fin q × Fin n → K) :
    AffineJointRows q R e → AffineJointVars q n m d t → K
  | .inl (i,k), .inl (j,l) => if i=j ∧ k.val=l.val then -1 else 0
  | .inl (i,k), .inr a => affineModularEntry G (fun _ (_ : Fin 0) => 0) c i k.val a
  | .inr r, .inl a => jet r a
  | .inr _, .inr _ => 0

def affineJointMatrix (G : Fin q → Fin m → Fin w → K) (c : Fin s → K)
    (jet : Fin e → Fin q × Fin n → K) :
    Matrix (Fin (affineJointSize q n m d t R e)) (Fin (affineJointSize q n m d t R e)) K :=
  fun i j =>
    match (affineJointRowIndex q n m d t R e).symm i, (affineJointColIndex q n m d t R e).symm j with
    | .inl r, .inl a => affineJointEntry G c jet r a
    | _,_ => 0

def solveAffineJointBox (d : ℕ) (G : Fin q → Fin m → Fin w → K) (c : Fin s → K)
    (jet : Fin e → Fin q × Fin n → K) : Option (Fin q × Fin n → K) :=
  let t := d+w+n+1
  let R := w+d+n+(s+t)+1
  solveAffineProjectedKernel (affineJointMatrix (d := d) (t := t) (R := R) G c jet)
    (fun a => affineJointColIndex q n m d t R e (.inl (.inl a)))

omit [DecidableEq K] in
theorem affineJointMatrix_kernel (G : Fin q → Fin m → Fin w → K) (c : Fin s → K)
    (jet : Fin e → Fin q × Fin n → K) (z : Fin (affineJointSize q n m d t R e) → K) :
    (affineJointMatrix G c jet).mulVec z = 0 ↔
      ∀ r : AffineJointRows q R e, ∑ j : AffineJointVars q n m d t, affineJointEntry G c jet r j *
        z (affineJointColIndex q n m d t R e (.inl j)) = 0 := by
  let A := affineJointMatrix (d := d) (t := t) (R := R) G c jet
  let r := affineJointRowIndex q n m d t R e
  let p := affineJointColIndex q n m d t R e
  have E (i : AffineJointRows q R e ⊕ Fin (q*n+(m*d+(q*t+1)))) :
      A.mulVec z (r i) = match i with
        | .inl i => ∑ j : AffineJointVars q n m d t, affineJointEntry G c jet i j * z (p (.inl j))
        | .inr _ => 0 := by
    unfold Matrix.mulVec dotProduct
    rw [← p.sum_comp,Fintype.sum_sum_type]
    cases i <;> simp [A,r,p,affineJointMatrix]
  constructor
  · intro h i
    exact (E (.inl i)).symm.trans (congrFun h _)
  · intro h
    funext j
    obtain ⟨i,rfl⟩ := r.surjective j
    rw [E]
    rcases i with i | i
    · exact h i
    · rfl

omit [DecidableEq K] in
private theorem affineJoint_delta (x : Fin q × Fin n → K) (i : Fin q) (k : ℕ) :
    (∑ j : Fin q, ∑ l : Fin n, (if i=j ∧ k=l.val then (-1:K) else 0) * x (j,l)) =
      -denseCertificateRead (fun l => x (i,l)) k := by
  rw [Finset.sum_eq_single i]
  · have H : ∀ l : Fin n, (if i=i ∧ k=l.val then (-1:K) else 0) * x (i,l) =
        -(if l.val=k then x (i,l) else 0) := by
      intro l
      by_cases h : k=l.val
      · simp [h]
      · simp [h, Ne.symm h]
    rw [show (∑ l : Fin n, (if i=i ∧ k=l.val then (-1:K) else 0) * x (i,l)) =
        ∑ l : Fin n, -(if l.val=k then x (i,l) else 0) from Finset.sum_congr rfl (fun l _ => H l),
      Finset.sum_neg_distrib]
    congr 1
    unfold denseCertificateRead
    split_ifs with hk
    · rw [Finset.sum_eq_single (⟨k,hk⟩ : Fin n)]
      · simp
      · intro l _ hl
        have H' : l.val ≠ k := fun he => hl (Fin.ext he)
        simp [H']
      · simp
    · apply Finset.sum_eq_zero
      intro l _
      have H' : l.val ≠ k := by have := l.isLt; omega
      simp [H']
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

omit [DecidableEq K] in
private theorem affineJoint_finite_row
    (G : Fin q → Fin m → Fin w → K) (c : Fin s → K) (jet : Fin e → Fin q × Fin n → K)
    (x : AffineJointVars q n m d t → K) (i : Fin q) (k : Fin R) :
    (∑ j, affineJointEntry G c jet (.inl (i,k)) j * x j) =
      ((∑ j : Fin m, denseCertificatePolynomial (G i j) *
        denseCertificatePolynomial (fun e : Fin d => x (.inr (.inl (j,e))))) +
        denseCertificatePolynomial c * denseCertificatePolynomial (fun e : Fin t => x (.inr (.inr (.inl (i,e))))) -
        denseCertificatePolynomial (fun l => x (.inl (i,l)))).coeff k.val := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [affineJointEntry]
  rw [affineJoint_delta (fun a => x (.inl a)) i k.val,
    affineModularEntry_coeff G (fun _ (_ : Fin 0) => 0) c (fun a => x (.inr a)) i k.val]
  have E : denseCertificatePolynomial (fun _ : Fin 0 => (0:K)) = 0 := by
    simp [denseCertificatePolynomial]
  rw [E,mul_zero,sub_zero,coeff_sub,denseCertificatePolynomial_coeff]
  ring

omit [DecidableEq K] in
private theorem affineJoint_inf_row
    (G : Fin q → Fin m → Fin w → K) (c : Fin s → K) (jet : Fin e → Fin q × Fin n → K)
    (x : AffineJointVars q n m d t → K) (r : Fin e) :
    (∑ j, affineJointEntry (R := R) G c jet (.inr r) j * x j) =
      ∑ a, jet r a * x (.inl a) := by
  simp [Fintype.sum_sum_type,affineJointEntry]

omit [DecidableEq K] in
private theorem affineJoint_high (G : Fin q → Fin m → Fin w → K) (c : Fin s → K)
    (jet : Fin e → Fin q × Fin n → K) (i : Fin q) (k : ℕ)
    (hk : w+d+n+(s+t)+1 ≤ k) (x : AffineJointVars q n m d t → K) :
    (((∑ j : Fin m, denseCertificatePolynomial (G i j) *
        denseCertificatePolynomial (fun e : Fin d => x (.inr (.inl (j,e))))) +
        denseCertificatePolynomial c * denseCertificatePolynomial (fun e : Fin t => x (.inr (.inr (.inl (i,e))))) -
        denseCertificatePolynomial (fun l => x (.inl (i,l)))).coeff k) = 0 := by
  have E := (affineJoint_finite_row G c jet x i (⟨k,Nat.lt_succ_self k⟩ : Fin (k+1))).symm
  rw [E]
  apply Finset.sum_eq_zero
  intro j _
  cases j with
  | inl a =>
    have H : k ≠ a.2.val := by have := a.2.isLt; omega
    simp [affineJointEntry,H]
  | inr a =>
    have H := affineModularEntry_zero_above G (fun _ (_ : Fin 0) => 0) c i k
      (show w+d+0+(s+t)+1 ≤ k by omega) a
    change affineModularEntry G (fun _ (_ : Fin 0) => 0) c i k a * _ = 0
    rw [H,zero_mul]

/-- Every returned bounded numerator is nonzero and satisfies both
the modular finite and the supplied simultaneous infinity equations;
the algorithm never reports an auxiliary-only nullspace column. -/
theorem solveAffineJointBox_exact (d : ℕ) (G : Fin q → Fin m → Fin w → K) (c : Fin s → K)
    (jet : Fin e → Fin q × Fin n → K)
    (hc : (denseCertificatePolynomial c).Monic) (hd : (denseCertificatePolynomial c).natDegree = d)
    (hcspan : ∀ b : Fin q → K[X], ∃ v, denseCertificateMatrix G *ᵥ v =
      (fun i => denseCertificatePolynomial c * b i)) :
    let Good (u : Fin q × Fin n → K) :=
      u ≠ 0 ∧ (∃ p, denseCertificateMatrix G *ᵥ p =
          fun i => denseCertificatePolynomial (fun k => u (i,k))) ∧
        ∀ r, ∑ a, jet r a * u a = 0
    (∀ u, solveAffineJointBox d G c jet = some u → Good u) ∧
      (solveAffineJointBox d G c jet = none ↔ ¬ ∃ u, Good u) := by
  dsimp only
  let t := d+w+n+1
  let R := w+d+n+(s+t)+1
  let M := affineJointMatrix (d := d) (t := t) (R := R) G c jet
  let p := affineJointColIndex q n m d t R e
  let pick := fun a : Fin q × Fin n => p (.inl (.inl a))
  have hs (u : Fin q × Fin n → K) (ok : solveAffineJointBox d G c jet = some u) :
      u ≠ 0 ∧ (∃ p, denseCertificateMatrix G *ᵥ p =
        fun i => denseCertificatePolynomial (fun k => u (i,k))) ∧
        ∀ r, ∑ a, jet r a * u a = 0 := by
    obtain ⟨hu,z,hz,hproj⟩ := solveAffineProjectedKernel_sound M pick u ok
    let x := fun a : AffineJointVars q n m d t => z (p (.inl a))
    have hx (a : Fin q × Fin n) : x (.inl a) = u a := congrFun hproj a
    have H := (affineJointMatrix_kernel G c jet z).mp hz
    refine ⟨hu, ?_, ?_⟩
    · apply (affineModularSpanCheck_exact d G (fun i k => u (i,k)) c hc hd hcspan).mp
      apply (affineModularSpanCheck_equations d G (fun i k => u (i,k)) c).mpr
      refine ⟨fun j k => x (.inr (.inl (j,k))),fun i k => x (.inr (.inr (.inl (i,k)))),fun i => ?_⟩
      apply sub_eq_zero.mp
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro k
      rw [← show (fun l => x (.inl (i,l))) = (fun l => u (i,l)) from funext (fun l => hx (i,l))]
      rw [coeff_zero]
      by_cases hk : k<R
      · rw [← affineJoint_finite_row G c jet x i (⟨k,hk⟩ : Fin R)]
        exact H (.inl (i,⟨k,hk⟩))
      · exact affineJoint_high G c jet i k (Nat.le_of_not_gt hk) x
    · intro r
      have E := H (.inr r)
      change ∑ j, affineJointEntry G c jet (.inr r) j * x j = 0 at E
      rw [affineJoint_inf_row] at E
      simpa only [hx] using E
  refine ⟨hs, ?_⟩
  constructor
  · rintro hn ⟨u,hu,hN,hI⟩
    obtain ⟨a,b,h⟩ := (affineModularSpanCheck_equations d G (fun i k => u (i,k)) c).mp
      ((affineModularSpanCheck_exact d G (fun i k => u (i,k)) c hc hd hcspan).mpr hN)
    let x : AffineJointVars q n m d t → K
      | .inl a₀ => u a₀
      | .inr (.inl (j,k)) => a j k
      | .inr (.inr (.inl (i,k))) => b i k
      | .inr (.inr (.inr _)) => 0
    let z : Fin (affineJointSize q n m d t R e) → K := fun k =>
      match p.symm k with
      | .inl j => x j
      | .inr _ => 0
    have H (j : AffineJointVars q n m d t) : z (p (.inl j)) = x j := by simp [z]
    have hz : M.mulVec z = 0 := (affineJointMatrix_kernel G c jet z).mpr (fun r => by
      change ∑ j, affineJointEntry G c jet r j * z (p (.inl j)) = 0
      simp_rw [H]
      rcases r with ⟨i,k⟩ | r
      · rw [affineJoint_finite_row]
        change ((∑ j, denseCertificatePolynomial (G i j) * denseCertificatePolynomial (a j)) +
          denseCertificatePolynomial c * denseCertificatePolynomial (b i) -
          denseCertificatePolynomial (fun k => u (i,k))).coeff k.val = 0
        rw [h,sub_self,coeff_zero]
      · rw [affineJoint_inf_row]
        exact hI r)
    have hproj : z ∘ pick = u := funext (fun j => H (.inl j))
    obtain ⟨y,hy⟩ := solveAffineProjectedKernel_complete M pick z hz (hproj.symm ▸ hu)
    change solveAffineProjectedKernel M pick = none at hn
    rw [hn] at hy
    contradiction
  · intro hn
    cases h : solveAffineJointBox d G c jet with
    | none => rfl
    | some u => exact False.elim (hn ⟨u,hs u h⟩)

section Actual

variable {F : K[X]} {v u ell : ℕ}

noncomputable def affineJointUnitColumns (j i : Fin q) : K[X] :=
  if i=j then 1 else 0

/-- Tables for the literal ambient Y basis. Radicand reversal and every
unit-column row are generated from dense field data, not sparse polynomials. -/
def affineJointTables (f : Fin v → K) (degF d : ℕ) (ζ : K) : HermiteJetTables K q q where
  radicand := fun k => if k ≤ degF then denseCertificateRead f (degF-k) else 0
  colRev := fun j i k => if i=j ∧ k=0 then 1 else 0
  height := fun j => j.val*d
  weight := fun _ i => i.val*d
  phase := fun j => ζ⁻¹ ^ j.val

omit [DecidableEq K] in
theorem affineJointTables_auth (D : SplitKummerInfinityData F q d)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) (hd : F.natDegree = ell) :
    (affineJointTables (q := q) f ell d D.zeta).Authentic D affineJointUnitColumns := by
  classical
  refine ⟨?_,?_,?_,?_,funext (fun j => (D.sheet_eq j).symm)⟩
  · funext k
    change (if k ≤ ell then denseCertificateRead f (ell-k) else 0) = F.reverse.coeff k
    rw [coeff_reverse, hd]
    by_cases hk : k≤ell
    · rw [ite_eq_left hk, ← denseCertificatePolynomial_coeff, hf]
      congr 1
      simp [hk]
    · rw [ite_eq_right hk]
      have H : revAtFun ell k = k := by simp [revAtFun,hk]
      change 0 = F.coeff (revAtFun ell k)
      rw [H, coeff_eq_zero_of_natDegree_lt (by omega)]
  · funext j i k
    change (if i=j ∧ k=0 then 1 else 0) = (affineJointUnitColumns j i : K[X]).reverse.coeff k
    by_cases hij : i=j
    · have h1 : (1 : K[X]).reverse = 1 := by simpa using (reverse_C (1:K))
      simp [affineJointUnitColumns,hij,h1,coeff_one]
    · simp [affineJointUnitColumns,hij]
  · funext j
    change j.val*d = infinityHeight d (affineJointUnitColumns j : Fin q → K[X])
    have H : (Finset.univ.filter (fun i : Fin q => (affineJointUnitColumns j i : K[X]) ≠ 0)) = {j} := by
      ext i
      by_cases hij : i=j <;> simp [affineJointUnitColumns,hij]
    rw [infinityHeight,H,Finset.sup_singleton]
    simp [infinityWeight,affineJointUnitColumns]
  · funext j i
    change i.val*d = infinityWeight d (affineJointUnitColumns j : Fin q → K[X]) i
    by_cases hij : i=j <;> simp [infinityWeight,affineJointUnitColumns,hij]

/-- Joint finite/infinity execution from actual dense radicand and ideal
generators. baseDegree is the degree of the scalar used for the finite
ideal quotient; denomDegree is the degree of the fraction denominator. -/
def solveAffineJointPrepared (degF d baseDegree denomDegree : ℕ) (ζ : K)
    (f : Fin v → K) (g : Fin m → Fin q → Fin u → K) (c : Fin s → K)
    (req : Fin q → ℤ) (n : ℕ) : Option (Fin q × Fin n → K) :=
  let T := affineJointTables f degF d ζ
  let width := fun _ : Fin q => n
  let H := hermiteJetCap T width
  let order := hermiteCommonOrders req H denomDegree
  let powers := buildInfinityPowerTable q (infinityPreparedPrecision order) T.radicand
  solveAffineJointBox baseDegree
    (fun i (j : Fin (m*q)) => denseAffineFoldPresentation (w := u+v) f g i (finProdFinEquiv.symm j))
    c (fun r a => hermitePreparedJet T powers H width order (finSigmaFinEquiv.symm r) ⟨a.1,a.2⟩)

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "B" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "b₀" => affineMonomialBasis (F := F) D.zeta hz hq hF

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem affineJoint_repr (N : Fin q → Fin n → K) (i : Fin q) :
    (b₀).repr (affinePresentationValue D.zeta hz hq hF (denseAffineRawPolynomial N)) i =
      denseCertificatePolynomial (N i) := by
  rw [denseAffineRawPolynomial_value, (b₀).repr_sum_self]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem affineJoint_frac_nonzero (V : P →₀ ℤ) (x : Fin q × Fin n → K) (hx : x ≠ 0) :
    affineModularFraction D.zeta hz hq hF V (fun i k => x (i,k)) ≠ 0 := by
  unfold affineModularFraction
  apply div_ne_zero _ (affineClearingValue_ne_zero V)
  apply (map_ne_zero_iff _ (IsIntegralClosure.algebraMap_injective B K[X] L)).mpr
  intro h
  apply hx
  funext a
  have E := affineJoint_repr D hz hq hF (fun i k => x (i,k)) a.1
  have H := map_zero (b₀).repr.toLinearMap
  change (b₀).repr 0 = 0 at H
  rw [h,H] at E
  have Ec := congrArg (fun p : K[X] => p.coeff a.2.val) E
  change (0 : K[X]).coeff _ = _ at Ec
  rw [coeff_zero,denseCertificatePolynomial_coeff,denseCertificateRead, dite_eq_left a.2.isLt] at Ec
  exact Ec.symm

omit [DecidableEq K] [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem affineJoint_coverPoly (p : K[X]) :
    coverPolynomial F q p = algebraMap K[X] L p := by
  rw [IsScalarTower.algebraMap_apply K[X] (RatFunc K) L]
  rfl

omit [DecidableEq K] [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem affineJoint_unitNumerator (j : Fin q) :
    coverNumerator F q (affineJointUnitColumns j) = (AdjoinRoot.root (coverKummerPolynomial F q))^j.val := by
  unfold coverNumerator
  rw [Finset.sum_eq_single j]
  · simp [affineJointUnitColumns,affineJoint_coverPoly]
  · intro i _ hi
    simp [affineJointUnitColumns,hi,affineJoint_coverPoly]
  · simp

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem affineJoint_commonSection (V : P →₀ ℤ) (x : Fin q × Fin n → K) :
    hermiteCommonSection (F := F) affineJointUnitColumns (affineNegativeDenominator V)
      (fun _ : Fin q => n) (fun a => x (a.1,a.2)) =
        affineModularFraction D.zeta hz hq hF V (fun i k => x (i,k)) := by
  have E (i : Fin q) := affineJoint_repr D hz hq hF (fun i k => x (i,k)) i
  have HV :
      coverNumerator F q (fun i => denseCertificatePolynomial (fun k => x (i,k))) =
        algebraMap B L (affinePresentationValue D.zeta hz hq hF
          (denseAffineRawPolynomial (fun i k => x (i,k)))) := by
    simp_rw [← E]
    exact affineMonomialRows_value D.zeta hz hq hF _
  have Hc : coverPolynomial F q (affineNegativeDenominator V) = affineClearingValue V :=
    affineJoint_coverPoly _
  unfold affineModularFraction hermiteCommonSection
  rw [← HV, ← Hc,Fintype.sum_sigma,coverNumerator,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [affineJoint_unitNumerator,div_eq_mul_inv, ← mul_assoc, affineJoint_coverPoly]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  congr 2
  unfold denseCertificatePolynomial
  rw [map_sum]
  simp_rw [C_mul_X_pow_eq_monomial]

/-- Actual HNF-free joint meet, not just independent finite and infinity
checks. Uses a certified generating family for the corrected ideal, its
actual scalar inclusion polynomial, and the ambient numerator width
from the actual signed infinity bounds. Returns the literal same
numerator over the original clearing denominator, or excludes every
nonzero function satisfying both families of lower bounds. -/
theorem solveAffineJointPrepared_exact
    (V : P →₀ ℤ) (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (hdegF : F.natDegree = ell)
    (g : Fin m → Fin q → Fin u → K) (hg : denseAffinePacketSpan D.zeta hz hq hF g = correctedAffineIdeal V)
    (c : Fin s → K) (hc : denseCertificatePolynomial c = affineBaseDenominator (correctedAffineExponent V))
    (baseDegree : ℕ) (hbase : (denseCertificatePolynomial c).natDegree = baseDegree)
    (req : Fin q → ℤ) (n : ℕ)
    (hn : infinityUniformNumeratorCap (affineNegativeDenominator V).natDegree req < n) :
    let run := solveAffineJointPrepared ell d baseDegree (affineNegativeDenominator V).natDegree D.zeta f g c req n
    (∀ x, run = some x →
      let h := affineModularFraction D.zeta hz hq hF V (fun i k => x (i,k))
      h ≠ 0 ∧ (∀ p : P, V p ≤ coverAffinePrincipalCoeff F q h p) ∧
        ∀ j, req j ≤ coverInfinityOrder D j h) ∧
    (run = none ↔ ¬ ∃ h : L, h ≠ 0 ∧ (∀ p : P, V p ≤ coverAffinePrincipalCoeff F q h p) ∧
      ∀ j, req j ≤ coverInfinityOrder D j h) := by
  dsimp only
  let den := affineNegativeDenominator V
  have hden : den ≠ 0 := (affineNegativeDenominator_clears V).1.ne_zero
  let T := affineJointTables (q := q) f ell d D.zeta
  let width := fun _ : Fin q => n
  let H := hermiteJetCap T width
  let order := hermiteCommonOrders req H den.natDegree
  let power := buildInfinityPowerTable q (infinityPreparedPrecision order) T.radicand
  let E := finSigmaFinEquiv (n := order)
  let jet := fun r (a : Fin q × Fin n) => hermitePreparedJet T power H width order (E.symm r) ⟨a.1,a.2⟩
  let e : Fin m × Fin q ≃ Fin (m*q) := finProdFinEquiv
  let G₀ := denseAffineFoldPresentation (w := u+v) f g
  let G := fun i j => G₀ i (e.symm j)
  let run := solveAffineJointBox baseDegree G c jet
  let val := fun x : Fin q × Fin n → K => affineModularFraction D.zeta hz hq hF V (fun i k => x (i,k))
  have GE : denseCertificateMatrix G₀ = affinePresentationMatrix F q (fun j => denseAffineRawPolynomial (g j)) :=
    denseAffineFoldPresentation_eq D.zeta hz hq hF f hf le_rfl g
  have GF (p : Fin (m*q) → K[X]) : denseCertificateMatrix G *ᵥ p =
      denseCertificateMatrix G₀ *ᵥ (p ∘ e) := by
    funext i
    unfold Matrix.mulVec dotProduct
    rw [← e.sum_comp]
    simp [G,denseCertificateMatrix]
  have GA (a : B) : a ∈ correctedAffineIdeal V ↔
      ∃ p, denseCertificateMatrix G *ᵥ p = (b₀).equivFun a := by
    rw [show (a ∈ correctedAffineIdeal V) ↔
      ∃ p, denseCertificateMatrix G₀ *ᵥ p = (b₀).equivFun a from by
      rw [GE]
      exact affinePresentationMatrix_membership D.zeta hz hq hF _ _ hg a]
    constructor
    · rintro ⟨p,hp⟩
      refine ⟨p ∘ e.symm, ?_⟩
      rw [GF]
      simpa [Function.comp_def] using hp
    · rintro ⟨p,hp⟩
      exact ⟨p ∘ e,(GF p).symm.trans hp⟩
  have hs (x : Fin q → K[X]) : ∃ p, denseCertificateMatrix G *ᵥ p =
      fun i => denseCertificatePolynomial c * x i := by
    let a := (b₀).equivFun.symm x
    have H₀ : denseCertificatePolynomial c • a ∈ correctedAffineIdeal V := by
      rw [Algebra.smul_def,hc]
      exact effectiveAffineIdeal_scalar_mul_mem (correctedAffineExponent V) a
    obtain ⟨p,hp⟩ := (GA _).mp H₀
    refine ⟨p,hp.trans ?_⟩
    rw [LinearEquiv.map_smul,(b₀).equivFun.apply_symm_apply]
    rfl
  have Hrun := solveAffineJointBox_exact (n := n) baseDegree G c jet
    (hc ▸ affineBaseDenominator_monic _) hbase hs
  have HI (x : Fin q × Fin n → K) (hx : x ≠ 0) :
      (∀ r, ∑ a, jet r a * x a = 0) ↔ ∀ j, req j ≤ coverInfinityOrder D j (val x) := by
    have ht := affineJointTables_auth D f hf hdegF
    have hv := affineJoint_commonSection D hz hq hF V x
    have hxv := affineJoint_frac_nonzero D hz hq hF V x hx
    have HJet := hermiteCommonJet_kernel_iff D hq T affineJointUnitColumns ht den hden H width
      (hermiteJetCap_covers T D affineJointUnitColumns ht width) req
      (fun a => x (a.1,a.2)) (hv.symm ▸ hxv)
    rw [hv] at HJet
    have Eᵣ (r : JetIndex order) :
        (∑ a, jet (E r) a * x a) =
          jetMatrix width order (hermiteCommonJet T H width order) (fun a => x (a.1,a.2)) r := by
      unfold jetMatrix
      rw [Fintype.sum_prod_type,Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro k _
      change hermitePreparedJet T power H width order (E.symm (E r)) ⟨i,k⟩ * x (i,k) = _
      rw [Equiv.symm_apply_apply, hermitePreparedJet_exact]
    rw [← HJet]
    constructor
    · intro h r
      exact (Eᵣ r).symm.trans (h (E r))
    · intro h r
      obtain ⟨r,rfl⟩ := E.surjective r
      exact (Eᵣ r).trans (h r)
  have HF (x : Fin q × Fin n → K) (hx : x ≠ 0) :
      (∃ p, denseCertificateMatrix G *ᵥ p = fun i => denseCertificatePolynomial (fun k => x (i,k))) ↔
        ∀ p : P, V p ≤ coverAffinePrincipalCoeff F q (val x) p := by
    have HE : (b₀).equivFun (affinePresentationValue D.zeta hz hq hF
      (denseAffineRawPolynomial (fun i k => x (i,k)))) = fun i => denseCertificatePolynomial (fun k => x (i,k)) :=
        funext (affineJoint_repr D hz hq hF (fun i k => x (i,k)))
    rw [← HE, ← GA]
    have F₀ := affineModularCorrectedCheck_finiteOrders D.zeta hz hq hF V baseDegree f hf g hg (fun i k => x (i,k))
      c hc hbase
    rw [affineModularCorrectedCheck_exact D.zeta hz hq hF V baseDegree f hf g hg _ c hc hbase] at F₀
    exact F₀.trans (or_iff_right (affineJoint_frac_nonzero D hz hq hF V x hx))
  change (∀ x, run = some x → val x ≠ 0 ∧ (∀ p : P, V p ≤ coverAffinePrincipalCoeff F q (val x) p) ∧
    ∀ j, req j ≤ coverInfinityOrder D j (val x)) ∧ (run = none ↔ _)
  have Hsound x (ok : run = some x) := Hrun.1 x ok
  have hRun : run = none ↔ ¬ ∃ x : Fin q × Fin n → K, x ≠ 0 ∧
      (∃ p, denseCertificateMatrix G *ᵥ p = fun i => denseCertificatePolynomial (fun k => x (i,k))) ∧
      ∀ r, ∑ a, jet r a * x a = 0 := Hrun.2
  refine ⟨fun x hx => ⟨affineJoint_frac_nonzero D hz hq hF V x (Hsound x hx).1,
    (HF x (Hsound x hx).1).mp (Hsound x hx).2.1, (HI x (Hsound x hx).1).mp (Hsound x hx).2.2⟩, ?_⟩
  rw [hRun]
  constructor
  · rintro hnone ⟨h,hh,hf',hi⟩
    obtain ⟨a,ha,hr⟩ := (correctedAffineIdeal_fraction_iff V h).mp (Or.inr hf')
    let rows := fun i : Fin q => (b₀).repr a i
    have hrep : coverPolynomial F q den * h = coverNumerator F q rows := by
      rw [affineJoint_coverPoly, mul_comm, affineMonomialRows_value]
      exact (eq_div_iff (affineClearingValue_ne_zero V)).mp hr
    have hd := coverInfinity_numerator_degree_le D h den hden rows hrep req hi
    let x := fun i : Fin q × Fin n => (rows i.1).coeff i.2.val
    have Hx : ∀ i, denseCertificatePolynomial (fun k : Fin n => x (i,k)) = rows i := by
      have H := multipliers_coeff_inverse (K := K) (fun _ : Fin q => n) rows
        (fun i k hk => coeff_eq_zero_of_natDegree_lt ((hd i).trans_lt (hn.trans_le hk)))
      exact congrFun H
    have hA : affinePresentationValue D.zeta hz hq hF
      (denseAffineRawPolynomial (fun i k => x (i,k))) = a := by
      apply (b₀).equivFun.injective
      funext i
      exact (affineJoint_repr D hz hq hF _ i).trans (Hx i)
    have hval : val x = h := by
      dsimp [val,affineModularFraction]
      rw [hA]
      exact hr.symm
    have hx : x ≠ 0 := by
      intro hx
      have hz₀ : (0 : B) = a := by
        have E₀ := hA
        rw [hx, denseAffineRawPolynomial_value] at E₀
        simpa [denseCertificatePolynomial] using E₀
      apply hh
      rw [hr, ← hz₀, map_zero,zero_div]
    exact hnone ⟨x,hx,(HF x hx).mpr (hval.symm ▸ hf'),(HI x hx).mpr (hval.symm ▸ hi)⟩
  · rintro hnone ⟨x,hx,hf',hi⟩
    exact hnone ⟨val x, affineJoint_frac_nonzero D hz hq hF V x hx,
      (HF x hx).mp hf', (HI x hx).mp hi⟩

end Actual
end PrimeFieldFactorization.RiemannRoch
