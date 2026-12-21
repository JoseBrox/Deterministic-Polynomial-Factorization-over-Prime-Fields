module

public import FactorizationAlgebra.RetainedVaryingCell
public import FactorizationAlgebra.ProperSplit
public import Mathlib.FieldTheory.Separable

@[expose] public section

open scoped Polynomial
open Polynomial PrimeFieldFactorization PrimeFieldFactorization.ExactMonic
open PrimeFieldFactorization.ExactMonic.VaryingCell

namespace PrimeFieldFactorization.VaryingCellF11

local instance varyingCellPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
abbrev k := ZMod 11
noncomputable def F : k[X] := X^5-1

theorem F_monic : F.Monic := by
  unfold F
  exact (monic_X_pow 5).sub_of_left (by simp)

theorem F_degree : F.natDegree = 5 := by
  unfold F
  rw [natDegree_sub_eq_left_of_natDegree_lt (by simp),natDegree_X_pow]

private theorem F_split : F.Splits := by
  have H : ((X : k[X])^11-X).Splits := Polynomial.splits_X_pow_char_sub_X k 11
  have hn : (X^11 - X : k[X]) ≠ 0 :=
    ((monic_X_pow 11).sub_of_left (by simp : (X : k[X]).degree < (X^11 : k[X]).degree)).ne_zero
  apply H.of_dvd hn
  exact ⟨X*(X^5+1),by unfold F; ring⟩

private theorem F_sep : F.Separable := by
  simpa only [F,C_1] using separable_X_pow_sub_C (n := 5) (1 : k) (by decide) one_ne_zero

def p (i : ℕ) : k := if i=5 then 1 else if i=0 then -1 else 0
theorem p_coeff (i : ℕ) : p i = F.coeff i := by
  by_cases h5 : i=5
  · subst i; simp [F,p,coeff_X_pow,coeff_one]
  · by_cases h0 : i=0
    · subst i; simp [F,p,coeff_X_pow]
    · simp [F,p,coeff_X_pow,coeff_one, h5, h0]

abbrev B := MarkAlgebra F
noncomputable instance ringNontrivial : Nontrivial B :=
  AdjoinRoot.nontrivial F (by rw [degree_eq_natDegree F_monic.ne_zero,F_degree]; decide)
def baseRuntime : CoeffOps (Fin 5 → k) := quotientOps (baseOps k) 5 p
noncomputable def baseModelF11 : CoeffModel (R := B) baseRuntime :=
  fixedModel (baseModel k) F F_monic (by decide) F_degree p p_coeff

def row (i : ℕ) (a : k) : Fin 5 → k :=
  fun j => if j.val=i then a else 0

def parent : Fin 2 → Fin 5 → k := ![row 2 5,row 1 (-1)]
def child₃ : Fin 1 → Fin 5 → k := ![row 1 (-3)]
def child₉ : Fin 1 → Fin 5 → k := ![row 1 (-9)]
def Uword : Fin 2 → Fin 5 → k := ![row 0 0,row 0 1]

noncomputable abbrev T : B := AdjoinRoot.root F
noncomputable abbrev Ccell : B[X] := modulus baseModelF11 parent
noncomputable abbrev C₃ : B[X] := modulus baseModelF11 child₃
noncomputable abbrev C₉ : B[X] := modulus baseModelF11 child₉

private theorem read_row (i : ℕ) (a : k) (hi : i < 5) :
    baseModelF11.read (row i a) = AdjoinRoot.of F a*T^i := by
  have hh : baseModelF11.read (row i a) = AdjoinRoot.mk F (readVector (baseModel k) (row i a)) :=
    fixedModel_read (baseModel k) F F_monic (by decide) F_degree p
      (fun j => p_coeff j) (row i a)
  rw [hh]
  have E : readVector (baseModel k) (row i a) = monomial i a := by
    ext j
    rw [coeff_readVector,coeff_monomial]
    by_cases hj : j<5
    · simp only [hj,dite_true,row]
      split_ifs with h
      · subst j; simp [baseModel]
      · simp [h, baseModel]
    · have hji : j ≠ i := by omega
      simp [hj,hji]
  rw [E, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,AdjoinRoot.mk_C,AdjoinRoot.mk_X]

private theorem read_parent :
    readVector baseModelF11 parent = C (5*T^2) + C (-T) * X := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  rw [coeff_readVector,C_mul_X_eq_monomial,coeff_add,coeff_C,coeff_monomial]
  by_cases hi : i < 2
  · interval_cases i
    · simp [parent, read_row 2 5 (by decide), map_ofNat]
    · simp [parent, read_row 1 (-1) (by decide)]
  · have h0 : i ≠ 0 := by omega
    have h1 : i ≠ 1 := by omega
    simp [hi,h0,h1]

private theorem read_child (a : k) :
    modulus baseModelF11 (![row 1 (-a)] : Fin 1 → Fin 5 → k) =
      X-C (AdjoinRoot.of F a*T) := by
  have E : readVector baseModelF11 (![row 1 (-a)] : Fin 1 → Fin 5 → k) =
      C (-(AdjoinRoot.of F a*T)) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [coeff_readVector,coeff_C]
    by_cases hi : i<1
    · have he : i=0 := by omega
      subst i
      change baseModelF11.read (row 1 (-a)) = -(AdjoinRoot.of F a*T)
      rw [read_row 1 (-a) (by decide),map_neg,pow_one,neg_mul]
    · have h0 : i ≠ 0 := by omega
      simp [hi,h0]
  rw [modulus,E,pow_one,map_neg,sub_eq_add_neg]

theorem actual_modulus_and_cuts :
    Ccell = X^2 - C T * X + C (5*T^2) ∧
    C₃ = X-C (3*T) ∧ C₉ = X-C (9*T) ∧ UniformCut Ccell C₃ C₉ := by
  have hP : Ccell = X^2 - C T * X + C (5*T^2) := by
    unfold Ccell
    rw [modulus,read_parent,map_neg]
    ring
  have h3 : C₃ = X-C (3*T) := by simpa only [C₃,child₃,map_ofNat] using read_child (3:k)
  have h9 : C₉ = X-C (9*T) := by simpa only [C₉,child₉,map_ofNat] using read_child (9:k)
  have hsum : (3:B)+9=1 := by
    exact_mod_cast congrArg (AdjoinRoot.of F) (show (3:k)+9=1 by decide)
  have hmul : (3:B)*9=5 := by
    exact_mod_cast congrArg (AdjoinRoot.of F) (show (3:k)*9=5 by decide)
  refine ⟨hP,h3,h9,modulus_monic _ _,modulus_monic _ _,?_,?_,?_⟩
  · rw [modulus_natDegree]; exact Nat.zero_lt_one
  · rw [modulus_natDegree]; exact Nat.zero_lt_one
  · rw [hP,h3,h9]
    calc
      _ = X^2 - C (((3:B)+9)*T)*X + C (((3:B)*9)*T^2) := by
        simp only [map_mul,map_add,map_pow]
        ring
      _ = _ := by rw [hsum,hmul,one_mul]

private theorem mark_T (t : k) (ht : F.IsRoot t) : markSpecialization F t ht T = t := by
  change markSpecialization F t ht (AdjoinRoot.mk F X) = t
  rw [mark_specialization_mk,eval_X]

private theorem root_iff (t : k) : F.IsRoot t ↔ t^5 = 1 := by
  unfold F
  rw [IsRoot.def,eval_sub,eval_pow,eval_X,eval_one,sub_eq_zero]

/-- The linear coefficient takes different values at actual first
roots; a constantVec-based input cannot represent this modulus. -/
theorem linear_coefficient_not_constant :
    ¬ ∃ a : k, (Ccell).coeff 1 = AdjoinRoot.of F a := by
  rintro ⟨a,ha⟩
  have hc : (Ccell).coeff 1 = -T := by
    rw [actual_modulus_and_cuts.1,coeff_add,coeff_sub,coeff_X_pow,
      C_mul_X_eq_monomial,coeff_monomial,coeff_C]
    simp
  rw [hc] at ha
  have he (t : k) (ht : F.IsRoot t) : -t = a := by
    have H := congrArg (markSpecialization F t ht) ha
    change markSpecialization F t ht (-T) = markSpecialization F t ht (AdjoinRoot.of F a) at H
    rw [map_neg,mark_T] at H
    simpa [markSpecialization] using H
  exact (by decide : -(1:k) ≠ -3)
    ((he 1 ((root_iff 1).mpr (by decide))).trans (he 3 ((root_iff 3).mpr (by decide))).symm)

/-- Orient by the nonsquare difference, as in the two-primary tournament.
This finite equality is on the authentic scalar vertices, not on dummy
extra roots; the modulus specializes to both actual outgoing edges. -/
theorem tournament_cell (t u : k) (ht : F.IsRoot t) (hu : F.IsRoot u) :
    ((Ccell.map (markSpecialization F t ht)).IsRoot u ↔ (u-t)^5 = -1) ∧
    ((C₃.map (markSpecialization F t ht)).IsRoot u ↔ u=3*t) ∧
    ((C₉.map (markSpecialization F t ht)).IsRoot u ↔ u=9*t) := by
  obtain ⟨_,h3,h9,hCut⟩ := actual_modulus_and_cuts
  have ht5 := (root_iff t).mp ht
  have hu5 := (root_iff u).mp hu
  have hOrient : (u-t)^5 = -1 ↔ u=3*t ∨ u=9*t :=
    (by decide : ∀ t u : k, t^5=1 → u^5=1 →
      ((u-t)^5 = -1 ↔ u=3*t ∨ u=9*t)) t u ht5 hu5
  have h3map : (C₃.map (markSpecialization F t ht)).IsRoot u ↔ u=3*t := by
    rw [h3]
    change ((X-C (3*T)).map (markSpecialization F t ht)).eval u = 0 ↔ _
    simp [map_ofNat,mark_T,sub_eq_zero]
  have h9map : (C₉.map (markSpecialization F t ht)).IsRoot u ↔ u=9*t := by
    rw [h9]
    change ((X-C (9*T)).map (markSpecialization F t ht)).eval u = 0 ↔ _
    simp [map_ofNat,mark_T,sub_eq_zero]
  refine ⟨?_,h3map,h9map⟩
  rw [← hCut.product,Polynomial.map_mul,IsRoot.def,eval_mul,mul_eq_zero]
  exact ((or_congr h3map h9map)).trans hOrient.symm

/-- U² is reduced in the represented varying-coefficient ring before
displaying the canonical two rows −5T², T. -/
theorem actual_runtime_square :
    (ops baseRuntime parent).eq ((ops baseRuntime parent).mul Uword Uword)
      (![row 2 (-5),row 1 1] : Fin 2 → Fin 5 → k) = true := by decide

/-- Restrict the very same U word to the actual proper child, not to
a separately supplied scalar result of the root computation. -/
theorem actual_runtime_projection :
    baseRuntime.eq (projectWords baseRuntime child₃ Uword (0 : Fin 1)) (row 1 3) = true :=
  by decide

theorem exact_child_projection :
    (model baseModelF11 Nat.zero_lt_one child₃).read (projectWords baseRuntime child₃ Uword) =
      childMap Ccell C₃ (dvd_of_mul_right_eq _ actual_modulus_and_cuts.2.2.2.product)
        ((model baseModelF11 (by decide : 0 < 2) parent).read Uword) :=
  projectWords_exact baseModelF11 _ _ (by decide) parent Uword child₃ _

theorem child_projects_onto_all_second_roots (u : k) (hu : F.IsRoot u) :
    ∃ (t : k) (ht : F.IsRoot t), (C₃.map (markSpecialization F t ht)).IsRoot u := by
  have hu5 := (root_iff u).mp hu
  have htu := (by decide : ∀ u : k, u^5=1 → (4*u)^5=1 ∧ u=3*(4*u)) u hu5
  let ht := (root_iff (4*u)).mpr htu.1
  exact ⟨4*u,ht,(tournament_cell _ _ ht hu).2.1.mpr htu.2⟩

/-- A factor whose roots were only the second projection of this proper
child could not be proper: that projection contains every original mark. -/
theorem second_projection_not_native_factor (g : k[X]) (hg : g.Monic) (hd : g ∣ F)
    (hproj : ∀ u : k, F.IsRoot u →
      (g.IsRoot u ↔ ∃ (t : k) (ht : F.IsRoot t), (C₃.map (markSpecialization F t ht)).IsRoot u)) :
    g = F := by
  have hAll (u : k) (hu : F.IsRoot u) : g.IsRoot u :=
    (hproj u hu).mpr (child_projects_onto_all_second_roots u hu)
  have he := (split_test_endpoints F g F_monic F_split F_sep).1.mpr hAll
  have hr : F ∣ g := by
    rw [← he]
    exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  exact eq_of_monic_of_dvd_of_natDegree_le F_monic hg hr
    (natDegree_le_of_dvd hd F_monic.ne_zero)

/-- A genuine first-mark guard is different: T−1 splits the actual
original F, with the exact native complement. -/
theorem original_guard_split :
    normalize (EuclideanDomain.gcd F (X-1)) = X-1 ∧ ProperSplit F (X-1) (F /ₘ (X-1)) := by
  let g : k[X] := X-1
  have hgm : g.Monic := by simpa only [g,C_1] using monic_X_sub_C (1:k)
  have hd : g ∣ F := ⟨X^4+X^3+X^2+X+1,by unfold F g; ring⟩
  have hDeg : g.natDegree = 1 := by simpa only [g,C_1] using natDegree_X_sub_C (1:k)
  let d := normalize (EuclideanDomain.gcd F g)
  have hdm : d.Monic := (split_test_monic_gcd F g F_monic F_sep).1
  have hl : g ∣ d := dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd hd (dvd_refl _))
  have hr : d ∣ g := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have eq : d = g := (eq_of_monic_of_dvd_of_natDegree_le hdm hgm hr
    (natDegree_le_of_dvd hl hdm.ne_zero)).symm
  refine ⟨eq,?_⟩
  apply properSplit_of_degree_test F_monic hgm
  · have h := modByMonic_add_div F g
    rwa [(modByMonic_eq_zero_iff_dvd hgm).mpr hd,zero_add] at h
  · rw [hDeg]; exact Nat.zero_lt_one
  · rw [hDeg,F_degree]; decide

#check actual_modulus_and_cuts
#check linear_coefficient_not_constant
#check tournament_cell
#check actual_runtime_square
#check actual_runtime_projection
#check exact_child_projection
#check second_projection_not_native_factor
#check original_guard_split

end PrimeFieldFactorization.VaryingCellF11
