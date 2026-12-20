import FactorizationAlgebra.ConductorReducedForm
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.List.Nodup

namespace PrimeFieldFactorization.ConductorReducedEnum

open ConductorCMOrder ConductorPrincipalWords ConductorIdealTrace ConductorReducedForm
open SharedCMWitness (discriminantSize)
open scoped NumberField

/-- Only the positive leading coefficients allowed by 3A²≤D are visited. -/
def leading (D : Nat) : List Nat := List.range' 1 (D/3).sqrt

/-- Index the integer interval [-A,A] by j=0,...,2A, and compute the only
possible C. The exact Reduced test rejects the nonintegral quotient cases. -/
def candidate (D A j : Nat) : Form :=
  let B : Int := (j : Int)-(A : Int)
  ⟨A,B,(B.natAbs^2+D)/(4*A)⟩

def row (D A : Nat) : List Form :=
  (List.range (2*A+1)).map (candidate D A)

def candidates (D : Nat) : List Form := (leading D).flatMap (row D)

def enumerate (D : Nat) : List Form :=
  (candidates D).filter (fun f => decide (Reduced D f))

theorem mem_leading (D A : Nat) : A ∈ leading D ↔ 0 < A ∧ 3*A*A ≤ D := by
  simp only [leading, List.mem_range'_1]
  have hdiv : A*A ≤ D/3 ↔ A*A*3 ≤ D := Nat.le_div_iff_mul_le (by decide)
  have he : A ≤ (D/3).sqrt ↔ 3*A*A ≤ D := by
    rw [Nat.le_sqrt, hdiv, show A*A*3 = 3*A*A by ac_rfl]
  omega

private theorem middle_bounds (f : Form) (h : f.B.natAbs ≤ f.A) :
    -(f.A : Int) ≤ f.B ∧ f.B ≤ (f.A : Int) := by
  have hn := Int.le_natAbs (a := -f.B)
  have hp := Int.le_natAbs (a := f.B)
  rw [Int.natAbs_neg] at hn
  omega

theorem candidate_reconstructs (D : Nat) (f : Form) (h : Reduced D f) :
    ∃ j < 2*f.A+1, candidate D f.A j = f := by
  obtain ⟨hpos,hB,_,_,_,hD⟩ := h
  obtain ⟨hlo,hhi⟩ := middle_bounds f hB
  let j := (f.B+(f.A:Int)).toNat
  have hj : (j : Int) = f.B+(f.A : Int) := Int.toNat_of_nonneg (by omega)
  have hB' : (j : Int)-(f.A : Int) = f.B := by omega
  have hN : f.B.natAbs^2+D = 4*f.A*f.C := by
    have hh : (f.B.natAbs : Int)^2 = f.B^2 := by
      simpa only [pow_two] using (Int.natAbs_mul_self' (a := f.B))
    rw [← hh] at hD
    exact_mod_cast hD
  have hC : (f.B.natAbs^2+D)/(4*f.A) = f.C := by
    rw [hN]
    exact Nat.mul_div_cancel_left _ (Nat.mul_pos (by decide) hpos)
  refine ⟨j,by omega,?_⟩
  unfold candidate
  dsimp only
  rw [hB',hC]

/-- Every reduced form for this exact discriminant appears, and every
returned item is reduced. This is a geometric/form enumeration theorem,
not yet a theorem about ideal-class representatives. -/
theorem mem_enumerate (D : Nat) (f : Form) : f ∈ enumerate D ↔ Reduced D f := by
  simp only [enumerate, List.mem_filter, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
  obtain ⟨j,hj,hf⟩ := candidate_reconstructs D f h
  exact List.mem_flatMap.mpr ⟨f.A,(mem_leading D f.A).mpr ⟨h.1,reduced_norm_bound D f h⟩,
    List.mem_map.mpr ⟨j,List.mem_range.mpr hj,hf⟩⟩

theorem candidate_injective (D A : Nat) : Function.Injective (candidate D A) := by
  intro i j h
  have hh := congrArg Form.B h
  change (i : Int)-(A : Int) = (j : Int)-(A : Int) at hh
  omega

theorem row_nodup (D A : Nat) : (row D A).Nodup :=
  List.Nodup.map (candidate_injective D A) List.nodup_range

theorem row_leading (D A : Nat) (f : Form) (h : f ∈ row D A) : f.A = A := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem candidates_nodup (D : Nat) : (candidates D).Nodup := by
  apply List.nodup_flatMap.mpr
  have hl : (leading D).Nodup := List.nodup_range'
  refine ⟨fun A _ => row_nodup D A, hl.imp ?_⟩
  intro A B hn
  apply List.disjoint_left.mpr
  intro f h1 h2
  exact hn ((row_leading D A f h1).symm.trans (row_leading D B f h2))

theorem enumerate_nodup (D : Nat) : (enumerate D).Nodup :=
  (candidates_nodup D).filter _

/-- The actual ordered list of forms with their literal multiplication
bases. A later stage can keep each form as the receipt for its own basis. -/
def basisRows (a : Nat) : List (Form × Two) :=
  (enumerate (discriminantSize a)).map fun f => (f, formWords (wT a) f)

theorem mem_basisRows (a : Nat) (f : Form) (b : Two) :
    (f,b) ∈ basisRows a ↔ authenticate a f = some b := by
  rw [authenticate_iff]
  constructor
  · intro hm
    obtain ⟨g,hg,he⟩ := List.mem_map.mp hm
    have hf := (congrArg Prod.fst he).symm
    change f = g at hf
    subst g
    exact ⟨(mem_enumerate _ _).mp hg,(congrArg Prod.snd he).symm⟩
  · rintro ⟨hf,rfl⟩
    exact List.mem_map.mpr ⟨f,(mem_enumerate _ _).mpr hf,rfl⟩

theorem basisRows_nodup (a : Nat) : (basisRows a).Nodup := by
  apply List.Nodup.map _ (enumerate_nodup _)
  intro f g h
  exact congrArg Prod.fst h

/-- Each paired basis defines a nonzero ideal in the actual CM order
with the certified norm. The input supplies only the prime radicand. -/
theorem basisRows_certified (a : Nat) [Fact a.Prime] (ha : 3 < a) (f : Form) (b : Two)
    (h : (f,b) ∈ basisRows a) :
    genIdeal ha (words b) ≠ ⊥ ∧
      Ideal.absNorm (genIdeal ha (words b)) = f.A ∧ 3*f.A*f.A ≤ discriminantSize a := by
  obtain ⟨hr,rfl⟩ := (authenticate_iff a f b).mp ((mem_basisRows a f b).mp h)
  exact ⟨formIdeal_ne_bot ha f hr,formIdeal_absNorm ha f hr,reduced_norm_bound _ _ hr⟩

-- There is no independent trailing-coefficient scan, even at ties.
example : (enumerate 23).map (fun f => (f.A,f.B,f.C)) =
    [(1,1,6),(2,-1,3),(2,1,3)] := by
  have h : Nat.sqrt (23/3) = 2 := by symm; exact Nat.eq_sqrt.mpr (by decide)
  unfold enumerate candidates leading
  rw [h]
  decide
example : (enumerate 20).map (fun f => (f.A,f.B,f.C)) =
    [(1,0,5),(2,2,3)] := by
  have h : Nat.sqrt (20/3) = 2 := by symm; exact Nat.eq_sqrt.mpr (by decide)
  unfold enumerate candidates leading
  rw [h]
  decide
example : (enumerate 2).isEmpty = true := by decide

end PrimeFieldFactorization.ConductorReducedEnum
