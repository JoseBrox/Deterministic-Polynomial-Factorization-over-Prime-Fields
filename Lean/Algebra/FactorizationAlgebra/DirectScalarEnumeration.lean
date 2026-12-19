module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.List.Nodup
public import FactorizationAlgebra.GcdRecovery

@[expose] public section

namespace PrimeFieldFactorization

/-- The direct enumeration for the retained driver's small-field branch.
It maps the natural indices 0,...,p-1 to their residues. -/
def fullScalarCandidates (p : ℕ) : List (ZMod p) :=
  (List.range p).map (fun n : ℕ => (n : ZMod p))

theorem fullScalarCandidates_length (p : ℕ) :
    (fullScalarCandidates p).length = p := by
  simp [fullScalarCandidates]

theorem fullScalarCandidates_mem {p : ℕ} [NeZero p] (c : ZMod p) :
    c ∈ fullScalarCandidates p := by
  exact List.mem_map.mpr ⟨c.val, List.mem_range.mpr (ZMod.val_lt c), ZMod.natCast_zmod_val c⟩

theorem fullScalarCandidates_nodup (p : ℕ) : (fullScalarCandidates p).Nodup := by
  unfold fullScalarCandidates
  apply List.Nodup.map_on _ List.nodup_range
  intro i hi j hj hij
  have he := (ZMod.natCast_eq_natCast_iff' i j p).mp hij
  simpa only [Nat.mod_eq_of_lt (List.mem_range.mp hi),
    Nat.mod_eq_of_lt (List.mem_range.mp hj)] using he

/-- For each supplied coefficient slot, schedule exactly p candidate values.
This counts pairs in the supplied schedule, not gcds during later refinement. -/
def directScalarSchedule {ι : Type u} (p : ℕ) (slots : List ι) : List (ι × ZMod p) :=
  slots.flatMap (fun j => (fullScalarCandidates p).map (fun c => (j,c)))

theorem directScalarSchedule_length {ι : Type u} (p : ℕ) (slots : List ι) :
    (directScalarSchedule p slots).length = slots.length * p := by
  induction slots with
  | nil => simp [directScalarSchedule]
  | cons j slots ih =>
    change ((fullScalarCandidates p).map (fun c => (j,c)) ++
      directScalarSchedule p slots).length = (slots.length + 1) * p
    rw [List.length_append, List.length_map, fullScalarCandidates_length, ih, Nat.succ_mul, Nat.add_comm]

theorem directScalarSchedule_mem {ι : Type u} {p : ℕ} [NeZero p]
    {slots : List ι} {j : ι} (hj : j ∈ slots) (c : ZMod p) :
    (j,c) ∈ directScalarSchedule p slots :=
  List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨c,fullScalarCandidates_mem c,rfl⟩⟩

/-- The user's branch condition gives a candidate count, not a bit-work bound. -/
theorem directScalarSchedule_length_le {ι : Type u} {p b : ℕ} (h : p ≤ b) (slots : List ι) :
    (directScalarSchedule p slots).length ≤ slots.length * b := by
  rw [directScalarSchedule_length]
  exact Nat.mul_le_mul_left slots.length h

/-- P09's input-list contract is met without knowing any scalar labels in advance. -/
theorem directScalarSchedule_chooses {ι : Type*} {p : ℕ} [Fact p.Prime]
    (slots : List ι) (g : ι → Polynomial (ZMod p)) (c : ι → ZMod p) :
    DeterministicPolynomialFactorization.Chooses
      (slots.map (fun j => (g j, fullScalarCandidates p)))
      (slots.map (fun j => (g j, c j))) :=
  DeterministicPolynomialFactorization.chooses_maps slots g
    (fun _ => fullScalarCandidates p) c (fun j _ => fullScalarCandidates_mem (c j))

/-- P09 fiber recovery with the direct pool. The factor and evaluation
hypotheses are used only by the correctness proof, not by the candidate list. -/
theorem recover_equal_degree_factor_from_full_enumeration {ι : Type*}
    {p : ℕ} [Fact p.Prime] (s : Finset ι) (q : ι → Polynomial (ZMod p))
    (f : Polynomial (ZMod p)) (g : ℕ → Polynomial (ZMod p))
    (hf : f.Monic) (hq : ∀ i ∈ s, Irreducible (q i))
    (hmonic : ∀ i ∈ s, (q i).Monic)
    (hdegree : ∀ i ∈ s, f.natDegree = (q i).natDegree)
    (hdistinct : ∀ i ∈ s, f ≠ q i)
    (hfvalue : ∀ j < f.natDegree, f ∣ g j - Polynomial.C (f.coeff j))
    (hqvalue : ∀ i ∈ s, ∀ j < f.natDegree, q i ∣ g j - Polynomial.C ((q i).coeff j)) :
    f ∈ DeterministicPolynomialFactorization.refineAll (f * ∏ i ∈ s, q i)
      ((List.range f.natDegree).map (fun j => (g j, fullScalarCandidates p))) :=
  DeterministicPolynomialFactorization.recover_equal_degree_factor_from_pools
    s q f g (fun _ => fullScalarCandidates p) hf hq hmonic hdegree hdistinct hfvalue hqvalue
    (fun j _ => fullScalarCandidates_mem (f.coeff j))

example : (fullScalarCandidates 5).map ZMod.val = [0,1,2,3,4] := by decide
example : (directScalarSchedule 3 [5,7]).length = 6 := by decide

end PrimeFieldFactorization
