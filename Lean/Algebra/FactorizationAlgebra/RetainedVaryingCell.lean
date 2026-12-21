module

public import FactorizationAlgebra.NestedMonicRuntime

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.ExactMonic.VaryingCell

variable {A R S : Type*} [CommRing R] {o : CoeffOps A}

/-- The monic top slot and high zeros are generated, but lower entries
are full words of the previous quotient, not embedded field scalars. -/
def monicWords (o : CoeffOps A) {e : ℕ} (a : Fin e → A) (i : ℕ) : A :=
  if i = e then o.one else cut o a i

noncomputable def modulus (m : CoeffModel (R := R) o) {e : ℕ} (a : Fin e → A) : R[X] :=
  X ^ e + readVector m a

theorem modulus_coeff (m : CoeffModel (R := R) o) {e : ℕ} (a : Fin e → A) (i : ℕ) :
    (modulus m a).coeff i = m.read (monicWords o a i) := by
  rw [modulus, coeff_add, coeff_X_pow, coeff_readVector, monicWords]
  by_cases hi : i = e
  · subst i
    simp [m.one_spec]
  · simp [hi, cut_read m]

theorem modulus_degree_lt (m : CoeffModel (R := R) o) {e : ℕ} (a : Fin e → A) :
    (readVector m a).degree < (e : WithBot ℕ) :=
  poly_degree_lt _ _

theorem modulus_monic (m : CoeffModel (R := R) o) {e : ℕ} (a : Fin e → A) :
    (modulus m a).Monic :=
  monic_X_pow_add (modulus_degree_lt m a)

theorem modulus_natDegree [Nontrivial R] (m : CoeffModel (R := R) o) {e : ℕ} (a : Fin e → A) :
    (modulus m a).natDegree = e := by
  rw [modulus, natDegree_add_eq_left_of_degree_lt]
  · exact natDegree_X_pow e
  · rw [degree_X_pow]
    exact modulus_degree_lt m a

/-- Literal variable-coefficient quotient operations, with no quotient
instances or degree search on the execution side. -/
def ops (o : CoeffOps A) {e : ℕ} (a : Fin e → A) : CoeffOps (Fin e → A) :=
  quotientOps o e (monicWords o a)

-- Isolate the proof-side width cast from all runtime operations.
noncomputable def fixedModel [Nontrivial R] (m : CoeffModel (R := R) o)
    (F : R[X]) (h : F.Monic) {e : ℕ} (he : 0 < e) (hw : F.natDegree = e)
    (f : ℕ → A) (hf : ∀ i, m.read (f i) = F.coeff i) :
    CoeffModel (R := AdjoinRoot F) (quotientOps o e f) := by
  subst e
  exact quotientModel m F h he f hf

theorem fixedModel_read [Nontrivial R] (m : CoeffModel (R := R) o)
    (F : R[X]) (h : F.Monic) {e : ℕ} (he : 0 < e) (hw : F.natDegree = e)
    (f : ℕ → A) (hf : ∀ i, m.read (f i) = F.coeff i) (x : Fin e → A) :
    (fixedModel m F h he hw f hf).read x = AdjoinRoot.mk F (readVector m x) := by
  subst e
  rfl

noncomputable def model [Nontrivial R] (m : CoeffModel (R := R) o)
    {e : ℕ} (he : 0 < e) (a : Fin e → A) :
    CoeffModel (R := AdjoinRoot (modulus m a)) (ops o a) :=
  fixedModel m (modulus m a) (modulus_monic m a) he (modulus_natDegree m a) _
    (fun i => (modulus_coeff m a i).symm)

theorem model_read [Nontrivial R] (m : CoeffModel (R := R) o)
    {e : ℕ} (he : 0 < e) (a x : Fin e → A) :
    (model m he a).read x = AdjoinRoot.mk (modulus m a) (readVector m x) :=
  fixedModel_read m _ _ _ _ _ _ x

/-- Restrict an already represented word to a smaller monic child:
only its eliminated high slots are reduced, in the same coefficient
ring. The parent modulus is not rebuilt or evaluated on a root list. -/
def projectWords (o : CoeffOps A) {e b : ℕ} (child : Fin b → A)
    (x : Fin e → A) : Fin b → A :=
  fun i => reduceBy o b (monicWords o child) (e-b) (cut o x) i

theorem projectWords_image [Nontrivial R] (m : CoeffModel (R := R) o)
    {e b : ℕ} (hbe : b ≤ e) (child : Fin b → A) (x : Fin e → A) :
    AdjoinRoot.mk (modulus m child) (readVector m (projectWords o child x)) =
      AdjoinRoot.mk (modulus m child) (readVector m x) := by
  have E : readVector m (projectWords o child x) =
      poly b (reduce b (modulus m child).coeff (e-b) (m.read ∘ cut o x)) := by
    ext i
    rw [coeff_readVector, coeff_poly]
    by_cases hi : i < b
    · simp only [hi, dite_true, ite_true, projectWords, reduceBy_read m]
      congr 2
      exact funext fun j => (modulus_coeff m child j).symm
    · simp [hi]
  rw [E]
  have h := reduce_image (modulus m child) (modulus_monic m child) (e-b) (m.read ∘ cut o x)
  rw [modulus_natDegree m child, Nat.add_sub_of_le hbe] at h
  exact h

/-- Quotient projection keeps the original second coordinate on a
certified child. It does not project the child root set to first or
second coordinates and call that projection a native factor. -/
noncomputable def childMap (P C : R[X]) (h : C ∣ P) : AdjoinRoot P →+* AdjoinRoot C :=
  AdjoinRoot.map (RingHom.id R) P C (by simpa only [Polynomial.map_id] using h)

theorem childMap_mk (P C : R[X]) (h : C ∣ P) (B : R[X]) :
    childMap P C h (AdjoinRoot.mk P B) = AdjoinRoot.mk C B := by
  rw [childMap,AdjoinRoot.map,AdjoinRoot.lift_mk,RingHom.comp_id]
  exact AdjoinRoot.aeval_eq B

theorem childMap_root (P C : R[X]) (h : C ∣ P) :
    childMap P C h (AdjoinRoot.root P) = AdjoinRoot.root C := by simp [childMap]

theorem projectWords_exact [Nontrivial R] (m : CoeffModel (R := R) o)
    {e b : ℕ} (he : 0 < e) (hb : 0 < b) (hbe : b ≤ e)
    (parent x : Fin e → A) (child : Fin b → A) (h : modulus m child ∣ modulus m parent) :
    (model m hb child).read (projectWords o child x) =
      childMap (modulus m parent) (modulus m child) h ((model m he parent).read x) := by
  rw [model_read,model_read,childMap_mk]
  exact projectWords_image m hbe child x

/-- A proper outer cut, or a uniform relative last cut if the coefficient
ring is itself a two-mark chart. Unlike a native first-mark split, this
keeps the previous chart fixed. -/
structure UniformCut (P C D : R[X]) : Prop where
  leftMonic : C.Monic
  rightMonic : D.Monic
  leftPos : 0 < C.natDegree
  rightPos : 0 < D.natDegree
  product : C*D = P

/-- In particular, uniformity really holds after evaluation at every
observed first mark (or every observed two-mark point in a last cut). -/
theorem UniformCut.specialize [CommRing S] [Nontrivial S]
    {P C D : R[X]} (h : UniformCut P C D) (f : R →+* S) :
    UniformCut (P.map f) (C.map f) (D.map f) := by
  exact ⟨h.leftMonic.map f,h.rightMonic.map f,
    (h.leftMonic.natDegree_map f).symm ▸ h.leftPos,
    (h.rightMonic.natDegree_map f).symm ▸ h.rightPos,
    by rw [← Polynomial.map_mul,h.product]⟩

end PrimeFieldFactorization.ExactMonic.VaryingCell
