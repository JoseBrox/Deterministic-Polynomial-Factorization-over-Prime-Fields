module

public import FactorizationAlgebra.MarkedExecutableSeam
public import FactorizationAlgebra.ExactMonic

@[expose] public section

namespace PrimeFieldFactorization.ExactMonic

open Polynomial

def replyOps {R : Type*} [CommRing R] [DecidableEq R]
    (d : ℕ) (f : ℕ → R) : ReplyOps (ℕ → R) where
  one := oneCoeffs
  mul := normalMul d f
  eqOne := fun a => eqVec d a oneCoeffs

noncomputable def replyModel {R : Type*} [CommRing R] [Nontrivial R] [DecidableEq R]
    (F : R[X]) (h : F.Monic) (hd : 0 < F.natDegree)
    (d : ℕ) (f : ℕ → R) (hd' : d = F.natDegree) (hf : ∀ i, f i = F.coeff i) :
    ReplyModel (S := AdjoinRoot F) (replyOps d f) := by
  subst d
  rw [funext hf]
  exact {
    read := fun a => AdjoinRoot.mk F (poly F.natDegree a)
    read_one := by simp [replyOps, onePoly F.natDegree hd]
    read_mul := normalMul_image F h
    eqOne_spec := fun a => by
      change eqVec F.natDegree a oneCoeffs = true ↔ AdjoinRoot.mk F (poly F.natDegree a) = 1
      rw [eqVec_true, ← eq_image_iff F h, onePoly F.natDegree hd, map_one] }

private def binMod (i : ℕ) : ZMod 2 := if i = 0 ∨ i = 2 then 1 else 0
private def binX (i : ℕ) : ZMod 2 := if i = 1 then 1 else 0

private def binOps : ReplyOps (ℕ → ZMod 2) := replyOps 2 binMod


example : binOps.eqOne (binOps.mul binX binX) = true := by decide
example : binOps.eqOne binX = false := by decide

end PrimeFieldFactorization.ExactMonic
