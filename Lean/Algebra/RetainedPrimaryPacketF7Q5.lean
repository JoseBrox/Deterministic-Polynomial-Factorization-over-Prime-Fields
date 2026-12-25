import FactorizationAlgebra.RetainedPrimaryPacket
import FactorizationAlgebra.CyclotomicReferenceInput

/-! Literal packet for the first native pair of equal-depth continuations.
The packet is checked without choosing a generator in an abstract field. -/

open scoped BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.PrimaryPacketF7Q5

noncomputable section

open PrimaryPacket CyclotomicReferenceInput
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime (4+1)) := ⟨by decide⟩
local notation "k" => ZMod 7

def tailWord : Vector k 4 := #v[1,1,1,1]
def liftWord : Vector k 4 := #v[1,0,4,6]

theorem exact_order : orderOf (7 : ZMod 5) = 4 := by
  apply (orderOf_eq_iff (by decide : 0 < (4:ℕ))).2
  refine ⟨by decide,?_⟩
  intro m hm hp
  have E : m=1 ∨ m=2 ∨ m=3 := by omega
  rcases E with rfl | rfl | rfl <;> decide

def modulus : k[X] := monicPoly tailWord

theorem modulus_degree : modulus.natDegree = 4 := monicPoly_degree _
theorem modulus_monic : modulus.Monic := monicPoly_monic _

private theorem factor_exact : modulus ∣ CyclotomicPrimary.primeCyclotomic 7 5 ∧
    Irreducible modulus := by
  exact chooseFactor_sound 7 5 4 (by decide) (by decide) exact_order.symm tailWord rfl

private def decoded (a : Vector k 4) : k[X] :=
  ExactMonic.poly 4 (NativeFrobenius.read a)

private def im (a : Vector k 4) : AdjoinRoot modulus := AdjoinRoot.mk modulus (decoded a)
private def mul4 := NativeFrobenius.mul (d := 4) (monicRead tailWord)
private def x4 := NativeFrobenius.reducedX 4 (monicRead tailWord)

private theorem read4_pack (a : ℕ → k) :
    ExactMonic.poly 4 (NativeFrobenius.read (NativeFrobenius.pack 4 a)) =
      ExactMonic.poly 4 a := by
  ext i
  simp only [ExactMonic.coeff_poly]
  by_cases h : i<4 <;> simp [h,NativeFrobenius.read_pack]

private theorem im_mul (a b : Vector k 4) : im (mul4 a b) = im a * im b := by
  have E : monicRead tailWord = modulus.coeff := funext (fun i => (monicPoly_coeff tailWord i).symm)
  simp only [im,decoded,mul4,E,NativeFrobenius.mul,NativeFrobenius.reducePacked_pack,read4_pack]
  change AdjoinRoot.mk modulus (ExactMonic.poly 4
    (ExactMonic.normalMul 4 modulus.coeff (NativeFrobenius.read a) (NativeFrobenius.read b))) = _
  simpa only [modulus_degree] using ExactMonic.normalMul_image modulus modulus_monic
    (NativeFrobenius.read a) (NativeFrobenius.read b)

private theorem im_x : im x4 = AdjoinRoot.root modulus := by
  have E : monicRead tailWord = modulus.coeff := funext (fun i => (monicPoly_coeff tailWord i).symm)
  simp only [im,decoded,x4,E,NativeFrobenius.reducedX,NativeFrobenius.reducePacked_pack,read4_pack]
  have H := ExactMonic.reduce_image modulus modulus_monic 2
    (NativeFrobenius.xCoeffs : ℕ → k)
  rw [modulus_degree] at H
  rw [H]
  congr 1
  ext i
  rw [ExactMonic.coeff_poly,coeff_X]
  by_cases h : i=1 <;> simp [h,NativeFrobenius.xCoeffs]

set_option maxHeartbeats 1200000 in
theorem lift_exact : AdjoinRoot.mk modulus (decoded liftWord) ^ 5 = AdjoinRoot.root modulus := by
  let a2 : Vector k 4 := #v[5,6,6,3]
  let a4 : Vector k 4 := #v[3,4,3,2]
  have E2 : mul4 liftWord liftWord = a2 := by decide
  have E4 : mul4 a2 a2 = a4 := by decide
  have E5a : mul4 a4 liftWord = #v[0,1,0,0] := by decide
  have E5b : x4 = #v[0,1,0,0] := by decide
  have E5 := E5a.trans E5b.symm
  have H2 : im liftWord ^ 2 = im a2 := by rw [pow_two,← im_mul,E2]
  have H4 : im liftWord ^ 4 = im a4 := calc
    _ = (im liftWord ^ 2)^2 := (pow_mul _ 2 2)
    _ = (im a2)^2 := congrArg (fun x => x ^ (2:ℕ)) H2
    _ = im a4 := by rw [pow_two,← im_mul,E4]
  change im liftWord ^ 5 = _
  rw [pow_succ,H4,← im_mul,E5,im_x]

theorem exponent_exact : (Nat.card (AdjoinRoot modulus)-1).factorization 5 = 2 := by
  rw [CyclotomicPrimary.card_quotient 7 modulus modulus_monic,modulus_degree,
    show 7^4-1 = 5^2*96 by decide,Nat.factorization_mul (by decide) (by decide),
    add_apply,Nat.factorization_pow_self (by decide : Nat.Prime 5),
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 96)]

/-- Supplied degree-four modulus and literal order-25 lift of the same
deck root. This is the field input, not a successful owner solve. -/
def packet : Packet 7 5 where
  modulus := modulus
  monic := modulus_monic
  irreducible := factor_exact.2
  factor := factor_exact.1
  tame := by decide
  deckWord := X
  omegaWord := decoded liftWord
  deck_exact := rfl
  lift_exact := by rw [exponent_exact]; exact lift_exact

theorem depth_schedule :
    PrimaryCoefficientHandoff.depth 7 5 2 = 0 ∧
    PrimaryCoefficientHandoff.depth 7 5 3 = 0 ∧
    PrimaryCoefficientHandoff.depth 7 5 4 = 0 := by
  unfold PrimaryCoefficientHandoff.depth
  rw [show ((7:ℕ) : ZMod 5) = (7 : ZMod 5) from rfl,exact_order]
  decide

def native : Fin 5 → k := ![0,1,2,3,4]

def source : k[X] := ∏ j, (X-C (native j))

def first : PrimaryFirstWindow.Input 7 4 1 (Base packet) := by
  refine firstInput packet (n := 4) (d := 1) (by decide) source
    (monic_prod_X_sub_C native Finset.univ)
    (separable_prod_X_sub_C_iff.mpr (by decide : ∀ i j : Fin 5, native i = native j → i=j))
    (Splits.prod (fun _ _ => Splits.X_sub_C _)) ?_ (by decide) 0 ?_
  · unfold source
    rw [natDegree_prod_of_monic Finset.univ _ (fun i _ => monic_X_sub_C (native i))]
    simp
  · change source.eval 0 = 0
    rw [source,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (0:Fin 5)) (by simp [native])

theorem first_actual_rank :
    Module.finrank k (PrimaryFirstWindow.Coefficient first) = 4 := by
  rw [PrimaryFirstWindow.field_rank first,LevelPairWindow.windowDegree]
  change ((orderOf (7:ZMod 5)) * 5^LevelPairWindow.depth 2 (orderOf (7:ZMod 5)) 4) = 4
  rw [exact_order]
  decide

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPacketF7Q5
