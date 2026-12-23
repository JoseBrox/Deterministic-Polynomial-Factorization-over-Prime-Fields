module

public import FactorizationAlgebra.CyclotomicDegree
public import FactorizationAlgebra.RetainedPrimaryFirstWindow
public import FactorizationAlgebra.RetainedPrimaryReachedOwner

/-! One checked cyclotomic factor and two literal coefficient words suffice
for the first scheduled field and each adjacent field. No search is run,
and the order-`q` deck root is not used as the tower radicand. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.PrimaryPacket
noncomputable section

open CyclotomicPrimary

/-- The selected monic factor and the supplied coefficient word values.
The lift check is tied to the same original deck word and the actual
cardinality of its quotient. Irreducibility of the factor is verified
at ingress; no second field or rank certificate is supplied. -/
structure Packet (p q : ℕ) [Fact p.Prime] where
  modulus : (ZMod p)[X]
  monic : modulus.Monic
  irreducible : Irreducible modulus
  factor : modulus ∣ primeCyclotomic p q
  tame : (q : ZMod p) ≠ 0
  deckWord : (ZMod p)[X]
  omegaWord : (ZMod p)[X]
  deck_exact : AdjoinRoot.mk modulus deckWord = AdjoinRoot.root modulus
  lift_exact : AdjoinRoot.mk modulus omegaWord ^ (q ^ ((Nat.card (AdjoinRoot modulus) - 1).factorization q - 1)) =
    AdjoinRoot.mk modulus deckWord

variable {p n : ℕ} [Fact p.Prime] (A : Packet p (n+1))
local notation "Q" => (n+1)

abbrev Base := AdjoinRoot A.modulus

instance baseField : Field (Base A) :=
  letI : Fact (Irreducible A.modulus) := ⟨A.irreducible⟩
  inferInstanceAs (Field (AdjoinRoot A.modulus))

theorem base_card : Nat.card (Base A) = p ^ A.modulus.natDegree :=
  card_quotient p _ A.monic

instance baseFinite : Finite (Base A) :=
  Nat.finite_of_card_ne_zero ((base_card A).symm ▸ pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)

def zeta : Base A := AdjoinRoot.mk A.modulus A.deckWord

def omega : Base A := AdjoinRoot.mk A.modulus A.omegaWord

variable [Fact (Nat.Prime (n+1))]

theorem base_rank : Module.finrank (ZMod p) (Base A) = orderOf ((p : ℕ) : ZMod Q) := by
  let : Fact (Irreducible A.modulus) := ⟨A.irreducible⟩
  rw [show Module.finrank (ZMod p) (Base A) = A.modulus.natDegree from finrank_quotient_span_eq_natDegree]
  exact CyclotomicDegree.authenticated_degree_eq_order p Q Fact.out A.tame _ A.monic A.factor

theorem zeta_order : IsPrimitiveRoot (zeta A) Q := by
  let : Fact (Irreducible A.modulus) := ⟨A.irreducible⟩
  rw [zeta,A.deck_exact]
  exact root_primitive p Q Fact.out A.tame _ A.factor

theorem omega_order : IsPrimitiveRoot (omega A) (Q ^ (Nat.card (Base A) - 1).factorization Q) := by
  let s := (Nat.card (Base A) - 1).factorization Q
  have hs : 0 < s := PrimaryBinomialField.exponent_pos Fact.out (zeta_order A)
  have hl : omega A ^ (Q ^ (s-1)) = zeta A := A.lift_exact
  have h := PrimaryBinomialField.root_order (s := 1) (Fact.out : Nat.Prime Q)
    (by decide : 0 < (1:ℕ)) hl (by simpa only [pow_one] using zeta_order A)
  simpa only [show 1+(s-1)=s by omega] using h

/-- All windows use the original authenticated coefficient words. -/
def toTower (ho : Odd Q) (ell : ℕ) : PrimaryReachedOwner.Tower (Base A) p n ell :=
  ⟨Fact.out,ho,zeta A,zeta_order A,omega A,omega_order A⟩

theorem tower_rank (ho : Odd Q) (ell : ℕ) :
    Module.finrank (ZMod p) (PrimaryReachedOwner.Next (toTower A ho ell)) =
      LevelPairWindow.windowDegree p Q (ell+1) :=
  PrimaryBinomialField.window_finrank (base_rank A) (ell+1) (omega A)

/-- The factor polynomial and its original selected root enter unchanged
through the prime-field map. The packet supplies all coefficient data for
the existing first norm promise, without a second chart construction. -/
def firstInput {d : ℕ} (ho : Odd Q) (F : (ZMod p)[X]) (hm : F.Monic)
    (hs : F.Separable) (hsp : F.Splits) (hdeg : F.natDegree = Q*d) (hd : 0 < d)
    (t : ZMod p) (ht : F.IsRoot t) : PrimaryFirstWindow.Input p n d (Base A) where
  original := {
    source := F
    monic := hm
    separable := hs
    splits := hsp
    degree := hdeg
    degree_pos := hd
    odd := ho
    base_rank := base_rank A
    zeta := zeta A
    primitive := zeta_order A
    mark := algebraMap (ZMod p) (Base A) t
    root := by
      change (F.map (algebraMap (ZMod p) (Base A))).eval (algebraMap (ZMod p) (Base A) t) = 0
      rw [eval_map_apply,ht,map_zero] }
  omega := omega A
  omega_order := omega_order A

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPacket
