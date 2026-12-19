module

public import FactorizationAlgebra.MarkedReplyAdapter
public import FactorizationAlgebra.ModularPower

@[expose] public section

namespace PrimeFieldFactorization
open Polynomial
open scoped BigOperators

/-- Row zero holds in the actual ramification quotient, without a splitting,
separability, or mark-enumeration hypothesis. -/
theorem cyclic_reply_rowZero_quotient {K : Type*} [Field K]
    (P F : K[X]) (q : ℕ) (hq : q ≠ 0) (a : Fin q → (MarkAlgebra P)[X]) :
    ramificationMarkMap P F q hq (AdjoinRoot.mk _ (cyclicReplyPolynomial a)) =
      AdjoinRoot.mk _ (a ⟨0, Nat.pos_of_ne_zero hq⟩) := by
  let c := Polynomial.eval₂RingHom (AdjoinRoot.of (F.map (AdjoinRoot.of P)))
      (AdjoinRoot.root (F.map (AdjoinRoot.of P)))
  let e := Polynomial.eval₂RingHom c (0 : RamificationMarkAlgebra P F)
  let zeroRow : Fin q := ⟨0, Nat.pos_of_ne_zero hq⟩
  rw [ramificationMarkMap, AdjoinRoot.lift_mk]
  change e (cyclicReplyPolynomial a) = _
  rw [cyclicReplyPolynomial, map_sum, Finset.sum_eq_single zeroRow]
  · simp only [zeroRow, pow_zero, mul_one, e, coe_eval₂RingHom, eval₂_C]
    change (a zeroRow).eval₂ _ _ = _
    rw [← show (AdjoinRoot.mk (F.map (AdjoinRoot.of P))) (a zeroRow) =
      (a zeroRow).eval₂ _ _ by
        unfold AdjoinRoot.of AdjoinRoot.root
        rw [← hom_eval₂, eval₂_C_X]]
  · intro j _ hj
    have hn : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [e, coe_eval₂RingHom, zero_pow hn]
  · simp

/-- Only the operations used by the guard are data. The quotient carrier,
interpretation and correctness proofs are not computed by the guard. -/
structure ReplyOps (A : Type*) where
  one : A
  mul : A → A → A
  eqOne : A → Bool

structure ReplyModel {A S : Type*} [Monoid S] (ops : ReplyOps A) where
  read : A → S
  read_one : read ops.one = 1
  read_mul : ∀ a b, read (ops.mul a b) = read a * read b
  eqOne_spec : ∀ a, ops.eqOne a = true ↔ read a = 1

def markedCongruencesBool {A B : Type*}
    (a : ReplyOps A) (b : ReplyOps B)
    (lift : A → B) (κ q : ℕ) (n d : B) (γ : A) : Bool :=
  let di := binaryPowerWith b.one d b.mul (κ - 2)
  let gi := binaryPowerWith a.one γ a.mul (κ - 2)
  b.eqOne (b.mul d di) && a.eqOne (a.mul γ gi) &&
    b.eqOne (binaryPowerWith b.one (b.mul (b.mul n di) (lift gi)) b.mul q)

theorem markedCongruencesBool_spec {A B S T : Type*} [Monoid S] [Monoid T]
    {oa : ReplyOps A} {ob : ReplyOps B} (a : ReplyModel (S := S) oa) (b : ReplyModel (S := T) ob)
    (lift : A → B) (ι : S → T) (hlift : ∀ x, b.read (lift x) = ι (a.read x))
    (κ q : ℕ) (n d : B) (γ : A) :
    markedCongruencesBool oa ob lift κ q n d γ = true ↔
      b.read d * b.read d ^ (κ-2) = 1 ∧
      a.read γ * a.read γ ^ (κ-2) = 1 ∧
      (b.read n * b.read d ^ (κ-2) * ι (a.read γ ^ (κ-2))) ^ q = 1 := by
  simp only [markedCongruencesBool, Bool.and_eq_true, a.eqOne_spec, b.eqOne_spec,
    binaryPowerWith_image _ _ _ a.read a.read_one a.read_mul,
    binaryPowerWith_image _ _ _ b.read b.read_one b.read_mul, a.read_mul, b.read_mul, hlift,
    and_assoc]

/-- Link the executable guard to the actual adapter, on its existing raw shape.
Only row zero and the scalar are encoded; representation obligations are explicit. -/
theorem markedCongruencesBool_adapter {K A B : Type*} [Field K] [Fintype K]
    (P F : K[X]) (q : ℕ) (hq : q ≠ 0) (raw : CyclicPolynomialReply P q)
    {oa : ReplyOps A} {ob : ReplyOps B}
    (a : ReplyModel (S := MarkAlgebra P) oa) (b : ReplyModel (S := RamificationMarkAlgebra P F) ob)
    (lift : A → B) (hlift : ∀ x, b.read (lift x) = AdjoinRoot.of _ (a.read x))
    (γ : A) (n d : B)
    (hg : a.read γ = raw.gamma)
    (hn : b.read n = AdjoinRoot.mk _ (raw.numerator ⟨0, Nat.pos_of_ne_zero hq⟩))
    (hd : b.read d = AdjoinRoot.mk _ (raw.denominator ⟨0, Nat.pos_of_ne_zero hq⟩)) :
    markedCongruencesBool oa ob lift (Fintype.card K) q n d γ = true ↔
      MarkedReplyValid P F q hq (adaptCyclicPolynomialReply P F q hq raw) := by
  rw [markedCongruencesBool_spec a b lift (AdjoinRoot.of _) hlift]
  simp only [hg, hn, hd, MarkedReplyValid, markedReplyPhase, adaptCyclicPolynomialReply,
    cyclic_reply_rowZero_quotient]

def scalarReplyOps (L : Type*) [Monoid L] [DecidableEq L] : ReplyOps L where
  one := 1
  mul := (· * ·)
  eqOne := fun x => decide (x = 1)

/-- For linear moduli the constant embedding is the full normal form. -/
def scalarReplyModel {L S : Type*} [Monoid L] [DecidableEq L] [Monoid S]
    (e : L →* S) (h : Function.Injective e) : ReplyModel (S := S) (scalarReplyOps L) where
  read := e
  read_one := map_one e
  read_mul := map_mul e
  eqOne_spec x := by change decide (x = 1) = true ↔ e x = 1
                     rw [decide_eq_true_eq, ← map_one e, h.eq_iff]

section TwoFixture

private abbrev K₂ := ZMod 2
private noncomputable abbrev P₂ : K₂[X] := X

private theorem linearOf_injective {R : Type*} [CommRing R] :
    Function.Injective (AdjoinRoot.of (X : R[X])) := by
  let e : AdjoinRoot (X : R[X]) →+* R :=
    AdjoinRoot.lift (RingHom.id R) 0 (by simp)
  have he (x : R) : e (AdjoinRoot.of (X : R[X]) x) = x := by simp [e]
  exact Function.LeftInverse.injective he

private theorem Xmap₂ : P₂.map (AdjoinRoot.of P₂) = X := map_X _

private theorem secondOf_injective :
    Function.Injective (AdjoinRoot.of (P₂.map (AdjoinRoot.of P₂))) := by
  rw [Xmap₂]
  exact linearOf_injective

private noncomputable def A₂ : ReplyModel (S := MarkAlgebra P₂) (scalarReplyOps K₂) :=
  scalarReplyModel (AdjoinRoot.of P₂).toMonoidHom linearOf_injective

private noncomputable def B₂ : ReplyModel (S := RamificationMarkAlgebra P₂ P₂) (scalarReplyOps K₂) :=
  scalarReplyModel
    ((AdjoinRoot.of (P₂.map (AdjoinRoot.of P₂))).comp (AdjoinRoot.of P₂)).toMonoidHom
    (secondOf_injective.comp linearOf_injective)

private noncomputable def raw₂ (bad : Bool) : CyclicPolynomialReply P₂ 1 where
  numerator := fun _ => 1
  denominator := fun _ => if bad then X else 1
  gamma := 1

private theorem fixture₂ (bad : Bool) :
    markedCongruencesBool (scalarReplyOps K₂) (scalarReplyOps K₂) id 2 1 1 (if bad then 0 else 1) 1 = true ↔
      MarkedReplyValid P₂ P₂ 1 (by decide)
        (adaptCyclicPolynomialReply P₂ P₂ 1 (by decide) (raw₂ bad)) := by
  have hc : Fintype.card K₂ = 2 := ZMod.card 2
  suffices hh : markedCongruencesBool (scalarReplyOps K₂) (scalarReplyOps K₂) id
      (Fintype.card K₂) 1 1 (if bad then 0 else 1) 1 = true ↔ _ by
    simpa only [hc] using hh
  apply markedCongruencesBool_adapter P₂ P₂ 1 (by decide) _
    A₂ B₂ id (fun _ => rfl)
  · simp [A₂, scalarReplyModel, raw₂]
  · simp [B₂, scalarReplyModel, raw₂]
  · cases bad
    · simp [B₂, scalarReplyModel, raw₂]
    · have hzero : (AdjoinRoot.mk (P₂.map (AdjoinRoot.of P₂))) X = 0 := by
        exact (congrArg (AdjoinRoot.mk (P₂.map (AdjoinRoot.of P₂))) Xmap₂).symm.trans
          AdjoinRoot.mk_self
      simpa only [raw₂, Bool.true_eq, ite_true, ← hzero] using
        (show B₂.read 0 = 0 from
          map_zero ((AdjoinRoot.of (P₂.map (AdjoinRoot.of P₂))).comp (AdjoinRoot.of P₂)))


example : markedCongruencesBool (scalarReplyOps K₂) (scalarReplyOps K₂) id 2 1 1 1 1 = true := by decide
example : markedCongruencesBool (scalarReplyOps K₂) (scalarReplyOps K₂) id 2 1 1 0 1 = false := by decide

example : MarkedReplyValid P₂ P₂ 1 (by decide)
    (adaptCyclicPolynomialReply P₂ P₂ 1 (by decide) (raw₂ false)) :=
  (fixture₂ false).mp (by decide)

example : ¬ MarkedReplyValid P₂ P₂ 1 (by decide)
    (adaptCyclicPolynomialReply P₂ P₂ 1 (by decide) (raw₂ true)) :=
  fun h => (by decide : markedCongruencesBool (scalarReplyOps K₂) (scalarReplyOps K₂) id 2 1 1 0 1 ≠ true)
    ((fixture₂ true).mpr h)

end TwoFixture

end PrimeFieldFactorization
