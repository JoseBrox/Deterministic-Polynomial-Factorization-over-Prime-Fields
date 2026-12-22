module

public import FactorizationAlgebra.RetainedSignedOuterDenominatorCursor

/-! Reduce only the true cached J*T product, then divide its actual
ordered q slots by the earlier S scalar. The un-divided I complement
is reused: the cursor decks it in place at product ingress. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterReducedMerge

variable {K : Type} [Field K] [DecidableEq K] {q u v m n s : ℕ} [NeZero q]
local notation "φ" => denseCertificatePolynomial

abbrev productWidth (u v s : ℕ) (w : Fin q → ℕ) := u+(v+s)+SignedOuterSeed.shiftBound w

/-- Left rows are deck(I); the unchanged right state is the cached
I prefix. The cursor's own multiplication decks the right operand. -/
def runProduct (f : DenseMaskRow K s) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (p : DensePivotRun.State K q v) (w : Fin q → ℕ) : DensePivotRun.Outcome K q (productWidth u v s w) :=
  DenseOrbitSlot.run f ζ (fun i => DenseOrbitStage.deckRows ζ (a i)) p w (SignedOuterSeed.shiftBound w)

structure Packet (K : Type) (q u v : ℕ) where
  product : DensePivotRun.State K q u
  credit : ℕ
  cell : Fin q → Fin q → DenseMaskRow K (max u v) × DenseMaskRow K (max u v)

def quotient (p : Packet K q u v) (i j : Fin q) : DenseMaskRow K (max u v) :=
  (p.cell i j).1

def rem (p : Packet K q u v) (i j : Fin q) : DenseMaskRow K (max u v) :=
  (p.cell i j).2

def padProduct (_ns : DenseMaskRow K v) (p : DensePivotRun.State K q u)
    (i j : Fin q) : DenseMaskRow K (max u v) :=
  SignedOuterDenominatorCursor.padRow (SignedOuterSeed.rows p i j) _

/-- Borrow the already-available two replies. Failure is no merge
basis; success emits the actual q reduced quotient columns, not
the q² raw generator bank. The divider takes NS, not NI/NS. -/
def consume (f : DenseMaskRow K s) (ζ : K) (a : Fin q → DensePivotCancel.Rows K q u)
    (w : Fin q → ℕ) (ci : DenseOrbitPrefix.Result K q v)
    (cs : SignedOuterCursor.Outcome K q m n s) : Option (Packet K q (productWidth u v s w) (m+(n+s))) :=
  match ci,cs with
  | .done p _,.done _ _ _ _ ns =>
    match runProduct f ζ a p w with
    | .done r c => some ⟨r,c,
        signedOuterDenseDivCells (SignedOuterDenominatorCursor.padRow ns _) (padProduct ns r)⟩
    | .guard _ _ | .fuel _ => none
  | _,_ => none

omit [NeZero q] in
/-- Division by the same nonzero polynomial in every row preserves
the shifted pivot including its original row tie-breaking index. -/
theorem pivot_of_common_factor (w : Fin q → ℕ) (a b : ShiftColumn K q)
    (g : K[X]) (hg : g ≠ 0) (h : ∀ j, g * b j = a j) (i : Fin q)
    (hi : ShiftPivot w a i) : ShiftPivot w b i := by
  have hbi : b i ≠ 0 := by
    intro hz
    exact hi.1 (by rw [← h i,hz,mul_zero])
  refine ⟨hbi,le_antisymm (shiftedRowKey_le w b i) (Finset.sup_le ?_)⟩
  intro j _
  by_cases hj : b j = 0
  · simp [shiftedRowKey,hj]
  have haj : a j ≠ 0 := by rw [← h j]; exact mul_ne_zero hg hj
  have H := (shiftedRowKey_le w a j).trans_eq hi.2.symm
  simp only [shiftedRowKey,haj,hi.1,ite_false] at H
  rw [← h j,← h i,natDegree_mul hg hj,natDegree_mul hg hbi] at H
  simp only [shiftedRowKey,hj,hbi,ite_false]
  simp only [Nat.mul_add] at H ⊢
  omega

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)

local notation "A" => K[X]
local notation "L" => CoverFunctionField F q
local notation "B" => CoverAffineIntegral F q
local notation "V" => SplitCoverDivisor F q
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "S" => fun (I : Ideal B) => I ⊔ retainedDeckIdeal D I
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "pspan" => fun g : A => (Ideal.span {algebraMap A B g} : Ideal B)
local notation "value" => signedOuterDenseColumn (β)

omit [FiniteDimensional (RatFunc K) L] in
/-- Generic single-stage certificate, phrased in terms of actual
left and parked-right spans and the exact slot cursor outcome. -/
theorem slotStage_of_span (f : DenseMaskRow K s) (hf : φ f = F)
    (a : Fin q → DensePivotCancel.Rows K q u) (p : DensePivotRun.State K q v)
    (w : Fin q → ℕ) (bound : ℕ) (hw : ∀ i, w i ≤ bound)
    (J T : Ideal B) (hn : J * retainedDeckIdeal D T ≠ ⊥)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      J.restrictScalars A)
    (hp : DenseOrbitPrefix.bankSpan D hs hq p = T.restrictScalars A) :
    ∃ r c, DenseOrbitSlot.run f D.zeta a p w bound = .done r c ∧
      (DensePivotRun.reveal r).cols none = 0 ∧
      (∀ j, ShiftPivot w (DensePivotIdeal.bankColumn r j) j) ∧
      ∃ b : Module.Basis (Fin q) A ↥(affineIdealModule (J * retainedDeckIdeal D T)),
        ∀ j, (b j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn r j) := by
  have HD := signedOuter_deckColumns_span D T
    (fun j => (β).equivFun.symm (DensePivotIdeal.bankColumn p j)) hp
  obtain ⟨r,c,hr,hcarry,hslot,b,hb⟩ :=
    DensePivotIdeal.product_bank_basis D.zeta (splitInfinity_primitive D) hq hs.squarefree
      J (retainedDeckIdeal D T) hn _ _ ha HD _ w (DenseOrbitStage.word_value D hs hq f hf a p bound)
      (by
        intro col hc
        obtain ⟨i,j,rfl⟩ := (DensePivotIdeal.mem_columnsProduct _ _).mp hc
        exact DenseOrbitStage.words_key f D.zeta a p w bound hw i j)
  exact ⟨r,c,(DenseOrbitSlot.run_exact f D.zeta a p w bound).trans
    ((DenseOrbitCursor.run_exact (NeZero.pos q) f D.zeta a p w bound).trans hr),hcarry,hslot,b,hb⟩

/-- The issued reduction has q actual columns of JT in their
physical pivot slots, from the unchanged I cache and raw I rows. -/
theorem runProduct_exact (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (p : DensePivotRun.State K q v)
    (hp : DenseOrbitPrefix.bankSpan D hs hq p = (carriedNormPrefixIdeal D I (q-1)).restrictScalars A)
    (w : Fin q → ℕ) (f : DenseMaskRow K s) (hf : φ f = F) :
    ∃ r c, runProduct f D.zeta a p w = .done r c ∧
      (DensePivotRun.reveal r).cols none = 0 ∧
      (∀ j, ShiftPivot w (DensePivotIdeal.bankColumn r j) j) ∧
      ∃ b : Module.Basis (Fin q) A ↥(affineIdealModule
        (retainedDeckIdeal D I * retainedDeckIdeal D (carriedNormPrefixIdeal D I (q-1)))),
        ∀ j, (b j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn r j) := by
  let T := carriedNormPrefixIdeal D I (q-1)
  have hn : retainedDeckIdeal D I * retainedDeckIdeal D T ≠ ⊥ := by
    have H₁ : retainedDeckIdeal D I = effectiveAffineIdeal (roundedOrbitExponents (deck W)) := by
      rw [hI,roundedOrbitExp_deck D]
    have H₂ : retainedDeckIdeal D T =
        effectiveAffineIdeal (roundedOrbitExponents (deck (postNormPrefix D W (q-1)))) := by
      rw [show T = carriedNormPrefixIdeal D I (q-1) from rfl,carriedNormPrefixIdeal_exact D I W hI hW,
        roundedOrbitExp_deck D]
    rw [H₁,H₂,← effectiveAffineIdeal_add_exponents]
    exact effectiveAffineIdeal_ne_bot _
  have H := signedOuter_deckColumns_span D I
    (fun j => (β).equivFun.symm (DensePivotCancel.reveal (a j))) ha
  simp_rw [← DenseOrbitStage.deck_value D hs hq] at H
  exact slotStage_of_span D hs hq f hf _ p w (SignedOuterSeed.shiftBound w)
    (SignedOuterSeed.le_shiftBound w) (retainedDeckIdeal D I) T hn H hp

omit [DecidableEq K] [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem base_injective : Function.Injective (algebraMap A B) := by
  intro x y he
  have H := congrArg (algebraMap B L) he
  simp only [← IsScalarTower.algebraMap_apply A B L] at H
  rw [IsScalarTower.algebraMap_apply A (RatFunc K) L] at H
  exact (RatFunc.algebraMap_injective K) ((algebraMap (RatFunc K) L).injective H)

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem padProduct_value (ns : DenseMaskRow K v) (r : DensePivotRun.State K q u) (i : Fin q) :
    value (padProduct ns r) i = (β).equivFun.symm (DensePivotIdeal.bankColumn r i) := by
  unfold signedOuterDenseColumn
  rw [← SignedOuterSeed.rows_read r]
  apply congrArg (β).equivFun.symm
  funext j
  exact SignedOuterDenominatorCursor.padRow_exact (SignedOuterSeed.rows r i j) (Nat.le_max_left u v)

/-- Exact same-input cache and S replies, exact q-product reduction,
zero remainders and a prepared basis of the original W−deck(W).
The transported shifted pivots are in the same row slots. -/
theorem consume_exact (prime : q.Prime) (hsp : F.Splits) (I : Ideal B) (W : V)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (a : Fin q → DensePivotCancel.Rows K q u)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A)
    (w : Fin q → ℕ) (f : DenseMaskRow K s) (hf : φ f = F)
    (ci : DenseOrbitPrefix.Result K q (SignedOuterDenominatorCursor.cachedWidth u s w))
    (hi : SignedOuterDenominatorCursor.cache f D.zeta a w = ci)
    (cs : SignedOuterCursor.Outcome K q (SignedOuterCursor.seedWidth u w)
      (SignedOuterCursor.prefinalWidth u s w) s)
    (hh : SignedOuterCursor.run f D.zeta a w = cs) :
    ∃ p iCredit t seedCredit r sCredit out,
      ci = .done p iCredit ∧ cs = .done t seedCredit r sCredit (SignedOuterSeed.word f D.zeta t r) ∧
      runProduct f D.zeta a p w = .done out.product out.credit ∧
      consume f D.zeta a w ci cs = some out ∧
      (∀ i j, rem out i j = (fun _ => 0)) ∧
      (∀ i, algebraMap A B (φ (SignedOuterSeed.word f D.zeta t r)) *
        value (quotient out) i = (β).equivFun.symm (DensePivotIdeal.bankColumn out.product i)) ∧
      (∀ i, ShiftPivot w (DensePivotCancel.reveal (quotient out i)) i) ∧
      ∃ b : PreparedMergeBasis (W-deck W), ∀ i, (b i).val = value (quotient out) i := by
  obtain ⟨p,iCredit,hc,hspan⟩ := SignedOuterDenominatorCursor.cache_exact D hs hq prime.two_le I W hI hW a ha w f hf
  obtain ⟨t,seedCredit,r,sCredit,_,_,_,hr,hmS,hS⟩ :=
    SignedOuterCursor.run_exact D hs hq prime.two_le hsp I W hI hW a ha w f hf
  obtain ⟨z,zCredit,hz,_,hpiv,b,hb⟩ := runProduct_exact D hs hq I W hI hW a ha p hspan w f hf
  let ns := SignedOuterSeed.word f D.zeta t r
  let G := padProduct ns z
  let nI := productWidth u (SignedOuterDenominatorCursor.cachedWidth u s w) s w
  let nS := SignedOuterCursor.seedWidth u w + (SignedOuterCursor.prefinalWidth u s w+s)
  let y := SignedOuterDenominatorCursor.padRow ns (max nI nS)
  let out := (⟨z,zCredit,signedOuterDenseDivCells y G⟩ : Packet K q _ _)
  have hns : φ y = φ ns := SignedOuterDenominatorCursor.padRow_exact ns (Nat.le_max_right _ _)
  have hG := DenseOrbitStage.span_basis_values _ b
  simp_rw [hb,← padProduct_value D hs hq ns z] at hG
  have hli : LinearIndependent A (value G) := by
    have H := b.linearIndependent.map' (affineIdealModule _).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
    have E (i : Fin q) : (b i).val = value G i := (hb i).trans (padProduct_value D hs hq ns z i).symm
    change LinearIndependent A (fun i => (b i).val) at H
    simpa only [E] using H
  have hy : (φ y).Monic := hns ▸ hmS
  have hyS : carriedNormPrefixIdeal D (S I) q = pspan (φ y) := by rw [hns]; exact hS
  obtain ⟨B',hb'⟩ := signedOuterDenseMergeBasis_exact D hs hq prime hsp I W hI hW y hy hyS G hG hli
  have hGE := hG
  rw [signedOuter_cachedProduct_eq D hs hq prime hsp I W hI hW _ hy hyS] at hGE
  obtain ⟨hre,hback,_⟩ := signedOuterDenseDivide_span (β) y hy base_injective G _ hGE
  have hci := hi.symm.trans hc
  have hcs := hh.symm.trans hr
  refine ⟨p,iCredit,t,seedCredit,r,sCredit,out,hci,hcs,hz,
    by simp only [consume,hci,hcs,hz]; rfl,hre,?_,?_,B',hb'⟩
  · intro i
    have H := hback i
    rw [hns,padProduct_value D hs hq ns z i] at H
    exact H
  · intro i
    have HE := hback i
    rw [← Algebra.smul_def] at HE
    have E := congrArg (β).equivFun HE
    simp only [map_smul,signedOuterDenseColumn,LinearEquiv.apply_symm_apply] at E
    apply pivot_of_common_factor w (DensePivotIdeal.bankColumn z i)
      (DensePivotCancel.reveal (quotient out i)) (φ y) hy.ne_zero _ i (hpiv i)
    intro j
    have hj := congrFun E j
    change φ y * (φ (quotient out i j)) = φ (G i j) at hj
    have Hpad : φ (G i j) = φ (SignedOuterSeed.rows z i j) :=
      SignedOuterDenominatorCursor.padRow_exact _ (Nat.le_max_left _ _)
    exact hj.trans (Hpad.trans (congrFun (SignedOuterSeed.rows_read z i) j))

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterReducedMerge
