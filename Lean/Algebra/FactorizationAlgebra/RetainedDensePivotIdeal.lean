module

public import FactorizationAlgebra.RetainedDensePivotRun
public import FactorizationAlgebra.RetainedShiftedColumnBasis
public import FactorizationAlgebra.AffinePrimeProductStage

/-! The terminal dense bank of an authenticated affine product is an
actual ordered ideal basis. No basis proposal or reordering is used. -/

@[expose] public section

open scoped Polynomial BigOperators Pointwise
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DensePivotIdeal

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q n : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F q
local notation "β" => affineMonomialBasis (F := F) ζ hz hq hF

/-- Literal coefficient readout of physical pivot slot j. -/
def bankColumn (t : DensePivotRun.State K q n) (j : Fin q) : StreamingPivotBank.Column K q :=
  StreamingPivotBank.output (DensePivotRun.reveal t) j

/-- The nonzero slots of a reduced bank spanning a nonzero affine
ideal already make a basis. Full ideal rank then fills every slot. -/
theorem ordered_basis (G : Fin q → StreamingPivotBank.Column K q) (w : Fin q → ℕ)
    (J : Ideal B) (hJ : J ≠ ⊥) (hd : ShiftDistinct w G)
    (hs : Submodule.span A (Set.range fun i => (β).equivFun.symm (G i)) = J.restrictScalars A) :
    (∀ i, G i ≠ 0) ∧ ∃ b : Module.Basis (Fin q) A ↥(affineIdealModule J),
      ∀ i, (b i).val = (β).equivFun.symm (G i) := by
  classical
  let S := {i // G i ≠ 0}
  let g (i : S) := (β).equivFun.symm (G i.val)
  have hLI : LinearIndependent A g :=
    (shiftedDistinct_linearIndependent w G hd).map' (β).equivFun.symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr (β).equivFun.symm.injective)
  have hspan : Submodule.span A (Set.range g) = J.restrictScalars A := by
    calc
      Submodule.span A (Set.range g) =
          Submodule.map (β).equivFun.symm.toLinearMap
            (Submodule.span A (Set.range (fun i : S => G i.val))) := by
              rw [Submodule.map_span,← Set.range_comp]
              rfl
      _ = Submodule.map (β).equivFun.symm.toLinearMap (Submodule.span A (Set.range G)) := by
        rw [shiftedNonzero_span G]
      _ = J.restrictScalars A := by
        rw [Submodule.map_span,← Set.range_comp]
        exact hs
  let E := LinearEquiv.ofEq _ _ hspan
  let b := (Module.Basis.span hLI).map E
  have hb (i : S) : (b i).val = g i := by
    change (E ((Module.Basis.span hLI) i) : B) = g i
    dsimp only [E]
    rw [LinearEquiv.coe_ofEq_apply,Module.Basis.coe_span_apply]
  have hcard : Fintype.card S = Fintype.card (Fin q) := by
    rw [← Module.finrank_eq_card_basis b, Fintype.card_fin]
    exact affineIdeal_finrank ζ hz hq hF J hJ
  let j : S → Fin q := Subtype.val
  have hj : Function.Bijective j :=
    (Fintype.bijective_iff_injective_and_card j).mpr ⟨Subtype.val_injective,hcard⟩
  let u := Equiv.ofBijective j hj
  have hu (i : Fin q) : G i ≠ 0 := by
    obtain ⟨k,hk⟩ := hj.surjective i
    change k.val = i at hk
    rw [← hk]
    exact k.property
  refine ⟨hu,b.reindex u,?_⟩
  intro i
  rw [Module.Basis.reindex_apply,hb]
  have hi : (u.symm i).val = i := u.apply_symm_apply i
  rw [show g (u.symm i) = (β).equivFun.symm (G (u.symm i).val) from rfl,hi]

/-- Row-major (first ideal, then its chosen counterpart) ordered
fixed-width packet list. It does not insert zero padding products. -/
def productWords (p : Fin q → Fin q → DensePivotRun.Words K q n) :
    List (DensePivotRun.Words K q n) :=
  (List.ofFn fun i : Fin q => List.ofFn (p i)).flatten

def columnsProduct (p : Fin q → Fin q → DensePivotRun.Words K q n) :
    List (StreamingPivotBank.Column K q) :=
  DensePivotRun.revealInputs (productWords p)

def packetColumn (p : DensePivotRun.Words K q n) : StreamingPivotBank.Column K q :=
  DensePivotCancel.reveal (DensePivotRun.unpack p)

omit [DecidableEq K] [NeZero q] in
theorem mem_columnsProduct (p : Fin q → Fin q → DensePivotRun.Words K q n)
    (a : StreamingPivotBank.Column K q) :
    a ∈ columnsProduct p ↔ ∃ i j, packetColumn (p i j) = a := by
  unfold columnsProduct DensePivotRun.revealInputs
  rw [List.map_map,List.mem_map]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨l,hl,hvm⟩ := List.mem_flatten.mp hv
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hl
    rw [← hi] at hvm
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp hvm
    exact ⟨i,j,congrArg packetColumn hj⟩
  · rintro ⟨i,j,rfl⟩
    refine ⟨p i j,?_,rfl⟩
    apply List.mem_flatten.mpr
    exact ⟨List.ofFn (p i),List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩

omit [DecidableEq K] in
/-- Unlike a ring-ideal generator condition, these two polynomial-linear
span equalities certify the exact base-linear span of the products. -/
theorem packets_product_span (I J : Ideal B) (a b : Fin q → B)
    (ha : Submodule.span A (Set.range a) = I.restrictScalars A)
    (hb : Submodule.span A (Set.range b) = J.restrictScalars A)
    (p : Fin q → Fin q → DensePivotRun.Words K q n)
    (hp : ∀ i j, (β).equivFun.symm (packetColumn (p i j)) = a i * b j) :
    Submodule.map (β).equivFun.symm.toLinearMap (StreamingPivotBank.spanList (columnsProduct p)) =
      (I*J).restrictScalars A := by
  unfold StreamingPivotBank.spanList
  rw [Submodule.map_span]
  have H : (β).equivFun.symm.toLinearMap '' {v | v ∈ columnsProduct p} = Set.range a * Set.range b := by
    ext x
    constructor
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨i,j,rfl⟩ := (mem_columnsProduct p v).mp hv
      change (β).equivFun.symm (packetColumn (p i j)) ∈ _
      rw [hp]
      exact Set.mul_mem_mul (Set.mem_range_self i) (Set.mem_range_self j)
    · intro hx
      obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
      exact ⟨packetColumn (p i j),(mem_columnsProduct p _).mpr ⟨i,j,rfl⟩,hp i j⟩
  rw [H,← Submodule.span_mul_span,ha,hb,← Ideal.restrictScalars_mul]

/-- The same returned words, in their original slot order, represent
an actual ordered basis of the product ideal. -/
theorem product_bank_basis (I J : Ideal B) (hn : I*J ≠ ⊥) (a b : Fin q → B)
    (ha : Submodule.span A (Set.range a) = I.restrictScalars A)
    (hb : Submodule.span A (Set.range b) = J.restrictScalars A)
    (p : Fin q → Fin q → DensePivotRun.Words K q n) (w : Fin q → ℕ)
    (hp : ∀ i j, (β).equivFun.symm (packetColumn (p i j)) = a i * b j)
    (hk : ∀ z ∈ columnsProduct p, shiftedColumnKey w z ≤ q*n) :
    ∃ t f, DensePivotRun.run w (productWords p) = .done t f ∧
      (DensePivotRun.reveal t).cols none = 0 ∧
      (∀ j, ShiftPivot w (bankColumn t j) j) ∧
      ∃ c : Module.Basis (Fin q) A ↥(affineIdealModule (I*J)),
        ∀ j, (c j).val = (β).equivFun.symm (bankColumn t j) := by
  obtain ⟨t,f,hr,_,hzero,hslot,_,hspan,hd⟩ := DensePivotRun.run_exact w (productWords p) hk
  let G := bankColumn t
  have H : Submodule.span A (Set.range fun j => (β).equivFun.symm (G j)) = (I*J).restrictScalars A := by
    calc
      _ = Submodule.map (β).equivFun.symm.toLinearMap (Submodule.span A (Set.range G)) := by
        rw [Submodule.map_span,← Set.range_comp]
        rfl
      _ = Submodule.map (β).equivFun.symm.toLinearMap (StreamingPivotBank.spanList (columnsProduct p)) := by
        rw [show Submodule.span A (Set.range G) = StreamingPivotBank.spanList (columnsProduct p) from hspan]
      _ = _ := packets_product_span ζ hz hq hF I J a b ha hb p hp
  obtain ⟨hne,c,hc⟩ := ordered_basis ζ hz hq hF G w (I*J) hn hd H
  exact ⟨t,f,hr,hzero,fun j => (hslot j).resolve_left (hne j),c,hc⟩

end
end PrimeFieldFactorization.RiemannRoch.DensePivotIdeal
