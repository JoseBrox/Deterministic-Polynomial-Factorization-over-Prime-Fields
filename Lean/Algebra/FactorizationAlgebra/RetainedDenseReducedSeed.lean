module

public import FactorizationAlgebra.RetainedDenseComplementaryPacket

/-! The effective I seed used as J₁ needs an actual shifted reduction
before reading its complementary infinity widths. Reduce the literal
input only for this grade; the positive-grade recursion may keep
using its original basis without change. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseReducedSeed

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s v u q : ℕ}

def word (a : Fin q → DensePivotCancel.Rows K q u) (maxShift : ℕ) (i : Fin q) :
    DensePivotRun.Words K q (u+maxShift) :=
  DensePivotRun.pack (DenseOrbitStage.pad (a i) _)

def source (a : Fin q → DensePivotCancel.Rows K q u) (maxShift : ℕ) (t : ℕ) :
    Option (DensePivotRun.Words K q (u+maxShift)) :=
  if h : t < q then some (word a maxShift ⟨t,h⟩) else none

/-- Only the next literal seed column is packed on a load. Padding
extends coefficient storage but changes no polynomial coordinate. -/
def run (a : Fin q → DensePivotCancel.Rows K q u) (w : Fin q → ℕ) (maxShift : ℕ) :
    DensePivotRun.Outcome K q (u+maxShift) :=
  DenseOrbitSlot.runFuel w (source a maxShift) (q*(q*(u+maxShift)+2)+1) DensePivotRun.start

omit [DecidableEq K] in
theorem source_lookup (a : Fin q → DensePivotCancel.Rows K q u) (maxShift t : ℕ) :
    source a maxShift t = (List.ofFn (word a maxShift))[t]? := by
  rw [List.getElem?_ofFn]
  rfl

theorem run_exact (a : Fin q → DensePivotCancel.Rows K q u) (w : Fin q → ℕ) (maxShift : ℕ) :
    run a w maxShift = DensePivotRun.run w (List.ofFn (word a maxShift)) := by
  rw [run,DenseOrbitSlot.runFuel_exact,DensePivotRun.run,DensePivotRun.budget,List.length_ofFn]
  exact DenseOrbitCursor.runFuel_exact _ _ _ (source_lookup a maxShift) _ _

omit [DecidableEq K] in
theorem word_read (a : Fin q → DensePivotCancel.Rows K q u) (maxShift : ℕ) (i : Fin q) :
    DensePivotIdeal.packetColumn (word a maxShift i) = DensePivotCancel.reveal (a i) := by
  unfold DensePivotIdeal.packetColumn word
  rw [DensePivotRun.unpack_pack,DenseOrbitStage.pad_exact _ (Nat.le_add_right _ _)]

omit [DecidableEq K] in
private theorem row_degree (r : Fin u → K) (hr : denseCertificatePolynomial r ≠ 0) :
    (denseCertificatePolynomial r).natDegree < u := by
  by_contra! h
  have H := denseCertificatePolynomial_coeff r (denseCertificatePolynomial r).natDegree
  rw [coeff_natDegree] at H
  exact hr (leadingCoeff_eq_zero.mp (H.trans (by simp [denseCertificateRead,not_lt.mpr h])))

omit [DecidableEq K] in
private theorem reveal_words (a : Fin q → DensePivotCancel.Rows K q u) (maxShift : ℕ) :
    DensePivotRun.revealInputs (List.ofFn (word a maxShift)) = List.ofFn (fun i => DensePivotCancel.reveal (a i)) := by
  rw [DensePivotRun.revealInputs,List.map_map,List.map_ofFn]
  exact congrArg List.ofFn (funext (word_read a maxShift))

local notation "Q" => (n+1)
local notation "J" => Fin Q

/-- Read the actual occupied pivot row; no search or geometry oracle
is used by the numerical width computation. -/
def height (t : DensePivotRun.State K q u) (d : ℕ) (i : Fin q) : ℕ :=
  denseMaskDegree ((DensePivotRun.unpack t.bank[i]) i) + i.val*d

def width (t : DensePivotRun.State K Q u) (d : ℕ) (m : ℤ) (i : J) : ℕ :=
  ((n : ℤ)*d+m-(height t d i : ℤ)).toNat

theorem height_exact (t : DensePivotRun.State K q u) (d : ℕ) (i : Fin q)
    (h : ShiftPivot (fun j => j.val*d) (DensePivotIdeal.bankColumn t i) i) :
    height t d i = infinityHeight d (DensePivotIdeal.bankColumn t i) := by
  let G := DensePivotIdeal.bankColumn t i
  have E : height t d i = infinityWeight d G i := by
    unfold height infinityWeight
    rw [denseMaskDegree_exact]
    rfl
  rw [E]
  apply le_antisymm (weight_le_infinityHeight _ _ _ h.1)
  obtain ⟨j,hj,H⟩ := infinityHeight_attained d G ⟨i,h.1⟩
  rw [← H]
  by_contra! hh
  have lb : q*(infinityWeight d G i + 1) ≤ q*infinityWeight d G j := Nat.mul_le_mul_left q hh
  rw [Nat.mul_succ] at lb
  have ki := shiftedRowKey_le (fun j : Fin q => j.val*d) G j
  rw [← h.2] at ki
  simp only [shiftedRowKey,hj,h.1,ite_false] at ki
  change q*infinityWeight d G j+j.val+1 ≤ q*infinityWeight d G i+i.val+1 at ki
  have hi := i.isLt
  omega

noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)

local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F Q
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree

/-- A nonzero authenticated seed span forces every physical slot to
be occupied. Its column is pivoted at exactly its own slot. -/
theorem ordered_seed (I : Ideal B) (hI : I ≠ ⊥)
    (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ)
    (hw : ∀ i : J, i.val*d ≤ maxShift)
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A) :
    ∃ t spare, run a (fun i => i.val*d) maxShift = .done t spare ∧ t.loaded = Q ∧
      (∀ j, ShiftPivot (fun i => i.val*d) (DensePivotIdeal.bankColumn t j) j) ∧
      ∃ c : Module.Basis J A ↥(affineIdealModule I),
        ∀ j, (c j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t j) := by
  have hv : ∀ col ∈ DensePivotRun.revealInputs (List.ofFn (word a maxShift)),
      shiftedColumnKey (fun i => i.val*d) col ≤ Q*(u+maxShift) := by
    rw [reveal_words]
    intro col hc
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
    exact StreamingPivotBank.rawWidth_bound _ u maxShift _ hw (fun j hj => row_degree (a i j) hj)
  obtain ⟨t,spare,hr,hl,_,hslot,_,hb,hd⟩ :=
    DensePivotRun.run_exact (fun i => i.val*d) (List.ofFn (word a maxShift)) hv
  let G := DensePivotIdeal.bankColumn t
  have hx : Submodule.span A (Set.range fun j => (β).equivFun.symm (G j)) = I.restrictScalars A := by
    calc
      _ = Submodule.map (β).equivFun.symm.toLinearMap (Submodule.span A (Set.range G)) := by
        rw [Submodule.map_span,← Set.range_comp]
        rfl
      _ = Submodule.map (β).equivFun.symm.toLinearMap
          (Submodule.span A (Set.range fun i => DensePivotCancel.reveal (a i))) := by
        rw [show Submodule.span A (Set.range G) = _ from hb,reveal_words,StreamingPivotBank.spanList]
        congr 2
        ext col
        exact List.mem_ofFn
      _ = _ := by
        rw [Submodule.map_span,← Set.range_comp]
        exact ha
  obtain ⟨hne,c,hc⟩ := DensePivotIdeal.ordered_basis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    G (fun i => i.val*d) I hI hd hx
  exact ⟨t,spare,(run_exact a _ maxShift).trans hr,by simpa using hl,fun j => (hslot j).resolve_left (hne j),c,hc⟩

end

/-- The actual final complementary grade alone, produced from the
reduced seed in physical slot order. Other stream grades do not
depend on this reduction or receive a fresh seed basis. -/
def finalPackets (hn : 1 < Q) (f : Fin s → K) (g : Fin v → K) (ζ : K) (d : ℕ) (m : ℤ)
    (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ) :
    Option (J → DenseMarkedBranchColumn K Q × ℕ) :=
  match run a (fun i => i.val*d) maxShift with
  | .guard _ _ | .fuel _ => none
  | .done t _ =>
    let den := DenseComplementaryPacket.commonDen f g Q
    some (fun i => (DenseComplementaryPacket.packet hn f ζ den t (Fin.last n) i,width t d m i))

noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)

local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local instance seedDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L


set_option maxHeartbeats 1500000 in
theorem finalPackets_exact (hn : 1 < Q) (hsplit : F.Splits)
    (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (g : Fin v → K) (hg : (denseCertificatePolynomial g).Monic)
    (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ)
    (hw : ∀ i : J, i.val*d ≤ maxShift)
    (I : Ideal B) (W : V) (m : ℤ)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (hi : ∀ j : J, W (.inr j) = -m) (hd : splitCoverDivisorDegree W = 0)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (denseCertificatePolynomial g)) (basePolynomial_map_ne_zero hg.ne_zero)))
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A) :
    ∃ out, finalPackets hn f g D.zeta d m a maxShift = some out ∧
      (∀ i, denseCertificatePolynomial (out i).1.den ≠ 0) ∧
      (∀ i, normInfinityHeight D (fun j => postNormPrefix D W n (.inr j))
        (denseMarkedBranchValue (F := F) (out i).1) = -((out i).2 : ℤ) ∧ (out i).2 ≤ n*d) ∧
      LinearIndependent K (fun i => normInfinityLead D (fun j => postNormPrefix D W n (.inr j))
        (denseMarkedBranchValue (F := F) (out i).1)) := by
  have hNZ : I ≠ ⊥ := hI ▸ effectiveAffineIdeal_ne_bot _
  let b := Fin.last n
  have hq1 : Q-b.val = 1 := by simp [b]
  have hx : carriedNormPrefixIdeal D I (Q-b.val) = I := by
    rw [hq1,DenseOrbitPrefix.first_ideal]
  obtain ⟨t,spare,ht,_,hp,c,hc⟩ := ordered_seed D hs hq I hNZ a maxShift hw ha
  have hb : ∃ c' : Module.Basis J A ↥(affineIdealModule (carriedNormPrefixIdeal D I (Q-b.val))),
      ∀ j, (c' j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t j) := by
    rw [hx]
    exact ⟨c,hc⟩
  obtain ⟨c',hc'⟩ := hb
  have hp' (i : J) : ShiftPivot (fun j => j.val*d) ((β).equivFun (c' i).val) i := by
    rw [hc',LinearEquiv.apply_symm_apply]
    exact hp i
  have H := complementaryNormReducedWidth_exact D hs hq hsplit I W m hI hW hi hd
    (denseCertificatePolynomial g) hg hgDiv b c' id hp' Function.injective_id
  dsimp only at H
  let out (i : J) := (DenseComplementaryPacket.packet hn f D.zeta
      (DenseComplementaryPacket.commonDen f g Q) t b i,width t d m i)
  have he (i : J) : denseMarkedBranchValue (F := F) (out i).1 =
      complementaryNormColumn D (denseCertificatePolynomial g) b (c' i).val := by
    rw [hc']
    exact DenseComplementaryPacket.packet_value D hs hq hn f hf g t b i
  have hwid (i : J) : (out i).2 = ((n : ℤ)*d+((Q-b.val : ℕ) : ℤ)*m-
      (infinityHeight d ((β).equivFun (c' i).val) : ℤ)).toNat := by
    rw [hc',LinearEquiv.apply_symm_apply,hq1]
    simp only [out,width,Nat.cast_one,one_mul,height_exact t d i (hp i)]
  refine ⟨out,?_,fun i => DenseComplementaryPacket.packet_den_nonzero D hq hn f hf g hg.ne_zero t b i,?_,?_⟩
  · rw [finalPackets,ht]
  · intro i
    rw [he,hwid]
    exact ⟨(H.1 i).1,(H.1 i).2.1⟩
  · simp_rw [he]
    exact H.2

end
end PrimeFieldFactorization.RiemannRoch.DenseReducedSeed
