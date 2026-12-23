module

public import FactorizationAlgebra.RetainedSignedOuterReturnBank

/-! Shifted pivot ordering of the same issued affine quotient
columns. The reducer consumes each original pair once and uses a
width derived from those dense rows and the chosen shift, not a
supplied pivot pattern or any infinity coefficient. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterReturnPivot

variable {K : Type} [Field K] {q u s a b r e w : ℕ}

abbrev width (u : ℕ) (shift : Fin q → ℕ) := u + SignedOuterSeed.shiftBound shift

def word (Q : Fin q × Fin q → DensePivotCancel.Rows K q u)
    (shift : Fin q → ℕ) (i j : Fin q) : DensePivotRun.Words K q (width u shift) :=
  DensePivotRun.pack (DenseOrbitStage.pad (Q (i,j)) _)

def words (Q : Fin q × Fin q → DensePivotCancel.Rows K q u) (shift : Fin q → ℕ) :
    List (DensePivotRun.Words K q (width u shift)) :=
  DensePivotIdeal.productWords (word Q shift)

theorem word_read (Q : Fin q × Fin q → DensePivotCancel.Rows K q u)
    (shift : Fin q → ℕ) (i j : Fin q) :
    DensePivotIdeal.packetColumn (word Q shift i j) = DensePivotCancel.reveal (Q (i,j)) := by
  unfold DensePivotIdeal.packetColumn word
  rw [DensePivotRun.unpack_pack,DenseOrbitStage.pad_exact _ (Nat.le_add_right _ _)]

theorem words_length (Q : Fin q × Fin q → DensePivotCancel.Rows K q u) (shift : Fin q → ℕ) :
    (words Q shift).length = q*q := by
  rw [words,DensePivotIdeal.productWords,List.length_flatten]
  simp [List.map_ofFn,Function.comp_def]

private theorem raw_degree (rows : DensePivotCancel.Rows K q u) (j : Fin q)
    (hn : DensePivotCancel.reveal rows j ≠ 0) : (DensePivotCancel.reveal rows j).natDegree < u := by
  change denseCertificatePolynomial (rows j) ≠ 0 at hn
  change (denseCertificatePolynomial (rows j)).natDegree < u
  by_contra! h
  have H := denseCertificatePolynomial_coeff (rows j) (denseCertificatePolynomial (rows j)).natDegree
  rw [coeff_natDegree] at H
  exact (leadingCoeff_ne_zero.mpr hn) (by simpa only [denseCertificateRead,dite_eq_right (not_lt.mpr h)] using H)

variable [DecidableEq K]

theorem words_key (Q : Fin q × Fin q → DensePivotCancel.Rows K q u) (shift : Fin q → ℕ)
    (g : StreamingPivotBank.Column K q) (hg : g ∈ DensePivotRun.revealInputs (words Q shift)) :
    shiftedColumnKey shift g ≤ q * width u shift := by
  obtain ⟨i,j,h⟩ := (DensePivotIdeal.mem_columnsProduct (word Q shift) g).mp hg
  rw [← h,word_read]
  exact StreamingPivotBank.rawWidth_bound shift u (SignedOuterSeed.shiftBound shift) _
    (SignedOuterSeed.le_shiftBound shift) (raw_degree _)

/-- Exactly one run of the existing finite pivot reducer. -/
def reduce (Q : Fin q × Fin q → DensePivotCancel.Rows K q u) (shift : Fin q → ℕ) :
    DensePivotRun.Outcome K q (width u shift) :=
  DensePivotRun.run shift (words Q shift)

def consume (f : DenseMaskRow K s) (ζ : K) (pkt : SignedOuterDenseNumerator.Packet K q r e)
    (ni : DenseMaskRow K w) (left : Fin q → DensePivotCancel.Rows K q a)
    (cache : DensePivotRun.State K q b) (shift : Fin q → ℕ) :
    DensePivotRun.Outcome K q (width (SignedOuterReturnBank.commonWidth r a b s e w) shift) :=
  reduce (fun i j => (SignedOuterReturnBank.consume f ζ pkt ni left cache i j).1) shift

noncomputable section

variable {F : K[X]} {d : ℕ} [NeZero q]
variable [Fact (Irreducible (coverKummerPolynomial F q))]
variable (D : SplitKummerInfinityData F q d) (hs : F.Separable) (hq : (q : K) ≠ 0)

local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F q
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "val" => SignedOuterReturnBank.readColumn D hs hq

set_option maxHeartbeats 1300000 in
/-- Reduce the exact quotient span to the original pivot-indexed
physical slots, with all q columns present. There is no separate
choice of a next finite basis. -/
theorem reduce_exact (Q : Fin q × Fin q → DensePivotCancel.Rows K q u) (shift : Fin q → ℕ)
    (J : Ideal B) (hJ : J ≠ ⊥)
    (hQ : Submodule.span A (Set.range fun i => val (Q i)) = J.restrictScalars A) :
    ∃ (out : DensePivotRun.State K q (width u shift)) (credit : ℕ),
      reduce Q shift = .done out credit ∧ out.loaded = q*q ∧
      (DensePivotRun.reveal out).cols none = 0 ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn out j) j) ∧
      Submodule.span A (Set.range fun j => val (SignedOuterSeed.rows out j)) = J.restrictScalars A ∧
      ∃ c : Module.Basis (Fin q) A ↥(affineIdealModule J),
        ∀ j, (c j).val = val (SignedOuterSeed.rows out j) := by
  obtain ⟨out,credit,hout,hl,hzero,hslot,_,hs₀,hd⟩ :=
    DensePivotRun.run_exact shift (words Q shift) (words_key Q shift)
  let G := DensePivotIdeal.bankColumn out
  have Hinput : StreamingPivotBank.spanList (DensePivotRun.revealInputs (words Q shift)) =
      Submodule.span A (Set.range fun ij => DensePivotCancel.reveal (Q ij)) := by
    unfold StreamingPivotBank.spanList
    congr 1
    ext x
    change x ∈ DensePivotIdeal.columnsProduct (word Q shift) ↔ _
    rw [DensePivotIdeal.mem_columnsProduct]
    simp only [word_read,Set.mem_range]
    exact ⟨fun ⟨i,j,h⟩ => ⟨(i,j),h⟩,fun ⟨⟨i,j⟩,h⟩ => ⟨i,j,h⟩⟩
  have houtspan : Submodule.span A (Set.range fun j => (β).equivFun.symm (G j)) =
      J.restrictScalars A := by
    calc
      _ = Submodule.map (β).equivFun.symm.toLinearMap (Submodule.span A (Set.range G)) := by
        rw [Submodule.map_span,← Set.range_comp]
        rfl
      _ = _ := by
        rw [show Submodule.span A (Set.range G) = _ from hs₀,Hinput,Submodule.map_span,← Set.range_comp]
        exact hQ
  obtain ⟨hn,c,hc⟩ := DensePivotIdeal.ordered_basis D.zeta (splitInfinity_primitive D) hq
    hs.squarefree G shift J hJ hd houtspan
  refine ⟨out,credit,hout,hl.trans (words_length Q shift),hzero,fun j => (hslot j).resolve_left (hn j), ?_,c,?_⟩
  · simpa only [SignedOuterReturnBank.readColumn,SignedOuterSeed.rows_read] using houtspan
  · simpa only [SignedOuterReturnBank.readColumn,SignedOuterSeed.rows_read] using hc

end
noncomputable section

variable {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "B" => CoverAffineIntegral F (n+1)
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "P" => IsDedekindDomain.HeightOneSpectrum B
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "IOf" => fun (W : V) => effectiveAffineIdeal (roundedOrbitExponents W)
local notation "val" => SignedOuterReturnBank.readColumn D hs hq
local notation "φ" => denseCertificatePolynomial

set_option maxHeartbeats 2100000 in
/-- The issued return packet and actual prior cache enter one pivot
run for the same returned R. Its full nonzero ordered bank is a
power-basis representation of the actual original affine ideal. -/
theorem received_exact (prime : Nat.Prime (n+1)) (hsp : F.Splits)
    (I : Ideal B) (W : V) (hI : I = IOf W) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (left : Fin (n+1) → DensePivotCancel.Rows K (n+1) a)
    (ha : Submodule.span A (Set.range fun i => val (left i)) = I.restrictScalars A)
    (shift : Fin (n+1) → ℕ) (f : DenseMaskRow K s) (hf : φ f = F)
    (ci : DenseOrbitPrefix.Result K (n+1) (SignedOuterDenominatorCursor.cachedWidth a s shift))
    (hi : SignedOuterDenominatorCursor.cache f D.zeta left shift = ci)
    (cs : SignedOuterCursor.Outcome K (n+1) (SignedOuterCursor.seedWidth a shift)
      (SignedOuterCursor.prefinalWidth a s shift) s)
    (hh : SignedOuterCursor.run f D.zeta left shift = cs) :
    ∃ (cache : DensePivotRun.State K (n+1) (SignedOuterDenominatorCursor.cachedWidth a s shift))
      (cr : Option ℕ) (prep : SignedOuterReducedMerge.Packet K (n+1) _ _)
      (den : SignedOuterDenominatorCursor.Packet K _ _)
      (bas : PreparedMergeBasis (W-deck W)) (R : V) (g : Lˣ)
      (pkt : SignedOuterDenseNumerator.Packet K (n+1) _ _)
      (out : DensePivotRun.State K (n+1) _) (credit : ℕ),
      ci = .done cache cr ∧
      SignedOuterReducedMerge.consume f D.zeta left shift ci cs = some prep ∧
      SignedOuterDenominatorCursor.consume f D.zeta left ci cs = some den ∧
      SignedOuterDenseNumerator.run f d D.zeta (SignedOuterInfinityMerge.sheets W) prep den.denominator = some pkt ∧
      pkt.denominator = den.denominator ∧
      SignedOuterDenseNumerator.value F pkt = (g : L) ∧
      runPreparedMerge D (splitInfinity_primitive D) hq hs.squarefree (W-deck W) bas = some (R,g) ∧
      R = W-deck W + coverPrincipalFinsupp D g ∧
      consume f D.zeta pkt den.wordI left cache shift = .done out credit ∧ out.loaded = (n+1)*(n+1) ∧
      (DensePivotRun.reveal out).cols none = 0 ∧
      (∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn out j) j) ∧
      Submodule.span A (Set.range fun j => val (SignedOuterSeed.rows out j)) = (IOf R).restrictScalars A ∧
      ∃ c : Module.Basis (Fin (n+1)) A ↥(affineIdealModule (IOf R)),
        ∀ j, (c j).val = val (SignedOuterSeed.rows out j) := by
  obtain ⟨cache,cr,prep,den,bas,R,g,pkt,hc,hprep,hden,hpkt,hpd,_,_,hv,hR,hr,_,_,hspan⟩ :=
    SignedOuterReturnBank.received_exact D hs hq prime hsp I W hI hW left ha shift f hf ci hi cs hh
  obtain ⟨out,credit,hout,hl,hzero,hpiv,houtspan,hbasis⟩ :=
    reduce_exact D hs hq (fun i j => (SignedOuterReturnBank.consume f D.zeta pkt den.wordI left cache i j).1)
      shift (IOf R) (effectiveAffineIdeal_ne_bot _) hspan
  exact ⟨cache,cr,prep,den,bas,R,g,pkt,out,credit,hc,hprep,hden,hpkt,hpd,hv,hR,hr,hout,hl,hzero,hpiv,houtspan,hbasis⟩

end

end PrimeFieldFactorization.RiemannRoch.SignedOuterReturnPivot
