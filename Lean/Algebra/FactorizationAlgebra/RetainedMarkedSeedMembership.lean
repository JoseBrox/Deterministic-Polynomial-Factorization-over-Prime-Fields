import FactorizationAlgebra.RetainedOrderOneResidue
import FactorizationAlgebra.RetainedMountedOwnerSeal
import FactorizationAlgebra.RetainedAffineFieldExtension

open scoped Polynomial
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace DenseRefreshFinal

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s u : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

/-- The literal marked finish places every returned generator in the
selected prime power. Only containment is needed: the incoming bank
does not have to span a supplied ideal, and no norm is used. -/
theorem finish_marked_mem (hn : 1 < Q) (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (t : K) (ht : F.IsRoot t) (pre : DensePivotRun.State K Q u) (shift : J → ℕ)
    (out : DensePivotRun.State K Q (width (DenseRefreshMarked.width u s) shift))
    (credit : ℕ) (inf : ℤ)
    (hFinish : finish f t pre shift = some (out,credit,inf)) (j : J) :
    DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows out j) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ DenseOrbitTarget.markedPower pre := by
  obtain ⟨pkt,hPkt,hPower,hColumns⟩ := DenseRefreshMarked.build_exact f t pre
  obtain ⟨v,k,hRun,_,_,_,_,hSpan,_⟩ :=
    DensePivotRun.run_exact shift (words pkt shift) (words_key pkt shift)
  have he : (v,k,infinityCoeff pre) = (out,credit,inf) := by
    apply Option.some.inj
    simpa [finish,hPkt,run_exact,hRun] using hFinish
  have heq : v = out := congrArg Prod.fst he
  subst v
  have hr : pkt.power.val = DenseOrbitTarget.markedPower pre := hPower
  let I : Ideal B := (markedAffineCenter (q := Q) hs t ht).asIdeal ^ pkt.power.val
  let U : Submodule A (J → A) := (I.restrictScalars A).comap (β).equivFun.symm.toLinearMap
  have hb (a : J) : (β) a = (β) (⟨1,hn⟩ : J)^a.val := by
    apply IsIntegralClosure.algebraMap_injective B A L
    rw [map_pow,affineMonomialBasis_value,affineMonomialBasis_value,pow_one]
  have hPair : I =
      Ideal.span {algebraMap A B (X-C t),(β) pkt.power} := by
    rw [show I = (markedAffineCenter (q := Q) hs t ht).asIdeal ^ pkt.power.val from rfl,
      DenseRefreshMarked.mark_power_pair D hs hq hn t ht pkt.power.val pkt.power.isLt.le,
      ← hb pkt.power]
  have hContain : StreamingPivotBank.spanList (DensePivotRun.revealInputs (words pkt shift)) ≤ U := by
    rw [words_read,StreamingPivotBank.spanList]
    apply Submodule.span_le.mpr
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    change DenseRefreshMod.read D hs hq (pkt.columns (index i)) ∈ I
    rw [hColumns]
    rcases hIdx : index i with ⟨b,a⟩
    cases b
    · rw [DenseRefreshMarked.product_linear D hs hq]
      apply Ideal.mul_mem_right
      rw [hPair]
      exact Ideal.subset_span (by simp)
    · rw [DenseRefreshMarked.product_fold D hs hq f hf]
      apply Ideal.mul_mem_right
      rw [hPair]
      exact Ideal.subset_span (by simp)
  have hJ : DensePivotIdeal.bankColumn out j ∈ StreamingPivotBank.spanList
      (DensePivotRun.revealInputs (words pkt shift)) :=
    hSpan ▸ Submodule.subset_span (Set.mem_range_self j)
  have H := hContain hJ
  change (β).equivFun.symm (DensePivotIdeal.bankColumn out j) ∈ I at H
  rw [← hr]
  simpa only [I,DenseRefreshMod.read,DenseRefreshPivot.rows_read] using H

/-- Read the same containment directly from an actual mounted owner
seal. The packed exponent and bank are the ones returned by that seal. -/
theorem sealOwner_marked_mem {l : ℕ} (hn : 1 < Q) (f : DenseMaskRow K s)
    (hf : denseCertificatePolynomial f = F) (ζ : K) (t : K) (ht : F.IsRoot t)
    (w : J × J → ℕ)
    (data : MountedOwnerWrap.Received K n s l F w (MountedOwnerSeal.shift n d))
    (cell : MountedOwnerSeal.Sealed K n s l d F w)
    (h : MountedOwnerSeal.sealOwner F f ζ d t w data = some cell) (j : J) :
    DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows cell.2.seed j) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ cell.2.r := by
  unfold MountedOwnerSeal.sealOwner at h
  obtain ⟨out,hFinish,hCell⟩ := Option.map_eq_some_iff.mp h
  subst cell
  unfold FinishedFieldHandoff.finish at hFinish
  obtain ⟨⟨seed,spare,inf⟩,hBank,hOut⟩ := Option.map_eq_some_iff.mp hFinish
  subst out
  exact finish_marked_mem D hs hq hn f hf t ht _ _ seed spare inf hBank j

end
end DenseRefreshFinal
end PrimeFieldFactorization.RiemannRoch

namespace PrimeFieldFactorization.RiemannRoch
namespace AffineFieldExtension

noncomputable section

variable {K K' : Type} [Field K] [Field K'] {n u d : ℕ}
variable (e : K →+* K') {F : K[X]}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [Fact (Irreducible (coverKummerPolynomial (F.map e) (n+1)))]
variable (D : SplitKummerInfinityData F (n+1) d)
variable (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
variable (D' : SplitKummerInfinityData (F.map e) (n+1) d)
variable (hs' : (F.map e).Separable) (hq' : ((n+1 : ℕ) : K') ≠ 0)

/-- Extend the local containment of the same physical column, without
a separate finite-span certificate or equality of tower depths. -/
theorem mapped_marked_mem (seed : DensePivotRun.State K (n+1) u)
    (t : K) (ht : F.IsRoot t) (r : ℕ) (i : Fin (n+1))
    (hi : DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows seed i) ∈
      (markedAffineCenter (q := n+1) hs t ht).asIdeal ^ r) :
    DenseRefreshMod.read D' hs' hq' (DenseRefreshPivot.rows (FinishedFieldHandoff.mapState e seed) i) ∈
      (markedAffineCenter (q := n+1) hs' (e t) (ht.map e)).asIdeal ^ r := by
  let ρ := affineMap e F (n+1) D.zeta (splitInfinity_primitive D) hq hs.squarefree
    D'.zeta (splitInfinity_primitive D') hq' hs'.squarefree
  rw [read_mapped_bank e D hs hq D' hs' hq']
  have H := Ideal.mem_map_of_mem ρ hi
  have E := marked_ideal_map e D hs hq D' hs' hq' t ht
  change (markedAffineCenter (q := n+1) hs t ht).asIdeal.map ρ = _ at E
  rw [Ideal.map_pow,E] at H
  exact H

end
end AffineFieldExtension

namespace DenseOrbitSlot

noncomputable section

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s u v : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local instance : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

omit [DecidableEq K] [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))] in
/-- The selected prime is unchanged by the deck action used by the
literal product cells. Its powers therefore impose the same bound
on the deck-translated bank. -/
private theorem deck_marked_mem (t : K) (ht : F.IsRoot t) (r : ℕ) (x : B)
    (hx : x ∈ (markedAffineCenter (q := Q) hs t ht).asIdeal ^ r) :
    galRestrict A (RatFunc K) L B (coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one) x ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ r := by
  let τ := galRestrict A (RatFunc K) L B (coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one)
  let P := (markedAffineCenter (q := Q) hs t ht).asIdeal
  have E := branchGlobalPlace_deck_fixed F Q t (branchRootProof F Q t ht) ht
    (stripRootDerivative F hs t ht) D.zeta D.zeta_pow_eq_one
  have ec : P.comap τ.toRingHom = P :=
    congrArg (fun z : HeightOneSpectrum B => z.asIdeal) E
  have em : P.map τ.toRingHom = P := by
    exact (congrArg (Ideal.map τ.toRingHom) ec.symm).trans
      (Ideal.map_comap_of_surjective _ τ.surjective _)
  have H := Ideal.mem_map_of_mem τ.toRingHom hx
  change τ x ∈ (P^r).map τ.toRingHom at H
  rw [Ideal.map_pow,em] at H
  exact H

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))] in
/-- A real successful product step adds the original seed's marked
level to the current bank's, with no supplied span equality. -/
theorem step_marked_mem (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (t : K) (ht : F.IsRoot t) (r k : ℕ)
    (a : J → DensePivotCancel.Rows K Q u) (prev : DensePivotRun.State K Q v)
    (next : DensePivotRun.State K Q (u+(v+s)+n*d)) (credit : ℕ)
    (hDone : run f D.zeta a prev (fun i => i.val*d) (n*d) = .done next credit)
    (ha : ∀ i, DenseRefreshMod.read D hs hq (a i) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ r)
    (hb : ∀ i, DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows prev i) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ k) (j : J) :
    DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows next j) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ (k+r) := by
  let ws := DenseOrbitStage.words f D.zeta a prev (n*d)
  let shift : J → ℕ := fun i => i.val*d
  let P := (markedAffineCenter (q := Q) hs t ht).asIdeal
  let U : Submodule A (J → A) := ((P^(k+r)).restrictScalars A).comap (β).equivFun.symm.toLinearMap
  have hw (g : StreamingPivotBank.Column K Q) (hg : g ∈ DensePivotIdeal.columnsProduct ws) :
      shiftedColumnKey shift g ≤ Q*(u+(v+s)+n*d) := by
    change g ∈ DensePivotIdeal.columnsProduct ws at hg
    obtain ⟨i,l,rfl⟩ := (DensePivotIdeal.mem_columnsProduct ws g).mp hg
    exact DenseOrbitStage.words_key f D.zeta a prev shift (n*d)
      (fun i => Nat.mul_le_mul_right d (Nat.le_of_lt_succ i.isLt)) i l
  obtain ⟨st,c,hRun,_,_,_,_,hSpan,_⟩ := DensePivotRun.run_exact shift (DensePivotIdeal.productWords ws) hw
  rw [run_exact,DenseOrbitCursor.run_exact (Nat.succ_pos n),DenseOrbitStage.run] at hDone
  have he : st = next := by
    exact (DensePivotRun.Outcome.done.inj (hRun.symm.trans hDone)).1
  subst st
  have hContain : StreamingPivotBank.spanList (DensePivotIdeal.columnsProduct ws) ≤ U := by
    unfold StreamingPivotBank.spanList
    apply Submodule.span_le.mpr
    intro g hg
    change g ∈ DensePivotIdeal.columnsProduct ws at hg
    obtain ⟨i,l,rfl⟩ := (DensePivotIdeal.mem_columnsProduct ws g).mp hg
    change (β).equivFun.symm (DensePivotIdeal.packetColumn (ws i l)) ∈ P^(k+r)
    rw [DenseOrbitStage.word_value D hs hq f hf a prev (n*d) i l,Nat.add_comm k r,pow_add]
    apply Ideal.mul_mem_mul (ha i)
    apply deck_marked_mem D hs t ht k
    simpa only [DenseRefreshMod.read,DenseRefreshPivot.rows_read] using hb l
  have hJ : DensePivotIdeal.bankColumn next j ∈ StreamingPivotBank.spanList (DensePivotIdeal.columnsProduct ws) :=
    hSpan ▸ Submodule.subset_span (Set.mem_range_self j)
  have H := hContain hJ
  change (β).equivFun.symm (DensePivotIdeal.bankColumn next j) ∈ P^(k+r) at H
  simpa only [P,DenseRefreshMod.read,DenseRefreshPivot.rows_read] using H

omit [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))] in
/-- Containment propagates through the literal prefix. A failed
prefix supplies no bank and is not turned into an accepted one. -/
theorem prefix_marked_mem (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (t : K) (ht : F.IsRoot t) (r : ℕ) (a : J → DensePivotCancel.Rows K Q u)
    (ha : ∀ i, DenseRefreshMod.read D hs hq (a i) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ r) (k : ℕ) :
    match runPrefix f D.zeta a (fun i => i.val*d) (n*d) k with
    | .done st _ => ∀ j, DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows st j) ∈
        (markedAffineCenter (q := Q) hs t ht).asIdeal ^ ((k+1)*r)
    | .halted _ => True := by
  induction k with
  | zero =>
    simp only [runPrefix,zero_add,one_mul]
    intro j
    simpa only [DenseRefreshMod.read,DenseRefreshPivot.rows_read,DenseOrbitPrefix.seed_bankColumn] using ha j
  | succ k ih =>
    cases hp : runPrefix f D.zeta a (fun i => i.val*d) (n*d) k with
    | halted err => simp only [runPrefix,hp]
    | done prev spare =>
      simp only [hp] at ih
      cases hRun : run f D.zeta a prev (fun i => i.val*d) (n*d) with
      | guard st i => simp only [runPrefix,hp,hRun]
      | fuel st => simp only [runPrefix,hp,hRun]
      | done next c =>
        simp only [runPrefix,hp,hRun]
        intro j
        have h := step_marked_mem D hs hq f hf t ht r ((k+1)*r) a prev next c hRun ha ih j
        simpa only [Nat.succ_eq_add_one,Nat.add_mul,one_mul] using h

omit [DecidableEq K] [FiniteDimensional (RatFunc K) (CoverFunctionField F (n + 1))] in
private theorem deckRows_pow_marked_mem (t : K) (ht : F.IsRoot t) (k b : ℕ)
    (col : DensePivotCancel.Rows K Q v)
    (h : DenseRefreshMod.read D hs hq col ∈ (markedAffineCenter (q := Q) hs t ht).asIdeal ^ k) :
    DenseRefreshMod.read D hs hq (DenseOrbitStage.deckRows (D.zeta^b) col) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ k := by
  induction b with
  | zero =>
    have E : DenseOrbitStage.deckRows (D.zeta^0) col = col := by
      funext i j
      simp [DenseOrbitStage.deckRows]
    rw [E]
    exact h
  | succ b ih =>
    have E : DenseOrbitStage.deckRows (D.zeta^(b+1)) col =
        DenseOrbitStage.deckRows D.zeta (DenseOrbitStage.deckRows (D.zeta^b) col) := by
      funext i j
      simp [DenseOrbitStage.deckRows,pow_succ',mul_pow,mul_assoc]
    rw [E]
    change (β).equivFun.symm (DensePivotCancel.reveal (DenseOrbitStage.deckRows D.zeta
      (DenseOrbitStage.deckRows (D.zeta^b) col))) ∈ _
    rw [DenseOrbitStage.deck_value D hs hq]
    exact deck_marked_mem D hs t ht k _ ih

omit [DecidableEq K] in
private theorem numerator_marked_mem (hn : 1 < Q) (f : Fin s → K)
    (hf : denseCertificatePolynomial f = F) (t : K) (ht : F.IsRoot t) (k : ℕ)
    (b : J) (col : DensePivotCancel.Rows K Q v)
    (h : DenseRefreshMod.read D hs hq col ∈ (markedAffineCenter (q := Q) hs t ht).asIdeal ^ k) :
    DenseRefreshMod.read D hs hq (DenseComplementaryPacket.numerator hn f D.zeta b col) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ (k+1) := by
  let P := (markedAffineCenter (q := Q) hs t ht).asIdeal
  let Y := (β) (⟨1,hn⟩ : J)
  let a := DenseOrbitStage.deckRows (D.zeta^b.val) col
  have E : DenseRefreshMod.read D hs hq (DenseComplementaryPacket.numerator hn f D.zeta b col) =
      Y * DenseRefreshMod.read D hs hq a := by
    change (β).equivFun.symm (DensePivotCancel.reveal (DenseComplementaryPacket.numerator hn f D.zeta b col)) = _
    apply (β).equivFun.injective
    rw [LinearEquiv.apply_symm_apply]
    funext j
    change denseCertificatePolynomial (denseAffineFoldColumn f a ⟨1,hn⟩ j) = _
    rw [denseAffineFoldColumn_repr D.zeta (splitInfinity_primitive D) hq hs.squarefree f hf le_rfl,
      ← DenseOrbitStage.read_value D hs hq]
    rfl
  have hY : Y ∈ P := by
    have H := DenseRefreshMarked.mark_power_pair D hs hq hn t ht 1 (by omega)
    rw [pow_one,pow_one] at H
    change Y ∈ (markedAffineCenter (q := Q) hs t ht).asIdeal
    rw [H]
    exact Ideal.subset_span (by simp [Y])
  have ha := deckRows_pow_marked_mem D hs hq t ht k b.val col h
  rw [E]
  change Y * DenseRefreshMod.read D hs hq a ∈ P^(k+1)
  rw [pow_succ']
  exact Ideal.mul_mem_mul hY ha

/-- Each captured numerator has the marked level of its literal
successful prefix, plus one from the last Y-fold. No replacement
column, proposed ideal basis, or next-divisor geometry is needed. -/
theorem built_numerator_marked_mem (hn : 1 < Q) (f : Fin s → K)
    (hf : denseCertificatePolynomial f = F) (t : K) (ht : F.IsRoot t) (inf : ℤ)
    (seed : DensePivotRun.State K Q u)
    (o : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s d n))
    (hBuild : DenseOrbitAllGrades.build hn f D.zeta d t inf seed = some o)
    (r : ℕ) (ha : ∀ i, DenseRefreshMod.read D hs hq (DenseRefreshPivot.rows seed i) ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ r) (i b : J) :
    DenseRefreshMod.read D hs hq (o.rows i b).1.num ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ ((Q-b.val)*r+1) := by
  apply GrowthRootAdmission.builtNumerator_predicate hn f D.zeta d t inf seed o hBuild b
    (fun col => DenseRefreshMod.read D hs hq col ∈
      (markedAffineCenter (q := Q) hs t ht).asIdeal ^ ((Q-b.val)*r+1))
  · intro hb j
    have E : DensePivotIdeal.bankColumn seed j = DensePivotCancel.reveal (DensePivotRun.unpack seed.bank[j]) := rfl
    have H := numerator_marked_mem D hs hq hn f hf t ht r b (DensePivotRun.unpack seed.bank[j])
      (by simpa only [DenseRefreshMod.read,DenseRefreshPivot.rows_read,E] using ha j)
    simpa [hb] using H
  · intro st credit h j
    have H := prefix_marked_mem D hs hq f hf t ht r (DenseRefreshPivot.rows seed) ha
      (DenseComplementaryPacket.grade b)
    rw [h] at H
    have E : DensePivotIdeal.bankColumn st j = DensePivotCancel.reveal (DensePivotRun.unpack st.bank[j]) := rfl
    exact numerator_marked_mem D hs hq hn f hf t ht ((Q-b.val)*r) b (DensePivotRun.unpack st.bank[j])
      (by simpa only [DenseComplementaryPacket.grade_succ,DenseRefreshMod.read,
        DenseRefreshPivot.rows_read,E] using H j)

end
end DenseOrbitSlot
end PrimeFieldFactorization.RiemannRoch
