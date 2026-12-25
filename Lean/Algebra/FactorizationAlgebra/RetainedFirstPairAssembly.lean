module

public import FactorizationAlgebra.RetainedFirstNativePhase
public import FactorizationAlgebra.RetainedMountedFirstShared

/-! The first e>1 finite slots are already bounded coefficient grids.
Read their U-major rows directly, without either finite interpolation.
The unchanged first leading branch remains separate. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FirstPairAssembly

open ExactMonic QuotientBranchResidues
variable {K : Type} [Field K] [DecidableEq K] {n s d e : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => J × J
local notation "φ" => denseCertificatePolynomial

abbrev Word (K : Type) (d e : ℕ) := FirstPairJets.Word K d e

noncomputable def decode (a : Word K d e) : K[X][X] := denseAffineRawPolynomial a

omit [DecidableEq K] in
theorem decode_coeff (a : Word K d e) (j : ℕ) :
    (decode a).coeff j = if h : j < e then φ (a ⟨j,h⟩) else 0 := by
  rw [decode,denseAffineRawPolynomial,finsetSum_coeff]
  simp only [coeff_C_mul,coeff_X_pow]
  by_cases hj : j < e
  · rw [dite_eq_left hj,Finset.sum_eq_single (⟨j,hj⟩ : Fin e)]
    · simp
    · intro k _ h
      have hk : j ≠ k.val := fun H => h (Fin.ext H.symm)
      simp [hk]
    · simp
  · rw [dite_eq_right hj]
    apply Finset.sum_eq_zero
    intro k _
    have hk : j ≠ k.val := fun H => hj (H ▸ k.isLt)
    simp [hk]

omit [DecidableEq K] in
theorem degree_of_word {w : ℕ} (a : DenseMaskRow K w) (h : 0 < w) :
    (φ a).natDegree < w := by
  by_cases hz : φ a = 0
  · simpa only [hz,natDegree_zero] using h
  · by_contra! h'
    have H := denseCertificatePolynomial_coeff a (φ a).natDegree
    rw [denseCertificateRead,dite_eq_right (not_lt.mpr h'),← leadingCoeff] at H
    exact (leadingCoeff_ne_zero.mpr hz) H

theorem decode_degree (a : Word K d e) (he : 0 < e) :
    (decode a).natDegree < e := by
  by_cases hz : decode a = 0
  · simpa only [hz,natDegree_zero] using he
  · by_contra! h'
    have H := decode_coeff a (decode a).natDegree
    rw [dite_eq_right (not_lt.mpr h'),← leadingCoeff] at H
    exact (leadingCoeff_ne_zero.mpr hz) H

omit [DecidableEq K] in
theorem decode_coeff_degree (a : Word K d e) (hd : 0 < d) (j : ℕ) :
    ((decode a).coeff j).natDegree < d := by
  rw [decode_coeff]
  split
  · exact degree_of_word _ hd
  · simpa only [natDegree_zero] using hd

omit [DecidableEq K] in
theorem decode_injective : Function.Injective (decode (K := K) (d := d) (e := e)) := by
  intro a b h
  funext i j
  have H := congrArg (fun p : K[X][X] => (p.coeff i.val).coeff j.val) h
  simp only [decode_coeff,dite_eq_left i.isLt,denseCertificatePolynomial_coeff,
    denseCertificateRead,dite_eq_left j.isLt] at H
  exact H

theorem decode_one (f : DenseMaskRow K s) (hd : 0 < d) (he : 0 < e) :
    decode (FirstPairJets.ops f d e).one = 1 := by
  ext j i
  rw [decode_coeff]
  by_cases hj : j < e
  · rw [dite_eq_left hj]
    by_cases hz : j = 0
    · subst j
      change (φ ((nestedFirstOps d (denseCertificateRead f)).one)).coeff i = _
      rw [denseCertificatePolynomial_coeff,denseCertificateRead,AddMonoidAlgebra.coeff_one_zero]
      by_cases hi : i < d
      · simp [hi,nestedFirstOps,quotientOps,baseOps,coeff_one]
      · have hi0 : i ≠ 0 := by omega
        simp [hi,hi0,coeff_one]
    · have hrow : (FirstPairJets.ops f d e).one ⟨j,hj⟩ = 0 := by
        funext k
        simp [FirstPairJets.ops,nestedSecondOps,nestedFirstOps,quotientOps,baseOps,hz]
      rw [hrow]
      simp [denseCertificatePolynomial,coeff_one,hz]
  · have hj0 : j ≠ 0 := by omega
    rw [dite_eq_right hj]
    simp [coeff_one,hj0]

theorem eq_words (f : DenseMaskRow K s) (a b : Word K d e) :
    (FirstPairJets.ops f d e).eq a b = true ↔ a = b := by
  change ((List.finRange e).all fun i => (List.finRange d).all fun j => decide (a i j = b i j)) = true ↔ _
  simp [List.all_eq_true,funext_iff]

section Model
variable {F : K[X]} (f : DenseMaskRow K s) (hf : φ f = F) (hm : F.Monic)
variable (hd : 1 < F.natDegree) (t u : K) (ht : F.IsRoot t) (hu : F.IsRoot u)
local notation "F₁" => (F.map (AdjoinRoot.of F))

/-- The actual old T-then-U evaluations are exactly the readout of
the original bounded pair operations, not a second interpolant. -/
theorem decode_eval (a : Word K F.natDegree (F₁).natDegree) :
    ((decode a).map (evalRingHom t)).eval u =
      (FirstNativePhase.fibre f hf hm hd t u ht hu).eval a := by
  let M := FirstPairJets.firstModel f hf hm hd
  let ε := markSpecialization F t ht
  change ((decode a).map (evalRingHom t)).eval u =
    ramificationPairProjection F F t u ht hu (AdjoinRoot.mk F₁ (readVector M a))
  have H : (readVector M a).map ε = (decode a).map (evalRingHom t) := by
    ext j
    rw [coeff_map,coeff_map,coeff_readVector,decode_coeff]
    by_cases hj : j < (F₁).natDegree
    · rw [dite_eq_left hj,dite_eq_left hj]
      change markSpecialization F t ht (AdjoinRoot.mk F (readVector (baseModel K) (a ⟨j,hj⟩))) =
        (φ (a ⟨j,hj⟩)).eval t
      rw [mark_specialization_mk]
      congr 1
      ext k
      simp only [coeff_readVector,denseCertificatePolynomial_coeff,denseCertificateRead]
      split <;> rfl
    · rw [dite_eq_right hj,dite_eq_right hj,map_zero,map_zero]
  rw [← H,eval_map]
  simp [ramificationPairProjection,ε]

end Model

section Uniqueness
variable {F : K[X]} (hs : F.Splits) (hsep : F.Separable)

omit [DecidableEq K] in
include hs hsep in
theorem scalar_unique {a b : K[X]} (ha : a.natDegree < F.natDegree) (hb : b.natDegree < F.natDegree)
    (h : ∀ t, F.IsRoot t → a.eval t = b.eval t) : a = b := by
  classical
  have hcard : F.roots.toFinset.card = F.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots]
  apply eq_of_natDegree_lt_card_of_eval_eq' _ _ F.roots.toFinset
  · intro t ht
    exact h t ((mem_roots hsep.ne_zero).mp (Multiset.mem_toFinset.mp ht))
  · rw [hcard,max_lt_iff]
    exact ⟨ha,hb⟩

omit [DecidableEq K] in
include hs hsep in
theorem pair_unique {a b : K[X][X]} (ha : a.natDegree < F.natDegree) (hb : b.natDegree < F.natDegree)
    (hca : ∀ j, (a.coeff j).natDegree < F.natDegree)
    (hcb : ∀ j, (b.coeff j).natDegree < F.natDegree)
    (h : ∀ t u, F.IsRoot t → F.IsRoot u →
      ((a.map (evalRingHom t)).eval u) = ((b.map (evalRingHom t)).eval u)) : a = b := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  apply scalar_unique hs hsep (hca j) (hcb j)
  intro t ht
  have H := scalar_unique hs hsep ((natDegree_map_le).trans_lt ha)
    ((natDegree_map_le).trans_lt hb) (fun u hu => h t u ht hu)
  exact (coeff_map (evalRingHom t) j).symm.trans
    ((congrArg (fun p : K[X] => p.coeff j) H).trans (coeff_map (evalRingHom t) j))

end Uniqueness

/-- Freeze the same finite reads once for both receiver entry points. -/
def readPairsOfMount (f : DenseMaskRow K s) (d₀ e₀ : ℕ)
    (out : FirstNativePhase.Prepared (Word K d₀ e₀) Q) : Ix → Ix → Packet (Word K d₀ e₀) :=
  let O := FirstPairJets.ops f d₀ e₀
  let tab := Vector.ofFn fun a : J => Vector.ofFn fun b : J =>
    Vector.ofFn fun c : J => Vector.ofFn fun d' : J => FirstNativePhase.solverRead O out (a,b) (c,d')
  fun sb ij => tab[sb.1.val][sb.2.val][ij.1.val][ij.2.val]

/-- Admission for an unchecked table. -/
def finiteWordsOfMount (f : DenseMaskRow K s) (d₀ e₀ : ℕ)
    (out : FirstNativePhase.Prepared (Word K d₀ e₀) Q) : Option (Ix → Ix → Word K d₀ e₀) :=
  let O := FirstPairJets.ops f d₀ e₀
  let read := readPairsOfMount f d₀ e₀ out
  if ∀ sb ij : Ix, O.eq (read sb ij).ok O.one = true then
    some fun sb ij => (read sb ij).value
  else none

def finiteWords (f : DenseMaskRow K s) (p cardK d₀ e₀ d : ℕ) (ζ : K) :
    Option (Ix → Ix → Word K d₀ e₀) :=
  finiteWordsOfMount f d₀ e₀ (FirstNativePhase.mount (n := n) f p cardK d₀ e₀ d ζ)

theorem finiteWords_exact (f : DenseMaskRow K s) (p cardK d₀ e₀ d : ℕ) (ζ : K) :
    let O := FirstPairJets.ops f d₀ e₀
    let out := FirstNativePhase.mount (n := n) f p cardK d₀ e₀ d ζ
    let read := FirstNativePhase.solverRead O out
    finiteWords (n := n) f p cardK d₀ e₀ d ζ =
      if ∀ sb ij, (read sb ij).ok = O.one then some fun sb ij => (read sb ij).value else none := by
  simp only [finiteWords,finiteWordsOfMount,readPairsOfMount,Vector.getElem_ofFn,eq_words]

section CRT
variable {F : K[X]} (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
variable (hm : F.Monic) (hs : F.Separable) (hd : 1 < F.natDegree)
variable {m : ℕ} (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))

omit [DecidableEq K] in
include hprod in
theorem covers (t : K) (ht : F.IsRoot t) : ∃ j, tp j = t := by
  change F.eval t = 0 at ht
  rw [hprod,eval_prod] at ht
  obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp ht
  exact ⟨j,(sub_eq_zero.mp (by simpa using hj)).symm⟩

include hf hv hm hs hd hprod in
theorem crt_read {R I : Type} [Fintype R] [Fintype I]
    (read : Fin m → R → I → Option K) (M : R → I → DenseMaskRow K s)
    (hM : denseBranchCRTAssemble f tp read = some M) (r : R) (i : I) :
    (φ (M r i)).natDegree < F.natDegree ∧
      ∀ j, read j r i = some ((φ (M r i)).eval (tp j)) := by
  have H (j : Fin m) (r : R) (i : I) : read j r i = some ((read j r i).getD 0) := by
    cases E : read j r i with
    | none =>
      have hn := (denseBranchCRTAssemble_none_iff f tp read).mpr ⟨j,r,i,E⟩
      simp [hn] at hM
    | some a => rfl
  obtain ⟨A,hA,hPol⟩ := denseBranchCRTAssemble_exact f hf hv hm hs tp hprod read
    (fun j r i => (read j r i).getD 0) H
  have hEq := Option.some.inj (hA.symm.trans hM)
  subst A
  refine ⟨?_,fun j => ?_⟩
  · rw [hPol]
    by_cases hz : branchCRTFrame F (fun j => X-C (tp j))
        (fun j r i => C ((read j r i).getD 0)) r i = 0
    · simpa only [hz,natDegree_zero] using (Nat.zero_lt_one.trans hd)
    · apply (natDegree_lt_iff_degree_lt hz).mpr
      rw [← degree_eq_natDegree hm.ne_zero]
      exact branchCRTFrame_degree F _ _ hm r i
  · rw [H j r i,hPol]
    congr 1
    have hinj : Function.Injective tp := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
    have h := branchCRTFrame_mk F (fun j => X-C (tp j)) (fun j r i => C ((read j r i).getD 0))
      hprod (pairwise_coprime_X_sub_C hinj) j r i
    have h0 := dvd_iff_isRoot.mp (AdjoinRoot.mk_eq_mk.mp h)
    change Polynomial.eval (tp j) (_ - C _) = 0 at h0
    rw [eval_sub,eval_C] at h0
    exact (sub_eq_zero.mp h0).symm

end CRT

section OldParts
variable {m : ℕ}

open DenseReducedN4Frame (Output frozenTable)
open MountedOwnerNormalize (profile)
abbrev Leading (K : Type) [Field K] (n : ℕ) :=
  ((Fin (n+1) × Fin (n+1) → K) →ₗ[K] Matrix (Fin (n+1)) (Fin (n+1)) K)

/-- Keep the old Laurent reader, but do not mount its old finite
frame or call its root port just to obtain the leading columns. -/
def leadingOnly (hn : 1 < Q) (f : DenseMaskRow K s)
    (d : ℕ) (ζ : K) (α : J → K) (t : K) : Option (Leading K n) :=
  MountedFirstFrame.prepareLeading f (firstMarkNormTargetRow f t) d α
    (MountedFirstFrame.rows hn f d ζ t)

theorem old_parts (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (α : J → K) (t : K)
    (tp : Fin m → K) (input : DenseReducedN4Leading.Input K Q m s)
    (h : MountedFirstFrame.runMountedFirstFrame port hn f ζ d α t tp = some input) :
    let bank := MountedFirstFrame.rows hn f d ζ t
    let row := firstMarkNormTargetRow f t
    runRoundedBranchRootTable port row t tp = some input.finite.roots ∧
    denseBranchCRTAssemble f tp
      (roundedBranchReweighted input.finite.roots
        (frozenTable f tp (fun j => firstMarkBranchWeight t (tp j)) ζ bank)) = some input.finite.finite ∧
    input.finite.rows = bank ∧ leadingOnly hn f d ζ α t = some input.leading := by
  dsimp only
  unfold MountedFirstFrame.runMountedFirstFrame at h
  obtain ⟨a,ha,hmap⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨l,hLead,e⟩ := Option.map_eq_some_iff.mp hmap
  subst input
  unfold DenseReducedN4Frame.fromPackets at ha
  obtain ⟨r,hr,hf⟩ := Option.bind_eq_some_iff.mp ha
  obtain ⟨M,hM,e⟩ := Option.map_eq_some_iff.mp hf
  subst a
  exact ⟨hr,hM,rfl,hLead⟩

end OldParts


section Assemble
variable {m : ℕ}
local notation "SIdx" => NormLeadingRow n

/-- Only the old leading side still uses owner labels. The finite
interpolation is completely replaced by the one retained paired grid. -/
noncomputable def assemble (f : DenseMaskRow K s) (p cardK d₀ e₀ D : ℕ)
    (ζ : K) (hn : 1 < Q) (α : J → K) (tp : Fin m → K) :
    Option (MarkedOuterFrame.Entries K Ix Ix SIdx) := do
  let W ← finiteWords (n := n) f p cardK d₀ e₀ D ζ
  let L ← MountedOwnerTraverse.traverse (fun j => leadingOnly hn f D ζ α (tp j))
  let a ← denseBranchCRTAssemble f tp (fun j s i => some (normLeadingEntries (L j) s i))
  return ⟨fun sb ij => decode (W sb ij),fun s i => φ (a s i)⟩

/-- Actual unchanged bounded normalizer, with its known uniform first
width profile. No owner is selected merely to read the profile. -/
noncomputable def run (F : K[X]) (f : DenseMaskRow K s) (p cardK D : ℕ)
    (ζ : K) (hn : 1 < Q) (α : J → K) (tp : Fin m → K) :
    Option (MountedOwnerNormalize.Reply K n F) :=
  let d₀ := denseMaskDegree f
  (assemble f p cardK d₀ d₀ D ζ hn α tp).map fun a =>
    let w := fun i : Ix => firstMarkInfinityWidth D i.1 i.2
    .normalized w a (runMarkedBoundedNormalize w F a.finite (fun r j => C (n2KernelCols ζ r j))
      a.leading (fun s => C (normLeadingTarget s)))

end Assemble

def compatiblePolicy {p : ℕ} [Fact p.Prime] (hq : (n+1).Prime)
    (hE : 1 < orderOf (p : ZMod (n+1))) (fallback : RetainedScalarRootPort K (n+1)) :
    RetainedScalarRootPort K (n+1) :=
  FirstNativePhase.nativePolicy (Fact.out : p.Prime).one_lt hq.pos
    (FirstNativePhase.coprime_of_order (Fact.out : p.Prime).one_lt hq hE) fallback

def OldObservation {m p : ℕ} [Fact p.Prime] (f : DenseMaskRow K s)
    (hq : (n+1).Prime) (hE : 1 < orderOf (p : ZMod (n+1))) (fallback : RetainedScalarRootPort K (n+1))
    (hn : 1 < n+1) (D : ℕ) (ζ : K) (α : Fin (n+1) → K) (tp : Fin m → K)
    (inputs : Fin m → DenseReducedN4Leading.Input K (n+1) m s) : Prop :=
  ∀ j : Fin m, MountedFirstFrame.runMountedFirstFrame
    (compatiblePolicy (p := p) (n := n) hq hE fallback) hn f ζ D α (tp j) tp = some (inputs j)

section FiniteJoin
variable [Fintype K] {F : K[X]} (f : DenseMaskRow K s) (hf : φ f = F)
variable (hv : 1 < s) (hm : F.Monic) (hs : F.Separable) (hd : 1 < F.natDegree)
variable {p : ℕ} [Fact p.Prime] (ι : ZMod p →+* K) {G : (ZMod p)[X]}
variable (hF : G.map ι = F) (hG : G.Splits) (hq : (n+1).Prime)
variable (hE : 1 < orderOf (p : ZMod (n+1))) (fallback : RetainedScalarRootPort K (n+1))
variable (hn : 1 < n+1) (D : ℕ) (ζ : K) (α : Fin (n+1) → K)
variable {m : ℕ} (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
variable (cardK : ℕ) (hcard : cardK = Fintype.card K)
variable (inputs : Fin m → DenseReducedN4Leading.Input K (n+1) m s)

local notation "F₁" => (F.map (AdjoinRoot.of F))


omit [Fintype K] in
include hf hv hm hs hd hprod in
/-- The actual old inner finite rows are canonical of degree below F. -/
theorem old_inner_degree (hObserved : OldObservation (p := p) (n := n) f hq hE fallback hn D ζ α tp inputs) (j : Fin m) (sb ij : Ix) :
    (φ ((inputs j).finite.finite sb ij)).natDegree < F.natDegree := by
  obtain ⟨_,hc,_,_⟩ := old_parts (compatiblePolicy (p := p) (n := n) hq hE fallback) hn f D ζ α (tp j) tp (inputs j) (hObserved j)
  exact (crt_read f hf hv hm hs hd tp hprod _ _ hc sb ij).1

include hf hv hm hs hd hF hG hprod hcard in
/-- Both old residue reads are proof observations. The new reader uses
one bounded word, and its selector guard is inherited from the real
first callback, not independently assumed. -/
theorem pair_slots (hObserved : OldObservation (p := p) (n := n) f hq hE fallback hn D ζ α tp inputs) (j k : Fin m) (sb ij : Ix) :
    let O := FirstPairJets.ops f F.natDegree (F₁).natDegree
    let out := FirstNativePhase.mount f p cardK F.natDegree (F₁).natDegree D ζ
    let R := FirstNativePhase.fibre f hf hm hd (tp j) (tp k)
      (firstMark_root_in_product tp hprod j) (firstMark_root_in_product tp hprod k)
    specialize O R (FirstNativePhase.solverRead O out sb ij) =
      some ((φ ((inputs j).finite.finite sb ij)).eval (tp k)) := by
  dsimp only
  obtain ⟨hr,hc,_,_⟩ := old_parts (compatiblePolicy (p := p) (n := n) hq hE fallback) hn f D ζ α (tp j) tp (inputs j) (hObserved j)
  have hr' := (MountedFirstFrame.rootTable_exact (compatiblePolicy (p := p) (n := n) hq hE fallback) f hf (tp j) tp).symm.trans hr
  have H := FirstNativePhase.solverRead_exact (n := n) f hf hm hd (tp j) (tp k)
    (firstMark_root_in_product tp hprod j) (firstMark_root_in_product tp hprod k)
    cardK hcard ι hF hG hs hn hq hE fallback D ζ tp k rfl (inputs j).finite.roots hr' sb ij
  exact H.trans ((crt_read f hf hv hm hs hd tp hprod _ _ hc sb ij).2 k)

include hf hv hm hs hd hF hG hprod hcard in
theorem finite_from_observed (hObserved : OldObservation (p := p) (n := n) f hq hE fallback hn D ζ α tp inputs) :
    ∃ W : Ix → Ix → Word K F.natDegree (F₁).natDegree,
      finiteWords (n := n) f p cardK F.natDegree (F₁).natDegree D ζ = some W ∧
      ∀ j sb ij, (decode (W sb ij)).map (evalRingHom (tp j)) =
        φ ((inputs j).finite.finite sb ij) := by
  let O := FirstPairJets.ops f F.natDegree (F₁).natDegree
  let out := FirstNativePhase.mount (n := n) f p cardK F.natDegree (F₁).natDegree D ζ
  let read := FirstNativePhase.solverRead O out
  have hsF : F.Splits := by rw [← hF]; exact hG.map ι
  have he : (F₁).natDegree = F.natDegree := FirstPairJets.second_degree hm hd
  have hd0 := Nat.zero_lt_one.trans hd
  have he0 : 0 < (F₁).natDegree := he.symm ▸ hd0
  have pair (j k : Fin m) (sb ij : Ix) :
      specialize O (FirstNativePhase.fibre f hf hm hd (tp j) (tp k)
        (firstMark_root_in_product tp hprod j) (firstMark_root_in_product tp hprod k)) (read sb ij) =
      some ((φ ((inputs j).finite.finite sb ij)).eval (tp k)) :=
    pair_slots f hf hv hm hs hd ι hF hG hq hE fallback hn D ζ α tp hprod cardK hcard inputs hObserved j k sb ij
  have hguard (sb ij : Ix) : (read sb ij).ok = O.one := by
    apply decode_injective
    rw [decode_one f hd0 he0]
    apply pair_unique hsF hs ((decode_degree (read sb ij).ok he0).trans_le (Nat.le_of_eq he)) (by simpa only [natDegree_one] using hd0)
      (decode_coeff_degree _ hd0) (fun l => by rw [coeff_one]; split <;> simpa using hd0)
    intro t u ht hu
    obtain ⟨j,rfl⟩ := covers tp hprod t ht
    obtain ⟨k,rfl⟩ := covers tp hprod u hu
    let R := FirstNativePhase.fibre f hf hm hd (tp j) (tp k) ht hu
    have H : specialize O R (read sb ij) = _ := pair j k sb ij
    have hOK : R.eval (read sb ij).ok = 1 := by
      unfold specialize at H
      split at H
      · assumption
      · cases H
    rw [decode_eval f hf hm hd (tp j) (tp k) ht hu (read sb ij).ok,Polynomial.map_one,eval_one]
    exact hOK
  refine ⟨fun sb ij => (read sb ij).value, ?_, ?_⟩
  · rw [finiteWords_exact]
    change (if ∀ sb ij, (read sb ij).ok = O.one then _ else _) = _
    rw [ite_eq_left hguard]
  · intro j sb ij
    apply scalar_unique hsF hs ((natDegree_map_le).trans_lt ((decode_degree (read sb ij).value he0).trans_le (Nat.le_of_eq he)))
      (old_inner_degree f hf hv hm hs hd hq hE fallback hn D ζ α tp hprod inputs hObserved j sb ij)
    intro u hu
    obtain ⟨k,rfl⟩ := covers tp hprod u hu
    rw [decode_eval f hf hm hd (tp j) (tp k) (firstMark_root_in_product tp hprod j) hu]
    have H := pair j k sb ij
    unfold specialize at H
    exact Option.some.inj (by
      rw [hguard sb ij, (FirstNativePhase.fibre f hf hm hd (tp j) (tp k)
        (firstMark_root_in_product tp hprod j) hu).one,ite_eq_left rfl] at H
      exact H)


include hf hv hm hs hd hF hG hprod hcard in
theorem assemble_exact (hObserved : OldObservation (p := p) (n := n) f hq hE fallback hn D ζ α tp inputs) :
    assemble f p cardK F.natDegree (F₁).natDegree D ζ hn α tp =
      MountedOwnerNormalize.assemble f tp inputs := by
  obtain ⟨W,hW,hInner⟩ := finite_from_observed f hf hv hm hs hd ι hF hG hq hE fallback
    hn D ζ α tp hprod cardK hcard inputs hObserved
  let L := fun j => (inputs j).leading
  have hL : MountedOwnerTraverse.traverse (fun j => leadingOnly hn f D ζ α (tp j)) = some L :=
    (MountedOwnerTraverse.traverse_exact _ _).mpr
      (fun j => (old_parts (compatiblePolicy (p := p) (n := n) hq hE fallback) hn f D ζ α (tp j) tp (inputs j) (hObserved j)).2.2.2)
  obtain ⟨ℓ,hℓ,_⟩ := denseBranchCRTAssemble_exact f hf hv hm hs tp hprod
    (fun j s i => some (normLeadingEntries (L j) s i)) _ (fun _ _ _ => rfl)
  let coeffs := fun (j : Fin m) (r : Ix) (i : Ix × Fin (F.natDegree+1)) =>
    (φ ((inputs j).finite.finite r i.1)).coeff i.2.val
  obtain ⟨c,hc,_⟩ := denseBranchCRTAssemble_exact f hf hv hm hs tp hprod
    (fun j r i => some (coeffs j r i)) coeffs (fun _ _ _ => rfl)
  change (finiteWords (n := n) f p cardK F.natDegree (F₁).natDegree D ζ).bind (fun B =>
    (MountedOwnerTraverse.traverse (fun j => leadingOnly hn f D ζ α (tp j))).bind (fun L' =>
      (denseBranchCRTAssemble f tp (fun j s i => some (normLeadingEntries (L' j) s i))).bind
        (fun a => some (⟨fun sb ij => decode (B sb ij),fun s i => φ (a s i)⟩ :
          MarkedOuterFrame.Entries K Ix Ix (NormLeadingRow n))))) = _
  rw [hW,Option.bind_some,hL,Option.bind_some,hℓ,Option.bind_some]
  have hOuter : MarkedOuterFrame.assembleDense f tp
      (fun j r i (k : Fin (F.natDegree+1)) => (φ ((inputs j).finite.finite r i)).coeff k.val)
      (fun j => normLeadingEntries (inputs j).leading) = some (c,ℓ) := by
    change (denseBranchCRTAssemble f tp (fun j r i => some (coeffs j r i))).bind
      (fun a => (denseBranchCRTAssemble f tp (fun j s i => some (normLeadingEntries (L j) s i))).bind
        (fun b => some (a,b))) = _
    rw [hc,Option.bind_some,hℓ,Option.bind_some]
  rw [MountedOwnerNormalize.assemble_eq,denseMaskDegree_exact,hf]
  unfold MarkedOuterFrame.assemble
  rw [hOuter]
  change some (⟨fun sb ij => decode (W sb ij),fun s i => φ (ℓ s i)⟩ :
    MarkedOuterFrame.Entries K Ix Ix (NormLeadingRow n)) =
    some ⟨fun r i => ∑ k : Fin (F.natDegree+1), C (φ (c r (i,k))) * X^k.val,fun s i => φ (ℓ s i)⟩
  have hsF : F.Splits := by rw [← hF]; exact hG.map ι
  have hd0 := Nat.zero_lt_one.trans hd
  have hc' (sb ij : Ix) (k : Fin (F.natDegree+1)) :
      φ (c sb (ij,k)) = (decode (W sb ij)).coeff k.val := by
    obtain ⟨hdC,hRead⟩ := crt_read f hf hv hm hs hd tp hprod _ c hc sb (ij,k)
    apply scalar_unique hsF hs hdC (decode_coeff_degree _ hd0 _)
    intro t ht
    obtain ⟨j,rfl⟩ := covers tp hprod t ht
    have H := Option.some.inj (hRead j)
    have H' := congrArg (fun z : K[X] => z.coeff k.val) (hInner j sb ij)
    rw [coeff_map] at H'
    exact H.symm.trans H'.symm
  have hFinite (sb ij : Ix) :
      decode (W sb ij) = ∑ k : Fin (F.natDegree+1), C (φ (c sb (ij,k))) * X^k.val := by
    simp only [hc']
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => C ((decode (W sb ij)).coeff j) * X^j)]
    have H := decode_degree (W sb ij) (by rw [FirstPairJets.second_degree hm hd]; exact hd0)
    have H' : (decode (W sb ij)).natDegree < F.natDegree+1 :=
      H.trans_le ((Nat.le_of_eq (FirstPairJets.second_degree hm hd)).trans (Nat.le_succ _))
    exact as_sum_range_C_mul_X_pow' (decode (W sb ij)) H'
  apply congrArg some
  exact congrArg (fun z => MarkedOuterFrame.Entries.mk z (fun s i => φ (ℓ s i)))
    (funext fun sb => funext (hFinite sb))

include hf hv hm hs hd hF hG hprod hcard in
/-- The new entry calls the identical original normalizer. Old success
is used only to compare the literal inputs, not rerun by the entry. -/
theorem run_exact (hObserved : OldObservation (p := p) (n := n) f hq hE fallback hn D ζ α tp inputs) (start : Fin m) :
    run F f p cardK D ζ hn α tp = MountedOwnerNormalize.run F f ζ tp inputs start := by
  have hRows (j : Fin m) : (inputs j).finite.rows = MountedFirstFrame.rows hn f D ζ (tp j) :=
    (old_parts (compatiblePolicy (p := p) (n := n) hq hE fallback) hn f D ζ α (tp j) tp (inputs j) (hObserved j)).2.2.1
  have hWidth := MountedFirstShared.first_width_gate hn f D ζ tp inputs start hRows
  unfold run MountedOwnerNormalize.run
  rw [hWidth]
  rw [denseMaskDegree_exact,hf]
  have H := assemble_exact f hf hv hm hs hd ι hF hG hq hE fallback hn D ζ α tp hprod cardK hcard inputs hObserved
  rw [FirstPairJets.second_degree hm hd] at H
  dsimp only
  rw [H]
  cases h : MountedOwnerNormalize.assemble f tp inputs <;> rfl

end FiniteJoin

end PrimeFieldFactorization.RiemannRoch.FirstPairAssembly
