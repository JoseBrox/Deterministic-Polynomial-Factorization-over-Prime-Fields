module

public import FactorizationAlgebra.RetainedMarkedOuterFrame
public import FactorizationAlgebra.RetainedDenseReducedN4Leading
public import FactorizationAlgebra.RetainedDenseN4WrapIssued

/-! Pool the actual mounted owners, not a second production of their
inner frames. The outer CRT sees each literal inner coefficient slot
at the original owner label. Only equal width profiles enter the
one shared marked normalizer. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedOwnerNormalize

variable {K : Type} [Field K] [DecidableEq K]
variable {Owners : Type} [Fintype Owners] [DecidableEq Owners]
variable {n m s : ℕ}
local notation "Q" => (n+1)
local notation "Sh" => Fin Q
local notation "Ix" => (Sh × Sh)
local notation "YIdx" => N2KernelIndex Q
local notation "SIdx" => NormLeadingRow n
local notation "φ" => denseCertificatePolynomial

def profile (inputs : Owners → DenseReducedN4Leading.Input K Q m s) (j : Owners) (i : Ix) : ℕ :=
  (inputs j |>.finite.rows i.2 i.1).2

/-- At each owner this is already the *inner* CRT coefficient word.
The one outer CRT uses these coefficients and the mounted leading
entries directly, retaining both distinct polynomial variables. -/
def assembleWords (f : DenseMaskRow K s) (owner : Owners → K)
    (inputs : Owners → DenseReducedN4Leading.Input K Q m s) :=
  MarkedOuterFrame.assembleDense f owner
    (fun j r i (k : Fin (denseMaskDegree f+1)) => denseCertificateRead ((inputs j).finite.finite r i) k.val)
    (fun j => normLeadingEntries (inputs j).leading)

omit [DecidableEq K] [Fintype Owners] [DecidableEq Owners] in
theorem innerSlot_exact (inputs : Owners → DenseReducedN4Leading.Input K Q m s)
    (j : Owners) (r i : Ix) (k : ℕ) :
    denseCertificateRead ((inputs j).finite.finite r i) k =
      (φ ((inputs j).finite.finite r i)).coeff k :=
  (denseCertificatePolynomial_coeff _ _).symm

noncomputable section

/-- Interpret the actual returned dense outer tables for the
existing polynomial-reference normalizer. No semantic inner row is
constructed by this decoder. -/
def assemble (f : DenseMaskRow K s) (owner : Owners → K)
    (inputs : Owners → DenseReducedN4Leading.Input K Q m s) :
    Option (MarkedOuterFrame.Entries K Ix Ix SIdx) :=
  (assembleWords f owner inputs).map fun (c,l) =>
    ⟨fun r i => ∑ k : Fin (denseMaskDegree f+1), C (φ (c r (i,k))) * X^k.val,
      fun a i => φ (l a i)⟩

omit [DecidableEq Owners] in
theorem assemble_eq (f : DenseMaskRow K s) (owner : Owners → K)
    (inputs : Owners → DenseReducedN4Leading.Input K Q m s) :
    assemble f owner inputs =
      MarkedOuterFrame.assemble f owner (fun j r i => φ ((inputs j).finite.finite r i))
        (fun j => normLeadingEntries (inputs j).leading) (denseMaskDegree f+1) := by
  unfold assemble assembleWords MarkedOuterFrame.assemble
  simp_rw [innerSlot_exact inputs]
  cases MarkedOuterFrame.assembleDense f owner
    (fun j r i (k : Fin (denseMaskDegree f+1)) => (φ ((inputs j).finite.finite r i)).coeff k.val)
    (fun j => normLeadingEntries (inputs j).leading) <;> rfl

theorem assemble_exact {F : K[X]} (f : DenseMaskRow K s) (hf : φ f = F)
    (hv : 1 < s) (hm : F.Monic) (hs : F.Separable) (owner : Owners → K)
    (hprod : F = ∏ j, (X-C (owner j)))
    (inputs : Owners → DenseReducedN4Leading.Input K Q m s)
    (hcut : ∀ j r i, (φ ((inputs j).finite.finite r i)).natDegree ≤ F.natDegree) :
    ∃ entries, assemble f owner inputs = some entries ∧
      (∀ j r i, (entries.finite r i).map (evalRingHom (owner j)) =
        φ ((inputs j).finite.finite r i)) ∧
      (∀ j a i, (entries.leading a i).eval (owner j) = normLeadingEntries (inputs j).leading a i) := by
  rw [assemble_eq,denseMaskDegree_exact,hf]
  exact MarkedOuterFrame.assemble_exact f hf hv hm hs owner hprod _ _
    (fun j r i => Nat.lt_succ_of_le (hcut j r i))

abbrev Size (n : ℕ) (width : (Fin (n+1) × Fin (n+1)) → ℕ) (F : K[X]) :=
  BoundedNormSize (J := N2KernelIndex (n+1)) (R := Fin (n+1) × Fin (n+1))
    (S := NormLeadingRow n) width F.natDegree

inductive Reply (K : Type) [Field K] (n : ℕ) (F : K[X]) where
  | widthSplit (word left right : K[X])
  | normalized (width : (Fin (n+1) × Fin (n+1)) → ℕ)
      (entries : MarkedOuterFrame.Entries K (Fin (n+1) × Fin (n+1)) (Fin (n+1) × Fin (n+1)) (NormLeadingRow n))
      (reply : MarkedBoundedReply K (Size n width F))

def run (F : K[X]) (f : DenseMaskRow K s) (ζ : K) (owner : Owners → K)
    (inputs : Owners → DenseReducedN4Leading.Input K Q m s) (start : Owners) :
    Option (Reply K n F) := do
  let gate ← MarkedWidthGate.run f owner (profile inputs) start
  match gate with
  | .split a g c => some (.widthSplit a g c)
  | .uniform width =>
    let entries ← assemble f owner inputs
    let out := runMarkedBoundedNormalize width F entries.finite
      (fun r j => C (n2KernelCols ζ r j)) entries.leading (fun a => C (normLeadingTarget a))
    pure (.normalized width entries out)

omit [DecidableEq Owners] in
/-- A split at the actual width gate does not assemble or normalize. -/
theorem run_width_split (F : K[X]) (f : DenseMaskRow K s) (ζ : K) (owner : Owners → K)
    (inputs : Owners → DenseReducedN4Leading.Input K Q m s) (start : Owners)
    (a g c : K[X]) (h : MarkedWidthGate.run f owner (profile inputs) start = some (.split a g c)) :
    run F f ζ owner inputs start = some (.widthSplit a g c) := by
  rw [run,h]
  rfl

omit [DecidableEq Owners] in
/-- The uniform branch consumes the one observed outer table in the
original marked normalizer, not one solve per specialized frame. -/
theorem run_uniform_read (F : K[X]) (f : DenseMaskRow K s) (ζ : K) (owner : Owners → K)
    (inputs : Owners → DenseReducedN4Leading.Input K Q m s) (start : Owners)
    (w : Ix → ℕ) (entries : MarkedOuterFrame.Entries K Ix Ix SIdx)
    (hGate : MarkedWidthGate.run f owner (profile inputs) start = some (.uniform w))
    (hEntries : assemble f owner inputs = some entries) :
    run F f ζ owner inputs start = some (.normalized w entries
      (runMarkedBoundedNormalize w F entries.finite (fun r j => C (n2KernelCols ζ r j))
        entries.leading (fun a => C (normLeadingTarget a)))) := by
  rw [run,hGate]
  change (assemble f owner inputs).bind _ = _
  rw [hEntries]
  rfl

/-- Read the original field word on one owner's label, directly from
the one selected shared vector. This is not a new scalar solve. -/
def readWord (width : Ix → ℕ) (F : K[X]) (v : Fin (Size n width F) → K[X]) (t : K) :
    DenseN4Wrap.Word YIdx width F :=
  boundedNormUnpack (J := YIdx) (R := Ix) (S := SIdx) width F (fun a => (v a).eval t)

omit [DecidableEq K] in
theorem readWord_project (width : Ix → ℕ) (F : K[X]) (v : Fin (Size n width F) → K[X]) (t : K) :
    markedBoundedReadbackAt (J := YIdx) (R := Ix) (S := SIdx) width F v t =
      (boundedNormT width F (readWord width F v t),boundedNormY width F (readWord width F v t)) := rfl

section Geometry

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (tp : Fin m → K) (hp : (n+1).Prime)
variable {U : ↑F.roots.toFinset → SplitCoverDivisor F (n+1)}
variable (row : ∀ i : ↑F.roots.toFinset, PostFirstNormRows D hs tp (U i))

/-- The gate's actual width split, both genuine normalization split
branches, and an empty shared kernel are all different outcomes.
Only the selected branch exposes field words at the owner labels. -/
def Exact (owner : Owners → K) (inputs : Owners → DenseReducedN4Leading.Input K Q m s) (start : Owners) :
    Reply K n F → Prop
  | .widthSplit a g c => MarkedWidthGate.Exact F owner (profile inputs) start (.split a g c)
  | .normalized w entries out =>
    (∀ i, profile inputs i = w) ∧
    (∃ fr : PostFirstMarkedFrames D hs tp hp U,
      fr.row = row ∧ fr.width = w ∧ fr.finite = entries.finite ∧ fr.leading = entries.leading) ∧
    match out with
    | .rank _ _ a g c _ => MarkedOriginalSplit F a g c
    | .homogenizer _ a g c _ => MarkedOriginalSplit F a g c
    | .empty _ => ∀ i : ↑F.roots.toFinset, postFirstBoundedSelected D hs tp hp (row i) = none
    | .selected _ v _ => ∀ i : ↑F.roots.toFinset,
        postFirstBoundedSelected D hs tp hp (row i) =
          some (boundedNormT w F (readWord w F v i.val),boundedNormY w F (readWord w F v i.val))

set_option maxHeartbeats 2300000 in
/-- Only already admitted owners enter this caller. The given
equivalence certifies their exact original labels; it is not used to
enumerate or reorder them at runtime. The proof-only norm frames
observe the same two dense tables that enter one shared normalizer. -/
theorem mountedOwnerNormalize_exact (f : DenseMaskRow K s)
    (hf : φ f = F) (hv : 1 < s) (hn : F ≠ 1) (hsp : F.Splits)
    (owner : Owners → K) (e : ↑F.roots.toFinset ≃ Owners) (he : ∀ i : ↑F.roots.toFinset, owner (e i) = i.val)
    (inputs : Owners → DenseReducedN4Leading.Input K Q m s) (start : Owners)
    (hw : ∀ (i : ↑F.roots.toFinset) a, (row i).width a = profile inputs (e i) a)
    (hfinite : ∀ (i : ↑F.roots.toFinset) r a, φ ((inputs (e i)).finite.finite r a) =
      postFirstN4FiniteFrame D hs tp hp (row i) r a)
    (hlead : ∀ i : ↑F.roots.toFinset, (inputs (e i)).leading = postFirstN4LeadingFrame D hs tp (row i)) :
    ∃ out, run F f D.zeta owner inputs start = some out ∧ Exact D hs tp hp row owner inputs start out := by
  have hrootProd : F = ∏ j : ↑F.roots.toFinset, (X-C j.val) := by
    rw [Finset.prod_coe_sort F.roots.toFinset (fun t => X - C t)]
    change F = (F.roots.toFinset.val.map (fun t => X - C t)).prod
    rw [Multiset.toFinset_val,Multiset.dedup_eq_self.mpr (nodup_roots hs)]
    exact hsp.eq_prod_roots_of_monic D.monic
  have hOwnerProd : F = ∏ j, (X-C (owner j)) := hrootProd.trans
    (Fintype.prod_equiv e _ _ fun i => by rw [he i])
  obtain ⟨gate,hGate,hGE⟩ :=
    MarkedWidthGate.run_exact f hf hv D.monic hsp hs owner hOwnerProd (profile inputs) start
  cases gate with
  | split a g c =>
    exact ⟨.widthSplit a g c,run_width_split F f D.zeta owner inputs start a g c hGate,hGE⟩
  | uniform w =>
    have hcut (j : Owners) (r a : Ix) : (φ ((inputs j).finite.finite r a)).natDegree ≤ F.natDegree := by
      obtain ⟨i,rfl⟩ := e.surjective j
      rw [hfinite]
      exact Polynomial.natDegree_le_natDegree
        (branchSourceCRTFrame_degree tp (row i).source hp hs D.zeta D.zeta_pow_eq_one
          (postFirstN4Pack D hs tp (row i)) D.monic r a).le
    obtain ⟨entries,hEntries,hEF,hEL⟩ := assemble_exact f hf hv D.monic hs owner hOwnerProd inputs hcut
    let fr : PostFirstMarkedFrames D hs tp hp U := {
      width := w
      row := row
      finite := entries.finite
      leading := entries.leading
      exactWidth := fun i => (funext (hw i)).trans (hGE.2 (e i))
      exactFinite := fun i r a => ((by rw [← he i]; exact hEF (e i) r a) :
        (entries.finite r a).map (evalRingHom i.val) = φ ((inputs (e i)).finite.finite r a)).trans (hfinite i r a)
      exactLeading := fun i r a => by
        have h := hEL (e i) r a
        rwa [he i,hlead i] at h }
    let b := runMarkedBoundedNormalize w F entries.finite
      (fun r j => C (n2KernelCols D.zeta r j)) entries.leading (fun a => C (normLeadingTarget a))
    have HB : MarkedBoundedExact w F entries.finite (fun r j => C (n2KernelCols D.zeta r j))
        entries.leading (fun a => C (normLeadingTarget a)) b :=
      runMarkedBoundedNormalize_exact w F D.monic hn hsp hs entries.finite _ _ _
    have hScalar (i : ↑F.roots.toFinset) :
        solveBoundedNormRelation w F (fun r a => (entries.finite r a).map (evalRingHom i.val))
          (n2KernelCols D.zeta) (fun r a => (entries.leading r a).eval i.val) normLeadingTarget =
        postFirstBoundedSelected D hs tp hp (row i) := by
      unfold postFirstBoundedSelected
      rw [show (row i).width = w from fr.exactWidth i,funext (fun r => funext (fr.exactFinite i r)),
        funext (fun r => funext (fr.exactLeading i r))]
    have hRoot (i : ↑F.roots.toFinset) : F.eval i.val = 0 :=
      (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)
    refine ⟨.normalized w entries b,run_uniform_read F f D.zeta owner inputs start w entries hGate hEntries,
      hGE.2,⟨fr,rfl,rfl,rfl,rfl⟩,?_⟩
    · cases hB : b with
      | rank r a t g c checks =>
        rw [hB] at HB
        exact HB.2
      | homogenizer a t g c checks =>
        rw [hB] at HB
        exact HB.2
      | empty checks =>
        rw [hB] at HB
        intro i
        have H := HB.2 i.val (hRoot i)
        simpa only [eval_C,hScalar i] using H
      | selected j v checks =>
        rw [hB] at HB
        intro i
        have H := HB.2.2 i.val (hRoot i)
        simpa only [eval_C,hScalar i,readWord_project] using H

end Geometry

end

end PrimeFieldFactorization.RiemannRoch.MountedOwnerNormalize
