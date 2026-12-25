import FactorizationAlgebra.RetainedPrimaryPairWindow
import RetainedPrimaryPacketF7Q5

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryPairWindowF7Q5

noncomputable section

open PrimaryPacketF7Q5 (packet first source native exact_order)
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (Nat.Prime (4+1)) := ⟨by decide⟩
local notation "k" => ZMod 7
local notation "B" => PrimaryPacket.Base packet
local notation "K₂" => PrimaryFirstWindow.Coefficient first
local notation "F₂" => PrimaryFirstWindow.polynomial first
local instance : DecidableEq K₂ := Classical.decEq _
local instance : Fintype K₂ := Fintype.ofFinite _

def row : DenseMaskRow k 6 := fun i => source.coeff i.val

theorem row_exact : denseCertificatePolynomial row = first.original.source := by
  change denseCertificatePolynomial row = source
  have hd : source.natDegree = 5 := first.original.degree
  ext i
  rw [denseCertificatePolynomial_coeff]
  by_cases hi : i < 6
  · simp [denseCertificateRead, row, hi]
  · rw [denseCertificateRead, dite_eq_right hi]
    symm
    apply coeff_eq_zero_of_natDegree_lt
    omega

def labels : Fin 5 → B := fun i => algebraMap k B (native i)

theorem labels_exact : first.original.source.map (algebraMap k B) =
    ∏ j, (X-C (labels j)) := by
  change source.map (algebraMap k B) = _
  simp [source, labels, Polynomial.map_prod, Polynomial.map_sub]

private theorem order_gt : 1 < orderOf (7 : ZMod (4+1)) := by
  rw [exact_order]
  decide

/-- Total proof-side fallback. It does not choose the native first
phase's literal root on the admitted prime-field scalars. -/
private def reference : RetainedScalarRootPort K₂ 5 := by
  classical
  refine ⟨fun c => if h : ∃ b : K₂, b^5 = c then some h.choose else none, ?_, ?_⟩
  · intro c b h
    split at h <;> rename_i hh
    · rw [← Option.some.inj h]
      exact hh.choose_spec
    · cases h
  · intro c _ h
    exact ⟨h.choose, dite_eq_left h⟩

private def policy : RetainedScalarRootPort K₂ 5 :=
  FirstPairAssembly.compatiblePolicy (p := 7) (n := 4) (by decide) order_gt reference

def actualChart : MountedOwnerLoop.Chart K₂ 4 6 5 :=
  PrimaryPairWindow.firstChart first row labels 0 order_gt reference

def FirstExact (r : MountedOwnerLoop.Reply K₂ 4 6 5) : Prop :=
  let _ : Fact (Irreducible (coverKummerPolynomial F₂ 5)) := ⟨PrimaryFirstWindow.cover_irreducible first⟩
  let _ : FiniteDimensional (RatFunc K₂) (CoverFunctionField F₂ 5) :=
    (AdjoinRoot.powerBasis (PrimaryFirstWindow.cover_irreducible first).ne_zero).finite
  let _ : IsGalois (RatFunc K₂) (CoverFunctionField F₂ 5) :=
    (coverKummer_galois_degree F₂ (Nat.succ_ne_zero 4)
      (PrimaryFirstWindow.cover_irreducible first) _ (PrimaryFirstWindow.zeta_primitive first)).1
  MountedFirstIssued.Exact (PrimaryFirstWindow.chart first) (PrimaryFirstWindow.separable first)
    (PrimaryFirstWindow.zeta_primitive first).neZero'.out policy (PrimaryFirstOwners.owner first labels)
    (PrimaryFirstOwners.owner_product first labels labels_exact) (by decide : Nat.Prime 5)
    (PrimaryFirstOwners.ownerEquiv first labels labels_exact) r

/-- The actual optimized first receiver returns the original marked
split or exact sealed banks. This does not select either outcome or
claim that the next window is entered. -/
theorem actual_optimized_route :
    ∃ r, FirstPairReceive.run actualChart 7 (PrimaryPairWindow.cardWord 7 4) = some r ∧ FirstExact r := by
  have hrow : denseCertificatePolynomial (PrimaryWindowChart.nativeWord first 2 row) = F₂ :=
    PrimaryWindowChart.nativeWord_exact first 2 row row_exact
  obtain ⟨r,hOld,hExact⟩ := PrimaryFirstOwners.first_issued first labels policy
    (PrimaryWindowChart.nativeWord first 2 row) hrow (by decide) labels_exact (0 : Fin 5)
  have hNew := PrimaryPairWindow.first_exact first row labels (0 : Fin 5) order_gt reference
    row_exact (by decide) labels_exact
  change MountedOwnerLoop.first actualChart = some r at hOld
  change FirstPairReceive.run actualChart 7 (PrimaryPairWindow.cardWord 7 4) =
    MountedOwnerLoop.first actualChart at hNew
  exact ⟨r,hNew.trans hOld,hExact⟩

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPairWindowF7Q5
