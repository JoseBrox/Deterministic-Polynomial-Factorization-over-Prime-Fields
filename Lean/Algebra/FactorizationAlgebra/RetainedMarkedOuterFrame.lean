module

public import FactorizationAlgebra.RetainedMarkedWidthGate

/-! Outer CRT assembly of finite and normalized leading frame entries.
The outer and inner polynomial variables are distinct: specialization
changes only the coefficients of the inner polynomial. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace MarkedOuterFrame

variable {K : Type} [Field K] [DecidableEq K]
variable {Marks R I S : Type} [Fintype Marks] [DecidableEq Marks]
variable [Fintype R] [Fintype I] [Fintype S] {v u : ℕ}

/-- The two dense tables keep the original outer order and each inner
coefficient slot. No polynomial object is needed by this assembler. -/
def assembleDense (f : DenseMaskRow K v) (tp : Marks → K)
    (read : Marks → R → I → Fin u → K) (leading : Marks → S → I → K) :
    Option ((R → I × Fin u → DenseMaskRow K v) × (S → I → DenseMaskRow K v)) := do
  let c ← denseBranchCRTAssemble f tp
    (fun j r (i : I × Fin u) => some (read j r i.1 i.2))
  let l ← denseBranchCRTAssemble f tp (fun j s i => some (leading j s i))
  return (c,l)

noncomputable section

structure Entries (K R I S : Type) [Semiring K] where
  finite : R → I → Polynomial K[X]
  leading : S → I → K[X]

def assemble (f : DenseMaskRow K v) (tp : Marks → K)
    (finite : Marks → R → I → Polynomial K) (leading : Marks → S → I → K)
    (u : ℕ) : Option (Entries K R I S) := do
  let (c,l) ← assembleDense f tp (fun j r i (k : Fin u) => (finite j r i).coeff k.val) leading
  return ⟨fun r i => ∑ k : Fin u,
    C (denseCertificatePolynomial (c r (i,k))) * X^k.val,
    fun s i => denseCertificatePolynomial (l s i)⟩

theorem assemble_exact {F : K[X]} (f : DenseMaskRow K v)
    (hf : denseCertificatePolynomial f = F) (hv : 1 < v) (hm : F.Monic)
    (hs : F.Separable) (tp : Marks → K) (hprod : F = ∏ j, (X - C (tp j)))
    (finite : Marks → R → I → Polynomial K) (leading : Marks → S → I → K)
    (hu : ∀ j r i, (finite j r i).natDegree < u) :
    ∃ out, assemble f tp finite leading u = some out ∧
      (∀ j r i, (out.finite r i).map (evalRingHom (tp j)) = finite j r i) ∧
      (∀ j s i, (out.leading s i).eval (tp j) = leading j s i) := by
  obtain ⟨c, hc, hce⟩ := denseBranchCRTAssemble_exact f hf hv hm hs tp hprod
    (fun j r (i : I × Fin u) => some ((finite j r i.1).coeff i.2.val))
    (fun j r (i : I × Fin u) => (finite j r i.1).coeff i.2.val) (fun _ _ _ => rfl)
  obtain ⟨l, hl, hle⟩ := denseBranchCRTAssemble_exact f hf hv hm hs tp hprod
    (fun j s i => some (leading j s i)) leading (fun _ _ _ => rfl)
  have hinj : Function.Injective tp :=
    Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  have cf (j : Marks) (r : R) (i : I) (k : Fin u) :
      (denseCertificatePolynomial (c r (i,k))).eval (tp j) = (finite j r i).coeff k.val := by
    rw [hce]
    exact normCRT_assemble_eval F tp hprod hinj (fun j => (finite j r i).coeff k.val) j
  let out : Entries K R I S := ⟨fun r i => ∑ k : Fin u,
    C (denseCertificatePolynomial (c r (i,k))) * X^k.val,
    fun s i => denseCertificatePolynomial (l s i)⟩
  refine ⟨out, by simp [assemble, assembleDense, hc, hl, out], ?_, ?_⟩
  · intro j r i
    change (∑ k : Fin u, C (denseCertificatePolynomial (c r (i,k))) * X^k.val).map
      (evalRingHom (tp j)) = _
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X]
    change (∑ k : Fin u, C ((denseCertificatePolynomial (c r (i,k))).eval (tp j)) *
      X^k.val) = _
    simp only [cf]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => C ((finite j r i).coeff k) * X^k)]
    exact ((finite j r i).as_sum_range_C_mul_X_pow' (hu j r i)).symm
  · intro j s i
    change (denseCertificatePolynomial (l s i)).eval (tp j) = _
    rw [hle]
    exact normCRT_assemble_eval F tp hprod hinj (fun j => leading j s i) j

section OriginalRows

variable {F : K[X]} {n d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable)
variable (tp : Marks → K) (hp : (n+1).Prime)
variable {U : ↑F.roots.toFinset → SplitCoverDivisor F (n+1)} (row : ∀ i : ↑F.roots.toFinset, PostFirstNormRows D hs tp (U i))

set_option maxHeartbeats 1500000 in
/-- The uniform reply from the actual width gate, not a new
caller-supplied equality of width profiles, is enough to package
the literal finite and normalized leading frames. The original
per-mark prepared norm rows remain inputs. -/
theorem prepare_uniform_exact (f : DenseMaskRow K v)
    (hf : denseCertificatePolynomial f = F) (hv : 1 < v) (hsp : F.Splits)
    (start : ↑F.roots.toFinset)
    (common : (Fin (n+1) × Fin (n+1)) → ℕ)
    (hgate : MarkedWidthGate.run f (fun j : ↑F.roots.toFinset => j.val)
      (fun j => (row j).width) start = some (.uniform common)) :
    ∃ fr : PostFirstMarkedFrames D hs tp hp U,
      fr.row = row ∧ fr.width = common ∧
      assemble f (fun j : ↑F.roots.toFinset => j.val)
        (fun j => postFirstN4FiniteFrame D hs tp hp (row j))
        (fun j => normLeadingEntries (postFirstN4LeadingFrame D hs tp (row j)))
        (F.natDegree + 1) = some ⟨fr.finite, fr.leading⟩ := by
  have hprod : F = ∏ j : ↑F.roots.toFinset, (X - C j.val) := by
    rw [Finset.prod_coe_sort F.roots.toFinset (fun t => X - C t)]
    change F = (F.roots.toFinset.val.map (fun t => X - C t)).prod
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_roots hs)]
    exact hsp.eq_prod_roots_of_monic D.monic
  obtain ⟨out, hg, he⟩ := MarkedWidthGate.run_exact f hf hv D.monic hsp hs
    (fun j : ↑F.roots.toFinset => j.val) hprod (fun j => (row j).width) start
  have H : out = .uniform common := Option.some.inj (hg.symm.trans hgate)
  rw [H] at he
  let finite := fun j : ↑F.roots.toFinset => postFirstN4FiniteFrame D hs tp hp (row j)
  let leading := fun j : ↑F.roots.toFinset => normLeadingEntries (postFirstN4LeadingFrame D hs tp (row j))
  have hcut (j : ↑F.roots.toFinset) (r i : (Fin (n+1) × Fin (n+1))) : (finite j r i).natDegree < F.natDegree + 1 := by
    apply Nat.lt_succ_of_le
    apply Polynomial.natDegree_le_natDegree
    exact (branchSourceCRTFrame_degree tp (row j).source hp hs D.zeta D.zeta_pow_eq_one
      (postFirstN4Pack D hs tp (row j)) D.monic r i).le
  obtain ⟨entries, ha, hc, hl⟩ := assemble_exact f hf hv D.monic hs
    (fun j : ↑F.roots.toFinset => j.val) hprod finite leading hcut
  refine ⟨⟨common, row, entries.finite, entries.leading, he.2, hc, hl⟩, rfl, rfl, ?_⟩
  cases entries
  exact ha

end OriginalRows

end
end MarkedOuterFrame
end PrimeFieldFactorization.RiemannRoch
