module

public import FactorizationAlgebra.PoolingBlock
public import FactorizationAlgebra.PoolingSplitCertificate

@[expose] public section

open scoped BigOperators
open Polynomial

namespace PrimeFieldFactorization

/-- On an intrinsic prime-field equal-degree block, the guarded Newton
branch recovers the coefficient-value product, counted once per actual
monic irreducible factor of the block. The splitting field and factor set
are used only in the proof. Only the two native quotient representatives
are supplied to the coefficient stream. -/
theorem pooling_intrinsic_block_product {p d b : ℕ} [Fact p.Prime]
    (h θ a : (ZMod p)[X]) (hm : h.Monic) (hsep : h.Separable)
    (hpos : 0 < h.natDegree) (hbdeg : h.natDegree = b * d) (hb : b < p)
    (hdegree : ∀ f : (ZMod p)[X], f.Monic → Irreducible f → f ∣ h → f.natDegree = d)
    (k : ℕ)
    (hθ : AdjoinRoot.mk h θ * poolingOrbitDen h d = AdjoinRoot.root h ^ (d - 1))
    (ha : AdjoinRoot.mk h a = (poolingOrbit h d).coeff k) :
    ∃ s : Finset (ZMod p)[X], s.card = b ∧
      (∀ f, f ∈ s ↔ f.Monic ∧ Irreducible f ∧ f ∣ h) ∧
      (h = ∏ f ∈ s, f) ∧
      poolingNewtonProduct (poolingBlockMoment h θ a) b =
        ∏ f ∈ s, (X - C (f.coeff k)) := by
  classical
  obtain ⟨s, nodes, hne, hcount, hfac, hf, hnodes, hdisj, hsplit⟩ :=
    pooling_block_split_certificate h hm hsep.squarefree hpos hdegree
  let : Nonempty s := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hdpos : 0 < d := by
    by_contra! hzero
    simp [Nat.eq_zero_of_le_zero hzero] at hbdeg
    omega
  have hcard : Fintype.card s = b :=
    Nat.eq_of_mul_eq_mul_right hdpos (hcount.symm.trans hbdeg)
  have hsprod : h = ∏ f ∈ s, f := hfac.trans (Finset.prod_attach s id)
  have hout := pooling_block_product_of_factorization
    (algebraMap (ZMod p) h.SplittingField) h θ a hm
    (fun f : s => f.val) nodes hfac
    (fun i => (hf i).1) (fun i => (hf i).2.1) (fun i => (hf i).2.2)
    hnodes hdisj hsplit k hθ ha (hcard.symm ▸ hb)
  rw [hcard] at hout
  refine ⟨s, (Fintype.card_coe s).symm.trans hcard, ?_, hsprod, ?_⟩
  · intro f
    constructor
    · intro hmem
      exact ⟨(hf ⟨f, hmem⟩).1, (hf ⟨f, hmem⟩).2.1,
        hsprod.symm ▸ Finset.dvd_prod_of_mem id hmem⟩
    · rintro ⟨hfm, hfi, hfd⟩
      rw [hsprod] at hfd
      obtain ⟨g, hg, hdvd⟩ := hfi.prime.exists_mem_finset_dvd hfd
      have hg' := hf ⟨g, hg⟩
      have he := eq_of_monic_of_associated hfm hg'.1 (hfi.associated_of_dvd hg'.2.1 hdvd)
      exact he ▸ hg
  · exact hout.trans (Finset.prod_attach s (fun f => X - C (f.coeff k)))

end PrimeFieldFactorization
