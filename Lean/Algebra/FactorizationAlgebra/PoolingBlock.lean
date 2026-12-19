module

public import FactorizationAlgebra.PoolingOrbit
public import FactorizationAlgebra.PoolingNewton

@[expose] public section

open scoped BigOperators
open Polynomial

namespace PrimeFieldFactorization

/-- The actual prime-field remainder coefficient stream for one orbit
coefficient. The implementation uses polynomial operations and does not
consult the proof-only split-root certificate. -/
noncomputable def poolingBlockMoment {p : ℕ} [Fact p.Prime]
    (h θ a : (ZMod p)[X]) (j : ℕ) : ZMod p :=
  (((θ * a ^ j) * h.derivative) %ₘ h).coeff (h.natDegree - 1)

/-- The retained-driver Newton branch computes the monic product of the
actual component coefficient values, including repeats. The component
indices, factors, and disjoint splitting certificate are proof-only. -/
theorem pooling_block_product {p d : ℕ} [Fact p.Prime]
    {L I : Type*} [Field L] [DecidableEq L] [Fintype I] [Nonempty I]
    (φ : ZMod p →+* L)
    (h θ a : (ZMod p)[X]) (hm : h.Monic)
    (f : I → (ZMod p)[X]) (nodes : I → Finset L)
    (hfm : ∀ i, (f i).Monic) (hfi : ∀ i, Irreducible (f i))
    (hfdiv : ∀ i, f i ∣ h) (hd : ∀ i, (f i).natDegree = d)
    (hne : ∀ i, (nodes i).Nonempty)
    (hdisj : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint nodes)
    (hs : ∀ i, (f i).map φ = poolingNodal (nodes i))
    (hblock : h.map φ = poolingNodal (Finset.univ.disjiUnion nodes hdisj))
    (k : ℕ)
    (hθ : AdjoinRoot.mk h θ * poolingOrbitDen h d = AdjoinRoot.root h ^ (d - 1))
    (ha : AdjoinRoot.mk h a = (poolingOrbit h d).coeff k)
    (hb : Fintype.card I < p) :
    poolingNewtonProduct (poolingBlockMoment h θ a) (Fintype.card I) =
      ∏ i : I, (X - C ((f i).coeff k)) := by
  have hc (i : I) (x : L) (hx : x ∈ nodes i) :=
    poolingOrbit_representative_contracts φ h (f i) θ a (hfm i) (hfi i) (hfdiv i)
      (nodes i) (hs i) k hx (by rwa [hd i]) (by rwa [hd i])
  apply pooling_newton_recovers_product (fun i => (f i).coeff k) _ rfl hb
  intro j _ _
  exact pooling_weighted_moment φ Finset.univ Finset.univ_nonempty nodes hdisj
    (fun i _ => hne i) h θ a hm hblock (fun i => (f i).coeff k)
    (fun i _ x hx => (hc i x hx).1) (fun i _ x hx => (hc i x hx).2) j

/-- A factorization certificate needs only the splitting of the individual
components and their disjointness. It does not need to supply a separate
identity for the union or a list of divisibility proofs. -/
theorem pooling_block_product_of_factorization {p d : ℕ} [Fact p.Prime]
    {L I : Type*} [Field L] [DecidableEq L] [Fintype I] [Nonempty I]
    (φ : ZMod p →+* L)
    (h θ a : (ZMod p)[X]) (hm : h.Monic)
    (f : I → (ZMod p)[X]) (nodes : I → Finset L)
    (hfac : h = ∏ i : I, f i)
    (hfm : ∀ i, (f i).Monic) (hfi : ∀ i, Irreducible (f i))
    (hd : ∀ i, (f i).natDegree = d)
    (hne : ∀ i, (nodes i).Nonempty)
    (hdisj : (↑(Finset.univ : Finset I) : Set I).PairwiseDisjoint nodes)
    (hs : ∀ i, (f i).map φ = poolingNodal (nodes i))
    (k : ℕ)
    (hθ : AdjoinRoot.mk h θ * poolingOrbitDen h d = AdjoinRoot.root h ^ (d - 1))
    (ha : AdjoinRoot.mk h a = (poolingOrbit h d).coeff k)
    (hb : Fintype.card I < p) :
    poolingNewtonProduct (poolingBlockMoment h θ a) (Fintype.card I) =
      ∏ i : I, (X - C ((f i).coeff k)) := by
  have hfdiv (i : I) : f i ∣ h := by
    rw [hfac]
    exact Finset.dvd_prod_of_mem f (Finset.mem_univ i)
  have hblock : h.map φ = poolingNodal (Finset.univ.disjiUnion nodes hdisj) := by
    rw [hfac, Polynomial.map_prod, poolingNodal, Finset.prod_disjiUnion]
    exact Finset.prod_congr rfl fun i _ => hs i
  exact pooling_block_product φ h θ a hm f nodes hfm hfi hfdiv hd hne hdisj hs
    hblock k hθ ha hb

end PrimeFieldFactorization
