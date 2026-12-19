module
public import FactorizationAlgebra.BerlekampNativeMomentTables
public import FactorizationAlgebra.NativePivotDiscovery

@[expose] public section

namespace PrimeFieldFactorization
open Polynomial
open scoped BigOperators

namespace NativeFrobenius
open ExactMonic

def read {K : Type*} [Zero K] {d : ℕ} (a : Vector K d) (i : ℕ) : K :=
  if hi : i < d then a[i] else 0

def pack {K : Type*} (d : ℕ) (a : ℕ → K) : Vector K d :=
  Vector.ofFn fun i => a i

theorem read_pack {K : Type*} [Zero K] (d : ℕ) (a : ℕ → K) {i : ℕ} (hi : i < d) :
    read (pack d a) i = a i := by
  simp [read, pack, hi]

/-- Materialize after each high-coefficient cancellation. Reading a finished
row never recursively recomputes prior cancellation stages. -/
def reducePacked {K : Type*} [CommRing K] (d : ℕ) (f : ℕ → K) :
    (c : ℕ) → Vector K (d+c) → Vector K d
  | 0, a => a
  | c+1, a => reducePacked d f c (pack (d+c) (cancel f c (d+c) (read a)))

theorem reducePacked_pack {K : Type*} [CommRing K] (d : ℕ) (f : ℕ → K)
    (c : ℕ) (a : ℕ → K) :
    reducePacked d f c (pack (d+c) a) = pack d (reduce d f c a) := by
  induction c generalizing a with
  | zero => rfl
  | succ c ih =>
    rw [reducePacked, reduce]
    convert ih (cancel f c (d+c) a) using 2
    ext i hi
    simp only [pack, Vector.getElem_ofFn, cancel]
    have h₁ : i < d+(c+1) := by omega
    simp [read, h₁]

def xCoeffs {K : Type*} [Zero K] [One K] (i : ℕ) : K :=
  if i = 1 then 1 else 0

def reducedX {K : Type*} [CommRing K] (d : ℕ) (f : ℕ → K) : Vector K d :=
  reducePacked d f 2 (pack (d+2) xCoeffs)

def mul {K : Type*} [CommRing K] {d : ℕ} (f : ℕ → K)
    (a b : Vector K d) : Vector K d :=
  reducePacked d f d (pack (d+d) (productCoeffs d (read a) (read b)))

def one {K : Type*} [Zero K] [One K] (d : ℕ) : Vector K d := pack d oneCoeffs

def primePower {K : Type*} [CommRing K] (d : ℕ) (f : ℕ → K) (p : ℕ) :
    Vector K d :=
  binaryPowerWith (one d) (reducedX d f) (mul f) p

def powers {K : Type*} [CommRing K] {d : ℕ} (f : ℕ → K) (z : Vector K d) :
    (m : ℕ) → Vector (Vector K d) (m+1)
  | 0 => #v[one d]
  | m+1 =>
      let prev := powers f z m
      prev.push (mul f prev[m] z)

/-- Column-major explicit scalar storage for the Frobenius-minus-identity matrix.
    Width is a represented dimension, never inferred from hidden factors. -/
def columns {K : Type*} [CommRing K] (d : ℕ) (f : ℕ → K) (p : ℕ) :
    Vector (Vector K d) d :=
  let q := powers f (primePower d f p) d
  Vector.ofFn fun j => Vector.ofFn fun i =>
    (q[j.val]'(by omega))[i.val]'(i.isLt) - (if i = j then 1 else 0)

def matrix {K : Type*} [CommRing K] (d : ℕ) (f : ℕ → K) (p : ℕ) :
    Matrix (Fin d) (Fin d) K :=
  let c := columns d f p
  Matrix.of fun i j => (c.get j).get i

noncomputable def image {K : Type*} [Field K] (h : K[X])
    (a : Vector K h.natDegree) : AdjoinRoot h :=
  AdjoinRoot.mk h (poly h.natDegree (read a))

theorem image_pack {K : Type*} [Field K] (h : K[X]) (a : ℕ → K) :
    image h (pack h.natDegree a) = AdjoinRoot.mk h (poly h.natDegree a) := by
  unfold image
  congr 1
  ext i
  simp only [coeff_poly]
  by_cases hi : i < h.natDegree
  · simp [hi, read_pack]
  · simp [hi]

theorem image_one {K : Type*} [Field K] (h : K[X]) (hp : 0 < h.natDegree) :
    image h (one h.natDegree) = 1 := by
  rw [one, image_pack, onePoly _ hp, map_one]

theorem image_x {K : Type*} [Field K] (h : K[X]) (hm : h.Monic) :
    image h (reducedX h.natDegree h.coeff) = AdjoinRoot.mk h X := by
  rw [reducedX, reducePacked_pack, image_pack, reduce_image h hm]
  congr 1
  ext i
  rw [coeff_poly, coeff_X]
  by_cases hi : i < h.natDegree+2
  · simp [hi, xCoeffs]
  · simp [hi, show i ≠ 1 by omega]

theorem image_mul {K : Type*} [Field K] (h : K[X]) (hm : h.Monic)
    (a b : Vector K h.natDegree) :
    image h (mul h.coeff a b) = image h a * image h b := by
  rw [mul, reducePacked_pack, image_pack]
  change AdjoinRoot.mk h (poly h.natDegree (normalMul _ _ _ _)) = _
  rw [normalMul_image h hm]
  rfl

theorem image_primePower {K : Type*} [Field K] (h : K[X]) (hm : h.Monic)
    (hp : 0 < h.natDegree) (p : ℕ) :
    image h (primePower h.natDegree h.coeff p) = (AdjoinRoot.mk h X)^p := by
  rw [primePower, binaryPowerWith_image _ _ _ (image h) (image_one h hp) (image_mul h hm),
    image_x h hm]

theorem image_powers {K : Type*} [Field K] (h : K[X]) (hm : h.Monic)
    (hp : 0 < h.natDegree) (z : Vector K h.natDegree)
    (m i : ℕ) (hi : i < m+1) :
    image h ((powers h.coeff z m)[i]'hi) = (image h z)^i := by
  induction m generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    simpa [powers] using image_one h hp
  | succ m ih =>
    rw [powers]
    by_cases hj : i < m+1
    · rw [Vector.getElem_push_lt hj]
      exact ih i hj
    · have he : i = m+1 := by omega
      subst i
      rw [Vector.getElem_push_eq, image_mul h hm, ih m (by omega), pow_succ]

theorem vec_image {K : Type*} [Field K] (h : K[X])
    (a : Vector K h.natDegree) :
    berlekampNativeVec h (fun i => a.get i) = image h a := rfl

theorem vec_single {K : Type*} [Field K] (h : K[X]) (j : Fin h.natDegree) :
    berlekampNativeVec h (fun i => if i = j then 1 else 0) = AdjoinRoot.mk h (X^j.val) := by
  change AdjoinRoot.mk h (poly h.natDegree (supportVec (fun i => if i = j then 1 else 0))) = _
  congr 1
  ext i
  rw [coeff_poly, coeff_X_pow]
  by_cases hi : i < h.natDegree
  · simp [hi, supportVec, Fin.ext_iff, eq_comm]
  · have hne : i ≠ j.val := by have := j.isLt; omega
    simp [hi, hne]

theorem matrix_apply {K : Type*} [Field K] (d : ℕ) (f : ℕ → K) (p : ℕ)
    (i j : Fin d) :
    matrix d f p i j = ((powers f (primePower d f p) d)[j.val]'(by omega)).get i -
      (if i = j then 1 else 0) := by
  simp [matrix, columns, Vector.get, Fin.cast]

variable (p : ℕ) [Fact p.Prime]

theorem column_rep (h : (ZMod p)[X]) (hm : h.Monic) (hp : 0 < h.natDegree)
    (j : Fin h.natDegree) :
    letI := berlekampQuotientCharP p h hm hp
    berlekampNativeVec h (fun i => matrix h.natDegree h.coeff p i j) =
      (primeFieldFrobenius p).toLinearMap (AdjoinRoot.mk h (X^j.val)) -
      AdjoinRoot.mk h (X^j.val) := by
  let _ := berlekampQuotientCharP p h hm hp
  let q := powers h.coeff (primePower h.natDegree h.coeff p) h.natDegree
  have he : (fun i => matrix h.natDegree h.coeff p i j) =
      (fun i => (q[j.val]'(by omega)).get i) - (fun i => if i = j then 1 else 0) := by
    funext i
    exact matrix_apply _ _ _ i j
  rw [he, map_sub, vec_image, vec_single,
    image_powers h hm hp, image_primePower h hm hp, map_pow]
  change ((AdjoinRoot.mk h X)^p)^j.val - (AdjoinRoot.mk h X)^j.val =
    ((AdjoinRoot.mk h X)^j.val)^p - (AdjoinRoot.mk h X)^j.val
  rw [← pow_mul, ← pow_mul, Nat.mul_comm p j.val]

theorem matrix_rep (h : (ZMod p)[X]) (hm : h.Monic) (hp : 0 < h.natDegree)
    (x : Fin h.natDegree → ZMod p) :
    letI := berlekampQuotientCharP p h hm hp
    berlekampNativeVec h ((matrix h.natDegree h.coeff p).mulVec x) =
      (((primeFieldFrobenius (A := AdjoinRoot h) p).toLinearMap - LinearMap.id) :
        AdjoinRoot h →ₗ[ZMod p] AdjoinRoot h) (berlekampNativeVec h x) := by
  let _ := berlekampQuotientCharP p h hm hp
  have hx : berlekampNativeVec h x = ∑ j : Fin h.natDegree, x j •
      AdjoinRoot.mk h (X^j.val) := by
    conv_lhs => rw [← Matrix.one_mulVec x]
    rw [berlekampNativeVec_column_sum]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    simp only [Matrix.one_apply]
    exact vec_single h j
  rw [hx, map_sum, berlekampNativeVec_column_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, column_rep p h hm hp]
  rfl

theorem vec_injective (h : (ZMod p)[X]) (hm : h.Monic) :
    Function.Injective (berlekampNativeVec h) := by
  intro a b hab
  funext i
  have he := (eq_image_iff h hm _ _).mp hab i.val i.isLt
  simpa [supportVec, i.isLt] using he

theorem matrix_ker_iff (h : (ZMod p)[X]) (hm : h.Monic) (hp : 0 < h.natDegree)
    (x : Fin h.natDegree → ZMod p) :
    letI := berlekampQuotientCharP p h hm hp
    (matrix h.natDegree h.coeff p).mulVec x = 0 ↔
      berlekampNativeVec h x ∈ berlekampFixed p := by
  let _ := berlekampQuotientCharP p h hm hp
  change _ ↔ berlekampNativeVec h x ∈ (berlekampFixed p).toSubmodule
  rw [← berlekampKernel_eq_fixed, berlekampKernel, LinearMap.mem_ker, ← matrix_rep p h hm hp]
  constructor
  · intro hx
    rw [hx, map_zero]
  · intro hx
    apply vec_injective p h hm
    simpa only [map_zero] using hx

theorem vec_surjective (h : (ZMod p)[X]) (hm : h.Monic) :
    Function.Surjective (berlekampNativeVec h) := by
  intro z
  let a := AdjoinRoot.modByMonicHom hm z
  have ha : a.degree < (h.natDegree : WithBot ℕ) := by
    obtain ⟨q,rfl⟩ := AdjoinRoot.mk_surjective z
    rw [show a = q %ₘ h from AdjoinRoot.modByMonicHom_mk hm q,
      ← degree_eq_natDegree hm.ne_zero]
    exact degree_modByMonic_lt q hm
  refine ⟨fun i => a.coeff i, ?_⟩
  change AdjoinRoot.mk h (poly h.natDegree (supportVec fun i : Fin h.natDegree => a.coeff i)) = z
  have H : poly h.natDegree (supportVec fun i : Fin h.natDegree => a.coeff i) = a := by
    ext i
    rw [coeff_poly]
    by_cases hi : i < h.natDegree
    · simp [hi, supportVec]
    · rw [ite_eq_right hi]
      rw [degree_lt_iff_coeff_zero] at ha
      exact (ha i (by exact_mod_cast Nat.le_of_not_gt hi)).symm
  rw [H]
  exact AdjoinRoot.mk_leftInverse hm z

open NativeKernel

/-- Synthesize the matrix and run the checked pivot discovery on that matrix. -/
def discover {p : ℕ} [Fact p.Prime] (d : ℕ) (f : ℕ → ZMod p) (hd : 0 < d) :
    Option (DiscoveredKernel (ZMod p) d) :=
  discoverKernel (matrix d f p) hd

/-- The scan is executable: inverse permutation, not a proof-side choice. -/
def nativeBasisMatrix {K : Type*} [Zero K] {d : ℕ} (o : DiscoveredKernel K d) :
    Matrix (Fin d) (Fin (d-o.pivots)) K :=
  Matrix.of fun i j =>
    match (indices o.pivots (d-o.pivots)).find? (fun k => o.colMap k == i) with
    | none => 0
    | some k => o.basis j k

theorem nativeBasisMatrix_at {K : Type*} [Zero K] {d : ℕ}
    (o : DiscoveredKernel K d) (hc : Function.Injective o.colMap)
    (k : Cols o.pivots (d-o.pivots)) (j : Fin (d-o.pivots)) :
    nativeBasisMatrix o (o.colMap k) j = o.basis j k := by
  let L := indices o.pivots (d-o.pivots)
  let pred := fun l => o.colMap l == o.colMap k
  have H : L.find? pred = some k := by
    cases he : L.find? pred with
    | none =>
      have hh := List.find?_eq_none.mp he k (mem_indices k)
      simp [pred] at hh
    | some l =>
      have hh := List.find?_some he
      simp only [pred, beq_iff_eq] at hh
      rw [hc hh]
  change (match L.find? pred with | none => 0 | some l => o.basis j l) = _
  rw [H]

theorem basisCombination_at {K : Type*} [Field K] {d : ℕ} (o : DiscoveredKernel K d)
    (hc : Function.Injective o.colMap) (c : Fin (d-o.pivots) → K) :
    (nativeBasisMatrix o |>.mulVec c) ∘ o.colMap = ∑ j, c j • o.basis j := by
  funext k
  simp [Function.comp_apply, Matrix.mulVec_apply, Matrix.row, dotProduct, nativeBasisMatrix_at o hc,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem freeMinor {K : Type*} [Field K] {d : ℕ} (o : DiscoveredKernel K d)
    (hc : Function.Injective o.colMap)
    (hfree : ∀ j k, o.basis j (.inr k) = if k = j then 1 else 0) :
    pivotMinor (nativeBasisMatrix o) (fun k => o.colMap (.inr k)) = 1 := by
  ext i j
  change nativeBasisMatrix o (o.colMap (.inr i)) j = _
  rw [nativeBasisMatrix_at o hc, hfree, Matrix.one_apply]

/-- Every checked discovery produces an actual basis of the intrinsic
fixed kernel, with the entries and order of the executable native matrix. -/
theorem discover_native_basis (h : (ZMod p)[X]) (hm : h.Monic) (hp : 0 < h.natDegree)
    (o : DiscoveredKernel (ZMod p) h.natDegree)
    (ok : discover (p := p) h.natDegree h.coeff hp = some o) :
    letI := berlekampQuotientCharP p h hm hp
    ∃ B : Module.Basis (Fin (h.natDegree-o.pivots)) (ZMod p)
        (berlekampKernel (A := AdjoinRoot h) p),
      (∀ j, berlekampNativeVec h (fun i => nativeBasisMatrix o i j) = (B j : AdjoinRoot h)) ∧
      pivotMinor (nativeBasisMatrix o) (fun k => o.colMap (.inr k)) = 1 := by
  classical
  let _ := berlekampQuotientCharP p h hm hp
  let A := nativeBasisMatrix o
  let F := matrix h.natDegree h.coeff p
  let T := berlekampKernel (A := AdjoinRoot h) p
  obtain ⟨_,hc,hfree, Hexact⟩ := discoverKernel_exact F hp o ok
  have hf (c : Fin (h.natDegree-o.pivots) → ZMod p) :
      ∀ k, A.mulVec c (o.colMap (.inr k)) = c k := by
    intro k
    have H := congrFun (basisCombination_at o hc.1 c) (.inr k)
    simpa [A, Function.comp_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hfree] using H
  have hclosed (c : Fin (h.natDegree-o.pivots) → ZMod p) :
      berlekampNativeVec h (A.mulVec c) ∈ T := by
    have hh : F.mulVec (A.mulVec c) = 0 := by
      have E := basisCombination_at o hc.1 c
      -- The actual reduced replay has one coefficient per free slot, so the
      -- supplied combination is unique, not just a plausible null vector.
      refine (Hexact _).mpr ⟨c,E,fun d hd => ?_⟩
      funext k
      have H := congrFun hd (.inr k)
      simpa [A, hf c k, Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hfree] using H.symm
    change berlekampNativeVec h (A.mulVec c) ∈ (berlekampKernel p : Submodule _ _)
    rw [berlekampKernel_eq_fixed]
    exact (matrix_ker_iff p h hm hp _).mp hh
  let L : (Fin (h.natDegree-o.pivots) → ZMod p) →ₗ[ZMod p] T :=
    ((berlekampNativeVec h).comp (A.mulVecLin)).codRestrict T (fun c => hclosed c)
  have hL (c : Fin (h.natDegree-o.pivots) → ZMod p) :
      (L c : AdjoinRoot h) = berlekampNativeVec h (A.mulVec c) := by
    change berlekampNativeVec h (A.mulVecLin c) = _
    rw [Matrix.mulVecLin_apply]
  have hbij : Function.Bijective L := by
    constructor
    · intro c d hcd
      have H := congrArg (fun z : T => (z : AdjoinRoot h)) hcd
      rw [hL, hL] at H
      have E := vec_injective p h hm H
      funext k
      simpa only [hf] using congrFun E (o.colMap (.inr k))
    · intro z
      obtain ⟨x,hx⟩ := vec_surjective p h hm (z : AdjoinRoot h)
      have hxf : F.mulVec x = 0 := by
        apply (matrix_ker_iff p h hm hp x).mpr
        rw [hx]
        change (z : AdjoinRoot h) ∈ (berlekampFixed p).toSubmodule
        rw [← berlekampKernel_eq_fixed]
        exact z.property
      obtain ⟨c,he,_⟩ := (Hexact x).mp hxf
      refine ⟨c, Subtype.ext ?_⟩
      rw [hL, ← hx]
      congr 1
      funext i
      obtain ⟨k,rfl⟩ := hc.2 i
      exact congrFun ((basisCombination_at o hc.1 c).trans he.symm) k
  let E := LinearEquiv.ofBijective L hbij
  let B := Module.Basis.ofEquivFun E.symm
  refine ⟨B,fun j => ?_, freeMinor o hc.1 hfree⟩
  have hB : B j = E (Pi.single j 1) := by simp [B, Module.Basis.coe_ofEquivFun]
  rw [hB]
  change _ = (L (Pi.single j 1) : AdjoinRoot h)
  rw [hL]
  congr 1
  funext i
  simp [A, Matrix.mulVec_apply, Matrix.row, dotProduct, Pi.single_apply]

theorem emitted_count (h : (ZMod p)[X]) (hm : h.Monic) (hp : 0 < h.natDegree)
    (o : DiscoveredKernel (ZMod p) h.natDegree)
    (ok : discover (p := p) h.natDegree h.coeff hp = some o)
    {b : ℕ} (f : Fin b → (ZMod p)[X]) (hprod : (∏ i, f i) = h)
    (hfm : ∀ i, (f i).Monic) (hf : ∀ i, Irreducible (f i)) (hdist : Function.Injective f) :
    h.natDegree - o.pivots = b := by
  let _ := berlekampQuotientCharP p h hm hp
  obtain ⟨B,_,_⟩ := discover_native_basis p h hm hp o ok
  have H := Module.finrank_eq_card_basis B
  rw [berlekampActualKernel_finrank p h hm hp f hprod
    (berlekamp_pairwise_coprime_of_distinct_monic p f hfm hf hdist) hf] at H
  simpa only [Fintype.card_fin] using H.symm

def precompute {K : Type*} [Field K] {d : ℕ} (coeff : ℕ → K)
    (o : DiscoveredKernel K d) :
    BerlekampCachedTables K (d-o.pivots) :=
  buildBerlekampMomentTables coeff (nativeBasisMatrix o) (fun k => o.colMap (.inr k)) 1

/-- The actual prefix takes only input coefficients and prepares the cache
once on success. Scanning the characteristic-polynomial predicates is separate. -/
def prepare {p : ℕ} [Fact p.Prime] (d : ℕ) (f : ℕ → ZMod p) (hd : 0 < d) :
    Option ((o : DiscoveredKernel (ZMod p) d) × BerlekampCachedTables (ZMod p) (d-o.pivots)) :=
  (discover d f hd).map (fun o => ⟨o, precompute f o⟩)

theorem prepare_of_discover {p : ℕ} [Fact p.Prime] (d : ℕ) (f : ℕ → ZMod p)
    (hd : 0 < d) (o : DiscoveredKernel (ZMod p) d)
    (ok : discover d f hd = some o) :
    prepare d f hd = some ⟨o, precompute f o⟩ := by
  simp [prepare, ok]

/-- Connect the exact emitted basis to selection and native gcd recovery.
    The factor family below is proof-only, indexed after emitted_count. -/
theorem discover_selection (h : (ZMod p)[X]) (hm : h.Monic) (hp : 0 < h.natDegree)
    (o : DiscoveredKernel (ZMod p) h.natDegree)
    (ok : discover (p := p) h.natDegree h.coeff hp = some o)
    (hb : 0 < h.natDegree-o.pivots) (hsmall : (h.natDegree-o.pivots)^3 < p)
    (f : Fin (h.natDegree-o.pivots) → (ZMod p)[X]) (hprod : (∏ i, f i) = h)
    (hfm : ∀ i, (f i).Monic) (hf : ∀ i, Irreducible (f i)) (hdist : Function.Injective f) :
    let b := h.natDegree-o.pivots
    let tables := precompute h.coeff o
    let M := fun t : ℕ => evalBerlekampMomentTables tables (t : ZMod p)
    ∃ t, berlekampFirstSplitParameter b M = some t ∧ t ≤ b^3 ∧
      (M t).charpoly.Splits ∧ (M t).charpoly.Separable ∧
      ∃ w : Fin b → ZMod p, Function.Injective w ∧
        (∀ j, AdjoinRoot.mk (f j) (berlekampNativeMomentLabel h (nativeBasisMatrix o) (t : ZMod p)) =
          AdjoinRoot.of (f j) (w j)) ∧
        ∀ α, (M t).charpoly.IsRoot α ↔
          ∃! j, w j = α ∧
            normalize (EuclideanDomain.gcd h
              (berlekampNativeMomentLabel h (nativeBasisMatrix o) (t : ZMod p) - C α)) = f j := by
  let _ := berlekampQuotientCharP p h hm hp
  obtain ⟨B,hbind,hminor⟩ := discover_native_basis p h hm hp o ok
  have hJ : (1 : Matrix _ _ (ZMod p)) * pivotMinor (nativeBasisMatrix o)
      (fun k => o.colMap (.inr k)) = 1 := by rw [one_mul, hminor]
  exact berlekampNativeMoment_selection_and_recovery p hb hsmall h hm hp f hprod hfm hf hdist
    B _ hbind _ 1 hJ

section Fixture
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev F := ZMod 11

private def c11 (i : ℕ) : F := if i=0 then 1 else if i=2 then 3 else if i=4 then 1 else 0

set_option maxRecDepth 16384 in
example : (List.finRange 4).map (fun i => (List.finRange 4).map (matrix 4 c11 11 i)) =
    [[0,0,0,0], [0,9,0,0], [0,0,0,0], [0,0,0,9]] := by decide

private def check11 (o : DiscoveredKernel F 4) : List (List F) × List (List F) × List (List F) :=
  let A := nativeBasisMatrix o
  let T := precompute c11 o
  let serialize t := (List.finRange (4-o.pivots)).map fun i =>
    (List.finRange (4-o.pivots)).map fun j => evalBerlekampMomentTables T t i j
  ((List.finRange 4).map (fun i => (List.finRange (4-o.pivots)).map (A i)),
   serialize 0, serialize 1)

set_option maxRecDepth 16384 in
example : (discover (p := 11) 4 c11 (by decide)).map check11 =
    some ([[1,0],[0,0],[0,1],[0,0]], [[1,0],[0,1]], [[1,10],[1,9]]) := by decide +kernel

-- Width-one input checks that X is reduced before binary powering.
set_option maxRecDepth 16384 in
example : (matrix (K := F) 1 (fun i => if i = 0 then -2 else 1) 11) 0 0 = 0 := by decide
end Fixture


end NativeFrobenius
end PrimeFieldFactorization
