module
public import FactorizationAlgebra.BerlekampPivotTable
public import FactorizationAlgebra.BerlekampKernelProducer

@[expose] public section

namespace PrimeFieldFactorization
open Polynomial
open scoped BigOperators

section Native
variable {K : Type*} [Field K] {b n : ℕ}

noncomputable def berlekampNativeVec (h : K[X]) :
    (Fin h.natDegree → K) →ₗ[K] AdjoinRoot h where
  toFun y := AdjoinRoot.mk h (ExactMonic.poly h.natDegree (supportVec y))
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext i
    by_cases hi : i < h.natDegree <;>
      simp [ExactMonic.coeff_poly, hi, supportVec, Pi.add_apply]
  map_smul' c x := by
    change AdjoinRoot.mk h (ExactMonic.poly h.natDegree (supportVec (c • x))) =
      c • AdjoinRoot.mk h (ExactMonic.poly h.natDegree (supportVec x))
    conv_rhs => rw [Algebra.smul_def]
    rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, ← map_mul]
    congr 1
    ext i
    by_cases hi : i < h.natDegree <;>
      simp [ExactMonic.coeff_poly, hi, supportVec, Pi.smul_apply, smul_eq_mul, coeff_C_mul]

theorem berlekampNativeVec_column_sum (h : K[X])
    (A : Matrix (Fin h.natDegree) (Fin b) K) (c : Fin b → K) :
    berlekampNativeVec h (A.mulVec c) =
      ∑ j, c j • berlekampNativeVec h (fun i => A i j) := by
  have he : A.mulVec c = ∑ j, c j • (fun i => A i j) := by
    funext i
    simp [Matrix.mulVec_apply, Matrix.row, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [he, map_sum]
  simp only [map_smul]

abbrev BerlekampCachedTables (K : Type*) (b : ℕ) :=
  Vector (Vector (Vector K b) b) b

def berlekampCachedTable (tables : BerlekampCachedTables K b) (k : Fin b) :
    Matrix (Fin b) (Fin b) K :=
  Matrix.of (fun i j => ((tables.get k).get i).get j)

/-- Materialize all b² native product vectors and all b³ scalar table
entries before the candidate search. No closure that computes an ambient
product is stored as a table entry. -/
def buildBerlekampMomentTables (coeff : ℕ → K) (A : Matrix (Fin n) (Fin b) K)
    (ρ : Fin b → Fin n) (J : Matrix (Fin b) (Fin b) K) :
    BerlekampCachedTables K b :=
  Vector.ofFn fun k =>
    let products := Vector.ofFn fun j => Vector.ofFn (rawKernelProducts coeff A (fun r => A r k) j)
    let coords := Vector.ofFn fun j => Vector.ofFn (pivotCoords ρ J (fun r => (products.get j).get r))
    Vector.ofFn fun i => Vector.ofFn fun j => (coords.get j).get i

theorem berlekampCachedTable_build (coeff : ℕ → K) (A : Matrix (Fin n) (Fin b) K)
    (ρ : Fin b → Fin n) (J : Matrix (Fin b) (Fin b) K) (k : Fin b) :
    berlekampCachedTable (buildBerlekampMomentTables coeff A ρ J) k =
      pivotMulTable ρ J (rawKernelProducts coeff A (fun r => A r k)) := by
  ext i j
  simp [berlekampCachedTable, buildBerlekampMomentTables, pivotMulTable, Vector.get, Fin.cast]

def evalBerlekampMomentTables (tables : BerlekampCachedTables K b)
    (t : K) : Matrix (Fin b) (Fin b) K :=
  fun i j => ((List.finRange b).map fun k => t ^ k.val * (berlekampCachedTable tables k) i j).sum

theorem evalBerlekampMomentTables_eq
    (tables : BerlekampCachedTables K b) (t : K) :
    evalBerlekampMomentTables tables t = ∑ k : Fin b, t^k.val • berlekampCachedTable tables k := by
  ext i j
  change ((List.finRange b).map fun k => t ^ k.val * (berlekampCachedTable tables k) i j).sum = _
  rw [← dotFinite, dotFinite_eq]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- The selected native polynomial uses exactly the same ordered columns
and exponents as the cached table. -/
noncomputable def berlekampNativeMomentLabel (h : K[X])
    (A : Matrix (Fin h.natDegree) (Fin b) K) (t : K) : K[X] :=
  ExactMonic.poly h.natDegree (supportVec (evalCols A (fun j => t^j.val)))


/-- The selected row minor recovers the coordinates of the *same* basis's
true product. No arbitrary ambient vector is sent through hidden CRT marks. -/
theorem berlekampMomentTable_product (h : K[X]) (hm : h.Monic)
    (A : Matrix (Fin h.natDegree) (Fin b) K) (ρ : Fin b → Fin h.natDegree)
    (J : Matrix (Fin b) (Fin b) K) (hJ : J * pivotMinor A ρ = 1)
    (S : Subalgebra K (AdjoinRoot h)) (B : Module.Basis (Fin b) K S)
    (hbind : ∀ j, berlekampNativeVec h (fun i => A i j) = (B j : AdjoinRoot h))
    (k j : Fin b) :
    ∑ i, berlekampCachedTable (buildBerlekampMomentTables h.coeff A ρ J) k i j • B i = B k * B j := by
  let c : Fin b → K := fun i => B.repr (B k * B j) i
  have hc : ∑ i, c i • B i = B k * B j := B.sum_repr _
  let y := rawKernelProducts h.coeff A (fun i => A i k) j
  have hy : berlekampNativeVec h y = (B k * B j : S).val := by
    change AdjoinRoot.mk h (ExactMonic.poly h.natDegree (supportVec y)) = _
    rw [rawKernelProducts_quotient h hm _ (fun _ => rfl)]
    change berlekampNativeVec h (fun i => A i k) * berlekampNativeVec h (fun i => A i j) = _
    rw [hbind k, hbind j]
    rfl
  have him : A.mulVec c = y := by
    apply nativeVec_quotient_injective h hm
    change berlekampNativeVec h (A.mulVec c) = berlekampNativeVec h y
    rw [berlekampNativeVec_column_sum, hy]
    simp only [hbind]
    exact (by
      have he := congrArg (S.val.toLinearMap) hc
      simpa only [map_sum, map_smul, AlgHom.toLinearMap_apply, Subalgebra.val_apply] using he)
  have he (i : Fin b) : berlekampCachedTable (buildBerlekampMomentTables h.coeff A ρ J) k i j = c i := by
    have hh : berlekampCachedTable (buildBerlekampMomentTables h.coeff A ρ J) k =
        pivotMulTable ρ J (rawKernelProducts h.coeff A (fun r => A r k)) := by
      exact berlekampCachedTable_build h.coeff A ρ J k
    apply (congrArg (fun M : Matrix (Fin b) (Fin b) K => M i j) hh).trans
    change pivotCoords ρ J y i = c i
    rw [← him, pivotCoords_leftInverse A ρ J hJ]
  calc
    _ = ∑ i, c i • B i := Finset.sum_congr rfl fun i _ => congrArg (fun z : K => z • B i) (he i)
    _ = _ := hc

/-- Fixed-algebra value of the actual native polynomial, not a separately
supplied scalar or trial-dependent product vector. -/
theorem berlekampNativeMomentLabel_image (h : K[X])
    (A : Matrix (Fin h.natDegree) (Fin b) K) (S : Subalgebra K (AdjoinRoot h))
    (B : Module.Basis (Fin b) K S)
    (hbind : ∀ j, berlekampNativeVec h (fun i => A i j) = (B j : AdjoinRoot h))
    (t : K) :
    AdjoinRoot.mk h (berlekampNativeMomentLabel h A t) =
      ((∑ j, t ^ j.val • B j : S) : AdjoinRoot h) := by
  change berlekampNativeVec h (evalCols A (fun j => t^j.val)) = _
  rw [evalCols_eq, berlekampNativeVec_column_sum]
  simp only [hbind]
  exact ((map_sum S.val.toLinearMap _ _).trans (by simp only [map_smul]; rfl)).symm


/-- The basis exchange is proof data. The two inverses come from one
equivalence, not independently chosen component and row-pivot maps. -/
theorem berlekampMoment_changeMatrices
    {S : Type*} [CommRing S] [Algebra K S]
    (B : Module.Basis (Fin b) K S) (E : S ≃ₐ[K] (Fin b → K)) :
    ∃ V Q : Matrix (Fin b) (Fin b) K,
      (∀ i j, V i j = E (B j) i) ∧ V*Q=1 ∧ Q*V=1 := by
  classical
  let L := B.equivFun.symm.trans E.toLinearEquiv
  let V := LinearMap.toMatrix' L.toLinearMap
  let Q := LinearMap.toMatrix' L.symm.toLinearMap
  have hL : L.toLinearMap * L.symm.toLinearMap = 1 := by apply LinearMap.ext; intro x; exact L.apply_symm_apply x
  have hR : L.symm.toLinearMap * L.toLinearMap = 1 := by apply LinearMap.ext; intro x; exact L.symm_apply_apply x
  refine ⟨V,Q,?_,?_,?_⟩
  · intro i j
    change LinearMap.toMatrix' L.toLinearMap i j = _
    rw [LinearMap.toMatrix'_apply]
    change E (B.equivFun.symm (Pi.single j 1)) i = _
    have hj : B.equivFun (B j) = Pi.single j 1 := by
      funext k
      rw [Module.Basis.equivFun_self, Pi.single_apply]
      by_cases he : j=k
      · simp [he]
      · simp [he, Ne.symm he]
    rw [← hj, B.equivFun.symm_apply_apply]
  · change LinearMap.toMatrix' _ * LinearMap.toMatrix' _ = _
    rw [← LinearMap.toMatrix'_mul, hL, LinearMap.toMatrix'_one]
  · change LinearMap.toMatrix' _ * LinearMap.toMatrix' _ = _
    rw [← LinearMap.toMatrix'_mul, hR, LinearMap.toMatrix'_one]

theorem berlekampMomentTable_intertwines
    (h : K[X]) (hm : h.Monic)
    (A : Matrix (Fin h.natDegree) (Fin b) K) (ρ : Fin b → Fin h.natDegree)
    (J : Matrix (Fin b) (Fin b) K) (hJ : J * pivotMinor A ρ = 1)
    (S : Subalgebra K (AdjoinRoot h)) (B : Module.Basis (Fin b) K S)
    (hbind : ∀ j, berlekampNativeVec h (fun i => A i j) = (B j : AdjoinRoot h))
    (E : S ≃ₐ[K] (Fin b → K)) (V : Matrix (Fin b) (Fin b) K)
    (hV : ∀ i j, V i j = E (B j) i) (t : K) :
    V * evalBerlekampMomentTables (buildBerlekampMomentTables h.coeff A ρ J) t =
      Matrix.diagonal (berlekampMoment (fun j => E (B j)) t) * V := by
  let T := buildBerlekampMomentTables h.coeff A ρ J
  have hk (k : Fin b) : V * (berlekampCachedTable T k) = Matrix.diagonal (E (B k)) * V := by
    ext i j
    have hh := congrArg (fun z : S => E z i) (berlekampMomentTable_product h hm A ρ J hJ S B hbind k j)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, Pi.mul_apply] at hh
    rw [Matrix.mul_apply, Matrix.diagonal_mul, hV i j]
    change (∑ l, V i l * (berlekampCachedTable T k) l j) = _
    calc
      _ = ∑ l, (berlekampCachedTable T k) l j * E (B l) i := Finset.sum_congr rfl fun l _ => by rw [hV, mul_comm]
      _ = _ := hh
  rw [evalBerlekampMomentTables_eq]
  change V * (∑ k, t^k.val • (berlekampCachedTable T k)) = _
  rw [Matrix.mul_sum]
  ext i j
  simp only [Matrix.mul_smul, hk, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul,
    berlekampMoment, Finset.sum_mul, mul_assoc]

end Native


section Actual
variable (p : ℕ) [Fact p.Prime] {b : ℕ}

/-- Transport the supplied native kernel basis using equality of the
actual submodule carriers. This is not a new basis finder. -/
noncomputable def berlekampMomentFixedBasis (h : (ZMod p)[X]) (hm : h.Monic)
    (hpos : 0 < h.natDegree)
    (N : letI := berlekampQuotientCharP p h hm hpos
      Module.Basis (Fin b) (ZMod p) (berlekampKernel (A := AdjoinRoot h) p)) :
    letI := berlekampQuotientCharP p h hm hpos
    Module.Basis (Fin b) (ZMod p) (berlekampFixed (A := AdjoinRoot h) p) := by
  letI := berlekampQuotientCharP p h hm hpos
  exact N.map (LinearEquiv.ofEq _ _ (berlekampKernel_eq_fixed p))

/-- The selected moment matrix and the native scalar polynomial come from the
same precomputed tables and same ordered kernel-basis columns. Proof-side
CRT coordinates are used only to justify the fixed-algebra spectrum and
the actual component values for root recovery. -/
theorem berlekampNativeMoment_selection_and_recovery
    (hb : 0 < b) (hp : b^3 < p)
    (h : (ZMod p)[X]) (hm : h.Monic) (hpos : 0 < h.natDegree)
    (f : Fin b → (ZMod p)[X]) (hprod : (∏ i, f i) = h)
    (hfm : ∀ i, (f i).Monic) (hf : ∀ i, Irreducible (f i)) (hdist : Function.Injective f)
    (N : letI := berlekampQuotientCharP p h hm hpos
      Module.Basis (Fin b) (ZMod p) (berlekampKernel (A := AdjoinRoot h) p))
    (A : Matrix (Fin h.natDegree) (Fin b) (ZMod p))
    (hbind : ∀ j, berlekampNativeVec h (fun i => A i j) = (N j : AdjoinRoot h))
    (ρ : Fin b → Fin h.natDegree) (J : Matrix (Fin b) (Fin b) (ZMod p))
    (hJ : J * pivotMinor A ρ = 1) :
    let tables := buildBerlekampMomentTables h.coeff A ρ J
    let M := fun t : ℕ => evalBerlekampMomentTables tables (t : ZMod p)
    ∃ t, berlekampFirstSplitParameter b M = some t ∧ t ≤ b^3 ∧
      (M t).charpoly.Splits ∧ (M t).charpoly.Separable ∧
      ∃ w : Fin b → ZMod p, Function.Injective w ∧
        (∀ j, AdjoinRoot.mk (f j) (berlekampNativeMomentLabel h A (t : ZMod p)) =
          AdjoinRoot.of (f j) (w j)) ∧
        ∀ α, (M t).charpoly.IsRoot α ↔
          ∃! j, w j = α ∧
            normalize (EuclideanDomain.gcd h (berlekampNativeMomentLabel h A (t : ZMod p) - C α)) = f j := by
  let _ := berlekampQuotientCharP p h hm hpos
  let S := berlekampFixed (A := AdjoinRoot h) p
  let B := berlekampMomentFixedBasis p h hm hpos N
  have hbasis (j : Fin b) : berlekampNativeVec h (fun i => A i j) = (B j : AdjoinRoot h) := hbind j
  let hc := berlekamp_pairwise_coprime_of_distinct_monic p f hfm hf hdist
  let _ (i : Fin b) : Fact (Irreducible (f i)) := ⟨hf i⟩
  let _ (i : Fin b) : CharP (AdjoinRoot (f i)) p :=
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of (f i)) p (Fact.out : p.Prime).ne_zero
  let crt := berlekampCrt h f hprod hc
  let E : S ≃ₐ[ZMod p] (Fin b → ZMod p) := (berlekampKernelProduct p crt).symm
  let v : Fin b → Fin b → ZMod p := fun j => E (B j)
  let tables := buildBerlekampMomentTables h.coeff A ρ J
  let M := fun t : ℕ => evalBerlekampMomentTables tables (t : ZMod p)
  obtain ⟨V,Q,hV,hVQ,hQV⟩ := berlekampMoment_changeMatrices B E
  have htable (t : ℕ) : V * M t = Matrix.diagonal (berlekampMoment v (t : ZMod p)) * V :=
    berlekampMomentTable_intertwines h hm A ρ J hJ S B hbasis E V hV _
  obtain ⟨t,ht,htbound,htsplit,htsep,htinj⟩ :=
    berlekampFirstSplitParameter_of_table hb hp v M V Q hV hVQ hQV (fun u _ => htable u)
  let w := berlekampMoment v (t : ZMod p)
  let label := berlekampNativeMomentLabel h A (t : ZMod p)
  let moment : S := ∑ j : Fin b, ((t : ZMod p)^j.val) • B j
  have hw (i : Fin b) : E moment i = w i := by
    change E (∑ j, ((t : ZMod p)^j.val) • B j) i = _
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,berlekampMoment,v,w]
  have hlabel : AdjoinRoot.mk h label = moment.val :=
    berlekampNativeMomentLabel_image h A S B hbasis _
  have hval (i : Fin b) : AdjoinRoot.mk (f i) label = AdjoinRoot.of (f i) (w i) := by
    rw [← berlekampCrt_apply_mk h f hprod hc, hlabel]
    have he := berlekampEmbedding_coordinate p crt (E moment) i
    change crt ((berlekampKernelProduct p crt) (E moment) : AdjoinRoot h) i = _ at he
    rw [(berlekampKernelProduct p crt).apply_symm_apply moment, hw] at he
    exact he
  refine ⟨t,ht,htbound,htsplit,htsep,w,htinj,hval,?_⟩
  let P : (Matrix (Fin b) (Fin b) (ZMod p))ˣ := ⟨Q,V,hQV,hVQ⟩
  have hMP : M t = (P : Matrix _ _ (ZMod p)) * Matrix.diagonal w * (P : Matrix _ _ (ZMod p))⁻¹ := by
    change M t = Q * Matrix.diagonal w * Q⁻¹
    rw [Matrix.inv_eq_right_inv hQV]
    calc
      M t = Q * (V * M t) := by rw [← mul_assoc, hQV, one_mul]
      _ = _ := by rw [htable t, mul_assoc]
  have hguard := (berlekamp_matrix_acceptance _ _ _ hMP).2.mpr htinj
  exact berlekamp_split_root_recovers_unique_component h label f w (M t) P hMP
    hprod.symm hfm hf hval hguard

end Actual


section MomentControl

private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev K11 := ZMod 11
private def A11 : Matrix (Fin 4) (Fin 2) K11 :=
  !![1,2; 0,0; 1,3; 0,0]
private def R11 : Fin 2 → Fin 4 := ![0,2]
private def J11 : Matrix (Fin 2) (Fin 2) K11 := !![3,9; 10,1]
private def coeff11 (i : ℕ) : K11 := if i=4 ∨ i=0 then 1 else if i=2 then 3 else 0
private def cache11 : BerlekampCachedTables K11 2 :=
  buildBerlekampMomentTables coeff11 A11 R11 J11
private def moment11 (t : ℕ) : Matrix (Fin 2) (Fin 2) K11 :=
  evalBerlekampMomentTables cache11 (t : K11)
private def V11 : Matrix (Fin 2) (Fin 2) K11 := !![3,8; 7,9]
private def Q11 : Matrix (Fin 2) (Fin 2) K11 := !![5,9; 1,9]
private def value11 : Fin 2 → K11 := ![3,7]

/-- On the authentic moment schedule the first candidate is b₀,
not the separate constant-scalar control used in the lower table module. -/
example : moment11 0 = !![2,5; 10,8] := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

example : evalCols A11 (fun j => (0 : K11)^j.val) = ![1,0,1,0] := by
  funext i
  fin_cases i <;> decide

example : berlekampFirstSplitParameter 2 moment11 = some 0 := by
  have hVQ : V11 * Q11 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hQV : Q11 * V11 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hM : V11 * moment11 0 = Matrix.diagonal value11 * V11 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hi : Function.Injective value11 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim ((by decide : value11 _ ≠ value11 _) h)
  let P : (Matrix (Fin 2) (Fin 2) K11)ˣ := ⟨Q11,V11,hQV,hVQ⟩
  have hMP : moment11 0 =
      (P : Matrix _ _ K11) * Matrix.diagonal value11 * (P : Matrix _ _ K11)⁻¹ := by
    change moment11 0 = Q11 * Matrix.diagonal value11 * Q11⁻¹
    rw [Matrix.inv_eq_right_inv hQV]
    calc
      moment11 0 = Q11 * (V11 * moment11 0) := by rw [← mul_assoc, hQV, one_mul]
      _ = _ := by rw [hM, mul_assoc]
  have hg := (berlekamp_matrix_acceptance _ _ _ hMP).2.mpr hi
  change firstCertifiedTest
    (fun t => normalize (EuclideanDomain.gcd (moment11 t).charpoly (moment11 t).charpoly.derivative) = 1)
    [0,1,2,3,4,5,6,7,8] = some 0
  simp [firstCertifiedTest,hg]

end MomentControl

end PrimeFieldFactorization
