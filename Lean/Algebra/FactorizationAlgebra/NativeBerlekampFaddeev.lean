module
public import FactorizationAlgebra.NativeBerlekampCaller
public import FactorizationAlgebra.FaddeevLeverrier
public import FactorizationAlgebra.PoolingSplitCertificate

@[expose] public section

namespace PrimeFieldFactorization.NativeBerlekampCaller
open Polynomial
open scoped BigOperators
open NativeFrobenius NativeKernel

variable {p : ℕ} [Fact p.Prime]

/-- At each visited candidate, evaluate F(t) once and retain the accepted
polynomial in the returned pair. The rejected polynomial is discarded. -/
noncomputable def firstComputedSplit (F : ℕ → (ZMod p)[X]) :
    List ℕ → Option (ℕ × (ZMod p)[X])
  | [] => none
  | t::rest =>
    let P := F t
    if normalize (EuclideanDomain.gcd P P.derivative) = 1 then
      some (t,P)
    else firstComputedSplit F rest

theorem firstComputedSplit_eq (F : ℕ → (ZMod p)[X]) (tests : List ℕ)
    (D : DecidablePred (fun t => normalize (EuclideanDomain.gcd (F t) (F t).derivative) = 1)) :
    firstComputedSplit F tests =
      (@firstCertifiedTest ℕ (fun t => normalize (EuclideanDomain.gcd (F t) (F t).derivative) = 1)
        D tests).map (fun t => (t,F t)) := by
  induction tests with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : normalize (EuclideanDomain.gcd (F t) (F t).derivative) = 1
    · simp [firstComputedSplit, firstCertifiedTest, h]
    · simp [firstComputedSplit, firstCertifiedTest, h, ih]

/-- Each visited label is used for its one polynomial calculation and, on
    first acceptance, returned with that very polynomial. -/
noncomputable def firstComputedSplitWithLabel (label : ℕ → (ZMod p)[X])
    (moment : (ZMod p)[X] → (ZMod p)[X]) (tests : List ℕ) :
    Option (ℕ × (ZMod p)[X] × (ZMod p)[X]) :=
  tests.findSome? fun t =>
    let v := label t
    let F := moment v
    if normalize (EuclideanDomain.gcd F F.derivative) = 1 then
      some (t,F,v)
    else none

private theorem firstComputedSplitWithLabel_eq (label : ℕ → (ZMod p)[X])
    (moment : (ZMod p)[X] → (ZMod p)[X]) (tests : List ℕ) :
    firstComputedSplitWithLabel label moment tests =
      (firstComputedSplit (fun t => moment (label t)) tests).map
        (fun q => (q.1,q.2,label q.1)) := by
  induction tests with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : normalize (EuclideanDomain.gcd (moment (label t))
        (moment (label t)).derivative) = 1
    · simp only [firstComputedSplitWithLabel,List.findSome?_cons,firstComputedSplit,
        ite_eq_left h,Option.map_some]
    · simpa only [firstComputedSplitWithLabel,List.findSome?_cons,firstComputedSplit,
        ite_eq_right h] using ih

/-- Coefficients come from the actual Faddeev–LeVerrier recurrence,
not a semantic characteristic-polynomial backend. -/
def numericMomentCoeffs {b : ℕ} (T : BerlekampCachedTables (ZMod p) b) (t : ℕ) :
    ℕ → ZMod p :=
  let coeff := (faddeev (evalBerlekampMomentTables T (t : ZMod p)) b).2
  fun i => if i ≤ b then coeff (b-i) else 0

noncomputable def numericMoment {b : ℕ} (T : BerlekampCachedTables (ZMod p) b) (t : ℕ) :
    (ZMod p)[X] :=
  ExactMonic.poly (b+1) (numericMomentCoeffs T t)

noncomputable def runOnTablesFL {Context : Type*}
    (splitter : BalancedSplitPort p Context) (c : Context) (h : (ZMod p)[X]) {b : ℕ}
    (A : Matrix (Fin h.natDegree) (Fin b) (ZMod p))
    (T : BerlekampCachedTables (ZMod p) b) : Option (Result p) :=
  if b = 0 then none
  else if b = 1 then some ⟨[h],none⟩
  else do
    let (t,F) ← firstComputedSplit (numericMoment T) (List.range (b^3+1))
    let v := berlekampNativeMomentLabel h A (t : ZMod p)
    let xs ← splitter.run c F
    pure ⟨xs.map (nativeGcd h v),some ⟨t,F,v,xs⟩⟩

theorem firstComputedSplit_eq_firstParameter {b : ℕ}
    (T : BerlekampCachedTables (ZMod p) b)
    (hF : ∀ t : ℕ, numericMoment T t = (evalBerlekampMomentTables T (t : ZMod p)).charpoly) :
    firstComputedSplit (numericMoment T) (List.range (b^3+1)) =
      (firstParameter semanticCharpoly (fun t => evalBerlekampMomentTables T (t : ZMod p))).map
        (fun (t : ℕ) => (t,(evalBerlekampMomentTables T (t : ZMod p)).charpoly)) := by
  rw [funext hF]
  simp only [firstParameter, semanticCharpoly]
  apply firstComputedSplit_eq

theorem runOnTablesFL_eq {Context : Type*}
    (splitter : BalancedSplitPort p Context) (c : Context) (h : (ZMod p)[X]) {b : ℕ}
    (A : Matrix (Fin h.natDegree) (Fin b) (ZMod p))
    (T : BerlekampCachedTables (ZMod p) b)
    (hF : ∀ t : ℕ, numericMoment T t = (evalBerlekampMomentTables T (t : ZMod p)).charpoly) :
    runOnTablesFL splitter c h A T = runOnTables semanticCharpoly splitter c h A T := by
  unfold runOnTablesFL runOnTables
  by_cases h0 : b = 0
  · simp [h0]
  by_cases h1 : b = 1
  · simp [h1]
  simp only [h0, h1, ↓reduceIte, firstComputedSplit_eq_firstParameter T hF]
  cases firstParameter semanticCharpoly (fun t => evalBerlekampMomentTables T (t : ZMod p)) <;> rfl

/-- Only the square-free Berlekamp moment family is certified here. The
quotient coordinates and its characteristic representation are proof-only. -/
theorem numericMoment_of_firstPass (h : (ZMod p)[X]) (hm : h.Monic)
    (hs : Squarefree h) (hp : 0 < h.natDegree)
    (hsmall : (canonicalFactors h).length ^ 3 < p)
    (o : FirstPassKernel (ZMod p) h.natDegree)
    (ok : buildFirstPassKernel (matrix h.natDegree h.coeff p) hp = some o) :
    let T := buildBerlekampMomentTables h.coeff (firstPassMatrix o) (firstPassMinor o) 1
    ∀ t : ℕ, numericMoment T t = (evalBerlekampMomentTables T (t : ZMod p)).charpoly := by
  let _ := berlekampQuotientCharP p h hm hp
  let L := canonicalFactors h
  let b := h.natDegree-o.pivots
  let f := L.get
  have H : L.prod = h ∧ L.Nodup ∧ ∀ g, g ∈ L ↔ Irreducible g ∧ g.Monic ∧ g ∣ h :=
    canonicalFactors_spec h hm hs
  have hLprod : (∏ j, f j) = h := by rw [← List.prod_ofFn, List.ofFn_get, H.1]
  have hLm (j : Fin L.length) : (f j).Monic :=
    ((H.2.2 _).mp (List.get_mem L j)).2.1
  have hLi (j : Fin L.length) : Irreducible (f j) :=
    ((H.2.2 _).mp (List.get_mem L j)).1
  have hLdist : Function.Injective f := H.2.1.injective_get
  obtain ⟨N,hbind,hρ⟩ := firstPass_basis h hm hp o ok
  have hcount : b = L.length := by
    have HN := Module.finrank_eq_card_basis N
    rw [berlekampActualKernel_finrank p h hm hp f hLprod
      (berlekamp_pairwise_coprime_of_distinct_monic p f hLm hLi hLdist) hLi,
      Fintype.card_fin,Fintype.card_fin] at HN
    exact HN.symm
  have hbp : b < p := by
    by_cases h0 : b = 0
    · exact h0 ▸ (Fact.out : p.Prime).pos
    · apply dimension_lt_prime (Nat.pos_of_ne_zero h0)
      exact hcount ▸ hsmall
  let e : Fin b ≃ Fin L.length := finCongr hcount
  let g := f ∘ e
  have hgprod : (∏ j, g j) = h := (e.prod_comp f).trans hLprod
  have hgmonic (j : Fin b) : (g j).Monic := hLm (e j)
  have hgirr (j : Fin b) : Irreducible (g j) := hLi (e j)
  have hgdist : Function.Injective g := hLdist.comp e.injective
  let hc := berlekamp_pairwise_coprime_of_distinct_monic p g hgmonic hgirr hgdist
  let _ (i : Fin b) : Fact (Irreducible (g i)) := ⟨hgirr i⟩
  let _ (i : Fin b) : CharP (AdjoinRoot (g i)) p :=
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of (g i)) p (Fact.out : p.Prime).ne_zero
  let S := berlekampFixed (A := AdjoinRoot h) p
  let B := berlekampMomentFixedBasis p h hm hp N
  let crt := berlekampCrt h g hgprod hc
  let E : S ≃ₐ[ZMod p] (Fin b → ZMod p) := (berlekampKernelProduct p crt).symm
  have hJ : (1 : Matrix _ _ (ZMod p)) * pivotMinor (firstPassMatrix o) (firstPassMinor o) = 1 := by
    rw [one_mul,hρ]
  dsimp only
  intro t
  exact faddeev_charpoly_representedMoment hbp h hm (firstPassMatrix o) (firstPassMinor o)
    1 hJ S B hbind E (t : ZMod p)

noncomputable def runFirstPassFL {Context : Type*} (splitter : BalancedSplitPort p Context)
    (c : Context) (h : (ZMod p)[X]) (hp : 0 < h.natDegree) : Option (Result p) := do
  let o ← buildFirstPassKernel (matrix h.natDegree h.coeff p) hp
  let A := firstPassMatrix o
  let T := buildBerlekampMomentTables h.coeff A (firstPassMinor o) 1
  runOnTablesFL splitter c h A T

noncomputable def quotientTrace
    (h a : (ZMod p)[X]) : ZMod p :=
  ((a * h.derivative) %ₘ h).coeff (h.natDegree - 1)

/-- One live reduced polynomial, replacing the matrix in the computation.
    The proof only uses the diagonal representation; no roots are read at runtime. -/
noncomputable def quotientFL (h v : (ZMod p)[X]) (d : ℕ) :
    ℕ → (ZMod p)[X] × (ℕ → ZMod p)
  | 0 => (1, fun i => if i = 0 then 1 else 0)
  | k+1 =>
      let old := quotientFL h v d k
      let D := (v * old.1) %ₘ h
      let c := flScalar (k+1) ((d : ZMod p)⁻¹ * quotientTrace h D)
      (D + C c, fun i => if i = k+1 then c else old.2 i)

private theorem quotientFL_diag {b : ℕ} {L : Type*} [Field L] [DecidableEq L]
    (h v : (ZMod p)[X]) (hm : h.Monic) (d : ℕ) (hd : (d : ZMod p) ≠ 0)
    (φ : ZMod p →+* L)
    (nodes : Fin b → Finset L)
    (apart : (↑(Finset.univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint nodes)
    (hne : (Finset.univ.disjiUnion nodes apart).Nonempty)
    (size : ∀ i, (nodes i).card = d)
    (split : h.map φ = poolingNodal (Finset.univ.disjiUnion nodes apart))
    (w : Fin b → ZMod p)
    (label : ∀ i x, x ∈ nodes i → (v.map φ).eval x = φ (w i)) :
    ∀ k, (∀ i x, x ∈ nodes i →
      (((quotientFL h v d k).1).map φ).eval x =
        φ ((faddeev (Matrix.diagonal w) k).1 i i)) ∧
      (quotientFL h v d k).2 = (faddeev (Matrix.diagonal w) k).2 := by
  classical
  have root (i : Fin b) (x : L) (hx : x ∈ nodes i) : (h.map φ).eval x = 0 := by
    rw [split, poolingNodal, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_disjiUnion.mpr ⟨i,Finset.mem_univ _,hx⟩) (by simp)
  have rem (a : (ZMod p)[X]) (i : Fin b) (x : L) (hx : x ∈ nodes i) :
      (((a %ₘ h).map φ).eval x) = (a.map φ).eval x := by
    simpa only [Polynomial.eval_map] using
      (Polynomial.eval₂_modByMonic_eq_self_of_root (p := a) (q := h) (f := φ) (x := x)
        (by simpa only [Polynomial.eval_map] using root i x hx))
  intro k
  induction k with
  | zero =>
      refine ⟨?_,rfl⟩
      intro i x hx
      simp [quotientFL, faddeev]
  | succ k ih =>
      let M := Matrix.diagonal w
      let D := (v * (quotientFL h v d k).1) %ₘ h
      let G := M * (faddeev M k).1
      have value (i : Fin b) (x : L) (hx : x ∈ nodes i) :
          (D.map φ).eval x = φ (G i i) := by
        dsimp only [D]
        rw [rem _ i x hx, Polynomial.map_mul, eval_mul, label i x hx,
          ih.1 i x hx, ← map_mul]
        simp only [G,M,Matrix.diagonal_mul]
      have ht : quotientTrace h D = (d : ZMod p) * G.trace := by
        apply φ.injective
        calc
          φ (quotientTrace h D) =
              ∑ x ∈ Finset.univ.disjiUnion nodes apart, (D.map φ).eval x :=
            pooling_coeff_trace_after_map φ _ hne h D hm split
          _ = ∑ i : Fin b, ∑ x ∈ nodes i, (D.map φ).eval x := by
            rw [Finset.sum_disjiUnion Finset.univ nodes apart]
          _ = ∑ i : Fin b, φ (d : ZMod p) * φ (G i i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_congr rfl (fun x hx => value i x hx)]
            simp [size i, nsmul_eq_mul]
          _ = φ ((d : ZMod p) * G.trace) := by
            simp [Matrix.trace, Matrix.diag, Finset.mul_sum]
      have hc : flScalar (k+1) ((d : ZMod p)⁻¹ * quotientTrace h D) =
          flScalar (k+1) G.trace := by
        rw [ht, ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
      refine ⟨?_,?_⟩
      · intro i x hx
        change ((D + C (flScalar (k+1) ((d : ZMod p)⁻¹ * quotientTrace h D))).map φ).eval x =
          φ ((G + flScalar (k+1) G.trace • 1) i i)
        rw [hc, Polynomial.map_add, eval_add, value i x hx, Polynomial.map_C, eval_C,
          Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, map_add]
      · funext i
        change (if i = k+1 then flScalar (k+1) ((d : ZMod p)⁻¹ * quotientTrace h D)
          else (quotientFL h v d k).2 i) =
          (if i = k+1 then flScalar (k+1) G.trace else (faddeev M k).2 i)
        rw [hc,ih.2]

noncomputable def quotientNumericMomentFromLabel (h v : (ZMod p)[X]) (d b : ℕ) :
    (ZMod p)[X] :=
  let coeff := (quotientFL h v d b).2
  ExactMonic.poly (b+1) (fun i => if i ≤ b then coeff (b-i) else 0)

noncomputable def quotientNumericMoment {b : ℕ}
    (h : (ZMod p)[X]) (A : Matrix (Fin h.natDegree) (Fin b) (ZMod p)) (d t : ℕ) :
    (ZMod p)[X] :=
  quotientNumericMomentFromLabel h (berlekampNativeMomentLabel h A (t : ZMod p)) d b

/-- Same returned coefficients at every visited trial of the original first-pass basis.
    Taking i=1 gives the actual first Faddeev coefficient; all k use the same proof.
    No component labels are runtime data and no table production is needed in quotientNumericMoment. -/
theorem quotientFL_firstPass_coeffs (h : (ZMod p)[X]) (hm : h.Monic)
    (hs : Squarefree h) (hp : 0 < h.natDegree) (hpN : h.natDegree < p)
    (d : ℕ) (dpos : 0 < d)
    (equal : ∀ g : (ZMod p)[X], g.Monic → Irreducible g → g ∣ h → g.natDegree = d)
    (o : FirstPassKernel (ZMod p) h.natDegree)
    (ok : buildFirstPassKernel (matrix h.natDegree h.coeff p) hp = some o) (t : ℕ) :
    let b := h.natDegree-o.pivots
    let A := firstPassMatrix o
    let v := berlekampNativeMomentLabel h A (t : ZMod p)
    let T := buildBerlekampMomentTables h.coeff A (firstPassMinor o) 1
    let M := evalBerlekampMomentTables T (t : ZMod p)
    ∀ k ≤ b, ∀ i ≤ k, (quotientFL h v d k).2 i = (faddeev M k).2 i := by
  classical
  let _ := berlekampQuotientCharP p h hm hp
  let A := firstPassMatrix o
  let b := h.natDegree-o.pivots
  let v := berlekampNativeMomentLabel h A (t : ZMod p)
  obtain ⟨N,hbind,hρ⟩ := firstPass_basis h hm hp o ok
  obtain ⟨s,ns,hsne,hsdeg,hsprod,hsfactor,hsnodes,hsapart,hssplit⟩ :=
    pooling_block_split_certificate h hm hs hp equal
  let f : s → (ZMod p)[X] := Subtype.val
  have fm (i : s) : (f i).Monic := (hsfactor i).1
  have fi (i : s) : Irreducible (f i) := (hsfactor i).2.1
  have Hcop := berlekamp_pairwise_coprime_of_distinct_monic p f fm fi
    (show Function.Injective f from Subtype.val_injective)
  have hcount : b = Fintype.card s := by
    have HN := Module.finrank_eq_card_basis N
    rw [berlekampActualKernel_finrank p h hm hp f hsprod.symm Hcop fi,
      Fintype.card_fin] at HN
    exact HN.symm
  let e : Fin b ≃ s := (Fintype.equivFinOfCardEq hcount.symm).symm
  let g := f ∘ e
  have hg (i : Fin b) : (g i).Monic := fm (e i)
  have hgi (i : Fin b) : Irreducible (g i) := fi (e i)
  have hgprod : (∏ i, g i) = h := (e.prod_comp f).trans hsprod.symm
  let hc := berlekamp_pairwise_coprime_of_distinct_monic p g hg hgi
    ((show Function.Injective f from Subtype.val_injective).comp e.injective)
  let _ (i : Fin b) : Fact (Irreducible (g i)) := ⟨hgi i⟩
  let _ (i : Fin b) : CharP (AdjoinRoot (g i)) p :=
    CharP.of_ringHom_of_ne_zero (AdjoinRoot.of (g i)) p (Fact.out : p.Prime).ne_zero
  let S := berlekampFixed (A := AdjoinRoot h) p
  let B := berlekampMomentFixedBasis p h hm hp N
  let crt := berlekampCrt h g hgprod hc
  let E : S ≃ₐ[ZMod p] (Fin b → ZMod p) := (berlekampKernelProduct p crt).symm
  let w := berlekampMoment (fun j => E (B j)) (t : ZMod p)
  let moment : S := ∑ j : Fin b, ((t : ZMod p)^j.val) • B j
  have hw (i : Fin b) : E moment i = w i := by
    change E (∑ j : Fin b, ((t : ZMod p)^j.val) • B j) i = _
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,berlekampMoment,w]
  have hlabel : AdjoinRoot.mk h v = moment.val :=
    berlekampNativeMomentLabel_image h A S B hbind _
  have hmk (i : Fin b) : AdjoinRoot.mk (g i) v = AdjoinRoot.of (g i) (w i) := by
    rw [← berlekampCrt_apply_mk h g hgprod hc, hlabel]
    have he := berlekampEmbedding_coordinate p crt (E moment) i
    change crt ((berlekampKernelProduct p crt) (E moment) : AdjoinRoot h) i = _ at he
    rw [(berlekampKernelProduct p crt).apply_symm_apply moment, hw] at he
    exact he
  let φ : ZMod p →+* h.SplittingField := algebraMap _ _
  let nodes : Fin b → Finset h.SplittingField := fun i => ns (e i)
  have nodal (i : Fin b) : (g i).map φ = poolingNodal (nodes i) := hssplit (e i)
  have apart : (↑(Finset.univ : Finset (Fin b)) : Set (Fin b)).PairwiseDisjoint nodes := by
    intro i _ j _ hij
    exact hsapart (Finset.mem_univ _) (Finset.mem_univ _) (fun H => hij (e.injective H))
  have hn : (Finset.univ.disjiUnion nodes apart).Nonempty := by
    obtain ⟨q,hq⟩ := hsne
    obtain ⟨x,hx⟩ := hsnodes ⟨q,hq⟩
    let i := e.symm ⟨q,hq⟩
    refine ⟨x,Finset.mem_disjiUnion.mpr ⟨i,Finset.mem_univ _,?_⟩⟩
    simpa [i,nodes] using hx
  have hsfull : h.map φ = poolingNodal (Finset.univ.disjiUnion nodes apart) := by
    have H := congrArg (Polynomial.map φ) hgprod.symm
    rw [H,Polynomial.map_prod,poolingNodal,Finset.prod_disjiUnion]
    exact Finset.prod_congr rfl fun i _ => nodal i
  have size (i : Fin b) : (nodes i).card = d := by
    rw [← poolingNodal_natDegree, ← nodal i, (hg i).natDegree_map φ]
    exact (hsfactor (e i)).2.2
  have label (i : Fin b) (x : h.SplittingField) (hx : x ∈ nodes i) :
      (v.map φ).eval x = φ (w i) := by
    have root : (g i).eval₂ φ x = 0 := by
      rw [← Polynomial.eval_map,nodal i,poolingNodal,eval_prod]
      exact Finset.prod_eq_zero hx (by simp)
    rw [Polynomial.eval_map, ← AdjoinRoot.lift_mk root v, hmk, AdjoinRoot.lift_of]
  have hdlt : d < p := by
    obtain ⟨q,hq⟩ := hsne
    let _ : Nonempty s := ⟨⟨q,hq⟩⟩
    have hcard : 1 ≤ Fintype.card s := Fintype.card_pos
    have H := Nat.mul_le_mul_right d hcard
    rw [one_mul,← hsdeg] at H
    exact H.trans_lt hpN
  have hd : (d : ZMod p) ≠ 0 := newton_index_ne_zero hdlt le_rfl dpos
  let T := buildBerlekampMomentTables h.coeff A (firstPassMinor o) 1
  let M := evalBerlekampMomentTables T (t : ZMod p)
  have hJ : (1 : SqMat b (ZMod p)) * pivotMinor A (firstPassMinor o) = 1 := by
    rw [one_mul,hρ]
  obtain ⟨V,Q,hV,hVQ,hQV⟩ := berlekampMoment_changeMatrices B E
  let U : (SqMat b (ZMod p))ˣ := ⟨Q,V,hQV,hVQ⟩
  have hjoin : V * M = Matrix.diagonal w * V :=
    berlekampMomentTable_intertwines h hm A (firstPassMinor o) 1 hJ S B hbind E V hV _
  have hconj : M = (U : SqMat b (ZMod p)) * Matrix.diagonal w * (↑U⁻¹ : SqMat b (ZMod p)) := by
    change M = Q * Matrix.diagonal w * V
    calc
      M = Q * (V*M) := by rw [← mul_assoc,hQV,one_mul]
      _ = Q * Matrix.diagonal w * V := by rw [hjoin,mul_assoc]
  have hbp : b < p := (Nat.sub_le _ _).trans_lt hpN
  have hu : ∀ j : ℕ, 0 < j → j ≤ b → (j : ZMod p) ≠ 0 :=
    fun j hj hjb => newton_index_ne_zero hbp hjb hj
  have hdiag : Matrix.diagonal w =
      ((1 : (SqMat b (ZMod p))ˣ) : SqMat b (ZMod p)) * Matrix.diagonal w *
      (↑(1 : (SqMat b (ZMod p))ˣ)⁻¹ : SqMat b (ZMod p)) := by simp
  change ∀ k ≤ b, ∀ i ≤ k, (quotientFL h v d k).2 i = (faddeev M k).2 i
  intro k hk i hi
  rw [(quotientFL_diag h v hm d hd φ nodes apart hn size hsfull w label k).2]
  exact ((faddeev_run_correct (Matrix.diagonal w) 1 w hdiag hu k hk).2 i hi).trans
    (((faddeev_run_correct M U w hconj hu k hk).2 i hi).symm)

/-- Same short-circuit schedule and actual selected label as runFirstPassFL,
    without constructing the b³ cached moment tables on the computation side. -/
noncomputable def runFirstPassQuotientFL {Context : Type*}
    (splitter : BalancedSplitPort p Context) (c : Context)
    (h : (ZMod p)[X]) (hp : 0 < h.natDegree) (d : ℕ) : Option (Result p) := do
  let o ← buildFirstPassKernel (matrix h.natDegree h.coeff p) hp
  let A := firstPassMatrix o
  let b := h.natDegree-o.pivots
  if b = 0 then none
  else if b = 1 then some ⟨[h],none⟩
  else do
    let (t,F,v) ← firstComputedSplitWithLabel
      (fun t => berlekampNativeMomentLabel h A (t : ZMod p))
      (fun v => quotientNumericMomentFromLabel h v d b) (List.range (b^3+1))
    let xs ← splitter.run c F
    pure ⟨xs.map (nativeGcd h v),some ⟨t,F,v,xs⟩⟩

theorem runFirstPassQuotientFL_eq {Context : Type*}
    (splitter : BalancedSplitPort p Context) (c : Context)
    (h : (ZMod p)[X]) (hm : h.Monic) (hs : Squarefree h) (hp : 0 < h.natDegree)
    (hpN : h.natDegree < p) (d : ℕ) (dpos : 0 < d)
    (equal : ∀ g : (ZMod p)[X], g.Monic → Irreducible g → g ∣ h → g.natDegree = d) :
    runFirstPassQuotientFL splitter c h hp d = runFirstPassFL splitter c h hp := by
  obtain ⟨o,ok⟩ := buildFirstPassKernel_total (matrix h.natDegree h.coeff p) hp
  let b := h.natDegree-o.pivots
  let A := firstPassMatrix o
  let T := buildBerlekampMomentTables h.coeff A (firstPassMinor o) 1
  have eq : quotientNumericMoment h A d = numericMoment T := by
    funext t
    unfold quotientNumericMoment quotientNumericMomentFromLabel numericMoment
    apply congrArg (ExactMonic.poly (b+1))
    funext i
    simp only [numericMomentCoeffs]
    by_cases H : i ≤ h.natDegree-o.pivots
    · simp only [ite_eq_left H]
      exact quotientFL_firstPass_coeffs h hm hs hp hpN d dpos equal o ok t b le_rfl
        (b-i) (Nat.sub_le _ _)
    · simp only [ite_eq_right H]
  let finish (moments : ℕ → (ZMod p)[X]) : Option (Result p) :=
    if b = 0 then none
    else if b = 1 then some ⟨[h],none⟩
    else do
      let (t,F) ← firstComputedSplit moments (List.range (b^3+1))
      let v := berlekampNativeMomentLabel h A (t : ZMod p)
      let xs ← splitter.run c F
      pure ⟨xs.map (nativeGcd h v),some ⟨t,F,v,xs⟩⟩
  let label := fun t : ℕ => berlekampNativeMomentLabel h A (t : ZMod p)
  let tests := List.range (b^3+1)
  have pick : firstComputedSplitWithLabel label
      (fun v => quotientNumericMomentFromLabel h v d b) tests =
      (firstComputedSplit (quotientNumericMoment h A d) tests).map
        (fun q => (q.1,q.2,label q.1)) :=
    firstComputedSplitWithLabel_eq label (fun v => quotientNumericMomentFromLabel h v d b) tests
  simp only [runFirstPassQuotientFL,runFirstPassFL,ok,runOnTablesFL]
  change (if b = 0 then none
    else if b = 1 then some ⟨[h],none⟩
    else do
      let (t,F,v) ← firstComputedSplitWithLabel label
        (fun v => quotientNumericMomentFromLabel h v d b) tests
      let xs ← splitter.run c F
      pure ⟨xs.map (nativeGcd h v),some ⟨t,F,v,xs⟩⟩) = finish (numericMoment T)
  rw [← eq, pick]
  dsimp only [finish]
  cases firstComputedSplit (quotientNumericMoment h A d) tests with
  | none => rfl
  | some hit => cases hit; rfl

theorem runFirstPassFL_eq {Context : Type*} (splitter : BalancedSplitPort p Context)
    (c : Context) (h : (ZMod p)[X]) (hm : h.Monic) (hs : Squarefree h) (hp : 0 < h.natDegree)
    (hsmall : (canonicalFactors h).length ^ 3 < p) :
    runFirstPassFL splitter c h hp = runFirstPass semanticCharpoly splitter c h hp := by
  obtain ⟨o,ok⟩ := buildFirstPassKernel_total (matrix h.natDegree h.coeff p) hp
  simp only [runFirstPassFL, runFirstPass, ok]
  exact runOnTablesFL_eq splitter c h _ _ (numericMoment_of_firstPass h hm hs hp hsmall o ok)

/-- End-to-end P11 mathematical caller. No *characteristic polynomial*
port or discovery-success packet is needed from the caller. The complete
balanced roots of the selected split polynomial remain a named P12+
interface with explicit valid primary setup. -/
theorem runFirstPassFL_correct {Context : Type*} (splitter : BalancedSplitPort p Context)
    (c : Context) (h : (ZMod p)[X]) (hm : h.Monic) (hs : Squarefree h) (hp : 0 < h.natDegree)
    (hsmall : (canonicalFactors h).length ^ 3 < p)
    (hready : 1 < (canonicalFactors h).length → splitter.ready c (canonicalFactors h).length) :
    ∃ r, runFirstPassFL splitter c h hp = some r ∧
      ValidIssue splitter c (canonicalFactors h).length h r ∧
      r.factors.Perm (canonicalFactors h) ∧ r.factors.prod = h ∧ r.factors.Nodup ∧
      (∀ g, g ∈ r.factors ↔ Irreducible g ∧ g.Monic ∧ g ∣ h) ∧
      ∃ (o : FirstPassKernel (ZMod p) h.natDegree),
        buildFirstPassKernel (matrix h.natDegree h.coeff p) hp = some o ∧
        ∀ i, r.issue = some i →
          let A := firstPassMatrix o
          let T := buildBerlekampMomentTables h.coeff A (firstPassMinor o) 1
          firstComputedSplit (numericMoment T)
            (List.range ((h.natDegree-o.pivots)^3+1)) = some (i.t,i.F) ∧
            i.label = berlekampNativeMomentLabel h A (i.t : ZMod p) := by
  obtain ⟨r,hr,hguard,hperm,hprod,hnd,hmem,o,ok,htrace⟩ :=
    runFirstPass_correct semanticCharpoly splitter c h hm hs hp hsmall hready
  refine ⟨r,(runFirstPassFL_eq splitter c h hm hs hp hsmall).trans hr,hguard,
    hperm,hprod,hnd,hmem,o,ok,?_⟩
  intro i hi
  obtain ⟨hfirst,hF,hv⟩ := htrace i hi
  refine ⟨?_,hv⟩
  rw [firstComputedSplit_eq_firstParameter _ (numericMoment_of_firstPass h hm hs hp hsmall o ok),
    hfirst, Option.map_some, hF]
  rfl

example {Context : Type*} (splitter : BalancedSplitPort p Context) (c : Context)
    (h : (ZMod p)[X]) (A : Matrix (Fin h.natDegree) (Fin 1) (ZMod p))
    (T : BerlekampCachedTables (ZMod p) 1) :
    runOnTablesFL splitter c h A T = some ⟨[h],none⟩ := by simp [runOnTablesFL]

example {Context : Type*} (splitter : BalancedSplitPort p Context) (c : Context)
    (h : (ZMod p)[X]) (A : Matrix (Fin h.natDegree) (Fin 0) (ZMod p))
    (T : BerlekampCachedTables (ZMod p) 0) :
    runOnTablesFL splitter c h A T = none := by simp [runOnTablesFL]

section NumericControl
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev F11 := ZMod 11

private def coeff11 (i : ℕ) : F11 :=
  if i = 0 then 1 else if i = 2 then 3 else if i = 4 then 1 else 0

private def compiled11 (o : FirstPassKernel F11 4) : List F11 × List F11 :=
  let T := buildBerlekampMomentTables coeff11 (firstPassMatrix o) (firstPassMinor o) 1
  let c0 := numericMomentCoeffs T 0
  let c1 := numericMomentCoeffs T 1
  ((List.range (4-o.pivots+1)).map c0, (List.range (4-o.pivots+1)).map c1)

-- Actual coefficient input, native first-pass basis, cached moment matrices,
-- then numeric recurrence: (Y-1)^2 vs (Y-3)(Y-7), ascending coefficients.
set_option maxRecDepth 16384 in
example :
    (buildFirstPassKernel (matrix 4 coeff11 11) (by decide)).map compiled11 =
      some ([1,9,1],[10,1,1]) := by decide +kernel

end NumericControl


end PrimeFieldFactorization.NativeBerlekampCaller
