module

public import FactorizationAlgebra.RetainedDenseMarkPhase

/-! Materialized dense weighted Y-regularization on an original selected
fraction. This implements the actual positive Y-strips and early split,
and retains the checked zero-strip branch, over the same base chart. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {q d v w u : ℕ}

local notation "poly" => denseCertificatePolynomial

/-- Fully materialized rectangle, avoiding repeated evaluation of a
preceding Y-strip when multiple coefficients of its rows are read. -/
abbrev DenseYPacket (K : Type) (q w : ℕ) := Vector (Vector K w) q

def denseYRead (a : DenseYPacket K q w) (j : ℕ) : DenseMaskRow K w :=
  if h : j < q then
    let r := a[j]
    fun i => r[i.val]
  else fun _ => 0

def denseYPad (a : Fin q → DenseMaskRow K u) (w : ℕ) : DenseYPacket K q w :=
  Vector.ofFn fun j => Vector.ofFn (denseMarkResize (a j) w)

noncomputable def denseYPoly (a : DenseYPacket K q w) : K[X][X] :=
  denseAffineRawPolynomial (fun j : Fin q => denseYRead a j.val)

omit [DecidableEq K] in
private theorem densePolynomial_zero {k : ℕ} : poly (fun _ : Fin k => (0 : K)) = 0 := by
  simp [denseCertificatePolynomial]

omit [DecidableEq K] in
private theorem rawY_coeff (a : Fin q → DenseMaskRow K w) (j : ℕ) :
    (denseAffineRawPolynomial a).coeff j = if h : j < q then poly (a ⟨j,h⟩) else 0 := by
  rw [denseAffineRawPolynomial,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hj : j < q
  · rw [dite_eq_left hj,Finset.sum_eq_single (⟨j,hj⟩ : Fin q)]
    · simp
    · intro i _ hi
      exact ite_eq_right (fun hs => hi (Fin.ext hs.symm))
    · simp
  · rw [dite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i _
    exact ite_eq_right (show j ≠ i.val from fun he => hj (he ▸ i.isLt))

omit [DecidableEq K] in
theorem denseYPoly_coeff (a : DenseYPacket K q w) (j : ℕ) :
    (denseYPoly a).coeff j = poly (denseYRead a j) := by
  rw [denseYPoly,rawY_coeff]
  by_cases hj : j < q
  · rw [dite_eq_left hj]
  · rw [dite_eq_right hj,denseYRead,dite_eq_right hj,densePolynomial_zero]

omit [DecidableEq K] in
theorem denseYPad_exact (a : Fin q → DenseMaskRow K u) (h : u ≤ w) :
    denseYPoly (denseYPad a w) = denseAffineRawPolynomial a := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [denseYPoly_coeff,rawY_coeff,denseYRead]
  by_cases hj : j < q
  · simp only [dite_eq_left hj,denseYPad,Vector.getElem_ofFn]
    exact denseMarkResize_pad (a ⟨j,hj⟩) h
  · simp only [dite_eq_right hj,densePolynomial_zero]

/-- Comparison traverses the actual bounded rows. No sparse equality
test is run by the regularizer. -/
def denseYRowsSame (a b : DenseMaskRow K w) : Bool :=
  decide (∀ i, a i = b i)

theorem denseYRowsSame_exact (a b : DenseMaskRow K w) :
    denseYRowsSame a b = true ↔ poly a = poly b := by
  rw [denseYRowsSame,decide_eq_true_eq]
  constructor
  · intro h
    rw [funext h]
  · intro h i
    have H := congrArg (fun x : K[X] => x.coeff i.val) h
    simpa [denseCertificatePolynomial_coeff,denseCertificateRead,i.isLt] using H

/-- Check the actual reduced X-remainder of the Y-constant row. -/
def denseYDividesConstant (f : DenseMaskRow K w) (a : DenseYPacket K q w) : Bool :=
  denseYRowsSame (denseMarkRem f (denseYRead a 0)) (fun _ => 0)

private theorem denseYDividesConstant_exact (f : DenseMaskRow K w) (hm : (poly f).Monic)
    (a : DenseYPacket K q w) :
    denseYDividesConstant f a = true ↔ (denseYPoly a).coeff 0 %ₘ poly f = 0 := by
  rw [denseYDividesConstant,denseYRowsSame_exact,denseMarkRem_exact _ _ hm,
    densePolynomial_zero,denseYPoly_coeff]

/-- Use the same nonzero rows and X-degrees as the original weighted
fuel. In particular zero padded rows contribute no fictitious fuel. -/
def denseYWeight (a : DenseYPacket K q w) : ℕ :=
  ((Finset.range q).filter fun j => !denseYRowsSame (denseYRead a j) (fun _ => 0)).sup
    (fun j => q * denseMaskDegree (denseYRead a j) + j)

theorem denseYWeight_exact (a : DenseYPacket K q w) :
    denseYWeight a = branchRowWeight q (denseYPoly a) := by
  unfold denseYWeight branchRowWeight
  congr 1
  · apply Finset.filter_congr
    intro j _
    rw [Bool.not_eq_true',← Bool.not_eq_true,denseYRowsSame_exact,densePolynomial_zero,denseYPoly_coeff]
  · funext j
    rw [denseMaskDegree_exact,denseYPoly_coeff]

variable [NeZero q]

/-- Explicit Y division under Y^q=F. Shift every existing row down by
one and wrap the actual constant row's X-quotient into row q−1. -/
def denseStripBranchY (f : DenseMaskRow K w) (a : DenseYPacket K q w) : DenseYPacket K q w :=
  let c := Vector.ofFn (denseMaskDiv (denseYRead a 0) f).1
  Vector.ofFn fun j => if h : j.val+1 < q then a[j.val+1] else c

theorem denseStripBranchY_exact (f : DenseMaskRow K w) (hm : (poly f).Monic)
    (a : DenseYPacket K q w) :
    denseYPoly (denseStripBranchY f a) = stripBranchY (poly f) q (denseYPoly a) := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro j
  rw [denseYPoly_coeff,stripBranchY_coeff,denseYPoly_coeff,denseYPoly_coeff]
  by_cases hj : j < q
  · unfold denseYRead
    simp only [dite_eq_left hj,denseStripBranchY,Vector.getElem_ofFn]
    by_cases h : j+1 < q
    · have hlast : j ≠ q-1 := by omega
      simp only [dite_eq_left h,ite_eq_right hlast,add_zero]
    · have hlast : j = q-1 := by omega
      simp only [dite_eq_right h,ite_eq_left hlast,densePolynomial_zero,zero_add]
      -- Read the actual constant row quotient used in the wrap.
      simpa only [Vector.getElem_ofFn,denseYRead] using (denseMaskDiv_exact (denseYRead a 0) f hm).1
  · have hj' : ¬ j+1 < q := by omega
    have hlast : j ≠ q-1 := by have := NeZero.pos q; omega
    simp only [denseYRead,dite_eq_right hj,dite_eq_right hj',ite_eq_right hlast,densePolynomial_zero,add_zero]

inductive DenseYBranch (K : Type) (q w : ℕ)
  | regular (num den : DenseYPacket K q w)
  | split (left right : DenseMaskRow K w)

noncomputable def DenseYBranch.view : DenseYBranch K q w → BranchRegularOrSplitOutput K
  | .regular a b => .regular (denseYPoly a) (denseYPoly b)
  | .split g c => .split (poly g) (poly c)

/-- Same test and guard order as the sparse branch specification.
Early split preserves the actual computed gcd and exact quotient. -/
def denseYRegularize (f : DenseMaskRow K w) :
    ℕ → DenseYPacket K q w → DenseYPacket K q w → Option (DenseYBranch K q w)
  | 0, a, b =>
    let g := denseMaskGcd f (denseYRead b 0)
    if denseYRowsSame g (denseMarkConst 1) then some (.regular a b)
    else if denseYRowsSame g f then none
    else some (.split g (denseMaskDiv f g).1)
  | n+1, a, b =>
    let g := denseMaskGcd f (denseYRead b 0)
    if denseYRowsSame g (denseMarkConst 1) then some (.regular a b)
    else if denseYRowsSame g f then
      if denseYDividesConstant f a && denseYDividesConstant f b then
        denseYRegularize f n (denseStripBranchY f a) (denseStripBranchY f b)
      else none
    else some (.split g (denseMaskDiv f g).1)

omit [DecidableEq K] [NeZero q] in
private theorem denseYConstOne_exact (hw : 0 < w) :
    poly (denseMarkConst (K := K) (w := w) 1) = 1 := by
  ext i
  rw [denseCertificatePolynomial_coeff,coeff_one]
  by_cases hi : i < w
  · simp [denseMarkConst,denseCertificateRead,hi]
  · simp [denseCertificateRead,hi,show i ≠ 0 by omega]

/-- The state and apparent fuel are the same in both implementations;
this is exact even for a refusal or a positive sequence of Y divisions. -/
theorem denseYRegularize_exact (f : DenseMaskRow K w) (hm : (poly f).Monic)
    (fuel : ℕ) (a b : DenseYPacket K q w) :
    (denseYRegularize f fuel a b).map DenseYBranch.view =
      branchRegularOrSplit (poly f) q fuel (denseYPoly a) (denseYPoly b) := by
  have hw : 0 < w := by
    by_contra! h
    have H := denseCertificatePolynomial_coeff f (poly f).natDegree
    rw [coeff_natDegree,hm.leadingCoeff] at H
    exact one_ne_zero (H.trans (by simp [denseCertificateRead,show ¬(poly f).natDegree < w by omega]))
  have gg (b : DenseYPacket K q w) :
      poly (denseMaskGcd f (denseYRead b 0)) = branchDenomGcd (poly f) (denseYPoly b) := by
    rw [denseMaskGcd_exact,branchDenomGcd,denseYPoly_coeff]
  have hMonic (b : DenseYPacket K q w) : (poly (denseMaskGcd f (denseYRead b 0))).Monic := by
    rw [gg,branchDenomGcd]
    exact monic_normalize (fun h => hm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h).1)
  have hc (b : DenseYPacket K q w) :
      poly (denseMaskDiv f (denseMaskGcd f (denseYRead b 0))).1 =
        poly f /ₘ branchDenomGcd (poly f) (denseYPoly b) := by
    rw [(denseMaskDiv_exact _ _ (hMonic b)).1,gg]
  have h1 (b : DenseYPacket K q w) :
      denseYRowsSame (denseMaskGcd f (denseYRead b 0)) (denseMarkConst 1) = true ↔
        branchDenomGcd (poly f) (denseYPoly b) = 1 := by
    rw [denseYRowsSame_exact,denseYConstOne_exact hw,gg]
  have hF (b : DenseYPacket K q w) :
      denseYRowsSame (denseMaskGcd f (denseYRead b 0)) f = true ↔
        branchDenomGcd (poly f) (denseYPoly b) = poly f := by
    rw [denseYRowsSame_exact,gg]
  induction fuel generalizing a b with
  | zero =>
    simp only [denseYRegularize,branchRegularOrSplit,h1,hF]
    split
    · rfl
    · split
      · rfl
      · simp only [Option.map_some,DenseYBranch.view,gg,hc]
  | succ n ih =>
    simp only [denseYRegularize,branchRegularOrSplit,h1,hF]
    split <;> try split
    · rfl
    · simp only [Bool.and_eq_true,denseYDividesConstant_exact _ hm]
      split
      · rw [ih,denseStripBranchY_exact _ hm,denseStripBranchY_exact _ hm]
      · rfl
    · simp only [Option.map_some,DenseYBranch.view,gg,hc]

/-- Fuel is obtained from the literal denominator packet. -/
def denseYWeightedRegularize (f : DenseMaskRow K w) (a b : DenseYPacket K q w) :
    Option (DenseYBranch K q w) :=
  denseYRegularize f (denseYWeight b) a b

theorem denseYWeightedRegularize_exact (f : DenseMaskRow K w) (hm : (poly f).Monic)
    (a b : DenseYPacket K q w) :
    (denseYWeightedRegularize f a b).map DenseYBranch.view =
      branchWeightedRegularOrSplit (poly f) q (denseYPoly a) (denseYPoly b) := by
  rw [denseYWeightedRegularize,denseYWeight_exact,denseYRegularize_exact _ hm,
    branchWeightedRegularOrSplit]

section Continuation
variable [Fintype K]

abbrev DenseYFactorReply (K : Type) (q w : ℕ) :=
  (DenseMaskRow K w × DenseMaskRow K w) ⊕ (K × Fin q × DenseMaskRow K w × DenseMaskRow K w)

noncomputable def denseYFactorView :
    DenseYFactorReply K q w → PreparedScalarS2FactorReply F q
  | .inl (g,c) => .inl (poly g,poly c)
  | .inr (γ,j,g,c) => .inr (γ,j,poly g,poly c)

/-- Only regular returns call the scalar port. An early factor is
returned unchanged and does not visit the root or mask computation. -/
def finishDenseYBranch (f : DenseMaskRow K w) (port : RetainedScalarRootPort K q)
    (ζ : K) (masks : Fin q → DenseMaskRow K w) : DenseYBranch K q w → Option (DenseYFactorReply K q w)
  | .split g c => some (.inl (g,c))
  | .regular a b =>
    (denseRegularMarked f (denseYRead a 0) (denseYRead b 0) port ζ masks).bind fun (γ,P) =>
      (denseFinishRetainedMasks f P).map fun (j,g,c) => .inr (γ,j,g,c)

noncomputable def finishSparseYBranch (hm : F.Monic) (port : RetainedScalarRootPort K q)
    (ζ : K) (M : Fin q → MarkAlgebra F) :
    BranchRegularOrSplitOutput K → Option (PreparedScalarS2FactorReply F q)
  | .split g c => some (.inl (g,c))
  | .regular A B => (port.run (retainedNormFromRegularRows F q hm A B)).bind fun γ =>
      finishPreparedScalarS2 hm (.inr (γ,
        ramificationLabelTest M (branchS2PhaseMask F q ζ (branchS2Normalized F γ A B))))

theorem finishDenseYBranch_exact (f : DenseMaskRow K w) (hf : poly f = F) (hm : F.Monic)
    (port : RetainedScalarRootPort K q) (ζ : K)
    (masks : Fin q → DenseMaskRow K w) (M : Fin q → MarkAlgebra F)
    (hM : ∀ j, AdjoinRoot.mk F (poly (masks j)) = M j) (out : DenseYBranch K q w) :
    (finishDenseYBranch f port ζ masks out).map denseYFactorView =
      finishSparseYBranch hm port ζ M out.view := by
  cases out with
  | split g c => rfl
  | regular a b =>
    have H := denseRegularMarked_exact hf hm (denseYRead a 0) (denseYRead b 0)
      port ζ masks M hM (denseYPoly a) (denseYPoly b) (denseYPoly_coeff a 0).symm
        (denseYPoly_coeff b 0).symm
    let V (γ : K) := ramificationLabelTest M
      (branchS2PhaseMask F q ζ (branchS2Normalized F γ (denseYPoly a) (denseYPoly b)))
    let z := port.run (retainedNormFromRegularRows F q hm (denseYPoly a) (denseYPoly b))
    change (denseRegularMarked f (denseYRead a 0) (denseYRead b 0) port ζ masks).map
      (fun (γ,P) => (γ,fun j => poly (P j))) =
        z.map (fun γ => (γ,fun j => AdjoinRoot.modByMonicHom hm (V γ j))) at H
    cases hs : z with
    | none =>
      rw [hs,Option.map_none] at H
      have h := Option.map_eq_none_iff.mp H
      rw [finishDenseYBranch,h,DenseYBranch.view,finishSparseYBranch]
      change _ = z.bind _
      rw [hs]
      rfl
    | some γ =>
      rw [hs,Option.map_some] at H
      cases hd : denseRegularMarked f (denseYRead a 0) (denseYRead b 0) port ζ masks with
      | none => rw [hd,Option.map_none] at H; contradiction
      | some o =>
        obtain ⟨γ₀,P⟩ := o
        rw [hd,Option.map_some] at H
        obtain ⟨hγ,hP⟩ := Prod.mk.inj (Option.some.inj H)
        subst γ₀
        have E := denseFinishRetainedMasks_exact hm (V γ) f P hf (fun j => congrFun hP j)
        rw [finishDenseYBranch,hd,Option.bind_some,DenseYBranch.view,finishSparseYBranch]
        change _ = z.bind (fun γ => finishPreparedScalarS2 hm (.inr (γ,V γ)))
        rw [hs,Option.bind_some,finishPreparedScalarS2]
        have EE := congrArg (Option.map (fun x : Fin q × K[X] × K[X] => (Sum.inr (γ,x) :
          PreparedScalarS2FactorReply F q))) E
        simpa only [Option.map_map,Function.comp_def,denseYFactorView] using EE

/-- Direct continuation over the real selected fraction's dense packets. -/
def callDenseFactorFreeSplit (f : DenseMaskRow K w) (a : AffineSupportFractionPacket K q)
    (port : RetainedScalarRootPort K q) (ζ : K) (masks : Fin q → DenseMaskRow K w) :
    Option (DenseYFactorReply K q w) :=
  (denseYWeightedRegularize f (denseYPad a.num w) (denseYPad a.den w)).bind
    (finishDenseYBranch f port ζ masks)

/-- Full sparse-specification equality with arbitrary positive strips
and both factor tags. The only representation hypotheses are padding,
nonzero original rows and the same authenticated valuation masks. -/
theorem callDenseFactorFreeSplit_exact (f : DenseMaskRow K w) (hf : poly f = F) (hm : F.Monic)
    (a : AffineSupportFractionPacket K q) (hnw : a.numWidth ≤ w) (hdw : a.denWidth ≤ w)
    (hn : a.rows.num ≠ 0) (hd : a.rows.den ≠ 0)
    (port : RetainedScalarRootPort K q) (ζ : K)
    (masks : Fin q → DenseMaskRow K w) (M : Fin q → MarkAlgebra F)
    (hM : ∀ j, AdjoinRoot.mk F (poly (masks j)) = M j) :
    (callDenseFactorFreeSplit f a port ζ masks).map denseYFactorView =
      (callFactorFreeCorrection hm port ζ M a).bind (finishPreparedScalarS2 hm) := by
  have hPoly : (denseYWeightedRegularize f (denseYPad a.num w) (denseYPad a.den w)).map
       DenseYBranch.view =
      branchWeightedRegularOrSplit F q a.rows.num a.rows.den := by
    rw [denseYWeightedRegularize_exact f (hf.symm ▸ hm),hf,
      denseYPad_exact a.num hnw,denseYPad_exact a.den hdw]
    rfl
  rw [callDenseFactorFreeSplit,callFactorFreeCorrection,callFactorFreeCorrectionAtCard,ite_eq_left (And.intro hn hd),← hPoly]
  cases h : denseYWeightedRegularize f (denseYPad a.num w) (denseYPad a.den w) with
  | none => rfl
  | some out =>
    simp only [Option.bind_some,Option.map_some]
    rw [finishDenseYBranch_exact f hf hm port ζ masks M hM out]
    cases out with
    | split g c => rfl
    | regular a b =>
      simp only [DenseYBranch.view,finishSparseYBranch]
      simp only [retainedNormFromRegularRows]
      cases port.run (retainedNormFromRegularRowsAtCard F q (Fintype.card K) hm (denseYPoly a) (denseYPoly b)) <;> rfl

/-- Literal retained runner. The same chosen packet and index survive
either tag, with dense arithmetic from regularization to final quotient. -/
def runDenseFactorFreeSplit (d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ)
    (port : RetainedScalarRootPort K q) (masks : ℕ → Fin q → DenseMaskRow K u) :
    Option (ℕ × (Σ a : AffineSupportFractionPacket K q,
      Option (DenseYFactorReply K q (max v (max u (max a.numWidth a.denWidth)))))) :=
  (runFactorFreeRetainedCorrection d ζ f A N).map fun (t,a) =>
    let w := max v (max u (max a.numWidth a.denWidth))
    (t,⟨a,callDenseFactorFreeSplit (denseMarkResize f w) a port ζ
      (fun j => denseMarkResize (masks t j) w)⟩)

end Continuation

end PrimeFieldFactorization.RiemannRoch
