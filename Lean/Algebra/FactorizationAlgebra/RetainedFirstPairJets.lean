module

public import FactorizationAlgebra.RetainedMountedFirstFrame
public import FactorizationAlgebra.RetainedQuotientBranchResidues

/-! The two original marks are independent bounded quotient variables. At the
first ramified edge the same central denominator has Hasse order one or two.
The finite read uses the corresponding short numerator jets and a common
inverse. Phase acquisition and the leading frame are not part of this read. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FirstPairJets

open ExactMonic QuotientBranchResidues

variable {K : Type} [Field K] {n s : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

def rowPreimage (l : J) : J :=
  if h : 0 < l.val then ⟨l.val-1, by have := l.isLt; omega⟩ else Fin.last n

def rowShift (d : ℕ) (b i l : J) : ℕ :=
  firstMarkInfinityShift d b (rowPreimage l) i

def rowScalar (ζ : K) (b i l : J) : K :=
  firstMarkPhaseCoeff ζ b (rowPreimage l) i

def rowLinear (b l : J) : Bool := decide ((rowPreimage l).val < Q-b.val)

private theorem beforeFold_poly (d : ℕ) (ζ t : K) (b i j : J) :
    φ ((DenseN4Wrap.firstColumnBeforeFold d ζ t b i).rows j) =
      (C (firstMarkPhaseCoeff ζ b j i) * X^firstMarkInfinityShift d b j i) *
        (if j.val < Q-b.val then X-C t else 1) := by
  let a := fun k : J =>
    DenseN4Wrap.scale (DenseN4Wrap.monomialRow (firstMarkPhaseCoeff ζ b k i)
      (firstMarkInfinityShift d b k i)) (DenseN4Wrap.firstColumnRaw t b k)
  have readRaw (k : J) :
      φ ((DenseN4Wrap.firstColumnRaw t b k).rows j) =
        if j = k then (if k.val < Q-b.val then X-C t else 1) else 0 := by
    change φ (firstMarkNormAtom t (decide (k.val < Q-b.val)) k j) = _
    by_cases hj : j = k
    · subst k
      by_cases h : j.val < Q-b.val
      · rw [show firstMarkNormAtom t (decide (j.val < Q-b.val)) j j =
          DenseN4Wrap.firstLinear t by funext l; simp [firstMarkNormAtom,DenseN4Wrap.firstLinear,h]]
        simp [h,DenseN4Wrap.firstLinear_exact]
      · have E : firstMarkNormAtom t (decide (j.val < Q-b.val)) j j =
            fun l => if l.val = 0 then 1 else 0 := by
          funext l
          simp [firstMarkNormAtom,h]
        rw [E,ite_eq_left rfl,ite_eq_right h]
        simp [denseCertificatePolynomial,Fin.sum_univ_succ]
    · have E : firstMarkNormAtom t (decide (k.val < Q-b.val)) k j = 0 := by
        funext l
        simp [firstMarkNormAtom,hj]
      rw [E,ite_eq_right hj]
      simp [denseCertificatePolynomial]
  have readA (k : J) : φ ((a k).rows j) =
      (C (firstMarkPhaseCoeff ζ b k i) * X^firstMarkInfinityShift d b k i) *
        (if j = k then (if k.val < Q-b.val then X-C t else 1) else 0) := by
    simp only [a,DenseN4Wrap.scale,DenseRefreshMod.convolution_exact,
      DenseN4Wrap.monomialRow_exact,readRaw]
  have readSum : φ ((DenseN4Wrap.sumBlocks a).rows j) = ∑ k : J, φ ((a k).rows j) := by
    ext x
    rw [denseCertificatePolynomial_coeff,finsetSum_coeff]
    simp only [denseCertificatePolynomial_coeff,DenseN4Wrap.sumBlocks]
    by_cases h : x < (Finset.univ.sup fun k : J => (a k).width)
    · rw [denseCertificateRead,dite_eq_left h]
    · rw [denseCertificateRead,dite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro k _
      exact dite_eq_right (fun hx => h (hx.trans_le (Finset.le_sup (f := fun k : J => (a k).width) (Finset.mem_univ k))))
  change φ ((DenseN4Wrap.sumBlocks a).rows j) = _
  rw [readSum,Finset.sum_eq_single j,readA,ite_eq_left rfl]
  · intro k _ h
    rw [readA,ite_eq_right (Ne.symm h),mul_zero]
  · simp

private theorem column_poly (hn : 1 < Q) (f : DenseMaskRow K s)
    (d : ℕ) (ζ t : K) (b i l : J) :
    φ ((DenseN4Wrap.firstFraction hn f d ζ t b i).num l) =
      (C (rowScalar ζ b i l) * X^rowShift d b i l) *
        (if rowLinear b l then X-C t else 1) * (if l.val = 0 then φ f else 1) := by
  let a := DenseN4Wrap.firstColumnBeforeFold d ζ t b i
  let y : J := ⟨1,hn⟩
  have E (k : Fin (1+(a.width+s))) :
      (DenseN4Wrap.firstFraction hn f d ζ t b i).num l k =
        denseCertificateRead (denseAffineFoldColumn (w := a.width+s) f a.rows y l) k.val := by
    change (∑ j : J, denseAffineConvolution ((DenseN4Wrap.oneY (K := K) hn).rows j)
      (denseAffineFoldColumn (w := a.width+s) f a.rows j l) k.val) = _
    rw [Finset.sum_eq_single y]
    · unfold denseAffineConvolution
      rw [Finset.sum_eq_single (0,k.val)]
      · simp [DenseN4Wrap.oneY,y,denseCertificateRead]
      · intro ij hij hh
        have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        have h0 : ij.1 ≠ 0 := by
          intro h1
          apply hh
          ext <;> omega
        simp [DenseN4Wrap.oneY,denseCertificateRead,h0]
      · simp [Finset.HasAntidiagonal.mem_antidiagonal]
    · intro j _ hj
      unfold denseAffineConvolution
      apply Finset.sum_eq_zero
      intro ij _
      simp [DenseN4Wrap.oneY,denseCertificateRead,hj,y]
    · simp
  have pad {u v : ℕ} (a : Fin u → K) (h : u ≤ v) :
      φ (fun k : Fin v => denseCertificateRead a k.val) = φ a := by
    ext k
    simp only [denseCertificatePolynomial_coeff]
    by_cases hk : k < v
    · rw [denseCertificateRead,dite_eq_left hk]
    · rw [denseCertificateRead,dite_eq_right hk,denseCertificateRead,
        dite_eq_right (fun h' => hk (h'.trans_le h))]
  have P :
      φ ((DenseN4Wrap.firstFraction hn f d ζ t b i).num l) =
        φ (denseAffineFoldColumn (w := a.width+s) f a.rows y l) := by
    rw [show (DenseN4Wrap.firstFraction hn f d ζ t b i).num l =
      fun k : Fin (1+(a.width+s)) =>
        denseCertificateRead (denseAffineFoldColumn (w := a.width+s) f a.rows y l) k.val
      from funext E]
    exact pad _ (Nat.le_add_left _ _)
  rw [P]
  unfold denseAffineFoldColumn
  by_cases h0 : l.val = 0
  · have hy : ¬ y.val ≤ l.val := by simp [y,h0]
    simp only [dite_eq_right hy]
    change φ (DenseRefreshMod.convolution (a.rows _) f) = _
    rw [DenseRefreshMod.convolution_exact]
    have hj : (⟨Q+l.val-y.val, by have := y.isLt; omega⟩ : J) = rowPreimage l := by
      apply Fin.ext
      simp [rowPreimage,h0,y]
    rw [hj, beforeFold_poly]
    simp [rowScalar,rowShift,rowLinear,h0]
  · have hy : y.val ≤ l.val := by dsimp [y]; omega
    simp only [dite_eq_left hy]
    rw [pad _ (by omega)]
    have hj : (⟨l.val-y.val, by have := l.isLt; omega⟩ : J) = rowPreimage l := by
      apply Fin.ext
      simp [rowPreimage,y,show 0 < l.val by omega]
    rw [hj,beforeFold_poly]
    simp [rowScalar,rowShift,rowLinear,h0]


/-- The same literal first column, for the finite and leading
readers. The rare wrap multiplies the indicated row by F once. -/
theorem literal_column (hn : 1 < Q) (f : DenseMaskRow K s)
    (d : ℕ) (ζ t : K) (b i l : J) :
    φ ((DenseN4Wrap.firstFraction hn f d ζ t b i).num l) =
      (C (rowScalar ζ b i l) * X^rowShift d b i l) *
        (if rowLinear b l then X-C t else 1) * (if l.val = 0 then φ f else 1) :=
  column_poly hn f d ζ t b i l

section Bounded

variable [DecidableEq K]
abbrev Word (K : Type) (d e : ℕ) := Fin e → DenseMaskRow K d

def freeze {d e : ℕ} (a : Word K d e) : Word K d e :=
  let v := Vector.ofFn fun i : Fin e => Vector.ofFn (a i)
  fun i j => v[i.val][j.val]

omit [Field K] [DecidableEq K] in
@[simp] theorem freeze_exact {d e : ℕ} (a : Word K d e) : freeze a = a := by
  funext i j
  simp only [freeze,Vector.getElem_ofFn]

def ops (f : DenseMaskRow K s) (d e : ℕ) : CoeffOps (Word K d e) :=
  let O := nestedSecondOps d e (denseCertificateRead f) (denseCertificateRead f)
  { O with add := fun a b => freeze (O.add a b),
           sub := fun a b => freeze (O.sub a b),
           mul := fun a b => freeze (O.mul a b) }

def variableWord {A : Type} (O : CoeffOps A) (d : ℕ) : Fin d → A :=
  fun i => if i.val = 1 then O.one else O.zero

def outer (f : DenseMaskRow K s) (d e : ℕ) : Word K d e :=
  constantVec (nestedFirstOps d (denseCertificateRead f)) e (variableWord (baseOps K) d)

def inner (f : DenseMaskRow K s) (d e : ℕ) : Word K d e :=
  variableWord (nestedFirstOps d (denseCertificateRead f)) e

def scalar (f : DenseMaskRow K s) (d e : ℕ) (c : K) : Word K d e :=
  constantVec (nestedFirstOps d (denseCertificateRead f)) e (constantVec (baseOps K) d c)

end Bounded

section PairModel
variable [DecidableEq K]

variable {F : K[X]} (f : DenseMaskRow K s) (hf : φ f = F)
local notation "F₁" => (F.map (AdjoinRoot.of F))
variable (hm : F.Monic) (hd : 1 < F.natDegree) (he : 1 < (F.map (AdjoinRoot.of F)).natDegree)
variable (t u : K) (ht : F.IsRoot t) (hu : F.IsRoot u)

omit [DecidableEq K] in
include hf in
theorem knownCoeffs (j : ℕ) : denseCertificateRead f j = F.coeff j :=
  (denseCertificatePolynomial_coeff f j).symm.trans (congrArg (fun p : K[X] => p.coeff j) hf)

noncomputable def firstModel : CoeffModel (R := MarkAlgebra F)
    (nestedFirstOps F.natDegree (denseCertificateRead f)) :=
  quotientModel (baseModel K) F hm (Nat.zero_lt_one.trans hd) (denseCertificateRead f)
    (knownCoeffs f hf)

noncomputable def secondModel : CoeffModel (R := RamificationMarkAlgebra F F)
    (nestedSecondOps F.natDegree (F₁).natDegree (denseCertificateRead f) (denseCertificateRead f)) :=
  nestedSecondModel F F hm hm (Nat.zero_lt_one.trans hd) (Nat.zero_lt_one.trans he)
    (denseCertificateRead f) (denseCertificateRead f) (knownCoeffs f hf) (knownCoeffs f hf)

noncomputable def model : FibreRead (ops f F.natDegree (F₁).natDegree) K :=
  let M := secondModel f hf hm hd he
  let ε := ramificationPairProjection F F t u ht hu
  ⟨fun a => ε (M.read a),
    by simp only [ops,M.zero_spec,map_zero],
    by simp only [ops,M.one_spec,map_one],
    fun a b => by simp only [ops,freeze_exact,M.add_spec,map_add],
    fun a b => by simp only [ops,freeze_exact,M.sub_spec,map_sub],
    fun a b => by simp only [ops,freeze_exact,M.mul_spec,map_mul]⟩

private theorem readVariable {A R : Type} [CommRing R] {O : CoeffOps A}
    (m : CoeffModel (R := R) O) (d : ℕ) (hd : 1 < d) :
    readVector m (variableWord O d) = X := by
  ext j
  rw [coeff_readVector,coeff_X]
  by_cases hj : j < d
  · rw [dite_eq_left hj]
    by_cases h : j = 1 <;> simp [variableWord,h,m.one_spec,m.zero_spec]
  · have hnot : j ≠ 1 := by omega
    simp [hj,hnot]

theorem model_outer :
    (model f hf hm hd he t u ht hu).eval (outer f F.natDegree (F₁).natDegree) = t := by
  let M := firstModel f hf hm hd
  change ramificationPairProjection F F t u ht hu
    (AdjoinRoot.mk F₁ (readVector M (constantVec _ _
      (variableWord (baseOps K) F.natDegree)))) = t
  rw [readVector_constant _ _ (Nat.zero_lt_one.trans he)]
  change ramificationPairProjection F F t u ht hu (AdjoinRoot.of F₁
    (AdjoinRoot.mk F (readVector (baseModel K) (variableWord (baseOps K) F.natDegree)))) = t
  rw [readVariable _ _ hd]
  rw [show ramificationPairProjection F F t u ht hu
    (AdjoinRoot.of F₁ (AdjoinRoot.mk F X)) = markSpecialization F t ht (AdjoinRoot.mk F X) by
      simp [ramificationPairProjection]]
  rw [mark_specialization_mk,eval_X]

theorem model_inner :
    (model f hf hm hd he t u ht hu).eval (inner f F.natDegree (F₁).natDegree) = u := by
  let M := firstModel f hf hm hd
  change ramificationPairProjection F F t u ht hu
    (AdjoinRoot.mk F₁ (readVector M (variableWord _ _))) = u
  rw [readVariable _ _ he]
  simp [ramificationPairProjection]

theorem model_scalar (c : K) :
    (model f hf hm hd he t u ht hu).eval (scalar f F.natDegree (F₁).natDegree c) = c := by
  let M := firstModel f hf hm hd
  change ramificationPairProjection F F t u ht hu
    (AdjoinRoot.mk F₁ (readVector M (constantVec _ _
      (constantVec (baseOps K) F.natDegree c)))) = c
  rw [readVector_constant _ _ (Nat.zero_lt_one.trans he)]
  change ramificationPairProjection F F t u ht hu (AdjoinRoot.of F₁
    (AdjoinRoot.mk F (readVector (baseModel K) (constantVec (baseOps K) F.natDegree c)))) = c
  rw [readVector_constant _ _ (Nat.zero_lt_one.trans hd)]
  change ramificationPairProjection F F t u ht hu (AdjoinRoot.of F₁ (AdjoinRoot.mk F (C c))) = c
  rw [show ramificationPairProjection F F t u ht hu (AdjoinRoot.of F₁ (AdjoinRoot.mk F (C c))) =
    markSpecialization F t ht (AdjoinRoot.mk F (C c)) by simp [ramificationPairProjection]]
  rw [mark_specialization_mk,eval_C]

end PairModel

section Short
variable {A : Type} (O : CoeffOps A) (cardK : ℕ)

/-- Truncated product at the requested index. Only indices at most two
are requested by the first reader, including both lower pole guards. -/
def jetMul (f g : ℕ → A) (k : ℕ) : A :=
  QuotientBranchResidues.sum O (fun j => O.mul (f j) (g (k-j))) (k+1)

structure Common (A : Type) where
  diagonal : A
  difference : A
  derivative : A
  denominator : A
  inverse : A
  valid : A

/-- The diagonal selector and inverse are used in both paths. Only
the unchecked path computes the denominator validity power. -/
def sharedWithCheck (check : Bool) (diff D : A) : Common A :=
  let δ := zeroBit O cardK diff
  let den := O.mul D (O.add δ (O.mul (O.sub O.one δ) diff))
  let inv := power O den (cardK-2)
  ⟨δ,diff,D,den,inv,if check then O.sub O.one (zeroBit O cardK den) else O.one⟩

def shared (diff D : A) : Common A := sharedWithCheck O cardK true diff D

theorem sharedWithCheck_eq (diff D : A) (h : (shared O cardK diff D).valid = O.one) :
    sharedWithCheck O cardK false diff D = shared O cardK diff D := by
  let c := shared O cardK diff D
  change {c with valid := O.one} = c
  rw [← h]

variable (C₀ : K → A) (U : A) (f : DenseMaskRow K s)

/-- The literal one-wrap row of the first fraction, read at low
Taylor orders, not at every possible index of its denominator. -/
def numerator (diff : A) (d : ℕ) (ζ : K) (b i l : J) (k : ℕ) : A :=
  let e := rowShift d b i l
  let powJet := fun j => O.mul (C₀ (rowScalar ζ b i l * (Nat.choose e j : K))) (power O U (e-j))
  let linJet := fun j : ℕ =>
    if rowLinear b l then
      if j = 0 then diff else if j = 1 then O.one else O.zero
    else if j = 0 then O.one else O.zero
  let raw := jetMul O powJet linJet
  if l.val = 0 then jetMul O raw (hasse O C₀ U f) k else raw k

def selectedWithLowerGuard (check : Bool) (c : Common A)
    (d : ℕ) (ζ : K) (s₀ b i : J) (w : ℕ) : Packet A :=
  let r := denseBranchRowExponent (w : ℤ) s₀ b
  let k := ((w+1 : ℕ) : ℤ) - r.2
  if k < 0 then ⟨c.valid,O.zero⟩
  else if k.toNat ≤ 2 then
    let P := numerator O C₀ U f c.difference d ζ b i r.1
    let ok :=
      if check then
        let guard := if k.toNat = 0 then O.one
          else if k.toNat = 1 then zeroBit O cardK (P 0)
          else O.mul (zeroBit O cardK (P 0)) (zeroBit O cardK (P 1))
        O.mul c.valid guard
      else c.valid
    let phase := C₀ (ζ^(w*Nat.choose b.val 2))
    let value := O.mul (O.mul (O.mul phase (power O c.derivative r.2.toNat)) (P k.toNat)) c.inverse
    ⟨ok,O.mul ok value⟩
  else ⟨O.zero,O.zero⟩

def slotWithLowerGuard (check : Bool) (c : Common A) (d : ℕ) (ζ : K) (s₀ b i : J) : Packet A :=
  let diag := selectedWithLowerGuard O cardK C₀ U f check c d ζ s₀ b i 1
  let away := selectedWithLowerGuard O cardK C₀ U f check c d ζ s₀ b i 0
  let δ := c.diagonal
  let merge (x y : A) := O.add (O.mul δ x) (O.mul (O.sub O.one δ) y)
  ⟨merge diag.ok away.ok,merge diag.value away.value⟩

def selected (c : Common A) (d : ℕ) (ζ : K) (s₀ b i : J) (w : ℕ) : Packet A :=
  selectedWithLowerGuard O cardK C₀ U f true c d ζ s₀ b i w

def slot (c : Common A) (d : ℕ) (ζ : K) (s₀ b i : J) : Packet A :=
  slotWithLowerGuard O cardK C₀ U f true c d ζ s₀ b i

end Short

section Mount
variable [DecidableEq K] (f : DenseMaskRow K s)

/-- One common inverse is built for the entire actual first-column
table. Both roots occur only in specialization theorems. -/
def mountWithLowerGuard (check : Bool) (cardK d₀ e₀ d : ℕ) (ζ : K) : (J × J) → J → Packet (Word K d₀ e₀) :=
  let O := ops f d₀ e₀
  let C₀ := scalar f d₀ e₀
  let U := inner f d₀ e₀
  let T := outer f d₀ e₀
  let c := shared O cardK (O.sub U T) (hasse O C₀ U f 1)
  fun sb i => slotWithLowerGuard O cardK C₀ U f check c d ζ sb.1 sb.2 i

def mount (cardK d₀ e₀ d : ℕ) (ζ : K) : (J × J) → J → Packet (Word K d₀ e₀) :=
  mountWithLowerGuard f true cardK d₀ e₀ d ζ

end Mount


section Correct
variable {A : Type} (O : CoeffOps A)
variable [DecidableEq K] (R : FibreRead O K)

omit [DecidableEq K] in
private theorem sum_eval (a : ℕ → A) (m : ℕ) :
    R.eval (QuotientBranchResidues.sum O a m) = ∑ j ∈ Finset.range m, R.eval (a j) := by
  induction m with
  | zero => simpa [QuotientBranchResidues.sum] using R.zero
  | succ m ih => rw [QuotientBranchResidues.sum,R.add,ih,Finset.sum_range_succ]

omit [DecidableEq K] in
private theorem jetMul_eval (a b : ℕ → A) (P Q₀ : K[X])
    (ha : ∀ j, R.eval (a j) = P.coeff j) (hb : ∀ j, R.eval (b j) = Q₀.coeff j) (k : ℕ) :
    R.eval (jetMul O a b k) = (P * Q₀).coeff k := by
  rw [jetMul,sum_eval O R,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [R.mul,ha,hb]

variable (C₀ : K → A) (U diff : A) (f : DenseMaskRow K s)
variable (t u : K) (hC : ∀ a, R.eval (C₀ a) = a) (hU : R.eval U = u)
variable (hDiff : R.eval diff = u-t)

omit [DecidableEq K] in
include hC hU hDiff in
theorem numerator_exact (hn : 1 < Q) (d : ℕ) (ζ : K) (b i l : J) (k : ℕ) :
    R.eval (numerator O C₀ U f diff d ζ b i l k) =
      denseMarkedHasse ((DenseN4Wrap.firstFraction hn f d ζ t b i).num l) u k := by
  let e := rowShift d b i l
  let a := rowScalar ζ b i l
  let powJet := fun j => O.mul (C₀ (a * (Nat.choose e j : K))) (power O U (e-j))
  let linJet := fun j : ℕ =>
    if rowLinear b l then
      if j = 0 then diff else if j = 1 then O.one else O.zero
    else if j = 0 then O.one else O.zero
  let P := taylor u (C a * X^e)
  let L : K[X] := taylor u (if rowLinear b l then X-C t else 1)
  have hp (j : ℕ) : R.eval (powJet j) = P.coeff j := by
    dsimp only [powJet,P]
    rw [R.mul,hC,power_eval O R,hU,taylor_mul,taylor_C,taylor_X_pow,coeff_C_mul,
      coeff_X_add_C_pow]
    ring
  have hl (j : ℕ) : R.eval (linJet j) = L.coeff j := by
    cases h : rowLinear b l with
    | false =>
      simp only [linJet,L,h,Bool.false_eq_true,ite_false,taylor_one,coeff_C]
      split <;> simp [R.one,R.zero]
    | true =>
      simp only [linJet,L,h,ite_true,map_sub,taylor_X,taylor_C,coeff_sub,coeff_add,coeff_X,coeff_C]
      by_cases h0 : j = 0
      · subst j
        simp [hDiff]
      · by_cases h1 : j = 1 <;> simp [h0,h1,R.one,R.zero]
  have hr (j : ℕ) : R.eval (jetMul O powJet linJet j) = (P*L).coeff j :=
    jetMul_eval O R _ _ _ _ hp hl j
  have hf (j : ℕ) : R.eval (hasse O C₀ U f j) = (taylor u (φ f)).coeff j := by
    rw [hasse_eval O R C₀ U u hC hU,denseMarkedHasse_exact]
  rw [denseMarkedHasse_exact,column_poly]
  unfold numerator
  change R.eval (if l.val = 0 then jetMul O (jetMul O powJet linJet) (hasse O C₀ U f) k
    else jetMul O powJet linJet k) = _
  by_cases hz : l.val = 0
  · rw [ite_eq_left hz,ite_eq_left hz,jetMul_eval O R _ _ _ _ hr hf,taylor_mul,taylor_mul]
  · rw [ite_eq_right hz,ite_eq_right hz,hr,mul_one,taylor_mul]

variable {F : K[X]} (hf : φ f = F) (hu : F.IsRoot u) (hs : F.Separable)

omit [DecidableEq K] in
include hf in
private theorem denTaylor (hn : 1 < Q) (d : ℕ) (ζ : K) (b i : J) (k : ℕ) :
    denseMarkedHasse (DenseN4Wrap.firstFraction hn f d ζ t b i).den u k =
      ((X+C (u-t))*taylor u F).coeff k := by
  rw [denseMarkedHasse_exact]
  change (taylor u (φ (DenseN4Wrap.firstCentralDen f t))).coeff k = _
  rw [DenseN4Wrap.firstCentralDen_exact,hf,taylor_mul]
  simp [taylor_X,taylor_C,sub_eq_add_neg,add_assoc]

include hf hu hs in
theorem first_denominator (hn : 1 < Q) (d : ℕ) (ζ : K) (b i : J) :
    let w : ℕ := if u = t then 1 else 0
    denseBranchFirstHasse (DenseN4Wrap.firstFraction hn f d ζ t b i).den u = some (w+1) ∧
    denseMarkedHasse (DenseN4Wrap.firstFraction hn f d ζ t b i).den u (w+1) =
      F.derivative.eval u * (if u = t then 1 else u-t) := by
  have hD := stripRootDerivative F hs u hu
  have hs₀ : 0 < s := by
    by_contra! h
    have he : s = 0 := by omega
    subst s
    have : F = 0 := hf.symm.trans (by simp [denseCertificatePolynomial])
    simp [this] at hD
  have h0 : (taylor u F).coeff 0 = 0 := (taylor_coeff_zero u F).trans hu
  have h1 : (taylor u F).coeff 1 = F.derivative.eval u := taylor_coeff_one u F
  have hzero : ((X+C (u-t))*taylor u F).coeff 0 = 0 := by
    rw [add_mul,coeff_add,coeff_X_mul_zero,coeff_C_mul,h0,mul_zero,add_zero]
  dsimp only
  by_cases h : u = t
  · rw [ite_eq_left h]
    have hcut : ((X+C (u-t))*taylor u F).coeff 2 = F.derivative.eval u := by
      rw [show u-t = 0 from sub_eq_zero.mpr h,map_zero,add_zero,coeff_X_mul,h1]
    have hlow : ((X+C (u-t))*taylor u F).coeff 1 = 0 := by
      rw [show u-t = 0 from sub_eq_zero.mpr h,map_zero,add_zero,coeff_X_mul,h0]
    change denseBranchFirstHasse _ u = some 2 ∧ denseMarkedHasse _ u 2 = _
    rw [denseBranchFirstHasse_some,denTaylor f t u hf,ite_eq_left h,mul_one]
    refine ⟨⟨hcut.symm ▸ hD,by change 2 < 2+s; omega,?_⟩,hcut⟩
    intro k hk
    rw [denTaylor f t u hf]
    interval_cases k
    · exact hzero
    · exact hlow
  · rw [ite_eq_right h]
    have hcut : ((X+C (u-t))*taylor u F).coeff 1 = F.derivative.eval u * (u-t) := by
      rw [add_mul,coeff_add,coeff_X_mul,coeff_C_mul,h0,h1,zero_add,mul_comm]
    change denseBranchFirstHasse _ u = some 1 ∧ denseMarkedHasse _ u 1 = _
    rw [denseBranchFirstHasse_some,denTaylor f t u hf,ite_eq_right h]
    refine ⟨⟨hcut.symm ▸ mul_ne_zero hD (sub_ne_zero.mpr h),by change 1 < 2+s; omega,?_⟩,hcut⟩
    intro k hk
    rw [denTaylor f t u hf,show k = 0 by omega,hzero]

variable [Fintype K] (cardK : ℕ) (hcard : cardK = Fintype.card K)

omit [DecidableEq K] in
include hcard in
private theorem ordinary_inverse (a : A) (ha : R.eval a ≠ 0) :
    R.eval (power O a (cardK-2)) = (R.eval a)⁻¹ := by
  rw [power_eval O R,← mul_eq_one_iff_eq_inv₀ ha,← pow_succ]
  have hc : 1 < Fintype.card K := Fintype.one_lt_card
  rw [hcard,show Fintype.card K-2+1 = Fintype.card K-1 by omega]
  exact FiniteField.pow_card_sub_one_eq_one _ ha

include hDiff hcard in
private theorem shared_exact (D : A) (hD : R.eval D ≠ 0) :
    let c := shared O cardK diff D
    let δ : K := if u = t then 1 else 0
    R.eval c.diagonal = δ ∧
    R.eval c.denominator = R.eval D * (if u = t then 1 else u-t) ∧
    R.eval c.inverse = (R.eval D * (if u = t then 1 else u-t))⁻¹ ∧ R.eval c.valid = 1 := by
  dsimp only [shared,sharedWithCheck,ite_eq_left rfl]
  have hδ : R.eval (zeroBit O cardK diff) = if u = t then 1 else 0 := by
    simp only [zeroBit_eval O cardK R hcard,hDiff,sub_eq_zero]
  have hmul :
      R.eval (O.mul D (O.add (zeroBit O cardK diff)
        (O.mul (O.sub O.one (zeroBit O cardK diff)) diff))) =
      R.eval D * (if u = t then 1 else u-t) := by
    simp only [R.mul,R.add,R.sub,R.one,hδ,hDiff]
    by_cases h : u = t <;> simp [h]
  have hn : R.eval D * (if u = t then 1 else u-t) ≠ 0 := by
    apply mul_ne_zero hD
    by_cases h : u = t <;> simp [h,sub_ne_zero.mpr]
  refine ⟨hδ,hmul,?_,?_⟩
  · rw [ordinary_inverse O R cardK hcard _ (hmul.symm ▸ hn),hmul]
  · rw [ite_eq_left rfl,R.sub,R.one,zeroBit_eval O cardK R hcard,hmul,ite_eq_right hn,sub_zero]

omit [Fintype K] in
private theorem smallBelow {v : ℕ} (a : DenseMaskRow K v) (u : K) (k : ℕ) (h : k ≤ 2) :
    denseBranchBelowZero a u k = true ↔
      (if k = 0 then True else if k = 1 then denseMarkedHasse a u 0 = 0
      else denseMarkedHasse a u 0 = 0 ∧ denseMarkedHasse a u 1 = 0) := by
  rw [denseBranchBelowZero_exact]
  interval_cases k
  · simp
  · simp
  · simp only [Nat.succ_ne_zero,ite_false]
    constructor
    · intro H
      exact ⟨H 0 (by decide),H 1 (by decide)⟩
    · intro H j hj
      interval_cases j
      · exact H.1
      · exact H.2


/-- Proof-only premise for the lower check at the active evaluation
mark; the inactive candidate does not need to satisfy it. -/
abbrev ActiveLowerOK (hn : 1 < Q) (f : DenseMaskRow K s)
    (d : ℕ) (ζ t u : K) (s₀ b i : J) : Prop :=
  let w : ℕ := if u = t then 1 else 0
  let r := denseBranchRowExponent (w : ℤ) s₀ b
  let k := ((w+1 : ℕ) : ℤ)-r.2
  ¬ k < 0 → denseBranchBelowZero ((DenseN4Wrap.firstFraction hn f d ζ t b i).num r.1) u k.toNat = true

include hC hU hDiff hf hu hs hcard in
/-- Every flag/value preserves the old distinction between a pole
(refusal) and a regular value that happens to be zero. -/
private theorem selectedWithLowerGuard_exact (hn : 1 < Q) (D : A) (hD : R.eval D = F.derivative.eval u)
    (d : ℕ) (ζ : K) (s₀ b i : J) (check : Bool)
    (hLower : check = false → ActiveLowerOK hn f d ζ t u s₀ b i) :
    let w : ℕ := if u = t then 1 else 0
    specialize O R (selectedWithLowerGuard O cardK C₀ U f check (shared O cardK diff D) d ζ s₀ b i w) =
      denseBranchColumnResidue (DenseN4Wrap.firstFraction hn f d ζ t b i)
        u (w : ℤ) ζ 1 (F.derivative.eval u) s₀ b := by
  let w : ℕ := if u = t then 1 else 0
  let c := shared O cardK diff D
  let r := denseBranchRowExponent (w : ℤ) s₀ b
  let k := ((w+1 : ℕ) : ℤ) - r.2
  let a := DenseN4Wrap.firstFraction hn f d ζ t b i
  let P := numerator O C₀ U f diff d ζ b i r.1
  let guard := if k.toNat = 0 then O.one
    else if k.toNat = 1 then zeroBit O cardK (P 0)
    else O.mul (zeroBit O cardK (P 0)) (zeroBit O cardK (P 1))
  let ok := if check then O.mul c.valid guard else c.valid
  have hr : 0 ≤ r.2 := by
    have H := (denseBranchRowExponent_exact (q := Q) (w : ℤ) s₀ b).1
    change (r.1.val : ℤ) + (w : ℤ) * (b.val : ℤ) + (s₀.val : ℤ) = ((n+1 : ℕ) : ℤ) * r.2 at H
    have H' : (0 : ℤ) ≤ ((n+1 : ℕ) : ℤ) * r.2 := by rw [← H]; positivity
    by_contra! h
    exact (not_lt.mpr H') (mul_neg_of_pos_of_neg (by positivity) h)
  have he : (r.2.toNat : ℤ) = r.2 := Int.toNat_of_nonneg hr
  have hw : w ≤ 1 := by dsimp [w]; split <;> omega
  have hk : k.toNat ≤ 2 := by dsimp [k]; omega
  have hD₀ : R.eval D ≠ 0 := hD ▸ stripRootDerivative F hs u hu
  obtain ⟨_,_,hI,hV⟩ := shared_exact O R diff t u hDiff cardK hcard D hD₀
  change R.eval c.valid = 1 at hV
  obtain ⟨ha,ha₀⟩ := first_denominator f t u hf hu hs hn d ζ b i
  change denseBranchFirstHasse a.den u = some (w+1) at ha
  change denseMarkedHasse a.den u (w+1) = _ at ha₀
  have hIn : R.eval c.inverse = (denseMarkedHasse a.den u (w+1))⁻¹ := by rw [ha₀,← hD]; exact hI
  have hjet (j : ℕ) : R.eval (P j) = denseMarkedHasse (a.num r.1) u j :=
    numerator_exact O R C₀ U diff f t u hC hU hDiff hn d ζ b i r.1 j
  have hPhase :
      ζ^((w : ℤ)*((Nat.choose b.val 2 : ℕ) : ℤ)) = ζ^(w*Nat.choose b.val 2) := by
    rw [← Int.natCast_mul,zpow_natCast]
  change specialize O R (selectedWithLowerGuard O cardK C₀ U f check c d ζ s₀ b i w) = _
  unfold denseBranchColumnResidue denseBranchResidue
  change _ = (denseBranchFirstHasse a.den u).bind (fun m =>
    if (m:ℤ)-r.2 < 0 then some 0
    else if denseBranchBelowZero (a.num r.1) u ((m:ℤ)-r.2).toNat then
      some (ζ^((w : ℤ)*((Nat.choose b.val 2 : ℕ) : ℤ)) *
        (1 : K)^b.val * (F.derivative.eval u)^r.2 *
          denseMarkedHasse (a.num r.1) u ((m:ℤ)-r.2).toNat / denseMarkedHasse a.den u m)
    else none)
  rw [ha,Option.bind_some]
  change _ = (if k < 0 then some 0 else
    if denseBranchBelowZero (a.num r.1) u k.toNat then
      some (ζ^((w : ℤ)*((Nat.choose b.val 2 : ℕ) : ℤ)) *
        (1 : K)^b.val * (F.derivative.eval u)^r.2 * denseMarkedHasse (a.num r.1) u k.toNat /
          denseMarkedHasse a.den u (w+1))
    else none)
  rw [hPhase,one_pow,mul_one]
  by_cases hkneg : k < 0
  · rw [ite_eq_left hkneg]
    change specialize O R (if k < 0 then ⟨c.valid,O.zero⟩ else _) = _
    rw [ite_eq_left hkneg]
    simp [specialize,hV,R.zero]
  · rw [ite_eq_right hkneg]
    change specialize O R (if k < 0 then _ else if k.toNat ≤ 2 then
      ⟨ok,
        O.mul ok (O.mul (O.mul (O.mul (C₀ (ζ^(w*Nat.choose b.val 2)))
          (power O c.derivative r.2.toNat)) (P k.toNat)) c.inverse)⟩
      else _) = _
    rw [ite_eq_right hkneg,ite_eq_left hk]
    have hguard : R.eval guard = if denseBranchBelowZero (a.num r.1) u k.toNat then 1 else 0 := by
      have hB := smallBelow (a.num r.1) u k.toNat hk
      by_cases h0 : k.toNat = 0
      · have ho := hB.mpr (by simp [h0])
        rw [ite_eq_left ho]
        simp [guard,h0,R.one]
      · by_cases h1 : k.toNat = 1
        · have hb : (denseBranchBelowZero (a.num r.1) u k.toNat = true) =
              (denseMarkedHasse (a.num r.1) u 0 = 0) := propext (by simpa [h1] using hB)
          simp only [hb]
          simp [guard,h1,zeroBit_eval O cardK R hcard,hjet]
        · have hb : (denseBranchBelowZero (a.num r.1) u k.toNat = true) =
              (denseMarkedHasse (a.num r.1) u 0 = 0 ∧ denseMarkedHasse (a.num r.1) u 1 = 0) :=
            propext (by simpa only [h0,h1,ite_false] using hB)
          simp only [guard,h0,h1,ite_false,R.mul,zeroBit_eval O cardK R hcard,hjet,hb]
          by_cases hP0 : denseMarkedHasse (a.num r.1) u 0 = 0 <;>
            by_cases hP1 : denseMarkedHasse (a.num r.1) u 1 = 0 <;> simp [hP0,hP1]
    have hok : R.eval ok = if denseBranchBelowZero (a.num r.1) u k.toNat then 1 else 0 := by
      cases hcheck : check with
      | false =>
        have hl := hLower hcheck hkneg
        change denseBranchBelowZero (a.num r.1) u k.toNat = true at hl
        simp [ok,hcheck,hV,hl]
      | true => simp [ok,hcheck,R.mul,hV,hguard]
    have hcD : R.eval c.derivative = F.derivative.eval u := hD
    simp only [specialize,R.mul,hok,hC,power_eval O R,hcD,hjet,hIn,
      ← zpow_natCast,he,div_eq_mul_inv]
    split <;> simp_all

include hC hU hDiff hf hu hs hcard in
theorem slotWithLowerGuard_exact (hn : 1 < Q) (D : A) (hD : R.eval D = F.derivative.eval u)
    (d : ℕ) (ζ : K) (s₀ b i : J) (check : Bool)
    (hLower : check = false → ActiveLowerOK hn f d ζ t u s₀ b i) :
    specialize O R (slotWithLowerGuard O cardK C₀ U f check (shared O cardK diff D) d ζ s₀ b i) =
      denseBranchColumnResidue (DenseN4Wrap.firstFraction hn f d ζ t b i)
        u (if u = t then 1 else 0) ζ 1 (F.derivative.eval u) s₀ b := by
  have hD₀ : R.eval D ≠ 0 := hD ▸ stripRootDerivative F hs u hu
  have hδ := (shared_exact O R diff t u hDiff cardK hcard D hD₀).1
  have H := selectedWithLowerGuard_exact O R C₀ U diff f t u hC hU hDiff hf hu hs cardK hcard hn D hD d ζ s₀ b i check hLower
  dsimp only at H
  unfold slotWithLowerGuard specialize
  simp only [R.add,R.mul,R.sub,R.one,hδ]
  by_cases ht : u = t
  · simp only [ht,ite_true,one_mul,sub_self,zero_mul,add_zero] at *
    exact H
  · simp only [ht,ite_false,zero_mul,sub_zero,one_mul,zero_add] at *
    exact H

include hC hU hDiff hf hu hs hcard in
theorem slot_exact (hn : 1 < Q) (D : A) (hD : R.eval D = F.derivative.eval u)
    (d : ℕ) (ζ : K) (s₀ b i : J) :
    specialize O R (slot O cardK C₀ U f (shared O cardK diff D) d ζ s₀ b i) =
      denseBranchColumnResidue (DenseN4Wrap.firstFraction hn f d ζ t b i)
        u (if u = t then 1 else 0) ζ 1 (F.derivative.eval u) s₀ b :=
  slotWithLowerGuard_exact O R C₀ U diff f t u hC hU hDiff hf hu hs cardK hcard
    hn D hD d ζ s₀ b i true (by intro h; contradiction)

end Correct

theorem second_degree {F : K[X]} (hm : F.Monic) (hd : 1 < F.natDegree) :
    (F.map (AdjoinRoot.of F)).natDegree = F.natDegree := by
  let : Nontrivial (MarkAlgebra F) :=
    AdjoinRoot.nontrivial F (by rw [degree_eq_natDegree hm.ne_zero]; exact_mod_cast (Nat.zero_lt_one.trans hd).ne')
  exact hm.natDegree_map (AdjoinRoot.of F)

section MountExact
variable [DecidableEq K] [Fintype K]
variable {F : K[X]} (f : DenseMaskRow K s) (hf : φ f = F)
variable (hm : F.Monic) (hd : 1 < F.natDegree) (hs : F.Separable)
variable (t u : K) (ht : F.IsRoot t) (hu : F.IsRoot u)
variable (cardK : ℕ) (hcard : cardK = Fintype.card K)
local notation "F₁" => (F.map (AdjoinRoot.of F))

include hs hcard in
/-- The actual literal bounded two-mark table restricts to the old
first mounted column at every independently chosen proof-side pair. -/
theorem mountWithLowerGuard_exact (hn : 1 < Q) (d : ℕ) (ζ : K) (sb : J × J) (i : J) (check : Bool)
    (hLower : check = false → ActiveLowerOK hn f d ζ t u sb.1 sb.2 i) :
    let he : 1 < (F₁).natDegree := by rw [second_degree hm hd]; exact hd
    let R := model f hf hm hd he t u ht hu
    specialize (ops f F.natDegree (F₁).natDegree) R
      (mountWithLowerGuard f check cardK F.natDegree (F₁).natDegree d ζ sb i) =
    denseBranchColumnResidue (MountedFirstFrame.rows hn f d ζ t i sb.2).1
      u (firstMarkBranchWeight t u) ζ 1 (denseMarkedHasse f u 1) sb.1 sb.2 := by
  dsimp only
  let he : 1 < (F₁).natDegree := by rw [second_degree hm hd]; exact hd
  let O := ops f F.natDegree (F₁).natDegree
  let R := model f hf hm hd he t u ht hu
  let C₀ := scalar f F.natDegree (F₁).natDegree
  let U := inner f F.natDegree (F₁).natDegree
  let T := outer f F.natDegree (F₁).natDegree
  have hC (a : K) : R.eval (C₀ a) = a := model_scalar f hf hm hd he t u ht hu a
  have hU : R.eval U = u := model_inner f hf hm hd he t u ht hu
  have hT : R.eval T = t := model_outer f hf hm hd he t u ht hu
  have hDiff : R.eval (O.sub U T) = u-t := by rw [R.sub,hU,hT]
  have hD : R.eval (hasse O C₀ U f 1) = F.derivative.eval u := by
    rw [hasse_eval O R C₀ U u hC hU,denseMarkedHasse_exact,hf,taylor_coeff_one]
  have hD' : denseMarkedHasse f u 1 = F.derivative.eval u := by
    rw [denseMarkedHasse_exact,hf,taylor_coeff_one]
  rw [MountedFirstFrame.rows_exact,hD']
  exact slotWithLowerGuard_exact O R C₀ U (O.sub U T) f t u hC hU hDiff hf hu hs cardK hcard
    hn (hasse O C₀ U f 1) hD d ζ sb.1 sb.2 i check hLower

include hs hcard in
theorem mount_exact (hn : 1 < Q) (d : ℕ) (ζ : K) (sb : J × J) (i : J) :
    let he : 1 < (F₁).natDegree := by rw [second_degree hm hd]; exact hd
    let R := model f hf hm hd he t u ht hu
    specialize (ops f F.natDegree (F₁).natDegree) R
      (mount f cardK F.natDegree (F₁).natDegree d ζ sb i) =
    denseBranchColumnResidue (MountedFirstFrame.rows hn f d ζ t i sb.2).1
      u (firstMarkBranchWeight t u) ζ 1 (denseMarkedHasse f u 1) sb.1 sb.2 :=
  mountWithLowerGuard_exact f hf hm hd hs t u ht hu cardK hcard hn d ζ sb i true (by intro h; contradiction)

include hs hcard in
/-- The already computed common denominator is nonzero at every
certified mark pair; specialize the existing exact inverse proof. -/
theorem shared_valid_at_mark :
    let O := ops f F.natDegree (F₁).natDegree
    let C₀ := scalar f F.natDegree (F₁).natDegree
    let U := inner f F.natDegree (F₁).natDegree
    let T := outer f F.natDegree (F₁).natDegree
    let he : 1 < (F₁).natDegree := by rw [second_degree hm hd]; exact hd
    let R := model f hf hm hd he t u ht hu
    R.eval (shared O cardK (O.sub U T) (hasse O C₀ U f 1)).valid = 1 := by
  dsimp only
  let he : 1 < (F₁).natDegree := by rw [second_degree hm hd]; exact hd
  let O := ops f F.natDegree (F₁).natDegree
  let R := model f hf hm hd he t u ht hu
  let C₀ := scalar f F.natDegree (F₁).natDegree
  let U := inner f F.natDegree (F₁).natDegree
  let T := outer f F.natDegree (F₁).natDegree
  have hC (a : K) : R.eval (C₀ a) = a := model_scalar f hf hm hd he t u ht hu a
  have hU : R.eval U = u := model_inner f hf hm hd he t u ht hu
  have hT : R.eval T = t := model_outer f hf hm hd he t u ht hu
  have hDiff : R.eval (O.sub U T) = u-t := by rw [R.sub,hU,hT]
  have hD : R.eval (hasse O C₀ U f 1) = F.derivative.eval u := by
    rw [hasse_eval O R C₀ U u hC hU,denseMarkedHasse_exact,hf,taylor_coeff_one]
  exact (shared_exact O R (O.sub U T) t u hDiff cardK hcard
    (hasse O C₀ U f 1) (hD ▸ stripRootDerivative F hs u hu)).2.2.2


end MountExact

end PrimeFieldFactorization.RiemannRoch.FirstPairJets
