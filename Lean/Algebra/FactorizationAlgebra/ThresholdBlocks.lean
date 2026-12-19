module
public import FactorizationAlgebra.FaddeevProductPort
public import FactorizationAlgebra.RetainedPrimaryRecursion

@[expose] public section
namespace PrimeFieldFactorization.ThresholdBlocks
open ArrayLeverrier Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] {b m s : ℕ}

private theorem getOfFn {A : Type*} {n : ℕ} (f : Fin n → A) (i : Fin n) :
    (Vector.ofFn f).get i = f i := by
  change (Vector.ofFn f)[i.val] = f i
  simp only [Vector.getElem_ofFn]

/-- Ceiling block count, with neither a fake block at width zero nor
an extra block at a positive exact multiple. -/
def cols (m b : ℕ) : ℕ := if m = 0 then 0 else (m-1)/b+1

def pull0 {n : ℕ} (a : Vector K n) (i : ℕ) : K :=
  if hi : i < n then a.get ⟨i,hi⟩ else 0

def coefficientBlock (b : ℕ) (q : Vector K s) : RowsArray K b :=
  writeMat (fun j i => pull0 q (j.val*b+i.val))

def powerBlock (q : Vector (Vector K m) b) (k : ℕ) : RowsArray K b :=
  writeMat (fun i j => pull0 (q.get i) (k*b+j.val))

/-- The caller materializes the left operand once, and calls the existing
square multiplication interface once per actual occupied column block. -/
def issue (mul : ProductExec K b) (q : Vector K s)
    (powers : Vector (Vector K m) b) :
    Vector (Rated (RowsArray K b)) (cols m b) :=
  let left := coefficientBlock b q
  Vector.ofFn fun k => mul left (powerBlock powers k.val)

theorem issue_size (mul : ProductExec K b) (q : Vector K s)
    (powers : Vector (Vector K m) b) :
    (issue mul q powers).toArray.size = cols m b :=
  (issue mul q powers).size_toArray

theorem issue_slot (mul : ProductExec K b) (ok : ProductCorrect mul) (q : Vector K s)
    (powers : Vector (Vector K m) b) (k : Fin (cols m b)) (j a : Fin b) :
    readMat ((issue mul q powers).get k).value j a =
      ∑ i : Fin b, pull0 q (j.val*b+i.val) * pull0 (powers.get i) (k.val*b+a.val) := by
  simp only [issue, getOfFn]
  have L : readMat (coefficientBlock b q) =
      (fun j i => pull0 q (j.val*b+i.val) : Matrix (Fin b) (Fin b) K) := read_write _
  have R : readMat (powerBlock powers k.val) =
      (fun i a => pull0 (powers.get i) (k.val*b+a.val) : Matrix (Fin b) (Fin b) K) := read_write _
  rw [ok (coefficientBlock b q) (powerBlock powers k.val), Matrix.mul_apply, L, R]


/-- If the caller reserves b by b coefficient positions, the unpadded
row count also fits the same square side. -/
theorem rows_fit (hb : 0 < b) (hs : s ≤ b*b) : cols s b ≤ b := by
  by_cases h : s = 0
  · simp [cols,h]
  · rw [cols,ite_eq_right h]
    exact (Nat.div_lt_iff_lt_mul hb).mpr (by omega)

theorem splitColumn_lt (_hb : 0 < b) (a : Fin m) : a.val/b < cols m b := by
  have ha := a.isLt
  have hm : m ≠ 0 := by omega
  rw [cols,ite_eq_right hm]
  exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))

def takeSlot (hb : 0 < b) (out : Vector (Rated (RowsArray K b)) (cols m b))
    (j : Fin b) (a : Fin m) : K :=
  readMat (out.get ⟨a.val/b,splitColumn_lt hb a⟩).value j ⟨a.val%b,Nat.mod_lt _ hb⟩

theorem takeSlot_exact (hb : 0 < b) (mul : ProductExec K b) (ok : ProductCorrect mul)
    (q : Vector K s) (powers : Vector (Vector K m) b) (j : Fin b) (a : Fin m) :
    takeSlot hb (issue mul q powers) j a =
      ∑ i : Fin b, pull0 q (j.val*b+i.val) * (powers.get i).get a := by
  rw [takeSlot,issue_slot mul ok]
  have ix : a.val/b*b+a.val%b = a.val := by
    simpa only [Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div a.val b
  simp only [ix, pull0, dite_eq_left a.isLt]

/-- These are coefficient slots copied OUT of the square products, not a
claim that flattening, indexing, or any of the matrix I/O is free. -/
def retain (hb : 0 < b) (out : Vector (Rated (RowsArray K b)) (cols m b))
    (ell : ℕ) (he : ell ≤ b) : Vector (Vector K m) ell :=
  Vector.ofFn fun j => Vector.ofFn fun a => takeSlot hb out ⟨j.val,j.isLt.trans_le he⟩ a

theorem retain_slot (hb : 0 < b) (mul : ProductExec K b) (ok : ProductCorrect mul)
    (q : Vector K s) (powers : Vector (Vector K m) b)
    {ell : ℕ} (he : ell ≤ b) (j : Fin ell) (a : Fin m) :
    ((retain hb (issue mul q powers) ell he).get j).get a =
      ∑ i : Fin b, pull0 q (j.val*b+i.val) * (powers.get i).get a := by
  simp only [retain,getOfFn,takeSlot_exact hb mul ok]

def bill (out : Vector (Rated (RowsArray K b)) (cols m b)) (op : Op) : ℕ :=
  ∑ k : Fin (cols m b), (out.get k).bill op

theorem issue_bill_cap (mul : ProductExec K b) (cap : Bill) (H : ProductCap mul cap)
    (q : Vector K s) (powers : Vector (Vector K m) b) (op : Op) :
    bill (issue mul q powers) op ≤ cols m b * cap op := by
  unfold bill
  calc
    _ ≤ ∑ _k : Fin (cols m b), cap op := Finset.sum_le_sum (by
      intro k _
      simpa only [issue,getOfFn] using H (coefficientBlock b q) (powerBlock powers k.val) op)
    _ = _ := by simp


/-- Polynomial semantics of an already retained coefficient row. The array
data and the quotiented polynomial semantics stay distinct. -/
noncomputable def unpack (r : Vector K m) : K[X] :=
  ∑ i : Fin m, monomial i.val (r.get i)

theorem unpack_coeff (r : Vector K m) (a : ℕ) : (unpack r).coeff a = pull0 r a := by
  classical
  simp only [unpack,finsetSum_coeff,coeff_monomial_apply]
  by_cases ha : a < m
  · rw [pull0,dite_eq_left ha,Finset.sum_eq_single (⟨a,ha⟩ : Fin m)]
    · simp
    · intro i _ hi
      have hn : a ≠ i.val := fun e => hi (Fin.ext e.symm)
      simp [hn]
    · simp
  · rw [pull0,dite_eq_right ha]
    apply Finset.sum_eq_zero
    intro i _
    have hi := i.isLt
    have ne : a ≠ i.val := by omega
    simp [ne]

theorem unpack_retain (hb : 0 < b) (mul : ProductExec K b) (ok : ProductCorrect mul)
    (q : Vector K s) (powers : Vector (Vector K m) b)
    {ell : ℕ} (he : ell ≤ b) (j : Fin ell) :
    unpack ((retain hb (issue mul q powers) ell he).get j) =
      ∑ i : Fin b, C (pull0 q (j.val*b+i.val)) * unpack (powers.get i) := by
  classical
  ext a
  by_cases ha : a < m
  · simp only [unpack_coeff,pull0,dite_eq_left ha,finsetSum_coeff,coeff_C_mul]
    exact retain_slot hb mul ok q powers he j ⟨a,ha⟩
  · simp only [unpack_coeff,pull0,dite_eq_right ha,finsetSum_coeff,coeff_C_mul,
      mul_zero,Finset.sum_const_zero]

theorem quotient_retain (hb : 0 < b) (mul : ProductExec K b) (ok : ProductCorrect mul)
    (q : Vector K s) (powers : Vector (Vector K m) b)
    {ell : ℕ} (he : ell ≤ b) (j : Fin ell) (h c : K[X])
    (auth : ∀ i : Fin b, AdjoinRoot.mk h (unpack (powers.get i)) = (AdjoinRoot.mk h c)^i.val) :
    AdjoinRoot.mk h (unpack ((retain hb (issue mul q powers) ell he).get j)) =
      ∑ i : Fin b, AdjoinRoot.of h (pull0 q (j.val*b+i.val)) * (AdjoinRoot.mk h c)^i.val := by
  rw [unpack_retain hb mul ok, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, AdjoinRoot.mk_C, auth]

/-- At the public threshold, c is the already retained degree value; Q is
exactly its original degree-dependent threshold coefficient polynomial. -/
noncomputable def thresholdOuter {p : ℕ} [Fact p.Prime] (h : (ZMod p)[X]) : (ZMod p)[X] :=
  ∏ j ∈ Finset.range ((h.natDegree-1)/2+1), (X - C (j : ZMod p))

theorem target_threshold {p : ℕ} [Fact p.Prime] (h c : (ZMod p)[X]) :
    NativePrimaryTournament.retainedThreshold h c = (thresholdOuter h).comp c %ₘ h := rfl

/-- The state is already in the current monic quotient. There is one
polynomial product and one explicit remainder per recursion step. -/
noncomputable def hornerGo (h z : K[X]) (row : ℕ → K[X]) :
    ℕ → K[X] → K[X] × ℕ
  | 0,a => (a,0)
  | n+1,a =>
    let next := hornerGo h z row n ((a*z+row n) %ₘ h)
    (next.1,next.2+1)

/-- Start at the highest genuine block; zero blocks return zero, and one
block returns its own value without a quotient product. -/
noncomputable def hornerRows (h z : K[X]) (row : ℕ → K[X]) : ℕ → K[X] × ℕ
  | 0 => (0,0)
  | n+1 => hornerGo h z row n (row n)

theorem hornerGo_count (h z : K[X]) (row : ℕ → K[X]) (n : ℕ) (a : K[X]) :
    (hornerGo h z row n a).2 = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [hornerGo,ih]

theorem hornerRows_count (h z : K[X]) (row : ℕ → K[X]) (n : ℕ) :
    (hornerRows h z row n).2 = n-1 := by
  cases n with
  | zero => rfl
  | succ n => exact hornerGo_count h z row n (row n)

theorem hornerGo_quotient (h z : K[X]) (row : ℕ → K[X]) (n : ℕ) (a : K[X]) :
    AdjoinRoot.mk h (hornerGo h z row n a).1 =
      AdjoinRoot.mk h a * (AdjoinRoot.mk h z)^n +
      ∑ i ∈ Finset.range n, AdjoinRoot.mk h (row i) * (AdjoinRoot.mk h z)^i := by
  induction n generalizing a with
  | zero => simp [hornerGo]
  | succ n ih =>
    simp only [hornerGo,ih]
    rw [show AdjoinRoot.mk h ((a*z+row n) %ₘ h) = AdjoinRoot.mk h (a*z+row n) from
      AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _),
      map_add,map_mul,Finset.sum_range_succ,pow_succ]
    ring

theorem hornerRows_quotient (h z : K[X]) (row : ℕ → K[X]) (n : ℕ) :
    AdjoinRoot.mk h (hornerRows h z row n).1 =
      ∑ i ∈ Finset.range n, AdjoinRoot.mk h (row i) * (AdjoinRoot.mk h z)^i := by
  cases n with
  | zero => simp [hornerRows]
  | succ n =>
    rw [hornerRows,hornerGo_quotient,Finset.sum_range_succ]
    exact add_comm _ _

/-- Literal row vector handoff into the descending Horner fold. The outside
default is not read by this fold. -/
noncomputable def evaluateRows (h z : K[X]) {n : ℕ} (a : Vector (Vector K m) n) :
    K[X] × ℕ :=
  hornerRows h z (fun i => if hi : i < n then unpack (a.get ⟨i,hi⟩) else 0) n

theorem evaluateRows_count (h z : K[X]) {n : ℕ} (a : Vector (Vector K m) n) :
    (evaluateRows h z a).2 = n-1 := hornerRows_count _ _ _ _

theorem evaluateRows_quotient (h z : K[X]) {n : ℕ} (a : Vector (Vector K m) n) :
    AdjoinRoot.mk h (evaluateRows h z a).1 =
      ∑ i : Fin n, AdjoinRoot.mk h (unpack (a.get i)) * (AdjoinRoot.mk h z)^i.val := by
  rw [evaluateRows,hornerRows_quotient,Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi]

theorem padded_sum_eq (h c Q : K[X]) (q : Vector K s) (ell : ℕ)
    (wide : Q.natDegree < ell*b) (coeffs : ∀ a, pull0 q a = Q.coeff a) :
    (∑ j : Fin ell, ∑ i : Fin b,
        AdjoinRoot.of h (pull0 q (j.val*b+i.val)) *
          (AdjoinRoot.mk h c)^(j.val*b+i.val)) = AdjoinRoot.mk h (Q.comp c) := by
  let f : Fin (ell*b) → AdjoinRoot h := fun a =>
    AdjoinRoot.of h (Q.coeff a.val) * (AdjoinRoot.mk h c)^a.val
  have E : (∑ j : Fin ell, ∑ i : Fin b,
        AdjoinRoot.of h (pull0 q (j.val*b+i.val)) * (AdjoinRoot.mk h c)^(j.val*b+i.val))
        = ∑ a : Fin (ell*b), f a := by
    calc
      _ = ∑ j : Fin ell, ∑ i : Fin b, f (finProdFinEquiv (j,i)) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro i _
        have shift : j.val*b+i.val = (finProdFinEquiv (j,i)).val := by
          change j.val*b+i.val = i.val+b*j.val
          ac_rfl
        rw [coeffs,shift]
      _ = ∑ k : Fin ell × Fin b, f (finProdFinEquiv k) :=
        (Fintype.sum_prod_type (fun k : Fin ell × Fin b => f (finProdFinEquiv k))).symm
      _ = _ := finProdFinEquiv.sum_comp f
  rw [E]
  have evalMk (P : K[X]) :
      P.eval₂ (AdjoinRoot.of h) (AdjoinRoot.root h) = AdjoinRoot.mk h P := by
    have H := congrArg (AdjoinRoot.mk h) (comp_X (p := P))
    change AdjoinRoot.mk h (P.eval₂ C X) = _ at H
    rw [Polynomial.hom_eval₂] at H
    exact H
  rw [← evalMk,eval₂_comp,evalMk,eval₂_eq_sum_range' _ wide]
  rw [Finset.sum_fin_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  simp [f,Finset.mem_range.mp hi]

/-- All two-dimensional padding is removed before the descending Horner fold.
With authenticated reduced baby powers, the actual composed program returns
the original quotient element. No compact power preparation assumed. -/
theorem composed_quotient (hb : 0 < b) (mul : ProductExec K b) (ok : ProductCorrect mul)
    (q : Vector K s) (powers : Vector (Vector K m) b)
    {ell : ℕ} (he : ell ≤ b) (h c z Q : K[X])
    (wide : Q.natDegree < ell*b) (coeffs : ∀ a, pull0 q a = Q.coeff a)
    (auth : ∀ i : Fin b, AdjoinRoot.mk h (unpack (powers.get i)) = (AdjoinRoot.mk h c)^i.val)
    (giant : AdjoinRoot.mk h z = (AdjoinRoot.mk h c)^b) :
    AdjoinRoot.mk h (evaluateRows h z (retain hb (issue mul q powers) ell he)).1 =
      AdjoinRoot.mk h (Q.comp c) := by
  rw [evaluateRows_quotient,← padded_sum_eq (b := b) h c Q q ell wide coeffs]
  apply Finset.sum_congr rfl
  intro j _
  rw [quotient_retain hb mul ok q powers he _ h c auth,giant,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_add,pow_mul]
  ring

theorem unpack_degree_lt (v : Vector K m) : (unpack v).degree < (m : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rw [unpack_coeff,pull0,dite_eq_right]
  exact Nat.not_lt_of_ge hi

theorem hornerGo_small {h : K[X]} (hm : h.Monic) (z : K[X])
    (row : ℕ → K[X]) (n : ℕ) (a : K[X]) (ha : a.degree < h.degree) :
    (hornerGo h z row n a).1.degree < h.degree := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih =>
    exact ih ((a*z+row n) %ₘ h) (degree_modByMonic_lt _ hm)

theorem evaluateRows_small {h : K[X]} (hm : h.Monic) (z : K[X]) {n : ℕ}
    (a : Vector (Vector K h.natDegree) n) :
    (evaluateRows h z a).1.degree < h.degree := by
  cases n with
  | zero =>
    change (0 : K[X]).degree < h.degree
    rw [degree_zero, degree_eq_natDegree hm.ne_zero]
    exact WithBot.bot_lt_coe _
  | succ n =>
    unfold evaluateRows
    rw [hornerRows]
    apply hornerGo_small hm
    rw [dite_eq_left (Nat.lt_succ_self n), degree_eq_natDegree hm.ne_zero]
    exact unpack_degree_lt _

theorem composed_remainder (hb : 0 < b) (mul : ProductExec K b) (ok : ProductCorrect mul)
    (q : Vector K s) {h : K[X]} (hm : h.Monic)
    (powers : Vector (Vector K h.natDegree) b)
    {ell : ℕ} (he : ell ≤ b) (c z Q : K[X])
    (wide : Q.natDegree < ell*b) (coeffs : ∀ a, pull0 q a = Q.coeff a)
    (auth : ∀ i : Fin b, AdjoinRoot.mk h (unpack (powers.get i)) = (AdjoinRoot.mk h c)^i.val)
    (giant : AdjoinRoot.mk h z = (AdjoinRoot.mk h c)^b) :
    (evaluateRows h z (retain hb (issue mul q powers) ell he)).1 = Q.comp c %ₘ h := by
  let out := evaluateRows h z (retain hb (issue mul q powers) ell he)
  have heq : AdjoinRoot.mk h out.1 = AdjoinRoot.mk h (Q.comp c) :=
    composed_quotient hb mul ok q powers he h c z Q wide coeffs auth giant
  have E := congrArg (AdjoinRoot.modByMonicHom hm) heq
  rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,
    (modByMonic_eq_self_iff hm).mpr (evaluateRows_small hm z _)] at E
  exact E

theorem cols_cover (hb : 0 < b) : s ≤ cols s b*b := by
  by_cases hs : s = 0
  · simp [hs]
  · have H := splitColumn_lt hb (⟨s-1,by omega⟩ : Fin s)
    have H' := (Nat.div_lt_iff_lt_mul hb).mp H
    change s-1 < cols s b*b at H'
    omega

noncomputable def packQ (Q : K[X]) : Vector K (Q.natDegree+1) :=
  Vector.ofFn fun i => Q.coeff i.val

theorem packQ_coeff (Q : K[X]) (a : ℕ) : pull0 (packQ Q) a = Q.coeff a := by
  by_cases ha : a < Q.natDegree+1
  · rw [pull0,dite_eq_left ha,packQ,getOfFn]
  · rw [pull0,dite_eq_right ha, coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < a)]

section Prepared
variable [DecidableEq K]

/-- Concrete controller after baby/giant preparation. The receipt is
(number of square calls, number of Horner products), NOT movement or bit cost.
A true zero takes the explicit no-multiplier branch. -/
noncomputable def composePrepared (hb : 0 < b) (mul : ProductExec K b)
    (h z Q : K[X]) (powers : Vector (Vector K h.natDegree) b)
    (width : Q.natDegree+1 ≤ b*b) : K[X] × (ℕ × ℕ) :=
  if Q = 0 then (0,(0,0)) else
    let issued := issue mul (packQ Q) powers
    let material := retain hb issued (cols (Q.natDegree+1) b) (rows_fit hb width)
    let folded := evaluateRows h z material
    (folded.1,(issued.toArray.size,folded.2))

theorem composePrepared_bill (hb : 0 < b) (mul : ProductExec K b) (h z Q : K[X])
    (powers : Vector (Vector K h.natDegree) b) (width : Q.natDegree+1 ≤ b*b) :
    (composePrepared hb mul h z Q powers width).2 =
       if Q = 0 then (0,0) else (cols h.natDegree b, cols (Q.natDegree+1) b-1) := by
  by_cases hq : Q = 0
  · simp [composePrepared,hq]
  · simp only [composePrepared,ite_eq_right hq,issue_size,evaluateRows_count]

theorem composePrepared_exact (hb : 0 < b) (mul : ProductExec K b) (ok : ProductCorrect mul)
    {h : K[X]} (hm : h.Monic) (c z Q : K[X]) (powers : Vector (Vector K h.natDegree) b)
    (width : Q.natDegree+1 ≤ b*b)
    (auth : ∀ i : Fin b, AdjoinRoot.mk h (unpack (powers.get i)) = (AdjoinRoot.mk h c)^i.val)
    (giant : AdjoinRoot.mk h z = (AdjoinRoot.mk h c)^b) :
    (composePrepared hb mul h z Q powers width).1 = Q.comp c %ₘ h := by
  by_cases hq : Q = 0
  · simp [composePrepared,hq]
  · simp only [composePrepared,ite_eq_right hq]
    have H := cols_cover (s := Q.natDegree+1) hb
    exact composed_remainder hb mul ok (packQ Q) hm powers (rows_fit hb width) c z Q
      (by omega) (packQ_coeff Q) auth giant

end Prepared

theorem prepared_threshold {p : ℕ} [Fact p.Prime] (hb : 0 < b)
    (mul : ProductExec (ZMod p) b) (ok : ProductCorrect mul)
    {h : (ZMod p)[X]} (hm : h.Monic) (c z : (ZMod p)[X])
    (powers : Vector (Vector (ZMod p) h.natDegree) b)
    (width : (thresholdOuter h).natDegree+1 ≤ b*b)
    (auth : ∀ i : Fin b, AdjoinRoot.mk h (unpack (powers.get i)) = (AdjoinRoot.mk h c)^i.val)
    (giant : AdjoinRoot.mk h z = (AdjoinRoot.mk h c)^b) :
    (composePrepared hb mul h z (thresholdOuter h) powers width).1 =
      NativePrimaryTournament.retainedThreshold h c := by
  rw [target_threshold]
  exact composePrepared_exact hb mul ok hm c z _ powers width auth giant

section Controls
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private def q7 : Vector (ZMod 7) 7 := Vector.ofFn fun i => (i.val+1 : ℕ)
private def powers7 : Vector (Vector (ZMod 7) 5) 3 :=
  Vector.ofFn fun i => Vector.ofFn fun a => (1+i.val*a.val : ℕ)
private def actual7 := issue (denseMul (K := ZMod 7) (b := 3)) q7 powers7
example : ((retain (by decide : 0 < 3) actual7 3 (by decide)).toArray.map
  (fun r => r.toArray.map ZMod.val), actual7.toArray.size) =
  (#[#[6,0,1,2,3], #[1,4,0,3,6], #[0,0,0,0,0]], 2) := by decide +kernel
example : cols 6 3 = 2 ∧ cols 5 3 = 2 ∧ cols 0 3 = 0 ∧ cols 1 1 = 1 := by decide
end Controls

end PrimeFieldFactorization.ThresholdBlocks
