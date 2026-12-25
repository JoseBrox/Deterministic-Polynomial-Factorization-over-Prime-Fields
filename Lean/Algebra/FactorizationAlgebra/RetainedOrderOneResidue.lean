import FactorizationAlgebra.RetainedGrowthRootAdmission
import FactorizationAlgebra.RetainedMountedReachedFrame

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch
namespace GrowthRootAdmission

section Local

variable {K : Type} [Field K] [DecidableEq K] {q v : ℕ}

/-- A simple cover mark off the zeros of the orbit word has precisely
one order of denominator vanishing. No input width is assumed. -/
theorem firstDenominator_orderOne (den : DenseMaskRow K v) (F G : K[X]) (t : K) (c : K)
    (hden : denseCertificatePolynomial den = C c * (F*G))
    (hF : F.Separable) (ht : F.IsRoot t) (hG : G.eval t ≠ 0) (hc : c ≠ 0) :
    denseBranchFirstHasse den t = some 1 := by
  have ht₀ : F.eval t = 0 := ht
  have hDer := stripRootDerivative F hF t ht
  have h0 : denseMarkedHasse den t 0 = 0 := by
    simp [denseMarkedHasse_exact,taylor_coeff_zero,hden,ht₀]
  have h1 : denseMarkedHasse den t 1 ≠ 0 := by
    rw [denseMarkedHasse_exact,taylor_coeff_one,hden,derivative_C_mul,derivative_mul]
    simp [ht₀,hc,hG,hDer]
  have hv : 1 < v := by
    by_contra! h
    exact h1 (denseBranchHasse_outside den t h)
  apply (denseBranchFirstHasse_some den t 1).mpr
  refine ⟨h1,hv,?_⟩
  intro j hj
  have E : j=0 := by omega
  simpa only [E] using h0

/-- At an order-one denominator, the sole possible lower probe is
row-zero evaluation. This also applies at a selected mark of weight 0. -/
theorem residue_orderOne_isSome [NeZero q] (A : DenseMarkedBranchColumn K q)
    (t ζ ρ deriv : K) (w : ℤ) (hw : 0 ≤ w) (s b : Fin q)
    (hDen : denseBranchFirstHasse A.den t = some 1)
    (hZero : denseMarkedHasse (A.num 0) t 0 = 0) :
    ∃ c, denseBranchColumnResidue A t w ζ ρ deriv s b = some c := by
  let r := denseBranchRowExponent w s b
  have E : (r.1.val : ℤ)+w*(b.val : ℤ)+(s.val : ℤ) = (q : ℤ)*r.2 :=
    (denseBranchRowExponent_exact w s b).1
  have hq : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have hb : (0 : ℤ) ≤ b.val := by positivity
  have hwb := mul_nonneg hw hb
  have he : 0 ≤ r.2 := by
    by_contra! h
    have H := mul_neg_of_pos_of_neg hq h
    omega
  change ∃ c, denseBranchResidue (A.num r.1) A.den t r.2 _ ρ deriv b.val = some c
  unfold denseBranchResidue
  rw [hDen]
  by_cases h : 1 < r.2
  · simp [h]
  · have H : r.2 = 0 ∨ r.2 = 1 := by omega
    rcases H with h0 | h1
    · have hL : r.1 = 0 := by
        apply Fin.ext
        rw [h0,mul_zero] at E
        change r.1.val=0
        omega
      have hB : denseBranchBelowZero (A.num 0) t 1 = true := by
        apply (denseBranchBelowZero_exact _ _ _).mpr
        intro j hj
        have E : j=0 := by omega
        simpa only [E] using hZero
      simp [h0,hL,hB]
    · have hB : denseBranchBelowZero (A.num r.1) t 0 = true :=
        (denseBranchBelowZero_exact _ _ _).mpr (by intro j hj; omega)
      simp [h1,hB]

omit [DecidableEq K] in
/-- Row zero of an actual complementary numerator wraps through F.
This is a property of the literal convolution, not of a supplied basis. -/
theorem rawNumerator_rowZero {n r s : ℕ} (hn : 1 < n+1)
    (f : DenseMaskRow K s) (ζ : K) (b : Fin (n+1))
    (a : DensePivotCancel.Rows K (n+1) r) (t : K)
    (ht : (denseCertificatePolynomial f).IsRoot t) :
    denseMarkedHasse (DenseComplementaryPacket.numerator hn f ζ b a 0) t 0 = 0 := by
  let row := (DenseOrbitStage.deckRows (ζ^b.val) a) (⟨n,by omega⟩ : Fin (n+1))
  have hRow : DenseComplementaryPacket.numerator hn f ζ b a 0 =
      DenseComplementaryPacket.commonDen row f 1 := by
    funext j
    simp [DenseComplementaryPacket.numerator,denseAffineFoldColumn,DenseComplementaryPacket.commonDen,
      denseMaskFreeze_apply,row]
  rw [hRow,denseMarkedHasse_exact,taylor_coeff_zero,DenseComplementaryPacket.commonDen_exact]
  have hT : (denseCertificatePolynomial f).eval t = 0 := ht
  simp [hT]

open DenseOrbitAllGrades (build rawEntries capture capture_exact positiveRef attachEntry mountRows)
open DenseComplementaryPacket (grade commonDen)
open DenseGradeStream (grade_injective)

/-- Each literal mounted numerator comes from its own successful
prefix, except for the last grade, which uses the original seed. -/
theorem builtNumerator_predicate {n u s : ℕ} (hn : 1 < n+1) (f : Fin s → K)
    (ζ : K) (d : ℕ) (mark : K) (inf : ℤ)
    (seed : DensePivotRun.State K (n+1) u)
    (o : DenseOrbitAllGrades.Output K (n+1) u (DenseOrbitRestart.orbitWidth u s d n))
    (hBuild : build hn f ζ d mark inf seed = some o)
    (b : Fin (n+1)) (pred : ∀ {w : ℕ}, DensePivotCancel.Rows K (n+1) w → Prop)
    (hSeed : b = Fin.last n → ∀ i : Fin (n+1), pred (DenseComplementaryPacket.numerator hn f ζ b
      (DensePivotRun.unpack seed.bank[i])))
    (hPrefix : ∀ (st : DensePivotRun.State K (n+1) (DenseOrbitPrefix.width u s (n*d) (grade b))) credit,
      DenseOrbitSlot.runPrefix f ζ (DenseRefreshPivot.rows seed) (fun i => i.val*d) (n*d) (grade b) =
        .done st credit → ∀ i : Fin (n+1), pred (DenseComplementaryPacket.numerator hn f ζ b
          (DensePivotRun.unpack st.bank[i])))
    (i : Fin (n+1)) : pred (o.rows i b).1.num := by
  let a := DenseRefreshPivot.rows seed
  cases hcap : capture hn f ζ d (-inf) a (n*d) n (Nat.le_refl n) with
  | halted h =>
    change capture hn f ζ d (-inf) (DenseRefreshPivot.rows seed) (n*d) n (Nat.le_refl n) = .halted h at hcap
    simp [build,hcap] at hBuild
  | done last credit table stages =>
    have H := capture_exact hn f ζ d (-inf) a (n*d) n (Nat.le_refl n)
    rw [hcap] at H
    let b₀ : Fin (n+1) := Fin.last n
    let filled := table.set b₀ (some (rawEntries hn f ζ d (-inf) b₀ seed))
    let den := commonDen f (DenseOrbitRestart.scalarWord last) (n+1)
    change capture hn f ζ d (-inf) (DenseRefreshPivot.rows seed) (n*d) n (Nat.le_refl n) =
      .done last credit table stages at hcap
    have HBuild : (mountRows den filled).map (fun rows =>
      (⟨⟨mark,inf,seed,DenseOrbitRestart.scalarWord last⟩,rows,stages⟩ :
        DenseOrbitAllGrades.Output K (n+1) u (DenseOrbitRestart.orbitWidth u s d n))) = some o := by
      simpa only [build,hcap] using hBuild
    obtain ⟨rows,hRows,ho⟩ := Option.map_eq_some_iff.mp HBuild
    subst o
    unfold mountRows at hRows
    split at hRows
    · rename_i hAll
      have hR := Option.some.inj hRows
      subst rows
      have hPre : ∃ (w : ℕ) (st : DensePivotRun.State K (n+1) w),
          filled[b.val] = some (rawEntries hn f ζ d (-inf) b st) ∧
          (∀ i : Fin (n+1), pred (DenseComplementaryPacket.numerator hn f ζ b (DensePivotRun.unpack st.bank[i]))) := by
        by_cases hb : b=b₀
        · subst b
          exact ⟨_,seed,Vector.getElem_set_self _,hSeed rfl⟩
        · have hbVal : b₀.val ≠ b.val := fun h => hb (Fin.ext h.symm)
          have hlast : grade b₀ = 0 := by simp [b₀,grade]
          have hpos : 0 < grade b := by
            by_contra hb'
            exact hb (grade_injective (by omega))
          have hle : grade b ≤ n := Nat.sub_le _ _
          have hFilled : filled[b.val] = positiveRef hn f ζ d (-inf) a (n*d) b := by
            dsimp only [filled]
            rw [Vector.getElem_set_ne _ _ hbVal,H.2.2,ite_eq_left ⟨hpos,hle⟩]
          unfold positiveRef at hFilled
          cases hp : DenseOrbitSlot.runPrefix f ζ a (fun i => i.val*d) (n*d) (grade b) with
          | done st c =>
            rw [hp] at hFilled
            exact ⟨_,st,hFilled,hPrefix st c hp⟩
          | halted e =>
            rw [hp] at hFilled
            have hLive := hAll b
            simp [hFilled] at hLive
      obtain ⟨w,st,hPre,hPred⟩ := hPre
      change pred (attachEntry den ((filled[b.val]).get (hAll b))[i.val]).1.num
      rw [Option.get_of_eq_some _ hPre,DenseOrbitAllGrades.attachEntry_exact]
      exact hPred i
    · contradiction

/-- Read row-zero vanishing from the packets of the actual successful
build. The reference prefix below identifies captured data in the proof
only; it is not another call in the receiver. -/
theorem builtNumerator_rowZero {n u s : ℕ} (hn : 1 < n+1) (f : Fin s → K)
    (ζ : K) (d : ℕ) (mark : K) (inf : ℤ)
    (seed : DensePivotRun.State K (n+1) u)
    (o : DenseOrbitAllGrades.Output K (n+1) u (DenseOrbitRestart.orbitWidth u s d n))
    (hBuild : build hn f ζ d mark inf seed = some o)
    (t : K) (ht : (denseCertificatePolynomial f).IsRoot t) (i b : Fin (n+1)) :
    denseMarkedHasse ((o.rows i b).1.num 0) t 0 = 0 := by
  apply builtNumerator_predicate hn f ζ d mark inf seed o hBuild b
    (fun col => denseMarkedHasse (col 0) t 0 = 0)
  · intro _ j
    exact rawNumerator_rowZero hn f ζ b _ t ht
  · intro st credit h j
    exact rawNumerator_rowZero hn f ζ b _ t ht

end Local

section SelectedCRT

variable {K : Type} [Field K] [DecidableEq K] {q m v : ℕ}
local notation "Ix" => (Fin q × Fin q)

/-- Check only the raw matching-grade slots at the selected mark.
Interpolation still uses every original reweighted slot. -/
def assembleSelected (f : DenseMaskRow K v) (tp : Fin m → K) (sel : Fin m)
    (xs : Vector K m) (table : Fin m → Ix → Fin q → Option K) :
    Option (Ix → Ix → DenseMaskRow K v) :=
  if ∀ a : Ix × Fin q, (table sel a.1 a.2).isSome then
    let read := roundedBranchReweighted xs table
    let weights := denseBranchCRTWeight f ∘ tp
    some fun r i => denseMaskFreeze fun k =>
      ∑ j : Fin m, (read j r i).getD 0 * weights j k
  else none

/-- Reweighting preserves the presence of a matching entry; a
different grade is literal zero. No selected entry is assumed present. -/
theorem assembleSelected_eq (f : DenseMaskRow K v) (tp : Fin m → K) (sel : Fin m)
    (xs : Vector K m) (table : Fin m → Ix → Fin q → Option K)
    (hoff : ∀ j, j ≠ sel → ∀ r i, (roundedBranchReweighted xs table j r i).isSome) :
    assembleSelected f tp sel xs table =
      denseBranchCRTAssemble f tp (roundedBranchReweighted xs table) := by
  let read := roundedBranchReweighted xs table
  have E : (∀ a : Ix × Fin q, (table sel a.1 a.2).isSome) ↔
      (∀ a : Fin m × Ix × Ix, (read a.1 a.2.1 a.2.2).isSome) := by
    constructor
    · intro h a
      rcases a with ⟨j,r,i⟩
      by_cases hj : j = sel
      · subst j
        by_cases hi : i.1 = r.2
        · simpa [read,roundedBranchReweighted,hi] using h (r,i.2)
        · simp [read,roundedBranchReweighted,hi]
      · exact hoff _ hj _ _
    · intro h a
      rcases a with ⟨r,k⟩
      simpa [read,roundedBranchReweighted] using h (sel,r,(r.2,k))
  unfold assembleSelected denseBranchCRTAssemble
  by_cases h : ∀ a : Ix × Fin q, (table sel a.1 a.2).isSome
  · rw [ite_eq_left h,ite_eq_left (E.mp h)]
  · rw [ite_eq_right h,ite_eq_right (fun H => h (E.mpr H))]

/-- Admission still reads the actual root table once and uses the
same frozen Hasse slots. Only the test before interpolation changes. -/
def fromPacketsSelected {n : ℕ} (port : RetainedScalarRootPort K (n+1))
    (f : DenseMaskRow K v) {z : ℕ} (target : DenseMaskRow K z) (t : K) (tp : Fin m → K)
    (sel : Fin m) (r : ℕ) (ζ : K) (rows : Fin (n+1) → Fin (n+1) → DenseReducedGrades.Entry K (n+1))
    (stages : ℕ) : Option (DenseReducedN4Frame.Output K (n+1) m v) :=
  (runRoundedBranchRootTable port target t tp).bind fun xs =>
    let table := DenseReducedN4Frame.frozenTable f tp (fun j => roundedBranchWeight t (tp j) r) ζ rows
    (assembleSelected f tp sel xs table).map fun M => ⟨xs,M,rows,stages⟩

end SelectedCRT

noncomputable section

open PrimaryReachedOwner (Tower Old Next scalar run)
open FinishedFieldHandoff (Finished mapWord)

variable {K₀ : Type} [Field K₀] [Finite K₀] {p n ell u s : ℕ}
variable (T : Tower K₀ p n ell)
local notation "Q" => (n+1)
local notation "K" => Next T
local instance : DecidableEq K := Classical.decEq _
local instance : DecidableEq (Old T) := Classical.decEq _

/-- A nonzero value of the actual emitted target at a simple cover root
certifies that every denominator in that same returned bank has order
one there. No separate orbit generator or geometric span is needed. -/
theorem returnedDenominator_orderOne
    (b : Finished (Old T) Q u s)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hRaw : run T b = some (out,b.r,target))
    {F : K[X]} (hF : denseCertificatePolynomial (mapWord (scalar T) b.cover) = F)
    (hs : F.Separable) (hq : ((Q : ℕ) : K) ≠ 0) (t : K) (ht : F.IsRoot t)
    (hn : (denseCertificatePolynomial target).eval t ≠ 0) (i j : Fin Q) :
    denseBranchFirstHasse (out.rows i j).1.den t = some 1 := by
  have H := hRaw
  change FinishedFieldHandoff.advance (scalar T) T.prime.one_lt b = _ at H
  unfold FinishedFieldHandoff.advance at H
  obtain ⟨o,_,ho⟩ := Option.bind_eq_some_iff.mp H
  obtain ⟨v,hRead,hout⟩ := Option.map_eq_some_iff.mp ho
  have eo : o=out := congrArg Prod.fst hout
  have ev : v=target := congrArg (fun r => r.2.2) hout
  subst o
  subst v
  obtain ⟨c,hScale⟩ : ∃ c : K, denseCertificatePolynomial target = C c * denseCertificatePolynomial out.ready.g := by
    dsimp only [readRoundedHasseTarget] at hRead
    split at hRead
    · contradiction
    · obtain rfl := Option.some.inj hRead
      exact ⟨_,roundedHasseTarget_scale_exact _ _⟩
  have hG : (denseCertificatePolynomial out.ready.g).eval t ≠ 0 := by
    intro hz
    exact hn (by rw [hScale,eval_mul,hz,mul_zero])
  have hd := (PrimaryReachedFrame.handoff_readback T b out target hRaw).2.2 i j
  rw [hF] at hd
  exact firstDenominator_orderOne _ F _ t _ hd hs ht hG hq

/-- Each matching-grade finite read at a simple off-selected cover mark
succeeds on the actual returned orbit. The selected mark's higher order
and the leading Laurent checks are not part of this statement. -/
theorem offmarkResidue_of_run
    (b : Finished (Old T) Q u s)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hRaw : run T b = some (out,b.r,target))
    {F : K[X]} (hF : denseCertificatePolynomial (mapWord (scalar T) b.cover) = F)
    (hs : F.Separable) (hq : ((Q : ℕ) : K) ≠ 0) (t : K) (ht : F.IsRoot t)
    (hn : (denseCertificatePolynomial target).eval t ≠ 0) (i b' s₀ : Fin Q) (ρ : K) :
    ∃ c, denseBranchColumnResidue (out.rows i b').1 t 0 (scalar T b.zeta) ρ
      (F.derivative.eval t) s₀ b' = some c := by
  have H := hRaw
  change FinishedFieldHandoff.advance (scalar T) T.prime.one_lt b = _ at H
  unfold FinishedFieldHandoff.advance at H
  obtain ⟨o,hBuild,ho⟩ := Option.bind_eq_some_iff.mp H
  obtain ⟨_,_,hout⟩ := Option.map_eq_some_iff.mp ho
  have eo : o=out := congrArg Prod.fst hout
  subst o
  have ht' : (denseCertificatePolynomial (mapWord (scalar T) b.cover)).IsRoot t := by
    rw [hF]
    exact ht
  have : NeZero Q := ⟨Nat.succ_ne_zero n⟩
  apply residue_orderOne_isSome _ _ _ _ _ _ (by decide)
  · exact returnedDenominator_orderOne T b out target hRaw hF hs hq t ht hn i b'
  · exact builtNumerator_rowZero T.prime.one_lt (mapWord (scalar T) b.cover) (scalar T b.zeta)
      b.d (scalar T b.selected) b.inf (FinishedFieldHandoff.mapState (scalar T) b.seed)
      out hBuild t ht' i b'

private theorem zeroWeightFiniteRowAccepted
    (b : Finished (Old T) Q u s)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hRaw : run T b = some (out,b.r,target))
    {F : K[X]} (hF : denseCertificatePolynomial (mapWord (scalar T) b.cover) = F)
    (hs : F.Separable) (hq : ((Q : ℕ) : K) ≠ 0) {m : ℕ}
    (tp : Fin m → K) (xs : Vector K m) (j : Fin m)
    (ht : F.IsRoot (tp j))
    (hw : roundedBranchWeight out.ready.selected (tp j) b.r = 0)
    (hn : (denseCertificatePolynomial target).eval (tp j) ≠ 0) (sb ij : Fin Q × Fin Q) :
    ∃ c, roundedBranchReweighted xs
      (DenseReducedN4Frame.frozenTable (mapWord (scalar T) b.cover) tp
        (fun j => roundedBranchWeight out.ready.selected (tp j) b.r) (scalar T b.zeta) out.rows)
      j sb ij = some c := by
  by_cases he : ij.1 = sb.2
  · have := offmarkResidue_of_run T b out target hRaw hF hs hq (tp j) ht hn ij.2 sb.2 sb.1 1
    obtain ⟨c,hc⟩ := this
    refine ⟨xs[j.val]^sb.2.val*c,?_⟩
    rw [roundedBranchReweighted,ite_eq_left he,DenseReducedN4Frame.frozenTable_exact]
    change (denseBranchColumnResidue (out.rows ij.2 sb.2).1 (tp j)
        (roundedBranchWeight out.ready.selected (tp j) b.r) (scalar T b.zeta) 1
        (denseMarkedHasse (mapWord (scalar T) b.cover) (tp j) 1) sb.1 sb.2).map _ = _
    rw [hw,denseMarkedHasse_exact,hF,taylor_coeff_one,hc]
    rfl
  · exact ⟨0,by simp [roundedBranchReweighted,he]⟩

/-- The actual finite CRT request at any unselected covered mark
cannot be the failing entry. A selected positive-weight request
and the subsequent leading read remain separate. -/
theorem offmarkFiniteRowAccepted
    (b : Finished (Old T) Q u s)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hRaw : run T b = some (out,b.r,target))
    {F : K[X]} (hF : denseCertificatePolynomial (mapWord (scalar T) b.cover) = F)
    (hs : F.Separable) (hq : ((Q : ℕ) : K) ≠ 0) {m : ℕ}
    (tp : Fin m → K) (xs : Vector K m) (j : Fin m)
    (ht : F.IsRoot (tp j)) (hoff : tp j ≠ out.ready.selected)
    (hn : (denseCertificatePolynomial target).eval (tp j) ≠ 0) (sb ij : Fin Q × Fin Q) :
    ∃ c, roundedBranchReweighted xs
      (DenseReducedN4Frame.frozenTable (mapWord (scalar T) b.cover) tp
        (fun j => roundedBranchWeight out.ready.selected (tp j) b.r) (scalar T b.zeta) out.rows)
      j sb ij = some c :=
  zeroWeightFiniteRowAccepted T b out target hRaw hF hs hq tp xs j ht
    (by simp [roundedBranchWeight,hoff]) hn sb ij

private theorem returnedTarget_eval_selected_zero
    (b : Finished (Old T) Q u s)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hRaw : run T b = some (out,b.r,target)) (hr : b.r = 0) :
    (denseCertificatePolynomial target).eval out.ready.selected = 1 := by
  change FinishedFieldHandoff.advance (scalar T) T.prime.one_lt b = _ at hRaw
  unfold FinishedFieldHandoff.advance at hRaw
  obtain ⟨o,_,ho⟩ := Option.bind_eq_some_iff.mp hRaw
  obtain ⟨v,hRead,hout⟩ := Option.map_eq_some_iff.mp ho
  have eo : o=out := congrArg Prod.fst hout
  have ev : v=target := congrArg (fun r => r.2.2) hout
  subst o
  subst v
  dsimp only [readRoundedHasseTarget] at hRead
  split at hRead
  · contradiction
  · rename_i h
    obtain rfl := Option.some.inj hRead
    simp only [hr,pow_zero,roundedHasseTarget_scale_exact,eval_mul,eval_C]
    rw [hr,denseMarkedHasse_exact,taylor_coeff_zero] at h
    rw [denseMarkedHasse_exact,taylor_coeff_zero,one_div,inv_mul_cancel₀ h]

/-- At exponent zero the actual successful handoff normalizes its selected
value to one. All finite requests therefore succeed once the root table
has been admitted and the target is nonzero at the other simple marks.
This is the finite successor frame, not the later leading Laurent frame. -/
theorem finiteFrame_of_run_zero
    (port : RetainedScalarRootPort K Q)
    (b : Finished (Old T) Q u s)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hRaw : run T b = some (out,b.r,target)) (hr : b.r = 0)
    {F : K[X]} (hF : denseCertificatePolynomial (mapWord (scalar T) b.cover) = F)
    (hs : F.Separable) (hq : ((Q : ℕ) : K) ≠ 0) {m : ℕ} (tp : Fin m → K)
    (ht : ∀ j, F.IsRoot (tp j))
    (hn : ∀ j, tp j ≠ out.ready.selected → (denseCertificatePolynomial target).eval (tp j) ≠ 0)
    (xs : Vector K m)
    (hx : runRoundedBranchRootTable port target out.ready.selected tp = some xs) :
    ∃ frame, DenseReducedN4Frame.fromPackets port (mapWord (scalar T) b.cover) target
      out.ready.selected tp b.r (scalar T b.zeta) out.rows out.stages = some frame := by
  let f := mapWord (scalar T) b.cover
  let read := roundedBranchReweighted xs
    (DenseReducedN4Frame.frozenTable f tp
      (fun j => roundedBranchWeight out.ready.selected (tp j) b.r) (scalar T b.zeta) out.rows)
  have he (j : Fin m) : (denseCertificatePolynomial target).eval (tp j) ≠ 0 := by
    by_cases hj : tp j = out.ready.selected
    · rw [hj,returnedTarget_eval_selected_zero T b out target hRaw hr]
      exact one_ne_zero
    · exact hn j hj
  have hM : denseBranchCRTAssemble f tp read ≠ none := by
    intro h
    obtain ⟨j,sb,ij,hbad⟩ := (denseBranchCRTAssemble_none_iff f tp read).mp h
    obtain ⟨v,hv⟩ := zeroWeightFiniteRowAccepted T b out target hRaw hF hs hq tp xs j (ht j)
      (by simp [roundedBranchWeight,hr]) (he j) sb ij
    have H : read j sb ij = some v := hv
    simp [H] at hbad
  cases h : denseBranchCRTAssemble f tp read with
  | none => exact (hM h).elim
  | some M =>
    refine ⟨⟨xs,M,out.rows,out.stages⟩,?_⟩
    rw [DenseReducedN4Frame.fromPackets,hx]
    change (denseBranchCRTAssemble f tp read).map _ = _
    rw [h]
    rfl

/-- On the exact reached bank all unselected slot tests are redundant.
This proof does not alter root refusals or the matching selected guard. -/
theorem fromPacketsSelected_eq_of_run
    (port : RetainedScalarRootPort K Q)
    (b : Finished (Old T) Q u s)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hRaw : run T b = some (out,b.r,target))
    {F : K[X]} (hF : denseCertificatePolynomial (mapWord (scalar T) b.cover) = F)
    (hs : F.Separable) (hq : ((Q : ℕ) : K) ≠ 0) {m : ℕ} (tp : Fin m → K)
    (sel : Fin m) (hsel : tp sel = out.ready.selected) (hinj : Function.Injective tp)
    (ht : ∀ j, F.IsRoot (tp j))
    (hn : ∀ j, j ≠ sel → (denseCertificatePolynomial target).eval (tp j) ≠ 0) :
    fromPacketsSelected port (mapWord (scalar T) b.cover) target
        out.ready.selected tp sel b.r (scalar T b.zeta) out.rows out.stages =
      DenseReducedN4Frame.fromPackets port (mapWord (scalar T) b.cover) target
        out.ready.selected tp b.r (scalar T b.zeta) out.rows out.stages := by
  unfold fromPacketsSelected DenseReducedN4Frame.fromPackets
  congr 1
  funext xs
  dsimp only
  rw [assembleSelected_eq]
  intro j hj sb ij
  have hAway : tp j ≠ out.ready.selected := fun he => hj (hinj (he.trans hsel.symm))
  obtain ⟨c,hc⟩ := offmarkFiniteRowAccepted T b out target hRaw hF hs hq tp xs j
    (ht j) hAway (hn j hj) sb ij
  rw [hc]
  rfl

/-- Same leading mount after the abbreviated finite admission test.
Root and selected or leading failures still reach the original reply. -/
def mountReachedSelected (port : RetainedScalarRootPort K Q)
    (b : Finished (Old T) Q u s)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (α : Fin Q → K) {m : ℕ} (tp : Fin m → K) (sel : Fin m) :
    Option (DenseReducedN4Leading.Input K Q m s) :=
  let f := mapWord (scalar T) b.cover
  (fromPacketsSelected port f target out.ready.selected tp sel b.r (scalar T b.zeta)
      out.rows out.stages).bind (DenseReducedN4Leading.mount f target b.d (-out.ready.inf) α)

theorem mountReachedSelected_eq_of_run
    (port : RetainedScalarRootPort K Q)
    (b : Finished (Old T) Q u s)
    (out : DenseOrbitAllGrades.Output K Q u (DenseOrbitRestart.orbitWidth u s b.d n))
    (target : DenseMaskRow K (DenseOrbitRestart.orbitWidth u s b.d n))
    (hRaw : run T b = some (out,b.r,target))
    {F : K[X]} (hF : denseCertificatePolynomial (mapWord (scalar T) b.cover) = F)
    (hs : F.Separable) (hq : ((Q : ℕ) : K) ≠ 0) (α : Fin Q → K)
    {m : ℕ} (tp : Fin m → K) (sel : Fin m) (hsel : tp sel = out.ready.selected)
    (hinj : Function.Injective tp) (ht : ∀ j, F.IsRoot (tp j))
    (hn : ∀ j, j ≠ sel → (denseCertificatePolynomial target).eval (tp j) ≠ 0) :
    mountReachedSelected T port b out target α tp sel =
      MountedReachedFrame.mountReached port (mapWord (scalar T) b.cover)
        (scalar T b.zeta) b.d α tp out b.r target := by
  dsimp only [mountReachedSelected,MountedReachedFrame.mountReached]
  rw [fromPacketsSelected_eq_of_run T port b out target hRaw hF hs hq tp sel hsel hinj ht hn]
  rfl

end
end GrowthRootAdmission
end PrimeFieldFactorization.RiemannRoch
