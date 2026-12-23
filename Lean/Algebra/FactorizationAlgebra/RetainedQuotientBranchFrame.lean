module

public import FactorizationAlgebra.RetainedQuotientBranchResidues

/-! One checked quotient root word supplies the phase scaling of
every guarded finite branch slot of the same issued bank. Only
grade/row/column indices are traversed. The old CRT assembly is a
proof-side comparison, never a step of this producer. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial PrimeFieldFactorization
namespace PrimeFieldFactorization.RiemannRoch.QuotientBranchFrame

open ExactMonic QuotientBranchResidues

section Ladder
variable {A : Type} (O : CoeffOps A)

/-- A forward shared table: each new grade multiplies its predecessor once. -/
def ladder (rho : A) : (n : ℕ) → Vector A (n+1)
  | 0 => #v[O.one]
  | n+1 =>
      let old := ladder rho n
      old.push (O.mul old[n] rho)

theorem ladder_eval {K : Type} [Field K] (R : FibreRead O K) (rho : A)
    (n j : ℕ) (hj : j < n+1) :
    R.eval ((ladder O rho n)[j]'hj) = (R.eval rho)^j := by
  induction n generalizing j with
  | zero =>
    have h : j = 0 := by omega
    subst j
    simpa [ladder] using R.one
  | succ n ih =>
    rw [ladder]
    by_cases h : j < n+1
    · rw [Vector.getElem_push_lt h]
      exact ih j h
    · have h' : j = n+1 := by omega
      subst j
      rw [Vector.getElem_push_eq,R.mul,ih n (Nat.lt_succ_self n),pow_succ]

variable {q : ℕ} [NeZero q]

def grades (rho : A) : Fin q → A :=
  let v := ladder O rho (q-1)
  fun b => v[b.val]'(by have := b.isLt; have := NeZero.pos q; omega)

theorem grades_eval {K : Type} [Field K] (R : FibreRead O K) (rho : A) (b : Fin q) :
    R.eval (grades O rho b) = (R.eval rho)^b.val :=
  ladder_eval O R rho (q-1) b.val _

end Ladder

section Equality

variable {K : Type} [Field K] [DecidableEq K] {w : ℕ} (f : DenseMaskRow K w)
variable {F : K[X]} (hf : denseCertificatePolynomial f = F) (hm : F.Monic)
variable (hd : 1 < F.natDegree)

theorem model_eval (a : K) (ha : F.IsRoot a) (x : DenseMaskRow K F.natDegree) :
    (model f hf hm hd a ha).eval x = (denseCertificatePolynomial x).eval a := by
  change markSpecialization F a ha (AdjoinRoot.mk F (readVector (baseModel K) x)) = _
  rw [mark_specialization_mk]
  congr 1
  ext j
  rw [coeff_readVector,denseCertificatePolynomial_coeff,denseCertificateRead]
  split <;> rfl

private theorem word_degree {d : ℕ} (x : DenseMaskRow K d) (hd : 0 < d) :
    (denseCertificatePolynomial x).natDegree < d := by
  by_cases hx : denseCertificatePolynomial x = 0
  · simpa [hx]
  by_contra! h
  have H := denseCertificatePolynomial_coeff x (denseCertificatePolynomial x).natDegree
  rw [denseCertificateRead,dite_eq_right (not_lt.mpr h),← leadingCoeff] at H
  exact (leadingCoeff_ne_zero.mpr hx) H

/-- Boolean word equality is whole-root equality for canonical
bounded representatives of the same split square-free chart. -/
theorem equal_iff_fibres (hs : F.Splits) (hsep : F.Separable)
    (x y : DenseMaskRow K F.natDegree) :
    (ops f F.natDegree).eq x y = true ↔ ∀ a (ha : F.IsRoot a),
      (model f hf hm hd a ha).eval x = (model f hf hm hd a ha).eval y := by
  have hEq : (ops f F.natDegree).eq x y = true ↔ x = y := by
    change ((List.finRange F.natDegree).all fun j => decide (x j = y j)) = true ↔ x = y
    simp [List.all_eq_true,funext_iff]
  rw [hEq]
  constructor
  · rintro rfl a ha
    rfl
  · intro H
    have hcard : F.roots.toFinset.card = F.natDegree := by
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots]
    have HP : denseCertificatePolynomial x = denseCertificatePolynomial y := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ F.roots.toFinset
      · intro t ht
        have h := H t ((mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp ht))
        simpa only [model_eval f hf hm hd] using h
      · rw [hcard,max_lt_iff]
        exact ⟨word_degree x (Nat.zero_lt_one.trans hd),word_degree y (Nat.zero_lt_one.trans hd)⟩
    funext j
    have H' := congrArg (fun p : K[X] => p.coeff j.val) HP
    simpa only [denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_left j.isLt] using H'

end Equality

section Frame
variable {K : Type} [Field K] [DecidableEq K] {w d u q : ℕ}
variable [NeZero q] (f : DenseMaskRow K w)
local notation "J" => Fin q
local notation "Ix" => J × J

/-- The selected component is exactly 1; other components satisfy the
issued normalized target. Nonzero is checked independently. -/
def checkRoot (cardK : ℕ) (target : DenseMaskRow K u) (t : K) (rho : DenseMaskRow K d) : Bool :=
  let O := ops f d
  let C := scalarWord (K := K) d
  let X := markX (K := K) d
  let δ := zeroBit O cardK (O.sub X (C t))
  let G := O.add δ (O.mul (O.sub O.one δ) (hasse O C X target 0))
  (O.eq (power O rho q) G && O.eq (O.mul δ (O.sub rho O.one)) O.zero) &&
    O.eq (zeroBit O cardK rho) O.zero

/-- Freeze each active slot once in the old grade/phase/column order. -/
def frozen (cardK : ℕ) (rows : J → J → DenseReducedGrades.Entry K q)
    (t : K) (r : ℕ) (ζ : K) : Ix → J → Packet (DenseMaskRow K d) :=
  let a := Vector.ofFn fun b : J => Vector.ofFn fun s : J => Vector.ofFn fun i : J =>
    frozenSlot f d cardK rows t r ζ (s,b) i
  fun sb i => a[sb.2.val][sb.1.val][i.val]

theorem frozen_exact (cardK : ℕ) (rows : J → J → DenseReducedGrades.Entry K q)
    (t : K) (r : ℕ) (ζ : K) (sb : Ix) (i : J) :
    frozen (d := d) f cardK rows t r ζ sb i = frozenSlot f d cardK rows t r ζ sb i := by
  simp only [frozen,Vector.getElem_ofFn]

def ready (tab : Ix → J → Packet (DenseMaskRow K d)) : Bool :=
  let O := ops f d
  decide (∀ a : Ix × J, O.eq (tab a.1 a.2).ok O.one = true)

/-- Form the actual finite matrix parameter of the same solver.
Off-grade columns stay identically zero, and grade powers only
scale values, never changing the previously checked pole guards. -/
def entries (rho : DenseMaskRow K d) (tab : Ix → J → Packet (DenseMaskRow K d)) :
    Ix → Ix → DenseMaskRow K w :=
  let O := ops f d
  let p := grades O rho
  let a := Vector.ofFn fun b : J => Vector.ofFn fun s : J => Vector.ofFn fun i : J =>
    denseMarkResize (O.mul (p b) (tab (s,b) i).value) w
  fun sb bi => if bi.1 = sb.2 then a[sb.2.val][sb.1.val][bi.2.val]
    else O.zero |> (denseMarkResize · w)

def mount (cardK : ℕ) (target : DenseMaskRow K u) (t : K) (r : ℕ) (ζ : K)
    (rho : DenseMaskRow K d) (rows : J → J → DenseReducedGrades.Entry K q) :
    Option (Ix → Ix → DenseMaskRow K w) :=
  if checkRoot (q := q) f cardK target t rho then
    let tab := frozen (d := d) f cardK rows t r ζ
    if ready f tab then some (entries f rho tab) else none
  else none

variable [Fintype K] {F : K[X]}
variable (hf : denseCertificatePolynomial f = F) (hm : F.Monic) (hd : 1 < F.natDegree)
variable (hs : F.Splits) (hsep : F.Separable)

set_option maxHeartbeats 850000 in
omit [NeZero q] in
include hs hsep in
theorem checkRoot_exact
    (cardK : ℕ) (hcard : cardK = Fintype.card K) (target : DenseMaskRow K u) (t : K)
    (rho : DenseMaskRow K F.natDegree) :
    checkRoot (q := q) f cardK target t rho = true ↔ ∀ a (ha : F.IsRoot a),
      let z := (model f hf hm hd a ha).eval rho
      z^q = roundedBranchScalar target t a ∧ (a = t → z = 1) ∧ z ≠ 0 := by
  let O := ops f F.natDegree
  let C := scalarWord (K := K) F.natDegree
  let X := markX (K := K) F.natDegree
  let δ := zeroBit O cardK (O.sub X (C t))
  let G := O.add δ (O.mul (O.sub O.one δ) (hasse O C X target 0))
  change ((O.eq (power O rho q) G && O.eq (O.mul δ (O.sub rho O.one)) O.zero) &&
    O.eq (zeroBit O cardK rho) O.zero) = true ↔ _
  simp only [Bool.and_eq_true]
  rw [equal_iff_fibres f hf hm hd hs hsep,equal_iff_fibres f hf hm hd hs hsep,
    equal_iff_fibres f hf hm hd hs hsep]
  have H (a : K) (ha : F.IsRoot a) :
      let M := model f hf hm hd a ha
      (M.eval (power O rho q) = M.eval G ↔ M.eval rho ^ q = roundedBranchScalar target t a) ∧
      (M.eval (O.mul δ (O.sub rho O.one)) = M.eval O.zero ↔ (a = t → M.eval rho = 1)) ∧
      (M.eval (zeroBit O cardK rho) = M.eval O.zero ↔ M.eval rho ≠ 0) := by
    let M := model f hf hm hd a ha
    have hC (c : K) : M.eval (C c) = c := model_scalar f hf hm hd a ha c
    have hx : M.eval X = a := model_mark f hf hm hd a ha
    have hδ : M.eval δ = if a = t then 1 else 0 := by
      change M.eval (zeroBit O cardK (O.sub X (C t))) = _
      rw [zeroBit_eval O cardK M hcard,M.sub,hx,hC]
      simp only [sub_eq_zero]
    have hG : M.eval G = roundedBranchScalar target t a := by
      change M.eval (O.add δ (O.mul (O.sub O.one δ) (hasse O C X target 0))) = _
      rw [M.add,M.mul,M.sub,M.one,hδ,hasse_eval O M C X a hC hx,roundedBranchScalar]
      by_cases hh : a = t <;> simp [hh]
    have hZ := zeroBit_eval O cardK M hcard rho
    change (_ ↔ _) ∧ (_ ↔ _) ∧ (_ ↔ _)
    refine ⟨by rw [power_eval,hG],?_,?_⟩
    · change M.eval (O.mul δ (O.sub rho O.one)) = M.eval O.zero ↔ (a = t → M.eval rho = 1)
      rw [M.mul,M.sub,M.one,M.zero,hδ]
      by_cases hh : a = t <;> simp [hh,sub_eq_zero]
    · change M.eval (zeroBit O cardK rho) = M.eval O.zero ↔ M.eval rho ≠ 0
      rw [hZ,M.zero]
      by_cases hh : M.eval rho = 0 <;> simp [hh]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩ a ha
    exact ⟨(H a ha).1.mp (h₁ a ha),(H a ha).2.1.mp (h₂ a ha),(H a ha).2.2.mp (h₃ a ha)⟩
  · intro h
    exact ⟨⟨fun a ha => (H a ha).1.mpr (h a ha).1,
      fun a ha => (H a ha).2.1.mpr (h a ha).2.1⟩,
      fun a ha => (H a ha).2.2.mpr (h a ha).2.2⟩

include hf hm hd hs hsep in
theorem ready_exact
    (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (rows : J → J → DenseReducedGrades.Entry K q) (t : K) (r : ℕ) (ζ : K) :
    ready f (frozen (d := F.natDegree) f cardK rows t r ζ) = true ↔
      ∀ (sb : Ix) (i : J) (a : K), F.IsRoot a → ∃ c,
        denseBranchColumnResidue (rows i sb.2).1 a (roundedBranchWeight t a r) ζ 1
          (denseMarkedHasse f a 1) sb.1 sb.2 = some c := by
  simp only [ready,decide_eq_true_eq,frozen_exact,
    equal_iff_fibres f hf hm hd hs hsep]
  constructor
  · intro H sb i a ha
    have hh := H (sb,i) a ha
    rw [(model f hf hm hd a ha).one] at hh
    refine ⟨(model f hf hm hd a ha).eval (frozenSlot f F.natDegree cardK rows t r ζ sb i).value,?_⟩
    rw [← frozenSlot_exact f hf hm hd hsep cardK hcard rows t r ζ sb i a ha]
    simp only [specialize,hh,ite_true]
  · intro H x a ha
    obtain ⟨c,hc⟩ := H x.1 x.2 a ha
    rw [← frozenSlot_exact f hf hm hd hsep cardK hcard rows t r ζ x.1 x.2 a ha,specialize] at hc
    rw [(model f hf hm hd a ha).one]
    split at hc
    · assumption
    · cases hc

omit [Fintype K] in
private theorem resize_degree {e : ℕ} (a : DenseMaskRow K e) (he : 0 < e) (hew : e ≤ w) :
    (denseCertificatePolynomial (denseMarkResize a w)).natDegree < e := by
  rw [denseMarkResize_pad a hew]
  exact word_degree a he

omit [Fintype K] in
include hd in
private theorem entries_degree (hdw : F.natDegree ≤ w) (rho : DenseMaskRow K F.natDegree)
    (tab : Ix → J → Packet (DenseMaskRow K F.natDegree)) (sb bi : Ix) :
    (denseCertificatePolynomial (entries f rho tab sb bi)).natDegree < F.natDegree := by
  unfold entries
  dsimp only
  split
  · simp only [Vector.getElem_ofFn]
    exact resize_degree _ (Nat.zero_lt_one.trans hd) hdw
  · exact resize_degree _ (Nat.zero_lt_one.trans hd) hdw

set_option maxHeartbeats 850000 in
include hsep in
private theorem entries_at (hdw : F.natDegree ≤ w)
    (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (rows : J → J → DenseReducedGrades.Entry K q) (t : K) (r : ℕ) (ζ : K)
    (rho : DenseMaskRow K F.natDegree) (sb bi : Ix) (a : K) (ha : F.IsRoot a)
    (hready : ∀ (s : Ix) (j : J), ∃ c,
      denseBranchColumnResidue (rows j s.2).1 a (roundedBranchWeight t a r) ζ 1
        (denseMarkedHasse f a 1) s.1 s.2 = some c) :
    let V := entries f rho (frozen (d := F.natDegree) f cardK rows t r ζ)
    let z := (model f hf hm hd a ha).eval rho
    (if bi.1 = sb.2 then
      (denseBranchColumnResidue (rows bi.2 sb.2).1 a (roundedBranchWeight t a r) ζ 1
        (denseMarkedHasse f a 1) sb.1 sb.2).map (fun c => z^sb.2.val*c)
      else some 0) = some ((denseCertificatePolynomial (V sb bi)).eval a) := by
  let M := model f hf hm hd a ha
  unfold entries
  dsimp only
  by_cases h : bi.1 = sb.2
  · simp only [h,ite_true,Vector.getElem_ofFn,frozen_exact]
    obtain ⟨c,hc⟩ := hready sb bi.2
    have H := (frozenSlot_exact f hf hm hd hsep cardK hcard rows t r ζ sb bi.2 a ha).trans hc
    have hv : M.eval (frozenSlot f F.natDegree cardK rows t r ζ sb bi.2).value = c := by
      unfold specialize at H
      split at H
      · exact Option.some.inj H
      · cases H
    rw [hc,Option.map_some,denseMarkResize_pad _ hdw,← model_eval f hf hm hd a ha]
    change some (M.eval rho ^ sb.2.val * c) = some (M.eval ((ops f F.natDegree).mul _ _))
    rw [M.mul,grades_eval _ M rho sb.2,hv]
  · simp only [h,ite_false,denseMarkResize_pad _ hdw,← model_eval f hf hm hd a ha]
    rw [M.zero]

omit [Fintype K] in
private theorem mount_parts
    (cardK : ℕ) (target : DenseMaskRow K u) (t : K) (r : ℕ) (ζ : K)
    (rho : DenseMaskRow K d) (rows : J → J → DenseReducedGrades.Entry K q)
    (M : Ix → Ix → DenseMaskRow K w)
    (h : mount f cardK target t r ζ rho rows = some M) :
    checkRoot (q := q) f cardK target t rho = true ∧
      ready f (frozen (d := d) f cardK rows t r ζ) = true ∧
      M = entries f rho (frozen (d := d) f cardK rows t r ζ) := by
  unfold mount at h
  split at h <;> rename_i h₁
  · dsimp only at h
    split at h <;> rename_i h₂
    · exact ⟨h₁,h₂,(Option.some.inj h).symm⟩
    · cases h
  · cases h

include hs hsep in
/-- A successful native mount contains the same guarded values and the
same grade phases at every original mark, in the unmodified solver
coordinate order. No extra scalar root selection is inferred. -/
theorem mount_at (hdw : F.natDegree ≤ w)
    (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (target : DenseMaskRow K u) (rows : J → J → DenseReducedGrades.Entry K q)
    (t : K) (r : ℕ) (ζ : K) (rho : DenseMaskRow K F.natDegree)
    (M : Ix → Ix → DenseMaskRow K w)
    (H : mount f cardK target t r ζ rho rows = some M)
    (sb bi : Ix) (a : K) (ha : F.IsRoot a) :
    let z := (model f hf hm hd a ha).eval rho
    (if bi.1 = sb.2 then
      (denseBranchColumnResidue (rows bi.2 sb.2).1 a (roundedBranchWeight t a r) ζ 1
        (denseMarkedHasse f a 1) sb.1 sb.2).map (fun c => z^sb.2.val*c)
      else some 0) = some ((denseCertificatePolynomial (M sb bi)).eval a) := by
  obtain ⟨_,h₂,rfl⟩ := mount_parts f cardK target t r ζ rho rows M H
  exact entries_at f hf hm hd hsep hdw cardK hcard rows t r ζ rho sb bi a ha
    (fun s j => (ready_exact f hf hm hd hs hsep cardK hcard rows t r ζ).mp h₂ s j a ha)

include hf hm hd hs hsep in
/-- A pole failure or invalid supplied root word is never mistaken for
an accepted zero coefficient. -/
theorem mount_none_iff
    (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (target : DenseMaskRow K u) (rows : J → J → DenseReducedGrades.Entry K q)
    (t : K) (r : ℕ) (ζ : K) (rho : DenseMaskRow K F.natDegree) :
    mount f cardK target t r ζ rho rows = none ↔
    checkRoot (q := q) f cardK target t rho ≠ true ∨
      ∃ (sb : Ix) (i : J) (a : K), F.IsRoot a ∧
        denseBranchColumnResidue (rows i sb.2).1 a (roundedBranchWeight t a r) ζ 1
          (denseMarkedHasse f a 1) sb.1 sb.2 = none := by
  classical
  by_cases H : checkRoot (q := q) f cardK target t rho = true
  · have Hr := ready_exact f hf hm hd hs hsep cardK hcard rows t r ζ
    unfold mount
    simp only [H,ite_true,false_or,ne_eq,not_true_eq_false]
    by_cases h : ready f (frozen (d := F.natDegree) f cardK rows t r ζ) = true
    · simp only [h,ite_true,reduceCtorEq,false_iff]
      intro hh
      obtain ⟨sb,i,a,ha,hno⟩ := hh
      have hh := Hr.mp h
      obtain ⟨c,hc⟩ := hh sb i a ha
      rw [hno] at hc
      cases hc
    · simp [h]
      have hbad := Hr.not.mp h
      push Not at hbad
      obtain ⟨sb,i,a,ha,hbad⟩ := hbad
      refine ⟨sb.1,sb.2,i,a,ha,?_⟩
      cases h' : denseBranchColumnResidue (rows i sb.2).1 a (roundedBranchWeight t a r) ζ 1
          (denseMarkedHasse f a 1) sb.1 sb.2 with
      | none => rfl
      | some x => exact False.elim (hbad x h')
  · simp [mount,H]

set_option maxHeartbeats 1300000 in
include hs hsep in
/-- The issued root word must agree with the chosen scalar phases,
not just have the right qth power. With that honest condition, this
is the same padded finite matrix, coefficient for coefficient. -/
theorem mount_eq_reference (hdw : F.natDegree ≤ w)
    (cardK : ℕ) (hcard : cardK = Fintype.card K)
    (target : DenseMaskRow K u) (rows : J → J → DenseReducedGrades.Entry K q)
    (t : K) (r : ℕ) (ζ : K) (rho : DenseMaskRow K F.natDegree)
    {m : ℕ} (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j))) (xs : Vector K m)
    (hroot : ∀ j : Fin m, F.IsRoot (tp j))
    (hPhase : ∀ j : Fin m, (model f hf hm hd (tp j) (hroot j)).eval rho = xs[j.val])
    (hρ : checkRoot (q := q) f cardK target t rho = true)
    (old : Ix → Ix → DenseMaskRow K w)
    (hOld : denseBranchCRTAssemble f tp
      (roundedBranchReweighted xs (denseRootFreeBranchResidues f tp
        (fun j => roundedBranchWeight t (tp j) r) ζ (fun i b => (rows i b).1))) = some old) :
    mount f cardK target t r ζ rho rows = some old := by
  let ref := roundedBranchReweighted xs (denseRootFreeBranchResidues f tp
    (fun j => roundedBranchWeight t (tp j) r) ζ (fun i b => (rows i b).1))
  have hCover (a : K) (ha : F.IsRoot a) : ∃ j, tp j = a := by
    have H := ha
    rw [IsRoot.def,hprod,eval_prod] at H
    obtain ⟨j,_,hj⟩ := Finset.prod_eq_zero_iff.mp H
    have h : a = tp j := by simpa only [eval_sub,eval_X,eval_C,sub_eq_zero] using hj
    exact ⟨j,h.symm⟩
  have hTab (j : Fin m) (sb : Ix) (i : J) :
      denseRootFreeBranchResidues f tp (fun j => roundedBranchWeight t (tp j) r)
        ζ (fun i b => (rows i b).1) j sb i =
      denseBranchColumnResidue (rows i sb.2).1 (tp j) (roundedBranchWeight t (tp j) r) ζ 1
        (denseMarkedHasse f (tp j) 1) sb.1 sb.2 := rfl
  let v (j : Fin m) (sb bi : Ix) := (ref j sb bi).getD 0
  have vRead (j : Fin m) (sb bi : Ix) : ref j sb bi = some (v j sb bi) := by
    unfold v
    cases H : ref j sb bi with
    | some c => rfl
    | none =>
      have h := (denseBranchCRTAssemble_none_iff f tp ref).mpr ⟨j,sb,bi,H⟩
      rw [hOld] at h
      cases h
  obtain ⟨old',hr,hCRT⟩ := denseBranchCRTAssemble_exact f hf (hd.trans_le hdw)
    hm hsep tp hprod ref v vRead
  have he : old' = old := Option.some.inj (hr.symm.trans hOld)
  subst old'
  have all (j : Fin m) (sb bi : Ix) :
      ref j sb bi = some ((denseCertificatePolynomial (old sb bi)).eval (tp j)) := by
    rw [vRead,hCRT]
    congr 1
    have hinj := Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hsep)
    exact (normCRT_assemble_eval F tp hprod hinj (fun j => v j sb bi) j).symm
  have hReady : ready f (frozen (d := F.natDegree) f cardK rows t r ζ) = true := by
    apply (ready_exact f hf hm hd hs hsep cardK hcard rows t r ζ).mpr
    intro sb i a ha
    obtain ⟨j,rfl⟩ := hCover a ha
    have hh := all j sb (sb.2,i)
    change roundedBranchReweighted xs _ j sb (sb.2,i) = _ at hh
    rw [roundedBranchReweighted,ite_eq_left rfl,hTab] at hh
    cases H : denseBranchColumnResidue (rows i sb.2).1 (tp j) (roundedBranchWeight t (tp j) r)
        ζ 1 (denseMarkedHasse f (tp j) 1) sb.1 sb.2 with
    | none => rw [H] at hh; cases hh
    | some c => exact ⟨c,rfl⟩
  let M := entries f rho (frozen (d := F.natDegree) f cardK rows t r ζ)
  have hMount : mount f cardK target t r ζ rho rows = some M := by
    change (if checkRoot (q := q) f cardK target t rho then
      if ready f (frozen (d := F.natDegree) f cardK rows t r ζ) then some M else none
      else none) = some M
    simp [hρ,hReady]
  have hValues (sb bi : Ix) (j : Fin m) :
      (denseCertificatePolynomial (M sb bi)).eval (tp j) =
        (denseCertificatePolynomial (old sb bi)).eval (tp j) := by
    have H := mount_at f hf hm hd hs hsep hdw cardK hcard target rows t r ζ rho M hMount sb bi
      (tp j) (hroot j)
    dsimp only at H
    rw [hPhase j,← hTab] at H
    exact Option.some.inj (H.symm.trans (all j sb bi))
  have hOld' (sb bi : Ix) : (denseCertificatePolynomial (old sb bi)).natDegree < F.natDegree := by
    rw [hCRT,branchCRTFrame]
    exact natDegree_modByMonic_lt _ hm (fun h => by rw [h,natDegree_one] at hd; omega)
  have hCount : F.roots.toFinset.card = F.natDegree := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep),← hs.natDegree_eq_card_roots]
  have H (sb bi : Ix) : denseCertificatePolynomial (M sb bi) = denseCertificatePolynomial (old sb bi) := by
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ F.roots.toFinset
    · intro a ha
      obtain ⟨j,rfl⟩ := hCover a ((mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp ha))
      exact hValues sb bi j
    · rw [hCount,max_lt_iff]
      exact ⟨entries_degree f hd hdw rho _ sb bi,hOld' sb bi⟩
  have hM : M = old := by
    funext sb bi k
    have hk := congrArg (fun p : K[X] => p.coeff k.val) (H sb bi)
    simpa only [denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_left k.isLt] using hk
  exact hMount.trans (congrArg some hM)

end Frame
end PrimeFieldFactorization.RiemannRoch.QuotientBranchFrame
