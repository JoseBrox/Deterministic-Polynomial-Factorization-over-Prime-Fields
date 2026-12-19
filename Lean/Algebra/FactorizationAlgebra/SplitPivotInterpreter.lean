module
public import FactorizationAlgebra.SplitStraightLine
public import FactorizationAlgebra.ProperSplit
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace PrimeFieldFactorization
open Polynomial

/-- A zero test can just select a branch or can permit division on the
uniformly nonzero branch. This is a finite supplied control tree. -/
inductive SplitPivotTree where
  | halt
  | mac (cmd : SplitMAC) (next : SplitPivotTree)
  | pivot (j : ℕ) (divide : Option (ℕ × ℕ)) (zero nonzero : SplitPivotTree)

/-- A split retains the actual reached pivot representative. A verification
failure is a separate outcome, not a prime-field verdict. -/
inductive SplitPivotOutcome (R : Type*) where
  | done (state : ℕ → R)
  | split (pivot left right : R)
  | badInverse

section
variable {K : Type*} [Field K] [DecidableEq K]

/-- Extended Euclid in the actual native polynomial ring. One may substitute
a different inverse producer; the run always checks it before use. -/
noncomputable def extendedPivotInverse (h a : K[X]) : K[X] :=
  EuclideanDomain.gcdB h a * ↑(normUnit (EuclideanDomain.gcd h a))

theorem extendedPivotInverse_valid (h a : K[X]) (hm : h.Monic)
    (hu : normalize (EuclideanDomain.gcd h a) = 1) :
    (a * extendedPivotInverse h a - 1) %ₘ h = 0 := by
  apply (modByMonic_eq_zero_iff_dvd hm).mpr
  let n : K[X] := ↑(normUnit (EuclideanDomain.gcd h a))
  have hb : (h * EuclideanDomain.gcdA h a + a * EuclideanDomain.gcdB h a) * n = 1 :=
    (congrArg (fun z : K[X] => z * n) (EuclideanDomain.gcd_eq_gcd_ab h a)).symm.trans
      ((normalize_apply _).symm.trans hu)
  have he : a * extendedPivotInverse h a - 1 =
      -(h * (EuclideanDomain.gcdA h a * ↑(normUnit (EuclideanDomain.gcd h a)))) := by
    change a * (EuclideanDomain.gcdB h a * n) - 1 = -(h * (EuclideanDomain.gcdA h a * n))
    rw [← hb, add_mul]
    simp only [mul_assoc]
    abel
  rw [he, dvd_neg]
  exact dvd_mul_right _ _

noncomputable def splitPivotRun (h : K[X]) (inv : K[X] → K[X]) :
    SplitPivotTree → (ℕ → K[X]) → SplitPivotOutcome K[X]
  | .halt, r => .done r
  | .mac cmd next, r => splitPivotRun h inv next (splitMACStep (· %ₘ h) r cmd)
  | .pivot j division zero nonzero, r =>
    let a := r j
    let d := normalize (EuclideanDomain.gcd h a)
    if d = h then splitPivotRun h inv zero r
    else if d = 1 then
      match division with
      | none => splitPivotRun h inv nonzero r
      | some (dst,num) =>
        let y := inv a
        if (a*y-1) %ₘ h = 0 then
          splitPivotRun h inv nonzero (Function.update r dst ((r num*y) %ₘ h))
        else .badInverse
    else .split a d (h /ₘ d)

/-- Reference scalar control. No dynamic component index is an input to the
native run. Evaluation at each genuine root is proof-side only. -/
noncomputable def splitPivotScalar : SplitPivotTree → (ℕ → K) → (ℕ → K)
  | .halt, r => r
  | .mac cmd next, r => splitPivotScalar next (splitMACStep id r cmd)
  | .pivot j division zero nonzero, r =>
    if r j = 0 then splitPivotScalar zero r
    else match division with
    | none => splitPivotScalar nonzero r
    | some (dst,num) => splitPivotScalar nonzero (Function.update r dst (r num / r j))

omit [DecidableEq K] in
theorem splitPivotResidue_eval (h a : K[X]) (x : K) (hx : h.eval x = 0) :
    (a %ₘ h).eval x = a.eval x := by
  have he := congrArg (eval x) (modByMonic_add_div a h)
  simpa only [eval_add, eval_mul, hx, zero_mul, add_zero] using he

omit [DecidableEq K] in
theorem splitPivotInverse_at_root (h a y : K[X]) (x : K) (hx : h.eval x = 0)
    (hy : (a*y-1) %ₘ h = 0) : y.eval x = (a.eval x)⁻¹ := by
  have he := splitPivotResidue_eval h (a*y-1) x hx
  rw [hy, eval_zero, eval_sub, eval_mul, eval_one] at he
  have hmul := sub_eq_zero.mp he.symm
  exact eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact hmul)

/-- A mixed pivot is an exact proper native split of the *current* modulus,
with both observed kinds of roots. Uniform tests are not allowed to return
these factors as a proper split. -/
theorem splitPivot_mixed (h a : K[X]) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable)
    (h0 : normalize (EuclideanDomain.gcd h a) ≠ h)
    (h1 : normalize (EuclideanDomain.gcd h a) ≠ 1) :
    let d := normalize (EuclideanDomain.gcd h a)
    ProperSplit h d (h /ₘ d) ∧
      (∃ x, h.eval x = 0 ∧ a.eval x = 0) ∧ (∃ x, h.eval x = 0 ∧ a.eval x ≠ 0) := by
  let d := normalize (EuclideanDomain.gcd h a)
  let c := h /ₘ d
  obtain ⟨hd,hc,hprod,_,_,_⟩ := split_test_monic_gcd h a hm hsep
  change d * c = h at hprod
  have hc1 : c ≠ 1 := fun hh => h0 (by simpa only [hh,mul_one] using hprod)
  have hdp : 0 < d.natDegree := Nat.pos_of_ne_zero
    (fun hz => h1 (hd.natDegree_eq_zero.mp hz))
  have hcp : 0 < c.natDegree := Nat.pos_of_ne_zero
    (fun hz => hc1 (hc.natDegree_eq_zero.mp hz))
  have hsum : h.natDegree = d.natDegree + c.natDegree :=
    (congrArg natDegree hprod).symm.trans (hd.natDegree_mul hc)
  have hdlt : d.natDegree < h.natDegree := by omega
  exact ⟨properSplit_of_degree_test hm hd hprod hdp hdlt,
    (split_test_endpoints h a hm hs hsep).2.2.mp ⟨h1,hc1⟩⟩

/-- Common control prefix: a MAC or a verified uniform branch changes the
state componentwise. Mixed or invalid stops have no outgoing edge. -/
inductive SplitPivotPrefix (h : K[X]) (inv : K[X] → K[X]) :
    SplitPivotTree → (ℕ → K[X]) → SplitPivotTree → (ℕ → K[X]) → Prop where
  | refl (t) (r) : SplitPivotPrefix h inv t r t r
  | mac {cmd t r u s} :
      SplitPivotPrefix h inv t (splitMACStep (· %ₘ h) r cmd) u s →
      SplitPivotPrefix h inv (.mac cmd t) r u s
  | zero {j division z n r u s}
      (hz : normalize (EuclideanDomain.gcd h (r j)) = h) :
      SplitPivotPrefix h inv z r u s →
      SplitPivotPrefix h inv (.pivot j division z n) r u s
  | unitTest {j z n r u s}
      (hn : normalize (EuclideanDomain.gcd h (r j)) ≠ h)
      (hu : normalize (EuclideanDomain.gcd h (r j)) = 1) :
      SplitPivotPrefix h inv n r u s →
      SplitPivotPrefix h inv (.pivot j none z n) r u s
  | divide {j dst num z n r u s}
      (hn : normalize (EuclideanDomain.gcd h (r j)) ≠ h)
      (hu : normalize (EuclideanDomain.gcd h (r j)) = 1)
      (hi : (r j * inv (r j)-1) %ₘ h = 0) :
      SplitPivotPrefix h inv n (Function.update r dst ((r num * inv (r j)) %ₘ h)) u s →
      SplitPivotPrefix h inv (.pivot j (some (dst,num)) z n) r u s

/-- A terminal must be a halt, the reached mixed pivot, or a failed inverse
check on a uniformly nonzero pivot. The latter is not a split or a NO. -/
inductive SplitPivotStop (h : K[X]) (inv : K[X] → K[X]) :
    SplitPivotTree → (ℕ → K[X]) → SplitPivotOutcome K[X] → Prop where
  | halt (r) : SplitPivotStop h inv .halt r (.done r)
  | mixed (j division z n r)
      (hz : normalize (EuclideanDomain.gcd h (r j)) ≠ h)
      (hu : normalize (EuclideanDomain.gcd h (r j)) ≠ 1) :
      SplitPivotStop h inv (.pivot j division z n) r
        (.split (r j) (normalize (EuclideanDomain.gcd h (r j)))
          (h /ₘ normalize (EuclideanDomain.gcd h (r j))))
  | invalid (j dst num z n r)
      (hz : normalize (EuclideanDomain.gcd h (r j)) ≠ h)
      (hu : normalize (EuclideanDomain.gcd h (r j)) = 1)
      (hi : (r j * inv (r j)-1) %ₘ h ≠ 0) :
      SplitPivotStop h inv (.pivot j (some (dst,num)) z n) r .badInverse

theorem splitPivotRun_has_checked_prefix (h : K[X]) (inv : K[X] → K[X])
    (t : SplitPivotTree) (r : ℕ → K[X]) :
    ∃ u s, SplitPivotPrefix h inv t r u s ∧ SplitPivotStop h inv u s (splitPivotRun h inv t r) := by
  induction t generalizing r with
  | halt => exact ⟨.halt, r, .refl .., .halt r⟩
  | mac cmd t ih =>
    obtain ⟨u,s,hp,ht⟩ := ih (splitMACStep (· %ₘ h) r cmd)
    exact ⟨u,s,.mac hp,ht⟩
  | pivot j division z n ihz ihn =>
    by_cases hz : normalize (EuclideanDomain.gcd h (r j)) = h
    · obtain ⟨u,s,hp,ht⟩ := ihz r
      exact ⟨u,s,.zero hz hp,by simpa only [splitPivotRun,hz,ite_true] using ht⟩
    · by_cases hu : normalize (EuclideanDomain.gcd h (r j)) = 1
      · have hz1 : (1 : K[X]) ≠ h := hu ▸ hz
        cases division with
        | none =>
          obtain ⟨u,s,hp,ht⟩ := ihn r
          exact ⟨u,s,.unitTest hz hu hp,by simpa only [splitPivotRun,hz,hu,hz1,ite_false,ite_true] using ht⟩
        | some a =>
          obtain ⟨dst,num⟩ := a
          by_cases hi : (r j * inv (r j)-1) %ₘ h = 0
          · obtain ⟨u,s,hp,ht⟩ := ihn (Function.update r dst ((r num * inv (r j)) %ₘ h))
            exact ⟨u,s,.divide hz hu hi hp,
              by simpa only [splitPivotRun,hz,hu,hz1,hi,ite_false,ite_true] using ht⟩
          · refine ⟨_,r,.refl ..,?_⟩
            simpa only [splitPivotRun,hz,hu,hz1,hi,ite_false,ite_true] using
              SplitPivotStop.invalid (h := h) (inv := inv) j dst num z n r hz hu hi
      · refine ⟨_,r,.refl ..,?_⟩
        simpa only [splitPivotRun,hz,hu,ite_false] using
          SplitPivotStop.mixed (h := h) (inv := inv) j division z n r hz hu

theorem SplitPivotPrefix.scalar_agreement {h : K[X]} {inv : K[X] → K[X]}
    (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable)
    {t r u s} (hp : SplitPivotPrefix h inv t r u s) (x : K) (hx : h.eval x = 0) :
    splitPivotScalar t (fun j => (r j).eval x) =
      splitPivotScalar u (fun j => (s j).eval x) := by
  have endpoints (a : K[X]) := split_test_endpoints h a hm hs hsep
  induction hp with
  | refl => rfl
  | @mac cmd t r u s hp ih =>
    have he : (fun j => (splitMACStep (· %ₘ h) r cmd j).eval x) =
        splitMACStep id (fun j => (r j).eval x) cmd := by
      funext i
      unfold splitMACStep
      split
      · rw [splitPivotResidue_eval _ _ _ hx]
        simp only [eval_add, eval_mul, id_eq]
      · rfl
    rw [splitPivotScalar, ← he]
    exact ih
  | @zero j division z n r u s hz hp ih =>
    have hzero := (endpoints _).1.mp hz x hx
    simpa only [splitPivotScalar,hzero,ite_true] using ih
  | @unitTest j z n r u s hn hu hp ih =>
    have hne := (endpoints _).2.1.mp hu x hx
    simpa only [splitPivotScalar,hne,ite_false] using ih
  | @divide j dst num z n r u s hn hu hy hp ih =>
    have hne := (endpoints _).2.1.mp hu x hx
    have hei := splitPivotInverse_at_root h (r j) _ x hx hy
    have he : (fun i => (Function.update r dst ((r num * inv (r j)) %ₘ h) i).eval x) =
        Function.update (fun i => (r i).eval x) dst ((r num).eval x / (r j).eval x) := by
      funext i
      by_cases hh : i = dst
      · subst i
        rw [Function.update_self, Function.update_self, splitPivotResidue_eval _ _ _ hx,
          eval_mul, hei, div_eq_mul_inv]
      · rw [Function.update_of_ne hh, Function.update_of_ne hh]
    rw [splitPivotScalar, ite_eq_right hne, ← he]
    exact ih

theorem SplitPivotStop.mixed_sound {h : K[X]} {inv : K[X] → K[X]}
    (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable)
    {u s a d c} (he : SplitPivotStop h inv u s (.split a d c)) :
    ProperSplit h d c ∧
      (∃ x, h.eval x = 0 ∧ a.eval x = 0) ∧ (∃ x, h.eval x = 0 ∧ a.eval x ≠ 0) := by
  cases he with
  | mixed _ _ _ _ _ hz hu => exact splitPivot_mixed _ _ hm hs hsep hz hu

/-- Root-free checked extended Euclid cannot decline on an actual unit
branch. This is a semantic guarantee, not a tape-cost theorem. -/
theorem splitPivotRun_extended_ne_badInverse (h : K[X]) (hm : h.Monic)
    (t : SplitPivotTree) (r : ℕ → K[X]) :
    splitPivotRun h (extendedPivotInverse h) t r ≠ .badInverse := by
  intro hh
  obtain ⟨u,s,_,hs⟩ := splitPivotRun_has_checked_prefix h (extendedPivotInverse h) t r
  rw [hh] at hs
  cases hs with
  | invalid _ _ _ _ _ _ _ hu hi => exact hi (extendedPivotInverse_valid _ _ hm hu)



/-- With reduced initial registers, every reached register stays reduced.
Verification of the inverse precedes and is distinct from this store. -/
theorem SplitPivotPrefix.reduced {h : K[X]} {inv : K[X] → K[X]}
    (hm : h.Monic) (hn : h ≠ 1) {t r u s}
    (hp : SplitPivotPrefix h inv t r u s)
    (hr : ∀ i, (r i).natDegree < h.natDegree) :
    ∀ i, (s i).natDegree < h.natDegree := by
  induction hp with
  | refl => exact hr
  | mac hp ih =>
    apply ih
    intro i
    unfold splitMACStep
    split
    · exact natDegree_modByMonic_lt _ hm hn
    · exact hr i
  | zero _ hp ih => exact ih hr
  | unitTest _ _ hp ih => exact ih hr
  | @divide j dst num z n r u s hn' hu hy hp ih =>
    apply ih
    intro i
    by_cases he : i = dst
    · subst i
      rw [Function.update_self]
      exact natDegree_modByMonic_lt _ hm hn
    · rw [Function.update_of_ne he]
      exact hr i

/-- Joined interpreter contract. The prefix theorem separately identifies the
same reached configuration on all roots, including at a mixed or bad pivot. -/
theorem splitPivotRun_sound (h : K[X]) (hm : h.Monic) (hs : h.Splits) (hsep : h.Separable)
    (inv : K[X] → K[X]) (t : SplitPivotTree) (r : ℕ → K[X]) :
    match splitPivotRun h inv t r with
    | .done s => ∀ x : K, h.eval x = 0 →
        splitPivotScalar t (fun j => (r j).eval x) = fun j => (s j).eval x
    | .split a d c => ProperSplit h d c ∧
        (∃ x, h.eval x = 0 ∧ a.eval x = 0) ∧ (∃ x, h.eval x = 0 ∧ a.eval x ≠ 0)
    | .badInverse => True := by
  obtain ⟨u,s,hp,hstop⟩ := splitPivotRun_has_checked_prefix h inv t r
  cases hr : splitPivotRun h inv t r with
  | done outs =>
    rw [hr] at hstop
    cases hstop with
    | halt =>
      intro x hx
      exact hp.scalar_agreement hm hs hsep x hx
  | split a d c =>
    rw [hr] at hstop
    exact hstop.mixed_sound hm hs hsep
  | badInverse => trivial

end


section Control

private instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable def ph : (ZMod 5)[X] := X * (X - C 1)
private theorem ph_monic : ph.Monic := monic_X.mul (monic_X_sub_C 1)
private theorem ph_split : ph.Splits := Splits.X.mul (Splits.X_sub_C 1)
private theorem ph_sep : ph.Separable := by
  change (X * (X-C 1) : (ZMod 5)[X]).Separable
  have hc : IsCoprime (X : (ZMod 5)[X]) (X - C 1) := by
    refine ⟨1,-1,?_⟩
    rw [one_mul, neg_one_mul, neg_sub, add_comm, sub_add_cancel, map_one]
  exact separable_X.mul separable_X_sub_C hc

/-- Actual split modulus: a mixed pivot splits before a malicious inverse
offer is read; an offered zero for a genuine unit stops instead. -/
example :
    let T := SplitPivotTree.pivot 0 (some (0,1)) .halt .halt
    let d := normalize (EuclideanDomain.gcd ph X)
    splitPivotRun ph (fun _ => 0) T (fun _ => X) = .split X d (ph /ₘ d) ∧
      splitPivotRun ph (fun _ => 0) T (fun _ => 1) = .badInverse := by
  have hx0 : ph.eval 0 = 0 := by simp [ph]
  have hx1 : ph.eval 1 = 0 := by simp [ph]
  have h0 : normalize (EuclideanDomain.gcd ph X) ≠ ph := by
    intro he
    have hh := (split_test_endpoints ph X ph_monic ph_split ph_sep).1.mp he 1 hx1
    simp at hh
  have h1 : normalize (EuclideanDomain.gcd ph X) ≠ 1 := by
    intro he
    have hh := (split_test_endpoints ph X ph_monic ph_split ph_sep).2.1.mp he 0 hx0
    simp at hh
  have hunit : normalize (EuclideanDomain.gcd ph (1 : (ZMod 5)[X])) = 1 :=
    (split_test_endpoints ph 1 ph_monic ph_split ph_sep).2.1.mpr fun _ _ => by simp
  have hno : (1 : (ZMod 5)[X]) ≠ ph := by
    intro he
    rw [← he, eval_one] at hx0
    exact one_ne_zero hx0
  have hinv : ((1 : (ZMod 5)[X]) * 0 - 1) %ₘ ph ≠ 0 := by
    intro he
    have hh := splitPivotResidue_eval ph (1 * 0 - 1) 0 hx0
    rw [he] at hh
    simp at hh
  constructor
  · simp only [splitPivotRun,h0,h1,ite_false]
  · simp only [splitPivotRun,hunit,hno,ite_false,ite_true,hinv]

end Control

end PrimeFieldFactorization
