module
public import FactorizationAlgebra.RootedPrimaryCallback
@[expose] public section

namespace PrimeFieldFactorization.NativePrimaryTournament
open Polynomial BalancedRootRecursion
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime]

/-- Trace the FIRST native variable, retaining the second as the output polynomial.
The defining sum uses represented coefficients and power traces, not roots. -/
noncomputable def traceFirst (E : Bi p) (h : (F p)[X]) : (F p)[X] :=
  ∑ j ∈ E.support, monomial j
    (∑ i ∈ (E.coeff j).support, (E.coeff j).coeff i * powerTrace h i)

theorem traceFirst_eval {h : (F p)[X]} (H : SplitDomain h) (hh : 0 < h.natDegree)
    (E : Bi p) (x : F p) :
    (traceFirst E h).eval x = ∑ y ∈ h.roots.toFinset, atPair E y x := by
  simp only [traceFirst, eval_finsetSum, eval_monomial, powerTrace_spec H hh, atPair_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  rw [eval_eq_sum, sum_def, Finset.sum_mul]

theorem splitRootPartition {f g h : (F p)[X]} (P : ProperSplit f g h)
    (D : SplitDomain f) :
    f.roots.toFinset = g.roots.toFinset ∪ h.roots.toFinset ∧
      Disjoint g.roots.toFinset h.roots.toFinset := by
  classical
  constructor
  · ext x
    simp only [Multiset.mem_toFinset, mem_roots D.monic.ne_zero, Finset.mem_union,
      mem_roots P.leftMonic.ne_zero, mem_roots P.rightMonic.ne_zero]
    rw [← P.factorization]
    simp only [IsRoot.def, eval_mul, mul_eq_zero]
  · rw [Finset.disjoint_left]
    intro x xg xh
    have hg := (mem_roots P.leftMonic.ne_zero).mp (Multiset.mem_toFinset.mp xg)
    have hh := (mem_roots P.rightMonic.ne_zero).mp (Multiset.mem_toFinset.mp xh)
    have eg : g.eval x = 0 := hg
    have eh : h.eval x = 0 := hh
    obtain ⟨u,v,he⟩ := D.separable
    have hz := congrArg (Polynomial.eval x) he
    rw [← P.factorization, derivative_mul] at hz
    simp only [eval_add, eval_mul, eg, eh, mul_zero, zero_mul, add_zero, eval_one] at hz
    exact zero_ne_one hz

/-- Smaller right child H gets its diagonal trace. The larger left child G
uses the retained parent and the oriented H×G trace, not another G×G trace.
The returned polynomials are both in their child normal forms. -/
noncomputable def updateDegreesFrom (old g h : (F p)[X]) (diag crossed : Bi p) :
    (F p)[X] × (F p)[X] :=
  (((old %ₘ g) - C (h.natDegree : F p) + traceFirst crossed h) %ₘ g,
    (traceDegree diag h) %ₘ h)

/-- Proof-only authenticity of the two rectangles the manuscript requests.
The order of coordinates in the crossed rectangle is H then G. -/
structure UpdateRects (D : Bi p) (g h : (F p)[X]) (diag crossed : Bi p) : Prop where
  diagonal : ∀ x y, h.IsRoot x → h.IsRoot y → atPair diag x y = atPair (edgeTensor D) x y
  crossedHG : ∀ y x, h.IsRoot y → g.IsRoot x →
    atPair crossed y x = atPair (edgeTensor D) y x

theorem updateDegreesFrom_exact {S : PrimaryData p} {root f g h : (F p)[X]} {D : Bi p}
    (A : AuthenticDigit S root D) (df : f ∣ root) (Ff : SplitDomain f)
    (P : ProperSplit f g h) (old : (F p)[X])
    (hold : old %ₘ f = (degreePolynomial D f) %ₘ f)
    {diag crossed : Bi p} (R : UpdateRects D g h diag crossed) :
    updateDegreesFrom old g h diag crossed = ((degreePolynomial D g) %ₘ g, (degreePolynomial D h) %ₘ h) := by
  classical
  have dg : g ∣ f := ⟨h, P.factorization.symm⟩
  have dh : h ∣ f := ⟨g, by rw [mul_comm, P.factorization]⟩
  have G := Ff.of_dvd P.leftMonic dg
  have H := Ff.of_dvd P.rightMonic dh
  have hf : 0 < f.natDegree := by
    rw [← P.factorization, P.leftMonic.natDegree_mul P.rightMonic]
    exact Nat.add_pos_left P.leftPositive _
  have roots := splitRootPartition P Ff
  apply Prod.ext
  · change ((old %ₘ g - C (h.natDegree : F p) + traceFirst crossed h) %ₘ g) =
      (degreePolynomial D g) %ₘ g
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ g.roots.toFinset
    · intro x hx
      have gx : g.IsRoot x := (mem_roots G.monic.ne_zero).mp (Multiset.mem_toFinset.mp hx)
      have fx := root_of_divisor dg gx
      have oldEval : old.eval x = (degreePolynomial D f).eval x := by
        have E := congrArg (Polynomial.eval x) hold
        rwa [eval_remainder_at_root _ fx, eval_remainder_at_root _ fx] at E
      rw [eval_remainder_at_root _ gx, eval_add, eval_sub, eval_remainder_at_root _ gx,
        oldEval, eval_C, traceFirst_eval H P.rightPositive]
      have er : ((degreePolynomial D g) %ₘ g).eval x =
          ∑ y ∈ g.roots.toFinset, atPair (edgeTensor D) x y := by
        rw [eval_remainder_at_root _ gx, degreePolynomial, traceDegree_eval G P.leftPositive]
      have crossEq : (∑ y ∈ h.roots.toFinset, atPair crossed y x) =
          ∑ y ∈ h.roots.toFinset, atPair (edgeTensor D) y x := by
        apply Finset.sum_congr rfl
        intro y hy
        exact R.crossedHG y x ((mem_roots H.monic.ne_zero).mp (Multiset.mem_toFinset.mp hy)) gx
      rw [er,crossEq]
      simp only [degreePolynomial, traceDegree_eval Ff hf]
      rw [roots.1, Finset.sum_union roots.2]
      have hpairs : (∑ y ∈ h.roots.toFinset, atPair (edgeTensor D) x y) +
          (∑ y ∈ h.roots.toFinset, atPair (edgeTensor D) y x) = (h.natDegree : F p) := by
        rw [← Finset.sum_add_distrib]
        have sumone : (∑ y ∈ h.roots.toFinset,
            (atPair (edgeTensor D) x y + atPair (edgeTensor D) y x)) =
              ∑ _y ∈ h.roots.toFinset, (1 : F p) := by
          apply Finset.sum_congr rfl
          intro y hy
          have hr : h.IsRoot y := (mem_roots H.monic.ne_zero).mp (Multiset.mem_toFinset.mp hy)
          have hxy : x ≠ y := by
            intro eq
            exact (Finset.disjoint_left.mp roots.2) hx (eq ▸ hy)
          exact (primary_edge_opposite A (root_of_divisor df fx)
            (root_of_divisor (dh.trans df) hr) hxy).2
        rw [sumone, Finset.sum_const, nsmul_eq_mul, mul_one, H.root_card]
      linear_combination hpairs
    · rw [G.root_card, max_lt_iff]
      constructor <;> apply natDegree_modByMonic_lt _ G.monic <;>
        intro he <;> have bad := P.leftPositive <;> simp [he] at bad
  · change traceDegree diag h %ₘ h = degreePolynomial D h %ₘ h
    apply eq_of_natDegree_lt_card_of_eval_eq' _ _ h.roots.toFinset
    · intro x hx
      have hr : h.IsRoot x := (mem_roots H.monic.ne_zero).mp (Multiset.mem_toFinset.mp hx)
      rw [eval_remainder_at_root _ hr, eval_remainder_at_root _ hr,
        degreePolynomial, traceDegree_eval H P.rightPositive, traceDegree_eval H P.rightPositive]
      apply Finset.sum_congr rfl
      intro y hy
      exact R.diagonal x y hr ((mem_roots H.monic.ne_zero).mp (Multiset.mem_toFinset.mp hy))
    · rw [H.root_card, max_lt_iff]
      constructor <;> apply natDegree_modByMonic_lt _ H.monic <;>
        intro he <;> have bad := P.rightPositive <;> simp [he] at bad

/-- An explicit reference source for both rectangles from the once-fixed digit.
This is not a cheap rectangle producer: it retains that represented tensor. -/
noncomputable def updateDegrees (D : Bi p) (old g h : (F p)[X]) :
    (F p)[X] × (F p)[X] :=
  updateDegreesFrom old g h (edgeTensor D) (edgeTensor D)

theorem updateDegrees_exact {S : PrimaryData p} {root f g h : (F p)[X]} {D : Bi p}
    (A : AuthenticDigit S root D) (df : f ∣ root) (Ff : SplitDomain f)
    (P : ProperSplit f g h) (old : (F p)[X])
    (hold : old %ₘ f = (degreePolynomial D f) %ₘ f) :
    updateDegrees D old g h = ((degreePolynomial D g) %ₘ g, (degreePolynomial D h) %ₘ h) := by
  exact updateDegreesFrom_exact A df Ff P old hold ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end PrimeFieldFactorization.NativePrimaryTournament
