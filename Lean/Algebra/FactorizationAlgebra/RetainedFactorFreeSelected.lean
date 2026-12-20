module

public import FactorizationAlgebra.RetainedFactorFreeJoint
public import FactorizationAlgebra.BranchS2DivisorMasks

/-! Repeated factor-free S2 search on the original affine lattices. The
winning numerator is retained once; its actual dense correction is built
without another section solve or any reconstruction of finite primes. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix WithZero IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d v : ℕ}

/-- The input at a legal level: the original finite-effective lattice,
the two actual correction packets, and the signed infinity requirements. -/
structure RetainedFactorFreeLevel (K : Type) (q : ℕ) where
  affine : RetainedDownstairsInput K q
  req : Fin q → ℤ

section Runtime
variable [DecidableEq K]

abbrev FactorFreeSelected (f : Fin v → K) (A : ℕ → RetainedFactorFreeLevel K q) :=
  Σ t : ℕ, Fin q × Fin ((A t).affine.crossNumeratorWidth f (A t).req) → K

/-- The literal native factor-free solver is the only predicate called
by the last-success controller. Its original vector is returned. -/
def runFactorFreeRetained (d : ℕ) (ζ : K) (f : Fin v → K) (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) :
    Option (FactorFreeSelected f A) :=
  runBinaryRetainedTest (fun t => solveRetainedFactorFree d ζ (A t).affine f (A t).req) N

/-- The selected correction is the dense fraction `(a*s)/(b*n)` for the
literal retained numerator `n`, its original computed denominator `s`,
and the previously generated cross-ratio `C/B=a/b`. -/
def factorFreeSelectedCorrection (f : Fin v → K) (A : ℕ → RetainedFactorFreeLevel K q)
    (x : FactorFreeSelected f A) : AffineSupportFractionPacket K q :=
  let a := (A x.1).affine
  let wN := a.infinityCorrection.numWidth + (a.reductionCorrection.denWidth+v) + ((a.carrier f).width+v)
  let wD := a.infinityCorrection.denWidth + (a.reductionCorrection.numWidth+v) +
    (a.crossNumeratorWidth f (A x.1).req+v)
  ⟨wN,wD,denseAffinePacketMul f (a.crossNumerator f) (retainedCrossScalarPacket q (a.carrier f)),
    denseAffinePacketMul f (a.crossDenominator f) (fun i k => x.2 (i,k))⟩

/-- Executable selected correction stage. No sparse polynomial operation
or divisor factorizations occur in this definition. -/
def runFactorFreeRetainedCorrection (d : ℕ) (ζ : K) (f : Fin v → K) (A : ℕ → RetainedFactorFreeLevel K q)
    (N : ℕ) : Option (ℕ × AffineSupportFractionPacket K q) :=
  (runFactorFreeRetained d ζ f A N).map (fun x => (x.1,factorFreeSelectedCorrection f A x))

end Runtime

noncomputable section

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

local notation "A₀" => K[X]
local notation "R" => CoverAffineIntegral F q
local notation "L" => CoverFunctionField F q
local notation "P" => HeightOneSpectrum R
local notation "V" => SplitCoverDivisor F q
local notation "j₀" => algebraMap R L
local instance : IsDedekindDomain R := integralClosure.isDedekindDomain A₀ (RatFunc K) L
local instance : IsFractionRing R L := integralClosure.isFractionRing_of_finite_extension (RatFunc K) L

/-- Function-field interpretation of represented corrections, used only
in the proof. Legal inputs certify nonzero; the unused zero fallback
merely makes this interpretation total at out-of-range levels. -/
def factorFreePacketUnit (a : AffineSupportFractionPacket K q) : Lˣ := by
  classical
  exact if h : correctionRowValue F q a.rows ≠ 0 then Units.mk0 _ h else 1

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem factorFreePacketUnit_value (a : AffineSupportFractionPacket K q)
    (h : correctionRowValue F q a.rows ≠ 0) :
    (factorFreePacketUnit (F := F) a : L) = correctionRowValue F q a.rows := by
  classical
  rw [factorFreePacketUnit,dite_eq_left h]
  rfl

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "aval" => affinePresentationValue (F := F) D.zeta hz hq hF
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))

/-- Original-lattice authentication. No corrected ideal, saturation scalar,
prime list, fibre tags, or independent correction functions are supplied. -/
structure RetainedFactorFreeLevel.Authentic (a : RetainedFactorFreeLevel K q) (Div Tgt : V) : Prop where
  eBasis : ∃ e : P →₀ ℕ, ∃ b : Module.Basis (Fin q) A₀ ↥(affineIdealModule (effectiveAffineIdeal e)),
    denseCertificateMatrix a.affine.finiteBasis = affineIdealMatrix D.zeta hz hq hF b ∧
      ∀ p : P, Div (.inl p) = (e p : ℤ)
  nonzeroC : correctionRowValue F q a.affine.infinityCorrection.rows ≠ 0
  nonzeroB : correctionRowValue F q a.affine.reductionCorrection.rows ≠ 0
  infinity : a.req = preparedPrincipalInfinity Tgt

variable [DecidableEq K]

/-- Exact last success on the genuine original targets, with the same
function field representative of the returned numerator at that level. -/
theorem runFactorFreeRetained_exact (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (Div : ℕ → V) (Wlast : V)
    (hW : ∀ p : P, Wlast (.inl p) = 0) (hdegW : splitCoverDivisorDegree Wlast = 0)
    (reduce : ℕ → Lˣ)
    (hDiv : ∀ t, t+1 < N → Div t = lam (Div (t+1)) + coverPrincipalFinsupp D (reduce t))
    (auth : ∀ t < N, RetainedFactorFreeLevel.Authentic D hz hq hF (A t) (Div t)
      (preparedS2Target D (retainedPrincipalTarget D N Div Wlast)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.infinityCorrection)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.reductionCorrection) t)) :
    let Cval := fun i => factorFreePacketUnit (F := F) (A i).affine.infinityCorrection
    let Bval := fun i => factorFreePacketUnit (F := F) (A i).affine.reductionCorrection
    let Z := retainedPrincipalTarget D N Div Wlast
    let Tgt := preparedS2Target D Z Cval Bval
    let out := runFactorFreeRetained d D.zeta f A N
    (out = none ↔ ∀ t < N, ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) ∧
    (∀ x, out = some x → x.1 < N ∧
      (∃ h : Lˣ, (h : L) =
        j₀ (aval (denseAffineRawPolynomial (fun i k => x.2 (i,k)))) /
          algebraMap A₀ L ((A x.1).affine.carrier f).poly ∧ coverPrincipalFinsupp D h = Tgt x.1) ∧
      ∀ t, x.1 < t → t < N → ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) := by
  dsimp only
  let Cval := fun i => factorFreePacketUnit (F := F) (A i).affine.infinityCorrection
  let Bval := fun i => factorFreePacketUnit (F := F) (A i).affine.reductionCorrection
  let Z := retainedPrincipalTarget D N Div Wlast
  let Tgt := preparedS2Target D Z Cval Bval
  let test := fun t => solveRetainedFactorFree d D.zeta (A t).affine f (A t).req
  have HT (t : ℕ) (ht : t < N) :
      (test t = none ↔ ¬ ∃ h : Lˣ, coverPrincipalFinsupp D h = Tgt t) ∧
      (∀ x, test t = some x → ∃ h : Lˣ, (h : L) =
        j₀ (aval (denseAffineRawPolynomial (fun i k => x (i,k)))) /
          algebraMap A₀ L ((A t).affine.carrier f).poly ∧ coverPrincipalFinsupp D h = Tgt t) := by
    have a₀ := auth t ht
    obtain ⟨e,b,hM,he⟩ := a₀.eBasis
    have hC := factorFreePacketUnit_value (F := F) (A t).affine.infinityCorrection a₀.nonzeroC
    have hB := factorFreePacketUnit_value (F := F) (A t).affine.reductionCorrection a₀.nonzeroB
    have E := solveRetainedFactorFree_exact D hz hq hF (A t).affine f hf e b hM N t Div Wlast
      hW he Cval Bval hC hB (preparedS2Target_degree_zero D Z Cval Bval t
        (retainedPrincipalTarget_degree_zero D N Div Wlast hdegW t))
    have heq : (A t).req = preparedPrincipalInfinity (Tgt t) := a₀.infinity
    unfold test
    rw [heq]
    exact E
  have HP (t : ℕ) (ht : t < N) : test t = none ↔ ¬ ∃ h : Lˣ, coverPrincipalFinsupp D h = Z t :=
    (HT t ht).1.trans (not_congr (preparedS2Target_principal_iff D Z Cval Bval t))
  have up : ∀ a b, a ≤ b → b < N → test a = none → test b = none := by
    intro a b hab hb ha
    induction b generalizing a with
    | zero =>
      have e : a=0 := by omega
      subst a
      exact ha
    | succ b ih =>
      by_cases e : a=b+1
      · subst a
        exact ha
      · have hb₀ : b < N := by omega
        have hnone := ih a (by omega) hb₀ ha
        apply (HP (b+1) hb).mpr
        rintro ⟨g,hg⟩
        apply (HP b hb₀).mp hnone
        exact ⟨(g / coverPrincipalDeckUnits D g) * (reduce b / coverPrincipalDeckUnits D (reduce b)),
          retainedPrincipal_predecessor (coverPrincipalFinsuppHom D) (coverPrincipalDeckUnits D)
            (coverPrincipalFinsuppDeck D).toAddMonoidHom (coverPrincipalFinsupp_deck D) Div
            (principalInfinityChain (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast)
            b (reduce b) g (hDiv b hb)
            (principalInfinityChain_step (coverPrincipalFinsuppDeck D).toAddMonoidHom N Wlast b hb) hg⟩
  have E := runBinaryRetainedTest_exact test N up
  refine ⟨E.1.trans (forall_congr' fun t => forall_congr' fun ht => HP t ht),?_⟩
  intro x hx
  obtain ⟨ht,hs,hm⟩ := E.2 x hx
  exact ⟨ht,(HT x.1 ht).2 x.2 hs,fun t ht₁ ht₂ => (HP t ht₂).mp (hm t ht₁ ht₂)⟩

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem retainedDense_on_chart (a : K[X][X]) :
    branchCoverMk F q a = j₀ (aval a) :=
  (affineChartEquiv_value D.zeta hz hq hF (AdjoinRoot.mk (equation F q) a)).symm

set_option maxHeartbeats 450000 in
omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The selected packet represents the exact correction of the exact winning
section. Neither row needs a second solve or a proof-selected field value. -/
theorem factorFreeSelectedCorrection_value (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : ℕ → RetainedFactorFreeLevel K q) (x : FactorFreeSelected f A)
    (g : Lˣ) (hg : (g : L) = j₀ (aval (denseAffineRawPolynomial (fun i k => x.2 (i,k)))) /
        algebraMap A₀ L ((A x.1).affine.carrier f).poly)
    (hC : correctionRowValue F q (A x.1).affine.infinityCorrection.rows ≠ 0)
    (hB : correctionRowValue F q (A x.1).affine.reductionCorrection.rows ≠ 0) :
    correctionRowValue F q (factorFreeSelectedCorrection f A x).rows =
      (PrincipalCircuit.principalCorrection (G := Lˣ)
        (factorFreePacketUnit (F := F) (A x.1).affine.infinityCorrection)
        (factorFreePacketUnit (F := F) (A x.1).affine.reductionCorrection) g : L) := by
  let a := (A x.1).affine
  let s := (a.carrier f).poly
  let pA := aval (denseAffineRawPolynomial (a.crossNumerator f))
  let pB := aval (denseAffineRawPolynomial (a.crossDenominator f))
  let n₀ := aval (denseAffineRawPolynomial (fun i k => x.2 (i,k)))
  let Cval := factorFreePacketUnit (F := F) a.infinityCorrection
  let Bval := factorFreePacketUnit (F := F) a.reductionCorrection
  have HR : (Cval : L)/(Bval : L) = j₀ pA/j₀ pB := a.crossRatio D hz hq hF f hf _ _
    (factorFreePacketUnit_value _ hC) (factorFreePacketUnit_value _ hB)
  have HN : branchCoverMk F q (factorFreeSelectedCorrection f A x).rows.num = j₀ pA * algebraMap A₀ L s := by
    change branchCoverMk F q (denseAffineRawPolynomial (denseAffinePacketMul (w := (factorFreeSelectedCorrection f A x).numWidth) f
      (a.crossNumerator f) (retainedCrossScalarPacket q (a.carrier f)))) = _
    have E := denseAffinePacketMul_value D.zeta hz hq hF f hf
      (w := (factorFreeSelectedCorrection f A x).numWidth) le_rfl (a.crossNumerator f)
      (retainedCrossScalarPacket q (a.carrier f))
    have HS := retainedCrossScalarPacket_value D hz hq hF (a.carrier f)
    dsimp only at HS
    rw [retainedDense_on_chart D hz hq hF,E,HS,map_mul,← IsScalarTower.algebraMap_apply]
  have HD : branchCoverMk F q (factorFreeSelectedCorrection f A x).rows.den = j₀ pB * j₀ n₀ := by
    change branchCoverMk F q (denseAffineRawPolynomial (denseAffinePacketMul (w := (factorFreeSelectedCorrection f A x).denWidth) f
      (a.crossDenominator f) (fun i k => x.2 (i,k)))) = _
    have E := denseAffinePacketMul_value D.zeta hz hq hF f hf
      (w := (factorFreeSelectedCorrection f A x).denWidth) le_rfl (a.crossDenominator f) (fun i k => x.2 (i,k))
    rw [retainedDense_on_chart D hz hq hF,E,map_mul]
  rw [correctionRowValue,HN,HD]
  calc
    _ = (j₀ pA/j₀ pB)/(j₀ n₀/algebraMap A₀ L s) := by
      simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv]
      ring
    _ = _ := by
      change (j₀ pA/j₀ pB)/(j₀ n₀/algebraMap A₀ L s) = (↑(PrincipalCircuit.principalCorrection Cval Bval g) : L)
      rw [← HR,← hg]
      simp only [PrincipalCircuit.principalCorrection,Units.val_mul,Units.val_inv_eq_inv_val,div_eq_mul_inv,_root_.mul_inv_rev]
      ring

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] [DecidableEq K] in
/-- A canonical dense packet has outer degree below the cover degree. -/
theorem denseAffineRawPolynomial_natDegree_lt (a : Fin q → Fin v → K) (hq : 0 < q) :
    (denseAffineRawPolynomial a).natDegree < q := by
  apply Nat.lt_of_le_of_lt (m := q-1)
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    unfold denseAffineRawPolynomial
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    have hne : i.val ≠ k := by have := i.isLt; omega
    rw [C_mul_X_pow_eq_monomial]
    simp [coeff_monomial,hne]
  · omega

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] in
private theorem retainedFactorFree_W_finite_zero (N t : ℕ) (Wlast : V)
    (hW : ∀ p : P, Wlast (.inl p) = 0) (p : P) :
    principalInfinityChain (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) N Wlast t (.inl p) = 0 := by
  have H := retainedInfinityChain_downstairs D N t Wlast hW
  by_contra ht
  have Hu := isUnit_of_dvd_one (H p ht)
  let : p.asIdeal.IsPrime := p.isPrime
  exact (inferInstance : (p.asIdeal.under A₀).IsPrime).ne_top'
    ((affinePrimeBasePolynomial_span p).symm.trans (Ideal.span_singleton_eq_top.mpr Hu))

omit [DecidableEq K] in
private theorem retainedFactorFree_coeff_original (N t : ℕ) (Div : ℕ → V) (Wlast : V)
    (hW : ∀ p : P, Wlast (.inl p) = 0) (h : Lˣ) (hh : coverPrincipalFinsupp D h =
      retainedPrincipalTarget D N Div Wlast t) (p : P) :
    coverAffinePrincipalCoeff F q (h : L) p = Div t (.inl p) -
      Div t (.inl (coverGaloisPlacePullback (A := A₀) (coverKummerGenerator F q D.zeta D.zeta_pow_eq_one) p)) := by
  change coverPrincipalFinsupp D h (.inl p) = _
  rw [hh,retainedPrincipalTarget]
  change Div t (.inl p) - coverPrincipalFinsuppDeck D (Div t) (.inl p) -
    principalInfinityChain (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) N Wlast t (.inl p) = _
  rw [retainedFactorFree_W_finite_zero D N t Wlast hW p,sub_zero,coverPrincipalFinsuppDeck_apply]
  rfl

include hz in
omit [DecidableEq K] in
/-- The returned correction has constant norm from the literal original
finite divisor, without a separate norm-transfer hypothesis. -/
theorem retainedFactorFree_original_norm (N t : ℕ) (Div : ℕ → V) (Wlast : V)
    (hW : ∀ p : P, Wlast (.inl p) = 0) (h : Lˣ) (hh : coverPrincipalFinsupp D h =
      retainedPrincipalTarget D N Div Wlast t) :
    ∃ c : K, c ≠ 0 ∧ Algebra.norm (RatFunc K) (h : L) = coverConstant c := by
  obtain ⟨c,hc,hn,_⟩ := cover_principal_norm_and_hilbert90 F q D.zeta hz h h.ne_zero
    (fun p => Div t (.inl p)) (fun _ => 0) (fun p => by
      rw [sub_zero,← retainedFactorFree_coeff_original D N t Div Wlast hW h hh p]
      exact (coverAffinePrincipalCoeff_value F q h h.ne_zero p).symm) (fun _ => rfl)
  exact ⟨c,hc,hn⟩

/-- The real repeated dense run returns the correction for the maximal
legal original target. Both returned rows are nonzero and q-reduced; the
same returned fraction has the original signed divisor and constant norm.
There is no callback for prime/fibre data or for a different solver. -/
theorem runFactorFreeRetainedCorrection_exact (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : ℕ → RetainedFactorFreeLevel K q) (N : ℕ) (Div : ℕ → V) (Wlast : V)
    (hW : ∀ p : P, Wlast (.inl p) = 0) (hdegW : splitCoverDivisorDegree Wlast = 0)
    (reduce : ℕ → Lˣ)
    (hDiv : ∀ t, t+1 < N → Div t = lam (Div (t+1)) + coverPrincipalFinsupp D (reduce t))
    (auth : ∀ t < N, RetainedFactorFreeLevel.Authentic D hz hq hF (A t) (Div t)
      (preparedS2Target D (retainedPrincipalTarget D N Div Wlast)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.infinityCorrection)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.reductionCorrection) t)) :
    let Z := retainedPrincipalTarget D N Div Wlast
    let out := runFactorFreeRetainedCorrection d D.zeta f A N
    (out = none ↔ ∀ t < N, ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) ∧
    (∀ k packet, out = some (k,packet) → k < N ∧
      (∃ x, runFactorFreeRetained d D.zeta f A N = some x ∧ x.1 = k ∧
        packet = factorFreeSelectedCorrection f A x) ∧
      packet.rows.num.natDegree < q ∧ packet.rows.den.natDegree < q ∧
      branchCoverMk F q packet.rows.num ≠ 0 ∧ branchCoverMk F q packet.rows.den ≠ 0 ∧
      (∃ h : Lˣ, correctionRowValue F q packet.rows = (h : L) ∧ coverPrincipalFinsupp D h = Z k ∧
        ∃ c : K, c ≠ 0 ∧ Algebra.norm (RatFunc K) (h : L) = coverConstant c) ∧
      ∀ t, k < t → t < N → ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) := by
  dsimp only
  let run := runFactorFreeRetained d D.zeta f A N
  have H := runFactorFreeRetained_exact D hz hq hF f hf A N Div Wlast hW hdegW reduce hDiv auth
  dsimp only at H
  refine ⟨?_,?_⟩
  · change (run.map _) = none ↔ _
    cases hn : run with
    | none => exact (iff_of_true rfl ((H.1).mp hn))
    | some x =>
      simp only [Option.map_some,Option.some_ne_none,false_iff]
      intro Hbad
      have E : run = none := H.1.mpr Hbad
      rw [hn] at E
      contradiction
  · intro k packet hout
    change run.map (fun x => (x.1,factorFreeSelectedCorrection f A x)) = some (k,packet) at hout
    cases hx : run with
    | none => simp [hx] at hout
    | some x =>
      rw [hx,Option.map_some,Option.some.injEq] at hout
      cases hout
      obtain ⟨ht,⟨g,hg,hgd⟩,hmax⟩ := H.2 x hx
      have a₀ := auth x.1 ht
      let h := PrincipalCircuit.principalCorrection
          (factorFreePacketUnit (F := F) (A x.1).affine.infinityCorrection)
          (factorFreePacketUnit (F := F) (A x.1).affine.reductionCorrection) g
      have hval : correctionRowValue F q (factorFreeSelectedCorrection f A x).rows = (h : L) :=
        factorFreeSelectedCorrection_value D hz hq hF f hf A x g hg a₀.nonzeroC a₀.nonzeroB
      have hn : branchCoverMk F q (factorFreeSelectedCorrection f A x).rows.num ≠ 0 := by
        intro H0
        exact h.ne_zero (by rw [← hval,correctionRowValue,H0,zero_div])
      have hd : branchCoverMk F q (factorFreeSelectedCorrection f A x).rows.den ≠ 0 := by
        intro H0
        exact h.ne_zero (by rw [← hval,correctionRowValue,H0,div_zero])
      have hdiv : coverPrincipalFinsupp D h = retainedPrincipalTarget D N Div Wlast x.1 := by
        let m := coverPrincipalFinsuppHom D
        change Multiplicative.toAdd (m (PrincipalCircuit.principalCorrection _ _ g)) = _
        rw [PrincipalCircuit.principalCorrection,m.map_mul,m.map_inv,m.map_mul]
        change coverPrincipalFinsupp D (factorFreePacketUnit (F := F) (A x.1).affine.infinityCorrection) +
          -(coverPrincipalFinsupp D (factorFreePacketUnit (F := F) (A x.1).affine.reductionCorrection) +
            coverPrincipalFinsupp D g) = _
        rw [hgd,preparedS2Target]
        abel
      exact ⟨ht,⟨x,hx,rfl,rfl⟩,denseAffineRawPolynomial_natDegree_lt _ (NeZero.pos q),
        denseAffineRawPolynomial_natDegree_lt _ (NeZero.pos q),hn,hd,
        ⟨h,hval,hdiv,retainedFactorFree_original_norm D hz N x.1 Div Wlast hW h hdiv⟩,hmax⟩

end
end PrimeFieldFactorization.RiemannRoch
