module

public import FactorizationAlgebra.RetainedMountedFirstSolve
public import FactorizationAlgebra.RetainedMountedReachedN4

/-! The originally selected first affine unit keeps its own ordered
pre-padding output. The same output determines the marked update,
all grades, and the next norm target, without re-entering the first solve. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.MountedFirstContinue

variable {K : Type} [Field K] [DecidableEq K] {n s u m : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

/-- Only the original first returned pre-bank is consumed by the
marked finish, the single all-grade traversal and the Hasse read. -/
noncomputable def run (F : K[X]) (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K) (t : K) (tp : Fin m → K) :=
  (MountedFirstSolve.runWithPre F port hn f ζ d α t tp (fun i : J => i.val*d)).bind fun first =>
    (DenseOrbitAllGrades.restartTarget hn f ζ d t first.2.2.1).map fun next =>
      Sigma.mk first next

abbrev SecondBody (F : K[X]) {v : ℕ} (out : DenseOrbitAllGrades.Output K Q u v) (d : ℕ) :=
  ℕ × DenseMaskRow K v × DenseReducedN4Leading.Input K Q m s ×
    ((src : DenseN4Wrap.Word (N2KernelIndex Q) (DenseN4Central.capturedWidth out) F ×
        DenseN4Wrap.Fraction K Q) ×
      (k : DenseRefreshKernel.Output K n (DenseN4Central.refreshWidth n s v src.2.den.width)) ×
      DensePivotRun.State K Q (DenseRefreshPivot.width k (fun i : J => i.val*d)) × ℕ)

/-- The later solver takes the original captured tuple. It does not
start another marked pivot, orbit traversal, target read or first solve. -/
noncomputable def receive (F : K[X]) (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K) (tp : Fin m → K)
    {v : ℕ} (out : DenseOrbitAllGrades.Output K Q u v) (r : ℕ) (target : DenseMaskRow K v) :
    Option ((o : DenseOrbitAllGrades.Output K Q u v) × SecondBody (m := m) (s := s) F o d) := do
  let input ← MountedReachedFrame.mountReached port f ζ d α tp out r target
  let next ← MountedReachedN4.receive (F := F) hn f ζ target out (fun i : J => i.val*d) input
  pure (Sigma.mk out (r,target,input,next))

abbrev FirstOutput (F : K[X]) (d : ℕ) :=
  (head : (input : DenseReducedN4Leading.Input K Q m s) ×
    MountedFirstSolve.Selected F input × DenseN4Wrap.Fraction K Q) ×
  (k : DenseRefreshKernel.Output K n (DenseN4Central.refreshWidth n s 2 head.2.2.den.width)) ×
  DensePivotRun.State K Q (DenseRefreshPivot.width k (fun i : J => i.val*d)) × ℕ

abbrev reachedWidth (F : K[X]) (d : ℕ) (first : FirstOutput (n := n) (m := m) (s := s) F d) :=
  DenseRefreshFinal.width (DenseRefreshMarked.width (DenseRefreshPivot.width first.2.1 (fun i : J => i.val*d)) s)
    (fun i : J => i.val*d)

abbrev LaterOutput (F : K[X]) (d : ℕ) (first : FirstOutput (n := n) (m := m) (s := s) F d) :=
  (o : DenseOrbitAllGrades.Output K Q (reachedWidth F d first)
    (DenseOrbitRestart.orbitWidth (reachedWidth F d first) s d n)) × SecondBody (m := m) (s := s) F o d

/-- Optional second solve consuming the same already-issued frame.
Root refusal still exits through the unchanged mount. -/
noncomputable def runBoth (F : K[X]) (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K) (t : K) (tp : Fin m → K) :
    Option ((first : FirstOutput (n := n) (m := m) (s := s) F d) × LaterOutput F d first) :=
  (run F port hn f ζ d α t tp).bind fun reached =>
    let (out,r,target) := reached.2
    (receive F port hn f ζ d α tp out r target).map fun second => Sigma.mk reached.1 second

/-- After the reached tuple is known, the old interface and the direct
receiver agree. The comparison is in the proof, not another runtime call. -/
theorem runBoth_exact_of_returns (F : K[X]) (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (α : J → K) (t : K) (tp : Fin m → K)
    (first out r target input second)
    (hFirst : run F port hn f ζ d α t tp = some ⟨first,out,r,target⟩)
    (hOut : DenseOrbitAllGrades.restartTarget hn f ζ d t first.2.2.1 = some (out,r,target))
    (hSecond : MountedReachedN4.run (F := F) port hn f ζ d α t tp first.2.2.1
      (fun i : J => i.val*d) = some ⟨out,r,target,input,second⟩) :
    runBoth F port hn f ζ d α t tp = some ⟨first,⟨out,r,target,input,second⟩⟩ := by
  have H : receive F port hn f ζ d α tp out r target = some ⟨out,r,target,input,second⟩ := by
    simpa [MountedReachedN4.run,hOut,receive] using hSecond
  simp only [runBoth,hFirst,Option.bind_some]
  change (receive F port hn f ζ d α tp out r target).map _ = _
  rw [H]
  rfl

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "Kb" => RatFunc K
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "read" => DenseN4Wrap.read (F := F)
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "root" => firstMarkReferenceRoot D
local notation "initial" => firstMarkReferenceDividend D hs
local notation "lift" => postNormLift D hq (splitInfinity_primitive D) hs
local instance firstContinueDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A Kb L

set_option maxHeartbeats 1300000 in
/-- The actual first native modulus is monic and belongs to the same
effective ideal. The reported sum is measured on its returned bank,
not taken from a second reduction or a rectangular matrix nullity. -/
theorem first_colength (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F)
    (i : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s)
    (p : DenseN4Wrap.Fraction K Q) (h : Lˣ) (hb : read p.den ≠ 0)
    (he : read p.num = (h : L)*read p.den) (shift : J → ℕ)
    (k : DenseRefreshKernel.Output K n (DenseN4Central.refreshWidth n s 2 p.den.width))
    (pre : DensePivotRun.State K Q (DenseRefreshPivot.width k shift)) (spare : ℕ)
    (hPre : MountedFirstSolve.runPre hn f D.zeta i.val input p shift = some ⟨k,pre,spare⟩)
    (hpiv : ∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn pre j) j)
    (c : Module.Basis J A ↥(affineIdealModule (effectiveAffineIdeal
      (roundedOrbitExponents (postNormOrbitMaximum D (initial i-divisor h))))))
    (hc : ∀ j, (c j).val = dec (DenseRefreshPivot.rows pre j)) :
    let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (initial i-divisor h)))
    Module.Finite K (B ⧸ E) ∧ Module.finrank K (B ⧸ E) = DenseRefreshPivot.degreeSum pre := by
  let g := DenseN4Wrap.firstLinear i.val
  let W := initial i
  let I := effectiveAffineIdeal (roundedOrbitExponents W)
  let p' := DenseN4Central.clear f D.zeta p
  let br := DenseN4Central.scalarRows (n := n) p'.den
  have hk : DenseN4Central.runRefresh hn f g D.zeta p (MountedFirstSolve.refreshRows input) = some k := by
    unfold MountedFirstSolve.runPre at hPre
    dsimp only [g]
    cases H : DenseN4Central.runRefresh hn f (DenseN4Wrap.firstLinear i.val) D.zeta p
        (MountedFirstSolve.refreshRows input) with
    | none => simp [H] at hPre
    | some k' =>
      rw [H,Option.bind_some] at hPre
      cases HS : DenseRefreshPivot.run k' shift <;> simp only [HS,reduceCtorEq] at hPre
      next bank spare =>
        have hK := congrArg Sigma.fst (Option.some.inj hPre)
        exact congrArg some hK
  obtain ⟨_,_,_,_,hbr,hcross,_⟩ := DenseN4Central.clear_exact D hs hq f hf p h hb he
  let o : DenseN4Refresh.Output B L V := ⟨dec p'.num,dec br,h,lift i.val (root i) W h⟩
  obtain ⟨_,_,hRaw⟩ := DenseRefreshKernel.run_parts hn f g D.zeta p'.num br
    (MountedFirstSolve.refreshRows input) k hk
  have hm : k.modulusWord = DenseRefreshMatrix.literalModulus f g D.zeta br :=
    congrArg DenseRefreshKernel.Output.modulusWord hRaw
  have hg : φ g ≠ 0 := by
    rw [DenseN4Wrap.firstLinear_exact]
    exact X_sub_C_ne_zero _
  have hW (p₁ : P) : 0 ≤ W (.inl p₁) := by
    classical
    change 0 ≤ (Finsupp.single (.inl (markedAffineCenter hs i.val (root i))) 1 -
      Finsupp.single (.inr 0) 1 : V) (.inl p₁)
    rw [sub_apply,Finsupp.single_eq_of_ne (by simp : (Sum.inl p₁ : CoverPrincipalPlace F Q) ≠ Sum.inr 0),
      sub_zero,Finsupp.single_apply]
    split <;> decide
  have hgDiv : postNormPrefix D W Q = divisor
      (Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg)) := by
    have H : Units.mk0 (coverPolynomial F Q (φ g)) (basePolynomial_map_ne_zero hg) =
        Units.mk0 (coverPolynomial F Q (X-C i.val)) (basePolynomial_map_ne_zero (X_sub_C_ne_zero i.val)) :=
      Units.ext (congrArg (coverPolynomial F Q) (DenseN4Wrap.firstLinear_exact i.val))
    rw [H]
    exact (firstNorm_dividendOrbit D hs hq i).trans (postNormMark_linear_divisor D hq
      (splitInfinity_primitive D) hs i.val (root i)).symm
  obtain ⟨hH,_⟩ := DenseRefreshMod.modulus_mem D hs hq f hf g hg br hbr W hW I rfl hgDiv
  have hf' : φ f ≠ 0 := hf.symm ▸ D.monic.ne_zero
  have hPoly : φ k.modulusWord = φ (DenseRefreshMatrix.literalModulus f g D.zeta br) :=
    congrArg (fun (w : Fin (DenseN4Central.refreshWidth n s 2 p.den.width) → K) => φ w) hm
  have hM : (φ k.modulusWord).Monic := by
    rw [hPoly,DenseRefreshMatrix.literalModulus_exact f g D.zeta br hf' hH]
    exact monic_normalize (mul_ne_zero hf' hH)
  have hME := DenseRefreshMatrix.returned_contains_modulus D hs hq f hf g hg I W rfl hW hgDiv
    p'.num br o rfl rfl hbr hcross
  rw [← hPoly] at hME
  exact DenseRefreshColength.pivot_colength D hs hq shift _ pre hpiv c hc _ hM hME

set_option maxHeartbeats 1600000 in
/-- Authenticate the particular pre-bank carried by the first
selection. One marked product and one pivot give the seed and sheet
rows for the actual all-grade restart and exact second target. -/
theorem continue_exact (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hsp : F.Splits)
    (t : F.roots.toFinset) (U E : V) (old : Lˣ) (hE : ∀ j : J, E (.inr j) = 0)
    (had : U-divisor old = lam E) (pre : DensePivotRun.State K Q u)
    (hSpan : Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows pre j)) =
      (effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (U-divisor old)))).restrictScalars A)
    (hCol : let I := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (U-divisor old)))
      Module.Finite K (B ⧸ I) ∧ Module.finrank K (B ⧸ I) = DenseRefreshPivot.degreeSum pre) :
    let Z := postNormOrbitMaximum D (U-divisor old)
    let W := lift t.val (root t) U old
    ∃ bank credit inf out r target,
      DenseRefreshFinal.finish f t.val pre (fun i : J => i.val*d) = some (bank,credit,inf) ∧
      (∀ j, ShiftPivot (fun i : J => i.val*d) (DensePivotIdeal.bankColumn bank j) j) ∧
      Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows bank j)) =
        (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars A ∧
      DenseOrbitAllGrades.restartTarget hn f D.zeta d t.val pre = some (out,r,target) ∧
      out.ready.seed = bank ∧ out.ready.selected = t.val ∧ (∀ j : J, W (.inr j) = out.ready.inf) ∧
      (∀ p : P, 0 ≤ W (.inl p)) ∧ DenseReducedGrades.Semantics D hs W out.rows ∧
      out.stages = n ∧ r < Q ∧ r = (nextNormRoundingMultiplicity Z).toNat ∧
      algebraMap A Kb (φ target) = nextNormTargetFromReached D hs hq t.val (root t) W ∧
      ∃ hg : (φ out.ready.g).Monic, postNormPrefix D W Q =
        divisor (Units.mk0 (coverPolynomial F Q (φ out.ready.g)) (basePolynomial_map_ne_zero hg.ne_zero)) := by
  dsimp only
  let W := lift t.val (root t) U old
  let Z := postNormOrbitMaximum D (U-divisor old)
  let I := effectiveAffineIdeal (roundedOrbitExponents Z)
  have hU (j : J) : (U-divisor old) (.inr j) = 0 := by
    rw [had]
    change E (.inr j) - deck E (.inr j) = 0
    rw [coverPrincipalFinsuppDeck_apply]
    change E (.inr j) - E (.inr _) = 0
    rw [hE,hE,sub_self]
  have hZ := postNormOrbitMaximum_finite D _ hU
  have hCycle : postNormPrefix D (U-divisor old) Q = 0 := by
    rw [had,postNormPrefix_lambda,postNormDeck_period,sub_self]
  obtain ⟨_,hDeg,hW,hInf⟩ := postNormLift_exact D hq (splitInfinity_primitive D) hs
    t.val (root t) U old hCycle hU
  let inf := DenseRefreshFinal.infinityCoeff pre
  have hDi : (DenseRefreshPivot.degreeSum pre : ℤ) = splitCoverDivisorDegree Z := by
    let : Module.Finite K (B ⧸ I) := hCol.1
    have H := effectiveAffineIdeal_colength_eq_degree (K := K) Z (postNormOrbitMaximum_nonnegative D _) hZ
    change (Module.finrank K (B ⧸ I) : ℤ) = _ at H
    rwa [hCol.2] at H
  have hi (j : J) : W (.inr j) = inf := by
    rw [hInf j]
    change _ = -postNormLiftPole (DenseRefreshPivot.degreeSum pre : ℤ) Q
    rw [hDi]
  obtain ⟨pkt,hPkt,hPow,hCols⟩ := DenseRefreshMarked.build_exact f t.val pre
  have hr : pkt.power.val = DenseN4Refresh.padding Z := hPow.trans
    (DenseRefreshColength.padding_from_colength Z (postNormOrbitMaximum_nonnegative D _) hZ pre hCol.1 hCol.2)
  let I' := effectiveAffineIdeal (roundedOrbitExponents W)
  have hPktSpan : Submodule.span A (Set.range fun j => dec (pkt.columns j)) = I'.restrictScalars A := by
    simp_rw [hCols]
    rw [DenseRefreshMarked.products_span D hs hq hn f hf t.val (root t) pkt.power I _ hSpan,hr]
    exact congrArg (fun E : Ideal B => E.restrictScalars A) (DenseN4Refresh.nextIdeal_exact D hs hq t U old).symm
  obtain ⟨bank,cr,hRun,_,_,hp,hNew,_,_⟩ := DenseRefreshFinal.ordered_exact D hs hq pkt
    (fun i : J => i.val*d) I' (effectiveAffineIdeal_ne_bot _) hPktSpan
  have hFinish : DenseRefreshFinal.finish f t.val pre (fun i : J => i.val*d) = some (bank,cr,inf) := by
    simp [DenseRefreshFinal.finish,hPkt,hRun,inf]
  obtain ⟨out,hB,hStages,_,hSel,hInf',hSeed,_,hRows,hg,hDiv⟩ :=
    DenseOrbitAllGrades.build_exact D hs hq hn f hf hsp t.val inf W hW hDeg hi bank hNew hp
  obtain ⟨hLt,hR,_,_,_,target,hRead,hTarget⟩ :=
    DenseOrbitTarget.target_of_adapted D hs hq f hf hsp t.val (root t) U old E hE had
      pre out.ready hSel hCol hg hDiv
  have hOut : DenseOrbitAllGrades.restartTarget hn f D.zeta d t.val pre =
      some (out,DenseOrbitTarget.markedPower pre,target) := by
    simp [DenseOrbitAllGrades.restartTarget,DenseOrbitAllGrades.restart,hFinish,hB,hRead]
  exact ⟨bank,cr,inf,out,_,target,hFinish,hp,hNew,hOut,hSeed,hSel,
    fun j => (hi j).trans hInf'.symm,hW,hRows,hStages,hLt,hR,hTarget,hg,hDiv⟩

set_option maxHeartbeats 2600000 in
/-- The first returned unit, its actual pre-bank, and the next all-grade
target belong to one run. The next witness and root acceptance are
not assumed or produced by this theorem. -/
theorem run_exact (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : DenseMaskRow K s) (hf : φ f = F) (hv : 1 < s)
    (t : F.roots.toFinset) (tp : Fin m → K) (hprod : F = ∏ j, (X-C (tp j)))
    (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits) (hd : 1 ≤ d)
    (E₀ : V) (a : Lˣ)
    (hN0 : initial t = divisor a + (E₀-deck E₀))
    (hG : Algebra.norm Kb (a : L) = firstMarkN4Target (F := F) t.val) :
    let U := initial t
    let shift : J → ℕ := fun i => i.val*d
    ∃ old input x p k pre spare, ∃ E : V, ∃ bank credit inf out r target,
      runFirstMarkRootedN4 D hs t.val (root t) port tp hprod hp = some old ∧
      MountedFirstSolve.runWithPre F port hn f D.zeta d D.alpha t.val tp shift =
        some ⟨⟨input,x,p⟩,k,pre,spare⟩ ∧
      run F port hn f D.zeta d D.alpha t.val tp =
        some ⟨⟨⟨input,x,p⟩,k,pre,spare⟩,out,r,target⟩ ∧
      (∀ j : J, E (.inr j) = 0) ∧ U-divisor old.unit = lam E ∧
      DenseRefreshFinal.finish f t.val pre shift = some (bank,credit,inf) ∧
      DenseOrbitAllGrades.restartTarget hn f D.zeta d t.val pre = some (out,r,target) ∧
      let W := lift t.val (root t) U old.unit
      out.ready.seed = bank ∧ out.ready.selected = t.val ∧ (∀ j : J, W (.inr j) = out.ready.inf) ∧
      (∀ q : P, 0 ≤ W (.inl q)) ∧ DenseReducedGrades.Semantics D hs W out.rows ∧
      out.stages = n ∧ r < Q ∧ r = (nextNormRoundingMultiplicity
        (postNormOrbitMaximum D (U-divisor old.unit))).toNat ∧
      algebraMap A Kb (φ target) = nextNormTargetFromReached D hs hq t.val (root t) W ∧
      ∃ hg : (φ out.ready.g).Monic, postNormPrefix D W Q =
        divisor (Units.mk0 (coverPolynomial F Q (φ out.ready.g)) (basePolynomial_map_ne_zero hg.ne_zero)) := by
  dsimp only
  let shift (i : J) := i.val*d
  obtain ⟨old,input,x,p,hOld,hRun,_,hRows,_,_,hb,he,_⟩ :=
    MountedFirstSolve.run_exact D hs hq port hn f hf hv t.val (root t) tp hprod hp ho hsp hd E₀ a hN0 hG
  obtain ⟨k,pre,spare,hPre,_,hpiv,hSpan,c,hc⟩ :=
    MountedFirstSolve.runPre_exact D hs hq hn f hf t hsp hd input hRows p old.unit hb he shift
  have hFirst : MountedFirstSolve.runWithPre F port hn f D.zeta d D.alpha t.val tp shift =
      some ⟨⟨input,x,p⟩,k,pre,spare⟩ := by
    simp [MountedFirstSolve.runWithPre,hRun,hPre]
  have hCol := first_colength D hs hq hn f hf t input p old.unit hb he shift k pre spare hPre hpiv c hc
  obtain ⟨prior,_,E,hPrior,_,_,_,_,hAdapt,_,_,hE⟩ :=
    runFirstMarkRootedN4_exact D hs t.val (root t) port tp hprod hp hd E₀ a hN0 hG ho hq hsp
  have heq : prior = old := Option.some.inj (hPrior.symm.trans hOld)
  subst prior
  have had : initial t-divisor old.unit = lam E := by
    change initial t-divisor old.unit = E-deck E
    rw [hAdapt]
    exact sub_sub_cancel _ _
  obtain ⟨bank,credit,inf,out,r,target,hFinish,_,_,hNext,hSeed,hSel,hInf,hEff,hSem,hStages,hLt,hR,hT,hg,hDiv⟩ :=
    continue_exact D hs hq hn f hf hsp t (initial t) E old.unit hE had pre hSpan hCol
  refine ⟨old,input,x,p,k,pre,spare,E,bank,credit,inf,out,r,target,hOld,hFirst,?_,hE,had,hFinish,hNext,
    hSeed,hSel,hInf,hEff,hSem,hStages,hLt,hR,hT,hg,hDiv⟩
  unfold run
  dsimp only [shift] at hFirst
  rw [hFirst,Option.bind_some]
  change (DenseOrbitAllGrades.restartTarget hn f D.zeta d t.val pre).map _ = _
  rw [hNext]
  rfl

end
end PrimeFieldFactorization.RiemannRoch.MountedFirstContinue
