module

public import FactorizationAlgebra.RetainedDenseOrbitRefreshDen

/-! A selected marked edge can stop at its original ordered finished bank.
A later field receives literal mapped words, not the old pre-padding bank
or an independently proposed basis. Root admission is a separate step. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoff

variable {K K' : Type} [Field K] [DecidableEq K] [Field K'] [DecidableEq K'] {n s u w : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

def mapWord (e : K →+* K') (a : Fin w → K) : Fin w → K' := fun i => e (a i)

def mapState (e : K →+* K') (a : DensePivotRun.State K Q u) : DensePivotRun.State K' Q u :=
  ⟨a.loaded,a.carry.map (·.map e),a.bank.map (·.map (·.map e))⟩

omit [DecidableEq K] [DecidableEq K'] in
/-- All bank indices, widths and the load counter are unchanged. -/
theorem rows_map (e : K →+* K') (a : DensePivotRun.State K Q u) (i j : J) :
    DenseRefreshPivot.rows (mapState e a) i j = mapWord e (DenseRefreshPivot.rows a i j) := by
  funext k
  simp [mapState,mapWord,DenseRefreshPivot.rows,DensePivotRun.unpack]

omit [DecidableEq K] [DecidableEq K'] in
theorem carry_map (e : K →+* K') (a : DensePivotRun.State K Q u) (i : J) :
    DensePivotRun.unpack (mapState e a).carry i = mapWord e (DensePivotRun.unpack a.carry i) := by
  funext j
  simp [mapState,mapWord,DensePivotRun.unpack]

omit [DecidableEq K] in
theorem mapState_id (a : DensePivotRun.State K Q u) : mapState (RingHom.id K) a = a := by
  cases a with
  | mk loaded carry bank =>
    have h₀ : (carry.map fun row => row.map (RingHom.id K)) = carry := by
      apply Vector.ext
      intro i hi
      apply Vector.ext
      intro j hj
      simp
    have h₁ : (bank.map fun b => b.map (·.map (RingHom.id K))) = bank := by
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_map]
      apply Vector.ext
      intro j hj
      rw [Vector.getElem_map]
      apply Vector.ext
      intro k hk
      simp
    simp only [mapState,h₀,h₁]

omit [DecidableEq K] [DecidableEq K'] in
theorem word_polynomial (e : K →+* K') (a : Fin w → K) :
    φ (mapWord e a) = (φ a).map e := by
  ext j
  rw [coeff_map,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases hj : j < w <;> simp [denseCertificateRead,mapWord,hj]

omit [DecidableEq K] [DecidableEq K'] in
theorem bankColumn_map (e : K →+* K') (a : DensePivotRun.State K Q u) (i j : J) :
    DensePivotIdeal.bankColumn (mapState e a) i j = (DensePivotIdeal.bankColumn a i j).map e := by
  rw [← DenseRefreshPivot.rows_read,← DenseRefreshPivot.rows_read]
  change φ (DenseRefreshPivot.rows (mapState e a) i j) = (φ (DenseRefreshPivot.rows a i j)).map e
  rw [rows_map,word_polynomial]

/-- Embedding the same polynomial coefficients preserves the shifted
pivot, including its nonzero slot and the tie-breaking index. -/
theorem pivot_map (e : K →+* K') (a : DensePivotRun.State K Q u) (shift : J → ℕ) (i : J)
    (h : ShiftPivot shift (DensePivotIdeal.bankColumn a i) i) :
    ShiftPivot shift (DensePivotIdeal.bankColumn (mapState e a) i) i := by
  have H (j : J) :
      shiftedRowKey shift (DensePivotIdeal.bankColumn (mapState e a) i) j =
        shiftedRowKey shift (DensePivotIdeal.bankColumn a i) j := by
    unfold shiftedRowKey
    simp only [bankColumn_map,natDegree_map_eq_of_injective e.injective,
      show (DensePivotIdeal.bankColumn a i j).map e = 0 ↔ DensePivotIdeal.bankColumn a i j = 0 from
        ⟨fun h₀ => (Polynomial.map_injective e e.injective) (by simpa only [Polynomial.map_zero] using h₀),
          fun h₀ => by rw [h₀,Polynomial.map_zero]⟩]
  refine ⟨?_,?_⟩
  · rw [bankColumn_map]
    intro h₀
    exact h.1 ((Polynomial.map_injective e e.injective) (by simpa only [Polynomial.map_zero] using h₀))
  · unfold shiftedColumnKey
    rw [funext H]
    exact h.2

omit [DecidableEq K] [DecidableEq K'] in
theorem hasse_map (e : K →+* K') (a : Fin w → K) (t : K) (r : ℕ) :
    denseMarkedHasse (mapWord e a) (e t) r = e (denseMarkedHasse a t r) := by
  simp [denseMarkedHasse,mapWord,map_sum,map_mul,map_pow]

/-- Acceptance and refusal of the Hasse read are preserved by an
injective field map, for a scalar word already transported. -/
theorem read_map (e : K →+* K') (f : Fin s → K) (g : Fin w → K) (t : K) (r : ℕ) :
    readRoundedHasseTarget (mapWord e f) (mapWord e g) (e t) r =
      (readRoundedHasseTarget f g t r).map (mapWord e) := by
  unfold readRoundedHasseTarget
  simp only [hasse_map,map_eq_zero]
  split
  · rfl
  · apply congrArg some
    funext j
    simp [mapWord,denseMaskFreeze]

structure Finished (K : Type) (q w s : ℕ) where
  cover : DenseMaskRow K s
  zeta : K
  d : ℕ
  selected : K
  inf : ℤ
  r : ℕ
  seed : DensePivotRun.State K q w
  spare : ℕ

abbrev finishWidth (u s d n : ℕ) :=
  DenseRefreshFinal.width (DenseRefreshMarked.width u s) (fun i : Fin (n+1) => i.val*d)

/-- This is also the stopping boundary at the cap: no next grade
traversal, scalar-root query, or norm solve has happened. -/
def finish (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (t : K) (pre : DensePivotRun.State K Q u) :
    Option (Finished K Q (finishWidth u s d n) s) :=
  (DenseRefreshFinal.finish f t pre (fun i : J => i.val*d)).map fun (seed,spare,inf) =>
    ⟨f,ζ,d,t,inf,DenseOrbitTarget.markedPower pre,seed,spare⟩

theorem finish_of_return (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (t : K)
    (pre : DensePivotRun.State K Q u) (seed spare inf)
    (h : DenseRefreshFinal.finish f t pre (fun i : J => i.val*d) = some (seed,spare,inf)) :
    finish f ζ d t pre = some ⟨f,ζ,d,t,inf,DenseOrbitTarget.markedPower pre,seed,spare⟩ := by
  simp [finish,h]

/-- Next field prescribed by e. The original pre-bank is not an
argument, so neither the marked reduction nor its padding is replayed.
All grades and the normalized word come from a single next-field build. -/
def advance (e : K →+* K') (hn : 1 < Q) (issued : Finished K Q u s) :
    Option (DenseOrbitAllGrades.Output K' Q u (DenseOrbitRestart.orbitWidth u s issued.d n) ×
      ℕ × DenseMaskRow K' (DenseOrbitRestart.orbitWidth u s issued.d n)) :=
  let f := mapWord e issued.cover
  (DenseOrbitAllGrades.build hn f (e issued.zeta) issued.d (e issued.selected)
    issued.inf (mapState e issued.seed)).bind fun out =>
      (readRoundedHasseTarget f out.ready.g out.ready.selected issued.r).map fun target =>
        (out,issued.r,target)

/-- For the identity embedding the separated interfaces erase to the
original restart, for both success and refusal. -/
theorem advance_id (hn : 1 < Q) (f : DenseMaskRow K s) (ζ : K) (d : ℕ) (t : K)
    (pre : DensePivotRun.State K Q u) :
    ((DenseRefreshFinal.finish f t pre (fun i : J => i.val*d)).bind fun (seed,spare,inf) =>
      advance (RingHom.id K) hn (⟨f,ζ,d,t,inf,DenseOrbitTarget.markedPower pre,seed,spare⟩ :
        Finished K Q (finishWidth u s d n) s)) = DenseOrbitAllGrades.restartTarget hn f ζ d t pre := by
  unfold DenseOrbitAllGrades.restartTarget DenseOrbitAllGrades.restart
  cases H : DenseRefreshFinal.finish f t pre (fun i : J => i.val*d) with
  | none => rfl
  | some p =>
    obtain ⟨seed,spare,inf⟩ := p
    have hf : mapWord (RingHom.id K) f = f := rfl
    simp only [advance,Option.bind_some,hf,RingHom.id_apply,mapState_id,DenseOrbitTarget.read]
    let start := DenseOrbitAllGrades.build hn f ζ d t inf seed
    let r := DenseOrbitTarget.markedPower pre
    change start.bind (fun o => (readRoundedHasseTarget f o.ready.g o.ready.selected r).map
      (fun target => (o,r,target))) =
      start.bind (fun o => ((readRoundedHasseTarget f o.ready.g o.ready.selected r).map
        (fun target => (r,target))).bind (fun x => some (o,x.1,x.2)))
    apply congrArg (Option.bind start)
    funext o
    cases readRoundedHasseTarget f o.ready.g o.ready.selected r <;> rfl

noncomputable section

variable {F : K'[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K') (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K') (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K') ≠ 0)
local notation "A" => K'[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "divisor" => coverPrincipalFinsupp D
local notation "dec" => DenseRefreshMod.read D hs hq
local instance finishedFieldDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K') L

set_option maxHeartbeats 1600000 in
/-- Finish the actual certified pre-bank, retaining the exact
degree-zero marked ideal, geometric padding, and every infinity
sheet. This producer needs no succeeding orbit or root result. -/
theorem finish_of_adapted (hn : 1 < Q) (f : DenseMaskRow K' s) (hf : φ f = F)
    (t : F.roots.toFinset) (U E : V) (old : Lˣ) (hE : ∀ i : J, E (.inr i) = 0)
    (had : U-divisor old = principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D)) E)
    (pre : DensePivotRun.State K' Q u)
    (hSpan : Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows pre i)) =
      (effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (U-divisor old)))).restrictScalars A)
    (hCol : let I := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (U-divisor old)))
      Module.Finite K' (B ⧸ I) ∧ Module.finrank K' (B ⧸ I) = DenseRefreshPivot.degreeSum pre) :
    let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
    let Z := postNormOrbitMaximum D (U-divisor old)
    let W := postNormLift D hq (splitInfinity_primitive D) hs t.val ht U old
    ∃ p, finish f D.zeta d t.val pre = some p ∧ p.cover = f ∧ p.zeta = D.zeta ∧ p.d = d ∧
      p.selected = t.val ∧ p.r = DenseOrbitTarget.markedPower pre ∧
      p.r = (nextNormRoundingMultiplicity Z).toNat ∧ p.r < Q ∧
      (∀ j : J, W (.inr j) = p.inf) ∧ splitCoverDivisorDegree W = 0 ∧
      (∀ i : P, 0 ≤ W (.inl i)) ∧
      (∀ i : J, ShiftPivot (fun j : J => j.val*d) (DensePivotIdeal.bankColumn p.seed i) i) ∧
      Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows p.seed i)) =
        (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars A := by
  dsimp only
  let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
  let Z := postNormOrbitMaximum D (U-divisor old)
  let W := postNormLift D hq (splitInfinity_primitive D) hs t.val ht U old
  let I := effectiveAffineIdeal (roundedOrbitExponents Z)
  have hCycle : postNormPrefix D (U-divisor old) Q = 0 := by
    rw [had,postNormPrefix_lambda,postNormDeck_period,sub_self]
  have hFinite (i : J) : (U-divisor old) (.inr i) = 0 := by
    rw [had]
    change E (.inr i) - coverPrincipalFinsuppDeck D E (.inr i) = 0
    rw [coverPrincipalFinsuppDeck_apply]
    change E (.inr i) - E (.inr _) = 0
    rw [hE,hE,sub_self]
  have hZ := postNormOrbitMaximum_finite D _ hFinite
  obtain ⟨_,hDeg,hEff,hInf⟩ := postNormLift_exact D hq (splitInfinity_primitive D) hs t.val ht U old hCycle hFinite
  have hDi : (DenseRefreshPivot.degreeSum pre : ℤ) = splitCoverDivisorDegree Z := by
    let : Module.Finite K' (B ⧸ I) := hCol.1
    have H := effectiveAffineIdeal_colength_eq_degree (K := K') Z (postNormOrbitMaximum_nonnegative D _) hZ
    change (Module.finrank K' (B ⧸ I) : ℤ) = _ at H
    rwa [hCol.2] at H
  let inf := DenseRefreshFinal.infinityCoeff pre
  have hi (i : J) : W (.inr i) = inf := by
    rw [hInf i]
    change _ = -postNormLiftPole (DenseRefreshPivot.degreeSum pre : ℤ) Q
    rw [hDi]
  have hpad := DenseRefreshColength.padding_from_colength Z (postNormOrbitMaximum_nonnegative D _)
    hZ pre hCol.1 hCol.2
  obtain ⟨pkt,hPkt,hPow,hCols⟩ := DenseRefreshMarked.build_exact f t.val pre
  have hr : pkt.power.val = DenseN4Refresh.padding Z := hPow.trans hpad
  let I' := effectiveAffineIdeal (roundedOrbitExponents W)
  have hPktSpan : Submodule.span A (Set.range fun j => dec (pkt.columns j)) = I'.restrictScalars A := by
    simp_rw [hCols]
    rw [DenseRefreshMarked.products_span D hs hq hn f hf t.val ht pkt.power I _ hSpan,hr]
    exact congrArg (fun E : Ideal B => E.restrictScalars A) (DenseN4Refresh.nextIdeal_exact D hs hq t U old).symm
  obtain ⟨bank,cr,hRun,_,_,hp,hNew,_,_⟩ := DenseRefreshFinal.ordered_exact D hs hq pkt
    (fun i : J => i.val*d) I' (effectiveAffineIdeal_ne_bot _) hPktSpan
  have hFinish : DenseRefreshFinal.finish f t.val pre (fun i : J => i.val*d) = some (bank,cr,inf) := by
    simp [DenseRefreshFinal.finish,hPkt,hRun,inf]
  exact ⟨_,finish_of_return f D.zeta d t.val pre bank cr inf hFinish,rfl,rfl,rfl,rfl,rfl,
    hpad,DenseRefreshMarked.padding_lt _,hi,hDeg,hEff,hp,hNew⟩

set_option maxHeartbeats 1600000 in
/-- Next-field correctness requires actual geometry transport: the
embedded seed spans the reached effective ideal, its divisor is
degree zero with the retained infinity coefficient, and the mapped
source orbit word generates its whole orbit. No second basis or
numerical output of the next runner is a premise. -/
theorem advance_exact (e : K →+* K') (hn : 1 < Q) (p : Finished K Q u s)
    (hd : p.d = d) (hF : (φ p.cover).map e = F) (hζ : e p.zeta = D.zeta) (hsp : F.Splits)
    (hpiv : ∀ i : J, ShiftPivot (fun j : J => j.val*p.d) (DensePivotIdeal.bankColumn p.seed i) i)
    (W : V) (hAff : ∀ p : P, 0 ≤ W (.inl p)) (hDeg : splitCoverDivisorDegree W = 0)
    (hInf : ∀ i : J, W (.inr i) = p.inf)
    (hSpan : Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows (mapState e p.seed) i)) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars A)
    (j : K[X]) (hj : j.eval p.selected ≠ 0)
    (hp : ((j*(X-C p.selected)^p.r).map e) ≠ 0)
    (hOrbit : postNormPrefix D W Q = divisor (Units.mk0
      (coverPolynomial F Q ((j*(X-C p.selected)^p.r).map e)) (basePolynomial_map_ne_zero hp))) :
    ∃ out target, advance e hn p = some (out,p.r,target) ∧ out.ready.seed = mapState e p.seed ∧
      out.ready.selected = e p.selected ∧ out.ready.inf = p.inf ∧ out.stages = n ∧
      DenseReducedGrades.Semantics D hs W out.rows ∧
      (∀ a b, φ (out.rows a b).1.den = C (((Q : ℕ) : K'))*(F*φ out.ready.g)) ∧
      φ out.ready.g = normalize ((j*(X-C p.selected)^p.r).map e) ∧
      φ target = (C ((φ p.cover).derivative.eval p.selected ^ p.r / j.eval p.selected) *
        j * (X-C p.selected)^p.r).map e := by
  subst d
  let f := mapWord e p.cover
  let t := e p.selected
  let a := mapState e p.seed
  let J₀ := j.map e
  let P₀ := (j*(X-C p.selected)^p.r).map e
  have ht : φ f = F := (word_polynomial e p.cover).trans hF
  have H (i : J) : ShiftPivot (fun j : J => j.val*p.d) (DensePivotIdeal.bankColumn a i) i := by
    exact pivot_map e p.seed _ i (hpiv i)
  obtain ⟨out,hB,hSteps,_,hSel,hInf',hSeed,_,hRows,hg,hDiv⟩ :=
    DenseOrbitAllGrades.build_exact D hs hq hn f ht hsp t p.inf W hAff hDeg hInf a hSpan H
  have gNorm : φ out.ready.g = normalize P₀ := DenseOrbitTarget.normalize_eq_of_orbit D hs hq _
    (roundedOrbitPrefix_finite_nonnegative D W hAff Q) _ P₀ hg hp hDiv hOrbit
  have hP₀ : P₀ = J₀*(X-C t)^p.r := by simp [P₀,J₀,t,Polynomial.map_mul]
  let k := P₀.leadingCoeff⁻¹
  have hk : k ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hp)
  have he : J₀.eval t = e (j.eval p.selected) := by simp [J₀,t,Polynomial.eval_map]
  have hJ : J₀.eval t ≠ 0 := he ▸ fun h => hj (e.injective (h.trans e.map_zero.symm))
  have hg₀ : φ out.ready.g = C k*J₀*(X-C t)^p.r := by
    rw [gNorm,normalize_apply,Polynomial.coe_normUnit_of_ne_zero hp]
    change P₀*C k = _
    rw [hP₀]
    ring
  obtain ⟨_,_,target,hRead,hTarget⟩ :=
    readRoundedHasseTarget_exact f out.ready.g F ht t k J₀ p.r hg₀ hk hJ
  have hRun : advance e hn p = some (out,p.r,target) := by
    dsimp only [f,t,a] at hB hSel hRead
    unfold advance
    dsimp only
    rw [hζ,hB,Option.bind_some,hSel,hRead]
    rfl
  refine ⟨out,target,hRun,hSeed,hSel,hInf',hSteps,hRows,?_,gNorm,?_⟩
  · intro i b
    rw [DenseOrbitAllGrades.build_den hn f D.zeta p.d t p.inf a out hB i b,ht]
  · have hDer : F.derivative.eval t = e ((φ p.cover).derivative.eval p.selected) := by
      rw [← hF,Polynomial.derivative_map]
      simp [t,Polynomial.eval_map]
    rw [hTarget,hDer,he]
    simp [J₀,t,Polynomial.map_mul,map_div₀]

end
end PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoff
