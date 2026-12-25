import FactorizationAlgebra.RetainedFinishedFieldHandoff

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoff

variable {K K' : Type} [Field K] [DecidableEq K] [Field K'] [DecidableEq K'] {n s w : ℕ}

omit [DecidableEq K] [DecidableEq K'] in
private theorem decoded_mapWord (e : K →+* K') (a : Fin w → K) :
    denseCertificatePolynomial (mapWord e a) = (denseCertificatePolynomial a).map e := by
  ext j
  rw [coeff_map,denseCertificatePolynomial_coeff,denseCertificatePolynomial_coeff]
  by_cases h : j < w
  · simp [denseCertificateRead,h,mapWord]
  · simp [denseCertificateRead,h]

/-- The literal bounded gcd result commutes with the field map. -/
theorem maskGcd_mapWord (e : K →+* K') (a b : Fin w → K) :
    denseMaskGcd (mapWord e a) (mapWord e b) = mapWord e (denseMaskGcd a b) := by
  have H := calc
    denseCertificatePolynomial (denseMaskGcd (mapWord e a) (mapWord e b)) =
        normalize (EuclideanDomain.gcd ((denseCertificatePolynomial a).map e)
          ((denseCertificatePolynomial b).map e)) := by
      rw [denseMaskGcd_exact,decoded_mapWord,decoded_mapWord]
    _ = denseCertificatePolynomial (mapWord e (denseMaskGcd a b)) := by
      rw [decoded_mapWord,denseMaskGcd_exact,Polynomial.gcd_map,Polynomial.map_normalize]
  funext j
  have H := congrArg (fun p : K'[X] => p.coeff j.val) H
  simpa only [denseCertificatePolynomial_coeff,denseCertificateRead,dite_eq_left j.isLt] using H

theorem rowGcdOn_mapWord (e : K →+* K') (a : Fin (n+1) → Fin w → K) (l : List (Fin (n+1))) :
    DenseOrbitRestart.rowGcdOn (fun i => mapWord e (a i)) l =
      mapWord e (DenseOrbitRestart.rowGcdOn a l) := by
  induction l with
  | nil => funext j; simp [DenseOrbitRestart.rowGcdOn,mapWord]
  | cons i l ih =>
    change denseMaskGcd (mapWord e (a i)) (DenseOrbitRestart.rowGcdOn (fun i => mapWord e (a i)) l) =
      mapWord e (denseMaskGcd (a i) (DenseOrbitRestart.rowGcdOn a l))
    rw [ih,maskGcd_mapWord]

/-- This needs only a mapped final pivot bank; it does not rerun
or assume successful orbit-prefix or root-port calls. -/
theorem scalarWord_mapState (e : K →+* K') (t : DensePivotRun.State K (n+1) w) :
    DenseOrbitRestart.scalarWord (mapState e t) = mapWord e (DenseOrbitRestart.scalarWord t) := by
  unfold DenseOrbitRestart.scalarWord
  simp only [rows_map,rowGcdOn_mapWord]

theorem scalarTarget_mapState (e : K →+* K') (f : Fin s → K) (t : K) (r : ℕ)
    (last : DensePivotRun.State K (n+1) w) :
    readRoundedHasseTarget (mapWord e f) (DenseOrbitRestart.scalarWord (mapState e last)) (e t) r =
      (readRoundedHasseTarget f (DenseOrbitRestart.scalarWord last) t r).map (mapWord e) := by
  rw [scalarWord_mapState,read_map]


/-- The actual next-field read has an old-field target whenever its
actual captured final bank is an old-field image. No old solve or new
root query is run. The bank-image hypothesis is deliberately explicit. -/
theorem advanceTarget_of_mapped_capture (e : K →+* K') (hn : 1 < n+1)
    (b : Finished K (n+1) w s)
    (last : DensePivotRun.State K (n+1) (DenseOrbitRestart.orbitWidth w s b.d n))
    (credit : Option ℕ) (table : DenseOrbitAllGrades.Captured K' (n+1)) (stages : ℕ)
    (hcap : DenseOrbitAllGrades.capture hn (mapWord e b.cover) (e b.zeta) b.d (-b.inf)
      (DenseRefreshPivot.rows (mapState e b.seed)) (n*b.d) n (Nat.le_refl n) =
      .done (mapState e last) credit table stages)
    (out : DenseOrbitAllGrades.Output K' (n+1) w (DenseOrbitRestart.orbitWidth w s b.d n) ×
      ℕ × DenseMaskRow K' (DenseOrbitRestart.orbitWidth w s b.d n))
    (h : advance e hn b = some out) :
    ∃ target,
      readRoundedHasseTarget b.cover (DenseOrbitRestart.scalarWord last) b.selected b.r =
        some target ∧ out.2.2 = mapWord e target := by
  let f := mapWord e b.cover
  let seed := mapState e b.seed
  let g := DenseOrbitRestart.scalarWord (mapState e last)
  let filled := table.set (Fin.last n)
    (some (DenseOrbitAllGrades.rawEntries hn f (e b.zeta) b.d (-b.inf) (Fin.last n) seed))
  let m := DenseOrbitAllGrades.mountRows (DenseComplementaryPacket.commonDen f g (n+1)) filled
  unfold advance DenseOrbitAllGrades.build at h
  simp only [hcap] at h
  change (m.map (fun rows => (⟨⟨e b.selected,b.inf,seed,g⟩,rows,stages⟩ :
    DenseOrbitAllGrades.Output K' (n+1) w (DenseOrbitRestart.orbitWidth w s b.d n)))).bind
    (fun o => (readRoundedHasseTarget f o.ready.g o.ready.selected b.r).map
      (fun target => (o,b.r,target))) = some out at h
  cases hM : m with
  | none => simp [hM] at h
  | some rows =>
    simp only [hM,Option.map_some,Option.bind_some] at h
    change (readRoundedHasseTarget f g (e b.selected) b.r).map
      (fun target => (⟨⟨e b.selected,b.inf,seed,g⟩,rows,stages⟩,b.r,target)) = some out at h
    rw [show readRoundedHasseTarget f g (e b.selected) b.r = _ from
      scalarTarget_mapState e b.cover b.selected b.r last] at h
    cases hR : readRoundedHasseTarget b.cover (DenseOrbitRestart.scalarWord last) b.selected b.r with
    | none => simp [hR] at h
    | some target =>
      simp only [hR,Option.map_some,Option.some.injEq] at h
      exact ⟨target,rfl,(congrArg (fun p => p.2.2) h).symm⟩

end PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoff
