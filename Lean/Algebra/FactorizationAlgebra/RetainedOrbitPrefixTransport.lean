import FactorizationAlgebra.RetainedOrbitCancelTransport
import FactorizationAlgebra.RetainedOrbitScalarTransport

open scoped BigOperators
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoff

variable {K K' : Type} [Field K] [Field K']

private theorem read_image (e : K →+* K') {m : ℕ} (a : Fin m → K) (k : ℕ) :
    denseCertificateRead (fun i => e (a i)) k = e (denseCertificateRead a k) := by
  by_cases h : k < m <;> simp [denseCertificateRead,h]

private theorem conv_image (e : K →+* K') {u v : ℕ} (a : Fin u → K) (b : Fin v → K) (k : ℕ) :
    denseAffineConvolution (fun i => e (a i)) (fun i => e (b i)) k = e (denseAffineConvolution a b k) := by
  simp only [denseAffineConvolution,map_sum,map_mul,read_image]

private theorem fold_image (e : K →+* K') {q u v w : ℕ}
    (f : Fin v → K) (b : Fin q → Fin u → K) (r i : Fin q) (k : Fin w) :
    denseAffineFoldColumn (fun j => e (f j)) (fun j l => e (b j l)) r i k =
      e (denseAffineFoldColumn f b r i k) := by
  by_cases h : r.val ≤ i.val
  · simp [denseAffineFoldColumn,h,read_image]
  · simp [denseAffineFoldColumn,h,conv_image]

private theorem packet_image (e : K →+* K') {q u v s w : ℕ}
    (f : Fin s → K) (a : Fin q → Fin u → K) (b : Fin q → Fin v → K) (i : Fin q) (k : Fin w) :
    denseAffinePacketMul (fun j => e (f j)) (fun j l => e (a j l)) (fun j l => e (b j l)) i k =
      e (denseAffinePacketMul f a b i k) := by
  simp only [denseAffinePacketMul,map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hf : denseAffineFoldColumn (w := v+s) (fun l => e (f l)) (fun r l => e (b r l)) j i =
      fun l => e (denseAffineFoldColumn (w := v+s) f b j i l) :=
    funext (fold_image e f b j i)
  rw [hf,conv_image]

variable [DecidableEq K] [DecidableEq K'] {n s u v : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q

omit [DecidableEq K] [DecidableEq K'] in
/-- Each packed product of the actual stage is an old-field word. -/
theorem stageWords_image (e : K →+* K')
    (f : Fin s → K) (ζ : K) (a : J → DensePivotCancel.Rows K Q u)
    (t : DensePivotRun.State K Q v) (ms : ℕ) (i j : J) :
    DenseOrbitStage.words (mapWord e f) (e ζ) (fun r => MappedRows e (a r))
      (mapState e t) ms i j =
      MappedPacked e (DenseOrbitStage.words f ζ a t ms i j) := by
  have hd : DenseOrbitStage.deckRows (e ζ)
      (DensePivotRun.unpack (mapState e t).bank[j]) =
      fun r l => e (DenseOrbitStage.deckRows ζ (DensePivotRun.unpack t.bank[j]) r l) := by
    funext r l
    simp only [DenseOrbitStage.deckRows,map_mul,map_pow]
    exact congrArg (fun x => (e ζ)^r.val*x) (congrFun (rows_map e t j r) l)
  have hr : DenseOrbitStage.raw (mapWord e f) (e ζ) (fun r => MappedRows e (a r))
      (mapState e t) i j =
      fun r l => e (DenseOrbitStage.raw f ζ a t i j r l) := by
    funext r l
    simp only [DenseOrbitStage.raw,hd]
    exact packet_image e f (a i) (DenseOrbitStage.deckRows ζ (DensePivotRun.unpack t.bank[j])) r l
  apply Vector.ext
  intro r hrange
  apply Vector.ext
  intro k krange
  simp only [MappedPacked,DenseOrbitStage.words,DensePivotRun.pack,Vector.getElem_map,
    Vector.getElem_ofFn,DenseOrbitStage.pad,hr,read_image]


omit [DecidableEq K] [DecidableEq K'] in
private theorem mapped_seed (e : K →+* K') (a : J → DensePivotCancel.Rows K Q u) :
    DenseOrbitPrefix.seed (fun j => MappedRows e (a j)) = mapState e (DenseOrbitPrefix.seed a) := by
  apply congrArg₂ (DensePivotRun.State.mk 0)
  · apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp [DenseOrbitPrefix.seed,DensePivotRun.pack]
  · apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    apply Vector.ext
    intro k hk
    simp [DenseOrbitPrefix.seed,DensePivotRun.pack,MappedRows,mapWord]

omit [DecidableEq K] [DecidableEq K'] in
private theorem mapped_start (e : K →+* K') :
    (DensePivotRun.start : DensePivotRun.State K' Q u) =
      mapState e (DensePivotRun.start : DensePivotRun.State K Q u) := by
  have H := mapped_seed e (fun (_ : J) (_ : J) (_ : Fin u) => (0 : K))
  have Z : (fun (_ : J) => MappedRows e (fun (_ : J) (_ : Fin u) => (0 : K))) =
      fun _ _ _ => 0 := by
    funext j i k
    exact map_zero e
  rw [Z] at H
  exact H

/-- All input words of the stage, in their original row-major order,
come from the old field. Only a successful new result is transported. -/
theorem stageRun_mapped_preimage (e : K →+* K')
    (f : Fin s → K) (ζ : K) (a : J → DensePivotCancel.Rows K Q u)
    (t : DensePivotRun.State K Q v) (w : J → ℕ) (ms : ℕ)
    (out : DensePivotRun.State K' Q (u+(v+s)+ms)) (spare : ℕ)
    (h : DenseOrbitStage.run (mapWord e f) (e ζ) (fun i => MappedRows e (a i))
      (mapState e t) w ms = .done out spare) : ∃ t₀, mapState e t₀ = out := by
  have H :
      DensePivotIdeal.productWords (DenseOrbitStage.words (mapWord e f) (e ζ)
        (fun i => MappedRows e (a i)) (mapState e t) ms) =
      (DensePivotIdeal.productWords (DenseOrbitStage.words f ζ a t ms)).map (MappedPacked e) := by
    simp only [DensePivotIdeal.productWords,List.map_flatten,List.map_ofFn,Function.comp_def]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    exact stageWords_image e f ζ a t ms i j
  unfold DenseOrbitStage.run DensePivotRun.run at h
  rw [H,mapped_start e] at h
  exact runFuel_mapped_preimage e w _ _ _ out spare h

/-- The arithmetic prefix needs no new scalar source. This statement
does not identify the preimage with an old execution. -/
theorem orbitPrefix_mapped_preimage (e : K →+* K')
    (f : Fin s → K) (ζ : K) (a : J → DensePivotCancel.Rows K Q u)
    (w : J → ℕ) (ms k : ℕ)
    (t : DensePivotRun.State K' Q (DenseOrbitPrefix.width u s ms k)) (spare : Option ℕ)
    (h : DenseOrbitPrefix.run (mapWord e f) (e ζ) (fun i => MappedRows e (a i)) w ms k =
      .done t spare) : ∃ t₀, mapState e t₀ = t := by
  induction k generalizing spare with
  | zero =>
    rw [DenseOrbitPrefix.run] at h
    exact ⟨DenseOrbitPrefix.seed a,(mapped_seed e a).symm.trans (DenseOrbitPrefix.Result.done.inj h).1⟩
  | succ k ih =>
    rw [DenseOrbitPrefix.run] at h
    split at h
    · contradiction
    · rename_i old credit hOld
      obtain ⟨old₀,hOld₀⟩ := ih old credit hOld
      rw [← hOld₀] at h
      split at h
      · rename_i now c hNow
        obtain ⟨t₀,ht₀⟩ := stageRun_mapped_preimage e f ζ a old₀ w ms now c hNow
        exact ⟨t₀,ht₀.trans (DenseOrbitPrefix.Result.done.inj h).1⟩
      · contradiction
      · contradiction


/-- The actual next-field orbit result has an old-field target, even
at strict growth. This supplies no ground for a later root-port or
solver coefficient to stay in the old field. -/
theorem advanceTarget_from_actual_capture (e : K →+* K') (hn : 1 < Q)
    (b : Finished K Q v s)
    (out : DenseOrbitAllGrades.Output K' Q v (DenseOrbitRestart.orbitWidth v s b.d n) ×
      ℕ × DenseMaskRow K' (DenseOrbitRestart.orbitWidth v s b.d n))
    (h : advance e hn b = some out) :
    ∃ (last : DensePivotRun.State K Q (DenseOrbitRestart.orbitWidth v s b.d n)), ∃ target,
      out.1.ready.g = mapWord e (DenseOrbitRestart.scalarWord last) ∧
      readRoundedHasseTarget b.cover (DenseOrbitRestart.scalarWord last) b.selected b.r =
        some target ∧ out.2.2 = mapWord e target := by
  let f := mapWord e b.cover
  let zs := e b.zeta
  let a := DenseRefreshPivot.rows (mapState e b.seed)
  let a₀ := DenseRefreshPivot.rows b.seed
  cases hcap : DenseOrbitAllGrades.capture hn f zs b.d (-b.inf) a (n*b.d) n (Nat.le_refl n) with
  | halted hfail =>
    have H := h
    unfold advance DenseOrbitAllGrades.build at H
    change DenseOrbitAllGrades.capture hn (mapWord e b.cover) (e b.zeta) b.d (-b.inf)
      (DenseRefreshPivot.rows (mapState e b.seed)) (n*b.d) n (Nat.le_refl n) =
      .halted hfail at hcap
    simp [hcap] at H
  | done last credit table stages =>
    have C := DenseOrbitAllGrades.capture_exact hn f zs b.d (-b.inf) a (n*b.d) n (Nat.le_refl n)
    rw [hcap] at C
    have H := C.1
    rw [DenseOrbitSlot.prefix_exact,DenseOrbitCursor.prefix_exact (Nat.succ_pos n)] at H
    have ha : a = fun i => MappedRows e (a₀ i) := by
      funext i j
      exact rows_map e b.seed i j
    rw [ha] at H
    obtain ⟨last₀,hLast⟩ := orbitPrefix_mapped_preimage e b.cover b.zeta a₀
      (fun i => i.val*b.d) (n*b.d) n last credit H
    rw [← hLast] at hcap
    obtain ⟨target,hRead,hTarget⟩ :=
      advanceTarget_of_mapped_capture e hn b last₀ credit table stages hcap out h
    have hG : out.1.ready.g = mapWord e (DenseOrbitRestart.scalarWord last₀) := by
      unfold advance at h
      obtain ⟨o,hBuild,hOut⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_,_,hOut⟩ := Option.map_eq_some_iff.mp hOut
      unfold DenseOrbitAllGrades.build at hBuild
      dsimp only [f,zs,a] at hcap
      simp only [hcap] at hBuild
      obtain ⟨_,_,hBuild⟩ := Option.map_eq_some_iff.mp hBuild
      rw [← hOut,← hBuild]
      exact scalarWord_mapState e last₀
    exact ⟨last₀,target,hG,hRead,hTarget⟩


/-- The selected-root cofactor of the actual returned word is also an
old-field image, even when the field map is not surjective. A witness
is obtained by monic division of the transported word. -/
theorem advanceCofactor_from_actual_capture (e : K →+* K') (hn : 1 < Q)
    (b : Finished K Q v s)
    (out : DenseOrbitAllGrades.Output K' Q v (DenseOrbitRestart.orbitWidth v s b.d n) ×
      ℕ × DenseMaskRow K' (DenseOrbitRestart.orbitWidth v s b.d n))
    (h : advance e hn b = some out) (J' : K'[X])
    (hfac : denseCertificatePolynomial out.1.ready.g = J' * (X-C (e b.selected))^b.r) :
    ∃ j : K[X], j.map e = J' := by
  obtain ⟨last,_,hg,_,_⟩ := advanceTarget_from_actual_capture e hn b out h
  let M := (X-C b.selected)^b.r
  have hm : M.Monic := (monic_X_sub_C b.selected).pow b.r
  have hit : (M.map e).Monic := hm.map e
  have hP : (denseCertificatePolynomial (DenseOrbitRestart.scalarWord last)).map e = J' * M.map e := by
    rw [← word_polynomial,← hg,hfac]
    simp [M]
  refine ⟨denseCertificatePolynomial (DenseOrbitRestart.scalarWord last) /ₘ M,?_⟩
  rw [map_divByMonic e hm,hP,mul_comm J' (M.map e),mul_divByMonic_cancel_left _ hit]

end PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoff
