import FactorizationAlgebra.RetainedFinishedFieldHandoff

open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoff

variable {K K' : Type} [Field K] [DecidableEq K] [Field K'] [DecidableEq K'] {q w : ℕ}

omit [DecidableEq K] [DecidableEq K' ] in
private theorem denseRead_map (e : K →+* K') (a : Fin w → K) (j : ℕ) :
    denseCertificateRead (mapWord e a) j = e (denseCertificateRead a j) := by
  by_cases h : j < w <;> simp [denseCertificateRead,mapWord,h]

theorem degree_mapWord (e : K →+* K') (a : Fin w → K) :
    denseMaskDegree (mapWord e a) = denseMaskDegree a := by
  rw [denseMaskDegree_exact,word_polynomial,natDegree_map_eq_of_injective e.injective,
    denseMaskDegree_exact]

abbrev MappedRows (e : K →+* K') (a : DensePivotCancel.Rows K q w) :
    DensePivotCancel.Rows K' q w := fun i => mapWord e (a i)

/-- The literal truncating cancellation row commutes with the field
map. No nontruncation guard or certified pivot premise is needed. -/
theorem cancel_mapRows (e : K →+* K') (a b : DensePivotCancel.Rows K q w) (i : Fin q) :
    DensePivotCancel.cancel (MappedRows e a) (MappedRows e b) i =
      MappedRows e (DensePivotCancel.cancel a b i) := by
  have lg (x : Fin w → K) : DensePivotCancel.leading (mapWord e x) =
      e (DensePivotCancel.leading x) := by
    rw [DensePivotCancel.leading,degree_mapWord,denseRead_map,DensePivotCancel.leading]
  have hg : DensePivotCancel.gap (MappedRows e a) (MappedRows e b) i =
      DensePivotCancel.gap a b i := by
    simp [DensePivotCancel.gap,MappedRows,degree_mapWord]
  have hr : DensePivotCancel.ratio (MappedRows e a) (MappedRows e b) i =
      e (DensePivotCancel.ratio a b i) := by
    simp [DensePivotCancel.ratio,MappedRows,lg]
  funext l j
  simp only [MappedRows,DensePivotCancel.cancel,denseMaskCancel,denseMaskFreeze_apply,mapWord]
  rw [hg,hr,denseRead_map,map_sub]
  split <;> simp

abbrev MappedLocal (e : K →+* K') (t : DensePivotCancel.State K q w) :
    DensePivotCancel.State K' q w := ⟨t.loaded,fun j => MappedRows e (t.cols j)⟩

theorem collide_mapState (e : K →+* K') (t : DensePivotCancel.State K q w) (i : Fin q) :
    DensePivotCancel.collide (MappedLocal e t) i = MappedLocal e (DensePivotCancel.collide t i) := by
  by_cases h : denseMaskDegree (t.cols (some i) i) ≤ denseMaskDegree (t.cols none i)
  · simp only [DensePivotCancel.collide,MappedLocal,degree_mapWord,h,ite_true]
    congr 1
    funext j
    by_cases hj : j = none
    · simp [hj,cancel_mapRows]
    · simp [Function.update_of_ne hj]
  · simp only [DensePivotCancel.collide,MappedLocal,degree_mapWord,h,ite_false]
    congr 1
    funext j
    by_cases hj : j = none
    · simp [hj,DensePivotCancel.swap,cancel_mapRows]
    · simp [Function.update_of_ne hj,DensePivotCancel.swap]


abbrev MappedPacked (e : K →+* K') (a : DensePivotRun.Words K q w) :
    DensePivotRun.Words K' q w := a.map (fun v => v.map e)

omit [DecidableEq K] [DecidableEq K'] in
private theorem unpack_mapped (e : K →+* K') (a : DensePivotRun.Words K q w) :
    DensePivotRun.unpack (MappedPacked e a) = MappedRows e (DensePivotRun.unpack a) := by
  funext i j
  simp [DensePivotRun.unpack,MappedPacked,MappedRows,mapWord]

variable {n : ℕ}

omit [DecidableEq K] [DecidableEq K'] in
private theorem unpackState_mapped (e : K →+* K') (a : DensePivotRun.State K (n+1) w) :
    DensePivotRun.unpackState (mapState e a) = MappedLocal e (DensePivotRun.unpackState a) := by
  change DensePivotCancel.State.mk a.loaded _ = DensePivotCancel.State.mk a.loaded _
  congr 1
  funext j
  cases j <;> simp [DensePivotRun.unpackState,mapState,unpack_mapped]

omit [DecidableEq K] [DecidableEq K'] in
private theorem packState_mapped (e : K →+* K')
    (a : DensePivotCancel.State K (n+1) w) :
    DensePivotRun.packState (MappedLocal e a) = mapState e (DensePivotRun.packState a) := by
  have hp (rows : DensePivotCancel.Rows K (n+1) w) :
      DensePivotRun.pack (MappedRows e rows) = MappedPacked e (DensePivotRun.pack rows) := by
    apply Vector.ext
    intro i hi
    apply Vector.ext
    intro j hj
    simp [DensePivotRun.pack,MappedPacked,MappedRows,mapWord]
  have hb : (Vector.ofFn fun i : Fin (n+1) =>
      DensePivotRun.pack (MappedRows e (a.cols (some i)))) =
      (Vector.ofFn fun i : Fin (n+1) => DensePivotRun.pack (a.cols (some i))).map (MappedPacked e) := by
    apply Vector.ext
    intro i hi
    simpa only [Vector.getElem_ofFn,Vector.getElem_map] using hp (a.cols (some ⟨i,hi⟩))
  exact congrArg₂ (DensePivotRun.State.mk a.loaded) (hp (a.cols none)) hb

omit [DecidableEq K] [DecidableEq K'] in
private theorem load_mapped (e : K →+* K')
    (a : DensePivotCancel.State K (n+1) w) (r : DensePivotCancel.Rows K (n+1) w) :
    DensePivotCancel.load (MappedLocal e a) (MappedRows e r) =
      MappedLocal e (DensePivotCancel.load a r) := by
  unfold DensePivotCancel.load MappedLocal
  congr 1
  funext j
  by_cases h : j=none <;> simp [h,Function.update_of_ne]

omit [DecidableEq K] [DecidableEq K'] in
private theorem deposit_mapped (e : K →+* K')
    (a : DensePivotCancel.State K (n+1) w) (i : Fin (n+1)) :
    DensePivotCancel.deposit (MappedLocal e a) i = MappedLocal e (DensePivotCancel.deposit a i) := rfl

/-- Follow the actually chosen branch. A successful move on mapped
inputs remains a mapped state, without asserting an old branch or
re-running the old pivot search. -/
theorem step_mapped_preimage (e : K →+* K') (weights : Fin (n+1) → ℕ)
    (xs : List (DensePivotRun.Words K (n+1) w)) (a : DensePivotRun.State K (n+1) w)
    (t : DensePivotRun.State K' (n+1) w)
    (h : DensePivotRun.step weights (xs.map (MappedPacked e)) (mapState e a) = .moved t) :
    ∃ t₀, mapState e t₀ = t := by
  unfold DensePivotRun.step at h
  simp only [unpackState_mapped] at h
  rw [show (mapState e a).loaded = a.loaded from rfl] at h
  split at h
  · rw [List.getElem?_map] at h
    cases hx : xs[a.loaded]? with
    | none => simp [hx] at h
    | some r =>
      simp only [hx,Option.map_some,unpack_mapped,load_mapped,packState_mapped,
        DensePivotRun.Step.moved.injEq] at h
      exact ⟨_,h⟩
  · split at h
    · rw [deposit_mapped,packState_mapped,DensePivotRun.Step.moved.injEq] at h
      exact ⟨_,h⟩
    · split at h
      · rw [collide_mapState,packState_mapped,DensePivotRun.Step.moved.injEq] at h
        exact ⟨_,h⟩
      · contradiction

/-- Successful completion preserves membership in the old coefficient
field when every input column already has an old-field word. -/
theorem runFuel_mapped_preimage (e : K →+* K') (weights : Fin (n+1) → ℕ)
    (xs : List (DensePivotRun.Words K (n+1) w)) (fuel : ℕ)
    (a : DensePivotRun.State K (n+1) w) (t : DensePivotRun.State K' (n+1) w) (spare : ℕ)
    (h : DensePivotRun.runFuel weights (xs.map (MappedPacked e)) fuel (mapState e a) =
      .done t spare) : ∃ t₀, mapState e t₀ = t := by
  induction fuel generalizing a with
  | zero => simp [DensePivotRun.runFuel] at h
  | succ k ih =>
    rw [DensePivotRun.runFuel] at h
    split at h
    · exact ⟨a,(DensePivotRun.Outcome.done.inj h).1⟩
    · contradiction
    · rename_i v hv
      obtain ⟨b,hb⟩ := step_mapped_preimage e weights xs a v hv
      rw [← hb] at h
      exact ih b h

end PrimeFieldFactorization.RiemannRoch.FinishedFieldHandoff
