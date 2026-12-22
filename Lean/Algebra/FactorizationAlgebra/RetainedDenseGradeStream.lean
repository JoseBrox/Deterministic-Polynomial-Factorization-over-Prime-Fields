module

public import FactorizationAlgebra.RetainedDenseComplementaryPacket

/-! A single walk through the effective ideal prefixes. At stage k
the genuine bank for J_(k+1) is snapshot at complementary grade n-k.
Later stages reuse this same bank rather than replaying J_1,…,J_k. -/

@[expose] public section

namespace PrimeFieldFactorization.RiemannRoch.DenseGradeStream
open DenseComplementaryPacket

variable {K : Type} [Field K] [DecidableEq K] {n s v u : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q

abbrev Grade (K : Type) (q : ℕ) := Vector (DenseMarkedBranchColumn K q) q
abbrev Captured (K : Type) (q : ℕ) := Vector (Option (Grade K q)) q

/-- Last completed bank and spare credit are the original runner's
values. The separate counter counts product stages, not pivot moves. -/
inductive Capture (K : Type) (q w : ℕ)
  | done (bank : DensePivotRun.State K q w) (credit : Option ℕ)
      (table : Captured K q) (stages : ℕ)
  | halted (failure : DenseOrbitPrefix.Failure q)

def atGrade (k : ℕ) (hk : k ≤ n) : J := ⟨n-k,by omega⟩

theorem grade_atGrade (k : ℕ) (hk : k ≤ n) : grade (atGrade k hk) = k := by
  change n-(n-k) = k
  omega

theorem grade_injective : Function.Injective (grade (n := n)) := by
  intro b c H
  apply Fin.ext
  have hb := b.isLt
  have hc := c.isLt
  change n-b.val = n-c.val at H
  omega

/-- One runtime call to the original slot runner per successor.
Earlier grade vectors are stored as the run reaches their banks. -/
def capture (hn : 1 < Q) (f : Fin s → K) (ζ : K) (den : Fin v → K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ) :
    (k : ℕ) → k ≤ n → Capture K Q (DenseOrbitPrefix.width u s maxShift k)
  | 0, hk =>
    let t := DenseOrbitPrefix.seed a
    let b := atGrade 0 hk
    .done t none ((Vector.replicate Q none).set b (some (Vector.ofFn (packet hn f ζ den t b)))) 0
  | k+1, hk =>
    match capture hn f ζ den a w maxShift k (by omega) with
    | .halted h => .halted h
    | .done t _ table stages =>
      match DenseOrbitSlot.run f ζ a t w maxShift with
      | .done t' spare =>
        let b := atGrade (k+1) hk
        .done t' (some spare) (table.set b (some (Vector.ofFn (packet hn f ζ den t' b)))) (stages+1)
      | .guard _ p => .halted (.guard (k+2) p)
      | .fuel _ => .halted (.fuel (k+2))

private theorem packets_of_prefix (hn : 1 < Q) (f : Fin s → K) (ζ : K) (den : Fin v → K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ)
    (b : J) (k : ℕ) (hk : grade b = k)
    (t : DensePivotRun.State K Q (DenseOrbitPrefix.width u s maxShift k)) (credit : Option ℕ)
    (h : DenseOrbitSlot.runPrefix f ζ a w maxShift k = .done t credit) :
    gradePackets hn f ζ den a w maxShift b = some (Vector.ofFn (packet hn f ζ den t b)) := by
  subst k
  unfold gradePackets
  rw [h]

private theorem no_packets_of_prefix (hn : 1 < Q) (f : Fin s → K) (ζ : K) (den : Fin v → K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ)
    (b : J) (k : ℕ) (hk : grade b = k) (err : DenseOrbitPrefix.Failure Q)
    (h : DenseOrbitSlot.runPrefix f ζ a w maxShift k = .halted err) :
    gradePackets hn f ζ den a w maxShift b = none := by
  subst k
  unfold gradePackets
  rw [h]

/-- Erasure recovers every literal state, spare-credit value, stage
index, and original guard or fuel error. Captured grades are exactly
those whose prefixes have been completed, pointwise. -/
theorem capture_exact (hn : 1 < Q) (f : Fin s → K) (ζ : K) (den : Fin v → K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift k : ℕ) (hk : k ≤ n) :
    match capture hn f ζ den a w maxShift k hk with
    | .done t credit table stages =>
      DenseOrbitSlot.runPrefix f ζ a w maxShift k = .done t credit ∧ stages = k ∧
        ∀ b : J, table[b.val] =
          if grade b ≤ k then gradePackets hn f ζ den a w maxShift b else none
    | .halted h => DenseOrbitSlot.runPrefix f ζ a w maxShift k = .halted h := by
  induction k with
  | zero =>
    simp only [capture,DenseOrbitSlot.runPrefix,true_and]
    intro b
    have H := grade_atGrade 0 hk
    by_cases h : grade b ≤ 0
    · have he : b = atGrade 0 hk := grade_injective (by omega)
      subst b
      rw [Vector.getElem_set_self,ite_eq_left (le_of_eq H)]
      exact (packets_of_prefix hn f ζ den a w maxShift _ 0 H _ none rfl).symm
    · have he : (atGrade 0 hk).val ≠ b.val := by
        intro he
        have hh : atGrade 0 hk = b := Fin.ext he
        rw [← hh,H] at h
        exact h (Nat.le_refl _)
      rw [Vector.getElem_set_ne _ _ he,Vector.getElem_replicate,ite_eq_right h]
  | succ k ih =>
    have hprev : k ≤ n := by omega
    specialize ih hprev
    cases hc : capture hn f ζ den a w maxShift k hprev with
    | halted err =>
      simp only [hc] at ih
      rw [capture,hc,DenseOrbitSlot.runPrefix,ih]
    | done t credit table stages =>
      simp only [hc] at ih
      obtain ⟨hp,hs,ht⟩ := ih
      rw [capture,hc]
      dsimp only
      cases hr : DenseOrbitSlot.run f ζ a t w maxShift with
      | guard bad p =>
        simp only [hr,DenseOrbitSlot.runPrefix,hp]
      | fuel bad =>
        simp only [hr,DenseOrbitSlot.runPrefix,hp]
      | done next spare =>
        have hnext : DenseOrbitSlot.runPrefix f ζ a w maxShift (k+1) =
            .done next (some spare) := by simp only [DenseOrbitSlot.runPrefix,hp,hr]
        refine ⟨hnext,congrArg (·+1) hs,?_⟩
        intro b
        have H := grade_atGrade (k+1) hk
        by_cases h : grade b = k+1
        · have hb : b = atGrade (k+1) hk := grade_injective (h.trans H.symm)
          subst b
          rw [Vector.getElem_set_self,ite_eq_left (le_of_eq H)]
          exact (packets_of_prefix hn f ζ den a w maxShift _ (k+1) H next (some spare) hnext).symm
        · have he : (atGrade (k+1) hk).val ≠ b.val := by
            intro he
            have hh : atGrade (k+1) hk = b := Fin.ext he
            exact h (hh ▸ H)
          rw [Vector.getElem_set_ne _ _ he,ht]
          have he' : (grade b ≤ k) = (grade b ≤ k+1) := propext ⟨by omega,by omega⟩
          simp only [he']

def buildCounted (hn : 1 < Q) (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ) :
    Option ((J → J → DenseMarkedBranchColumn K Q) × ℕ) :=
  match capture hn f ζ (commonDen f g Q) a w maxShift n (Nat.le_refl n) with
  | .halted _ => none
  | .done _ _ table stages => (collect (fun b => table[b.val])).map (·,stages)

theorem buildCounted_exact (hn : 1 < Q) (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ) :
    buildCounted hn f g ζ a w maxShift = (DenseComplementaryPacket.build hn f g ζ a w maxShift).map (·,n) := by
  let den := commonDen f g Q
  have h := capture_exact hn f ζ den a w maxShift n (Nat.le_refl n)
  unfold buildCounted DenseComplementaryPacket.build
  change (match capture hn f ζ den a w maxShift n (Nat.le_refl n) with
    | .halted _ => none
    | .done _ _ table stages => (collect (fun b => table[b.val])).map (·,stages)) =
    (collect (gradePackets hn f ζ den a w maxShift)).map (·,n)
  cases hc : capture hn f ζ den a w maxShift n (Nat.le_refl n) with
  | halted err =>
    simp only [hc] at h ⊢
    have h0 : grade (0 : J) = n := by simp [grade]
    have hno := no_packets_of_prefix hn f ζ den a w maxShift 0 n h0 err h
    unfold collect
    dsimp only
    have H : ¬ ∀ b : J, ((Vector.ofFn (gradePackets hn f ζ den a w maxShift))[b]).isSome := by
      intro H
      simpa [hno] using H (0 : J)
    rw [dite_eq_right H]
    rfl
  | done t credit table stages =>
    simp only [hc] at h ⊢
    rw [h.2.1]
    have he : (fun b : J => table[b.val]) = gradePackets hn f ζ den a w maxShift := by
      funext b
      rw [h.2.2 b,ite_eq_left (show grade b ≤ n from Nat.sub_le ..)]
    rw [he]

/-- The counted result belongs to this very Hasse table. The count
does not run the prefix controller a second time. -/
def buildTableCounted {T : Type} (hn : 1 < Q) (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ)
    (tp : T → K) (wt : T → ℤ) :
    Option ((T → J × J → J → Option K) × ℕ) :=
  (buildCounted hn f g ζ a w maxShift).map
    (fun p => (denseRootFreeBranchResidues f tp wt ζ p.1,p.2))

theorem buildTableCounted_exact {T : Type} (hn : 1 < Q) (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ)
    (tp : T → K) (wt : T → ℤ) :
    buildTableCounted hn f g ζ a w maxShift tp wt =
      (DenseComplementaryPacket.buildTable hn f g ζ a w maxShift tp wt).map (·,n) := by
  rw [buildTableCounted,buildCounted_exact,DenseComplementaryPacket.buildTable]
  cases DenseComplementaryPacket.build hn f g ζ a w maxShift <;> rfl

/-- Exactly the same Hasse consumer and original marks, fed with the
one-pass captured table. There is no independent pole extraction. -/
def buildTable {T : Type} (hn : 1 < Q) (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ)
    (tp : T → K) (wt : T → ℤ) :
    Option (T → J × J → J → Option K) :=
  (buildTableCounted hn f g ζ a w maxShift tp wt).map Prod.fst

theorem buildTable_exact {T : Type} (hn : 1 < Q) (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (a : J → DensePivotCancel.Rows K Q u) (w : J → ℕ) (maxShift : ℕ)
    (tp : T → K) (wt : T → ℤ) :
    buildTable hn f g ζ a w maxShift tp wt = DenseComplementaryPacket.buildTable hn f g ζ a w maxShift tp wt := by
  rw [buildTable,buildTableCounted_exact]
  cases DenseComplementaryPacket.buildTable hn f g ζ a w maxShift tp wt <;> rfl

end PrimeFieldFactorization.RiemannRoch.DenseGradeStream
