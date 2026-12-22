module

public import FactorizationAlgebra.RetainedDenseOrbitTarget

/-! Denominator-free capture of the positive grades during the single
whole-orbit run. The terminal bank supplies both grade zero and g.
Only then attach one common denominator; keep the original seed grade. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitAllGrades

open DenseGradeStream (atGrade grade_atGrade grade_injective)
open DenseComplementaryPacket (grade grade_succ commonDen packet packet_value packet_den_nonzero)

variable {K : Type} [Field K] [DecidableEq K] {n s u m v w : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

structure Raw (K : Type) (q : ℕ) where
  nWidth : ℕ
  num : DensePivotCancel.Rows K q nWidth
  rowWidth : ℕ

abbrev RawEntries (K : Type) (q : ℕ) := Vector (Raw K q) q
abbrev Captured (K : Type) (q : ℕ) := Vector (Option (RawEntries K q)) q

def rawEntries (hn : 1 < Q) (f : Fin s → K) (ζ : K)
    (d : ℕ) (pole : ℤ) (b : J) (t : DensePivotRun.State K Q w) : RawEntries K Q :=
  Vector.ofFn fun i => ⟨w+s,
    DensePivotRun.unpack (DensePivotRun.pack
      (DenseComplementaryPacket.numerator hn f ζ b (DensePivotRun.unpack t.bank[i]))),
    DenseReducedGrades.width t d pole b i⟩

def attachEntry (den : Fin v → K) (r : Raw K Q) : DenseReducedGrades.Entry K Q :=
  (⟨r.nWidth,v,r.num,den⟩,r.rowWidth)

theorem attachEntry_exact (hn : 1 < Q) (f : Fin s → K) (ζ : K)
    (den : Fin v → K) (d : ℕ) (pole : ℤ) (b i : J) (t : DensePivotRun.State K Q w) :
    attachEntry den (rawEntries hn f ζ d pole b t)[i.val] =
      (packet hn f ζ den t b i,DenseReducedGrades.width t d pole b i) := by
  have H : (rawEntries hn f ζ d pole b t)[i.val] = ⟨w+s,
      DenseComplementaryPacket.numerator hn f ζ b (DensePivotRun.unpack t.bank[i]),
      DenseReducedGrades.width t d pole b i⟩ := by
    simp only [rawEntries,Vector.getElem_ofFn,DensePivotRun.unpack_pack]
  rw [H]
  rfl

inductive Capture (K : Type) (q w : ℕ)
  | done (bank : DensePivotRun.State K q w) (credit : Option ℕ)
      (table : Captured K q) (stages : ℕ)
  | halted (failure : DenseOrbitPrefix.Failure q)

/-- Same prefix indexing as the independently checked indexed runner.
Only a numerator word and the actual pivot width are stored per slot. -/
def capture (hn : 1 < Q) (f : Fin s → K) (ζ : K)
    (d : ℕ) (pole : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ) :
    (k : ℕ) → k ≤ n → Capture K Q (DenseOrbitPrefix.width u s maxShift k)
  | 0, _ => .done (DenseOrbitPrefix.seed a) none (Vector.replicate Q none) 0
  | k+1, hk =>
    match capture hn f ζ d pole a maxShift k (by omega) with
    | .halted h => .halted h
    | .done t _ table stages =>
      match DenseOrbitSlot.run f ζ a t (fun i => i.val*d) maxShift with
      | .done t' spare =>
        let b := atGrade (k+1) hk
        .done t' (some spare) (table.set b (some (rawEntries hn f ζ d pole b t'))) (stages+1)
      | .guard _ p => .halted (.guard (k+2) p)
      | .fuel _ => .halted (.fuel (k+2))

/-- The restarted read below is used only as a specification. -/
def positiveRef (hn : 1 < Q) (f : Fin s → K) (ζ : K)
    (d : ℕ) (pole : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ) (b : J) :
    Option (RawEntries K Q) :=
  match DenseOrbitSlot.runPrefix f ζ a (fun i => i.val*d) maxShift (grade b) with
  | .done t _ => some (rawEntries hn f ζ d pole b t)
  | .halted _ => none

theorem positiveRef_of_done (hn : 1 < Q) (f : Fin s → K) (ζ : K)
    (d : ℕ) (pole : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ)
    (b : J) (k : ℕ) (hk : grade b = k)
    (t : DensePivotRun.State K Q (DenseOrbitPrefix.width u s maxShift k)) (spare : Option ℕ)
    (ht : DenseOrbitSlot.runPrefix f ζ a (fun i => i.val*d) maxShift k = .done t spare) :
    positiveRef hn f ζ d pole a maxShift b = some (rawEntries hn f ζ d pole b t) := by
  subst k
  unfold positiveRef
  rw [ht]

theorem capture_exact (hn : 1 < Q) (f : Fin s → K) (ζ : K)
    (d : ℕ) (pole : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift k : ℕ) (hk : k ≤ n) :
    match capture hn f ζ d pole a maxShift k hk with
    | .done t credit table stages =>
      DenseOrbitSlot.runPrefix f ζ a (fun i => i.val*d) maxShift k = .done t credit ∧ stages = k ∧
        ∀ b : J, table[b.val] =
          if 0 < grade b ∧ grade b ≤ k then positiveRef hn f ζ d pole a maxShift b else none
    | .halted h => DenseOrbitSlot.runPrefix f ζ a (fun i => i.val*d) maxShift k = .halted h := by
  induction k with
  | zero =>
    simp only [capture,DenseOrbitSlot.runPrefix,true_and]
    intro b
    rw [Vector.getElem_replicate,ite_eq_right (by omega)]
  | succ k ih =>
    have hprev : k ≤ n := by omega
    specialize ih hprev
    cases hc : capture hn f ζ d pole a maxShift k hprev with
    | halted err =>
      simp only [hc] at ih
      rw [capture,hc,DenseOrbitSlot.runPrefix,ih]
    | done t credit table stages =>
      simp only [hc] at ih
      obtain ⟨hp,hs,ht⟩ := ih
      rw [capture,hc]
      dsimp only
      cases hr : DenseOrbitSlot.run f ζ a t (fun i => i.val*d) maxShift with
      | guard bad p => simp only [hr,DenseOrbitSlot.runPrefix,hp]
      | fuel bad => simp only [hr,DenseOrbitSlot.runPrefix,hp]
      | done next spare =>
        have hnext : DenseOrbitSlot.runPrefix f ζ a (fun i => i.val*d) maxShift (k+1) =
            .done next (some spare) := by simp only [DenseOrbitSlot.runPrefix,hp,hr]
        refine ⟨hnext,congrArg (·+1) hs,?_⟩
        intro b
        have H := grade_atGrade (k+1) hk
        by_cases h : grade b = k+1
        · have hb : b = atGrade (k+1) hk := grade_injective (h.trans H.symm)
          subst b
          rw [Vector.getElem_set_self,ite_eq_left (show 0 < grade (atGrade (k+1) hk) ∧
            grade (atGrade (k+1) hk) ≤ k+1 by omega)]
          exact (positiveRef_of_done hn f ζ d pole a maxShift _ (k+1) H next (some spare) hnext).symm
        · have he : (atGrade (k+1) hk).val ≠ b.val := by
            intro he
            have hh : atGrade (k+1) hk = b := Fin.ext he
            exact h (hh ▸ H)
          rw [Vector.getElem_set_ne _ _ he,ht]
          have he' : (grade b ≤ k) = (grade b ≤ k+1) := propext ⟨by omega,by omega⟩
          simp only [he']

def mountRows (den : Fin v → K) (table : Captured K Q) : Option (J → J → DenseReducedGrades.Entry K Q) :=
  if h : ∀ b : J, (table[b.val]).isSome then
    some (fun i b => attachEntry den ((table[b.val]).get (h b))[i.val])
  else none

omit [Field K] [DecidableEq K] in
theorem mountRows_exact (den : Fin v → K) (table : Captured K Q) (e : J → RawEntries K Q)
    (h : ∀ b : J, table[b.val] = some (e b)) :
    mountRows den table = some (fun i b => attachEntry den (e b)[i.val]) := by
  have H : table = Vector.ofFn (fun b => some (e b)) := by
    apply Vector.ext
    intro j hj
    simpa using h ⟨j,hj⟩
  subst table
  simp [mountRows]

structure Output (K : Type) (q u v : ℕ) where
  ready : DenseOrbitRestart.Ready K q u v
  rows : Fin q → Fin q → DenseReducedGrades.Entry K q
  stages : ℕ

/-- All n positive successor stages run once. Grade n is read from
the original ordered marked bank, and g from the same grade-0 bank. -/
def build (hn : 1 < Q) (f : Fin s → K) (ζ : K) (d : ℕ) (selected : K) (inf : ℤ)
    (seed : DensePivotRun.State K Q u) :
    Option (Output K Q u (DenseOrbitRestart.orbitWidth u s d n)) := do
  let .done t _ table stages := capture hn f ζ d (-inf) (DenseRefreshPivot.rows seed) (n*d) n (Nat.le_refl n)
    | none
  let g := DenseOrbitRestart.scalarWord t
  let den := commonDen f g Q
  let b := Fin.last n
  let filled := table.set b (some (rawEntries hn f ζ d (-inf) b seed))
  (mountRows den filled).map fun rows => ⟨⟨selected,inf,seed,g⟩,rows,stages⟩

def restart (hn : 1 < Q) (f : Fin s → K) (ζ : K) (d : ℕ) (selected : K)
    (pre : DensePivotRun.State K Q u) := do
  let (seed,_,inf) ← DenseRefreshFinal.finish f selected pre (fun i : J => i.val*d)
  build hn f ζ d selected inf seed

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "divisor" => coverPrincipalFinsupp D
local notation "ord" => coverAffinePrincipalCoeff F Q
local instance orbitAllGradesDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

/-- Every captured grade becomes the genuine signed-lattice basis in
its original coordinates with correct normalized widths and independent
leading data. Reuse the same established complementary identities. -/
theorem sealed_semantics (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F) (hsp : F.Splits)
    (W : V) (pole : ℤ) (hW : ∀ p : P, 0 ≤ W (.inl p)) (hd : splitCoverDivisorDegree W = 0)
    (hi : ∀ j : J, W (.inr j) = -pole)
    (g : Fin v → K) (hg : (φ g).Monic)
    (hDiv : postNormPrefix D W Q = divisor (Units.mk0 (coverPolynomial F Q (φ g))
      (basePolynomial_map_ne_zero hg.ne_zero)))
    (rows : J → J → DenseReducedGrades.Entry K Q)
    (hbank : ∀ b : J, ∃ (ww : ℕ) (t : DensePivotRun.State K Q ww),
      (∀ i, ShiftPivot (fun j : J => j.val*d) (DensePivotIdeal.bankColumn t i) i) ∧
      (∀ i, rows i b = attachEntry (commonDen f g Q) (rawEntries hn f D.zeta d pole b t)[i.val]) ∧
      ∃ c : Module.Basis J A ↥(affineIdealModule
        (carriedNormPrefixIdeal D (effectiveAffineIdeal (roundedOrbitExponents W)) (Q-b.val))),
        ∀ i, (c i).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t i)) :
    DenseReducedGrades.Semantics D hs W rows := by
  let E := effectiveAffineIdeal (roundedOrbitExponents W)
  choose ww bank hp hrows c hc using hbank
  have hval (i b : J) : denseMarkedBranchValue (F := F) (rows i b).1 =
      complementaryNormColumn D (φ g) b (c b i).val := by
    rw [hc b i,hrows b i,attachEntry_exact]
    exact packet_value D hs hq hn f hf g (bank b) b i
  have hden (i b : J) : φ (rows i b).1.den ≠ 0 := by
    rw [hrows b i,attachEntry_exact]
    exact packet_den_nonzero D hq hn f hf g hg.ne_zero (bank b) b i
  have hnz (i b : J) : denseMarkedBranchValue (F := F) (rows i b).1 ≠ 0 := by
    rw [hval]
    change ((coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one)^b.val)
      (algebraMap B L (c b i).val) / complementaryNormDen (F := F) (n := n) (φ g) ≠ 0
    exact div_ne_zero ((_root_.map_ne_zero ((coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one)^b.val)).mpr
      ((_root_.map_ne_zero_iff (algebraMap B L) (IsIntegralClosure.algebraMap_injective B A L)).mpr
        (fun H => (c b).ne_zero i (Subtype.ext H)))) (complementaryNormDen_ne_zero D hq _ hg.ne_zero)
  have piv (b i : J) : ShiftPivot (fun j => j.val*d) ((β).equivFun (c b i).val) i := by
    rw [hc b i,LinearEquiv.apply_symm_apply]
    exact hp b i
  have wid (i b : J) : (rows i b).2 = ((n : ℤ)*d+((Q-b.val : ℕ) : ℤ)*pole-
      (infinityHeight d ((β).equivFun (c b i).val) : ℤ)).toNat := by
    rw [hrows b i,attachEntry_exact,hc b i,LinearEquiv.apply_symm_apply]
    simp only [DenseReducedGrades.width,DenseReducedSeed.height_exact _ _ _ (hp b i)]
  have Finite (b : J) := complementaryNormBasis_exact D hs hq hsp E W rfl hW (φ g) hg.ne_zero hDiv b (c b)
  have Infinity (b : J) := complementaryNormReducedWidth_exact D hs hq hsp E W pole rfl hW hi hd
    (φ g) hg hDiv b (c b) id (piv b) Function.injective_id
  dsimp only at Finite Infinity
  refine ⟨hden,hnz,?_,?_,?_,?_,?_⟩
  · intro i b p
    rw [hval]
    exact (Finite b).1 i p
  · intro b z
    simp_rw [hval]
    exact (Finite b).2 z
  · intro i b
    rw [hval,wid]
    exact ((Infinity b).1 i).1
  · intro i b
    rw [wid]
    exact ((Infinity b).1 i).2.1
  · intro b
    simp_rw [hval]
    exact (Infinity b).2

set_option maxHeartbeats 1600000 in
/-- Same literal ready source as the old restart, now with all grades
on its one pass and exact semantic row provenance. -/
theorem build_exact (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F) (hsp : F.Splits)
    (t : K) (inf : ℤ) (W : V) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (hd : splitCoverDivisorDegree W = 0) (hi : ∀ j : J, W (.inr j) = inf)
    (seed : DensePivotRun.State K Q u)
    (hspan : Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows seed i)) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars A)
    (hpiv : ∀ i : J, ShiftPivot (fun j : J => j.val*d) (DensePivotIdeal.bankColumn seed i) i) :
    ∃ o, build hn f D.zeta d t inf seed = some o ∧ o.stages = n ∧
      DenseOrbitRestart.prepare f D.zeta d t inf seed = some o.ready ∧
      o.ready.selected = t ∧ o.ready.inf = inf ∧ o.ready.seed = seed ∧
      (∀ i : J, o.rows i (Fin.last n) = (DenseOrbitRestart.seedGrade hn f D.zeta d o.ready)[i.val]) ∧
      DenseReducedGrades.Semantics D hs W o.rows ∧
      ∃ hg : (φ o.ready.g).Monic, postNormPrefix D W Q =
        divisor (Units.mk0 (coverPolynomial F Q (φ o.ready.g)) (basePolynomial_map_ne_zero hg.ne_zero)) := by
  let E := effectiveAffineIdeal (roundedOrbitExponents W)
  let a := DenseRefreshPivot.rows seed
  let sh (i : J) := i.val*d
  let maxS := n*d
  have hw (i : J) : sh i ≤ maxS := Nat.mul_le_mul_right d (by simpa using Nat.le_of_lt_succ i.isLt)
  have href (k : ℕ) := DenseOrbitPrefix.run_exact D hs hq f hf a sh maxS hw E W rfl hW hspan k
  have hrw (k : ℕ) : DenseOrbitSlot.runPrefix f D.zeta a sh maxS k = DenseOrbitPrefix.run f D.zeta a sh maxS k :=
    (DenseOrbitSlot.prefix_exact f D.zeta a sh maxS k).trans (DenseOrbitCursor.prefix_exact (by omega) _ _ _ _ _ _)
  obtain ⟨last,cr,hRun,_,_⟩ := href n
  have hlast := (hrw n).trans hRun
  let g := DenseOrbitRestart.scalarWord last
  let ready : DenseOrbitRestart.Ready K Q u (DenseOrbitRestart.orbitWidth u s d n) := ⟨t,inf,seed,g⟩
  have hready : DenseOrbitRestart.prepare f D.zeta d t inf seed = some ready := by
    simp [DenseOrbitRestart.prepare,ready,a,sh,maxS,hlast,g]
  obtain ⟨p,hPrep,_,_,_,hg,hDiv,_⟩ := DenseOrbitRestart.prepare_exact D hs hq f hf hsp t inf W hW hd hi seed hspan
  have hpe : p = ready := Option.some.inj (hPrep.symm.trans hready)
  subst p
  have hcap := capture_exact hn f D.zeta d (-inf) a maxS n (Nat.le_refl n)
  have H : ∃ table, capture hn f D.zeta d (-inf) a maxS n (Nat.le_refl n) = .done last cr table n ∧
      ∀ b : J, table[b.val] =
        if 0 < grade b ∧ grade b ≤ n then positiveRef hn f D.zeta d (-inf) a maxS b else none := by
    cases hh : capture hn f D.zeta d (-inf) a maxS n (Nat.le_refl n) with
    | halted err =>
      simp only [hh] at hcap
      rw [hlast] at hcap
      cases hcap
    | done t credit table stages =>
      simp only [hh] at hcap
      obtain ⟨ht,hs₀,hm⟩ := hcap
      rw [hlast] at ht
      cases ht
      subst stages
      exact ⟨table,rfl,hm⟩
  obtain ⟨table,ht,htable⟩ := H
  let b₀ : J := Fin.last n
  let filled := table.set b₀ (some (rawEntries hn f D.zeta d (-inf) b₀ seed))
  have hdistinct : ShiftDistinct sh (DensePivotIdeal.bankColumn seed) := by
    intro i j k hi' hj'
    exact (shiftedPivot_unique sh _ (hpiv i) hi').trans (shiftedPivot_unique sh _ (hpiv j) hj').symm
  obtain ⟨_,cs,hcs⟩ := DensePivotIdeal.ordered_basis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    (DensePivotIdeal.bankColumn seed) sh E (effectiveAffineIdeal_ne_bot _) hdistinct hspan
  have hm (b : J) : ∃ (ww : ℕ) (state : DensePivotRun.State K Q ww),
      filled[b.val] = some (rawEntries hn f D.zeta d (-inf) b state) ∧
      (∀ i : J, ShiftPivot sh (DensePivotIdeal.bankColumn state i) i) ∧
      ∃ c : Module.Basis J A ↥(affineIdealModule (carriedNormPrefixIdeal D E (Q-b.val))),
        ∀ i, (c i).val = (β).equivFun.symm (DensePivotIdeal.bankColumn state i) := by
    by_cases h : b = b₀
    · subst b
      refine ⟨_,seed,Vector.getElem_set_self _,hpiv,?_⟩
      rw [show Q-b₀.val = 1 by simp [b₀],DenseOrbitPrefix.first_ideal]
      exact ⟨cs,hcs⟩
    · have hlastGrade : grade b₀ = 0 := by simp [b₀,grade]
      have hpos : 0 < grade b := by
        by_contra hb
        exact h (grade_injective (by omega))
      obtain ⟨state,credit,hr,_,hB⟩ := href (grade b)
      have hd' : b₀.val ≠ b.val := fun H => h (Fin.ext H.symm)
      refine ⟨_,state,?_,?_⟩
      · change (table.set b₀ (some (rawEntries hn f D.zeta d (-inf) b₀ seed)))[b.val] = _
        rw [Vector.getElem_set_ne _ _ hd',htable,ite_eq_left ⟨hpos,Nat.sub_le ..⟩]
        exact positiveRef_of_done hn f D.zeta d (-inf) a maxS b _ rfl state credit ((hrw (grade b)).trans hr)
      · rw [← grade_succ b]
        exact hB hpos
  choose ww bank hlookup hp c hc using hm
  let e (b : J) := rawEntries hn f D.zeta d (-inf) b (bank b)
  let den := commonDen f g Q
  let rows (i b : J) := attachEntry den (e b)[i.val]
  let o : Output K Q u (DenseOrbitRestart.orbitWidth u s d n) := ⟨ready,rows,n⟩
  have hb : build hn f D.zeta d t inf seed = some o := by
    unfold build
    dsimp only
    rw [ht]
    dsimp only
    rw [mountRows_exact den filled e hlookup]
    rfl
  have hSeed (i : J) : rows i b₀ = (DenseOrbitRestart.seedGrade hn f D.zeta d ready)[i.val] := by
    have H := hlookup b₀
    change (table.set b₀ (some (rawEntries hn f D.zeta d (-inf) b₀ seed)))[b₀.val] = some (e b₀) at H
    rw [Vector.getElem_set_self,Option.some.injEq] at H
    change attachEntry den (e b₀)[i.val] = _
    rw [← H,attachEntry_exact]
    simp only [DenseOrbitRestart.seedGrade,DenseReducedGrades.entries,Vector.getElem_ofFn]
    rfl
  refine ⟨o,hb,rfl,hready,rfl,rfl,rfl,hSeed,?_,hg,hDiv⟩
  exact sealed_semantics D hs hq hn f hf hsp W (-inf) hW hd
    (fun j => by simpa only [neg_neg] using hi j) g hg hDiv rows
    (fun b => ⟨_,bank b,hp b,fun _ => rfl,c b,hc b⟩)

/-- The issued paired restart takes the same marked output bank and
infinity rows and recovers every grade, not another proposed basis. -/
theorem issued_restart (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F) (hsp : F.Splits)
    (tp : Fin m → K) {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) (o : DenseN4Refresh.Output B L V)
    (hout : DenseN4Refresh.run D hs hq tp row t input = some o)
    (pre : DensePivotRun.State K Q u) (cr : ℕ) (inf : ℤ)
    (bank : DensePivotRun.State K Q (DenseRefreshFinal.width (DenseRefreshMarked.width u s)
      (fun i : J => i.val*d)))
    (hFinish : DenseRefreshFinal.finish f t.val pre (fun i : J => i.val*d) = some (bank,cr,inf))
    (hspan : Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows bank i)) =
      (effectiveAffineIdeal (roundedOrbitExponents o.next)).restrictScalars A)
    (hi : ∀ j : J, o.next (.inr j) = inf)
    (hpiv : ∀ i : J, ShiftPivot (fun j : J => j.val*d) (DensePivotIdeal.bankColumn bank i) i) :
    ∃ out, restart hn f D.zeta d t.val pre = some out ∧ out.stages = n ∧
      DenseOrbitRestart.restart f D.zeta d t.val pre = some out.ready ∧
      out.ready.selected = t.val ∧ out.ready.inf = inf ∧ out.ready.seed = bank ∧
      (∀ i : J, out.rows i (Fin.last n) = (DenseOrbitRestart.seedGrade hn f D.zeta d out.ready)[i.val]) ∧
      DenseReducedGrades.Semantics D hs o.next out.rows ∧
      ∃ hg : (φ out.ready.g).Monic, postNormPrefix D o.next Q =
        divisor (Units.mk0 (coverPolynomial F Q (φ out.ready.g)) (basePolynomial_map_ne_zero hg.ne_zero)) := by
  obtain ⟨hW,hd⟩ := DenseOrbitRestart.issued_uniform D hs hq tp row t input o hout
  obtain ⟨out,hB,hStages,hPrep,hSel,hInf,hSeed,hSlots,hSem,hg,hDiv⟩ :=
    build_exact D hs hq hn f hf hsp t.val inf o.next hW hd hi bank hspan hpiv
  exact ⟨out,by simp [restart,hFinish,hB],hStages,
    by simp [DenseOrbitRestart.restart,hFinish,hPrep],hSel,hInf,hSeed,hSlots,hSem,hg,hDiv⟩

end

/-- Keep the genuinely generated grades and central Hasse target on
one path. The earlier normalization runner is proof-only below. -/
def restartTarget (hn : 1 < Q) (f : Fin s → K) (ζ : K) (d : ℕ) (t : K)
    (pre : DensePivotRun.State K Q u) := do
  let out ← restart hn f ζ d t pre
  let (r,target) ← DenseOrbitTarget.read f pre out.ready
  pure (out,r,target)

theorem restartTarget_exact (hn : 1 < Q) (f : Fin s → K) (ζ : K) (d : ℕ) (t : K)
    (pre : DensePivotRun.State K Q u) (out) (p) (r) (target)
    (hGrades : restart hn f ζ d t pre = some out)
    (hReady : DenseOrbitRestart.restart f ζ d t pre = some out.ready)
    (hTarget : DenseOrbitTarget.run f ζ d t pre = some (p,r,target)) :
    restartTarget hn f ζ d t pre = some (out,r,target) ∧ out.ready = p := by
  unfold DenseOrbitTarget.run at hTarget
  rw [hReady] at hTarget
  cases hR : DenseOrbitTarget.read f pre out.ready with
  | none => simp [hR] at hTarget
  | some pair =>
    obtain ⟨r',target'⟩ := pair
    have H : some (out.ready,r',target') = some (p,r,target) := by simpa [hR] using hTarget
    obtain ⟨hp,hr⟩ := Prod.mk.inj (Option.some.inj H)
    obtain ⟨hr',ht'⟩ := Prod.mk.inj hr
    subst p
    subst r
    subst target
    exact ⟨by simp [restartTarget,hGrades,hR],rfl⟩

/-- The actual next finite-frame ingress. Keep the port explicit and
pass its refusal through. The producer uses the captured grades and
normalized target, not a second orbit traversal. -/
def runFrame (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : Fin s → K) (ζ : K) (d : ℕ) (t : K) (tp : Fin m → K)
    (pre : DensePivotRun.State K Q u) : Option (DenseReducedN4Frame.Output K Q m s) := do
  let (out,r,target) ← restartTarget hn f ζ d t pre
  DenseReducedN4Frame.fromPackets port f target out.ready.selected tp r ζ out.rows out.stages

theorem runFrame_read (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : Fin s → K) (ζ : K) (d : ℕ) (t : K) (tp : Fin m → K)
    (pre : DensePivotRun.State K Q u) (out) (r) (target)
    (h : restartTarget hn f ζ d t pre = some (out,r,target)) :
    runFrame port hn f ζ d t tp pre =
      DenseReducedN4Frame.fromPackets port f target out.ready.selected tp r ζ out.rows out.stages := by
  simp [runFrame,h]

theorem runFrame_root_reject (port : RetainedScalarRootPort K Q)
    (hn : 1 < Q) (f : Fin s → K) (ζ : K) (d : ℕ) (t : K) (tp : Fin m → K)
    (pre : DensePivotRun.State K Q u) (out) (r) (target)
    (h : restartTarget hn f ζ d t pre = some (out,r,target))
    (hRoot : runRoundedBranchRootTable port target out.ready.selected tp = none) :
    runFrame port hn f ζ d t tp pre = none :=
  (runFrame_read port hn f ζ d t tp pre out r target h).trans
    (DenseReducedN4Frame.fromPackets_root_reject port f target out.ready.selected tp r ζ out.rows out.stages hRoot)

end PrimeFieldFactorization.RiemannRoch.DenseOrbitAllGrades
