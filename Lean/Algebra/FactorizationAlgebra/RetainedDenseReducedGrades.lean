module

public import FactorizationAlgebra.RetainedDenseGradeStream
public import FactorizationAlgebra.RetainedDenseReducedSeed
public import FactorizationAlgebra.RetainedDenseNormLeadingJet

/-! At the actual positive successors of the one-pass ideal prefix,
store each fraction with the width read from that same occupied pivot.
Only the final complementary grade uses the separately reduced seed. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseReducedGrades

open DenseComplementaryPacket (grade grade_succ commonDen packet packet_value packet_den_nonzero)
open DenseGradeStream (atGrade grade_atGrade grade_injective)
variable {K : Type} [Field K] [DecidableEq K] {F : K[X]} {n d s v u r : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q

abbrev Entry (K : Type) (q : ℕ) := DenseMarkedBranchColumn K q × ℕ
abbrev Entries (K : Type) (q : ℕ) := Vector (Entry K q) q
abbrev Captured (K : Type) (q : ℕ) := Vector (Option (Entries K q)) q

def width (t : DensePivotRun.State K Q r) (d : ℕ) (m : ℤ) (b i : J) : ℕ :=
  ((n : ℤ)*d+((Q-b.val : ℕ) : ℤ)*m-(DenseReducedSeed.height t d i : ℤ)).toNat

def entries (hn : 1 < Q) (f : Fin s → K) (ζ : K) (den : Fin v → K)
    (d : ℕ) (m : ℤ) (b : J) (t : DensePivotRun.State K Q r) : Entries K Q :=
  Vector.ofFn fun i => (packet hn f ζ den t b i,width t d m b i)

inductive Capture (K : Type) (q w : ℕ)
  | done (bank : DensePivotRun.State K q w) (credit : Option ℕ)
      (table : Captured K q) (stages : ℕ)
  | halted (failure : DenseOrbitPrefix.Failure q)

/-- One literal product step per successor of the original unreduced
seed. No computation of its unused grade occurs in this loop. -/
def capture (hn : 1 < Q) (f : Fin s → K) (ζ : K) (den : Fin v → K)
    (d : ℕ) (m : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ) :
    (k : ℕ) → k ≤ n → Capture K Q (DenseOrbitPrefix.width u s maxShift k)
  | 0, _ => .done (DenseOrbitPrefix.seed a) none (Vector.replicate Q none) 0
  | k+1, hk =>
    match capture hn f ζ den d m a maxShift k (by omega) with
    | .halted h => .halted h
    | .done t _ table stages =>
      match DenseOrbitSlot.run f ζ a t (fun i => i.val*d) maxShift with
      | .done t' spare =>
        let b := atGrade (k+1) hk
        .done t' (some spare) (table.set b (some (entries hn f ζ den d m b t'))) (stages+1)
      | .guard _ p => .halted (.guard (k+2) p)
      | .fuel _ => .halted (.fuel (k+2))

/-- The replayed grade is used only to specify the captured entry. -/
def positiveRef (hn : 1 < Q) (f : Fin s → K) (ζ : K) (den : Fin v → K)
    (d : ℕ) (m : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ) (b : J) :
    Option (Entries K Q) :=
  match DenseOrbitSlot.runPrefix f ζ a (fun i => i.val*d) maxShift (grade b) with
  | .done t _ => some (entries hn f ζ den d m b t)
  | .halted _ => none

theorem positiveRef_of_done (hn : 1 < Q) (f : Fin s → K) (ζ : K) (den : Fin v → K)
    (d : ℕ) (m : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ)
    (b : J) (k : ℕ) (hk : grade b = k)
    (t : DensePivotRun.State K Q (DenseOrbitPrefix.width u s maxShift k)) (spare : Option ℕ)
    (ht : DenseOrbitSlot.runPrefix f ζ a (fun i => i.val*d) maxShift k = .done t spare) :
    positiveRef hn f ζ den d m a maxShift b = some (entries hn f ζ den d m b t) := by
  subst k
  unfold positiveRef
  rw [ht]

theorem capture_exact (hn : 1 < Q) (f : Fin s → K) (ζ : K) (den : Fin v → K)
    (d : ℕ) (m : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift k : ℕ) (hk : k ≤ n) :
    match capture hn f ζ den d m a maxShift k hk with
    | .done t credit table stages =>
      DenseOrbitSlot.runPrefix f ζ a (fun i => i.val*d) maxShift k = .done t credit ∧ stages = k ∧
        ∀ b : J, table[b.val] =
          if 0 < grade b ∧ grade b ≤ k then positiveRef hn f ζ den d m a maxShift b else none
    | .halted h => DenseOrbitSlot.runPrefix f ζ a (fun i => i.val*d) maxShift k = .halted h := by
  induction k with
  | zero =>
    simp only [capture,DenseOrbitSlot.runPrefix,true_and]
    intro b
    rw [Vector.getElem_replicate,ite_eq_right (by omega)]
  | succ k ih =>
    have hprev : k ≤ n := by omega
    specialize ih hprev
    cases hc : capture hn f ζ den d m a maxShift k hprev with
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
          exact (positiveRef_of_done hn f ζ den d m a maxShift _ (k+1) H next (some spare) hnext).symm
        · have he : (atGrade (k+1) hk).val ≠ b.val := by
            intro he
            have hh : atGrade (k+1) hk = b := Fin.ext he
            exact h (hh ▸ H)
          rw [Vector.getElem_set_ne _ _ he,ht]
          have he' : (grade b ≤ k) = (grade b ≤ k+1) := propext ⟨by omega,by omega⟩
          simp only [he']

def collect (table : Captured K Q) : Option (J → J → Entry K Q) :=
  if h : ∀ b : J, (table[b.val]).isSome then
    some (fun i b => ((table[b.val]).get (h b))[i.val])
  else none

omit [Field K] [DecidableEq K] in
theorem collect_exact (table : Captured K Q) (e : J → Entries K Q)
    (h : ∀ b : J, table[b.val] = some (e b)) :
    collect table = some (fun i b => (e b)[i.val]) := by
  have H : table = Vector.ofFn (fun b => some (e b)) := by
    apply Vector.ext
    intro j hj
    simpa using h ⟨j,hj⟩
  subst table
  simp [collect]

/-- Preserve the actual positive grades, and mount the reduced seed
only at the complementary grade whose prefix is J₁. The common qFg
word is constructed once, shared by every grade. -/
def build (hn : 1 < Q) (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (d : ℕ) (m : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ) :
    Option ((J → J → Entry K Q) × ℕ) := do
  let den := commonDen f g Q
  let .done _ _ table stages := capture hn f ζ den d m a maxShift n (Nat.le_refl n) | none
  let .done seed _ := DenseReducedSeed.run a (fun i => i.val*d) maxShift | none
  let b := Fin.last n
  let filled := table.set b (some (entries hn f ζ den d m b seed))
  (collect filled).map (·,stages)

def buildTable {T : Type} (hn : 1 < Q) (f : Fin s → K) (g : Fin v → K) (ζ : K)
    (d : ℕ) (m : ℤ) (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ)
    (tp : T → K) (wt : T → ℤ) :
    Option ((T → J × J → J → Option K) × (J → J → ℕ) × ℕ) :=
  (build hn f g ζ d m a maxShift).map fun out =>
    (denseRootFreeBranchResidues f tp wt ζ (fun i b => (out.1 i b).1),fun i b => (out.1 i b).2,out.2)


noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)

local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "ord" => coverAffinePrincipalCoeff F Q
local instance gradesDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

/-- The actual fraction values form the entire signed finite lattice
of each grade, in their emitted order. Their executable width really
is the normalized infinity height, and the leading vectors are
independent in those same coordinates. -/
structure Semantics (W : V) (out : J → J → Entry K Q) : Prop where
  den : ∀ i b, denseCertificatePolynomial (out i b).1.den ≠ 0
  nonzero : ∀ i b, denseMarkedBranchValue (F := F) (out i b).1 ≠ 0
  finite : ∀ i b p, normFiniteRequirement D W hs b.val p ≤ ord (denseMarkedBranchValue (F := F) (out i b).1) p
  coord : ∀ b (z : L), (z = 0 ∨ ∀ p : P, normFiniteRequirement D W hs b.val p ≤ ord z p) ↔
    ∃! c : J → A, z = ∑ i : J, (algebraMap A (RatFunc K) (c i)) • denseMarkedBranchValue (F := F) (out i b).1
  height : ∀ i b, normInfinityHeight D (fun j => postNormPrefix D W b.val (.inr j))
    (denseMarkedBranchValue (F := F) (out i b).1) = -((out i b).2 : ℤ)
  width_le : ∀ i b, (out i b).2 ≤ n*d
  lead : ∀ b, LinearIndependent K (fun i : J =>
    normInfinityLead D (fun j => postNormPrefix D W b.val (.inr j)) (denseMarkedBranchValue (F := F) (out i b).1))

private theorem reference_ready (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ) (hw : ∀ i : J, i.val*d ≤ maxShift)
    (I : Ideal B) (W : V) (hI : I = effectiveAffineIdeal (roundedOrbitExponents W))
    (hW : ∀ p : P, 0 ≤ W (.inl p))
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A) (k : ℕ) :
    ∃ t credit, DenseOrbitSlot.runPrefix f D.zeta a (fun i => i.val*d) maxShift k = .done t credit ∧
      (0 < k → (∀ j, ShiftPivot (fun i => i.val*d) (DensePivotIdeal.bankColumn t j) j) ∧
        ∃ c : Module.Basis J A ↥(affineIdealModule (carriedNormPrefixIdeal D I (k+1))),
          ∀ j, (c j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t j)) := by
  obtain ⟨t,credit,ht,_,hb⟩ :=
    DenseOrbitPrefix.run_exact D hs hq f hf a (fun i => i.val*d) maxShift hw I W hI hW ha k
  refine ⟨t,credit,?_,hb⟩
  rw [DenseOrbitSlot.prefix_exact,DenseOrbitCursor.prefix_exact (by omega),ht]

set_option maxHeartbeats 1500000 in
theorem build_exact (hn : 1 < Q) (hsplit : F.Splits)
    (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (g : Fin v → K) (hg : (denseCertificatePolynomial g).Monic)
    (a : J → DensePivotCancel.Rows K Q u) (maxShift : ℕ) (hw : ∀ i : J, i.val*d ≤ maxShift)
    (I : Ideal B) (W : V) (m : ℤ)
    (hI : I = effectiveAffineIdeal (roundedOrbitExponents W)) (hW : ∀ p : P, 0 ≤ W (.inl p))
    (hi : ∀ j : J, W (.inr j) = -m) (hd : splitCoverDivisorDegree W = 0)
    (hgDiv : postNormPrefix D W Q = coverPrincipalFinsupp D
      (Units.mk0 (coverPolynomial F Q (denseCertificatePolynomial g)) (basePolynomial_map_ne_zero hg.ne_zero)))
    (ha : Submodule.span A (Set.range fun i => (β).equivFun.symm (DensePivotCancel.reveal (a i))) =
      I.restrictScalars A) :
    ∃ out, build hn f g D.zeta d m a maxShift = some (out,n) ∧ Semantics D hs W out := by
  let den := commonDen f g Q
  have href := reference_ready D hs hq f hf a maxShift hw I W hI hW ha
  obtain ⟨final,sp,hnf,_⟩ := href n
  have hcap := capture_exact hn f D.zeta den d m a maxShift n (Nat.le_refl n)
  have hc : ∃ table, capture hn f D.zeta den d m a maxShift n (Nat.le_refl n) = .done final sp table n ∧
      ∀ b : J, table[b.val] =
        if 0 < grade b ∧ grade b ≤ n then positiveRef hn f D.zeta den d m a maxShift b else none := by
    cases hc : capture hn f D.zeta den d m a maxShift n (Nat.le_refl n) with
    | halted err =>
      simp only [hc] at hcap
      rw [hnf] at hcap
      cases hcap
    | done t credit table stages =>
      simp only [hc] at hcap
      obtain ⟨ht,hs,hh⟩ := hcap
      rw [hnf] at ht
      cases ht
      subst stages
      exact ⟨table,rfl,hh⟩
  obtain ⟨table,ht,htable⟩ := hc
  have hNZ : I ≠ ⊥ := hI ▸ effectiveAffineIdeal_ne_bot _
  obtain ⟨seed,seedSp,hseed,_,hseedPivot,cSeed,hcSeed⟩ := DenseReducedSeed.ordered_seed D hs hq I hNZ a maxShift hw ha
  let last : J := Fin.last n
  let filled := table.set last (some (entries hn f D.zeta den d m last seed))
  have hm (b : J) : ∃ (r : ℕ) (t : DensePivotRun.State K Q r),
      filled[b.val] = some (entries hn f D.zeta den d m b t) ∧
      (∀ j, ShiftPivot (fun i => i.val*d) (DensePivotIdeal.bankColumn t j) j) ∧
        ∃ c : Module.Basis J A ↥(affineIdealModule (carriedNormPrefixIdeal D I (Q-b.val))),
          ∀ j, (c j).val = (β).equivFun.symm (DensePivotIdeal.bankColumn t j) := by
    by_cases h : b = last
    · subst b
      refine ⟨_,seed,Vector.getElem_set_self _,hseedPivot,?_⟩
      have hq1 : Q-last.val = 1 := by simp [last]
      rw [hq1,DenseOrbitPrefix.first_ideal]
      exact ⟨cSeed,hcSeed⟩
    · have hlast : grade last = 0 := by simp [last,grade]
      have hpos : 0 < grade b := by
        by_contra hb
        exact h (grade_injective (by omega))
      obtain ⟨t,sp,hspec,hB⟩ := href (grade b)
      have hd' : last.val ≠ b.val := fun H => h (Fin.ext H.symm)
      refine ⟨_,t,?_,?_⟩
      · change (table.set last (some (entries hn f D.zeta den d m last seed)))[b.val] = _
        rw [Vector.getElem_set_ne _ _ hd',htable,ite_eq_left ⟨hpos,Nat.sub_le ..⟩]
        exact positiveRef_of_done hn f D.zeta den d m a maxShift b _ rfl t sp hspec
      · rw [← grade_succ b]
        exact hB hpos
  choose r bank hlookup hp c hBasis using hm
  let out (i b : J) := (entries hn f D.zeta den d m b (bank b))[i.val]
  have hbuild : build hn f g D.zeta d m a maxShift = some (out,n) := by
    unfold build
    dsimp only
    rw [ht]
    dsimp only
    rw [hseed]
    dsimp only
    rw [collect_exact filled _ hlookup]
    rfl
  have hval (i b : J) : denseMarkedBranchValue (F := F) (out i b).1 =
      complementaryNormColumn D (denseCertificatePolynomial g) b (c b i).val := by
    rw [hBasis b i]
    simpa only [out,entries,Vector.getElem_ofFn] using
      packet_value D hs hq hn f hf g (bank b) b i
  have hden (i b : J) : denseCertificatePolynomial (out i b).1.den ≠ 0 := by
    have H : out i b = (packet hn f D.zeta den (bank b) b i,width (bank b) d m b i) := by
      simp only [out,entries,Vector.getElem_ofFn]
    rw [H]
    exact packet_den_nonzero D hq hn f hf g hg.ne_zero (bank b) b i
  have hnz (i b : J) : denseMarkedBranchValue (F := F) (out i b).1 ≠ 0 := by
    rw [hval]
    change ((coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one)^b.val)
      (algebraMap B L (c b i).val) / complementaryNormDen (F := F) (n := n) (denseCertificatePolynomial g) ≠ 0
    exact div_ne_zero ((_root_.map_ne_zero ((coverKummerGenerator F Q D.zeta D.zeta_pow_eq_one)^b.val)).mpr
      ((_root_.map_ne_zero_iff (algebraMap B L) (IsIntegralClosure.algebraMap_injective B A L)).mpr
        (fun H => (c b).ne_zero i (Subtype.ext H)))) (complementaryNormDen_ne_zero D hq _ hg.ne_zero)
  have piv (b i : J) : ShiftPivot (fun j => j.val*d) ((β).equivFun (c b i).val) i := by
    rw [hBasis b i,LinearEquiv.apply_symm_apply]
    exact hp b i
  have wid (i b : J) : (out i b).2 = ((n : ℤ)*d+((Q-b.val : ℕ) : ℤ)*m-
      (infinityHeight d ((β).equivFun (c b i).val) : ℤ)).toNat := by
    rw [hBasis b i,LinearEquiv.apply_symm_apply]
    simp only [out,entries,Vector.getElem_ofFn,width,DenseReducedSeed.height_exact _ _ _ (hp b i)]
  have Finite (b : J) := complementaryNormBasis_exact D hs hq hsplit I W hI hW
    (denseCertificatePolynomial g) hg.ne_zero hgDiv b (c b)
  have Infinity (b : J) := complementaryNormReducedWidth_exact D hs hq hsplit I W m hI hW hi hd
    (denseCertificatePolynomial g) hg hgDiv b (c b) id (piv b) Function.injective_id
  dsimp only at Finite Infinity
  refine ⟨out,hbuild,⟨hden,hnz,?_,?_,?_,?_,?_⟩⟩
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

theorem finiteSlots_auth {T : Type} (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (W : V) (out : J → J → Entry K Q) (h : Semantics D hs W out)
    (hp : (n+1).Prime) (ho : Odd Q) (tp : T → K) (ht : ∀ j, F.IsRoot (tp j))
    (wt : T → ℤ) (hwt : ∀ j, wt j = W (.inl (markedAffineCenter hs (tp j) (ht j))))
    (j : T) (sb : J × J) (i : J) :
    let _ : Fact (Irreducible (branchLocalEquation F Q (tp j))) :=
      ⟨branchLocal_irreducible F hp (tp j) hs (ht j)⟩
    let Ymark := AdjoinRoot.root (branchLocalEquation F Q (tp j))
    denseRootFreeBranchResidues f tp wt D.zeta (fun i b => (out i b).1) j sb i =
      some ((branchNormalizedCoeff F Q (tp j) D.zeta D.zeta_pow_eq_one
        (Ymark^(wt j)) (fun b => denseMarkedBranchValue (F := F) (out i b).1) sb.1 sb.2).coeff 0) := by
  dsimp only
  rw [funext hwt]
  exact denseRootFreeBranchResidues_auth D hs f hf W hp ho tp ht
    (fun i b => denseMarkedBranchValue (F := F) (out i b).1) (fun i b => (out i b).1)
    (fun _ _ => rfl) h.den (fun i b => Or.inr (h.finite i b)) j sb i

end

/-- The guarded original Laurent reader, applied at the actual width
from the pivot-row packet. Its sheet weight is the uniform prefix,
not the finite mark weight or an inferred source residue. -/
def leading (f : Fin s → K) (d : ℕ) (m : ℤ) (α : J → K)
    (out : J → J → Entry K Q) (i b j : J) : Option K :=
  denseNormLeadingRead f d (out i b).1 (α j) (-((out i b).2 : ℤ)) (-(b.val : ℤ)*m)

noncomputable section

variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)

include hq in
theorem leading_exact (f : Fin s → K) (hf : denseCertificatePolynomial f = F)
    (W : SplitCoverDivisor F Q) (m : ℤ) (hi : ∀ j : J, W (.inr j) = -m)
    (out : J → J → Entry K Q) (h : Semantics D hs W out) (i b j : J) :
    leading f d m D.alpha out i b j = some
      (normInfinityLead D (fun r => postNormPrefix D W b.val (.inr r))
        (denseMarkedBranchValue (F := F) (out i b).1) j) := by
  let w (r : J) := postNormPrefix D W b.val (.inr r)
  have hw : w j = -(b.val : ℤ)*m := uniformReachedOrbit_prefix_infinity D W m hi b.val j
  unfold leading normInfinityLead
  rw [← hw,h.height i b]
  exact denseNormLeadingRead_exact D hq f hf (out i b).1 (h.den i b) (h.nonzero i b)
    _ w (h.height i b).le j

end
end PrimeFieldFactorization.RiemannRoch.DenseReducedGrades
