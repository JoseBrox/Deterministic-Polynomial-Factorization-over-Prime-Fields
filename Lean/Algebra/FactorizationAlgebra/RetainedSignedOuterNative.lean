module

public import FactorizationAlgebra.RetainedSignedOuterDescent
public import FactorizationAlgebra.RetainedTaggedNativeTrace

/-! The canonical S2 search reads the original stored outer registers.
The geometric level-zero witness proves nonemptiness, but is never
run or written into the selected fraction. Native continuation consumes
that exact fraction and level, not a second invocation of the search. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterNative
open SignedOuterDescent (Seed Trace AuthenticTrace)

variable {K : Type} [Field K] [DecidableEq K] {n s : ℕ}
local notation "J" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

/-- Only legal indices read their own original packet. The fallback
extends the function to all natural indices and is not tested. -/
def levels {m : ℕ} (x : Trace K (n+1) m) (degree : ℕ) (t : ℕ) : RetainedFactorFreeLevel K (n+1) :=
  SignedOuterDescent.s2Level x (if ht : t < m+1 then ⟨t,ht⟩ else 0)
    (buildRetainedTerminalSheetPacket (n+1) degree)

/-- The literal single retained search, with degree read from the same
original words, and no separate solve even at level zero. -/
def search {m : ℕ} (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (x : Trace K (n+1) m) :
    Option (ℕ × AffineSupportFractionPacket K (n+1)) :=
  runFactorFreeRetainedCorrection d ζ f (levels x (denseMaskDegree f)) (m+1)

section Geometry
variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "P" => IsDedekindDomain.HeightOneSpectrum (CoverAffineIntegral F (n+1))
local notation "ρ" => splitInfinity_primitive D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D
local notation "Wt" => terminalInfinityDivisor (F := F) (q := (n+1)) F.natDegree
local notation "m₀" => (((n+1)-1)*Nat.factorization F.natDegree (n+1))
local notation "cap" => (1+m₀)
local notation "depth" => (cap-2)
local notation "Rts" => F.roots.toFinset
local notation "Marked" => NativeMarkedTowerTrace Rts V Lˣ

noncomputable section

set_option maxHeartbeats 1500000 in
/-- Authentication of the originally stored finite basis with the
actual neutral packets in the formula tested by S2. -/
theorem levels_auth {m : ℕ} (f : DenseMaskRow K s) (hf : φ f = F)
    (shift : J → ℕ) (seed : Seed K (n+1)) (W : V) (x : Trace K (n+1) m)
    (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hx : AuthenticTrace D hs hq f shift m seed W x Div reduce)
    (prime : Nat.Prime (n+1)) (top : ∀ j, ShiftPivot shift
      (DensePivotIdeal.bankColumn seed.packet.bank j) j)
    (t : ℕ) (ht : t < m+1) :
    let A := levels x (denseMaskDegree f)
    RetainedFactorFreeLevel.Authentic D ρ hq hs.squarefree (A t) (Div t)
      (preparedS2Target D (retainedPrincipalTarget D (m+1) Div Wt)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.infinityCorrection)
        (fun i => factorFreePacketUnit (F := F) (A i).affine.reductionCorrection) t) := by
  dsimp only
  have hn : denseMaskDegree f = F.natDegree := (denseMaskDegree_exact f).trans (congrArg natDegree hf)
  have neutral (i : ℕ) :
      (levels x (denseMaskDegree f) i).affine.infinityCorrection =
        (levels x (denseMaskDegree f) i).affine.reductionCorrection := rfl
  simp only [preparedS2Target,neutral,sub_self,zero_sub]
  rw [hn,levels,dite_eq_left ht]
  exact SignedOuterDescent.canonical_level_auth D hs hq f shift seed W x Div reduce hx
    ⟨t,ht⟩ prime (fun _ => top)

/-- The output certificate concerns the actual return and the
original target. The test itself is on its negative. -/
structure Selected (f : DenseMaskRow K s) {m : ℕ} (x : Trace K (n+1) m)
    (Div : ℕ → V) (t : ℕ) (a : AffineSupportFractionPacket K (n+1)) : Prop where
  legal : t < m+1
  vector : ∃ u, runFactorFreeRetained d D.zeta f (levels x (denseMaskDegree f)) (m+1) = some u ∧
    u.1 = t ∧ a = factorFreeSelectedCorrection f (levels x (denseMaskDegree f)) u
  original : ∃ g : Lˣ, correctionRowValue F (n+1) a.rows = (g : L) ∧
    divisor g = retainedPrincipalTarget D (m+1) Div Wt t ∧
    ∃ c : K, c ≠ 0 ∧ Algebra.norm (RatFunc K) (g : L) = coverConstant c
  maximal : ∀ j, t < j → j < m+1 → ¬ ∃ g : Lˣ, divisor g = retainedPrincipalTarget D (m+1) Div Wt j

set_option maxHeartbeats 1500000 in
theorem search_exact {m : ℕ} (f : DenseMaskRow K s) (hf : φ f = F)
    (shift : J → ℕ) (seed : Seed K (n+1)) (W : V) (x : Trace K (n+1) m)
    (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hx : AuthenticTrace D hs hq f shift m seed W x Div reduce)
    (prime : Nat.Prime (n+1)) (top : ∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn seed.packet.bank j) j) :
    (search f d D.zeta x = none ↔
      ∀ t < m+1, ¬ ∃ g : Lˣ, divisor g = retainedPrincipalTarget D (m+1) Div Wt t) ∧
    ∀ t a, search f d D.zeta x = some (t,a) → Selected D f x Div t a := by
  have H := runFactorFreeRetainedCorrection_exact D ρ hq hs.squarefree f hf
    (levels x (denseMaskDegree f)) (m+1) Div Wt (terminalInfinityDivisor_affine_zero _)
    (terminalInfinityDivisor_degree_zero _) reduce (fun t ht => hx.signed t (by omega))
    (levels_auth D hs hq f hf shift seed W x Div reduce hx prime top)
  refine ⟨H.1,?_⟩
  intro t a h
  obtain ⟨ht,hv,_,_,_,_,ho,hm⟩ := H.2 t a h
  exact ⟨ht,hv,ho,hm⟩

/-- The issued terminal section and original aggregate are retained on
the same chart. The numerical pack and top bank are exactly those read
by the deployed terminal seed consumer. -/
structure TerminalRead (f : DenseMaskRow K s) (A W : V)
    (seed : Seed K (n+1)) (g : Lˣ) : Prop where
  read : ∃ (a r e : ℕ) (left : J → DensePivotCancel.Rows K (n+1) a)
    (pkt : SignedOuterDenseNumerator.Packet K (n+1) r e)
    (out : SignedOuterReturnSheets.Next K (n+1) (TerminalReturnSeed.width r a s e+n*d)),
    SignedOuterDenseNumerator.value F pkt = (g : L) ∧
    TerminalReturnSeed.consume f d D.zeta (SignedOuterInfinityMerge.sheets A) pkt left = some out ∧
    seed = ⟨_,out⟩
  issued : ∃ (b : PreparedMergeBasis A) (sel : CoeffIndex
      (correctedIdealMeetWidth D ρ hq hs.squarefree (-preparedPrincipalFinite A) b
        (mergeInfinityRequirement A)) → K),
    runPreparedMergeIssued D ρ hq hs.squarefree A b = some (W,g,sel)
  pivot : ∀ j, ShiftPivot (fun i : J => i.val*d) (DensePivotIdeal.bankColumn seed.packet.bank j) j

variable [Fact (Nat.Prime (n+1))]

/-- Use the real lowest lifted divisor in the same trace and terminal
issuance; use stored signed corrections, not hypothetical new tests. -/
theorem initial_of_marked
    (f : DenseMaskRow K s) (seed : Seed K (n+1)) (W : V) (x : Trace K (n+1) m₀)
    (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hx : AuthenticTrace D hs hq f (fun i : J => i.val*d) m₀ seed W x Div reduce)
    (hsp : F.Splits) (hcap : 2 ≤ cap) (tr : Marked)
    (first : Rts → Lˣ)
    (hfirst : ∀ i : Rts, firstRamificationLift hs i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) =
      lam (tr.level 0 i) + divisor (first i))
    (hEdge : ∀ k < depth, ∀ i, tr.level k i =
      lam (tr.level (k+1) i) + divisor (tr.correction k i))
    (g : Lˣ) (terminal : TerminalRead D hs hq f (∑ i : Rts, tr.level depth i) W seed g) :
    ∃ u : Lˣ, divisor u = retainedPrincipalTarget D (m₀+1) Div Wt 0 := by
  obtain ⟨b,sel,hi⟩ := terminal.issued
  have hMerge := (runPreparedMergeIssued_read D ρ hq hs.squarefree _ b hi).2.1
  have hLift := taggedMarkedTrace_signed D hs (tr.level 0) first tr rfl hfirst hEdge
  have hm : cap-1 = depth+1 := by omega
  have hA : (∑ i : Rts, tr.level depth i) =
      ∑ i : Rts, markedLiftLevels D hs (fun j k => tr.level k j) i (cap-1) := by
    rw [hm]
    rfl
  have ht : Div (cap-1) =
      (∑ i : Rts, markedLiftLevels D hs (fun j k => tr.level k j) i (cap-1)) + divisor g := by
    rw [← hA,show cap-1 = m₀ by omega,hx.terminalDiv]
    exact hMerge
  rw [Nat.add_comm m₀ 1]
  exact ⟨_,liftedInitialPrincipalWitness D hs hsp _ _ hLift Div reduce
    (fun t ht => hx.signed t (by omega)) g ht⟩

set_option maxHeartbeats 1400000 in
theorem search_marked
    (f : DenseMaskRow K s) (hf : φ f = F) (seed : Seed K (n+1)) (W : V) (x : Trace K (n+1) m₀)
    (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (hx : AuthenticTrace D hs hq f (fun i : J => i.val*d) m₀ seed W x Div reduce)
    (hsp : F.Splits) (hcap : 2 ≤ cap) (tr : Marked)
    (first : Rts → Lˣ)
    (hfirst : ∀ i : Rts, firstRamificationLift hs i.val
      ((mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp i.property)) =
      lam (tr.level 0 i) + divisor (first i))
    (hEdge : ∀ k < depth, ∀ i, tr.level k i =
      lam (tr.level (k+1) i) + divisor (tr.correction k i))
    (g : Lˣ) (terminal : TerminalRead D hs hq f (∑ i : Rts, tr.level depth i) W seed g) :
    ∃ t a, search f d D.zeta x = some (t,a) ∧ Selected D f x Div t a := by
  have hInit := initial_of_marked D hs hq f seed W x Div reduce hx hsp hcap tr first hfirst hEdge g terminal
  have H := search_exact D hs hq f hf _ seed W x Div reduce hx Fact.out terminal.pivot
  have hn : search f d D.zeta x ≠ none := fun h => (H.1.mp h) 0 (Nat.succ_pos _) hInit
  obtain ⟨⟨t,a⟩,h⟩ := Option.ne_none_iff_exists'.mp hn
  exact ⟨t,a,h,H.2 t a h⟩

end
end Geometry
end PrimeFieldFactorization.RiemannRoch.SignedOuterNative
