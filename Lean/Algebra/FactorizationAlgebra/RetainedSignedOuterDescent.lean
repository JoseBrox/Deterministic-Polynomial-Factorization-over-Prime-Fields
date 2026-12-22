module

public import FactorizationAlgebra.RetainedTerminalReturnSeed
public import FactorizationAlgebra.RetainedIssuedOuterS2

/-! Descend from the actual terminal seed by the bounded numeric
signed outer operation. Both original banks and literal section
packets are stored, in level order, without a semantic basis provider. -/

@[expose] public section

open scoped Polynomial
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.SignedOuterDescent

variable {K : Type} [Field K] [DecidableEq K] {n s : ℕ}
local notation "J" => Fin (n+1)
local notation "φ" => denseCertificatePolynomial

structure Seed (K : Type) (q : ℕ) where
  width : ℕ
  packet : SignedOuterReturnSheets.Next K q width

structure Correction (K : Type) (q : ℕ) where
  numWidth : ℕ
  denWidth : ℕ
  packet : SignedOuterDenseNumerator.Packet K q numWidth denWidth

structure Trace (K : Type) (q m : ℕ) where
  levels : Vector (Seed K q) (m+1)
  corrections : Vector (Correction K q) m

def nextSeed (out : SignedOuterAdvance.Issued K (n+1)) : Seed K (n+1) :=
  ⟨out.bankWidth,out.next⟩

def edgePacket (out : SignedOuterAdvance.Issued K (n+1)) : Correction K (n+1) :=
  ⟨out.numWidth,out.denWidth,out.correction⟩

/-- Starting at level m, a successful run carries out exactly m
advances. The input of an edge is stored at t+1, the returned seed
at t, and its original numerator/denominator at edge t. -/
def descend (f : DenseMaskRow K s) (d : ℕ) (ζ : K) (shift : J → ℕ) :
    (m : ℕ) → Seed K (n+1) → Option (Trace K (n+1) m)
  | 0, seed => some ⟨#v[seed],#v[]⟩
  | m+1, seed =>
    (SignedOuterAdvance.advance f d ζ shift seed.packet).bind fun edge =>
      (descend f d ζ shift m (nextSeed edge)).map fun tail =>
        ⟨tail.levels.push seed,tail.corrections.push (edgePacket edge)⟩

/-- Read the original power-basis matrix, not a basis of a different
corrected ideal. The bank's outer indexing is column-first. -/
def finitePacket (x : Seed K (n+1)) : IssuedOuterFinitePacket K (n+1) :=
  ⟨x.width,fun i j k => SignedOuterSeed.rows x.packet.bank j i k⟩

/-- The external terminal infinity packet supplies W_*. It is not
the signed infinity vector of the terminal merge's representative. -/
def s2Level {m : ℕ} (x : Trace K (n+1) m) (t : Fin (m+1))
    (last : RetainedTerminalSheetPacket (n+1)) : RetainedFactorFreeLevel K (n+1) :=
  let seed := x.levels[t.val]
  issuedOuterS2NumericLevel (finitePacket seed) m t.val seed.packet.sheets.get last.sheets.get

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F (n+1)
local notation "V" => SplitCoverDivisor F (n+1)
local notation "ρ" => splitInfinity_primitive D
local notation "lam" => principalLambda (AddEquiv.toAddMonoidHom (coverPrincipalFinsuppDeck D))
local notation "divisor" => coverPrincipalFinsupp D

/-- The semantic observers are proof parameters, not input banks or
functions to evaluate inside the bounded descent. -/
structure AuthenticTrace (f : DenseMaskRow K s) (shift : J → ℕ) (m : ℕ)
    (start : Seed K (n+1)) (W : V) (x : Trace K (n+1) m)
    (Div : ℕ → V) (reduce : ℕ → Lˣ) : Prop where
  terminal : x.levels[m] = start
  terminalDiv : Div m = W
  authentic : ∀ t (ht : t ≤ m),
    SignedOuterAdvance.Authentic D hs hq (Div t) (x.levels[t]'(by omega)).packet
  pivotsBelow : ∀ t (ht : t < m) j, ShiftPivot shift
    (DensePivotIdeal.bankColumn (x.levels[t]'(by omega)).packet.bank j) j
  degreeBelow : ∀ t < m, splitCoverDivisorDegree (Div t) = 0
  correction : ∀ t (ht : t < m),
    SignedOuterDenseNumerator.value F (x.corrections[t]).packet = (reduce t : L)
  signed : ∀ t < m, Div t = lam (Div (t+1)) + divisor (reduce t)
  readout : ∀ t (ht : t < m), ∃ out : SignedOuterAdvance.Issued K (n+1),
    SignedOuterAdvance.advance f d D.zeta shift (x.levels[t+1]'(by omega)).packet = some out ∧
      x.levels[t]'(by omega) = nextSeed out ∧ x.corrections[t] = edgePacket out

set_option maxHeartbeats 2600000 in
/-- The bounded numeric caller reaches level zero. Its exact states
and correction packets give the signed edges on the actual named
chart; no supplied basis provider or regenerated section enters. -/
theorem descend_exact (prime : Nat.Prime (n+1)) (hsp : F.Splits)
    (f : DenseMaskRow K s) (hf : φ f = F) (shift : J → ℕ)
    (m : ℕ) (start : Seed K (n+1)) (W : V)
    (hstart : SignedOuterAdvance.Authentic D hs hq W start.packet) :
    ∃ (out : Trace K (n+1) m) (Div : ℕ → V) (reduce : ℕ → Lˣ),
      descend f d D.zeta shift m start = some out ∧
      AuthenticTrace D hs hq f shift m start W out Div reduce := by
  induction m generalizing start W with
  | zero =>
    let out : Trace K (n+1) 0 := ⟨#v[start],#v[]⟩
    refine ⟨out,fun _ => W,fun _ => 1,rfl,⟨rfl,rfl,?_,?_,?_,?_,?_,?_⟩⟩
    · intro t ht
      have h : t = 0 := by omega
      subst t
      exact hstart
    all_goals intro t ht; omega
  | succ m ih =>
    obtain ⟨edge,R,g,_,hAdvance,hValue,_,hR,hDegree,hAuth,hPiv⟩ :=
      SignedOuterAdvance.advance_exact D hs hq prime hsp f hf shift W start.packet hstart
    obtain ⟨tail,Div₀,reduce₀,hTail,H⟩ := ih (nextSeed edge) R hAuth
    let out : Trace K (n+1) (m+1) := ⟨tail.levels.push start,tail.corrections.push (edgePacket edge)⟩
    let Div (t : ℕ) := if t ≤ m then Div₀ t else W
    let reduce (t : ℕ) := if t = m then g else reduce₀ t
    have hrun : descend f d D.zeta shift (m+1) start = some out := by
      rw [descend,hAdvance,Option.bind_some,hTail,Option.map_some]
    have Lold (t : ℕ) (ht : t ≤ m) : out.levels[t]'(by omega) = tail.levels[t] :=
      Vector.getElem_push_lt (by omega)
    have Eold (t : ℕ) (ht : t < m) : out.corrections[t]'(by omega) = tail.corrections[t] :=
      Vector.getElem_push_lt ht
    have Lnew : out.levels[m+1] = start := Vector.getElem_push_eq
    have Enew : out.corrections[m] = edgePacket edge := Vector.getElem_push_eq
    refine ⟨out,Div,reduce,hrun,⟨Lnew,by simp [Div],?_,?_,?_,?_,?_,?_⟩⟩
    · intro t ht
      by_cases h : t ≤ m
      · rw [Lold t h,show Div t = Div₀ t by simp [Div,h]]
        exact H.authentic t h
      · have ht' : t = m+1 := by omega
        subst t
        rw [Lnew,show Div (m+1) = W by simp [Div]]
        exact hstart
    · intro t ht j
      rw [Lold t (by omega)]
      by_cases h : t < m
      · exact H.pivotsBelow t h j
      · have ht' : t = m := by omega
        subst t
        rw [H.terminal]
        exact hPiv j
    · intro t ht
      rw [show Div t = Div₀ t by simp [Div,show t ≤ m by omega]]
      by_cases h : t < m
      · exact H.degreeBelow t h
      · have ht' : t = m := by omega
        subst t
        rw [H.terminalDiv]
        exact hDegree
    · intro t ht
      by_cases h : t < m
      · rw [Eold t h,show reduce t = reduce₀ t by simp [reduce,show t ≠ m by omega]]
        exact H.correction t h
      · have ht' : t = m := by omega
        subst t
        rw [Enew,show reduce m = g by simp [reduce]]
        exact hValue
    · intro t ht
      by_cases h : t < m
      · simpa only [Div,reduce,ite_eq_left (show t ≤ m by omega),
          ite_eq_left (show t+1 ≤ m by omega),ite_eq_right (show t ≠ m by omega)] using H.signed t h
      · have ht' : t = m := by omega
        subst t
        rw [show Div m = R by simp [Div,H.terminalDiv],
          show Div (m+1) = W by simp [Div],show reduce m = g by simp [reduce]]
        exact hR
    · intro t ht
      by_cases h : t < m
      · rw [Lold (t+1) (by omega),Lold t (by omega),Eold t h]
        exact H.readout t h
      · have ht' : t = m := by omega
        subst t
        rw [Lnew,Lold m le_rfl,H.terminal,Enew]
        exact ⟨edge,hAdvance,rfl,rfl⟩

local notation "B" => CoverAffineIntegral F (n+1)
local notation "β" => affineMonomialBasis D.zeta ρ hq hs.squarefree

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
/-- The literal original bank is already a finite packet. Its
columns are not regenerated before the S2 coefficient read. -/
theorem finitePacket_exact (W : V) (seed : Seed K (n+1)) (shift : J → ℕ)
    (hAuth : SignedOuterAdvance.Authentic D hs hq W seed.packet)
    (hP : ∀ j, ShiftPivot shift (DensePivotIdeal.bankColumn seed.packet.bank j) j) :
    (finitePacket seed).Authentic D hq hs.squarefree W := by
  let G := DensePivotIdeal.bankColumn seed.packet.bank
  let I := effectiveAffineIdeal (roundedOrbitExponents W)
  have hspan : Submodule.span A (Set.range fun j => (β).equivFun.symm (G j)) =
      I.restrictScalars A := by
    simpa only [SignedOuterReturnBank.readColumn,SignedOuterSeed.rows_read] using hAuth.span
  have hDist : ShiftDistinct shift G := by
    intro i j k hi hj
    exact (shiftedPivot_unique shift _ (hP i) hi).trans (shiftedPivot_unique shift _ hj (hP j))
  obtain ⟨_,b,hb⟩ := DensePivotIdeal.ordered_basis D.zeta ρ hq hs.squarefree
    G shift I (effectiveAffineIdeal_ne_bot _) hDist hspan
  refine ⟨roundedOrbitExponents W,b,?_,fun p => (Int.toNat_of_nonneg (hAuth.finite_effective p)).symm⟩
  apply Matrix.ext
  intro i j
  unfold affineIdealMatrix
  simp only [LinearMap.toMatrix_apply,Submodule.subtype_apply,hb]
  change G j i = (β).equivFun ((β).equivFun.symm (G j)) i
  rw [LinearEquiv.apply_symm_apply]

/-- Exact early S2 coefficient and order ingress at a reached level.
Its W_* is the canonical external terminal divisor, not the terminal
merge's output. No S2 search or native result is asserted here. -/
theorem canonical_level_auth {m : ℕ} (f : DenseMaskRow K s) (shift : J → ℕ)
    (start : Seed K (n+1)) (W : V) (x : Trace K (n+1) m) (Div : ℕ → V) (reduce : ℕ → Lˣ)
    (h : AuthenticTrace D hs hq f shift m start W x Div reduce)
    (t : Fin (m+1)) (prime : Nat.Prime (n+1))
    (topPivot : t.val = m → ∀ j, ShiftPivot shift
      (DensePivotIdeal.bankColumn start.packet.bank j) j) :
    RetainedFactorFreeLevel.Authentic D ρ hq hs.squarefree
      (s2Level x t (buildRetainedTerminalSheetPacket (n+1) F.natDegree)) (Div t.val)
      (-(retainedPrincipalTarget D (m+1) Div (terminalInfinityDivisor F.natDegree) t.val)) := by
  let seed := x.levels[t.val]
  let last := buildRetainedTerminalSheetPacket (n+1) F.natDegree
  have ha := h.authentic t.val (by omega)
  have hpiv (j : J) : ShiftPivot shift (DensePivotIdeal.bankColumn seed.packet.bank j) j := by
    by_cases hm : t.val < m
    · exact h.pivotsBelow t.val hm j
    · have he : t.val = m := by omega
      have hSeed : seed = start := by
        dsimp only [seed]
        rw [show t = ⟨m,by omega⟩ from Fin.ext he,h.terminal]
      rw [hSeed]
      exact topPivot he j
  have hFin := finitePacket_exact D hs hq (Div t.val) seed shift ha hpiv
  have hLast : (infinityDivisorOfSheets last.sheets.get : V) = terminalInfinityDivisor F.natDegree :=
    retainedTerminalPacket_divisor F.natDegree prime
  let obs : PreparedOuterFiniteRows F (n+1) := ⟨⟨Div,reduce⟩,fun _ => finitePacket seed⟩
  have hReq := issuedOuterS2Levels_infinity D obs m last.sheets.get t.val
  change (issuedOuterS2NumericLevel (finitePacket seed) m t.val
      (fun i => Div t.val (.inr i)) last.sheets.get).req = _ at hReq
  have hSheets : seed.packet.sheets.get = (fun i => Div t.val (.inr i)) :=
    funext ha.sheets
  rw [← hSheets,hLast] at hReq
  have hOne : correctionRowValue F (n+1) (markedLevelOne (K := K) (q := n+1)).rows ≠ 0 :=
    markedLevelOne_value (F := F) (q := n+1) ▸ one_ne_zero
  exact ⟨hFin,hOne,hOne,hReq⟩

end
end PrimeFieldFactorization.RiemannRoch.SignedOuterDescent
