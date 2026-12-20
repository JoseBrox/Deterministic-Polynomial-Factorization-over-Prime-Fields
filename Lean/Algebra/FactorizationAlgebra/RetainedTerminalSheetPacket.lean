module

public import FactorizationAlgebra.RetainedRootedCorrection
import all FactorizationAlgebra.RetainedTerminalInfinity

/-! Materialized terminal-sheet and rooted-correction inputs, without a
separate sheet, chain length, correction order, or factorization of n. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

/-- Only repeat exact division by the given q. The guards handle n=0
and q≤1 without recursion, even before primality is assumed in proofs. -/
def retainedSplitDegree (q n : ℕ) : ℕ × ℕ :=
  if h : 1<q ∧ n≠0 ∧ q∣n then
    let r := retainedSplitDegree q (n/q)
    (r.1+1,r.2)
  else (0,n)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h.2.1) h.1

theorem retainedSplitDegree_eq (q n : ℕ) (hp : q.Prime) :
    retainedSplitDegree q n = (n.factorization q, n/q^(n.factorization q)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [retainedSplitDegree]
    by_cases hn : n=0
    · simp [hn]
    by_cases hd : q∣n
    · rw [dite_eq_left ⟨hp.one_lt,hn,hd⟩,ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt)]
      have hq : n/q ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hp.pos).ne'
      have hval : n.factorization q = (n/q).factorization q+1 := by
        conv_lhs => rw [← Nat.mul_div_cancel' hd]
        rw [Nat.factorization_mul hp.ne_zero hq,add_apply,Nat.Prime.factorization_self hp,add_comm]
      rw [hval,pow_succ',← Nat.div_div_eq_div_mul]
    · rw [dite_eq_right (fun h => hd h.2.2),Nat.factorization_eq_zero_of_not_dvd hd,pow_zero,Nat.div_one]

variable {q : ℕ}

private theorem terminalGetOfFn {α : Type*} {n : ℕ} (f : Fin n → α) :
    (Vector.ofFn f).get=f := funext (fun i => Vector.getElem_ofFn i.isLt)

def retainedTerminalPacketPrefix [NeZero q] (v : Vector ℤ q) : ℕ → Vector ℤ q
  | 0 => Vector.ofFn fun _ => 0
  | j+1 =>
    let p := retainedTerminalPacketPrefix v j
    Vector.ofFn fun i => v.get i + p.get ((finRotate q).symm i)

theorem retainedTerminalPacketPrefix_eq [NeZero q] (v : Vector ℤ q) (j : ℕ) :
    (retainedTerminalPacketPrefix v j).get = terminalSheetPrefix q j v.get := by
  induction j with
  | zero => rw [retainedTerminalPacketPrefix,terminalGetOfFn,terminalSheetPrefix]; rfl
  | succ j ih =>
    rw [retainedTerminalPacketPrefix,terminalGetOfFn]
    funext i
    change v.get i + (retainedTerminalPacketPrefix v j).get ((finRotate q).symm i) =
      v.get i + terminalSheetPrefix q j v.get ((finRotate q).symm i)
    rw [ih]

def retainedTerminalPacketCyclotomic [NeZero q] (v : Vector ℤ q) : ℕ → Vector ℤ q
  | 0 => v
  | j+1 => retainedTerminalPacketPrefix (retainedTerminalPacketCyclotomic v j) (j+1)

theorem retainedTerminalPacketCyclotomic_eq [NeZero q] (v : Vector ℤ q) (j : ℕ) :
    (retainedTerminalPacketCyclotomic v j).get = terminalSheetCyclotomic q j v.get := by
  induction j with
  | zero => rfl
  | succ j ih => rw [retainedTerminalPacketCyclotomic,retainedTerminalPacketPrefix_eq,ih,terminalSheetCyclotomic]

def retainedTerminalPacketPower [NeZero q] (seed : Vector ℤ q) : ℕ → Vector ℤ q
  | 0 => seed
  | j+1 => retainedTerminalPacketCyclotomic (retainedTerminalPacketPower seed j) (q-1)

theorem retainedTerminalPacketPower_eq [NeZero q] (seed : Vector ℤ q) (j : ℕ) :
    (retainedTerminalPacketPower seed j).get = (terminalSheetCyclotomic q (q-1))^[j] seed.get := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [retainedTerminalPacketPower,retainedTerminalPacketCyclotomic_eq,ih,Function.iterate_succ_apply']

/-- Orientation is the same inverse-permutation read as the
original completed local chart, not an arbitrary cyclic labelling. -/
def retainedTerminalPacketSeed (q : ℕ) [NeZero q] : Vector ℤ q :=
  Vector.ofFn fun i => (if (finRotate q).symm i=0 then (1:ℤ) else 0) - (if i=0 then 1 else 0)

theorem retainedTerminalPacketSeed_eq (q : ℕ) [NeZero q] :
    (retainedTerminalPacketSeed q).get = terminalCycleSeed q := by
  rw [retainedTerminalPacketSeed,terminalGetOfFn]
  rfl

structure RetainedTerminalSheetPacket (q : ℕ) where
  valuation : ℕ
  cofactor : ℕ
  sheets : Vector ℤ q

def RetainedTerminalSheetPacket.levels (p : RetainedTerminalSheetPacket q) : ℕ :=
  1+(q-1)*p.valuation

def buildRetainedTerminalSheetPacket (q n : ℕ) [NeZero q] : RetainedTerminalSheetPacket q :=
  let r := retainedSplitDegree q n
  let v := retainedTerminalPacketPower (retainedTerminalPacketSeed q) r.1
  ⟨r.1,r.2,Vector.ofFn fun i => (r.2 : ℤ)*v.get i⟩

theorem buildRetainedTerminalSheetPacket_exact (q n : ℕ) [NeZero q] (hp : q.Prime) :
    let p := buildRetainedTerminalSheetPacket q n
    p.levels=1+(q-1)*n.factorization q ∧
      p.cofactor=n/q^(n.factorization q) ∧ p.sheets.get=terminalSheetVector q n := by
  dsimp only [buildRetainedTerminalSheetPacket,RetainedTerminalSheetPacket.levels]
  rw [retainedSplitDegree_eq q n hp]
  refine ⟨rfl,rfl,?_⟩
  rw [terminalGetOfFn,terminalSheetVector]
  have H := retainedTerminalPacketPower_eq (retainedTerminalPacketSeed q) (n.factorization q)
  rw [retainedTerminalPacketSeed_eq] at H
  funext i
  rw [Pi.smul_apply,nsmul_eq_mul,congrFun H i]

def retainedTerminalPacketChain [NeZero q] (v : Vector ℤ q) : ℕ → Vector ℤ q
  | 0 => v
  | k+1 =>
    let r := retainedTerminalPacketChain v k
    Vector.ofFn fun i => r.get i-r.get ((finRotate q).symm i)

theorem retainedTerminalPacketChain_eq [NeZero q] (v : Vector ℤ q) (k : ℕ) :
    (retainedTerminalPacketChain v k).get = (markedSheetLambda^[k]) v.get := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [retainedTerminalPacketChain,terminalGetOfFn,Function.iterate_succ_apply']
    funext i
    exact congrArg (fun r : Fin q → ℤ => markedSheetLambda r i) ih

/-- Store the exact remaining signed constraints once. C and B
do not appear in the normalized row; they are restored separately. -/
def retainedTerminalNormalizedPacket [NeZero q] (p : RetainedTerminalSheetPacket q)
    (t : ℕ) (inf : Fin q → ℤ) : Vector ℤ q :=
  let r := retainedTerminalPacketChain p.sheets (p.levels-1-t)
  Vector.ofFn fun i => r.get i - markedSheetLambda inf i

theorem retainedTerminalNormalizedPacket_eq [NeZero q] (p : RetainedTerminalSheetPacket q)
    (t : ℕ) (inf : Fin q → ℤ) :
    (retainedTerminalNormalizedPacket p t inf).get =
      fun i => markedSheetChain p.levels p.sheets.get t i-markedSheetLambda inf i := by
  simp only [retainedTerminalNormalizedPacket,terminalGetOfFn,retainedTerminalPacketChain_eq,markedSheetChain]

section Rooted

variable {K : Type} [Field K] [DecidableEq K] [NeZero q]

/-- Observable rooted level on the actual terminal vector. The packet
constructor pays for computing its own level count, terminal row and
the two actual declared correction orders. -/
def rootedTerminalMergedLevel (l : List (K × ℕ)) (d n t : ℕ)
    (inf : Fin q → ℤ) (C B : RootedCorrectionData K q) : RetainedFactorFreeLevel K q :=
  let p := buildRetainedTerminalSheetPacket q n
  let a := retainedTerminalNormalizedPacket p t inf
  let r := Vector.ofFn fun j : Fin q => C.infinityOrder d - B.infinityOrder d + a.get j
  ⟨⟨mergedMarkWidth l,denseMergedMarkBasis l,C.packet,B.packet⟩,r.get⟩

omit [DecidableEq K] in
theorem rootedTerminalMergedLevel_eq (l : List (K × ℕ)) (d n t : ℕ)
    (inf : Fin q → ℤ) (C B : RootedCorrectionData K q) (hp : q.Prime) :
    rootedTerminalMergedLevel l d n t inf C B =
      rootedMergedMarkLevel l d (1+(q-1)*n.factorization q) t inf (terminalSheetVector q n) C B := by
  unfold rootedTerminalMergedLevel rootedMergedMarkLevel mergedMarkLevelPacket
  dsimp only
  rw [terminalGetOfFn,retainedTerminalNormalizedPacket_eq,
    (buildRetainedTerminalSheetPacket_exact q n hp).1,
    (buildRetainedTerminalSheetPacket_exact q n hp).2.2]
  congr 1
  funext j
  ring

end Rooted

section Actual

noncomputable section
variable {K : Type} [Field K] [DecidableEq K] [NeZero q]
variable {F : K[X]} {d : ℕ} [Fact (Irreducible (coverKummerPolynomial F q))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
  [IsGalois (RatFunc K) (CoverFunctionField F q)] [Fact (Irreducible (coverKummerPolynomial F q))] in
theorem retainedTerminalPacket_divisor (n : ℕ) (hp : q.Prime) :
    (infinityDivisorOfSheets (buildRetainedTerminalSheetPacket q n).sheets.get : SplitCoverDivisor F q) =
      terminalInfinityDivisor n := by
  apply Finsupp.ext
  rintro (p | j)
  · rw [infinityDivisorOfSheets_affine,terminalInfinityDivisor_affine_zero]
  · rw [infinityDivisorOfSheets_infinity,terminalInfinityDivisor_inr,(buildRetainedTerminalSheetPacket_exact q n hp).2.2]

variable (D : SplitKummerInfinityData F q d) (hz : IsPrimitiveRoot D.zeta q)
variable (hq : (q : K) ≠ 0) (hsep : F.Separable)

theorem rootedTerminalMergedLevel_auth (l : List (K × ℕ))
    (hroot : ∀ a ∈ l, F.IsRoot a.1) (hnd : (l.map Prod.fst).Nodup)
    (n t : ℕ) (inf : Fin q → ℤ) (C B : ℕ → RootedCorrectionData K q)
    (Div : ℕ → SplitCoverDivisor F q) (hDiv : Div t=mergedMarkDivisor hsep l hroot inf)
    (hp : q.Prime) :
    RetainedFactorFreeLevel.Authentic D hz hq hsep.squarefree
      (rootedTerminalMergedLevel l d n t inf (C t) (B t)) (Div t)
      (preparedS2Target D (retainedPrincipalTarget D (1+(q-1)*n.factorization q) Div
        (terminalInfinityDivisor n))
        (fun i => factorFreePacketUnit (F := F) (C i).packet)
        (fun i => factorFreePacketUnit (F := F) (B i).packet) t) := by
  rw [rootedTerminalMergedLevel_eq _ _ _ _ _ _ _ hp]
  have h := rootedMergedMarkLevel_auth D hz hq hsep l hroot hnd
    (1+(q-1)*n.factorization q) t inf (terminalSheetVector q n) C B Div hDiv
  have he := retainedTerminalPacket_divisor (F := F) n hp
  rw [(buildRetainedTerminalSheetPacket_exact q n hp).2.2] at he
  rwa [he] at h

end
end Actual
end PrimeFieldFactorization.RiemannRoch
