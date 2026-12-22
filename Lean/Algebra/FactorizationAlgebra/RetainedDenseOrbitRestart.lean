module

public import FactorizationAlgebra.RetainedDenseRefreshFinal
public import FactorizationAlgebra.RetainedUniformOrbitPrincipal

/-! Start a new orbit on the literal next marked basis, with no supplied
polynomial generator. At the final prefix read the monic full-orbit
word by dense gcd of the actual scalar rows. The last complementary
grade uses the reduced original ordered slots directly. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseOrbitRestart

variable {K : Type} [Field K] [DecidableEq K] {n s u m : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

def rowGcdOn (a : J → Fin u → K) (l : List J) : Fin u → K :=
  l.foldr (fun i z => denseMaskGcd (a i) z) (fun _ => 0)

theorem rowGcdOn_exact (a : J → Fin u → K) (l : List J) :
    φ (rowGcdOn a l) = l.toFinset.gcd (fun i => φ (a i)) := by
  induction l with
  | nil => simp [rowGcdOn, denseCertificatePolynomial]
  | cons j l ih =>
    rw [rowGcdOn,List.foldr_cons,denseMaskGcd_exact,List.toFinset_cons,Finset.gcd_insert,← ih]
    change normalize (EuclideanDomain.gcd (φ (a j)) (φ (rowGcdOn a l))) = _
    symm
    exact gcd_eq_normalize
      (EuclideanDomain.dvd_gcd (GCDMonoid.gcd_dvd_left _ _) (GCDMonoid.gcd_dvd_right _ _))
      (GCDMonoid.dvd_gcd (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))

/-- Use the actual occupied scalar rows, not proposed generator words. -/
def scalarWord (t : DensePivotRun.State K Q u) : Fin u → K :=
  rowGcdOn (fun i => DenseRefreshPivot.rows t i 0) (List.finRange Q)

theorem scalarWord_exact (t : DensePivotRun.State K Q u) :
    φ (scalarWord t) = Finset.univ.gcd (fun i => DensePivotIdeal.bankColumn t i 0) := by
  rw [scalarWord,rowGcdOn_exact]
  have h : (List.finRange Q).toFinset = Finset.univ := by ext i; simp
  rw [h]
  rfl

abbrev orbitWidth (u s d : ℕ) (n : ℕ) := DenseOrbitPrefix.width u s (n*d) n

structure Ready (K : Type) (q u v : ℕ) where
  selected : K
  inf : ℤ
  seed : DensePivotRun.State K q u
  g : Fin v → K

/-- Exactly the n successor products of the full orbit of the same
next ideal. The next preparation shares the original ordered basis,
the original mark and the exact computed infinity coefficient. -/
def prepare (f : Fin s → K) (ζ : K) (d : ℕ) (selected : K) (inf : ℤ)
    (seed : DensePivotRun.State K Q u) : Option (Ready K Q u (orbitWidth u s d n)) := do
  let .done t _ := DenseOrbitSlot.runPrefix f ζ (DenseRefreshPivot.rows seed)
    (fun i => i.val*d) (n*d) n | none
  pure ⟨selected,inf,seed,scalarWord t⟩

/-- Compose with the same marked completion, without a second basis,
unit, or infinity input. -/
def restart (f : Fin s → K) (ζ : K) (d : ℕ) (selected : K) (pre : DensePivotRun.State K Q u) :
    Option (Ready K Q (DenseRefreshFinal.width (DenseRefreshMarked.width u s) (fun i : J => i.val*d))
      (orbitWidth (DenseRefreshFinal.width (DenseRefreshMarked.width u s) (fun i : J => i.val*d)) s d n)) := do
  let (seed,_,inf) ← DenseRefreshFinal.finish f selected pre (fun i : J => i.val*d)
  prepare f ζ d selected inf seed

/-- Start grade n immediately from the original occupied seed,
with the shared qFg denominator. No seed reduction or product replay. -/
def seedGrade (hn : 1 < Q) (f : Fin s → K) (ζ : K) (d : ℕ)
    (p : Ready K Q u v) : DenseReducedGrades.Entries K Q :=
  DenseReducedGrades.entries hn f ζ (DenseComplementaryPacket.commonDen f p.g Q)
    d (-p.inf) (Fin.last n) p.seed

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
local instance orbitRestartDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

/-- The issued next divisor has its degree and finite positivity by
the actual lift formula; this requires no new solve or genuine root
query. A separate exact returned coefficient identifies its pole. -/
theorem issued_uniform (tp : Fin m → K) {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) (o : DenseN4Refresh.Output B L V)
    (hout : DenseN4Refresh.run D hs hq tp row t input = some o) :
    (∀ p : P, 0 ≤ o.next (.inl p)) ∧ splitCoverDivisorDegree o.next = 0 := by
  obtain ⟨_,_,_,_,_,hNext⟩ := DenseN4Refresh.run_parts D hs hq tp row t input o hout
  let ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
  let Z := postNormOrbitMaximum D (W-divisor o.unit)
  let pole := postNormLiftPole (splitCoverDivisorDegree Z) Q
  let M := postNormMark (q := Q) hs t.val ht
  let I := baseInfinityPullback D hq (splitInfinity_primitive D)
  let pad := (Q : ℤ)*pole-splitCoverDivisorDegree Z
  have he : o.next = Z + pad • M - pole • I := hNext
  have hp : 0 ≤ pad := by
    change 0 ≤ (Q : ℤ)*postNormLiftPole (splitCoverDivisorDegree Z) Q-splitCoverDivisorDegree Z
    have H : 0 ≤ (DenseN4Refresh.padding Z : ℤ) := by positivity
    rw [DenseN4Refresh.padding_exact Z] at H
    simpa only [Nat.cast_add,Nat.cast_one] using H
  constructor
  · intro p
    have hm : 0 ≤ M (.inl p) := by
      change 0 ≤ (Finsupp.single (.inl (markedAffineCenter hs t.val ht)) (1 : ℤ) : V) (.inl p)
      classical
      rw [Finsupp.single_apply]
      split <;> omega
    have hi : I (.inl p) = 0 := by simp [I,baseInfinityPullback_eq_all]
    rw [he,sub_apply,add_apply,smul_apply,smul_apply,hi,smul_zero,sub_zero,zsmul_eq_mul]
    exact add_nonneg (postNormOrbitMaximum_nonnegative D _ _) (mul_nonneg hp hm)
  · have hm : splitCoverDivisorDegree M = 1 :=
      postNormMark_degree D hq (splitInfinity_primitive D) hs t.val ht
    have hi : splitCoverDivisorDegree I = (Q : ℤ) :=
      baseInfinityPullback_degree D hq (splitInfinity_primitive D)
    rw [he,map_sub,map_add,map_zsmul,map_zsmul,hm,hi,zsmul_eq_mul,zsmul_eq_mul,mul_one]
    change splitCoverDivisorDegree Z + ((Q : ℤ)*pole-splitCoverDivisorDegree Z) - pole*(Q : ℤ) = 0
    ring

set_option maxHeartbeats 1500000 in
/-- The emitted dense word is monic, has the full orbit divisor and
has the exact orbit degree. The abstract invariant generator is used
only in this correctness proof, not in product or gcd computation. -/
theorem prepare_exact (f : Fin s → K) (hf : φ f = F) (hsp : F.Splits)
    (t : K) (inf : ℤ) (W : V)
    (hW : ∀ p : P, 0 ≤ W (.inl p)) (hd : splitCoverDivisorDegree W = 0)
    (hi : ∀ j : J, W (.inr j) = inf)
    (seed : DensePivotRun.State K Q u)
    (hspan : Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows seed i)) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars A) :
    ∃ p, prepare f D.zeta d t inf seed = some p ∧ p.selected = t ∧ p.inf = inf ∧ p.seed = seed ∧
      ∃ hg : (φ p.g).Monic,
        postNormPrefix D W Q = divisor (Units.mk0 (coverPolynomial F Q (φ p.g))
          (basePolynomial_map_ne_zero hg.ne_zero)) ∧
        ((φ p.g).natDegree : ℤ) = (Q : ℤ)*(-inf) := by
  let E := effectiveAffineIdeal (roundedOrbitExponents W)
  let a := DenseRefreshPivot.rows seed
  let shift (i : J) := i.val*d
  have hw (i : J) : shift i ≤ n*d := Nat.mul_le_mul_right d (by simpa using Nat.le_of_lt_succ i.isLt)
  obtain ⟨bank,cr,hRun,hBank,_⟩ := DenseOrbitPrefix.run_exact D hs hq f hf a shift (n*d) hw E W
    rfl hW hspan n
  have hFresh : DenseOrbitSlot.runPrefix f D.zeta a shift (n*d) n = .done bank cr := by
    rw [DenseOrbitSlot.prefix_exact,DenseOrbitCursor.prefix_exact (by omega),hRun]
  let col := fun i : J => dec (DenseRefreshPivot.rows bank i)
  have hc : Submodule.span A (Set.range col) = (carriedNormPrefixIdeal D E Q).restrictScalars A := hBank
  have hInf (j : J) : W (.inr j) = -(-inf) := by rw [neg_neg,hi]
  obtain ⟨hGamma,he,hDiv,hdeg⟩ := uniformReachedOrbit_rowZeroGcd_principal D hs hq hsp W (-inf) hW hInf hd E rfl col hc
  have hRead : φ (scalarWord bank) = Finset.univ.gcd (fun i => (β).coord 0 (col i)) := by
    rw [scalarWord_exact]
    congr 1
    funext i
    change DensePivotIdeal.bankColumn bank i 0 = (β).equivFun (col i) 0
    rw [show col i = (β).equivFun.symm (DensePivotIdeal.bankColumn bank i) from rfl,LinearEquiv.apply_symm_apply]
  have hmonic : (φ (scalarWord bank)).Monic := by
    rw [hRead,he]
    exact monic_normalize (uniformReachedOrbitPolynomial_ne_zero D hq W (-inf))
  let p : Ready K Q u (orbitWidth u s d n) := ⟨t,inf,seed,scalarWord bank⟩
  refine ⟨p,?_,rfl,rfl,rfl,hmonic,?_,hRead.symm ▸ hdeg⟩
  · simp [prepare,a,shift,hFresh,p]
  · have hU :
      (Units.mk0 (coverPolynomial F Q (φ (scalarWord bank))) (basePolynomial_map_ne_zero hmonic.ne_zero)) =
      Units.mk0 (coverPolynomial F Q (Finset.univ.gcd (fun i => (β).coord 0 (col i))))
        (basePolynomial_map_ne_zero hGamma) :=
      Units.ext (congrArg (coverPolynomial F Q) hRead)
    exact hDiv.trans (congrArg (divisor) hU).symm

/-- The first ready input comes from precisely the marked finishing
boundary, not from separately proposed source columns or a norm root. -/
theorem issued_ready (f : Fin s → K) (hf : φ f = F) (hsp : F.Splits)
    (tp : Fin m → K) {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) (o : DenseN4Refresh.Output B L V)
    (hout : DenseN4Refresh.run D hs hq tp row t input = some o)
    (pre : DensePivotRun.State K Q u) (cr : ℕ) (inf : ℤ)
    (bank : DensePivotRun.State K Q (DenseRefreshFinal.width (DenseRefreshMarked.width u s)
      (fun i : J => i.val*d)))
    (hFinish : DenseRefreshFinal.finish f t.val pre (fun i : J => i.val*d) = some (bank,cr,inf))
    (hspan : Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows bank i)) =
      (effectiveAffineIdeal (roundedOrbitExponents o.next)).restrictScalars A)
    (hi : ∀ j : J, o.next (.inr j) = inf) :
    ∃ p, restart f D.zeta d t.val pre = some p ∧ p.selected = t.val ∧ p.inf = inf ∧ p.seed = bank ∧
      ∃ hg : (φ p.g).Monic,
        postNormPrefix D o.next Q = divisor (Units.mk0 (coverPolynomial F Q (φ p.g))
          (basePolynomial_map_ne_zero hg.ne_zero)) ∧
        ((φ p.g).natDegree : ℤ) = (Q : ℤ)*(-inf) := by
  obtain ⟨hW,hd⟩ := issued_uniform D hs hq tp row t input o hout
  obtain ⟨p,hPrep,hSel,hInf,hSeed,hg,hDiv,hdeg⟩ :=
    prepare_exact D hs hq f hf hsp t.val inf o.next hW hd hi bank hspan
  exact ⟨p,by simp [restart,hFinish,hPrep],hSel,hInf,hSeed,hg,hDiv,hdeg⟩

/-- The immediate complementary grade has exact denominator, entire
finite lattice, and normalized infinity data in the same seed order. -/
theorem seedGrade_exact (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F) (hsp : F.Splits)
    (p : Ready K Q u v) (W : V) (hW : ∀ q : P, 0 ≤ W (.inl q))
    (hd : splitCoverDivisorDegree W = 0) (hi : ∀ j : J, W (.inr j) = p.inf)
    (hg : (φ p.g).Monic)
    (hgDiv : postNormPrefix D W Q = divisor (Units.mk0 (coverPolynomial F Q (φ p.g))
      (basePolynomial_map_ne_zero hg.ne_zero)))
    (hspan : Submodule.span A (Set.range fun i => dec (DenseRefreshPivot.rows p.seed i)) =
      (effectiveAffineIdeal (roundedOrbitExponents W)).restrictScalars A)
    (hpiv : ∀ i : J, ShiftPivot (fun j : J => j.val*d) (DensePivotIdeal.bankColumn p.seed i) i) :
    let b := Fin.last n
    let e := fun i : J => (seedGrade hn f D.zeta d p)[i.val]
    let c := fun i => denseMarkedBranchValue (F := F) (e i).1
    let w := fun j : J => postNormPrefix D W b.val (.inr j)
    (∀ i, φ (e i).1.den = C ((Q : ℕ) : K)*(F*φ p.g) ∧
      (∀ q : P, normFiniteRequirement D W hs b.val q ≤ coverAffinePrincipalCoeff F Q (c i) q) ∧
      normInfinityHeight D w (c i) = -((e i).2 : ℤ) ∧ (e i).2 ≤ n*d) ∧
    (∀ z : L, (z = 0 ∨ ∀ q : P, normFiniteRequirement D W hs b.val q ≤ coverAffinePrincipalCoeff F Q z q) ↔
      ∃! a : J → A, z = ∑ i : J, (algebraMap A (RatFunc K) (a i)) • c i) ∧
    LinearIndependent K (fun i : J => normInfinityLead D w (c i)) := by
  dsimp only
  let b := Fin.last n
  let E := effectiveAffineIdeal (roundedOrbitExponents W)
  let G := DensePivotIdeal.bankColumn p.seed
  let sh (i : J) := i.val*d
  let Jb := carriedNormPrefixIdeal D E (Q-b.val)
  have he : Jb = E := by
    change carriedNormPrefixIdeal D E (Q-b.val) = E
    rw [show Q-b.val = 1 by simp [b],DenseOrbitPrefix.first_ideal]
  have hdistinct : ShiftDistinct sh G := by
    intro i j k hi' hj'
    exact (shiftedPivot_unique sh (G i) (hpiv i) hi').trans (shiftedPivot_unique sh (G j) (hpiv j) hj').symm
  have H : Submodule.span A (Set.range fun i => (β).equivFun.symm (G i)) = Jb.restrictScalars A := by
    rw [he]
    exact hspan
  obtain ⟨_,basis,hB⟩ := DensePivotIdeal.ordered_basis D.zeta (splitInfinity_primitive D) hq hs.squarefree
    G sh Jb (he.symm ▸ effectiveAffineIdeal_ne_bot _) hdistinct H
  have ha (i : J) : (β).equivFun (basis i).val = G i := by
    rw [hB,LinearEquiv.apply_symm_apply]
  have hPivot (i : J) : ShiftPivot sh ((β).equivFun (basis i).val) i := by rw [ha]; exact hpiv i
  have hval (i : J) : denseMarkedBranchValue (F := F) ((seedGrade hn f D.zeta d p)[i.val]).1 =
      complementaryNormColumn D (φ p.g) b (basis i).val := by
    rw [hB]
    simpa only [seedGrade,DenseReducedGrades.entries,Vector.getElem_ofFn] using
      DenseComplementaryPacket.packet_value D hs hq hn f hf p.g p.seed b i
  have hwidth (i : J) : ((seedGrade hn f D.zeta d p)[i.val]).2 =
      ((n : ℤ)*d+((Q-b.val : ℕ) : ℤ)*(-p.inf)-(infinityHeight d ((β).equivFun (basis i).val) : ℤ)).toNat := by
    rw [ha]
    simp only [seedGrade,DenseReducedGrades.entries,Vector.getElem_ofFn,DenseReducedGrades.width,
      DenseReducedSeed.height_exact _ _ _ (hpiv i),b,G]
  have Finite := complementaryNormBasis_exact D hs hq hsp E W rfl hW (φ p.g) hg.ne_zero hgDiv b basis
  have Infinity := complementaryNormReducedWidth_exact D hs hq hsp E W (-p.inf) rfl hW
    (fun j => by simpa only [neg_neg] using hi j) hd (φ p.g) hg hgDiv b basis id hPivot Function.injective_id
  dsimp only at Finite Infinity
  refine ⟨?_,?_,?_⟩
  · intro i
    refine ⟨?_,?_,?_,?_⟩
    · let den := DenseComplementaryPacket.commonDen f p.g Q
      have HE : (seedGrade hn f D.zeta d p)[i.val] =
          (DenseComplementaryPacket.packet hn f D.zeta den p.seed b i,
            DenseReducedGrades.width p.seed d (-p.inf) b i) := by
        simp only [seedGrade,DenseReducedGrades.entries,Vector.getElem_ofFn,den,b]
      rw [HE]
      change φ (DenseComplementaryPacket.commonDen f p.g Q) = _
      rw [DenseComplementaryPacket.commonDen_exact,hf]
    · rw [hval]
      exact Finite.1 i
    · rw [hval,hwidth]
      exact (Infinity.1 i).1
    · rw [hwidth]
      exact (Infinity.1 i).2.1
  · intro z
    simp_rw [hval]
    exact Finite.2 z
  · simp_rw [hval]
    exact Infinity.2

end
end PrimeFieldFactorization.RiemannRoch.DenseOrbitRestart
