module

public import FactorizationAlgebra.RetainedFirstCertifiedReceive
public import FactorizationAlgebra.RetainedPrimaryFirstOwners
public import FactorizationAlgebra.RetainedPrimaryAnchoredDrive
public import FactorizationAlgebra.RetainedIssuedPowerPreflight
public import FactorizationAlgebra.RetainedPrimaryPacket
public import FactorizationAlgebra.RetainedPrimaryPointwiseLive
public import FactorizationAlgebra.RetainedPrimaryTerminal

/-! Use the literal owner-free first normalization and original selected
receiver on the primary tower. Only its actual sealed banks can open the
existing scheduled next window; a first stop or refusal cannot do so. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.PrimaryPairWindow

noncomputable section

open PrimaryWindowChart (Coeff chart source tower nativeWord nativeWord_exact)
open MountedOwnerLoop (Banks Chart Stop)
variable {p n d s m : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
local notation "Q" => (n+1)
local notation "K₂" => PrimaryFirstWindow.Coefficient A
local notation "K₃" => Coeff A 3
local notation "φ" => denseCertificatePolynomial
local instance primaryPairOldEq : DecidableEq K₂ := Classical.decEq _
local instance primaryPairOldFintype : Fintype (PrimaryFirstWindow.Coefficient A) :=
  Fintype.ofFinite _

variable (f : DenseMaskRow (ZMod p) s) (tp : Fin m → K₀) (start : Fin m)
variable (hE : 1 < orderOf (p : ZMod (n+1)))
variable (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) (n+1))
variable (nextPort : RetainedScalarRootPort (Coeff A 3) (n+1))

/-- The actual old chart with the exact configured first native phase.
The successor has its own existing root port, not a copied phase. -/
def firstChart : Chart K₂ n s m :=
  PrimaryFirstOwners.callback A tp (FirstPairAssembly.compatiblePolicy Fact.out hE fallback) (nativeWord A 2 f) start

def nextChart : Chart K₃ n s m := PrimaryAnchoredDrive.ctx A 2 f tp start nextPort

/-- Size of the literal first coefficient field, obtained from its
existing prescribed rank, not from an extra table or enumeration. -/
def cardWord (p n : ℕ) : ℕ := p ^ LevelPairWindow.windowDegree p (n+1) 2

theorem cardWord_exact : cardWord p n = Fintype.card K₂ := by
  have h := Module.card_eq_pow_finrank (K := ZMod p) (V := K₂)
  have hRank : Module.finrank (ZMod p) K₂ = LevelPairWindow.windowDegree p Q 2 :=
    PrimaryWindowChart.field_rank A 2
  rw [ZMod.card,hRank] at h
  exact h.symm

abbrev Reached (c : Chart K₃ n s m) :=
  Σ pre : Fin m → PrimaryReachedDrive.Slot K₃ n s m,
    MountedOwnerSeal.Reply K₃ n s m c.d c.F (fun i => (pre i).2)

/-- `none` outside this value is first refusal. A refused later
window is recorded with its real old bank, and is not a split. -/
abbrev Result := Stop K₂ ⊕ (Banks K₂ n s m × Option (Reached A (nextChart A f tp start nextPort)))

/-- The actual retained bank is passed to the existing cap-aware
scheduled window, using the literal scalar map supplied by the tower. -/
def after (r : MountedOwnerLoop.Reply K₂ n s m) : Result A f tp start nextPort :=
  match r with
  | .inl stop => .inl stop
  | .inr bank => .inr (bank,PrimaryReachedDrive.driveWindow (tower A 2) (nextChart A f tp start nextPort) bank)

def afterAtDegree (ρ : ℕ) (r : MountedOwnerLoop.Reply K₂ n s m) :
    Result A f tp start nextPort :=
  match r with
  | .inl stop => .inl stop
  | .inr bank => .inr (bank,PrimaryReachedDrive.driveWindowAtCap (tower A 2)
      (nextChart A f tp start nextPort) bank ((Q-1)*ρ.factorization Q+1))

/-- The measured degree is shared by the first solve and, only on
continuation, by the next field's cap. -/
def run : Option (Result A f tp start nextPort) :=
  let c₀ := firstChart A f tp start hE fallback
  let ρ := denseMaskDegree c₀.cover
  (FirstPairReceive.runAtDegree c₀ p (cardWord p n) ρ).map
    (afterAtDegree A f tp start nextPort ρ)

theorem firstIngressAt (hf : φ f = A.original.source) (ρ : ℕ)
    (hρ : ρ = (firstChart A f tp start hE fallback).F.natDegree) :
    FirstPairReceive.GradeZeroIngress (firstChart A f tp start hE fallback)
      (cardWord p n) ρ := by
  let c := firstChart A f tp start hE fallback
  have hc : φ c.cover = c.F := nativeWord_exact A 2 f hf
  have hd : 1 < c.F.natDegree := by
    change 1 < (source A 2).natDegree
    rw [PrimaryWindowChart.degree A 2]
    exact lt_of_lt_of_le (Fact.out : Nat.Prime Q).one_lt
      (Nat.le_mul_of_pos_right _ A.original.degree_pos)
  exact ⟨hc,(PrimaryFirstWindow.chart A).monic,PrimaryFirstWindow.splits A,
    PrimaryFirstWindow.separable A,hd,hρ,cardWord_exact A⟩

theorem firstIngress (hf : φ f = A.original.source) :
    FirstPairReceive.GradeZeroIngress (firstChart A f tp start hE fallback)
      (cardWord p n) (denseMaskDegree (firstChart A f tp start hE fallback).cover) := by
  apply firstIngressAt A f tp start hE fallback hf
  rw [denseMaskDegree_exact]
  rw [show φ (firstChart A f tp start hE fallback).cover = (firstChart A f tp start hE fallback).F from nativeWord_exact A 2 f hf]

theorem firstIngress_scheduled (hf : φ f = A.original.source) :
    FirstPairReceive.GradeZeroIngress (firstChart A f tp start hE fallback)
      (cardWord p n) (Q*d) :=
  firstIngressAt A f tp start hE fallback hf _ (PrimaryWindowChart.degree A 2).symm

/-- On the certified first cover, the schedule supplies the degree used
by the first receive and its continuation; no dense degree scan is needed. -/
def runCertified (hf : φ f = A.original.source) : Option (Result A f tp start nextPort) :=
  let c₀ := firstChart A f tp start hE fallback
  let ρ := Q*d
  (FirstPairReceive.runGradeZeroAtDegree c₀ p (cardWord p n) ρ
    (firstIngress_scheduled A f tp start hE fallback hf)).map (afterAtDegree A f tp start nextPort ρ)

theorem runCertified_eq (hf : φ f = A.original.source) :
    runCertified A f tp start hE fallback nextPort hf =
      run A f tp start hE fallback nextPort := by
  have E : denseMaskDegree (firstChart A f tp start hE fallback).cover = Q*d :=
    (firstIngress A f tp start hE fallback hf).width.trans (PrimaryWindowChart.degree A 2)
  simp only [runCertified,run,FirstPairReceive.runGradeZeroAtDegree_eq,E]

/-- The injected coefficient word has exactly the same degree, even
without a successful owner run or a well-formed-input assumption. -/
theorem run_reuses_degree :
    run A f tp start hE fallback nextPort =
      (FirstPairReceive.run (firstChart A f tp start hE fallback) p (cardWord p n)).map
        (after A f tp start nextPort) := by
  let c₀ := firstChart A f tp start hE fallback
  let c₁ := nextChart A f tp start nextPort
  have hCap : PrimaryReachedDrive.windowCap (tower A 2) c₁.cover =
      (Q-1)*(denseMaskDegree c₀.cover).factorization Q+1 := by
    calc
      _ = (Q-1)*(φ c₁.cover).natDegree.factorization Q+1 :=
        PrimaryReachedDrive.windowCap_exact (tower A 2) c₁.cover
      _ = _ := by
        change (Q-1)*(φ (nativeWord A 3 f)).natDegree.factorization Q+1 =
          (Q-1)*(denseMaskDegree (nativeWord A 2 f)).factorization Q+1
        let e : K₂ →+* K₃ := PrimaryReachedOwner.scalar (tower A 2)
        have hw : FinishedFieldHandoff.mapWord e (nativeWord A 2 f) = nativeWord A 3 f :=
          PrimaryWindowChart.nativeWord_step A 2 f
        have hd : (φ (nativeWord A 3 f)).natDegree = (φ (nativeWord A 2 f)).natDegree := calc
          _ = (φ (FinishedFieldHandoff.mapWord e (nativeWord A 2 f))).natDegree :=
            congrArg (fun w : DenseMaskRow K₃ s => (φ w).natDegree) hw.symm
          _ = ((φ (nativeWord A 2 f)).map e).natDegree :=
            congrArg Polynomial.natDegree (FinishedFieldHandoff.word_polynomial e (nativeWord A 2 f))
          _ = _ := Polynomial.natDegree_map_eq_of_injective e.injective (φ (nativeWord A 2 f))
        rw [hd,denseMaskDegree_exact]

  change (FirstPairReceive.run c₀ p (cardWord p n)).map
    (fun (r : MountedOwnerLoop.Reply K₂ n s m) => match r with
      | .inl stop => Sum.inl stop
      | .inr bank => Sum.inr (bank, PrimaryReachedDrive.driveWindowAtCap (tower A 2) c₁ bank
        ((Q-1)*(denseMaskDegree c₀.cover).factorization Q+1))) =
      (FirstPairReceive.run c₀ p (cardWord p n)).map (after A f tp start nextPort)
  rw [← hCap]
  rfl

/-- The sealed first chart already certifies a degree greater than
one. Its nonzero leading coefficient must fit in the original word. -/
theorem firstIngress_word_width {c : Chart K₂ n s m} {cardK d₀ : ℕ}
    (I : FirstPairReceive.GradeZeroIngress c cardK d₀) : 1 < s := by
  have H := denseCertificatePolynomial_coeff c.cover c.F.natDegree
  rw [I.cover,coeff_natDegree,I.monic.leadingCoeff] at H
  have hFit : c.F.natDegree < s := by
    by_contra ht
    exact one_ne_zero (H.trans (by simp [denseCertificateRead,ht]))
  have hD : 1 < c.F.natDegree := I.degree
  omega

set_option maxHeartbeats 1300000 in
/-- Remove the old first frame build from execution while preserving
the identical original first observation. Its existence proof uses
the already established first-window theorem on this same tower. -/
theorem first_exact (hf : φ f = A.original.source)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j))) :
    FirstPairReceive.run (firstChart A f tp start hE fallback) p (cardWord p n) =
      MountedOwnerLoop.first (firstChart A f tp start hE fallback) := by
  let pol := FirstPairAssembly.compatiblePolicy (Fact.out : Nat.Prime Q) hE fallback
  let c := firstChart A f tp start hE fallback
  let f₂ : DenseMaskRow K₂ s := nativeWord A 2 f
  let I := firstIngress A f tp start hE fallback hf
  have hw := firstIngress_word_width A I
  obtain ⟨inputs,hPrepared,_⟩ := PrimaryFirstOwners.prepare_first A tp pol f₂ I.cover hw hprod start
  exact FirstPairReceive.run_exact c _ I.card I.cover hw I.monic
    I.separable I.degree Fact.out hE fallback rfl
    (PrimaryFirstOwners.owner_product A tp hprod) (algebraMap (ZMod p) K₂) rfl A.original.splits
    inputs hPrepared

/-- The same immutable first reply controls the same existing next
scheduled computation; no first solve is repeated even when it fails. -/
theorem run_exact (hf : φ f = A.original.source)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j))) :
    run A f tp start hE fallback nextPort =
      (MountedOwnerLoop.first (firstChart A f tp start hE fallback)).map
        (after A f tp start nextPort) := by
  rw [run_reuses_degree A f tp start hE fallback nextPort, first_exact A f tp start hE fallback hf hprod]

/-- In a continued result the bank was literally returned by the first
seal and retains cover, deck, degree and original selected marks. The
following option is exactly the existing scheduled observation of it. -/
theorem continued_exact (hf : φ f = A.original.source)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (bank : Banks K₂ n s m) (r : Option (Reached A (nextChart A f tp start nextPort))) :
    run A f tp start hE fallback nextPort = some (.inr (bank,r)) ↔
      MountedOwnerLoop.first (firstChart A f tp start hE fallback) = some (.inr bank) ∧
      r = PrimaryReachedDrive.driveWindow (tower A 2) (nextChart A f tp start nextPort) bank ∧
      PrimaryAnchoredDrive.Anchored (nativeWord A 2 f) (chart A 2).zeta d (PrimaryFirstOwners.owner A tp) bank := by
  rw [run_exact A f tp start hE fallback nextPort hf hprod]
  constructor
  · intro h
    obtain ⟨r₀,h₀,he⟩ := Option.map_eq_some_iff.mp h
    cases r₀ with
    | inl stop => cases he
    | inr b =>
      obtain ⟨hb,hr⟩ := Prod.mk.inj (Sum.inr.inj he)
      subst b
      exact ⟨h₀,hr.symm,PrimaryAnchoredDrive.first_anchored _ _ h₀⟩
  · rintro ⟨h,hr,_⟩
    rw [h,hr]
    rfl

section NativePlateau

open PrimaryReachedOwner (Next)
open IssuedPowerPreflight (Fresh SolverReply)

local notation "T" => tower A 2
local notation "J" => Next T
variable [Fintype (Next (tower A 2))]
local instance nativePlateauDecEq : DecidableEq J := Classical.decEq _

/-- At the literal plateau the already used first card word has the
exact next cardinality. No next enumeration or numerical search is needed. -/
theorem cardWord_plateau
    (he : PrimaryCoefficientHandoff.depth p Q 3 = PrimaryCoefficientHandoff.depth p Q 2) :
    cardWord p n = Fintype.card J := by
  have H := Module.card_eq_pow_finrank (K := ZMod p) (V := J)
  have hr : Module.finrank (ZMod p) J = LevelPairWindow.windowDegree p Q 3 :=
    PrimaryWindowChart.field_rank A 3
  rw [ZMod.card,hr] at H
  unfold cardWord
  rw [H]
  simp only [LevelPairWindow.windowDegree, ← he]

variable [CharP (Next (tower A 2)) p]

set_option maxHeartbeats 1300000 in
omit [Fintype J] [CharP J p] in
private theorem native_continued_receipt
    (hf : φ f = A.original.source)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (bank : Banks K₂ n s m) (r : Option (Reached A (nextChart A f tp start nextPort)))
    (hRun : runCertified A f tp start hE fallback nextPort hf = some (.inr (bank,r)))
    :
    let c := nextChart A f tp start nextPort
    MountedOwnerLoop.first (firstChart A f tp start hE fallback) = some (.inr bank) ∧
    r = PrimaryReachedDrive.driveAt T c bank 3 (PrimaryReachedDrive.windowCap T c.cover) ∧
    1 < s := by
  let c := nextChart A f tp start nextPort
  have hCap : 3 ≤ PrimaryReachedDrive.windowCap T c.cover := by
    have hDegree : (φ c.cover).natDegree = Q*d := by
      change (φ (nativeWord A 3 f)).natDegree = Q*d
      rw [nativeWord_exact A 3 f hf,PrimaryWindowChart.degree A 3]
    have hClock : PrimaryReachedDrive.windowCap T c.cover = n*(Q*d).factorization Q+1 :=
      (PrimaryReachedDrive.windowCap_exact T c.cover).trans
        (congrArg (fun x : ℕ => n*x.factorization Q+1) hDegree)
    have hq : Nat.Prime Q := Fact.out
    have hValue : 1 ≤ (Q*d).factorization Q :=
      (hq.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hq.ne_zero A.original.degree_pos.ne')).mp
        (by simpa only [pow_one] using dvd_mul_right Q d)
    have hSize : 2 ≤ n := by
      obtain ⟨k,hk⟩ := A.original.odd
      have := hq.one_lt
      omega
    have hMul := Nat.mul_le_mul_left n hValue
    rw [Nat.mul_one] at hMul
    exact hClock.symm ▸ (show 3 ≤ n*(Q*d).factorization Q+1 by omega)
  have h := (continued_exact A f tp start hE fallback nextPort hf hprod bank r).mp
    ((runCertified_eq A f tp start hE fallback nextPort hf).symm.trans hRun)
  have hr : r = PrimaryReachedDrive.driveAt T c bank 3
      (PrimaryReachedDrive.windowCap T c.cover) := by
    have H := h.2.1
    unfold PrimaryReachedDrive.driveWindow PrimaryReachedDrive.driveWindowAtCap at H
    rw [ite_eq_left (show 3 ≤ 2+1 ∧ 2+1 ≤ PrimaryReachedDrive.windowCap T c.cover from
      ⟨by decide,hCap⟩)] at H
    exact H
  have hw := firstIngress_word_width A (firstIngress A f tp start hE fallback hf)
  exact ⟨h.1,hr,hw⟩

set_option maxHeartbeats 1300000 in
/-- The actual two-window receiver and the native guarded continuation
agree on the ready solver reply and its captures. The guarded branch
may instead stop with a proper factor of the original polynomial.
The shared cardinal word is retained; the original positive degree
and odd cover prime verify that the measured cap admits this window. -/
theorem continued_native_plateau_live
    (he : PrimaryCoefficientHandoff.depth p Q 3 = PrimaryCoefficientHandoff.depth p Q 2)
    (hf : φ f = A.original.source)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (bank : Banks K₂ n s m) (r : Option (Reached A (nextChart A f tp start nextPort)))
    (hRun : runCertified A f tp start hE fallback nextPort hf = some (.inr (bank,r)))
    (reader : PrimeFieldScalarReader (K := J) p) :
    let c := nextChart A f tp start nextPort
    let a := IssuedPowerPreflight.drive T reader c (cardWord p n) bank 3
      (PrimaryReachedDrive.windowCap T c.cover)
    (∃ (i : Fin m) (x : Fresh J Q) (g h : DenseMaskRow (ZMod p) s),
      a = .inl (.inr (i,x,g,h)) ∧ ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh J Q) (out : SolverReply T c),
      a = .inr (cs,some out) ∧ r = some out ∧ (∀ j, (out.1 j).2 = (cs j).1) ∧
        ∃ V : Fin m → SplitCoverDivisor (source A 3) Q,
          IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start nextPort 3
            (PrimaryReachedDrive.windowCap T c.cover) V out ∧
          (let _ := PrimaryWindowChart.coverFact A 3
           let _ := PrimaryWindowChart.coverFiniteDim A 3
           let _ := PrimaryWindowChart.coverGalois A 3
           ∀ j, MountedOwnerLive.LiveAt (chart A 3) (terminalInfinitySeed (chart A 3)) 1 (V j))) := by
  let c := nextChart A f tp start nextPort
  obtain ⟨hFirst,hr,hw⟩ :=
    native_continued_receipt A f tp start hE fallback nextPort hf hprod bank r hRun
  have H := IssuedPowerPreflight.first_plateau_after_seal A he f hf hw tp hprod start
    (FirstPairAssembly.compatiblePolicy Fact.out hE fallback) nextPort bank hFirst reader 3
    (PrimaryReachedDrive.windowCap T c.cover)
  have hCard := cardWord_plateau A he
  rcases H with ⟨i,x,g,b,hDrive,hSplit⟩ | ⟨cs,out,V,hDrive,hOld,hRows,hObs,hLive⟩
  · rw [← hCard] at hDrive
    exact .inl ⟨i,x,g,b,hDrive,hSplit⟩
  · rw [← hCard] at hDrive
    exact .inr ⟨cs,out,hDrive,hr.trans hOld,hRows,⟨V,hObs,hLive.2⟩⟩


set_option maxHeartbeats 1800000 in
/-- The actual two-window controller's first returned bank can enter
the native guard even when the successor field grows. The guard uses
the successor cardinal and the same measured window cap. -/
theorem continued_native_uniform
    (hf : φ f = A.original.source)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (bank : Banks K₂ n s m) (r : Option (Reached A (nextChart A f tp start nextPort)))
    (hRun : runCertified A f tp start hE fallback nextPort hf = some (.inr (bank,r)))
    (reader : PrimeFieldScalarReader (K := J) p) :
    let c := nextChart A f tp start nextPort
    let a := IssuedPowerPreflight.drive T reader c (Fintype.card J) bank 3
      (PrimaryReachedDrive.windowCap T c.cover)
    (∃ (i : Fin m) (x : Fresh J Q) (g h : DenseMaskRow (ZMod p) s),
      a = .inl (.inr (i,x,g,h)) ∧ ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh J Q) (out : SolverReply T c)
        (U : Fin m → SplitCoverDivisor (source A 3) Q),
      a = .inr (cs,some out) ∧ r = some out ∧ (∀ j, (out.1 j).2 = (cs j).1) ∧
      IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start nextPort 3
        (PrimaryReachedDrive.windowCap T c.cover) U out) := by
  let c := nextChart A f tp start nextPort
  obtain ⟨hFirst,hr,hw⟩ :=
    native_continued_receipt A f tp start hE fallback nextPort hf hprod bank r hRun
  let port := FirstPairAssembly.compatiblePolicy Fact.out hE fallback
  let hA := PrimaryAnchoredDrive.first_anchored (firstChart A f tp start hE fallback) bank hFirst
  obtain ⟨first,hActual,hExact⟩ := PrimaryFirstOwners.first_issued A tp port (nativeWord A 2 f)
    (nativeWord_exact A 2 f hf) hw hprod start
  have E : first = .inr bank := Option.some.inj (hActual.symm.trans hFirst)
  subst first
  obtain ⟨W,_,hBanks,_⟩ := hExact
  obtain ⟨U,H⟩ := IssuedPowerPreflight.anchored_after_uniform_seal A f hf tp hprod start nextPort bank hA W
    (fun j => ⟨(hBanks j).2.1,(hBanks j).2.2.2.2⟩) reader 3
    (PrimaryReachedDrive.windowCap T c.cover)
  rcases H with ⟨i,x,g,b,hDrive,hSplit⟩ | ⟨cs,out,hDrive,hOld,hRows,hObs⟩
  · exact .inl ⟨i,x,g,b,hDrive,hSplit⟩
  · exact .inr ⟨cs,out,U,hDrive,hr.trans hOld,hRows,hObs⟩

/-- Forget the per-owner receipts when the caller only needs the original
two-window observation interface. -/
theorem continued_native_plateau
    (he : PrimaryCoefficientHandoff.depth p Q 3 = PrimaryCoefficientHandoff.depth p Q 2)
    (hf : φ f = A.original.source)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (bank : Banks K₂ n s m) (r : Option (Reached A (nextChart A f tp start nextPort)))
    (hRun : runCertified A f tp start hE fallback nextPort hf = some (.inr (bank,r)))
    (reader : PrimeFieldScalarReader (K := J) p) :
    let c := nextChart A f tp start nextPort
    let a := IssuedPowerPreflight.drive T reader c (cardWord p n) bank 3
      (PrimaryReachedDrive.windowCap T c.cover)
    (∃ (i : Fin m) (x : Fresh J Q) (g h : DenseMaskRow (ZMod p) s),
      a = .inl (.inr (i,x,g,h)) ∧ ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh J Q) (out : SolverReply T c),
      a = .inr (cs,some out) ∧ r = some out ∧ (∀ j, (out.1 j).2 = (cs j).1) ∧
        IssuedPowerPreflight.AnchoredObserved A f tp hprod start nextPort 3
          (PrimaryReachedDrive.windowCap T c.cover) out) := by
  rcases continued_native_plateau_live A f tp start hE fallback nextPort he hf hprod bank r hRun reader with
    h | ⟨cs,out,hDrive,hReply,hRows,V,hObs,_⟩
  · exact .inl h
  · exact .inr ⟨cs,out,hDrive,hReply,hRows,⟨V,hObs⟩⟩

set_option maxHeartbeats 1300000 in
omit [Fintype (Next (tower A 2))] [CharP (Next (tower A 2)) p] in
/-- Continue with the very same mounted reply and per-owner histories.
The literal next tag supplies the separate strict cap receipt. The
guard may still return a proper split rather than another ready bank. -/
theorem next_native_plateau_from_live
    [Fintype (Next (tower A 3))] [CharP (Next (tower A 3)) p]
    (he : PrimaryCoefficientHandoff.depth p Q 4 = PrimaryCoefficientHandoff.depth p Q 3)
    (hf : φ f = A.original.source)
    (hprod : A.original.source.map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (port : RetainedScalarRootPort (Next (tower A 3)) Q)
    (reader : PrimeFieldScalarReader (K := Next (tower A 3)) p)
    (out : SolverReply T (nextChart A f tp start nextPort)) (cap : ℕ)
    (W : Fin m → SplitCoverDivisor (source A 3) Q)
    (hObs : IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start nextPort 3 cap W out)
    (hEach : let _ := PrimaryWindowChart.coverFact A 3
      let _ := PrimaryWindowChart.coverFiniteDim A 3
      let _ := PrimaryWindowChart.coverGalois A 3
      ∀ j, MountedOwnerLive.LiveAt (chart A 3) (terminalInfinitySeed (chart A 3)) 1 (W j))
    (w : Fin Q × Fin Q → ℕ) (free checks : ℕ)
    (cells : ∀ j, MountedOwnerSeal.Sealed K₃ n s (out.1 j).2.v d (source A 3) w)
    (tag : out.2 = .next 3 w free checks cells) :
    let old : Banks K₃ n s m := fun j => ⟨_,(cells j).2⟩
    let c := PrimaryAnchoredDrive.ctx A 3 f tp start port
    let a := IssuedPowerPreflight.drive (tower A 3) reader c (Fintype.card (Next (tower A 3))) old 4 cap
    4 ≤ cap ∧
    ((∃ (i : Fin m) (x : Fresh (Next (tower A 3)) Q) (g h : DenseMaskRow (ZMod p) s),
      a = .inl (.inr (i,x,g,h)) ∧ ProperSplit A.original.source (φ g) (φ h)) ∨
    (∃ (cs : Fin m → Fresh (Next (tower A 3)) Q) (r : SolverReply (tower A 3) c)
        (U : Fin m → SplitCoverDivisor (source A 4) Q),
      a = .inr (cs,some r) ∧ PrimaryReachedDrive.driveAt (tower A 3) c old 4 cap = some r ∧
      (∀ j, (r.1 j).2 = (cs j).1) ∧
      IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start port 4 cap U r ∧
      (let _ := PrimaryWindowChart.coverFact A 4
       let _ := PrimaryWindowChart.coverFiniteDim A 4
       let _ := PrimaryWindowChart.coverGalois A 4
       MountedOwnerLive.Live (chart A 4) 2 (∑j, U j) ∧
         ∀ j, MountedOwnerLive.LiveAt (chart A 4) (terminalInfinitySeed (chart A 4)) 2 (U j)))) := by
  obtain ⟨rows, obs⟩ := hObs
  rw [tag] at obs
  obtain ⟨hCap, h⟩ :=
    IssuedPowerPreflight.observed_next_plateau (ell := 2) A f tp hprod he hf start port W
      rows out.1 w free checks cap cells obs reader
  refine ⟨hCap, ?_⟩
  rcases h with split | ⟨cs,r,V,hDrive,hRun,hRows,hNew,hRec⟩
  · exact .inl split
  · exact .inr ⟨cs,r,IssuedPowerPreflight.plateauVector A he V,hDrive,hRun,hRows,hNew,hRec 1 hEach⟩

end NativePlateau

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPairWindow

namespace PrimeFieldFactorization.RiemannRoch.PrimaryPairWindow
noncomputable section
open PrimaryWindowChart (tower)
open PrimaryReachedOwner (Next)
open MountedOwnerLoop (Banks)

variable {p n d s a : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
variable (f : DenseMaskRow (ZMod p) s) (tp : Fin (a+1) → K₀) (start : Fin (a+1))
variable (port : (i : ℕ) → RetainedScalarRootPort (Next (tower A i)) (n+1))
variable (reader : (i : ℕ) → PrimeFieldScalarReader (K := Next (tower A i)) p)
variable (fc : (i : ℕ) → Fintype (Next (tower A i)))
variable (ch : (i : ℕ) → CharP (Next (tower A i)) p)
abbrev reachedContext (i : ℕ) := PrimaryAnchoredDrive.ctx A i f tp start (port i)
abbrev reachedReply (i : ℕ) := IssuedPowerPreflight.SolverReply (tower A i) (reachedContext A f tp start port i)

/-- Consume the literal reached reply. Only an observed next tag
spends another unit of fuel and invokes another scheduled driver.
Terminal and early tags go to their existing readers. -/
noncomputable def collectReachedAtCard (cardAt : ℕ → ℕ) (cap fuel ell : ℕ) (r : reachedReply A f tp start port ell) :
    Option ((ZMod p)[X] × (ZMod p)[X]) :=
  letI : DecidableEq (Next (tower A ell)) := Classical.decEq _
  match r.2 with
  | .terminal _ _ _ _ _ =>
      (PrimaryTerminal.nativeOfAtCard (tower A ell) A.original.source (cardAt ell) A.original.monic
        (reachedContext A f tp start port ell).cover (reachedContext A f tp start port ell).zeta (port ell) (reader ell) r.2).map fun out =>
        match out.2.2 with
        | .inl (g,b) | .inr (_,_,g,b) => (g,b)
  | .next _ _ _ _ cells =>
      match fuel with
      | 0 => none
      | k+1 =>
          letI : DecidableEq (Next (tower A (ell+1))) := Classical.decEq _
          let old : Banks (Next (tower A ell)) n s (a+1) := fun j => ⟨_,(cells j).2⟩
          match IssuedPowerPreflight.drive (tower A (ell+1)) (reader (ell+1))
              (reachedContext A f tp start port (ell+1)) (cardAt (ell+1)) old (ell+2) cap with
          | .inl (.inr (_,_,g,b)) => some (denseCertificatePolynomial g,denseCertificatePolynomial b)
          | .inr (_,some r') => collectReachedAtCard cardAt cap k (ell+1) r'
          | _ => none
  | _ => PrimaryReachedNative.readEarly p (reader ell) r.2
termination_by structural fuel

/-- Reference wrapper with the same exact finite-field cardinalities. -/
noncomputable def collectReached (cap fuel ell : ℕ) (r : reachedReply A f tp start port ell) :
    Option ((ZMod p)[X] × (ZMod p)[X]) :=
  collectReachedAtCard A f tp start port reader (fun i => @Fintype.card _ (fc i)) cap fuel ell r

variable (hE : 1 < orderOf (p : ZMod (n+1)))
variable (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) (n+1))
variable (hf : denseCertificatePolynomial f = A.original.source)
local instance collectFirstEq : DecidableEq (PrimaryFirstWindow.Coefficient A) := Classical.decEq _
noncomputable local instance collectFirstFintype : Fintype (PrimaryFirstWindow.Coefficient A) := Fintype.ofFinite _

abbrev reachedCap (n d : ℕ) : ℕ :=
  (n+1-1)*((n+1)*d).factorization (n+1)+1

/-- Observe the certified reference pair once. Only its actual reached
reply can enter the later guarded collector. Stops of the first receiver
are outside this scoped endpoint. Its initial reached call
at level three is the reference call, not native preflight. -/
noncomputable def collectAfterFirstSealAtCard (cardAt : ℕ → ℕ) : Option ((ZMod p)[X] × (ZMod p)[X]) :=
  match PrimaryPairWindow.runCertified A f tp start hE fallback (port 2) hf with
  | some (.inr (_,some r)) =>
      collectReachedAtCard A f tp start port reader cardAt (reachedCap n d) (reachedCap n d-3) 2 r
  | _ => none

noncomputable def collectAfterFirstSeal : Option ((ZMod p)[X] × (ZMod p)[X]) :=
  collectAfterFirstSealAtCard A f tp start port reader hE fallback hf (fun i => @Fintype.card _ (fc i))

private theorem reachedCap_ge_three (A : PrimaryFirstWindow.Input p n d K₀) :
    3 ≤ reachedCap n d := by
  have hq : (n+1).Prime := Fact.out
  have hVal : 1 ≤ ((n+1)*d).factorization (n+1) :=
    (hq.pow_dvd_iff_le_factorization
      (Nat.mul_ne_zero hq.ne_zero A.original.degree_pos.ne')).mp
      (by simpa only [pow_one] using dvd_mul_right (n+1) d)
  have hn : 2 ≤ n := by
    obtain ⟨k,hk⟩ := A.original.odd
    have := hq.one_lt
    omega
  have hMul := Nat.mul_le_mul_left n hVal
  rw [Nat.mul_one] at hMul
  simp only [reachedCap,Nat.add_sub_cancel]
  omega

omit [Fact (Nat.Prime p)] in
/-- With the actual cover cap and native order greater than one,
the depth cannot remain unchanged from window two to the cap. -/
theorem reachedCap_not_full_plateau (hd : 0 < d)
    (order : 1 < orderOf (p : ZMod (n+1)))
    (initial : PrimaryCoefficientHandoff.depth p (n+1) 3 =
      PrimaryCoefficientHandoff.depth p (n+1) 2)
    (stable : ∀ i : ℕ, 2 ≤ i → i+2 ≤ reachedCap n d →
      PrimaryCoefficientHandoff.depth p (n+1) (i+2) =
        PrimaryCoefficientHandoff.depth p (n+1) (i+1)) : False := by
  let e := orderOf (p : ZMod (n+1))
  have he : 1 < e := order
  have hq : (n+1).Prime := Fact.out
  have hn : 0 < n := by have H := hq.one_lt; omega
  have hp0 : (p : ZMod (n+1)) ≠ 0 := by
    intro hz
    rw [hz,orderOf_zero] at order
    omega
  have hen : e ≤ n := Nat.le_of_dvd hn (by
    simpa only [Nat.succ_sub_one] using ZMod.orderOf_dvd_card_sub_one hp0)
  have hv : 1 ≤ ((n+1)*d).factorization (n+1) :=
    (hq.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hq.ne_zero hd.ne')).mp
      (by simpa only [pow_one] using dvd_mul_right (n+1) d)
  have hcap : n+1 ≤ reachedCap n d := by
    have H := Nat.mul_le_mul_left n hv
    rw [Nat.mul_one] at H
    simp only [reachedCap,Nat.add_sub_cancel]
    omega
  have flat : PrimaryCoefficientHandoff.depth p (n+1) (e+1) =
      PrimaryCoefficientHandoff.depth p (n+1) e := by
    by_cases H : e=2
    · simpa only [H] using initial
    · have step := stable (e-1) (by omega) (by omega)
      simpa only [show e-1+2=e+1 by omega,show e-1+1=e by omega] using step
  have hn' : 0 < n+1-1 := by omega
  have hz : LevelPairWindow.depth e e (n+1-1) = 0 :=
    Nat.eq_zero_of_le_zero ((LevelPairWindow.depth_le_iff hn').mpr (by simp))
  change LevelPairWindow.depth (e+1) e (n+1-1) = LevelPairWindow.depth e e (n+1-1) at flat
  have H : e+1 ≤ e+(n+1-1)*0 :=
    (LevelPairWindow.depth_le_iff hn').mp (flat.trans hz).le
  omega

/-- An actually returned first seal drives exactly the scheduled
reference solver on those banks, then consumes its literal reply.
The input hypothesis describes the first receiver, not the result
of the second solve or the result of the collector. -/
theorem collectAfterFirstSeal_exact (bank : Banks (PrimaryFirstWindow.Coefficient A) n s (a+1))
    (hFirst : FirstPairReceive.runGradeZeroAtDegree (PrimaryPairWindow.firstChart A f tp start hE fallback)
      p (PrimaryPairWindow.cardWord p n) ((n+1)*d)
      (PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf) = some (.inr bank)) :
    collectAfterFirstSeal A f tp start port reader fc hE fallback hf =
      (PrimaryReachedDrive.driveAt (tower A 2) (reachedContext A f tp start port 2) bank
        3 (reachedCap n d)).bind
        (collectReached A f tp start port reader fc (reachedCap n d) (reachedCap n d-3) 2) := by
  have hCap := reachedCap_ge_three A
  unfold collectAfterFirstSeal collectAfterFirstSealAtCard PrimaryPairWindow.runCertified
  dsimp only
  erw [hFirst,Option.map_some]
  simp only [PrimaryPairWindow.afterAtDegree,PrimaryReachedDrive.driveWindowAtCap,
    PrimaryPairWindow.nextChart, reachedContext, reachedCap] at *
  rw [ite_eq_left ⟨by decide,hCap⟩]
  cases PrimaryReachedDrive.driveAt (tower A 2)
    (PrimaryAnchoredDrive.ctx A 2 f tp start (port 2)) bank 3
    ((n+1-1)*((n+1)*d).factorization (n+1)+1) <;> rfl

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPairWindow

namespace PrimeFieldFactorization.RiemannRoch.PrimaryPairWindow
noncomputable section
open PrimaryWindowChart (tower)
open PrimaryReachedOwner (Next)
variable {p n d s a : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]

/-- Read the native constant coordinate of the same two nested quotients. -/
def packetNativeReader (P : PrimaryPacket.Packet p (n+1))
    (A : PrimaryFirstWindow.Input p n d (PrimaryPacket.Base P)) (i : ℕ) :
    PrimeFieldScalarReader (K := Next (tower A i)) p := by
  letI : Fact (Irreducible P.modulus) := ⟨P.irreducible⟩
  let R : PrimeFieldScalarReader (K := PrimaryPacket.Base P) p :=
    adjoinRootPrimeFieldScalarReader p P.monic
      (natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible P.irreducible))
  let w := PrimaryCoefficientHandoff.depth p (n+1) (i+1)
  let M := PrimaryBinomialField.modulus (n+1) w A.omega
  let hM : M.Monic := PrimaryCoefficientHandoff.modulus_monic (Nat.succ_pos n) w A.omega
  have hpos : 0 < M.natDegree := by
    change 0 < (PrimaryBinomialField.modulus (n+1) w A.omega).natDegree
    rw [PrimaryCoefficientHandoff.modulus_degree]
    exact pow_pos (Nat.succ_pos n) _
  refine ⟨fun x => R.read ((AdjoinRoot.modByMonicHom hM x).coeff 0), ?_⟩
  intro c
  rw [IsScalarTower.algebraMap_apply (ZMod p) (PrimaryPacket.Base P) (Next (tower A i))]
  change R.read ((AdjoinRoot.modByMonicHom hM
    (AdjoinRoot.mk M (C (algebraMap (ZMod p) (PrimaryPacket.Base P) c)))).coeff 0) = c
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hM).mpr,
    coeff_C_zero, R.onNative]
  exact degree_C_le.trans_lt (natDegree_pos_iff_degree_pos.mp hpos)

/-- Exact cardinality of the prescribed successor chart, without a
finite-element enumeration as an argument to the collector. -/
def reachedCard (p n i : ℕ) : ℕ :=
  p ^ LevelPairWindow.windowDegree p (n+1) (i+1)

theorem reachedCard_exact {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
    (A : PrimaryFirstWindow.Input p n d K₀) (i : ℕ) [Fintype (Next (tower A i))] :
    reachedCard p n i = Fintype.card (Next (tower A i)) := by
  have rank : Module.finrank (ZMod p) (Next (tower A i)) = LevelPairWindow.windowDegree p (n+1) (i+1) :=
    PrimaryWindowChart.field_rank A (i+1)
  unfold reachedCard
  rw [Module.card_eq_pow_finrank (K := ZMod p),ZMod.card,rank]

/-- The retained packet supplies native readback for every window.
The successor root port remains a genuine caller input. -/
def collectAfterFirstSealFromPacket (P : PrimaryPacket.Packet p (n+1))
    (A : PrimaryFirstWindow.Input p n d (PrimaryPacket.Base P))
    (f : DenseMaskRow (ZMod p) s) (tp : Fin (a+1) → PrimaryPacket.Base P) (start : Fin (a+1))
    (port : (i : ℕ) → RetainedScalarRootPort (Next (tower A i)) (n+1))
    (hE : 1 < orderOf (p : ZMod (n+1)))
    (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) (n+1))
    (hf : denseCertificatePolynomial f = A.original.source) :
    Option ((ZMod p)[X] × (ZMod p)[X]) :=
  collectAfterFirstSealAtCard A f tp start port (packetNativeReader P A) hE fallback hf (reachedCard p n)

/-- Same literal solver replies and output; only the source of the
already-prescribed cardinalities differs. -/
theorem collectAfterFirstSealFromPacket_eq (P : PrimaryPacket.Packet p (n+1))
    (A : PrimaryFirstWindow.Input p n d (PrimaryPacket.Base P))
    (f : DenseMaskRow (ZMod p) s) (tp : Fin (a+1) → PrimaryPacket.Base P) (start : Fin (a+1))
    (port : (i : ℕ) → RetainedScalarRootPort (Next (tower A i)) (n+1))
    (fc : (i : ℕ) → Fintype (Next (tower A i)))
    (hE : 1 < orderOf (p : ZMod (n+1)))
    (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) (n+1))
    (hf : denseCertificatePolynomial f = A.original.source) :
    collectAfterFirstSealFromPacket P A f tp start port hE fallback hf =
      collectAfterFirstSeal A f tp start port (packetNativeReader P A) fc hE fallback hf := by
  have E : reachedCard p n = (fun i => @Fintype.card _ (fc i)) := by
    funext i
    let _ : Fintype (Next (tower A i)) := fc i
    exact reachedCard_exact A i
  change collectAfterFirstSealAtCard A f tp start port (packetNativeReader P A) hE fallback hf (reachedCard p n) =
    collectAfterFirstSealAtCard A f tp start port (packetNativeReader P A) hE fallback hf
      (fun i => @Fintype.card _ (fc i))
  rw [E]

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPairWindow

namespace PrimeFieldFactorization.RiemannRoch.PrimaryPairWindow
noncomputable section
open PrimaryWindowChart (chart source tower nativeWord nativeWord_exact)
open PrimaryReachedOwner (Next)
open PrimaryAnchoredDrive (owners)

variable {p n d s a ell : ℕ} [Fact p.Prime] [Fact (Nat.Prime (n+1))]
variable {K₀ : Type} [Field K₀] [Finite K₀] [Algebra (ZMod p) K₀]
variable (A : PrimaryFirstWindow.Input p n d K₀)
variable (f : DenseMaskRow (ZMod p) s) (tp : Fin (a+1) → K₀) (start : Fin (a+1))
variable (port : (i : ℕ) → RetainedScalarRootPort (Next (tower A i)) (n+1))
variable (reader : (i : ℕ) → PrimeFieldScalarReader (K := Next (tower A i)) p)
variable (fc : (i : ℕ) → Fintype (Next (tower A i)))

local notation "T" => tower A ell
local notation "KK" => Next T
local notation "D" => chart A (ell+1)
local notation "F" => source A (ell+1)
local notation "Q" => (n+1)
local notation "word" => nativeWord A (ell+1) f
local notation "cap" => reachedCap n d
local notation "h" => A.original.source
local notation "owner" => owners A (ell+1) tp
local instance diagDecEq : DecidableEq KK := Classical.decEq _

theorem collectReached_terminal_sameChart
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (r : reachedReply A f tp start port ell)
    (W : Fin (a+1) → SplitCoverDivisor F Q)
    (hObs : IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start (port ell) (ell+1) cap W r)
    (hEach : let _ := PrimaryWindowChart.coverFact A (ell+1)
      let _ := PrimaryWindowChart.coverFiniteDim A (ell+1)
      let _ := PrimaryWindowChart.coverGalois A (ell+1)
      ∀ j, MountedOwnerLive.LiveAt D (terminalInfinitySeed D) (ell+1-2) (W j))
    (hWindow : 3 ≤ ell+1 ∧ ell+1 ≤ cap)
    (ch : CharP KK p)
    (w : Fin Q × Fin Q → ℕ) (free checks fuel : ℕ)
    (cells : ∀ i, MountedOwnerSeal.Sealed KK n s (r.1 i).2.v d F w)
    (ht : r.2 = .terminal (ell+1) w free checks cells) :
    ∃ g b, collectReached A f tp start port reader fc cap fuel ell r = some (g,b) ∧ ProperSplit h g b := by
  let _ := PrimaryWindowChart.coverFact A (ell+1)
  let _ := PrimaryWindowChart.coverFiniteDim A (ell+1)
  let _ := PrimaryWindowChart.coverGalois A (ell+1)
  let _ : Fintype KK := fc ell
  let _ : CharP KK p := ch
  have hw := nativeWord_exact A (ell+1) f hf
  have hc : PrimaryReachedDrive.windowCap T word = cap := calc
    _ = _ := PrimaryReachedDrive.windowCap_exact T word
    _ = cap := by erw [hw,PrimaryWindowChart.degree]
  obtain ⟨rows,ob⟩ := hObs
  rw [ht,← hc] at ob
  have hne : h ≠ 1 := by
    intro hy
    have H := A.original.degree
    rw [hy,natDegree_one] at H
    exact (Nat.mul_pos (Nat.succ_pos n) A.original.degree_pos).ne' H.symm
  obtain ⟨_,out,hr,hProper,_⟩ :=
    @PrimaryPointwiseLive.native_of_individual K₀ _ _ p n ell T d s a _ (fc ell) ch _ h
      (PrimaryWindowChart.coverFact A (ell+1)) (PrimaryWindowChart.coverFiniteDim A (ell+1))
      (PrimaryWindowChart.coverGalois A (ell+1)) D (PrimaryWindowChart.tame A (ell+1))
      A.original.monic A.original.splits A.original.separable hne word hw (hc.symm ▸ hWindow)
      owner _ W rows start r.1 w free checks cells ob hEach (port ell) (reader ell)
  let decode : SignedOuterNative.NativeOut KK p Q → (ZMod p)[X] × (ZMod p)[X] := fun x =>
    match x.2.2 with
    | .inl (g,b) | .inr (_,_,g,b) => (g,b)
  have hCollect : collectReached A f tp start port reader fc cap fuel ell r = some (decode out) := by
    rw [collectReached,collectReachedAtCard,ht]
    dsimp only [reachedContext,PrimaryAnchoredDrive.ctx,PrimaryReachedDrive.ctx]
    have hn : PrimaryTerminal.nativeOfAtCard T h (Fintype.card KK) A.original.monic word (D).zeta
        (port ell) (reader ell) (.terminal (source := fun j => (r.1 j).2) (ell+1) w free checks cells) = some out := hr
    erw [hn]
    simp only [Option.map_some]
    rcases hTag : out.2.2 with ⟨g,b⟩ | ⟨γ,i,g,b⟩ <;> simp only [decode,hTag]
  refine ⟨(decode out).1,(decode out).2,hCollect,?_⟩
  rcases hTag : out.2.2 with ⟨g,b⟩ | ⟨γ,i,g,b⟩ <;>
    simpa only [decode, markedNativeReplyProper, hTag] using hProper


/-- A literal early collector reply uses the existing native reader,
with its same anchors and original root predicates. -/
theorem collectReached_early_of_observed
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (r : reachedReply A f tp start port ell)
    (W : Fin (a+1) → SplitCoverDivisor F Q)
    (hObs : IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start (port ell) (ell+1) cap W r)
    (ch : CharP KK p) {w g b : KK[X]}
    (he : PrimaryReachedNative.earlyWords r.2 = some (w,g,b)) (fuel : ℕ) :
    ∃ c : (ZMod p)[X], collectReached A f tp start port reader fc cap fuel ell r = some (c,h /ₘ c) ∧
      ProperSplit h c (h /ₘ c) := by
  let _ : CharP KK p := ch
  obtain ⟨c,expected,proper,_⟩ := IssuedPowerPreflight.anchored_observed_early A f tp hprod
    start (port ell) (ell+1) cap W r hObs (reader ell) he
  refine ⟨c,?_,proper⟩
  have E : collectReached A f tp start port reader fc cap fuel ell r =
      PrimaryReachedNative.readEarly p (reader ell) r.2 := by
    cases tag : r.2 with
    | widthSplit _ _ _ => rw [collectReached,collectReachedAtCard,tag]
    | rank _ _ _ _ _ _ => rw [collectReached,collectReachedAtCard,tag]
    | homogenizer _ _ _ _ _ => rw [collectReached,collectReachedAtCard,tag]
    | empty _ => rw [tag] at he; cases he
    | next _ _ _ _ _ => rw [tag] at he; cases he
    | terminal _ _ _ _ _ => rw [tag] at he; cases he
  exact E.trans expected


/-- At the same depth only, the collector's actual next call either
returns its certified guard split or hands its very same new reply and
incremented individual histories to the recursive call. -/
theorem collectReached_next_plateau_of_live
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (depth : PrimaryCoefficientHandoff.depth p Q (ell+2) =
      PrimaryCoefficientHandoff.depth p Q (ell+1))
    (window : 3 ≤ ell+1)
    (ch' : CharP (Next (tower A (ell+1))) p)
    (r : reachedReply A f tp start port ell)
    (W : Fin (a+1) → SplitCoverDivisor F Q)
    (obs : IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start (port ell) (ell+1) cap W r)
    (each : let _ := PrimaryWindowChart.coverFact A (ell+1)
      let _ := PrimaryWindowChart.coverFiniteDim A (ell+1)
      let _ := PrimaryWindowChart.coverGalois A (ell+1)
      ∀ j, MountedOwnerLive.LiveAt D (terminalInfinitySeed D) (ell+1-2) (W j))
    (w : Fin Q × Fin Q → ℕ) (free checks fuel : ℕ)
    (cells : ∀ i, MountedOwnerSeal.Sealed KK n s (r.1 i).2.v d F w)
    (tag : r.2 = .next (ell+1) w free checks cells) :
    ell+2 ≤ cap ∧
    ((∃ g b, collectReached A f tp start port reader fc cap (fuel+1) ell r = some (g,b) ∧ ProperSplit h g b) ∨
      (∃ (r' : reachedReply A f tp start port (ell+1)) (U : Fin (a+1) → SplitCoverDivisor (source A (ell+2)) Q),
        collectReached A f tp start port reader fc cap (fuel+1) ell r =
          collectReached A f tp start port reader fc cap fuel (ell+1) r' ∧
        IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start (port (ell+1)) (ell+2) cap U r' ∧
        (let _ := PrimaryWindowChart.coverFact A (ell+2)
         let _ := PrimaryWindowChart.coverFiniteDim A (ell+2)
         let _ := PrimaryWindowChart.coverGalois A (ell+2)
         ∀ j, MountedOwnerLive.LiveAt (chart A (ell+2)) (terminalInfinitySeed (chart A (ell+2))) (ell+2-2) (U j)))) := by
  let _ : Fintype (Next (tower A (ell+1))) := fc (ell+1)
  let _ : CharP (Next (tower A (ell+1))) p := ch'
  obtain ⟨rows,ob⟩ := obs
  rw [tag] at ob
  obtain ⟨hCap,H⟩ := IssuedPowerPreflight.observed_next_plateau (ell := ell) A f tp hprod depth hf
    start (port (ell+1)) W rows r.1 w free checks cap cells ob (reader (ell+1))
  refine ⟨hCap,?_⟩
  rcases H with ⟨_,_,g,b,drive,proper⟩ | ⟨cs,r',V,drive,_,_,found,nextEach⟩
  · refine .inl ⟨denseCertificatePolynomial g,denseCertificatePolynomial b,?_,proper⟩
    rw [collectReached,collectReachedAtCard,tag]
    dsimp only [reachedContext,PrimaryAnchoredDrive.ctx,PrimaryReachedDrive.ctx] at drive ⊢
    erw [drive]
  · refine .inr ⟨r',IssuedPowerPreflight.plateauVector A depth V,?_,found,?_⟩
    · rw [collectReached,collectReachedAtCard,tag]
      dsimp only [reachedContext,PrimaryAnchoredDrive.ctx,PrimaryReachedDrive.ctx] at drive ⊢
      erw [drive]
      rfl
    · have hstep : ell+1-2+1=ell+2-2 := by omega
      simpa only [hstep] using (nextEach (ell+1-2) each).2


/-- The actual next guard either returns a proper split or enters the
same collector with its exact ready reply and one aggregate signed history. -/
theorem collectReached_next_uniform_of_live
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (window : 3 ≤ ell+1)
    (r : reachedReply A f tp start port ell)
    (W : Fin (a+1) → SplitCoverDivisor F Q)
    (obs : IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start (port ell) (ell+1) cap W r)
    (live : let _ := PrimaryWindowChart.coverFact A (ell+1)
      let _ := PrimaryWindowChart.coverFiniteDim A (ell+1)
      let _ := PrimaryWindowChart.coverGalois A (ell+1)
      MountedOwnerLive.Live D (ell+1-2) (∑ j, W j))
    (w : Fin Q × Fin Q → ℕ) (free checks fuel : ℕ)
    (cells : ∀ i, MountedOwnerSeal.Sealed KK n s (r.1 i).2.v d F w)
    (tag : r.2 = .next (ell+1) w free checks cells) :
    ell+2 ≤ cap ∧
    ((∃ g b, collectReachedAtCard A f tp start port reader (reachedCard p n) cap (fuel+1) ell r =
        some (g,b) ∧ ProperSplit h g b) ∨
      (∃ (r' : reachedReply A f tp start port (ell+1))
        (U : Fin (a+1) → SplitCoverDivisor (source A (ell+2)) Q),
        collectReachedAtCard A f tp start port reader (reachedCard p n) cap (fuel+1) ell r =
          collectReachedAtCard A f tp start port reader (reachedCard p n) cap fuel (ell+1) r' ∧
        IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start (port (ell+1)) (ell+2) cap U r' ∧
        (let _ := PrimaryWindowChart.coverFact A (ell+2)
         let _ := PrimaryWindowChart.coverFiniteDim A (ell+2)
         let _ := PrimaryWindowChart.coverGalois A (ell+2)
         MountedOwnerLive.Live (chart A (ell+2)) (ell+2-2) (∑ j, U j)))) := by
  let _ : Finite (Next (tower A (ell+1))) := Nat.finite_of_card_ne_zero (by
    change Nat.card (PrimaryCoefficientHandoff.Window p Q (ell+1+1) (tower A (ell+1)).omega) ≠ 0
    rw [PrimaryBinomialField.card_at (Fact.out : Nat.Prime Q)]
    exact pow_ne_zero _ (Nat.card_pos (α := K₀)).ne')
  let _ : Fintype (Next (tower A (ell+1))) := Fintype.ofFinite _
  let _ : CharP (Next (tower A (ell+1))) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (Next (tower A (ell+1)))).injective p
  have card := reachedCard_exact A (ell+1)
  obtain ⟨rows,ob⟩ := obs
  rw [tag] at ob
  obtain ⟨hCap,H⟩ := IssuedPowerPreflight.observed_next_uniform_with_live (ell := ell)
    A f tp hprod hf start (port (ell+1)) W rows r.1 w free checks cap cells ob (reader (ell+1)) (ell+1-2)
  refine ⟨hCap,?_⟩
  rcases H with ⟨_,_,g,b,drive,proper⟩ | ⟨cs,r',U,drive,_,_,found,nextLive⟩
  · refine .inl ⟨denseCertificatePolynomial g,denseCertificatePolynomial b,?_,proper⟩
    rw [collectReachedAtCard,tag]
    dsimp only [reachedContext,PrimaryAnchoredDrive.ctx,PrimaryReachedDrive.ctx] at drive ⊢
    rw [← card] at drive
    erw [drive]
  · refine .inr ⟨r',U,?_,found,?_⟩
    · rw [collectReachedAtCard,tag]
      dsimp only [reachedContext,PrimaryAnchoredDrive.ctx,PrimaryReachedDrive.ctx] at drive ⊢
      rw [← card] at drive
      erw [drive]
    · have hstep : ell+1-2+1=ell+2-2 := by omega
      simpa only [hstep] using nextLive live

private def reachedTagAt (r : reachedReply A f tp start port ell) : Prop :=
  match r.2 with
  | .next level _ _ _ _ => level=ell+1 ∧ ell+1<cap
  | .terminal level _ _ _ _ => level=ell+1 ∧ cap≤ell+1
  | _ => True

private theorem reachedTagAt_of_observed
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (r : reachedReply A f tp start port ell) (W : Fin (a+1) → SplitCoverDivisor F Q)
    (obs : IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start (port ell) (ell+1) cap W r) :
    reachedTagAt A f tp start port r := by
  let _ := PrimaryWindowChart.coverFact A (ell+1)
  let _ := PrimaryWindowChart.coverFiniteDim A (ell+1)
  let _ := PrimaryWindowChart.coverGalois A (ell+1)
  obtain ⟨rows,old,_,H⟩ := obs
  unfold reachedTagAt
  cases old with
  | widthSplit _ _ _ => rw [H.1]; trivial
  | rank _ _ _ _ _ _ => rw [H.1]; trivial
  | homogenizer _ _ _ _ _ => rw [H.1]; trivial
  | empty _ => rw [H.1]; trivial
  | continued _ _ _ _ =>
    obtain ⟨_,tag,_⟩ := H
    rw [tag]
    by_cases hlt : ell+1<cap
    · rw [ite_eq_left hlt]
      exact ⟨rfl,hlt⟩
    · rw [ite_eq_right hlt]
      exact ⟨rfl,Nat.le_of_not_gt hlt⟩

/-- From an actual observed reply with individual signed history, the
collector returns a proper split if all remaining windows stay at the
same coefficient-field depth. Strict-growth history is not supplied
or inferred by this theorem. -/
theorem collectReached_plateau_proper
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (ch : (i : ℕ) → CharP (Next (tower A i)) p)
    (r : reachedReply A f tp start port ell)
    (W : Fin (a+1) → SplitCoverDivisor F Q)
    (obs : IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start (port ell) (ell+1) cap W r)
    (each : let _ := PrimaryWindowChart.coverFact A (ell+1)
      let _ := PrimaryWindowChart.coverFiniteDim A (ell+1)
      let _ := PrimaryWindowChart.coverGalois A (ell+1)
      ∀ j, MountedOwnerLive.LiveAt D (terminalInfinitySeed D) (ell+1-2) (W j))
    (window : 3≤ell+1) (fuel : ℕ) (meter : ell+1+fuel=cap)
    (stable : ∀ (i : ℕ), ell ≤ i → i + 2 ≤ cap →
      PrimaryCoefficientHandoff.depth p Q (i+2) = PrimaryCoefficientHandoff.depth p Q (i+1)) :
    ∃ g b, collectReached A f tp start port reader fc cap fuel ell r = some (g,b) ∧ ProperSplit h g b := by
  induction fuel using Nat.strong_induction_on generalizing ell with
  | ind fuel ih =>
    have shape := reachedTagAt_of_observed A f tp start port hprod r W obs
    have early {w g b : (Next (tower A ell))[X]} (he : PrimaryReachedNative.earlyWords r.2 = some (w,g,b)) :
        ∃ g b, collectReached A f tp start port reader fc cap fuel ell r = some (g,b) ∧ ProperSplit h g b := by
      obtain ⟨g,H,P⟩ :=
        collectReached_early_of_observed A f tp start port reader fc hprod r W obs (ch ell) he fuel
      exact ⟨g,(h) /ₘ g,H,P⟩
    cases tag : r.2 with
    | widthSplit w g b => exact early (by rw [tag]; rfl : _ = some (w,g,b))
    | rank _ _ w g b _ => exact early (by rw [tag]; rfl : _ = some (w,g,b))
    | homogenizer _ w g b _ => exact early (by rw [tag]; rfl : _ = some (w,g,b))
    | empty checks =>
      exact (IssuedPowerPreflight.anchored_observed_not_empty A f tp hprod start (port ell)
        (ell+1) cap W r obs checks tag).elim
    | terminal level w free checks cells =>
      unfold reachedTagAt at shape
      rw [tag] at shape
      obtain ⟨rfl,_⟩ := shape
      exact collectReached_terminal_sameChart A f tp start port reader fc hf hprod r W obs each
        ⟨window,by omega⟩ (ch ell) w free checks fuel cells tag
    | next level w free checks cells =>
      unfold reachedTagAt at shape
      rw [tag] at shape
      obtain ⟨rfl,hn⟩ := shape
      cases fuel with
      | zero => omega
      | succ k =>
        have depth := stable ell (Nat.le_refl _) (by omega)
        obtain ⟨_,step⟩ := collectReached_next_plateau_of_live A f tp start port reader fc hf hprod
          depth window (ch (ell+1)) r W obs each w free checks k cells tag
        rcases step with done | ⟨r',U,step,obs',each'⟩
        · exact done
        · obtain ⟨g,b,R,hProper⟩ := ih k (Nat.lt_succ_self k) r' U obs' each'
            (by omega) (by omega) (fun i l hi => stable i (by omega) hi)
          exact ⟨g,b,step.trans R,hProper⟩


local instance sealedPacketEq : DecidableEq (PrimaryFirstWindow.Coefficient A) := Classical.decEq _
noncomputable local instance sealedPacketFintype : Fintype (PrimaryFirstWindow.Coefficient A) := Fintype.ofFinite _

/-- Compose the actual first seal and reference reply with the verified
collector on an unchanged-depth suffix. This starts with an authenticated
level-three observation and signed witnesses; it does not assert that
levels two and three have the same depth or acquire those witnesses. -/
theorem collectAfterFirstSeal_plateau_proper
    (hE : 1 < orderOf (p : ZMod (n+1)))
    (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) (n+1))
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (ch : (i : ℕ) → CharP (Next (tower A i)) p)
    (bank : MountedOwnerLoop.Banks (PrimaryFirstWindow.Coefficient A) n s (a+1))
    (first : FirstPairReceive.runGradeZeroAtDegree (PrimaryPairWindow.firstChart A f tp start hE fallback)
      p (PrimaryPairWindow.cardWord p n) ((n+1)*d)
      (PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf) = some (.inr bank))
    (r : reachedReply A f tp start port 2)
    (reached : PrimaryReachedDrive.driveAt (tower A 2) (reachedContext A f tp start port 2) bank 3 cap = some r)
    (W : Fin (a+1) → SplitCoverDivisor (source A 3) Q)
    (obs : IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start (port 2) 3 cap W r)
    (each : let _ := PrimaryWindowChart.coverFact A 3
      let _ := PrimaryWindowChart.coverFiniteDim A 3
      let _ := PrimaryWindowChart.coverGalois A 3
      ∀ j, MountedOwnerLive.LiveAt (chart A 3) (terminalInfinitySeed (chart A 3)) 1 (W j))
    (stable : ∀ (i : ℕ), 2 ≤ i → i + 2 ≤ cap →
      PrimaryCoefficientHandoff.depth p Q (i+2) = PrimaryCoefficientHandoff.depth p Q (i+1)) :
    ∃ g b, collectAfterFirstSeal A f tp start port reader fc hE fallback hf = some (g,b) ∧ ProperSplit h g b := by
  rw [collectAfterFirstSeal_exact A f tp start port reader fc hE fallback hf bank first,
    reached,Option.bind_some]
  exact collectReached_plateau_proper A f tp start port reader fc hf hprod ch r W obs each
    (by decide) (cap-3) (Nat.add_sub_of_le (reachedCap_ge_three A)) stable



/-- Start from the literal certified first reply. Its rank and homogenizer
stops return their native pair immediately. A sealed bank enters the
native guard once, and only its ready reply enters the reached collector. -/
noncomputable def collectAfterFirstSealGuarded
    (hE : 1 < orderOf (p : ZMod Q))
    (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) Q)
    (hf : denseCertificatePolynomial f = h) :
    Option ((ZMod p)[X] × (ZMod p)[X]) :=
  let c₀ := PrimaryPairWindow.firstChart A f tp start hE fallback
  let cert := PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf
  let _ : DecidableEq (Next (tower A 2)) := Classical.decEq _
  match FirstPairReceive.runGradeZeroAtDegree c₀ p (PrimaryPairWindow.cardWord p n) (Q*d) cert with
  | some (.inl (.rank _ _ _ g b _)) | some (.inl (.homogenizer _ _ g b _)) =>
      let R : PrimeFieldScalarReader (K := PrimaryFirstWindow.Coefficient A) p := reader 1
      some (readPrimeFieldPolynomial p R g, readPrimeFieldPolynomial p R b)
  | some (.inr bank) =>
      match IssuedPowerPreflight.drive (tower A 2) (reader 2)
          (reachedContext A f tp start port 2) (reachedCard p n 2) bank 3 cap with
      | .inl (.inr (_,_,g,b)) =>
          some (denseCertificatePolynomial g,denseCertificatePolynomial b)
      | .inr (_,some r) =>
          collectReachedAtCard A f tp start port reader (reachedCard p n) cap (cap-3) 2 r
      | _ => none
  | _ => none

/-- Read the two factor words of the literal level-three ready reply when
its solver stopped early. Strict field growth does not require transporting
a signed history for these tags. -/
theorem collectAfterFirstSealGuarded_levelThree_ready_early
    (hE : 1 < orderOf (p : ZMod Q))
    (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) Q)
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (finiteChart : Fintype (Next (tower A 2)))
    (ch₃ : CharP (Next (tower A 2)) p)
    (bank : MountedOwnerLoop.Banks (PrimaryFirstWindow.Coefficient A) n s (a+1))
    (first : FirstPairReceive.runGradeZeroAtDegree (firstChart A f tp start hE fallback)
      p (cardWord p n) (Q*d)
      (firstIngress_scheduled A f tp start hE fallback hf) = some (.inr bank))
    (cs : Fin (a+1) → IssuedPowerPreflight.Fresh (Next (tower A 2)) Q)
    (r : reachedReply A f tp start port 2)
    (ready : let _ : DecidableEq (Next (tower A 2)) := Classical.decEq _
      IssuedPowerPreflight.drive (tower A 2) (reader 2)
        (reachedContext A f tp start port 2) (reachedCard p n 2) bank 3 cap = .inr (cs,some r))
    {w g b : (Next (tower A 2))[X]}
    (early : PrimaryReachedNative.earlyWords r.2 = some (w,g,b)) :
    collectAfterFirstSealGuarded A f tp start port reader hE fallback hf =
      some (readPrimeFieldPolynomial p (reader 2) g,readPrimeFieldPolynomial p (reader 2) b) ∧
    ProperSplit h (readPrimeFieldPolynomial p (reader 2) g)
      (readPrimeFieldPolynomial p (reader 2) b) := by
  let _ : Fintype (Next (tower A 2)) := finiteChart
  let _ : CharP (Next (tower A 2)) p := ch₃
  let _ : DecidableEq (Next (tower A 2)) := Classical.decEq _
  let refReply := PrimaryReachedDrive.driveWindowAtCap (tower A 2)
    (nextChart A f tp start (port 2)) bank cap
  have refRun : runCertified A f tp start hE fallback (port 2) hf = some (.inr (bank,refReply)) := by
    simp only [runCertified,first,Option.map_some,afterAtDegree,refReply]
  have entryCap : PrimaryReachedDrive.windowCap (tower A 2)
      (nextChart A f tp start (port 2)).cover = cap := by
    let word₃ := nativeWord A 3 f
    have hw := nativeWord_exact A 3 f hf
    change PrimaryReachedDrive.windowCap (tower A 2) word₃ = cap
    calc
      _ = _ := PrimaryReachedDrive.windowCap_exact (tower A 2) word₃
      _ = cap := by erw [hw,PrimaryWindowChart.degree]
  have H := continued_native_uniform A f tp start hE fallback (port 2) hf hprod bank
    refReply refRun (reader 2)
  dsimp only at H ready
  rw [← reachedCard_exact A 2,entryCap] at H
  dsimp only [nextChart,reachedContext,PrimaryAnchoredDrive.ctx,PrimaryReachedDrive.ctx] at H ready
  rcases H with ⟨_,_,_,_,stop,_⟩ | ⟨_,r',U,drive,_,_,obs⟩
  · cases stop.symm.trans ready
  have same : r' = r :=
    Option.some.inj ((Prod.mk.inj (Sum.inr.inj (drive.symm.trans ready))).2)
  subst r'
  obtain ⟨c,read,proper,_⟩ :=
    IssuedPowerPreflight.anchored_observed_early A f tp hprod start (port 2) 3 cap U r obs
      (reader 2) early
  have words : PrimaryReachedNative.readEarly p (reader 2) r.2 =
      some (readPrimeFieldPolynomial p (reader 2) g,readPrimeFieldPolynomial p (reader 2) b) := by
    simp only [PrimaryReachedNative.readEarly,early,Option.map_some]
  obtain ⟨readG,readB⟩ := Prod.mk.inj (Option.some.inj (words.symm.trans read))
  refine ⟨?_, by simpa only [readG,readB] using proper⟩
  have takeEarly :
      collectReachedAtCard A f tp start port reader (reachedCard p n) cap (cap-3) 2 r =
        PrimaryReachedNative.readEarly p (reader 2) r.2 := by
    cases tag : r.2 with
    | widthSplit _ _ _ => rw [collectReachedAtCard,tag]
    | rank _ _ _ _ _ _ => rw [collectReachedAtCard,tag]
    | homogenizer _ _ _ _ _ => rw [collectReachedAtCard,tag]
    | empty _ => rw [tag] at early; cases early
    | next _ _ _ _ _ => rw [tag] at early; cases early
    | terminal _ _ _ _ _ => rw [tag] at early; cases early
  unfold collectAfterFirstSealGuarded
  dsimp only
  erw [first]
  dsimp only [reachedContext,PrimaryAnchoredDrive.ctx,PrimaryReachedDrive.ctx] at ready ⊢
  erw [ready]
  exact takeEarly.trans words

/-- Read the actual level-three terminal reply after the original first
seal. At a strict coefficient increase the incoming aggregate is the
image of the old witness, on the very vector sent to the guarded solver. -/
theorem collectAfterFirstSealGuarded_levelThree_terminal
    (hE : 1 < orderOf (p : ZMod Q))
    (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) Q)
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (finiteChart : Fintype (Next (tower A 2)))
    (ch₃ : CharP (Next (tower A 2)) p)
    (bank : MountedOwnerLoop.Banks (PrimaryFirstWindow.Coefficient A) n s (a+1))
    (first : FirstPairReceive.runGradeZeroAtDegree (PrimaryPairWindow.firstChart A f tp start hE fallback)
      p (PrimaryPairWindow.cardWord p n) (Q*d)
      (PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf) = some (.inr bank))
    (cs : Fin (a+1) → IssuedPowerPreflight.Fresh (Next (tower A 2)) Q)
    (r : reachedReply A f tp start port 2)
    (ready : let _ : DecidableEq (Next (tower A 2)) := Classical.decEq _
      IssuedPowerPreflight.drive (tower A 2) (reader 2)
        (reachedContext A f tp start port 2) (reachedCard p n 2) bank 3 cap = .inr (cs,some r))
    (w : Fin Q × Fin Q → ℕ) (free checks : ℕ)
    (cells : ∀ i, MountedOwnerSeal.Sealed (Next (tower A 2)) n s (r.1 i).2.v d (source A 3) w)
    (hTag : r.2 = .terminal 3 w free checks cells) :
    ∃ g b, collectAfterFirstSealGuarded A f tp start port reader hE fallback hf = some (g,b) ∧
      ProperSplit h g b := by
  let c₀ := PrimaryPairWindow.firstChart A f tp start hE fallback
  let cert := PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf
  let _ : Fintype (Next (tower A 2)) := finiteChart
  let _ : CharP (Next (tower A 2)) p := ch₃
  let _ : DecidableEq (Next (tower A 2)) := Classical.decEq _
  have hDegree : denseMaskDegree c₀.cover = Q*d := calc
    _ = (denseCertificatePolynomial c₀.cover).natDegree := denseMaskDegree_exact _
    _ = c₀.F.natDegree := congrArg Polynomial.natDegree cert.cover
    _ = _ := cert.width.symm
  have hFirstRun : FirstPairReceive.run c₀ p (PrimaryPairWindow.cardWord p n) = some (.inr bank) := calc
    _ = FirstPairReceive.runAtDegree c₀ p (PrimaryPairWindow.cardWord p n) (Q*d) := by
      unfold FirstPairReceive.run
      rw [hDegree]
    _ = _ := (FirstPairReceive.runGradeZeroAtDegree_eq c₀ p (PrimaryPairWindow.cardWord p n)
      (Q*d) cert).symm.trans first
  have hFirst : MountedOwnerLoop.first c₀ = some (.inr bank) :=
    (PrimaryPairWindow.first_exact A f tp start hE fallback hf hprod).symm.trans hFirstRun
  have hWidth : 1 < s := PrimaryPairWindow.firstIngress_word_width A cert
  let firstPort := FirstPairAssembly.compatiblePolicy Fact.out hE fallback
  let hA := PrimaryAnchoredDrive.first_anchored c₀ bank hFirst
  obtain ⟨r₀,hRun,hExact⟩ := PrimaryFirstOwners.first_issued A tp firstPort (nativeWord A 2 f)
    (nativeWord_exact A 2 f hf) hWidth hprod start
  have hr₀ : r₀ = .inr bank := Option.some.inj (hRun.symm.trans hFirst)
  subst r₀
  obtain ⟨W,_,hBanks,hSum⟩ := hExact
  have hCard := reachedCard_exact A 2
  obtain ⟨V,H⟩ := IssuedPowerPreflight.anchored_after_uniform_seal_with_firstLive A
    f hf tp hprod start (port 2) bank hA W (fun j => ⟨(hBanks j).2.1,(hBanks j).2.2.2.2⟩)
    (reader 2) 3 cap
  dsimp only at H ready
  rw [← hCard] at H
  rcases H with ⟨_,_,_,_,hDrive,_⟩ | ⟨cs',r',hDrive,_,_,obs,hLive⟩
  · cases hDrive.symm.trans ready
  have hr' : r' = r := Option.some.inj ((Prod.mk.inj (Sum.inr.inj (hDrive.symm.trans ready))).2)
  subst r'
  let I₃ := PrimaryWindowChart.coverFact A 3
  let D₃ := PrimaryWindowChart.coverFiniteDim A 3
  let G₃ := PrimaryWindowChart.coverGalois A 3
  let word₃ := nativeWord A 3 f
  have hw := nativeWord_exact A 3 f hf
  have hc : PrimaryReachedDrive.windowCap (tower A 2) word₃ = cap := calc
    _ = _ := PrimaryReachedDrive.windowCap_exact (tower A 2) word₃
    _ = cap := by erw [hw,PrimaryWindowChart.degree]
  have hWindow : 3 ≤ 2+1 ∧ 2+1 ≤ PrimaryReachedDrive.windowCap (tower A 2) word₃ :=
    ⟨by decide, hc.symm ▸ reachedCap_ge_three A⟩
  obtain ⟨rows,ob⟩ := obs
  rw [hTag, ← hc] at ob
  have hne : h ≠ 1 := by
    intro hy
    have H := A.original.degree
    rw [hy,natDegree_one] at H
    exact (Nat.mul_pos (Nat.succ_pos n) A.original.degree_pos).ne' H.symm
  obtain ⟨_,_,_,_,out,_,_,_,_,hNative,hProper,_⟩ :=
    @PrimaryTerminal.native_of_observed K₀ _ _ p n 2 (tower A 2) d s a _ finiteChart ch₃ _ h
      I₃ D₃ G₃ (chart A 3) (PrimaryWindowChart.tame A 3)
      A.original.monic A.original.splits A.original.separable hne word₃ hw hWindow
      (owners A 3 tp) _ V rows start r.1 w free checks cells ob (hLive hSum) (port 2) (reader 2)
  let decode : SignedOuterNative.NativeOut (Next (tower A 2)) p Q → (ZMod p)[X] × (ZMod p)[X] :=
    fun x => match x.2.2 with
    | .inl (g,b) | .inr (_,_,g,b) => (g,b)
  have hCollect : collectAfterFirstSealGuarded A f tp start port reader hE fallback hf = some (decode out) := by
    unfold collectAfterFirstSealGuarded
    dsimp only
    erw [first]
    dsimp only [reachedContext,PrimaryAnchoredDrive.ctx,PrimaryReachedDrive.ctx] at ready ⊢
    erw [ready]
    change collectReachedAtCard A f tp start port reader (reachedCard p n) cap (cap-3) 2 r =
      some (decode out)
    rw [collectReachedAtCard,hTag]
    dsimp only [reachedContext,PrimaryAnchoredDrive.ctx,PrimaryReachedDrive.ctx]
    delta PrimaryTerminal.nativeOf at hNative
    have card₃ : @Fintype.card (Next (tower A 2)) finiteChart = reachedCard p n 2 := hCard.symm
    rw [card₃] at hNative
    simp only [Nat.reduceAdd] at hNative
    conv_lhs =>
      arg 2
      simp only [Nat.reduceAdd]
      erw [hNative]
    simp only [Option.map_some]
    rcases hOut : out.2.2 with ⟨g,b⟩ | ⟨γ,i,g,b⟩ <;> simp only [decode,hOut]
  refine ⟨(decode out).1,(decode out).2,hCollect,?_⟩
  rcases hOut : out.2.2 with ⟨g,b⟩ | ⟨γ,i,g,b⟩ <;>
    simpa only [decode, markedNativeReplyProper, hOut] using hProper

/-- Consume the literal first seal in the level-three guard. Its
split is the collector's exact native result. On readiness the very
same reply enters the collector with its individual signed history.
No condition on any subsequent window is needed. -/
theorem collectAfterFirstSealGuarded_levelThree_cases
    (hE : 1 < orderOf (p : ZMod Q))
    (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) Q)
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (depth : PrimaryCoefficientHandoff.depth p Q 3 = PrimaryCoefficientHandoff.depth p Q 2)
    (finiteChart : Fintype (Next (tower A 2)))
    (ch₃ : CharP (Next (tower A 2)) p)
    (bank : MountedOwnerLoop.Banks (PrimaryFirstWindow.Coefficient A) n s (a+1))
    (first : FirstPairReceive.runGradeZeroAtDegree (PrimaryPairWindow.firstChart A f tp start hE fallback)
      p (PrimaryPairWindow.cardWord p n) (Q*d)
      (PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf) = some (.inr bank)) :
    let _ : DecidableEq (Next (tower A 2)) := Classical.decEq _
    let drive₃ := IssuedPowerPreflight.drive (tower A 2) (reader 2)
      (reachedContext A f tp start port 2) (reachedCard p n 2) bank 3 cap
    (∃ (i : Fin (a+1)) (x : IssuedPowerPreflight.Fresh (Next (tower A 2)) Q)
        (g b : DenseMaskRow (ZMod p) s),
      drive₃ = .inl (.inr (i,x,g,b)) ∧
      collectAfterFirstSealGuarded A f tp start port reader hE fallback hf =
        some (denseCertificatePolynomial g,denseCertificatePolynomial b) ∧
      ProperSplit h (denseCertificatePolynomial g) (denseCertificatePolynomial b)) ∨
    (∃ (cs : Fin (a+1) → IssuedPowerPreflight.Fresh (Next (tower A 2)) Q)
        (r : reachedReply A f tp start port 2) (V : Fin (a+1) → SplitCoverDivisor (source A 3) Q),
      drive₃ = .inr (cs,some r) ∧
      collectAfterFirstSealGuarded A f tp start port reader hE fallback hf =
        collectReachedAtCard A f tp start port reader (reachedCard p n) cap (cap-3) 2 r ∧
      IssuedPowerPreflight.AnchoredObservedOn A f tp hprod start (port 2) 3 cap V r ∧
      (let _ := PrimaryWindowChart.coverFact A 3
       let _ := PrimaryWindowChart.coverFiniteDim A 3
       let _ := PrimaryWindowChart.coverGalois A 3
       ∀ j, MountedOwnerLive.LiveAt (chart A 3) (terminalInfinitySeed (chart A 3)) 1 (V j))) := by
  let c₀ := PrimaryPairWindow.firstChart A f tp start hE fallback
  let cert := PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf
  let _ : Fintype (Next (tower A 2)) := finiteChart
  let _ : CharP (Next (tower A 2)) p := ch₃
  let _ : DecidableEq (Next (tower A 2)) := Classical.decEq _
  have hDegree : denseMaskDegree c₀.cover = Q*d := calc
    _ = (denseCertificatePolynomial c₀.cover).natDegree := denseMaskDegree_exact _
    _ = c₀.F.natDegree := congrArg Polynomial.natDegree cert.cover
    _ = _ := cert.width.symm
  have hFirstRun : FirstPairReceive.run c₀ p (PrimaryPairWindow.cardWord p n) = some (.inr bank) := calc
    _ = FirstPairReceive.runAtDegree c₀ p (PrimaryPairWindow.cardWord p n) (Q*d) := by
      unfold FirstPairReceive.run
      rw [hDegree]
    _ = _ := (FirstPairReceive.runGradeZeroAtDegree_eq c₀ p (PrimaryPairWindow.cardWord p n)
      (Q*d) cert).symm.trans first
  have hFirst : MountedOwnerLoop.first c₀ = some (.inr bank) :=
    (PrimaryPairWindow.first_exact A f tp start hE fallback hf hprod).symm.trans hFirstRun
  have hWidth : 1 < s := PrimaryPairWindow.firstIngress_word_width A cert
  have hCard := reachedCard_exact A 2
  have H := IssuedPowerPreflight.first_plateau_after_seal A depth f hf hWidth tp hprod start
    (FirstPairAssembly.compatiblePolicy Fact.out hE fallback) (port 2) bank hFirst (reader 2) 3 cap
  dsimp only at H ⊢
  rw [← hCard] at H
  rcases H with ⟨i,x,g,b,hDrive,hProper⟩ | ⟨cs,r,V,hDrive,_,_,obs,live⟩
  · refine .inl ⟨i,x,g,b,hDrive,?_,hProper⟩
    unfold collectAfterFirstSealGuarded
    dsimp only
    erw [first]
    dsimp only [reachedContext,PrimaryAnchoredDrive.ctx,PrimaryReachedDrive.ctx] at hDrive ⊢
    erw [hDrive]
  · refine .inr ⟨cs,r,V,hDrive,?_,obs,live.2⟩
    unfold collectAfterFirstSealGuarded
    dsimp only
    erw [first]
    dsimp only [reachedContext,PrimaryAnchoredDrive.ctx,PrimaryReachedDrive.ctx] at hDrive ⊢
    erw [hDrive]

/-- Conditional composition of the first seal, guard, and plateau
collector, retaining the existing interface. The initial and suffix
equalities are incompatible at the actual cap by
`reachedCap_not_full_plateau`; this is not a full-cap success result. -/
theorem collectAfterFirstSealGuarded_plateau_proper
    (hE : 1 < orderOf (p : ZMod Q))
    (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) Q)
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (depth : PrimaryCoefficientHandoff.depth p Q 3 = PrimaryCoefficientHandoff.depth p Q 2)
    (finiteCharts : (i : ℕ) → Fintype (Next (tower A i)))
    (ch : (i : ℕ) → CharP (Next (tower A i)) p)
    (bank : MountedOwnerLoop.Banks (PrimaryFirstWindow.Coefficient A) n s (a+1))
    (first : FirstPairReceive.runGradeZeroAtDegree (PrimaryPairWindow.firstChart A f tp start hE fallback)
      p (PrimaryPairWindow.cardWord p n) (Q*d)
      (PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf) = some (.inr bank))
    (stable : ∀ i : ℕ, 2 ≤ i → i + 2 ≤ cap →
      PrimaryCoefficientHandoff.depth p Q (i+2) = PrimaryCoefficientHandoff.depth p Q (i+1)) :
    ∃ g b, collectAfterFirstSealGuarded A f tp start port reader hE fallback hf = some (g,b) ∧
      ProperSplit h g b := by
  rcases collectAfterFirstSealGuarded_levelThree_cases A f tp start port reader hE fallback hf hprod
      depth (finiteCharts 2) (ch 2) bank first with
    ⟨_,_,g,b,_,out,proper⟩ | ⟨_,r,V,_,out,obs,live⟩
  · exact ⟨denseCertificatePolynomial g,denseCertificatePolynomial b,out,proper⟩
  · obtain ⟨g,b,hRun,proper⟩ := collectReached_plateau_proper A f tp start port reader finiteCharts hf hprod ch
      r V obs live (by decide) (cap-3) (Nat.add_sub_of_le (reachedCap_ge_three A)) stable
    refine ⟨g,b,out.trans ?_,proper⟩
    have hCards : reachedCard p n = (fun i => @Fintype.card _ (finiteCharts i)) := by
      funext i
      let _ : Fintype (Next (tower A i)) := finiteCharts i
      exact reachedCard_exact A i
    rw [hCards]
    exact hRun

/-- Read the first decision on its literal GradeZero reply, without
opening the level-three guard. -/
private theorem collectAfterFirstSealGuarded_first_cases
    (hE : 1 < orderOf (p : ZMod Q))
    (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) Q)
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (ch₂ : CharP (PrimaryFirstWindow.Coefficient A) p) :
    let c₀ := PrimaryPairWindow.firstChart A f tp start hE fallback
    let cert := PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf
    let R : PrimeFieldScalarReader (K := PrimaryFirstWindow.Coefficient A) p := reader 1
    ∃ r : MountedOwnerLoop.Reply (PrimaryFirstWindow.Coefficient A) n s (a+1),
      FirstPairReceive.runGradeZeroAtDegree c₀ p (PrimaryPairWindow.cardWord p n) (Q*d) cert = some r ∧
      match r with
      | .inl (.rank _ _ _ g b _) | .inl (.homogenizer _ _ g b _) =>
        collectAfterFirstSealGuarded A f tp start port reader hE fallback hf =
          some (readPrimeFieldPolynomial p R g, readPrimeFieldPolynomial p R b) ∧
        ProperSplit h (readPrimeFieldPolynomial p R g) (readPrimeFieldPolynomial p R b)
      | .inl _ => False
      | .inr _ => True := by
  dsimp only
  let c₀ := PrimaryPairWindow.firstChart A f tp start hE fallback
  let cert := PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf
  let R : PrimeFieldScalarReader (K := PrimaryFirstWindow.Coefficient A) p := reader 1
  let _ : CharP (PrimaryFirstWindow.Coefficient A) p := ch₂
  have hDegree : denseMaskDegree c₀.cover = Q*d := calc
    _ = (denseCertificatePolynomial c₀.cover).natDegree := denseMaskDegree_exact _
    _ = c₀.F.natDegree := congrArg Polynomial.natDegree cert.cover
    _ = _ := cert.width.symm
  have hGrade : FirstPairReceive.runGradeZeroAtDegree c₀ p (PrimaryPairWindow.cardWord p n)
      (Q*d) cert = MountedOwnerLoop.first c₀ := calc
    _ = FirstPairReceive.runAtDegree c₀ p (PrimaryPairWindow.cardWord p n) (Q*d) :=
      FirstPairReceive.runGradeZeroAtDegree_eq c₀ p (PrimaryPairWindow.cardWord p n) (Q*d) cert
    _ = FirstPairReceive.run c₀ p (PrimaryPairWindow.cardWord p n) := by
      unfold FirstPairReceive.run
      rw [hDegree]
    _ = _ := PrimaryPairWindow.first_exact A f tp start hE fallback hf hprod
  obtain ⟨r,hLoop,auth⟩ := PrimaryFirstOwners.first_issued A tp
    (FirstPairAssembly.compatiblePolicy Fact.out hE fallback) (nativeWord A 2 f)
    (nativeWord_exact A 2 f hf) (PrimaryPairWindow.firstIngress_word_width A cert) hprod start
  have hFirst : FirstPairReceive.runGradeZeroAtDegree c₀ p (PrimaryPairWindow.cardWord p n)
      (Q*d) cert = some r := hGrade.trans hLoop
  have readProper {w g b : (PrimaryFirstWindow.Coefficient A)[X]}
      (H : MarkedOriginalSplit (PrimaryFirstWindow.polynomial A) w g b) :
      ProperSplit h (readPrimeFieldPolynomial p R g) (readPrimeFieldPolynomial p R b) := by
    obtain ⟨_,hProper,hg,hb,_,_,_⟩ :=
      markedEarlyPayload_labels p h A.original.monic A.original.splits H
    rw [← hg,← hb]
    simpa only [readPrimeFieldPolynomial_map] using hProper
  refine ⟨r,hFirst,?_⟩
  cases r with
  | inl stop =>
    cases stop with
    | width _ _ _ => exact False.elim auth
    | empty _ => exact False.elim auth
    | rank _ _ _ _ _ _ =>
      refine ⟨?_,readProper auth⟩
      unfold collectAfterFirstSealGuarded
      dsimp only
      erw [hFirst]
    | homogenizer _ _ _ _ _ =>
      refine ⟨?_,readProper auth⟩
      unfold collectAfterFirstSealGuarded
      dsimp only
      erw [hFirst]
  | inr _ => trivial

/-- The literal first rank or homogenizer stop returns its own
native pair, with no hypothesis about any later coefficient window.
Width and empty cannot arise for this certified first receiver. -/
theorem collectAfterFirstSealGuarded_firstStop_proper
    (hE : 1 < orderOf (p : ZMod Q))
    (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) Q)
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (ch₂ : CharP (PrimaryFirstWindow.Coefficient A) p)
    (stop : MountedOwnerLoop.Stop (PrimaryFirstWindow.Coefficient A))
    (first : FirstPairReceive.runGradeZeroAtDegree (PrimaryPairWindow.firstChart A f tp start hE fallback)
      p (PrimaryPairWindow.cardWord p n) (Q*d)
      (PrimaryPairWindow.firstIngress_scheduled A f tp start hE fallback hf) = some (.inl stop)) :
    let R : PrimeFieldScalarReader (K := PrimaryFirstWindow.Coefficient A) p := reader 1
    match stop with
    | .rank _ _ _ g b _ | .homogenizer _ _ g b _ =>
      collectAfterFirstSealGuarded A f tp start port reader hE fallback hf =
        some (readPrimeFieldPolynomial p R g, readPrimeFieldPolynomial p R b) ∧
      ProperSplit h (readPrimeFieldPolynomial p R g) (readPrimeFieldPolynomial p R b)
    | _ => False := by
  obtain ⟨r,hr,out⟩ := collectAfterFirstSealGuarded_first_cases A f tp start port reader
    hE fallback hf hprod ch₂
  have E : r = .inl stop := Option.some.inj (hr.symm.trans first)
  subst r
  cases stop <;> exact out

/-- Conditional composition from the entire certified entry. At the
actual cap its combined depth premises are incompatible by
`reachedCap_not_full_plateau`. Use `collectAfterFirstSealGuarded_firstStop_proper`
for the genuinely reached first-stop branch without those premises. -/
theorem collectAfterFirstSealGuarded_admitted_plateau_proper
    (hE : 1 < orderOf (p : ZMod Q))
    (fallback : RetainedScalarRootPort (PrimaryFirstWindow.Coefficient A) Q)
    (hf : denseCertificatePolynomial f = h)
    (hprod : (h).map (algebraMap (ZMod p) K₀) = ∏ j, (X-C (tp j)))
    (depth : PrimaryCoefficientHandoff.depth p Q 3 = PrimaryCoefficientHandoff.depth p Q 2)
    (finiteCharts : (i : ℕ) → Fintype (Next (tower A i)))
    (ch : (i : ℕ) → CharP (Next (tower A i)) p)
    (stable : ∀ i : ℕ, 2 ≤ i → i + 2 ≤ cap →
      PrimaryCoefficientHandoff.depth p Q (i+2) = PrimaryCoefficientHandoff.depth p Q (i+1)) :
    ∃ g b, collectAfterFirstSealGuarded A f tp start port reader hE fallback hf = some (g,b) ∧
      ProperSplit h g b := by
  obtain ⟨r,first,out⟩ := collectAfterFirstSealGuarded_first_cases A f tp start port reader
    hE fallback hf hprod (ch 1)
  cases r with
  | inl stop =>
    cases stop with
    | width _ _ _ => exact False.elim out
    | empty _ => exact False.elim out
    | rank _ _ _ _ _ _ => exact ⟨_,_,out⟩
    | homogenizer _ _ _ _ _ => exact ⟨_,_,out⟩
  | inr bank =>
    exact collectAfterFirstSealGuarded_plateau_proper A f tp start port reader hE fallback hf hprod
      depth finiteCharts ch bank first stable

end
end PrimeFieldFactorization.RiemannRoch.PrimaryPairWindow
