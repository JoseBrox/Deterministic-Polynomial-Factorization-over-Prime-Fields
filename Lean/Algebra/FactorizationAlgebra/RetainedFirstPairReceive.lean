module

public import FactorizationAlgebra.RetainedFirstPairLeading
public import FactorizationAlgebra.RetainedMountedOwnerLoop

/-! One original first normalization, then the original selected wrap,
refresh and seal. Only the selected branch visits the ordered owners;
it does not construct their old root tables or finite/leading frames. -/

@[expose] public section

open scoped Polynomial BigOperators
open Polynomial FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.FirstPairReceive

variable {K : Type} [Field K] [DecidableEq K] {n s a m : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "Ix" => (J × J)
local notation "φ" => denseCertificatePolynomial

/-- The selected first wrap needs only the physical bank, not a
root table, reweighted equations, or a boundary matrix. -/
noncomputable def receiveRows (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s)
    (ζ t : K) (bank : J → J → DenseReducedGrades.Entry K Q) (shift : J → ℕ)
    (w : Ix → ℕ) (v : Fin (MountedOwnerNormalize.Size n w F) → K[X]) :
    Option (MountedFirstShared.Received K n s F w shift) :=
  let word := MountedOwnerNormalize.readWord w F v t
  let p := DenseN4Wrap.fromWord (F := F) w f ζ (firstMarkNormTargetRow f t)
    Prod.fst (fun i => (bank i.2 i.1).1) word
  let rows := Vector.ofFn fun b : J => Vector.ofFn fun i : J =>
    (MountedFirstSolve.refreshColumn (bank i b).1,(bank i b).2)
  (DenseN4Central.runRefresh hn f (DenseN4Wrap.firstLinear t) ζ p
    (fun i b => rows[b.val][i.val])).bind fun k =>
      match DenseRefreshPivot.run k shift with
      | .done out spare => some ⟨word,p,k,out,spare⟩
      | _ => none

/-- Reusing the actual old bank returns the same dependent raw wrap,
finite kernel, ordered pivots, and credit, including failure. -/
theorem receiveRows_exact (F : K[X]) (hn : 1 < Q) (f : DenseMaskRow K s)
    (ζ t : K) (input : DenseReducedN4Leading.Input K Q m s) (shift : J → ℕ)
    (w : Ix → ℕ) (v : Fin (MountedOwnerNormalize.Size n w F) → K[X]) :
    receiveRows F hn f ζ t input.finite.rows shift w v =
      MountedFirstShared.receiveSelected F hn f ζ t input shift w v := by
  unfold receiveRows MountedFirstShared.receiveSelected MountedFirstSolve.runPre
    MountedFirstSolve.column MountedFirstSolve.refreshRows
  dsimp only
  cases h : DenseN4Central.runRefresh hn f (DenseN4Wrap.firstLinear t) ζ
      (DenseN4Wrap.fromWord (F := F) w f ζ (firstMarkNormTargetRow f t)
        Prod.fst (fun i => (input.finite.rows i.2 i.1).1) (MountedOwnerNormalize.readWord w F v t))
      (fun i b => (Vector.ofFn fun b : J => Vector.ofFn fun i : J =>
        (MountedFirstSolve.refreshColumn (input.finite.rows i b).1,
          (input.finite.rows i b).2))[b.val][i.val]) with
  | none => rfl
  | some k =>
    simp only [Option.bind_some]
    cases DenseRefreshPivot.run k shift <;> rfl

/-- Only the actual shared selected constructor opens the original
owner bank; other replies keep the old witness words and counts. -/
noncomputable def dispatch (c : MountedOwnerLoop.Chart K n s a) :
    MountedOwnerNormalize.Reply K n c.F →
      Option (MountedFirstShared.Reply K n s a c.F (MountedOwnerSeal.shift n c.d))
  | .widthSplit p g h => some (.widthSplit p g h)
  | .normalized w _ step =>
    match step with
    | .rank r j p g h checks => some (.rank r.val j.val p g h checks)
    | .homogenizer j p g h checks => some (.homogenizer j p g h checks)
    | .empty checks => some (.empty checks)
    | .selected j v checks =>
      (MountedOwnerTraverse.traverse fun i =>
        let t := c.owner i
        receiveRows c.F c.order c.cover c.zeta t (MountedFirstFrame.rows c.order c.cover c.d c.zeta t)
          (MountedOwnerSeal.shift n c.d) w v).map (.continued w j checks)

set_option maxHeartbeats 1600000 in
theorem dispatch_exact (c : MountedOwnerLoop.Chart K n s a)
    (inputs : Fin a → DenseReducedN4Leading.Input K Q a s)
    (hRows : ∀ i, (inputs i).finite.rows = MountedFirstFrame.rows c.order c.cover c.d c.zeta (c.owner i))
    (r : MountedOwnerNormalize.Reply K n c.F) :
    dispatch c r = MountedFirstShared.dispatch c.F c.order c.cover c.zeta c.owner inputs
      (MountedOwnerSeal.shift n c.d) r := by
  cases r with
  | widthSplit => rfl
  | normalized w entries step =>
    cases step with
    | rank | homogenizer | empty => rfl
    | selected j v checks =>
      have H (i : Fin a) :
          receiveRows c.F c.order c.cover c.zeta (c.owner i)
              (MountedFirstFrame.rows c.order c.cover c.d c.zeta (c.owner i))
              (MountedOwnerSeal.shift n c.d) w v =
            MountedFirstShared.receiveSelected c.F c.order c.cover c.zeta (c.owner i) (inputs i)
              (MountedOwnerSeal.shift n c.d) w v := by
        rw [← hRows i,receiveRows_exact]
      let D := MountedOwnerSeal.shift n c.d
      let U := MountedFirstShared.Received K n s c.F w D
      let R := MountedFirstShared.Reply K n s a c.F D
      let finish : (Fin a → Option U) → Option R := fun cell =>
        (MountedOwnerTraverse.traverse cell).map (MountedFirstShared.Reply.continued w j checks)
      exact congrArg finish (funext H)

/-- Dispatch and seal the exact reply of either first finite table. -/
noncomputable def runObserved (c : MountedOwnerLoop.Chart K n s a)
    (observed : Option (MountedOwnerNormalize.Reply K n c.F)) :
    Option (MountedOwnerLoop.Reply K n s a) := do
  let observed ← observed
  let received ← dispatch c observed
  MountedOwnerLoop.sealFirst c received

/-- A single W-1331 normalization. The original owner list remains
available for the selected receiver and the unchanged original seal. -/
noncomputable def runAtDegree (c : MountedOwnerLoop.Chart K n s a) (p cardK d₀ : ℕ) :
    Option (MountedOwnerLoop.Reply K n s a) :=
  runObserved c (FirstPairLeading.runAtDegree c.F c.cover p cardK d₀ c.d c.zeta c.order c.alpha)

noncomputable def run (c : MountedOwnerLoop.Chart K n s a) (p cardK : ℕ) :
    Option (MountedOwnerLoop.Reply K n s a) :=
  runAtDegree c p cardK (denseMaskDegree c.cover)

theorem run_of_normalizer (c : MountedOwnerLoop.Chart K n s a) (p cardK : ℕ)
    (inputs : Fin a → DenseReducedN4Leading.Input K Q a s)
    (hPrepare : MountedOwnerLoop.prepareFirst c = some inputs)
    (hNormalize : FirstPairLeading.run c.F c.cover p cardK c.d c.zeta c.order c.alpha =
      MountedOwnerNormalize.run c.F c.cover c.zeta c.owner inputs c.start) :
    run c p cardK = MountedOwnerLoop.first c := by
  have each := (MountedOwnerTraverse.traverse_exact _ _).mp hPrepare
  have hRows (i : Fin a) : (inputs i).finite.rows =
      MountedFirstFrame.rows c.order c.cover c.d c.zeta (c.owner i) :=
    (FirstPairAssembly.old_parts c.port c.order c.cover c.d c.zeta c.alpha (c.owner i)
      c.owner (inputs i) (each i)).2.2.1
  change (FirstPairLeading.run c.F c.cover p cardK c.d c.zeta c.order c.alpha).bind
      (fun r => (dispatch c r).bind (MountedOwnerLoop.sealFirst c)) = MountedOwnerLoop.first c
  rw [MountedOwnerLoop.first,hPrepare,hNormalize]
  change (MountedOwnerNormalize.run c.F c.cover c.zeta c.owner inputs c.start).bind
      (fun r => (dispatch c r).bind (MountedOwnerLoop.sealFirst c)) =
    ((MountedOwnerNormalize.run c.F c.cover c.zeta c.owner inputs c.start).bind
      (MountedFirstShared.dispatch c.F c.order c.cover c.zeta c.owner inputs
        (MountedOwnerSeal.shift n c.d))).bind (MountedOwnerLoop.sealFirst c)
  rw [← Option.bind_assoc]
  exact congrArg (fun k => ((MountedOwnerNormalize.run c.F c.cover c.zeta c.owner inputs c.start).bind k).bind
    (MountedOwnerLoop.sealFirst c)) (funext (dispatch_exact c inputs hRows))

variable [Fintype K] {p : ℕ} [Fact p.Prime]

/-- Exact first callback for the compatible e>1 policy. The legacy
frame traversal is used only in the proof, never by `run`. -/
theorem run_exact (c : MountedOwnerLoop.Chart K n s a) (cardK : ℕ)
    (hcard : cardK = Fintype.card K) (hf : φ c.cover = c.F) (hv : 1 < s)
    (hm : c.F.Monic) (hs : c.F.Separable) (hd : 1 < c.F.natDegree)
    (hq : (n+1).Prime) (hE : 1 < orderOf (p : ZMod (n+1)))
    (fallback : RetainedScalarRootPort K (n+1))
    (hport : c.port = FirstPairAssembly.compatiblePolicy hq hE fallback)
    (hprod : c.F = ∏ j, (X-C (c.owner j)))
    (ι : ZMod p →+* K) {G : (ZMod p)[X]} (hF : G.map ι = c.F) (hG : G.Splits)
    (inputs : Fin a → DenseReducedN4Leading.Input K (n+1) a s)
    (hPrepare : MountedOwnerLoop.prepareFirst c = some inputs) :
    run c p cardK = MountedOwnerLoop.first c := by
  apply run_of_normalizer c p cardK inputs hPrepare
  have each := (MountedOwnerTraverse.traverse_exact _ _).mp hPrepare
  apply FirstPairLeading.run_exact c.cover hf hv hm hs hd hq hE fallback c.order c.d c.zeta c.alpha
    c.owner hprod cardK inputs hcard ι hF hG
  intro i
  have h := each i
  change MountedFirstFrame.runMountedFirstFrame c.port c.order c.cover c.zeta c.d c.alpha
    (c.owner i) c.owner = some (inputs i) at h
  rw [hport] at h
  exact h

end PrimeFieldFactorization.RiemannRoch.FirstPairReceive
