import FactorizationAlgebra.MountedToomFlatRootRadixBits
import PrimeFieldFactorization.RadixReductionRun

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- The window board and caller's two further physical word pairs stay
separate. In window mode the existing .site phase is precisely the
admitted reducer-input port, not execution of a residue kernel. -/
inductive FlatDecodeAdmissionMode where
  | choose | window | rewind | bad

structure FlatDecodeAdmissionState (k : Nat) (Lane : Type) where
  mode : FlatDecodeAdmissionMode
  scan : FlatAttachedRadixState k Lane
  count : Bool → ContinuationBitTape
  output : Bool → ContinuationBitTape

/-- The real original count guard uses occupancy before looking at
the data track. Only a true occupied mark moves either count head. -/
def flatDecodeAdmissionTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 3 ↪ Lane) (s : FlatDecodeAdmissionState k Lane) :
    FlatDecodeAdmissionState k Lane × List Bool :=
  match s.mode with
  | .choose =>
    if (s.count false).current then
      if (s.count true).current then
        ({s with mode := .window, scan := {s.scan with phase := .copy}, count := wordBitKeep s.count .right},[])
      else ({s with mode := .bad},[])
    else ({s with mode := .rewind},[])
  | .window =>
    let t := flatAttachedRadixTick wire s.scan
    ({s with scan := t.1},t.2)
  | .rewind | .bad => (s,[])

/-- Exactly one true mark is consumed, or the real original blank/
occupied-zero refusal is taken without touching the window or output.
The pair layout makes sharing a count lane with the window impossible. -/
theorem flatDecodeAdmissionChoose {k : Nat} {Lane : Type} [DecidableEq Lane]
    (wire : Fin 3 ↪ Lane) (s : FlatDecodeAdmissionState k Lane) (count : WordHead)
    (Q : s.mode=.choose) (C : WordBitView s.count count) :
    match count.rest with
    | [] => flatDecodeAdmissionTick wire s=({s with mode := .rewind},[])
    | false::_ => flatDecodeAdmissionTick wire s=({s with mode := .bad},[])
    | true::rs => flatDecodeAdmissionTick wire s=
        ({s with mode := .window,scan := {s.scan with phase := .copy},count := wordBitKeep s.count .right},[]) ∧
        WordBitView (wordBitKeep s.count .right) ⟨true::count.past,rs⟩ := by
  rcases count with ⟨ps,rs⟩
  have Occ := C.current false
  have Bit := C.current true
  cases rs with
  | nil => simp [flatDecodeAdmissionTick,Q,Occ,wordBitRead]
  | cons x rs =>
    cases x
    · simp [flatDecodeAdmissionTick,Q,Occ,Bit,wordBitRead,wordBitCode]
    · refine ⟨?_,wordBitView_gather _ _ _ _ C⟩
      simp [flatDecodeAdmissionTick,Q,Occ,Bit,wordBitRead,wordBitCode]

private theorem decodeScanClock {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (n : Nat) (w : FlatAttachedRadixState k Lane) (c o : Bool → ContinuationBitTape) :
    execute (flatDecodeAdmissionTick b) n ⟨.window,w,c,o⟩ =
      (⟨.window,(execute (flatAttachedRadixTick b) n w).1,c,o⟩,(execute (flatAttachedRadixTick b) n w).2) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [execute.eq_2,flatDecodeAdmissionTick,ih]

/-- The gate after the actual ready window changes control alone. -/
theorem flatDecodeReducerGate {k : Nat} {Lane : Type} [DecidableEq Lane] (b : Fin 3 ↪ Lane)
    (w : FlatAttachedRadixState k Lane) (c o : Bool → ContinuationBitTape) (Q : w.phase=.windowReady) :
    flatDecodeAdmissionTick b ⟨.window,w,c,o⟩=(⟨.window,{w with phase := .site},c,o⟩,[]) := by
  have P : flatOperandPortStep w.phase (fun i => w.bank (b i))=(.site,fun i => w.bank (b i)) := by
    rw [Q]
    rfl
  have E : (flatAttachedRadixTick b w).1.bank=w.bank := by
    funext j
    change (let t := flatOperandPortStep w.phase (fun i => w.bank (b i))
      if j=b 0 then t.2 0 else if j=b 1 then t.2 1 else if j=b 2 then t.2 2 else w.bank j)=w.bank j
    rw [P]
    split
    · rename_i h; rw [h]
    · split
      · rename_i h; rw [h]
      · split
        · rename_i h; rw [h]
        · rfl
  have F : (flatAttachedRadixTick b w).1.phase=.site :=
    (congrArg Prod.fst (flatAttachedRadixTickPorts b w)).trans (congrArg Prod.fst P)
  have G : (flatAttachedRadixTick b w).1={w with phase := .site} := by
    cases w
    simp only [flatAttachedRadixTick] at *
    congr
  change (FlatDecodeAdmissionState.mk .window (flatAttachedRadixTick b w).1 c o,[]) = _
  rw [G]

private theorem decoderWindowLift {S : Type} (R : MountedResidueKernel S) (n : Nat)
    (w : RadixWindow) (count output : WordHead)
    (H : ∀ i<n, (execute radixWindowTick i w).1.phase ≠ .ready) :
    execute (radixDecodeTick R) n (.window w count output) =
      (.window (execute radixWindowTick n w).1 count output,(execute radixWindowTick n w).2) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have N : w.phase ≠ .ready := H 0 (Nat.zero_lt_succ n)
    have E : radixDecodeTick R (.window w count output) =
        (.window (radixWindowTick w).1 count output,(radixWindowTick w).2) := by
      cases w with
      | mk phase p r c =>
        cases phase with
        | copy | back => rfl
        | ready => exact False.elim (N rfl)
    rw [execute.eq_2,E,execute.eq_2]
    dsimp only
    rw [ih]
    intro i I
    have A := H (i+1) (by omega)
    rw [execute.eq_2] at A
    exact A

/-- Original reference decoder, exact time from occupied count mark to
reducer admission, with no supplied completed residue. -/
theorem flatDecodeReferenceAdmit {S : Type} (R : MountedResidueKernel S)
    (ruler src seen marks : List Bool) (output : WordHead) :
    let start : RadixDecodeState S := .choose ⟨⟨[],src⟩,⟨[],ruler⟩,⟨seen,true::marks⟩⟩ ⟨[],[]⟩ output
    let w := flatOperandPreparedWindow ruler src
    execute (radixDecodeTick R) (2*ruler.length+4) start =
      (.reduce (R.enter w.chunk output) ⟨w.product,w.width,⟨true::seen,marks⟩⟩,[]) := by
  intro start w
  let q : RadixWindow := ⟨.copy,⟨[],src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩
  let c : WordHead := ⟨true::seen,marks⟩
  let n := 2*ruler.length+2
  have C : execute radixWindowTick n q = (w,[]) := by
    simpa only [n,q,w,flatOperandPreparedWindow,List.append_nil] using radixWindowRun ruler src []
  have W := decoderWindowLift R n q c output (fun i I => flatOperandWindowEarly ruler src i I)
  rw [C] at W
  rw [show 2*ruler.length+4=(1+n)+1 by dsimp [n]; omega,execute_add,execute_add]
  have A : execute (radixDecodeTick R) 1 start=(.window q c output,[]) := rfl
  rw [A]
  simp only [W,List.nil_append]
  rfl

structure FlatDecodeAdmitted {k : Nat} {Lane : Type} [DecidableEq Lane] (b : Fin 3 ↪ Lane)
    (ruler src seen marks : List Bool) (s out : FlatDecodeAdmissionState k Lane) : Prop where
  window : ∃ w, FlatAttachedRadixReceipt b ruler src {s.scan with phase := .copy} w ∧
    out.scan={w with phase := .site}
  physical : execute (flatDecodeAdmissionTick b) (3*ruler.length+5) s=(out,[])
  mode : out.mode=.window
  phase : out.scan.phase=.site
  count : WordBitView out.count ⟨true::seen,marks⟩
  output : out.output=s.output

/-- Admit the actual first block on the injected physical product,
width, and scratch wires. Only the original count moves; the original
output pair is still unchanged when the reducer may take ownership. -/
theorem mountedToomFlatDecodeAdmit {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : FlatDecodeAdmissionState k Lane) (ruler src seen marks : List Bool)
    (Q : s.mode=.choose) (T : WordBitView s.count ⟨seen,true::marks⟩)
    (X : WordBitView (s.scan.bank (b 0)) ⟨[],src⟩)
    (W : WordBitView (s.scan.bank (b 1)) ⟨[],ruler⟩)
    (C : WordBitView (s.scan.bank (b 2)) ⟨[],[]⟩) :
    ∃ out, FlatDecodeAdmitted b ruler src seen marks s out := by
  let copy : FlatAttachedRadixState k Lane := {s.scan with phase := .copy}
  let count := wordBitKeep s.count .right
  obtain ⟨E,Count⟩ := flatDecodeAdmissionChoose b s ⟨seen,true::marks⟩ Q T
  obtain ⟨ready,A⟩ := flatAttachedRadixExecute b copy ruler src rfl X W C
  let n := 3*ruler.length+3
  let out : FlatDecodeAdmissionState k Lane := ⟨.window,{ready with phase := .site},count,s.output⟩
  have Start : execute (flatDecodeAdmissionTick b) 1 s=(⟨.window,copy,count,s.output⟩,[]) := by
    simpa only [execute.eq_2,execute.eq_1,List.append_nil] using E
  have Middle := decodeScanClock b n copy count s.output
  have AP := A.physical
  change execute (flatAttachedRadixTick b) n copy=(ready,[]) at AP
  rw [AP] at Middle
  have End : execute (flatDecodeAdmissionTick b) 1 ⟨.window,ready,count,s.output⟩=(out,[]) := by
    simpa only [execute.eq_2,execute.eq_1,List.append_nil] using flatDecodeReducerGate b ready count s.output A.phase
  refine ⟨out,⟨⟨ready,A,rfl⟩,?_,rfl,rfl,Count,rfl⟩⟩
  rw [show 3*ruler.length+5=(1+n)+1 by dsimp [n]; omega,execute_add,execute_add,Start]
  simp only [Middle,End,List.nil_append]

structure FlatDecodeAdmittedAt {k : Nat} {Lane : Type} [DecidableEq Lane] (b : Fin 3 ↪ Lane)
    (ruler src pre seen marks : List Bool) (s out : FlatDecodeAdmissionState k Lane) : Prop where
  window : ∃ w, FlatAttachedRadixReceiptAt b ruler src pre {s.scan with phase := .copy} w ∧
    out.scan={w with phase := .site}
  physical : execute (flatDecodeAdmissionTick b) (3*ruler.length+5) s=(out,[])
  mode : out.mode=.window
  phase : out.scan.phase=.site
  count : WordBitView out.count ⟨true::seen,marks⟩
  output : out.output=s.output

/-- Admit the next block at the actual current product cursor on the injected physical product,
width, and scratch wires. Only the original count moves; the original
output pair is still unchanged when the reducer may take ownership. -/
theorem mountedToomFlatDecodeAdmitAt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : FlatDecodeAdmissionState k Lane) (ruler src pre seen marks : List Bool)
    (Q : s.mode=.choose) (T : WordBitView s.count ⟨seen,true::marks⟩)
    (X : WordBitView (s.scan.bank (b 0)) ⟨pre,src⟩)
    (W : WordBitView (s.scan.bank (b 1)) ⟨[],ruler⟩)
    (C : WordBitView (s.scan.bank (b 2)) ⟨[],[]⟩) :
    ∃ out, FlatDecodeAdmittedAt b ruler src pre seen marks s out := by
  let copy : FlatAttachedRadixState k Lane := {s.scan with phase := .copy}
  let count := wordBitKeep s.count .right
  obtain ⟨E,Count⟩ := flatDecodeAdmissionChoose b s ⟨seen,true::marks⟩ Q T
  obtain ⟨ready,A⟩ := flatAttachedRadixExecuteAt b copy ruler src pre rfl X W C
  let n := 3*ruler.length+3
  let out : FlatDecodeAdmissionState k Lane := ⟨.window,{ready with phase := .site},count,s.output⟩
  have Start : execute (flatDecodeAdmissionTick b) 1 s=(⟨.window,copy,count,s.output⟩,[]) := by
    simpa only [execute.eq_2,execute.eq_1,List.append_nil] using E
  have Middle := decodeScanClock b n copy count s.output
  have AP := A.physical
  change execute (flatAttachedRadixTick b) n copy=(ready,[]) at AP
  rw [AP] at Middle
  have End : execute (flatDecodeAdmissionTick b) 1 ⟨.window,ready,count,s.output⟩=(out,[]) := by
    simpa only [execute.eq_2,execute.eq_1,List.append_nil] using flatDecodeReducerGate b ready count s.output A.phase
  refine ⟨out,⟨⟨ready,A,rfl⟩,?_,rfl,rfl,Count,rfl⟩⟩
  rw [show 3*ruler.length+5=(1+n)+1 by dsimp [n]; omega,execute_add,execute_add,Start]
  simp only [Middle,End,List.nil_append]

end PrimeFieldTapeLedger.ReducedAddTape
