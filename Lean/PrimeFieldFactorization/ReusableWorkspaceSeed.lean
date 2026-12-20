import PrimeFieldFactorization.LocalWorkspaceErase

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Only ready bits of the fourteen fixed heads are inspected. No tape
content or tape length is involved in this control decision. -/
def wipeReady (s : WorkWipe) : Bool :=
  (List.ofFn (fun i => decide ((s.words i).phase = .ready))).all id &&
  (List.ofFn (fun i => decide ((s.packets i).phase = .ready))).all id &&
  decide (s.work.phase = .ready)

private theorem readyErase {α : Type} (e : EraseHead α) (h : e.phase = .ready) :
    eraseHeadTick e = (e,[]) := by simp [eraseHeadTick,h]

private theorem wipeReadyIdle (b : WorkWipe) (h : wipeReady b = true) : wipeTick b = (b,[]) := by
  have H := h
  simp only [wipeReady,Bool.and_eq_true,List.all_eq_true] at H
  obtain ⟨⟨W,P⟩,R⟩ := H
  have a (i : Fin 9) : (b.words i).phase = .ready := by
    exact of_decide_eq_true (W _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have p (i : Fin 4) : (b.packets i).phase = .ready := by
    exact of_decide_eq_true (P _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have we : (fun i => (eraseHeadTick (b.words i)).1) = b.words := by
    funext i; rw [readyErase _ (a i)]
  have pe : (fun i => (eraseHeadTick (b.packets i)).1) = b.packets := by
    funext i; rw [readyErase _ (p i)]
  unfold wipeTick
  rw [we,pe,readyErase _ (of_decide_eq_true R)]

/-- Slots 5 and 2 are the same erased physical modulus and initial
accumulator slots of the old bank. Other slots remain untouched. -/
def WorkWipe.putSeed (b : WorkWipe) (modulus zero : EraseHead Bool) : WorkWipe :=
  {b with words := fun i => if i = 5 then modulus else if i = 2 then zero else b.words i}

private theorem seedMod (b : WorkWipe) (x y : EraseHead Bool) :
    (b.putSeed x y).words 5 = x := by simp [WorkWipe.putSeed]
private theorem seedZero (b : WorkWipe) (x y : EraseHead Bool) :
    (b.putSeed x y).words 2 = y := by
  have H : (2 : Fin 9) ≠ 5 := by decide
  simp [WorkWipe.putSeed,H]
private theorem seedReplace (b : WorkWipe) (x y u v : EraseHead Bool) :
    (b.putSeed x y).putSeed u v = b.putSeed u v := by
  have H : ((b.putSeed x y).putSeed u v).words = (b.putSeed u v).words := by
    funext i
    simp only [WorkWipe.putSeed]
    by_cases a : i = 5 <;> by_cases c : i = 2 <;> simp [a,c]
  change WorkWipe.mk ((b.putSeed x y).putSeed u v).words b.packets b.work =
    WorkWipe.mk (b.putSeed u v).words b.packets b.work
  rw [H]

inductive ResetPhase where
  | wiping | load | rewind | ready

/-- The master modulus, two raw inputs, and common output keep their
identity. Only the fourteen already-mounted old work heads are reset. -/
structure WorkspaceReset where
  phase : ResetPhase
  bank : WorkWipe
  master : WordHead
  sourceX : WordHead
  sourceY : WordHead
  sink : PackedHead

private def copyHead (s : EraseHead Bool) (bit : Bool) : EraseHead Bool :=
  {s with past := bit::s.past,rest := []}

private def goBack (s : EraseHead Bool) : EraseHead Bool :=
  match s.past with
  | b::bs => {s with past := bs,rest := b::s.rest}
  | [] => s

/-- Clear the work bank, then physically copy a read-only master modulus
onto the now empty modulus tape while writing zeros on the accumulator
tape. All three seeding heads return to their original left boundary. -/
def workspaceResetTick (s : WorkspaceReset) : WorkspaceReset × List Bool :=
  match s.phase with
  | .wiping =>
    if wipeReady s.bank then ({s with phase := .load},[])
    else ({s with bank := (wipeTick s.bank).1},[])
  | .load =>
    match s.master.rest with
    | [] => ({s with phase := .rewind},[])
    | b::bs =>
      ({s with master := s.master.advance b bs, bank := s.bank.putSeed (copyHead (s.bank.words 5) b) (copyHead (s.bank.words 2) false)},[])
  | .rewind =>
    match s.master.past with
    | [] => ({s with phase := .ready},[])
    | b::bs =>
      ({s with master := ⟨bs,b::s.master.rest⟩, bank := s.bank.putSeed (goBack (s.bank.words 5)) (goBack (s.bank.words 2))},[])
  | .ready => (s,[])

private theorem loadRun (s : WorkspaceReset) (src pre modP zeroP : List Bool) :
    execute workspaceResetTick (src.length+1)
      {s with phase := .load,master := ⟨pre,src⟩, bank := s.bank.putSeed ⟨.ready,modP,[]⟩ ⟨.ready,zeroP,[]⟩} =
    ({s with phase := .rewind,master := ⟨src.reverse++pre,[]⟩, bank := s.bank.putSeed ⟨.ready,src.reverse++modP,[]⟩
              ⟨.ready,List.replicate src.length false++zeroP,[]⟩},[]) := by
  induction src generalizing pre modP zeroP with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [workspaceResetTick,WordHead.advance,seedMod,seedZero,copyHead,seedReplace,ih,List.nil_append]
    simp only [List.reverse_cons,List.replicate_succ',List.append_assoc,List.singleton_append]

private theorem rewindRun (s : WorkspaceReset) (mp zp srcPast suffix mz zz : List Bool)
    (h : mp.length = srcPast.length) (hz : zp.length = srcPast.length) :
    execute workspaceResetTick (srcPast.length+1)
      {s with phase := .rewind,master := ⟨srcPast,suffix⟩, bank := s.bank.putSeed ⟨.ready,mp,mz⟩ ⟨.ready,zp,zz⟩} =
    ({s with phase := .ready,master := ⟨[],srcPast.reverse++suffix⟩, bank := s.bank.putSeed ⟨.ready,[],mp.reverse++mz⟩
              ⟨.ready,[],zp.reverse++zz⟩},[]) := by
  induction srcPast generalizing mp zp suffix mz zz with
  | nil =>
    cases mp <;> cases zp <;> first | rfl | simp_all
  | cons b bs ih =>
    cases mp with
    | nil => simp at h
    | cons x xs =>
      cases zp with
      | nil => simp at hz
      | cons y ys =>
        simp only [List.length_cons,Nat.succ_inj] at h hz
        rw [List.length_cons,execute.eq_2]
        simp only [workspaceResetTick,seedMod,seedZero,goBack,seedReplace]
        have I := ih xs ys (b::suffix) (x::mz) (y::zz) h hz
        rw [I]
        simp [List.reverse_cons,List.append_assoc]

private theorem loadSeeded (b : WorkWipe) (src : List Bool) (outside : WorkspaceReset) :
    execute workspaceResetTick (2*src.length+2)
      {outside with phase := .load,bank := b.putSeed ⟨.ready,[],[]⟩ ⟨.ready,[],[]⟩,master := ⟨[],src⟩} =
      ({outside with phase := .ready,bank := b.putSeed ⟨.ready,[],src⟩ ⟨.ready,[],List.replicate src.length false⟩,master := ⟨[],src⟩},[]) := by
  let s := {outside with bank := b}
  have L := loadRun s src [] [] []
  simp only [s,List.append_nil] at L
  have R := rewindRun s src.reverse (List.replicate src.length false) src.reverse [] [] []
    rfl (by simp)
  simp only [s,List.length_reverse,List.reverse_reverse,List.reverse_replicate,List.append_nil] at R
  rw [show 2*src.length+2 = (src.length+1)+(src.length+1) by omega,execute_add,L]
  dsimp only
  rw [R]
  rfl

private theorem toLoad (s : WorkspaceReset) (k : Nat)
    (h : wipeReady (execute wipeTick k s.bank).1 = true) :
    ∃ j ≤ k+1, execute workspaceResetTick j {s with phase := .wiping} =
      ({s with phase := .load,bank := (execute wipeTick k s.bank).1},(execute wipeTick k s.bank).2) := by
  induction k generalizing s with
  | zero =>
    have H : wipeReady s.bank = true := h
    refine ⟨1,by omega,?_⟩
    simp [execute,workspaceResetTick,H]
  | succ k ih =>
    cases E : wipeReady s.bank with
    | true =>
      have idle (i : Nat) : execute wipeTick i s.bank = (s.bank,[]) := by
        induction i with
        | zero => rfl
        | succ i ih => simp only [execute.eq_2,wipeReadyIdle _ E,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [idle]
      simp [execute,workspaceResetTick,E]
    | false =>
      rw [execute.eq_2] at h ⊢
      obtain ⟨j,hj,H⟩ := ih {s with bank := (wipeTick s.bank).1} h
      have N : workspaceResetTick {s with phase := .wiping} =
        ({s with phase := .wiping,bank := (wipeTick s.bank).1},[]) := by simp [workspaceResetTick,E]
      refine ⟨j+1,by omega,?_⟩
      rw [execute.eq_2,N]
      dsimp only at H ⊢
      rw [H]
      rfl

/-- A ready bank has just the native modulus and zero-accumulator words;
all other work slots stay blank. The very same master and external heads
are preserved. The bound includes both sweeps and the charged handoff. -/
theorem reuseWorkspaceRun (s : WorkspaceReset) (src : List Bool)
    (hm : s.master = ⟨[],src⟩)
    (hw : ∀ i, (s.bank.words i).phase = .gather) (hp : ∀ i, (s.bank.packets i).phase = .gather)
    (hr : s.bank.work.phase = .gather) :
    ∃ k ≤ wipeCap s.bank+2*src.length+3,
      execute workspaceResetTick k {s with phase := .wiping} =
        ({s with phase := .ready,bank := WorkWipe.clean.putSeed ⟨.ready,[],src⟩ ⟨.ready,[],List.replicate src.length false⟩},[]) := by
  have W := wipeRun s.bank hw hp hr
  obtain ⟨j,hj,J⟩ := toLoad s (wipeCap s.bank) (by rw [W]; rfl)
  rw [W] at J
  have idClean : WorkWipe.clean.putSeed ⟨.ready,[],[]⟩ ⟨.ready,[],[]⟩ = WorkWipe.clean := by
    suffices E : (WorkWipe.clean.putSeed ⟨.ready,[],[]⟩ ⟨.ready,[],[]⟩).words = WorkWipe.clean.words by
      change WorkWipe.mk (WorkWipe.clean.putSeed ⟨.ready,[],[]⟩ ⟨.ready,[],[]⟩).words
        WorkWipe.clean.packets WorkWipe.clean.work = _
      rw [E]
    funext i
    simp [WorkWipe.putSeed,WorkWipe.clean]
  have L := loadSeeded WorkWipe.clean src s
  rw [idClean,← hm] at L
  refine ⟨j+(2*src.length+2),by omega,?_⟩
  rw [execute_add,J]
  dsimp only
  rw [L]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape
