import FactorizationAlgebra.MountedToomFixedSchedule

namespace PrimeFieldTapeLedger.ReducedAddTape.NumberedOccupiedOverwrite

open Turing

private def numbering : Fin 6 ≃ (Fin 3 × Bool) :=
  (finProdFinEquiv (m:=3) (n:=2)).symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

def port (i : Fin 3) (v : Bool) : Fin 6 := numbering.symm (i,v)

private def moveOf : ContinuationBitMove → Option Dir
  | .left => some .left
  | .right => some .right
  | .stay => none

private def row (h : Fin 6 → Bool) (a : Fin 3 → ReciprocalHighHeadAction)
    (j : Fin 6) : Bool × Option Dir :=
  let (i,v) := numbering j
  match reciprocalHighHeadInstruction (a i) (fun b => h (port i b)) v with
  | none => (h j,none)
  | some (b,d) => (b,moveOf d)

private def triple (a b c : ReciprocalHighHeadAction) (i : Fin 3) : ReciprocalHighHeadAction :=
  if i=0 then a else if i=1 then b else c

/-- The ruler leads the source and occupied destination by one cell
during rewind. Its left blank stops the return before older history. -/
def machine : FixedBitMultitape (Fin 3) 6 where
  controlFinite := inferInstance
  transition q h :=
    let occ i := h (port i false)
    if q=0 then
      if occ 2 then
        if occ 0 && occ 1 then
          some (0,row h (triple (.keep .right) (.append (h (port 0 true))) (.keep .right)))
        else none
      else some (1,row h (triple .stay .stay (.keep .left)))
    else if q=1 then
      if occ 2 then some (1,row h (triple (.keep .left) (.keep .left) (.keep .left)))
      else some (2,row h (triple .stay .stay (.keep .right)))
    else none

private def bank (a b c : Bool → Tape Bool) (j : Fin 6) : Tape Bool :=
  let (i,v) := numbering j
  if i=0 then a v else if i=1 then b v else c v

private theorem bank_port (a b c : Bool → Tape Bool) (i : Fin 3) (v : Bool) :
    bank a b c (port i v) = if i=0 then a v else if i=1 then b v else c v := by
  simp only [bank,port,Equiv.apply_symm_apply]

private def place (w : WordHead) (v : Bool) : Tape Bool := prepackedWordTape w.past w.rest v

private theorem place_head (p : List Bool) (x v : Bool) (xs : List Bool) :
    (place ⟨p,x::xs⟩ v).head = wordBitCode x v := rfl
private theorem place_blank (p : List Bool) (v : Bool) :
    (place ⟨p,[]⟩ v).head = false := rfl

private theorem moveLeft (p r : List Bool) (x b : Bool) :
    (place ⟨x::p,r⟩ b).move .left = place ⟨p,x::r⟩ b := by
  simp only [place,prepackedWordTape,Tape.mk₂,List.map_cons,Tape.move_left_mk',
    ListBlank.tail_mk,ListBlank.head_mk,List.tail_cons,List.headI_cons,ListBlank.cons_mk]

private theorem moveRight (p r : List Bool) (x b : Bool) :
    (place ⟨p,x::r⟩ b).move .right = place ⟨x::p,r⟩ b := by
  rw [← moveLeft p r x b,Tape.move_left_right]

private theorem writeRight (p rs : List Bool) (old new v : Bool) :
    ((place ⟨p,old::rs⟩ v).write (wordBitCode new v)).move .right =
      place ⟨new::p,rs⟩ v := by
  rw [← moveRight p rs new v]
  rfl

private def standardAct (a : ReciprocalHighHeadAction) (p : Bool → Tape Bool) (v : Bool) :
    Tape Bool :=
  match reciprocalHighHeadInstruction a (fun j => (p j).head) v with
  | none => p v
  | some (x,d) =>
    let t := (p v).write x
    match moveOf d with | none => t | some k => t.move k

private theorem localStep {q q' : Fin 3} (a b c : Bool → Tape Bool)
    (x y z : ReciprocalHighHeadAction)
    (h : machine.transition q (fun j => (bank a b c j).head) =
      some (q',row (fun j => (bank a b c j).head) (triple x y z))) :
    machine.step (q,bank a b c) = some (q',bank (standardAct x a) (standardAct y b) (standardAct z c)) := by
  simp only [FixedBitMultitape.step,h,Option.map_some,Option.some.injEq,
    Prod.mk.injEq,true_and]
  funext j
  generalize Ej : numbering j = iv
  rcases iv with ⟨i,v⟩
  have E : j = port i v := by
    apply numbering.injective
    rw [Ej]
    simp [port]
  subst j
  let pair := if i=0 then a else if i=1 then b else c
  have F (bit : Bool) : bank a b c (port i bit) = pair bit := by
    rw [bank_port]
    by_cases H : i=0
    · simp [pair,H]
    · by_cases H' : i=1 <;> simp [pair,H,H']
  let act := triple x y z i
  have H : bank (standardAct x a) (standardAct y b) (standardAct z c) (port i v) =
      standardAct act pair v := by
    rw [bank_port]
    by_cases H : i=0
    · simp [pair,act,triple,H]
    · by_cases H' : i=1 <;> simp [pair,act,triple,H,H']
  have Row : row (fun j => (bank a b c j).head) (triple x y z) (port i v) =
      match reciprocalHighHeadInstruction act (fun j => (pair j).head) v with
      | none => ((pair v).head,none)
      | some (b,d) => (b,moveOf d) := by
    simp only [row,port,Equiv.apply_symm_apply]
    change (match reciprocalHighHeadInstruction act (fun j => (bank a b c (port i j)).head) v with
      | none => ((bank a b c (port i v)).head,none)
      | some (b,d) => (b,moveOf d)) = _
    simp only [F]
  rw [Row,H,F]
  unfold standardAct
  cases H : reciprocalHighHeadInstruction act (fun j => (pair j).head) v with
  | none => simp [Tape.write_self]
  | some ins => cases ins; rfl

private theorem stayAct (x : Bool → Tape Bool) : standardAct .stay x = x := rfl

private theorem rightAct (x : Bool → Tape Bool) :
    standardAct (.keep .right) x = fun v => (x v).move .right := by
  funext v
  simp [standardAct,reciprocalHighHeadInstruction,moveOf,Tape.write_self]

private theorem leftAct (x : Bool → Tape Bool) :
    standardAct (.keep .left) x = fun v => (x v).move .left := by
  funext v
  simp [standardAct,reciprocalHighHeadInstruction,moveOf,Tape.write_self]

private theorem placedRight (p r : List Bool) (x : Bool) :
    standardAct (.keep .right) (place ⟨p,x::r⟩) = place ⟨x::p,r⟩ :=
  (rightAct _).trans (funext (moveRight p r x))

private theorem placedLeft (p r : List Bool) (x : Bool) :
    standardAct (.keep .left) (place ⟨x::p,r⟩) = place ⟨p,x::r⟩ :=
  (leftAct _).trans (funext (moveLeft p r x))

private theorem placedWrite (p r : List Bool) (x y : Bool) :
    standardAct (.append y) (place ⟨p,x::r⟩) = place ⟨y::p,r⟩ :=
  funext (writeRight p r x y)

def copyCfg (s d r : WordHead) : FixedBitMultitape.Config (Fin 3) 6 :=
  (0,bank (place s) (place d) (place r))

private def backCfg (s d r : WordHead) : FixedBitMultitape.Config (Fin 3) 6 :=
  (1,bank (place s) (place d) (fun v => (place r v).move .left))

def readyCfg (s d r : WordHead) : FixedBitMultitape.Config (Fin 3) 6 :=
  (2,bank (place s) (place d) (place r))

private theorem stepCopy (sp sr dp dr rp rr : List Bool) (a b c : Bool) :
    machine.step (copyCfg ⟨sp,a::sr⟩ ⟨dp,b::dr⟩ ⟨rp,c::rr⟩) =
      some (copyCfg ⟨a::sp,sr⟩ ⟨a::dp,dr⟩ ⟨c::rp,rr⟩) := by
  unfold copyCfg
  refine (localStep (q' := 0) _ _ _ (.keep .right) (.append a) (.keep .right) ?_).trans ?_
  · simp only [machine,bank_port]
    rfl
  · rw [placedRight,placedRight,placedWrite]

private theorem stepStartBack (s d : WordHead) (rp : List Bool) :
    machine.step (copyCfg s d ⟨rp,[]⟩) = some (backCfg s d ⟨rp,[]⟩) := by
  unfold copyCfg backCfg
  refine (localStep (q' := 1) _ _ _ .stay .stay (.keep .left) ?_).trans ?_
  · simp only [machine,bank_port]
    rfl
  · rw [stayAct,stayAct,leftAct]

private theorem stepBack (sp sr dp dr rp rr : List Bool) (a b c : Bool) :
    machine.step (backCfg ⟨a::sp,sr⟩ ⟨b::dp,dr⟩ ⟨c::rp,rr⟩) =
      some (backCfg ⟨sp,a::sr⟩ ⟨dp,b::dr⟩ ⟨rp,c::rr⟩) := by
  unfold backCfg
  have L (v : Bool) := moveLeft rp rr c v
  simp only [L]
  refine (localStep (q' := 1) _ _ _ (.keep .left) (.keep .left) (.keep .left) ?_).trans ?_
  · simp only [machine,bank_port]
    rfl
  · rw [placedLeft,placedLeft,leftAct]

private theorem stepReady (s d : WordHead) (rr : List Bool) :
    machine.step (backCfg s d ⟨[],rr⟩) = some (readyCfg s d ⟨[],rr⟩) := by
  unfold backCfg readyCfg
  refine (localStep (q' := 2) _ _ _ .stay .stay (.keep .right) ?_).trans ?_
  · simp only [machine,bank_port]
    rfl
  · simp only [stayAct,rightAct,Tape.move_left_right]


private theorem afterStep {s t out : FixedBitMultitape.Config (Fin 3) 6} {k : ℕ}
    (h : machine.step s = some t) (T : machine.runToHalt k t = some (k,out)) :
    machine.runToHalt (k+1) s = some (k+1,out) := by
  simp only [FixedBitMultitape.runToHalt,h,T,Option.map_some]

private theorem backRun (r src sp dp sr dr rr : List Bool) (h : src.length = r.length) :
    machine.runToHalt (r.length+1) (backCfg ⟨src++sp,sr⟩ ⟨src++dp,dr⟩ ⟨r,rr⟩) =
      some (r.length+1,readyCfg ⟨sp,src.reverse++sr⟩ ⟨dp,src.reverse++dr⟩ ⟨[],r.reverse++rr⟩) := by
  induction r generalizing src sr dr rr with
  | nil =>
    cases src with
    | nil =>
      apply afterStep (stepReady _ _ _)
      rfl
    | cons a as => simp at h
  | cons c r ih =>
    cases src with
    | nil => simp at h
    | cons a src =>
      have h' : src.length = r.length := by simpa using h
      rw [List.length_cons]
      apply afterStep (stepBack (src++sp) sr (src++dp) dr r rr a a c)
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using
        ih src (a::sr) (a::dr) (c::rr) h'

private theorem copyThen (r src dst sp sr dp dr rp : List Bool)
    (hs : src.length = r.length) (hd : dst.length = r.length)
    (m : ℕ) (out : FixedBitMultitape.Config (Fin 3) 6)
    (h : machine.runToHalt m
      (backCfg ⟨src.reverse++sp,sr⟩ ⟨src.reverse++dp,dr⟩ ⟨r.reverse++rp,[]⟩) = some (m,out)) :
    machine.runToHalt (m+r.length+1)
        (copyCfg ⟨sp,src++sr⟩ ⟨dp,dst++dr⟩ ⟨rp,r⟩) = some (m+r.length+1,out) := by
  induction r generalizing src dst sp dp rp with
  | nil =>
    cases src <;> cases dst
    · simpa only [List.nil_append,List.reverse_nil,List.length_nil,Nat.add_zero] using
        afterStep (stepStartBack ⟨sp,sr⟩ ⟨dp,dr⟩ rp) h
    all_goals simp_all
  | cons c r ih =>
    cases src with
    | nil => simp at hs
    | cons a src =>
      cases dst with
      | nil => simp at hd
      | cons b dst =>
        have hs' : src.length = r.length := by simpa using hs
        have hd' : dst.length = r.length := by simpa using hd
        rw [List.length_cons,Nat.add_succ]
        apply afterStep (stepCopy sp (src++sr) dp (dst++dr) rp r a b c)
        apply ih src dst (a::sp) (a::dp) (c::rp) hs' hd'
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using h

/-- Exactly two standard-tape passes over the occupied window. The
ruler returns to its origin, and neither unrelated history nor the
working source or destination suffix is consumed. -/
theorem mountedOverwrite (r src dst sp sr dp dr : List Bool)
    (hs : src.length = r.length) (hd : dst.length = r.length) :
    machine.runToHalt (2*r.length+2) (copyCfg ⟨sp,src++sr⟩ ⟨dp,dst++dr⟩ ⟨[],r⟩) =
      some (2*r.length+2,readyCfg ⟨sp,src++sr⟩ ⟨dp,src++dr⟩ ⟨[],r⟩) := by
  have B := backRun r.reverse src.reverse sp dp sr dr [] (by simpa using hs)
  simp only [List.length_reverse,List.reverse_reverse] at B
  have T := copyThen r src dst sp sr dp dr [] hs hd (r.length+1) _ (by simpa using B)
  simpa only [show r.length+1+r.length+1 = 2*r.length+2 by omega] using T


private theorem stepShort (sp sr dp rp rr : List Bool) (a c : Bool) :
    machine.step (copyCfg ⟨sp,a::sr⟩ ⟨dp,[]⟩ ⟨rp,c::rr⟩) = none := by
  simp only [copyCfg,FixedBitMultitape.step,machine,bank_port]
  rfl

/-- A missing fourth occupied destination does not look like a zero
digit: first halt is at the third copy, not at a ready configuration. -/
theorem shortDestination_stops :
    machine.runToHalt 10 (copyCfg ⟨[],[true,false,false,false]⟩ ⟨[],[false,false,false]⟩
      ⟨[],[true,true,true,false]⟩) =
      some (3,copyCfg ⟨[false,false,true],[false]⟩ ⟨[false,false,true],[]⟩
        ⟨[true,true,true],[false]⟩) := by
  simp only [FixedBitMultitape.runToHalt,stepCopy,stepShort,Option.map_some,Nat.reduceAdd]


/-- The selected six wires are fixed before the call. The partial
inverse is part of the controller's addressing, not a tape scan. -/
structure LaneSelection (N : Nat) where
  address : Fin 6 ↪ Fin N
  select : Fin N → Option (Fin 6)
  exactSelect : ∀ i j, select i = some j ↔ i = address j

def project {N : Nat} (E : LaneSelection N) (s : FixedBitMultitape.Config (Fin 3) N) :
    FixedBitMultitape.Config (Fin 3) 6 := (s.1, fun j => s.2 (E.address j))

def onBank {N : Nat} (E : LaneSelection N) : FixedBitMultitape (Fin 3) N where
  controlFinite := inferInstance
  transition q h := (machine.transition q (fun j => h (E.address j))).map fun (q',act) =>
    (q',fun i => match E.select i with | none => (h i,none) | some j => act j)

theorem onBank_step_project {N : Nat} (E : LaneSelection N) (s : FixedBitMultitape.Config (Fin 3) N) :
    ((onBank E).step s).map (project E) = machine.step (project E s) := by
  have H (j : Fin 6) : E.select (E.address j) = some j := (E.exactSelect _ _).mpr rfl
  unfold FixedBitMultitape.step onBank project
  dsimp only
  cases h : machine.transition s.1 (fun j => (s.2 (E.address j)).head) with
  | none => rfl
  | some a =>
    rcases a with ⟨q,act⟩
    simp only [Option.map_some,H]

theorem onBank_step_off {N : Nat} (E : LaneSelection N) (s t : FixedBitMultitape.Config (Fin 3) N)
    (h : (onBank E).step s = some t) (i : Fin N) (hi : E.select i = none) :
    t.2 i = s.2 i := by
  unfold FixedBitMultitape.step onBank at h
  dsimp only at h
  cases hr : machine.transition s.1 (fun j => (s.2 (E.address j)).head) with
  | none => rw [hr] at h; contradiction
  | some a =>
    rcases a with ⟨q,act⟩
    simp only [hr,Option.map_some,Option.some.injEq] at h
    rw [← h]
    simp only [hi,Tape.write_self]

theorem onBank_halt_project {N : Nat} (E : LaneSelection N) (fuel : ℕ)
    (s : FixedBitMultitape.Config (Fin 3) N) :
    ((onBank E).runToHalt fuel s).map (fun r => (r.1,project E r.2)) =
      machine.runToHalt fuel (project E s) := by
  induction fuel generalizing s with
  | zero =>
    have H := onBank_step_project E s
    cases hs : (onBank E).step s <;> simp [FixedBitMultitape.runToHalt,hs,← H]
  | succ k ih =>
    have H := onBank_step_project E s
    cases hs : (onBank E).step s with
    | none => simp [FixedBitMultitape.runToHalt,hs,← H]
    | some t =>
      simp only [FixedBitMultitape.runToHalt,hs,← H,Option.map_some,Option.map_map]
      rw [← ih t,Option.map_map]
      rfl

theorem onBank_halt_off {N : Nat} (E : LaneSelection N) (fuel steps : ℕ)
    (s t : FixedBitMultitape.Config (Fin 3) N)
    (h : (onBank E).runToHalt fuel s = some (steps,t)) (i : Fin N) (hi : E.select i = none) :
    t.2 i = s.2 i := by
  induction fuel generalizing s steps with
  | zero =>
    rw [FixedBitMultitape.runToHalt] at h
    split at h
    · exact congrArg (fun z => z.2.2 i) (Option.some.inj h).symm
    · contradiction
  | succ f ih =>
    rw [FixedBitMultitape.runToHalt] at h
    split at h
    · exact congrArg (fun z => z.2.2 i) (Option.some.inj h).symm
    · rename_i next hNext
      obtain ⟨⟨k,last⟩,hRun,eq⟩ := Option.map_eq_some_iff.mp h
      have hlast : last = t := congrArg Prod.snd eq
      subst last
      exact (ih k next hRun).trans (onBank_step_off E s next hNext i hi)

/-- Lift the exact overwrite clock to the caller's existing bank. Only
the actual source, destination and ruler projections are required.
All other tapes, including their cursor and history, are unchanged. -/
theorem mountedOverwriteOnBank {N : Nat} (E : LaneSelection N)
    (s : FixedBitMultitape.Config (Fin 3) N)
    (r src dst sp sr dp dr : List Bool) (hs : src.length = r.length) (hd : dst.length = r.length)
    (hBank : project E s = copyCfg ⟨sp,src++sr⟩ ⟨dp,dst++dr⟩ ⟨[],r⟩) :
    ∃ t, (onBank E).runToHalt (2*r.length+2) s = some (2*r.length+2,t) ∧
      project E t = readyCfg ⟨sp,src++sr⟩ ⟨dp,src++dr⟩ ⟨[],r⟩ ∧
      ∀ i, E.select i = none → t.2 i = s.2 i := by
  have H := onBank_halt_project E (2*r.length+2) s
  rw [hBank,mountedOverwrite r src dst sp sr dp dr hs hd] at H
  obtain ⟨⟨k,t⟩,hRun,eq⟩ := Option.map_eq_some_iff.mp H
  have hk : k = 2*r.length+2 := congrArg Prod.fst eq
  subst k
  exact ⟨t,hRun,congrArg Prod.snd eq,fun i hi => onBank_halt_off E _ _ s t hRun i hi⟩

end PrimeFieldTapeLedger.ReducedAddTape.NumberedOccupiedOverwrite
