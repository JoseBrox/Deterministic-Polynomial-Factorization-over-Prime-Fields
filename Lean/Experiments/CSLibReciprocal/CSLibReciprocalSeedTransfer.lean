import CSLibReciprocalSeedDivider
import CSLibDenseOperandPack

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open ConductorRemainderTape.Quotient (Work)

private def seedRoleNumber : Fin 6 ≃ (Fin 3 × Bool) :=
  (finProdFinEquiv (m:=3) (n:=2)).symm.trans
    (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)

def seedPort (j : Fin 3) (b : Bool) : Fin 6 :=
  seedRoleNumber.symm (j,b)

def seedPlace (w : WordHead) (b : Bool) : Tape Bool :=
  toomStandardBitTape (wordBitMount w b)

private theorem seedPlace_mk (w : WordHead) (b : Bool) :
    seedPlace w b = Tape.mk₂ (w.past.map (fun x => wordBitCode x b))
      (w.rest.map (fun x => wordBitCode x b)) := by
  rcases w with ⟨p,r⟩
  cases r <;> rfl

private theorem seedLeft (p r : List Bool) (x b : Bool) :
    (seedPlace ⟨x::p,r⟩ b).move .left = seedPlace ⟨p,x::r⟩ b := by
  simp only [seedPlace_mk,Tape.mk₂,List.map_cons,Tape.move_left_mk',
    ListBlank.tail_mk,ListBlank.head_mk,List.tail_cons,List.headI_cons,ListBlank.cons_mk]

private theorem seedRight (p r : List Bool) (x b : Bool) :
    (seedPlace ⟨p,x::r⟩ b).move .right = seedPlace ⟨x::p,r⟩ b := by
  rw [← seedLeft p r x b,Tape.move_left_right]

private theorem seedAppend (p : List Bool) (x b : Bool) :
    ((seedPlace ⟨p,[]⟩ b).write (wordBitCode x b)).move .right =
      seedPlace ⟨x::p,[]⟩ b := by
  rw [← seedRight p [] x b]
  rfl

private def seedRow (h : Fin 6 → Bool) (a : Option Dir) (b : Option Bool)
    (c : Option Dir × Option Dir) : Fin 6 → Bool × Option Dir := fun j =>
  let (i,v) := seedRoleNumber j
  if i=0 then (h j,a) else if i=1 then
    match b with
    | none => (h j,c.1)
    | some x => (wordBitCode x v,some .right)
  else (h j,c.2)

/-- Only the three pairs (source, destination, ruler) are addressed.
Control 0 is entry, 1 copy, 2 rewind, and 3 first ready. -/
def seedTransferFixed : FixedBitMultitape (Fin 4) 6 where
  controlFinite := inferInstance
  transition q h :=
    let read j := h (seedPort j false)
    let seed := h (seedPort 0 true)
    let row := seedRow h
    if q=0 then some (1,row (some .left) none (none,none))
    else if q=1 then
      if read 2 then
        if read 0 && !read 1 then
          some (1,row (some .left) (some seed) (none,some .right))
        else none
      else if read 0 && !seed && !read 1 then
        some (2,row (some .right) none (some .left,some .left))
      else none
    else if q=2 then
      if read 1 && read 2 && read 0 then
        some (2,row (some .right) none (some .left,some .left))
      else if !read 1 && !read 2 && !read 0 then
        some (3,row none none (some .right,some .right))
      else none
    else none

private def seedThree (s d r : Bool → Tape Bool) : Fin 6 → Tape Bool :=
  fun i => let (j,v) := seedRoleNumber i
    if j=0 then s v else if j=1 then d v else r v

private theorem seedThree_get (s d r : Bool → Tape Bool) (j : Fin 3) (b : Bool) :
    seedThree s d r (seedPort j b) = if j=0 then s b else if j=1 then d b else r b := by
  simp only [seedThree,seedPort,Equiv.apply_symm_apply]

private def seedCopyCfg (xs seen a as : List Bool) : FixedBitMultitape.Config (Fin 4) 6 :=
  (1,seedThree
    (fun b => (seedPlace ⟨xs++[false],seen⟩ b).move .left)
    (seedPlace ⟨seen,[]⟩) (seedPlace ⟨a,as⟩))

private def seedRewindCfg (l xs d a as : List Bool) : FixedBitMultitape.Config (Fin 4) 6 :=
  (2,seedThree (seedPlace ⟨l,xs⟩)
    (fun b => (seedPlace ⟨xs,d⟩ b).move .left)
    (fun b => (seedPlace ⟨a,as⟩ b).move .left))

private def seedReadyCfg (l d a : List Bool) : FixedBitMultitape.Config (Fin 4) 6 :=
  (3,seedThree (seedPlace ⟨l,[]⟩) (seedPlace ⟨[],d⟩) (seedPlace ⟨[],a⟩))

private theorem seedStepIntro {s v t : FixedBitMultitape.Config (Fin 4) 6} {n : Nat}
    (S : seedTransferFixed.step s=some v)
    (H : seedTransferFixed.runToHalt n v=some (n,t)) :
    seedTransferFixed.runToHalt (n+1) s=some (n+1,t) := by
  simp only [FixedBitMultitape.runToHalt,S,H,Option.map_some]

private def seedMove (d : Option Dir) (t : Tape Bool) : Tape Bool :=
  match d with | none => t | some k => t.move k

private def seedWrite (w : Option Bool) (d : Option Dir) (t : Bool → Tape Bool) (b : Bool) : Tape Bool :=
  match w with
  | none => seedMove d (t b)
  | some x => ((t b).write (wordBitCode x b)).move .right

set_option linter.unusedSimpArgs false in
private theorem seedLocalStep (q q' : Fin 4) (s d r : Bool → Tape Bool)
    (a : Option Dir) (b : Option Bool) (c : Option Dir × Option Dir)
    (E : seedTransferFixed.transition q (fun i => (seedThree s d r i).head) =
      some (q',seedRow (fun i => (seedThree s d r i).head) a b c)) :
    seedTransferFixed.step (q,seedThree s d r)=some
      (q',seedThree (fun i => seedMove a (s i)) (seedWrite b c.1 d)
        (fun i => seedMove c.2 (r i))) := by
  simp only [FixedBitMultitape.step,Prod.fst,Prod.snd,E,Option.map_some,Option.some.injEq,
    Prod.mk.injEq,true_and]
  funext j
  generalize K : seedRoleNumber j = t
  rcases t with ⟨i,v⟩
  have E' : j=seedPort i v := seedRoleNumber.injective (K.trans (by simp [seedPort]))
  subst j
  have Row : seedRow (fun j => (seedThree s d r j).head) a b c (seedPort i v) =
      let h := (seedThree s d r (seedPort i v)).head
      if i=0 then (h,a) else if i=1 then
        match b with | none => (h,c.1) | some x => (wordBitCode x v,some .right)
      else (h,c.2) := by
    cases b <;> simp only [seedRow,seedPort,Equiv.apply_symm_apply]
  rw [Row]
  by_cases Z : i=0
  · simp only [seedThree_get,Z,ite_true,Tape.write_self,seedMove]
    cases a <;> rfl
  · by_cases O : i=1
    · subst i
      simp only [seedThree_get,show (1 : Fin 3)≠0 by decide,ite_false,ite_true,seedWrite]
      cases b with
      | none => cases c.1 <;> simp only [seedMove,Tape.write_self]
      | some => rfl
    · simp only [seedThree_get,Z,O,ite_false,seedMove]
      cases c.2 <;> simp only [Tape.write_self]

private theorem seedWriteSome (p : List Bool) (x : Bool) (c : Option Dir) :
    seedWrite (some x) c (seedPlace ⟨p,[]⟩) = seedPlace ⟨x::p,[]⟩ :=
  funext (seedAppend p x)

private theorem seedWriteNone (c : Option Dir) (t : Bool → Tape Bool) :
    seedWrite none c t = fun b => seedMove c (t b) := rfl

private theorem seedCopyDigit (x b : Bool) (xs seen a as : List Bool) :
    seedTransferFixed.step (seedCopyCfg (x::xs) seen a (b::as)) =
      some (seedCopyCfg xs (x::seen) (b::a) as) := by
  have L (i : Bool) := seedLeft (xs++[false]) seen x i
  simp only [seedCopyCfg,List.cons_append,L]
  refine Eq.trans (seedLocalStep 1 1 (seedPlace ⟨xs++[false],x::seen⟩)
    (seedPlace ⟨seen,[]⟩) (seedPlace ⟨a,b::as⟩)
    (some .left) (some x) (none,some .right) ?_) ?_
  · simp only [seedTransferFixed,seedThree_get]
    rfl
  · simp only [seedWriteSome,seedMove,seedRight]

private theorem seedStartRewind (seen a : List Bool) :
    seedTransferFixed.step (seedCopyCfg [] seen a []) =
      some (seedRewindCfg [false] seen [] a []) := by
  unfold seedCopyCfg seedRewindCfg
  refine Eq.trans (seedLocalStep 1 2 _ _ _ (some .right) none (some .left,some .left) ?_) ?_
  · simp only [seedTransferFixed,seedThree_get]
    rfl
  · simp only [List.nil_append,seedWriteNone,seedMove,Tape.move_left_right]

private theorem seedRewindDigit (l xs d a as : List Bool) (x b : Bool) :
    seedTransferFixed.step (seedRewindCfg l (x::xs) d (b::a) as) =
      some (seedRewindCfg (x::l) xs (x::d) a (b::as)) := by
  simp only [seedRewindCfg,seedLeft]
  refine Eq.trans (seedLocalStep 2 2 _ _ _ (some .right) none (some .left,some .left) ?_) ?_
  · simp only [seedTransferFixed,seedThree_get]
    rfl
  · simp only [seedWriteNone,seedMove,seedRight]

private theorem seedStopRewind (l d as : List Bool) :
    seedTransferFixed.step (seedRewindCfg l [] d [] as) =
      some (seedReadyCfg l d as) := by
  unfold seedRewindCfg seedReadyCfg
  refine Eq.trans (seedLocalStep 2 3 _ _ _ none none (some .right,some .right) ?_) ?_
  · simp only [seedTransferFixed,seedThree_get]
    rfl
  · simp only [seedWriteNone,seedMove,Tape.move_left_right]

private theorem seedRewindExact (l xs d a as : List Bool) (H : xs.length=a.length) :
    seedTransferFixed.runToHalt (xs.length+1) (seedRewindCfg l xs d a as) =
      some (xs.length+1,seedReadyCfg (xs.reverse++l) (xs.reverse++d) (a.reverse++as)) := by
  induction xs generalizing l d a as with
  | nil =>
      cases a with
      | nil =>
          rw [FixedBitMultitape.runToHalt,seedStopRewind]
          rfl
      | cons => simp at H
  | cons x xs IH =>
      cases a with
      | nil => simp at H
      | cons b a =>
          have K : xs.length=a.length := by simpa only [List.length_cons,Nat.succ.injEq] using H
          have E := seedStepIntro (seedRewindDigit l xs d a as x b) (IH (x::l) (x::d) a (b::as) K)
          simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using E

private theorem seedCopyExact (xs seen a as : List Bool)
    (H : xs.length=as.length) (K : seen.length=a.length) :
    seedTransferFixed.runToHalt (xs.length+(xs.length+seen.length)+2) (seedCopyCfg xs seen a as) =
      some (xs.length+(xs.length+seen.length)+2,
        seedReadyCfg ((seen.reverse++xs)++[false]) (seen.reverse++xs) (a.reverse++as)) := by
  induction xs generalizing seen a as with
  | nil =>
      cases as with
      | nil =>
          have E := seedStepIntro (seedStartRewind seen a) (seedRewindExact [false] seen [] a [] K)
          simpa only [List.length_nil,Nat.zero_add,List.append_nil,Nat.add_assoc] using E
      | cons => simp at H
  | cons x xs IH =>
      cases as with
      | nil => simp at H
      | cons b as =>
          have H' : xs.length=as.length := by simpa only [List.length_cons,Nat.succ.injEq] using H
          have K' : (x::seen).length=(b::a).length := by simp only [List.length_cons,K]
          have E := seedStepIntro (seedCopyDigit x b xs seen a as) (IH (x::seen) (b::a) as H' K')
          have L : (x::xs).length+((x::xs).length+seen.length)+2 =
              xs.length+(xs.length+(x::seen).length)+2+1 := by simp only [List.length_cons]; omega
          simpa only [L,List.reverse_cons,List.append_assoc,List.singleton_append] using E

/-- All (2w+3) rows are physical, including the first probe and last
left-boundary return. The extra (guard) digit is never written to the
destination. The source and ruler tapes close at their original cursors. -/
theorem seedTransferFixed_exact (seed ruler : List Bool) (L : seed.length=ruler.length) :
    seedTransferFixed.runToHalt (2*seed.length+3)
      (0,seedThree (seedPlace ⟨seed++[false],[]⟩) (seedPlace ⟨[],[]⟩) (seedPlace ⟨[],ruler⟩)) =
      some (2*seed.length+3,seedReadyCfg (seed++[false]) seed ruler) := by
  have B : seedTransferFixed.step
      (0,seedThree (seedPlace ⟨seed++[false],[]⟩) (seedPlace ⟨[],[]⟩) (seedPlace ⟨[],ruler⟩)) =
        some (seedCopyCfg seed [] [] ruler) := by
    exact seedLocalStep 0 1 _ _ _ (some .left) none (none,none) rfl
  have E := seedStepIntro B (seedCopyExact seed [] [] ruler L rfl)
  have K : 2*seed.length+3=seed.length+(seed.length+([] : List Bool).length)+2+1 := by simp only [List.length_nil]; omega
  simpa only [K,List.reverse_nil,List.nil_append] using E

private def seedNumber (n : Nat) : Fin (14+n) ≃ Fin 14 ⊕ Fin n :=
  finSumFinEquiv.symm

def seedDividendLanes (n : Nat) : ResidentTapeLanes 14 (14+n) where
  address i := (seedNumber n).symm (.inl i)
  select j := match seedNumber n j with | .inl i => some i | .inr _ => none
  selected i := by simp
  exactSelect j i H := by
    cases K : seedNumber n j with
    | inl a => simp only [K,Option.some.injEq] at H; simpa only [H] using (seedNumber n).symm_apply_eq.mpr K.symm
    | inr _ => simp only [K,reduceCtorEq] at H

private def seedLaneAddr {n : Nat} {Lane Frame : Type}
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest ruler : Lane) (j : Fin 6) : Fin (14+n) :=
  let (p,b) := seedRoleNumber j
  (seedNumber n).symm
    (if p=0 then .inl (quotientNumber.symm (.inr (false,b)))
     else .inr (number.symm (.inl (if p=1 then dest else ruler,b))))

private def seedLaneSelect {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest ruler : Lane) (j : Fin (14+n)) :
    Option (Fin 6) :=
  match seedNumber n j with
  | .inl i => match quotientNumber i with
      | .inr (false,b) => some (seedPort 0 b)
      | _ => none
  | .inr i => match number i with
      | .inl (l,b) => if l=dest then some (seedPort 1 b)
        else if l=ruler then some (seedPort 2 b) else none
      | .inr _ => none

set_option linter.unusedSimpArgs false in
/-- Fixed old quotient plus two literal resident pair addresses. This
selection depends only on the numbering tables, never on a tape. -/
def seedResidentLanes {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest ruler : Lane) (N : dest≠ruler) :
    ResidentTapeLanes 6 (14+n) where
  address := seedLaneAddr number dest ruler
  select := seedLaneSelect number dest ruler
  selected j := by
    let a := seedRoleNumber j
    have H : seedPort a.1 a.2=j := seedRoleNumber.symm_apply_apply j
    rw [←H]
    generalize a.1 = p
    have Z : (1 : Fin 3)≠0 := by decide
    have O : (2 : Fin 3)≠0 := by decide
    have U : (2 : Fin 3)≠1 := by decide
    have C : p=0 ∨ p=1 ∨ p=2 := by omega
    rcases C with rfl|rfl|rfl <;>
      simp only [seedLaneSelect,seedLaneAddr,seedPort,Equiv.apply_symm_apply,Fin.isValue,
        show (0 : Fin 3)=0 by rfl,Z,O,U,N.symm,ite_true,ite_false,eq_self]
  exactSelect j i H := by
    unfold seedLaneSelect at H
    cases S : seedNumber n j with
    | inl a =>
        cases Q : quotientNumber a with
        | inl _ => simp only [S,Q,reduceCtorEq] at H
        | inr uv =>
            rcases uv with ⟨u,v⟩
            cases u
            · simp only [S,Q,Option.some.injEq] at H
              subst i
              simp only [seedLaneAddr,seedPort,Equiv.apply_symm_apply,ite_true,eq_self]
              rw [←Q,Equiv.symm_apply_apply,←S,Equiv.symm_apply_apply]
            · simp only [S,Q,reduceCtorEq] at H
    | inr a =>
        cases Q : number a with
        | inr _ => simp only [S,Q,reduceCtorEq] at H
        | inl lv =>
            rcases lv with ⟨l,v⟩
            by_cases D : l=dest
            · simp only [S,Q,D,ite_true,Option.some.injEq] at H
              subst i
              simp only [seedLaneAddr,seedPort,Equiv.apply_symm_apply,show (1:Fin 3)≠0 by decide,
                ite_true,ite_false,eq_self,←D,←Q,Equiv.symm_apply_apply,←S]
            · by_cases W : l=ruler
              · simp only [S,Q,D,W,N.symm,ite_true,ite_false,Option.some.injEq] at H
                subst i
                simp only [seedLaneAddr,seedPort,Equiv.apply_symm_apply,show (2:Fin 3)≠0 by decide,
                  show (2:Fin 3)≠1 by decide,ite_false,←W,←Q,Equiv.symm_apply_apply,←S]
              · simp only [S,Q,D,W,ite_false,reduceCtorEq] at H

private theorem residentStepNone {Q : Type} {m n : Nat} (E : ResidentTapeLanes m n)
    (M : FixedBitMultitape Q m) (s : FixedBitMultitape.Config Q n) :
    (residentTapeMachine E M).step s=none ↔ M.step (residentTapeView E s)=none := by
  simp only [FixedBitMultitape.step,residentTapeMachine,residentTapeView,Option.map_eq_none_iff]

private theorem residentStepSome {Q : Type} {m n : Nat} (E : ResidentTapeLanes m n)
    (M : FixedBitMultitape Q m) (s : FixedBitMultitape.Config Q n) (t : FixedBitMultitape.Config Q m)
    (H : M.step (residentTapeView E s)=some t) :
    ∃ b, (residentTapeMachine E M).step s=some b ∧ residentTapeView E b=t ∧
      ∀ j, E.select j=none → b.2 j=s.2 j := by
  obtain ⟨A,B⟩ := residentTapeAdvance E M s
  cases K : (residentTapeMachine E M).step s with
  | none => have L := (residentStepNone E M s).mp K; rw [H] at L; contradiction
  | some b =>
      simp only [FixedBitMultitape.advance,K,H,Option.getD_some] at A B
      exact ⟨b,rfl,A,B⟩

private theorem residentExactHalt {Q : Type} {m n : Nat} (E : ResidentTapeLanes m n)
    (M : FixedBitMultitape Q m) (s : FixedBitMultitape.Config Q n)
    (t : FixedBitMultitape.Config Q m) (fuel ticks : Nat)
    (H : M.runToHalt fuel (residentTapeView E s)=some (ticks,t)) :
    ∃ b, (residentTapeMachine E M).runToHalt fuel s=some (ticks,b) ∧ residentTapeView E b=t ∧
      ∀ j, E.select j=none → b.2 j=s.2 j := by
  induction fuel generalizing s ticks with
  | zero =>
      cases K : M.step (residentTapeView E s) with
      | none =>
          simp only [FixedBitMultitape.runToHalt,K,Option.some.injEq,Prod.mk.injEq] at H
          exact ⟨s,by simp only [FixedBitMultitape.runToHalt,(residentStepNone E M s).mpr K,←H.1],H.2,fun _ _ => rfl⟩
      | some _ => simp only [FixedBitMultitape.runToHalt,K,reduceCtorEq] at H
  | succ fuel IH =>
      cases K : M.step (residentTapeView E s) with
      | none =>
          simp only [FixedBitMultitape.runToHalt,K,Option.some.injEq,Prod.mk.injEq] at H
          exact ⟨s,by simp only [FixedBitMultitape.runToHalt,(residentStepNone E M s).mpr K,←H.1],H.2,fun _ _ => rfl⟩
      | some u =>
          obtain ⟨b,F,V,P⟩ := residentStepSome E M s u K
          cases T : M.runToHalt fuel u with
          | none => simp only [FixedBitMultitape.runToHalt,K,T,Option.map_none,reduceCtorEq] at H
          | some f =>
              rcases f with ⟨i,v⟩
              simp only [FixedBitMultitape.runToHalt,K,T,Option.map_some,Option.some.injEq,Prod.mk.injEq] at H
              obtain ⟨c,C,W,J⟩ := IH b i (by rw [V,T,H.2])
              exact ⟨c,by simp only [FixedBitMultitape.runToHalt,F,C,Option.map_some,H.1],
                W,fun j N => (J j N).trans (P j N)⟩

private abbrev SeedCombinedControl := QuotientMode ⊕ Fin 4

/-- The divider and the serializer share one bank. On original divider
done, the first left probe is the next actual row, not a remount. -/
def seedCombinedFixed {n : Nat} (E : ResidentTapeLanes 6 (14+n)) :
    FixedBitMultitape SeedCombinedControl (14+n) where
  controlFinite := by
    have := quotientFixedMachine.controlFinite
    infer_instance
  transition q h :=
    let next :=
      fun c => ((residentTapeMachine E seedTransferFixed).transition c h).map
        (fun (t,row) => (Sum.inr t,row))
    match q with
    | .inl (.done _) => next 0
    | .inr c => next c
    | .inl c => ((residentTapeMachine (seedDividendLanes n) quotientFixedMachine).transition c h).map
        (fun (t,row) => (Sum.inl t,row))

private abbrev seedDivider (n : Nat) :=
  residentTapeMachine (seedDividendLanes n) quotientFixedMachine

private theorem seedCombinedRightStep {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (s : FixedBitMultitape.Config (Fin 4) (14+n)) :
    (seedCombinedFixed E).step (.inr s.1,s.2) =
      ((residentTapeMachine E seedTransferFixed).step s).map (fun c => (.inr c.1,c.2)) := by
  simp only [FixedBitMultitape.step,seedCombinedFixed,Option.map_map]
  rfl

private theorem seedCombinedEntryStep {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (c : ConductorRemainderTape.Class) (bank : Fin (14+n) → Tape Bool) :
    (seedCombinedFixed E).step (.inl (.done c),bank) =
      (seedCombinedFixed E).step (.inr 0,bank) := rfl

private theorem seedCombinedLeftStep {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (s t : FixedBitMultitape.Config QuotientMode (14+n)) (H : (seedDivider n).step s=some t) :
    (seedCombinedFixed E).step (.inl s.1,s.2)=some (.inl t.1,t.2) := by
  rcases s with ⟨q,b⟩
  have E' : (seedCombinedFixed E).step (.inl q,b) =
      ((seedDivider n).step (q,b)).map (fun c => (.inl c.1,c.2)) := by
    cases q with
    | done c => have F : (seedDivider n).step (.done c,b)=none := rfl
                rw [F] at H; contradiction
    | _ => simp only [FixedBitMultitape.step,seedCombinedFixed,Option.map_map]; rfl
  rw [E',H]; rfl

private theorem seedCombinedRightExact {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (s t : FixedBitMultitape.Config (Fin 4) (14+n)) (fuel ticks : Nat)
    (H : (residentTapeMachine E seedTransferFixed).runToHalt fuel s=some (ticks,t)) :
    (seedCombinedFixed E).runToHalt fuel (.inr s.1,s.2)=some (ticks,(.inr t.1,t.2)) := by
  induction fuel generalizing s ticks with
  | zero =>
      cases K : (residentTapeMachine E seedTransferFixed).step s with
      | none =>
          simp only [FixedBitMultitape.runToHalt,K,Option.some.injEq,Prod.mk.injEq] at H
          simp only [FixedBitMultitape.runToHalt,seedCombinedRightStep,K,Option.map_none,←H.1]
          rw [H.2]
      | some _ => simp only [FixedBitMultitape.runToHalt,K,reduceCtorEq] at H
  | succ fuel IH =>
      cases K : (residentTapeMachine E seedTransferFixed).step s with
      | none =>
          simp only [FixedBitMultitape.runToHalt,K,Option.some.injEq,Prod.mk.injEq] at H
          simp only [FixedBitMultitape.runToHalt,seedCombinedRightStep,K,Option.map_none,←H.1]
          rw [H.2]
      | some u =>
          cases T : (residentTapeMachine E seedTransferFixed).runToHalt fuel u with
          | none => simp only [FixedBitMultitape.runToHalt,K,T,Option.map_none,reduceCtorEq] at H
          | some f =>
              rcases f with ⟨i,v⟩
              simp only [FixedBitMultitape.runToHalt,K,T,Option.map_some,Option.some.injEq,Prod.mk.injEq] at H
              have I := IH u i (by rw [T,H.2])
              simp only [FixedBitMultitape.runToHalt,seedCombinedRightStep,K,Option.map_some,I,H.1]

private theorem seedCombinedEntryExact {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (c : ConductorRemainderTape.Class) (bank : Fin (14+n) → Tape Bool)
    (t : FixedBitMultitape.Config (Fin 4) (14+n)) (fuel ticks : Nat)
    (H : (residentTapeMachine E seedTransferFixed).runToHalt fuel (0,bank)=some (ticks,t))
    (P : 0<ticks) :
    (seedCombinedFixed E).runToHalt fuel (.inl (.done c),bank)=some (ticks,(.inr t.1,t.2)) := by
  have R := seedCombinedRightExact E (0,bank) t fuel ticks H
  have Step : (seedCombinedFixed E).step (.inr 0,bank)≠none := by
    intro N
    cases fuel <;> simp only [FixedBitMultitape.runToHalt,N,Option.some.injEq,Prod.mk.injEq] at R <;> omega
  cases fuel with
  | zero =>
      simp only [FixedBitMultitape.runToHalt] at R
      cases K : (seedCombinedFixed E).step (.inr 0,bank) with
      | none => exact (Step K).elim
      | some => rw [K] at R; contradiction
  | succ f =>
      cases K : (seedCombinedFixed E).step (.inr 0,bank) with
      | none => exact (Step K).elim
      | some => simpa only [FixedBitMultitape.runToHalt,seedCombinedEntryStep,K] using R

/-- Paid transfer from the actual original divider-done control. This
receipt assumes only the three physical views, not a supplied producer
or a second mounted bank. Every outside tape is literally unchanged. -/
theorem mountedReciprocalSeedTransfer {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (c : ConductorRemainderTape.Class) (bank : Fin (14+n) → Tape Bool)
    (seed ruler : List Bool) (L : seed.length=ruler.length)
    (S : ∀ b, bank (E.address (seedPort 0 b))=seedPlace ⟨seed++[false],[]⟩ b)
    (D : ∀ b, bank (E.address (seedPort 1 b))=seedPlace ⟨[],[]⟩ b)
    (R : ∀ b, bank (E.address (seedPort 2 b))=seedPlace ⟨[],ruler⟩ b) :
    ∃ out : Fin (14+n) → Tape Bool,
      (seedCombinedFixed E).runToHalt (2*seed.length+3) (.inl (.done c),bank) =
        some (2*seed.length+3,(.inr 3,out)) ∧
      (∀ j, E.select j=none → out j=bank j) ∧
      (∀ b, out (E.address (seedPort 0 b))=bank (E.address (seedPort 0 b))) ∧
      (∀ b, out (E.address (seedPort 2 b))=bank (E.address (seedPort 2 b))) ∧
      ∃ u : Bool → ContinuationBitTape, WordBitView u ⟨[],seed⟩ ∧
        ∀ b, out (E.address (seedPort 1 b))=toomStandardBitTape (u b) := by
  let cfg : FixedBitMultitape.Config (Fin 4) (14+n) := (0,bank)
  have V : residentTapeView E cfg =
      (0,seedThree (seedPlace ⟨seed++[false],[]⟩) (seedPlace ⟨[],[]⟩) (seedPlace ⟨[],ruler⟩)) := by
    refine Prod.ext rfl ?_
    funext j
    generalize K : seedRoleNumber j = t
    rcases t with ⟨i,b⟩
    have G : j=seedPort i b := seedRoleNumber.injective (K.trans (by simp [seedPort]))
    subst j
    change bank (E.address (seedPort i b))=_
    simp only [seedThree_get]
    have C : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases C with rfl|rfl|rfl
    · exact S b
    · exact D b
    · exact R b
  have M := seedTransferFixed_exact seed ruler L
  rw [←V] at M
  obtain ⟨u,T,U,P⟩ := residentExactHalt E seedTransferFixed cfg _ _ _ M
  have Phase : u.1=3 := congrArg Prod.fst U
  have Run := seedCombinedEntryExact E c bank u _ _ T (by omega)
  have At (i : Fin 3) (b : Bool) := congrFun (congrArg Prod.snd U) (seedPort i b)
  refine ⟨u.2,by simpa only [Phase] using Run,P,?_,?_,wordBitMount ⟨[],seed⟩,
    wordBitMount_view _,?_⟩
  · intro b
    have H : u.2 (E.address (seedPort 0 b))=seedPlace ⟨seed++[false],[]⟩ b := by
      simpa only [residentTapeView,seedReadyCfg,Prod.snd,seedThree_get,ite_true,eq_self] using At 0 b
    exact H.trans (S b).symm
  · intro b
    have H : u.2 (E.address (seedPort 2 b))=seedPlace ⟨[],ruler⟩ b := by
      simpa only [residentTapeView,seedReadyCfg,Prod.snd,seedThree_get,show (2:Fin 3)≠0 by decide,
        show (2:Fin 3)≠1 by decide,ite_false] using At 2 b
    exact H.trans (R b).symm
  · intro b
    change u.2 (E.address (seedPort 1 b))=seedPlace ⟨[],seed⟩ b
    simpa only [residentTapeView,seedReadyCfg,Prod.snd,seedThree_get,show (1:Fin 3)≠0 by decide,
      ite_true,ite_false,eq_self] using At 1 b

private theorem seedCombinedJoin {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (s : FixedBitMultitape.Config QuotientMode (14+n)) (c : ConductorRemainderTape.Class)
    (mid out : Fin (14+n) → Tape Bool) (a b : Nat)
    (A : (seedDivider n).runToHalt a s=some (a,(.done c,mid)))
    (B : (seedCombinedFixed E).runToHalt b (.inl (.done c),mid)=some (b,(.inr 3,out))) :
    (seedCombinedFixed E).runToHalt (a+b) (.inl s.1,s.2)=some (a+b,(.inr 3,out)) := by
  induction a generalizing s with
  | zero =>
      cases K : (seedDivider n).step s with
      | none =>
          simp only [FixedBitMultitape.runToHalt,K,Option.some.injEq,Prod.mk.injEq] at A
          simpa only [Nat.zero_add,A] using B
      | some _ => simp only [FixedBitMultitape.runToHalt,K,reduceCtorEq] at A
  | succ a IH =>
      cases K : (seedDivider n).step s with
      | none => simp only [FixedBitMultitape.runToHalt,K,Option.some.injEq,Prod.mk.injEq,Nat.zero_ne_add_one,false_and] at A
      | some t =>
          cases T : (seedDivider n).runToHalt a t with
          | none => simp only [FixedBitMultitape.runToHalt,K,T,Option.map_none,reduceCtorEq] at A
          | some f =>
              rcases f with ⟨i,v⟩
              simp only [FixedBitMultitape.runToHalt,K,T,Option.map_some,Option.some.injEq,Prod.mk.injEq,
                Nat.succ.injEq] at A
              have I := IH t (by rw [T,A.1,A.2])
              simp only [show a+1+b=(a+b)+1 by omega,FixedBitMultitape.runToHalt,
                seedCombinedLeftStep E s t K,I,Option.map_some]

/-- Only the initial board is assembled from a prepared divider
input and parked resident tapes. Neither intermediate is reconstructed. -/
def seedCombinedInitial {n : Nat} (s : Work) (bank : Fin n → Tape Bool) :
    Fin (14+n) → Tape Bool := fun i =>
  match seedNumber n i with
  | .inl j => (quotientConfig s).2 j
  | .inr j => bank j

private theorem seedCombinedQuotientView {n : Nat} (s : Work) (bank : Fin n → Tape Bool) :
    residentTapeView (seedDividendLanes n) ((quotientConfig s).1,seedCombinedInitial s bank)=quotientConfig s := by
  refine Prod.ext rfl ?_
  funext j
  simp only [residentTapeView,seedDividendLanes,seedCombinedInitial,Equiv.apply_symm_apply]

private def seedFixtureNum := residentDenseNumber 2

private abbrev seedFixtureLane := ResidentDenseLane 2

private def seedFixtureDestination : seedFixtureLane := .inl 1
private def seedFixtureRuler : seedFixtureLane := .inl 4
private def seedFixtureDivisor : seedFixtureLane := .inl 7

private def seedFixtureAddr (l : seedFixtureLane) (b : Bool) : Fin (14+residentDenseTapeCount 2) :=
  (seedNumber _).symm (.inr (seedFixtureNum.symm (.inl (l,b))))

private def seedFixtureBits : List Bool := [false,true,false,false,true,false,false]
private def seedFixtureMarks : List Bool := List.replicate 7 false
private def seedFixtureP : List Bool := canonicalBits 4 7

private def seedFixtureResident (j : Fin (residentDenseTapeCount 2)) : Tape Bool :=
  match seedFixtureNum j with
  | .inl (l,b) =>
      if l=seedFixtureRuler then seedPlace ⟨[],seedFixtureMarks⟩ b
      else if l=seedFixtureDivisor then seedPlace ⟨[],seedFixtureP⟩ b
      else seedPlace ⟨[],[]⟩ b
  | .inr _ => Tape.mk₁ []

private def seedFixtureLayout :=
  seedResidentLanes seedFixtureNum seedFixtureDestination seedFixtureRuler (by decide)

private def seedFixtureStart : Work :=
  ⟨ConductorRemainderTape.start 4 8 128 7 [],[],[],[]⟩

private def seedFixtureQ :=
  quotientFixedMachine.run 89 (quotientConfig seedFixtureStart)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem seedFixtureClock :
    (quotientFixedMachine.runToHalt 89 (quotientConfig seedFixtureStart)).map Prod.fst=some 89 := by
  rfl

private theorem seedFixtureQExact :
    quotientFixedMachine.runToHalt 89 (quotientConfig seedFixtureStart)=some (89,seedFixtureQ) := by
  cases E : quotientFixedMachine.runToHalt 89 (quotientConfig seedFixtureStart) with
  | none => have C := seedFixtureClock; rw [E] at C; contradiction
  | some z =>
      rcases z with ⟨i,t⟩
      have C := seedFixtureClock
      rw [E] at C
      have H : i=89 := Option.some.inj C
      subst i
      exact congrArg (fun u => some (89,u)) (quotientFixedMachine.runToHalt_spec _ _ _ _ E).1.symm

private theorem seedFixtureQuotient :
    seedFixtureQ.1=.done .other ∧
      ∀ b, seedFixtureQ.2 (quotientNumber.symm (.inr (false,b))) =
        seedPlace ⟨seedFixtureBits++[false],[]⟩ b := by
  obtain ⟨rows,_,_,_,_,Run,_⟩ :=
    mountedReciprocalSeedQuotient 4 7 7 [] (by decide) (by decide)
  change seedFixtureQ=_ at Run
  have B : canonicalBits 7 (2^7/7)=seedFixtureBits := by decide
  rw [Run,B]
  refine ⟨rfl,?_⟩
  intro b
  simp only [quotientConfig,Equiv.apply_symm_apply]
  rfl

private theorem seedFixtureDestAddr (b : Bool) :
    seedFixtureLayout.address (seedPort 1 b)=seedFixtureAddr seedFixtureDestination b := by
  simp only [seedFixtureLayout,seedResidentLanes,seedLaneAddr,seedPort,Equiv.apply_symm_apply,
    seedFixtureAddr,show (1:Fin 3)≠0 by decide,ite_false,ite_true,eq_self]
private theorem seedFixtureRulerAddr (b : Bool) :
    seedFixtureLayout.address (seedPort 2 b)=seedFixtureAddr seedFixtureRuler b := by
  simp only [seedFixtureLayout,seedResidentLanes,seedLaneAddr,seedPort,Equiv.apply_symm_apply,
    seedFixtureAddr,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,ite_false]
private theorem seedFixtureSrcAddr (b : Bool) :
    seedFixtureLayout.address (seedPort 0 b)=
      (seedDividendLanes (residentDenseTapeCount 2)).address (quotientNumber.symm (.inr (false,b))) := by
  simp only [seedFixtureLayout,seedResidentLanes,seedLaneAddr,seedPort,Equiv.apply_symm_apply,
    seedDividendLanes,ite_true,eq_self]

private theorem seedFixtureParkPort (l : seedFixtureLane) (b : Bool)
    (D : l≠seedFixtureDestination) (R : l≠seedFixtureRuler) :
    seedFixtureLayout.select (seedFixtureAddr l b)=none := by
  simp only [seedFixtureAddr,seedFixtureLayout,seedResidentLanes,seedLaneSelect,Equiv.apply_symm_apply,D,R,ite_false]

private theorem seedFixtureInitialPark (l : seedFixtureLane) (b : Bool) :
    (seedDividendLanes (residentDenseTapeCount 2)).select (seedFixtureAddr l b)=none := by
  simp only [seedFixtureAddr,seedDividendLanes,Equiv.apply_symm_apply]

private theorem seedFixtureInitialAt (l : seedFixtureLane) (b : Bool) :
    seedCombinedInitial seedFixtureStart seedFixtureResident (seedFixtureAddr l b) =
      if l=seedFixtureRuler then seedPlace ⟨[],seedFixtureMarks⟩ b
      else if l=seedFixtureDivisor then seedPlace ⟨[],seedFixtureP⟩ b
      else seedPlace ⟨[],[]⟩ b := by
  simp only [seedCombinedInitial,seedFixtureAddr,seedFixtureResident,Equiv.apply_symm_apply]

/-- Genuine original divider plus transfer on the same initially
numbered bank. Pair 1 contains seven occupied LSB bits of 18, pair 4
retains seven occupied zero marks, and pair 7 still contains 7. -/
theorem actual_w7_p7_resident_seed :
    let start := seedCombinedInitial seedFixtureStart seedFixtureResident
    ∃ out : Fin (14+residentDenseTapeCount 2) → Tape Bool,
      (seedCombinedFixed seedFixtureLayout).runToHalt 106
        (.inl (quotientConfig seedFixtureStart).1,start)=some (106,(.inr 3,out)) ∧
      (∃ u : Bool → ContinuationBitTape, WordBitView u ⟨[],seedFixtureBits⟩ ∧
        ∀ b, out (seedFixtureAddr seedFixtureDestination b)=toomStandardBitTape (u b)) ∧
      (∀ b, out (seedFixtureAddr seedFixtureRuler b)=seedPlace ⟨[],seedFixtureMarks⟩ b) ∧
      (∀ b, out (seedFixtureAddr seedFixtureDivisor b)=seedPlace ⟨[],seedFixtureP⟩ b) := by
  intro start
  let cfg := ((quotientConfig seedFixtureStart).1,start)
  have H := seedFixtureQExact
  rw [←seedCombinedQuotientView seedFixtureStart seedFixtureResident] at H
  obtain ⟨mid,A,V,Park⟩ := residentExactHalt _ quotientFixedMachine cfg seedFixtureQ 89 89 H
  have Mode : mid.1=.done .other := (congrArg Prod.fst V).trans seedFixtureQuotient.1
  have At (l : seedFixtureLane) (b : Bool) := (Park _ (seedFixtureInitialPark l b)).trans (seedFixtureInitialAt l b)
  have S (b : Bool) : mid.2 (seedFixtureLayout.address (seedPort 0 b)) =
      seedPlace ⟨seedFixtureBits++[false],[]⟩ b := by
    rw [seedFixtureSrcAddr]
    exact (congrFun (congrArg Prod.snd V) _).trans (seedFixtureQuotient.2 b)
  have D (b : Bool) : mid.2 (seedFixtureLayout.address (seedPort 1 b))=seedPlace ⟨[],[]⟩ b :=
    (seedFixtureDestAddr b).symm ▸ At seedFixtureDestination b
  have R (b : Bool) : mid.2 (seedFixtureLayout.address (seedPort 2 b))=seedPlace ⟨[],seedFixtureMarks⟩ b :=
    (seedFixtureRulerAddr b).symm ▸ At seedFixtureRuler b
  obtain ⟨out,B,Q,_,R',u,U,O⟩ :=
    mountedReciprocalSeedTransfer seedFixtureLayout .other mid.2 seedFixtureBits seedFixtureMarks rfl S D R
  rw [show mid=(.done .other,mid.2) from Prod.ext Mode rfl] at A
  refine ⟨out,seedCombinedJoin seedFixtureLayout cfg .other mid.2 out 89 17 A B,
    ⟨u,U,?_⟩,?_,?_⟩
  · intro b
    simpa only [seedFixtureDestAddr] using O b
  · intro b
    simpa only [seedFixtureRulerAddr] using (R' b).trans (R b)
  · intro b
    exact (Q _ (seedFixtureParkPort seedFixtureDivisor b (by decide) (by decide))).trans (At seedFixtureDivisor b)


private def seedPrepPrivate (m n : Lean.Name) : Lean.Name :=
  (Lean.Name.num (`_private ++ m) 0) ++ n

local macro "seed_origin " m:ident x:ident : term =>
  pure ⟨Lean.mkIdent (seedPrepPrivate m.getId x.getId)⟩

private abbrev seedDividerColumn :=
  seed_origin CSLibReciprocalSeedDivider PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.columnBits

private abbrev seedDividerWorkColumn :=
  seed_origin CSLibReciprocalSeedDivider PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.workColumn

/-- The two start-preparation scans have the same head motions.
The only difference is the fixed column alphabet and where its first
cursor is after the simultaneous rewind. -/
structure SeedPrepAlphabet (m : Nat) where
  start : Fin m → Bool
  digit : Bool → Fin m → Bool
  stop : Fin m → Bool
  afterStart : Bool

private def prepNumber (m : Nat) : Fin (2+m) ≃ Bool ⊕ Fin m :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finTwoEquiv (Equiv.refl _))

private def prepBank {m : Nat} (s : Bool → Tape Bool) (d : Fin m → Tape Bool) :
    Fin (2+m) → Tape Bool :=
  fun i => Sum.elim s d (prepNumber m i)

private def prepRow {m : Nat} (h : Fin (2+m) → Bool) (s d : Option Dir)
    (w : Option (Fin m → Bool)) : Fin (2+m) → Bool × Option Dir := fun i =>
  match prepNumber m i with
  | .inl _ => (h i,s)
  | .inr j => (w.elim (h i) (fun f => f j),d)

/-- Scan an occupied input and return both cursors. No packed bit word
or width counter is read by the finite controller. -/
def seedPrepScan {m : Nat} (F : SeedPrepAlphabet m) : FixedBitMultitape (Fin 4) (2+m) where
  controlFinite := inferInstance
  transition q h :=
    let x := fun b => h ((prepNumber m).symm (.inl b))
    if q=0 then some (1,prepRow h none (some .right) (some F.start))
    else if q=1 then
      if x false then some (1,prepRow h (some .right) (some .right) (some (F.digit (x true))))
      else some (2,prepRow h (some .left) (some .left) (some F.stop))
    else if q=2 then
      if x false then some (2,prepRow h (some .left) (some .left) none)
      else some (3,prepRow h (some .right) (if F.afterStart then some .right else none) none)
    else none

private theorem prepGetLeft {m : Nat} (s : Bool → Tape Bool) (d : Fin m → Tape Bool) (b : Bool) :
    prepBank s d ((prepNumber m).symm (.inl b))=s b := by
  simp only [prepBank,Equiv.apply_symm_apply,Sum.elim_inl]

private theorem prepLocalStep {m : Nat} (F : SeedPrepAlphabet m)
    (q q' : Fin 4) (s : Bool → Tape Bool) (d : Fin m → Tape Bool)
    (a b : Option Dir) (w : Option (Fin m → Bool))
    (E : (seedPrepScan F).transition q (fun i => (prepBank s d i).head) =
      some (q',prepRow (fun i => (prepBank s d i).head) a b w)) :
    (seedPrepScan F).step (q,prepBank s d) =
      some (q',prepBank (fun i => seedMove a (s i))
        (fun i => seedMove b (match w with | none => d i | some c => (d i).write (c i)))) := by
  simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
  funext i
  generalize K : prepNumber m i = z
  have H := (prepNumber m).symm_apply_eq.mpr K.symm
  rw [←H]
  cases z with
  | inl v =>
      cases a <;> simp only [prepRow,prepBank,Equiv.apply_symm_apply,Sum.elim_inl,
        Tape.write_self,seedMove]
  | inr j =>
      cases w <;> cases b <;> simp only [prepRow,prepBank,Equiv.apply_symm_apply,Sum.elim_inr,
        Tape.write_self,seedMove,Option.elim_none,Option.elim_some]

private theorem prepPutRight (L : List Bool) (x : Bool) :
    ((Tape.mk₂ L []).write x).move .right = Tape.mk₂ (x::L) [] := rfl

private theorem prepPutHere (L : List Bool) (x : Bool) :
    (Tape.mk₂ L []).write x = Tape.mk₂ L [x] := rfl

private theorem prepMoveLeft (L R : List Bool) (x : Bool) :
    (Tape.mk₂ (x::L) R).move .left = Tape.mk₂ L (x::R) := by
  simp only [Tape.mk₂,Tape.move_left_mk',ListBlank.tail_mk,ListBlank.head_mk,
    List.tail_cons,List.headI_cons,ListBlank.cons_mk]

private theorem prepMoveRight (L R : List Bool) (x : Bool) :
    (Tape.mk₂ L (x::R)).move .right = Tape.mk₂ (x::L) R := by
  rw [←prepMoveLeft L R x,Tape.move_left_right]

private def prepCopyCfg {m : Nat} (F : SeedPrepAlphabet m) (l r : List Bool) :
    FixedBitMultitape.Config (Fin 4) (2+m) :=
  (1,prepBank (seedPlace ⟨l,r⟩) (fun i => Tape.mk₂ (l.map (fun x => F.digit x i)++[F.start i]) []))

private def prepBackCfg {m : Nat} (F : SeedPrepAlphabet m) (l r : List Bool) :
    FixedBitMultitape.Config (Fin 4) (2+m) :=
  (2,prepBank (fun b => (seedPlace ⟨l,r⟩ b).move .left)
    (fun i => (Tape.mk₂ (l.map (fun x => F.digit x i)++[F.start i])
      (r.map (fun x => F.digit x i)++[F.stop i])).move .left))

private def prepReadyCfg {m : Nat} (F : SeedPrepAlphabet m) (r : List Bool) :
    FixedBitMultitape.Config (Fin 4) (2+m) :=
  (3,prepBank (seedPlace ⟨[],r⟩) (fun i =>
    if F.afterStart then Tape.mk₂ [F.start i] (r.map (fun x => F.digit x i)++[F.stop i])
    else Tape.mk₂ [] (F.start i::(r.map (fun x => F.digit x i)++[F.stop i]))))

private theorem prepCopyDigit {m : Nat} (F : SeedPrepAlphabet m) (l r : List Bool) (x : Bool) :
    (seedPrepScan F).step (prepCopyCfg F l (x::r))=some (prepCopyCfg F (x::l) r) := by
  unfold prepCopyCfg
  refine Eq.trans (prepLocalStep F 1 1 _ _ (some .right) (some .right) (some (F.digit x)) ?_) ?_
  · simp only [seedPrepScan,prepGetLeft]
    rfl
  · simp only [seedMove,seedRight,prepPutRight,List.map_cons,List.cons_append]

private theorem prepCopyEnd {m : Nat} (F : SeedPrepAlphabet m) (l : List Bool) :
    (seedPrepScan F).step (prepCopyCfg F l [])=some (prepBackCfg F l []) := by
  unfold prepCopyCfg prepBackCfg
  refine Eq.trans (prepLocalStep F 1 2 _ _ (some .left) (some .left) (some F.stop) ?_) ?_
  · simp only [seedPrepScan,prepGetLeft]
    rfl
  · simp only [seedMove,prepPutHere,List.map_nil,List.nil_append]

private theorem prepBackDigit {m : Nat} (F : SeedPrepAlphabet m) (l r : List Bool) (x : Bool) :
    (seedPrepScan F).step (prepBackCfg F (x::l) r)=some (prepBackCfg F l (x::r)) := by
  simp only [prepBackCfg,seedLeft,List.map_cons,List.cons_append,prepMoveLeft]
  refine Eq.trans (prepLocalStep F 2 2 _ _ (some .left) (some .left) none ?_) rfl
  simp only [seedPrepScan,prepGetLeft]
  rfl

private theorem prepProbe (r : List Bool) (b : Bool) :
    ((seedPlace ⟨[],r⟩ b).move .left).head=false := rfl

private theorem prepBackEnd {m : Nat} (F : SeedPrepAlphabet m) (r : List Bool) :
    (seedPrepScan F).step (prepBackCfg F [] r)=some (prepReadyCfg F r) := by
  unfold prepBackCfg prepReadyCfg
  refine Eq.trans (prepLocalStep F 2 3 _ _ (some .right)
    (if F.afterStart then some .right else none) none ?_) ?_
  · simp only [seedPrepScan,prepGetLeft,prepProbe]
    rfl
  · simp only [seedMove,Tape.move_left_right,List.map_nil,List.nil_append,prepMoveLeft]
    cases F.afterStart <;> simp only [Bool.false_eq_true,ite_true,ite_false,prepMoveRight]

private theorem prepStepIntro {m : Nat} (F : SeedPrepAlphabet m)
    {s u t : FixedBitMultitape.Config (Fin 4) (2+m)} {n : Nat}
    (S : (seedPrepScan F).step s=some u)
    (R : (seedPrepScan F).runToHalt n u=some (n,t)) :
    (seedPrepScan F).runToHalt (n+1) s=some (n+1,t) := by
  simp only [FixedBitMultitape.runToHalt,S,R,Option.map_some]

private theorem prepBackExact {m : Nat} (F : SeedPrepAlphabet m) (l r : List Bool) :
    (seedPrepScan F).runToHalt (l.length+1) (prepBackCfg F l r) =
      some (l.length+1,prepReadyCfg F (l.reverse++r)) := by
  induction l generalizing r with
  | nil => rw [FixedBitMultitape.runToHalt,prepBackEnd]; rfl
  | cons x l IH =>
      have E := prepStepIntro F (prepBackDigit F l r x) (IH (x::r))
      simpa only [List.length_cons,List.reverse_cons,List.append_assoc,List.singleton_append] using E

private theorem prepCopyExact {m : Nat} (F : SeedPrepAlphabet m) (l r : List Bool) :
    (seedPrepScan F).runToHalt (r.length+(r.length+l.length)+2) (prepCopyCfg F l r) =
      some (r.length+(r.length+l.length)+2,prepReadyCfg F (l.reverse++r)) := by
  induction r generalizing l with
  | nil =>
      have E := prepStepIntro F (prepCopyEnd F l) (prepBackExact F l [])
      simpa only [List.length_nil,Nat.zero_add,List.append_nil,Nat.add_assoc] using E
  | cons x r IH =>
      have E := prepStepIntro F (prepCopyDigit F l r x) (IH (x::l))
      have K : (x::r).length+((x::r).length+l.length)+2 =
          r.length+(r.length+(x::l).length)+2+1 := by simp only [List.length_cons]; omega
      simpa only [K,List.reverse_cons,List.append_assoc,List.singleton_append] using E

/-- Two passes, including physical marked-input rewind and all three
fences. Every occupied zero is copied as a real column. -/
theorem seedPrepScan_exact {m : Nat} (F : SeedPrepAlphabet m) (bits : List Bool) :
    (seedPrepScan F).runToHalt (2*bits.length+3)
      (0,prepBank (seedPlace ⟨[],bits⟩) (fun _ => Tape.mk₂ [] [])) =
      some (2*bits.length+3,prepReadyCfg F bits) := by
  have S : (seedPrepScan F).step (0,prepBank (seedPlace ⟨[],bits⟩) (fun _ => Tape.mk₂ [] [])) =
      some (prepCopyCfg F [] bits) := prepLocalStep F 0 1 _ _ none (some .right) (some F.start) rfl
  have E := prepStepIntro F S (prepCopyExact F [] bits)
  have K : 2*bits.length+3=bits.length+(bits.length+([] : List Bool).length)+2+1 := by
    simp only [List.length_nil]; omega
  simpa only [K,List.reverse_nil,List.nil_append] using E

private def prepSource {m : Nat} (b : Bool) : Fin (2+m) :=
  (prepNumber m).symm (.inl b)

private def prepDestination {m : Nat} (i : Fin m) : Fin (2+m) :=
  (prepNumber m).symm (.inr i)

private def prepWord {m : Nat} (F : SeedPrepAlphabet m) (bits : List Bool) (i : Fin m) : Tape Bool :=
  if F.afterStart then Tape.mk₂ [F.start i] (bits.map (fun x => F.digit x i)++[F.stop i])
  else Tape.mk₂ [] (F.start i::(bits.map (fun x => F.digit x i)++[F.stop i]))

private theorem mountedSeedPrepScan {m N : Nat} (F : SeedPrepAlphabet m)
    (E : ResidentTapeLanes (2+m) N) (bank : Fin N → Tape Bool) (bits : List Bool)
    (S : ∀ b, bank (E.address (prepSource b))=seedPlace ⟨[],bits⟩ b)
    (D : ∀ i, bank (E.address (prepDestination i))=Tape.mk₂ [] []) :
    ∃ out : Fin N → Tape Bool,
      (residentTapeMachine E (seedPrepScan F)).runToHalt (2*bits.length+3) (0,bank) =
        some (2*bits.length+3,(3,out)) ∧
      (∀ j, E.select j=none → out j=bank j) ∧
      (∀ b, out (E.address (prepSource b))=bank (E.address (prepSource b))) ∧
      (∀ i, out (E.address (prepDestination i))=prepWord F bits i) := by
  let cfg : FixedBitMultitape.Config (Fin 4) N := (0,bank)
  have V : residentTapeView E cfg=(0,prepBank (seedPlace ⟨[],bits⟩) (fun _ => Tape.mk₂ [] [])) := by
    refine Prod.ext rfl ?_
    funext j
    generalize K : prepNumber m j=t
    have H := (prepNumber m).symm_apply_eq.mpr K.symm
    rw [←H]
    cases t with
    | inl b => exact (S b).trans (prepGetLeft _ _ b).symm
    | inr i =>
        change bank (E.address (prepDestination i))=prepBank _ _ (prepDestination i)
        simpa only [prepDestination,prepBank,Equiv.apply_symm_apply,Sum.elim_inr] using D i
  have P := seedPrepScan_exact F bits
  rw [←V] at P
  obtain ⟨u,T,U,K⟩ := residentExactHalt E (seedPrepScan F) cfg _ _ _ P
  have Ph : u.1=3 := congrArg Prod.fst U
  have At j := congrFun (congrArg Prod.snd U) j
  have U' : u=(3,u.2) := Prod.ext Ph rfl
  refine ⟨u.2,by rw [←U']; exact T,K,?_,?_⟩
  · intro b
    have J : u.2 (E.address (prepSource b))=seedPlace ⟨[],bits⟩ b := by
      simpa only [residentTapeView,prepSource,prepReadyCfg,Prod.snd,prepGetLeft] using At (prepSource b)
    exact J.trans (S b).symm
  · intro i
    simpa only [residentTapeView,prepDestination,prepReadyCfg,Prod.snd,
      prepBank,Equiv.apply_symm_apply,Sum.elim_inr,prepWord] using At (prepDestination i)

private def prepResidentAddress {n : Nat} {Lane Frame : Type}
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (l : Lane) (b : Bool) : Fin (14+n) :=
  (seedNumber n).symm (.inr (number.symm (.inl (l,b))))

private def prepDividerAddress (n : Nat) (a : QuotientAddr) : Fin (14+n) :=
  (seedDividendLanes n).address (quotientNumber.symm a)

private def prepAddr {m n : Nat} {Lane Frame : Type}
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (l : Lane) (dest : Fin m → QuotientAddr)
    (i : Fin (2+m)) : Fin (14+n) :=
  match prepNumber m i with
  | .inl b => prepResidentAddress number l b
  | .inr j => prepDividerAddress n (dest j)

private def prepSelect {m n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (l : Lane) (decode : QuotientAddr → Option (Fin m))
    (i : Fin (14+n)) : Option (Fin (2+m)) :=
  match seedNumber n i with
  | .inl j => (decode (quotientNumber j)).map prepDestination
  | .inr j => match number j with
      | .inl (x,b) => if x=l then some (prepSource b) else none
      | .inr _ => none

private def prepBind {m n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (l : Lane)
    (dest : Fin m → QuotientAddr) (decode : QuotientAddr → Option (Fin m))
    (L : ∀ j, decode (dest j)=some j) (R : ∀ a j, decode a=some j → dest j=a) :
    ResidentTapeLanes (2+m) (14+n) where
  address := prepAddr number l dest
  select := prepSelect number l decode
  selected i := by
    cases K : prepNumber m i with
    | inl b =>
        have H := (prepNumber m).symm_apply_eq.mpr K.symm
        simp only [prepAddr,K,prepSelect,prepResidentAddress,Equiv.apply_symm_apply,ite_true,eq_self,prepSource,H]
    | inr j =>
        have H := (prepNumber m).symm_apply_eq.mpr K.symm
        simp only [prepAddr,K,prepSelect,prepDividerAddress,seedDividendLanes,Equiv.apply_symm_apply,L,
          Option.map_some,prepDestination,H]
  exactSelect i j H := by
    unfold prepSelect at H
    cases K : seedNumber n i with
    | inl a =>
        cases D : decode (quotientNumber a) with
        | none => simp only [K,D,Option.map_none,reduceCtorEq] at H
        | some z =>
            simp only [K,D,Option.map_some,Option.some.injEq] at H
            subst j
            simp only [prepAddr,prepDestination,prepDividerAddress,seedDividendLanes,
              Equiv.apply_symm_apply,R _ _ D,Equiv.symm_apply_apply,←K]
    | inr a =>
        cases M : number a with
        | inr _ => simp only [K,M,reduceCtorEq] at H
        | inl z =>
            rcases z with ⟨l',b⟩
            by_cases E : l'=l
            · simp only [K,M,E,ite_true,eq_self,Option.some.injEq] at H
              subst j
              simp only [prepAddr,prepSource,Equiv.apply_symm_apply,prepResidentAddress,←E,←M,
                Equiv.symm_apply_apply,←K]
            · simp only [K,M,E,ite_false,reduceCtorEq] at H

private def prepNumeratorAddress (i : Fin 2) : QuotientAddr :=
  .inl (.inl (finTwoEquiv i))
private def prepNumeratorSelect : QuotientAddr → Option (Fin 2)
  | .inl (.inl b) => some (finTwoEquiv.symm b)
  | _ => none
private def prepModulusAddress (i : Fin 8) : QuotientAddr :=
  .inl (.inr i)
private def prepModulusSelect : QuotientAddr → Option (Fin 8)
  | .inl (.inr i) => some i
  | _ => none

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
private def prepNumeratorLanes {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (ruler : Lane) :=
  prepBind number ruler prepNumeratorAddress prepNumeratorSelect
    (by intro i; simp only [prepNumeratorSelect,prepNumeratorAddress,Equiv.symm_apply_apply])
    (by intro x i H; rcases x with (b|j)|j <;>
      simp only [prepNumeratorSelect,Option.some.injEq,reduceCtorEq] at H
        <;> simp only [← H,prepNumeratorAddress,Equiv.apply_symm_apply])

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
private def prepModulusLanes {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (divisor : Lane) :=
  prepBind number divisor prepModulusAddress prepModulusSelect (fun _ => rfl)
    (by intro x i H; rcases x with (b|j)|j <;>
      simp only [prepModulusSelect,Option.some.injEq,reduceCtorEq] at H
        <;> simp only [← H,prepModulusAddress])

private def prepNumeratorAlphabet : SeedPrepAlphabet 2 :=
  ⟨fun i => wordBitCode true (finTwoEquiv i),
    fun _ i => wordBitCode false (finTwoEquiv i),fun _ => false,false⟩

private def prepModulusAlphabet : SeedPrepAlphabet 8 :=
  ⟨seedDividerColumn (some .start), fun b => seedDividerColumn (some (.raw ⟨false,false,b⟩)),
   seedDividerColumn (some .stop),true⟩

def seedNumeratorPrep {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (ruler : Lane) :=
  residentTapeMachine (prepNumeratorLanes number ruler) (seedPrepScan prepNumeratorAlphabet)

def seedModulusPrep {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (divisor : Lane) :=
  residentTapeMachine (prepModulusLanes number divisor) (seedPrepScan prepModulusAlphabet)

private theorem prepAddressLeft {m n : Nat} {Lane Frame : Type}
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (l : Lane) (dest : Fin m → QuotientAddr) (b : Bool) :
    prepAddr number l dest (prepSource b)=prepResidentAddress number l b := by
  simp only [prepAddr,prepSource,Equiv.apply_symm_apply]

private theorem prepAddressRight {m n : Nat} {Lane Frame : Type}
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (l : Lane) (dest : Fin m → QuotientAddr) (j : Fin m) :
    prepAddr number l dest (prepDestination j)=prepDividerAddress n (dest j) := by
  simp only [prepAddr,prepDestination,Equiv.apply_symm_apply]

private theorem prepSelectedDivider {m n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (l : Lane) (decode : QuotientAddr → Option (Fin m))
    (a : QuotientAddr) :
    prepSelect number l decode (prepDividerAddress n a)=(decode a).map prepDestination := by
  simp only [prepSelect,prepDividerAddress,seedDividendLanes,Equiv.apply_symm_apply]

private theorem prepPreserveResident {m n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (l : Lane)
    (encode : Fin m → QuotientAddr) (decode : QuotientAddr → Option (Fin m))
    (before after : Fin (14+n) → Tape Bool)
    (S : ∀ b, after (prepAddr number l encode (prepSource b)) =
      before (prepAddr number l encode (prepSource b)))
    (P : ∀ j, prepSelect number l decode j=none → after j=before j) (j : Fin n) :
    after ((seedNumber n).symm (.inr j))=before ((seedNumber n).symm (.inr j)) := by
  cases E : number j with
  | inr f => exact P _ (by simp only [prepSelect,Equiv.apply_symm_apply,E])
  | inl v =>
      rcases v with ⟨l',b⟩
      by_cases H : l'=l
      · subst l'
        have A := S b
        rw [prepAddressLeft,prepResidentAddress,←E,Equiv.symm_apply_apply] at A
        exact A
      · exact P _ (by simp only [prepSelect,Equiv.apply_symm_apply,E,H,ite_false])

/-- The divider-ready view describes only an authenticated boundary;
the paid scans, not this constructor, write the physical tapes. -/
def seedPreparedWork (ruler divisor : List Bool) : Work :=
  ⟨ConductorRemainderTape.ready .zero (true::ruler.map (fun _ => false))
    (divisor.map (fun b => ⟨false,false,b⟩)) [],[],[],[]⟩

private theorem seedPreparedInput (ruler divisor : List Bool) (b : Bool) :
    (quotientConfig (seedPreparedWork ruler divisor)).2 (quotientNumber.symm (.inl (.inl b))) =
      prepWord prepNumeratorAlphabet ruler (finTwoEquiv.symm b) := by
  simp only [quotientConfig,Equiv.apply_symm_apply,prepWord,prepNumeratorAlphabet,Bool.false_eq_true,ite_false]
  change seedPlace ⟨[],true::ruler.map (fun _ => false)⟩ b = _
  rw [seedPlace_mk]
  simp only [List.map_cons,List.map_map,Function.comp_def]
  have A (xs : List Bool) : Tape.mk₂ [] (xs++[false])=Tape.mk₂ [] xs := by
    have H : BlankExtends xs (xs++[false]) := ⟨1,rfl⟩
    have C : ListBlank.mk (xs++[false])=ListBlank.mk xs := Quotient.sound (Or.inr H)
    exact congrArg (Tape.mk' (ListBlank.mk [])) C
  exact (A (wordBitCode true b::List.map (fun _ => wordBitCode false b) ruler)).symm

private theorem prepWorkColumn_mk (L R : List Cell) (j : Fin 8) :
    toomStandardBitTape (seedDividerWorkColumn L R j) =
    Tape.mk₂ (L.map (fun x => seedDividerColumn (some x) j))
      (R.map (fun x => seedDividerColumn (some x) j)) := by
  cases R <;> rfl

private theorem seedPreparedModulus (ruler divisor : List Bool) (j : Fin 8) :
    (quotientConfig (seedPreparedWork ruler divisor)).2 (quotientNumber.symm (.inl (.inr j))) =
      prepWord prepModulusAlphabet divisor j := by
  simp only [quotientConfig,Equiv.apply_symm_apply]
  change toomStandardBitTape (seedDividerWorkColumn [Cell.start]
    ((divisor.map (fun b => (⟨false,false,b⟩ : Digit))).map Cell.raw++[Cell.stop]) j) = _
  rw [prepWorkColumn_mk]
  simp only [prepWord,prepModulusAlphabet,ite_true,List.map_cons,List.map_nil,List.map_append,
    List.map_map,Function.comp_def]

private theorem seedPreparedOutput (ruler divisor : List Bool) (v b : Bool) :
    (quotientConfig (seedPreparedWork ruler divisor)).2 (quotientNumber.symm (.inr (v,b))) =
      Tape.mk₂ [] [] := by
  cases v <;> simp only [quotientConfig,Equiv.apply_symm_apply] <;> rfl

/-- Actual contiguous physical preparation on one expanded bank.
The two tape clocks are kept separate, and each restores its real
resident input. Only the original divider tracks become populated. -/
theorem mountedReciprocalSeedPreparation {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (r p : Lane)
    (ruler divisor : List Bool) (bank : Fin (14+n) → Tape Bool)
    (R : ∀ b, bank (prepResidentAddress number r b)=seedPlace ⟨[],ruler⟩ b)
    (P : ∀ b, bank (prepResidentAddress number p b)=seedPlace ⟨[],divisor⟩ b)
    (Blank : ∀ a, bank (prepDividerAddress n a)=Tape.mk₂ [] []) :
    ∃ (mid out : Fin (14+n) → Tape Bool),
      (seedNumeratorPrep number r).runToHalt (2*ruler.length+3) (0,bank) =
        some (2*ruler.length+3,(3,mid)) ∧
      (seedModulusPrep number p).runToHalt (2*divisor.length+3) (0,mid) =
        some (2*divisor.length+3,(3,out)) ∧
      residentTapeView (seedDividendLanes n) (.ready .zero,out)=
        quotientConfig (seedPreparedWork ruler divisor) ∧
      ∀ j : Fin n, out ((seedNumber n).symm (.inr j))=bank ((seedNumber n).symm (.inr j)) := by
  let X := prepNumeratorLanes number r
  let Y := prepModulusLanes number p
  have XS (b : Bool) : bank (X.address (prepSource b))=seedPlace ⟨[],ruler⟩ b := by
    change bank (prepAddr number r prepNumeratorAddress (prepSource b))=_
    rw [prepAddressLeft]
    exact R b
  have XD (j : Fin 2) : bank (X.address (prepDestination j))=Tape.mk₂ [] [] := by
    change bank (prepAddr number r prepNumeratorAddress (prepDestination j))=_
    rw [prepAddressRight]
    exact Blank _
  have XP (a : QuotientAddr) (E : prepNumeratorSelect a=none) :
      X.select (prepDividerAddress n a)=none := by
    change prepSelect number r prepNumeratorSelect _=none
    rw [prepSelectedDivider,E]
    rfl
  have YP (a : QuotientAddr) (E : prepModulusSelect a=none) :
      Y.select (prepDividerAddress n a)=none := by
    change prepSelect number p prepModulusSelect _=none
    rw [prepSelectedDivider,E]
    rfl
  obtain ⟨mid,L,I,S,N⟩ := mountedSeedPrepScan prepNumeratorAlphabet X bank ruler XS XD
  have H := prepPreserveResident number r prepNumeratorAddress prepNumeratorSelect bank mid S I
  have YS (b : Bool) : mid (Y.address (prepSource b))=seedPlace ⟨[],divisor⟩ b := by
    change mid (prepAddr number p _ (prepSource b))=_
    rw [prepAddressLeft]
    exact (H _).trans (P b)
  have YD (j : Fin 8) : mid (Y.address (prepDestination j))=Tape.mk₂ [] [] := by
    change mid (prepAddr number p _ (prepDestination j))=_
    rw [prepAddressRight]
    exact (I _ (XP _ rfl)).trans (Blank _)
  obtain ⟨out,Q,U,V,W⟩ := mountedSeedPrepScan prepModulusAlphabet Y mid divisor YS YD
  have J := prepPreserveResident number p prepModulusAddress prepModulusSelect mid out V U
  refine ⟨mid,out,L,Q,Prod.ext rfl ?_,fun j => (J j).trans (H j)⟩
  funext i
  generalize K : quotientNumber i=a
  have E := quotientNumber.symm_apply_eq.mpr K.symm
  rw [←E]
  change out (prepDividerAddress n a)=(quotientConfig _).2 (quotientNumber.symm a)
  rcases a with (b|j)|⟨v,b⟩
  · have B := N (finTwoEquiv.symm b)
    change mid (prepAddr number r prepNumeratorAddress (prepDestination (finTwoEquiv.symm b)))=_ at B
    rw [prepAddressRight,prepNumeratorAddress,Equiv.apply_symm_apply] at B
    exact (U _ (YP _ rfl)).trans (B.trans (seedPreparedInput ruler divisor b).symm)
  · have B := W j
    change out (prepAddr number p prepModulusAddress (prepDestination j))=_ at B
    rw [prepAddressRight,prepModulusAddress] at B
    exact B.trans (seedPreparedModulus ruler divisor j).symm
  · exact (U _ (YP _ rfl)).trans
      ((I _ (XP _ rfl)).trans ((Blank _).trans (seedPreparedOutput ruler divisor v b).symm))


private abbrev seedF7Tapes := 14+residentDenseTapeCount 2

private def seedF7FieldLane : Fin 8 → Fin 21 :=
  ![17,18,7,4,6,9,19,20]

private def seedF7Fields : Fin 8 → List Bool :=
  ![(canonicalBits 3 6)++canonicalBits 3 5,(canonicalBits 3 6)++canonicalBits 3 2,
    seedFixtureP,seedFixtureMarks,[true,true,true],List.replicate 3 false,
    List.replicate 3 false,List.replicate 4 false]

private def seedF7LoadPort : Fin 8 × Bool ↪ Fin seedF7Tapes :=
  ⟨fun (i,b) => seedFixtureAddr (.inl (seedF7FieldLane i)) b,by
    rintro ⟨i,b⟩ ⟨j,c⟩ E
    have H := Sum.inl.inj (seedFixtureNum.symm.injective
      (Sum.inr.inj ((seedNumber _).symm.injective E)))
    have K : Function.Injective seedF7FieldLane := by decide
    have C : b=c := congrArg Prod.snd H
    exact Prod.ext (K (Sum.inl.inj (congrArg Prod.fst H))) C⟩

private noncomputable def seedF7Loaded : Fin seedF7Tapes → Tape Bool :=
  (seed_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticPrepackedBank)
    seedF7LoadPort seedF7Fields 8

private def seedF7Wire := bootWire (List.ofFn seedF7Fields)

private def seedF7Loader :=
  prepackedMultitape (seedNumeratorPrep seedFixtureNum seedFixtureRuler) 0
    (fun i b => seedF7LoadPort (i,b))

private theorem seedF7LoadedAt (i : Fin 8) (b : Bool) :
    seedF7Loaded (seedF7LoadPort (i,b))=seedPlace ⟨[],seedF7Fields i⟩ b := by
  unfold seedF7Loaded
  rw [(seed_origin CSLibReciprocalCost
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_selected),ite_eq_left i.isLt]
  exact prepackedWordTape_eq _ _ _

private theorem seedF7LoadedAway (j : Fin seedF7Tapes)
    (H : ∀ i b, seedF7LoadPort (i,b)≠j) : seedF7Loaded j=Tape.mk₂ [] [] := by
  unfold seedF7Loaded
  rw [(seed_origin CSLibReciprocalCost
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_blank) seedF7LoadPort seedF7Fields 8 j H]
  rfl

private theorem seedF7LoadRun :
    seedF7Loader.run 140 (prepackedInitial 0 seedF7Wire) =
      prepackedLift (Tape.mk₂ seedF7Wire.reverse []) (0,seedF7Loaded) := by
  exact (seed_origin CSLibReciprocalResidentF7
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentLoadRoute)
    (seedNumeratorPrep seedFixtureNum seedFixtureRuler) 0 seedF7LoadPort seedF7Fields seedF7Loaded rfl

private theorem seedF7NotLoaded (l : seedFixtureLane) (b : Bool)
    (H : ∀ i, (Sum.inl (seedF7FieldLane i) : seedFixtureLane)≠l) :
    seedF7Loaded (seedFixtureAddr l b)=Tape.mk₂ [] [] := by
  refine seedF7LoadedAway _ (fun i v E => H i ?_)
  exact congrArg Prod.fst (Sum.inl.inj (seedFixtureNum.symm.injective
    (Sum.inr.inj ((seedNumber _).symm.injective E))))

private theorem seedF7AuxBlank (a : QuotientAddr) :
    seedF7Loaded (prepDividerAddress (residentDenseTapeCount 2) a)=Tape.mk₂ [] [] := by
  refine seedF7LoadedAway _ ?_
  intro i b E
  cases (seedNumber _).symm.injective E

private theorem seedF7InitialSource :
    seedPreparedWork seedFixtureMarks seedFixtureP=seedFixtureStart := rfl

private theorem seedF7NoSeed :
    ∀ b, seedF7Loaded (seedFixtureAddr seedFixtureDestination b)=Tape.mk₂ [] [] := by
  intro b
  refine seedF7NotLoaded _ b ?_
  intro i E
  have K : ∀ j, seedF7FieldLane j≠1 := by decide
  exact K i (Sum.inl.inj E)

private theorem seedF7JoinedAfterPrep (inBank : Fin seedF7Tapes → Tape Bool)
    (Q : residentTapeView (seedDividendLanes _) (.ready .zero,inBank) = quotientConfig seedFixtureStart)
    (B : ∀ j : Fin (residentDenseTapeCount 2),
      inBank ((seedNumber _).symm (.inr j))=seedF7Loaded ((seedNumber _).symm (.inr j))) :
    ∃ out : Fin seedF7Tapes → Tape Bool,
      (seedCombinedFixed seedFixtureLayout).runToHalt 106 (.inl (.ready .zero),inBank) =
        some (106,(.inr 3,out)) ∧
      (∀ b, out (seedFixtureAddr seedFixtureDestination b)=seedPlace ⟨[],seedFixtureBits⟩ b) ∧
      (∀ l b, l≠seedFixtureDestination → l≠seedFixtureRuler →
        out (seedFixtureAddr l b)=seedF7Loaded (seedFixtureAddr l b)) ∧
      (∀ j : Fin (residentDenseTapeCount 2),
        (∀ b, seedFixtureNum j≠.inl (seedFixtureDestination,b)) →
        out ((seedNumber _).symm (.inr j))=seedF7Loaded ((seedNumber _).symm (.inr j))) := by
  let cfg := (ConductorRemainderTape.Mode.ready .zero,inBank)
  have H := seedFixtureQExact
  rw [←Q] at H
  obtain ⟨mid,A,V,Park⟩ := residentExactHalt _ quotientFixedMachine cfg seedFixtureQ 89 89 H
  have Mode : mid.1=.done .other := (congrArg Prod.fst V).trans seedFixtureQuotient.1
  have At (l : seedFixtureLane) (b : Bool) :=
    (Park _ (seedFixtureInitialPark l b)).trans (B (seedFixtureNum.symm (.inl (l,b))))
  have S (b : Bool) : mid.2 (seedFixtureLayout.address (seedPort 0 b)) =
      seedPlace ⟨seedFixtureBits++[false],[]⟩ b := by
    rw [seedFixtureSrcAddr]
    exact (congrFun (congrArg Prod.snd V) _).trans (seedFixtureQuotient.2 b)
  have D (b : Bool) : mid.2 (seedFixtureLayout.address (seedPort 1 b))=seedPlace ⟨[],[]⟩ b := by
    rw [seedFixtureDestAddr]
    exact (At seedFixtureDestination b).trans (seedF7NoSeed b)
  have R (b : Bool) : mid.2 (seedFixtureLayout.address (seedPort 2 b))=seedPlace ⟨[],seedFixtureMarks⟩ b := by
    rw [seedFixtureRulerAddr]
    exact (At seedFixtureRuler b).trans (seedF7LoadedAt 3 b)
  obtain ⟨out,L,O,_,R',u,U,G⟩ := mountedReciprocalSeedTransfer seedFixtureLayout .other mid.2
    seedFixtureBits seedFixtureMarks rfl S D R
  rw [show mid=(.done .other,mid.2) from Prod.ext Mode rfl] at A
  refine ⟨out,seedCombinedJoin seedFixtureLayout cfg .other mid.2 out 89 17 A L,?_,?_,?_⟩
  · intro b
    change out (seedFixtureAddr seedFixtureDestination b)=toomStandardBitTape (wordBitMount ⟨[],seedFixtureBits⟩ b)
    rw [←seedFixtureDestAddr,G]
    have K {z : List Bool} (T : bitZeroTail z) : z=List.replicate z.length false := by
      induction z with
      | nil => rfl
      | cons a z IH =>
          rw [List.length_cons,List.replicate_succ,T a List.mem_cons_self,
            ←IH (fun a h => T a (List.mem_cons_of_mem _ h))]
    obtain ⟨l,L,LB⟩ := U.left b
    obtain ⟨r,R,RB⟩ := U.right b
    rw [toomStandardBitTape,toomStandardBitTape,U.current,L,R,K LB,K RB]
    have BL (xs : List Bool) (n : Nat) :
        ListBlank.mk (xs++List.replicate n false) = ListBlank.mk xs := by
      apply Quotient.sound
      exact Or.inr ⟨n,rfl⟩
    rw [BL,BL]
    rfl
  · intro l b D R
    exact (O _ (seedFixtureParkPort l b D R)).trans (At l b)
  · intro j NE
    cases K : seedFixtureNum j with
    | inr frame =>
        have Prev : (seedDividendLanes (residentDenseTapeCount 2)).select ((seedNumber _).symm (.inr j))=none := by
          simp only [seedDividendLanes,Equiv.apply_symm_apply]
        have C : seedFixtureLayout.select ((seedNumber _).symm (.inr j))=none := by
          simp only [seedFixtureLayout,seedResidentLanes,seedLaneSelect,Equiv.apply_symm_apply,K]
        exact (O _ C).trans ((Park _ Prev).trans (B j))
    | inl v =>
        rcases v with ⟨l,b⟩
        have E : seedFixtureAddr l b=(seedNumber _).symm (.inr j) := by
          rw [seedFixtureAddr,←K,Equiv.symm_apply_apply]
        rw [←E]
        have D : l≠seedFixtureDestination := by intro V; exact NE b (K.trans (by rw [V]))
        by_cases H : l=seedFixtureRuler
        · subst l
          have T := R' b
          rw [seedFixtureRulerAddr] at T
          exact T.trans (At seedFixtureRuler b)
        · exact (O _ (seedFixtureParkPort l b D H)).trans (At l b)

private def seedDenseLanes (n : Nat) : ResidentTapeLanes n (14+n) where
  address i := (seedNumber n).symm (.inr i)
  select j := match seedNumber n j with | .inl _ => none | .inr i => some i
  selected i := by simp
  exactSelect j i H := by
    cases K : seedNumber n j with
    | inr a => simp only [K,Option.some.injEq] at H; simpa only [H] using (seedNumber n).symm_apply_eq.mpr K.symm
    | inl _ => simp only [K,reduceCtorEq] at H

private def seedReadyControl : SeedCombinedControl → Bool
  | .inr i => decide (i=3)
  | _ => false

/-- At successful seed return pay one stationary gate into the old
resident dense controller. The numbered controller writes to the
same original dense addresses, not to a newly mounted bank. -/
def seedToDenseFixed {Q : Type} {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (M : FixedBitMultitape Q n) (enter : Q) : FixedBitMultitape (SeedCombinedControl ⊕ Q) (14+n) where
  controlFinite := by
    have := (seedCombinedFixed E).controlFinite
    have := M.controlFinite
    infer_instance
  transition c h :=
    match c with
    | .inl q =>
        if seedReadyControl q then
          some (.inr enter,fun j => (h j,none))
        else ((seedCombinedFixed E).transition q h).map (fun (t,row) => (.inl t,row))
    | .inr q => ((residentTapeMachine (seedDenseLanes n) M).transition q h).map
        (fun (t,row) => (.inr t,row))

private theorem seedToDenseGate {Q : Type} {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (M : FixedBitMultitape Q n) (enter : Q) (bank : Fin (14+n) → Tape Bool) :
    (seedToDenseFixed E M enter).advance (.inl (.inr 3),bank)=(.inr enter,bank) := by
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,seedToDenseFixed,seedReadyControl,
    ite_true,eq_self,decide_true,Option.map_some,Option.getD_some,Tape.write_self]

private theorem seedToDenseFollows {Q : Type} {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (M : FixedBitMultitape Q n) (enter : Q) (s t : FixedBitMultitape.Config SeedCombinedControl (14+n))
    (H : (seedCombinedFixed E).step s=some t) :
    (seedToDenseFixed E M enter).advance (.inl s.1,s.2)=(.inl t.1,t.2) := by
  rcases s with ⟨q,bank⟩
  have K : seedReadyControl q=false := by
    cases q with
    | inl => rfl
    | inr i =>
        have N : i≠3 := by
          intro G
          subst i
          have Stop : (seedCombinedFixed E).step (.inr 3,bank)=none := rfl
          rw [Stop] at H
          contradiction
        exact decide_eq_false N
  have B : (seedToDenseFixed E M enter).step (.inl q,bank) =
      ((seedCombinedFixed E).step (q,bank)).map (fun c => (.inl c.1,c.2)) := by
    simp only [FixedBitMultitape.step,seedToDenseFixed,K,Bool.false_eq_true,ite_false,Option.map_map]
    rfl
  simp only [FixedBitMultitape.advance,B,H,Option.map_some,Option.getD_some]

/-- Every old forward transition precedes exactly one real seed-ready
admission row, with the original physical bank unchanged by that row. -/
theorem mountedSeedEnterDense {Q : Type} {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (M : FixedBitMultitape Q n) (enter : Q) (s : FixedBitMultitape.Config SeedCombinedControl (14+n))
    (out : Fin (14+n) → Tape Bool) (a : Nat)
    (A : (seedCombinedFixed E).runToHalt a s=some (a,(.inr 3,out))) :
    (seedToDenseFixed E M enter).run (a+1) (.inl s.1,s.2)=(.inr enter,out) := by
  induction a generalizing s with
  | zero =>
      cases K : (seedCombinedFixed E).step s with
      | none =>
          simp only [FixedBitMultitape.runToHalt,K,Option.some.injEq,Prod.mk.injEq] at A
          rw [A.2,FixedBitMultitape.run]
          exact seedToDenseGate E M enter out
      | some _ => simp only [FixedBitMultitape.runToHalt,K,reduceCtorEq] at A
  | succ a IH =>
      cases K : (seedCombinedFixed E).step s with
      | none => simp only [FixedBitMultitape.runToHalt,K,Option.some.injEq,Prod.mk.injEq,Nat.zero_ne_add_one,false_and] at A
      | some t =>
          cases T : (seedCombinedFixed E).runToHalt a t with
          | none => simp only [FixedBitMultitape.runToHalt,K,T,Option.map_none,reduceCtorEq] at A
          | some f =>
              rcases f with ⟨i,v⟩
              simp only [FixedBitMultitape.runToHalt,K,T,Option.map_some,Option.some.injEq,Prod.mk.injEq,
                Nat.succ.injEq] at A
              rw [FixedBitMultitape.run,seedToDenseFollows E M enter s t K]
              exact IH t (by rw [T,A.1,A.2])

private def seedF7DenseCore :=
  (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseCore)
    2 (by decide) (by decide)

/-- A real eighty-bit, eight-field wire, with no supplied reciprocal.
The loader continues into its actual numerator stage; the following
stages reuse its physical bank and do not reload either operand. -/
theorem actual_f7_no_seed_input :
    seedF7Wire.length=80 ∧
    ∃ mid div out : Fin seedF7Tapes → Tape Bool,
      seedF7Loader.run 157 (prepackedInitial 0 seedF7Wire) =
        prepackedLift (Tape.mk₂ seedF7Wire.reverse []) (3,mid) ∧
      (seedModulusPrep seedFixtureNum seedFixtureDivisor).runToHalt 11 (0,mid)=some (11,(3,div)) ∧
      (seedCombinedFixed seedFixtureLayout).runToHalt 106 (.inl (.ready .zero),div)=some (106,(.inr 3,out)) ∧
      (seedToDenseFixed seedFixtureLayout seedF7DenseCore (.pack (.left .choose))).run 107
        (.inl (.inl (.ready .zero)),div)=(.inr (.pack (.left .choose)),out) ∧
      (∀ b, out (seedFixtureAddr seedFixtureDestination b)=seedPlace ⟨[],seedFixtureBits⟩ b) ∧
      (∀ l b, l≠seedFixtureDestination → l≠seedFixtureRuler →
        out (seedFixtureAddr l b)=seedF7Loaded (seedFixtureAddr l b)) := by
  obtain ⟨mid,div,N,M,V,P⟩ := mountedReciprocalSeedPreparation seedFixtureNum
    seedFixtureRuler seedFixtureDivisor seedFixtureMarks seedFixtureP seedF7Loaded
    (seedF7LoadedAt 3) (seedF7LoadedAt 2) seedF7AuxBlank
  rw [seedF7InitialSource] at V
  obtain ⟨out,Run,Seed,Keep,_⟩ := seedF7JoinedAfterPrep div V P
  have E := ((seedNumeratorPrep seedFixtureNum seedFixtureRuler).runToHalt_spec _ _ _ _ N).1
  refine ⟨by decide,mid,div,out,?_,M,Run,?_,Seed,Keep⟩
  · have K : (157 : Nat)=140+17 := rfl
    rw [K,FixedBitMultitape.run_add,seedF7LoadRun]
    change ((prepackedMultitape (seedNumeratorPrep seedFixtureNum seedFixtureRuler) 0
      (fun i b => seedF7LoadPort (i,b))).run 17
      (prepackedLift (Tape.mk₂ seedF7Wire.reverse []) (0,seedF7Loaded)))=_
    change (seedNumeratorPrep seedFixtureNum seedFixtureRuler).run 17 (0,seedF7Loaded)=(3,mid) at E
    rw [prepackedMultitape_liftRun,E]
  · exact mountedSeedEnterDense seedFixtureLayout seedF7DenseCore (.pack (.left .choose))
      (.inl (.ready .zero),div) out 106 Run



/-- Run one finite phase until its actual transition returns none.
Only its authenticated terminal tag permits the paid stationary
handoff. Every other absence remains a halt. -/
private def seedFuseFixed {Q R : Type} {n : Nat}
    (A : FixedBitMultitape Q n) (B : FixedBitMultitape R n) (join : Q → Option R) :
    FixedBitMultitape (Q ⊕ R) n where
  controlFinite := by
    have := A.controlFinite
    have := B.controlFinite
    infer_instance
  transition q h :=
    match q with
    | .inl q =>
        match A.transition q h with
        | some (r,row) => some (.inl r,row)
        | none => (join q).map fun r => (.inr r,fun i => (h i,none))
    | .inr q => (B.transition q h).map fun (r,row) => (.inr r,row)

private theorem seedFuseForward {Q R : Type} {n : Nat}
    (A : FixedBitMultitape Q n) (B : FixedBitMultitape R n) (join : Q → Option R)
    (s t : FixedBitMultitape.Config Q n) (K : A.step s=some t) :
    (seedFuseFixed A B join).advance (.inl s.1,s.2)=(.inl t.1,t.2) := by
  rcases s with ⟨q,bank⟩
  cases E : A.transition q (fun i => (bank i).head) with
  | none => simp only [FixedBitMultitape.step,E,Option.map_none,reduceCtorEq] at K
  | some z =>
      rcases z with ⟨r,row⟩
      simp only [FixedBitMultitape.step,E,Option.map_some,Option.some.injEq] at K
      rw [←K]
      simp only [FixedBitMultitape.advance,FixedBitMultitape.step,seedFuseFixed,E,Option.map_some,Option.getD_some]

private theorem seedFuseSwitch {Q R : Type} {n : Nat}
    (A : FixedBitMultitape Q n) (B : FixedBitMultitape R n) (join : Q → Option R)
    (s : FixedBitMultitape.Config Q n) (r : R) (K : A.step s=none) (J : join s.1=some r) :
    (seedFuseFixed A B join).advance (.inl s.1,s.2)=(.inr r,s.2) := by
  rcases s with ⟨q,bank⟩
  simp only [FixedBitMultitape.step,Option.map_eq_none_iff] at K
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,seedFuseFixed,K,J,Option.map_some,
    Option.getD_some,Tape.write_self]

private theorem seedFusePrefix {Q R : Type} {n : Nat}
    (A : FixedBitMultitape Q n) (B : FixedBitMultitape R n) (join : Q → Option R)
    (s t : FixedBitMultitape.Config Q n) (r : R) (j : Nat)
    (H : A.runToHalt j s=some (j,t)) (K : join t.1=some r) :
    (seedFuseFixed A B join).run (j+1) (.inl s.1,s.2)=(.inr r,t.2) := by
  induction j generalizing s with
  | zero =>
      cases E : A.step s with
      | none =>
          simp only [FixedBitMultitape.runToHalt,E,Option.some.injEq,Prod.mk.injEq] at H
          rw [FixedBitMultitape.run,seedFuseSwitch A B join s r E (by rw [H.2,K])]
          rw [H.2]
          rfl
      | some _ => simp only [FixedBitMultitape.runToHalt,E,reduceCtorEq] at H
  | succ j IH =>
      cases E : A.step s with
      | none =>
          simp only [FixedBitMultitape.runToHalt,E,Option.some.injEq,Prod.mk.injEq,Nat.zero_ne_add_one,false_and] at H
      | some u =>
          cases T : A.runToHalt j u with
          | none => simp only [FixedBitMultitape.runToHalt,E,T,Option.map_none,reduceCtorEq] at H
          | some f =>
              rcases f with ⟨i,v⟩
              simp only [FixedBitMultitape.runToHalt,E,T,Option.map_some,Option.some.injEq,Prod.mk.injEq,
                Nat.succ.injEq] at H
              rw [FixedBitMultitape.run,seedFuseForward A B join s u E]
              exact IH u (by rw [T,H.1,H.2])

private theorem seedFuseRightStep {Q R : Type} {n : Nat}
    (A : FixedBitMultitape Q n) (B : FixedBitMultitape R n) (join : Q → Option R)
    (s : FixedBitMultitape.Config R n) :
    (seedFuseFixed A B join).step (.inr s.1,s.2)=(B.step s).map (fun c => (.inr c.1,c.2)) := by
  simp only [FixedBitMultitape.step,seedFuseFixed,Option.map_map]
  rfl

private theorem seedFuseRightRun {Q R : Type} {n : Nat}
    (A : FixedBitMultitape Q n) (B : FixedBitMultitape R n) (join : Q → Option R)
    (s : FixedBitMultitape.Config R n) (j : Nat) :
    (seedFuseFixed A B join).run j (.inr s.1,s.2)=
      let z := B.run j s
      (.inr z.1,z.2) := by
  induction j generalizing s with
  | zero => rfl
  | succ j IH =>
      cases K : B.step s <;>
        simp only [FixedBitMultitape.run,FixedBitMultitape.advance,seedFuseRightStep,K,
          Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,IH]

private theorem seedDenseResidentPower {Q : Type} {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (M : FixedBitMultitape Q n) (enter : Q)
    (s : FixedBitMultitape.Config Q (14+n)) (j : Nat) :
    (seedToDenseFixed E M enter).run j (.inr s.1,s.2)=
      let z := (residentTapeMachine (seedDenseLanes n) M).run j s
      (.inr z.1,z.2) := by
  have Step (u : FixedBitMultitape.Config Q (14+n)) :
      (seedToDenseFixed E M enter).step (.inr u.1,u.2)=
        ((residentTapeMachine (seedDenseLanes n) M).step u).map (fun v => (.inr v.1,v.2)) := by
    simp only [FixedBitMultitape.step,seedToDenseFixed,Option.map_map]; rfl
  induction j generalizing s with
  | zero => rfl
  | succ j IH =>
      cases K : (residentTapeMachine (seedDenseLanes n) M).step s <;>
        simp only [FixedBitMultitape.run,FixedBitMultitape.advance,Step,K,
          Option.map_none,Option.map_some,Option.getD_none,Option.getD_some,IH]

private theorem seedDenseResidentStop {Q : Type} {n : Nat} (E : ResidentTapeLanes 6 (14+n))
    (M : FixedBitMultitape Q n) (enter : Q) (s : FixedBitMultitape.Config Q (14+n))
    (H : M.step (residentTapeView (seedDenseLanes n) s)=none) :
    (seedToDenseFixed E M enter).step (.inr s.1,s.2)=none := by
  have K := (residentStepNone (seedDenseLanes n) M s).mpr H
  simp only [FixedBitMultitape.step,Option.map_eq_none_iff] at K
  simp only [FixedBitMultitape.step,seedToDenseFixed,K,Option.map_none]

private def seedPrepGate {Q : Type} (enter : Q) (c : Fin 4) : Option Q :=
  if c=3 then some enter else none

private def seedF7DenseEntry : DenseInvokePhase (ResidentControl 2 (by decide)) :=
  .pack (.left .choose)

private def seedF7SeededCore :=
  seedToDenseFixed seedFixtureLayout seedF7DenseCore seedF7DenseEntry

private def seedF7ModulusAndCore :=
  seedFuseFixed (seedModulusPrep seedFixtureNum seedFixtureDivisor) seedF7SeededCore
    (seedPrepGate (.inl (.inl (.ready .zero))))

private def seedF7SourceCore :=
  seedFuseFixed (seedNumeratorPrep seedFixtureNum seedFixtureRuler) seedF7ModulusAndCore
    (seedPrepGate (Sum.inl 0))

private def seedF7SourceLoader :=
  prepackedMultitape seedF7SourceCore (.inl 0) (fun i b => seedF7LoadPort (i,b))

private def seedF7Drain (b : Bool) : Fin (seedF7Tapes+1) :=
  (seedFixtureAddr (.inl 14) b).succ

/-- The actual optional eight-field conventional source program:
one numbered tape bank, an unchanged arithmetic core, and one drain. -/
def f7SeedFreeDenseSource :=
  prepackedOutputMultitape seedF7SourceLoader seedF7Drain

private def seedOldBank : Fin (residentDenseTapeCount 2) → Tape Bool :=
  seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseBank

private def seedOldPayload : Fin 9 → List Bool :=
  seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DensePayload

private def seedOldAddress : Fin 9 × Bool ↪ Fin (residentDenseTapeCount 2) :=
  (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseLoadPort) 2

private theorem seedOldLoaded :
    (seed_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticPrepackedBank)
      seedOldAddress seedOldPayload 9=seedOldBank :=
  (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldLoadedAt)
    2 seedOldPayload

private def seedInsertSlot : Fin 8 → Fin 9 := ![0,1,3,4,5,6,7,8]

private theorem seedWireMatches (i : Fin 8) :
    seedOldPayload (seedInsertSlot i)=seedF7Fields i := by
  fin_cases i <;> rfl

private theorem seedAddressMatches (i : Fin 8) (v : Bool) :
    (seedNumber (residentDenseTapeCount 2)).symm (.inr (seedOldAddress (seedInsertSlot i,v)))=seedF7LoadPort (i,v) := by
  fin_cases i <;> rfl

private theorem seedOldAt (i : Fin 9) (b : Bool) :
    seedOldBank (seedOldAddress (i,b))=seedPlace ⟨[],seedOldPayload i⟩ b := by
  rw [←seedOldLoaded,(seed_origin CSLibReciprocalCost
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_selected),ite_eq_left i.isLt]
  exact prepackedWordTape_eq _ _ _

private theorem seedOldBlank (j : Fin (residentDenseTapeCount 2)) (H : ∀ i b, seedOldAddress (i,b)≠j) :
    seedOldBank j=Tape.mk₂ [] [] := by
  rw [←seedOldLoaded,(seed_origin CSLibReciprocalCost
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_blank) seedOldAddress seedOldPayload 9 j H]
  rfl

private theorem seedF7DenseImage (out : Fin seedF7Tapes → Tape Bool)
    (Seed : ∀ b, out (seedFixtureAddr seedFixtureDestination b)=seedPlace ⟨[],seedFixtureBits⟩ b)
    (Keep : ∀ j : Fin (residentDenseTapeCount 2), (∀ b, seedFixtureNum j≠.inl (seedFixtureDestination,b)) →
        out ((seedNumber _).symm (.inr j))=seedF7Loaded ((seedNumber _).symm (.inr j))) :
    residentTapeView (seedDenseLanes (residentDenseTapeCount 2)) (seedF7DenseEntry,out)=(seedF7DenseEntry,seedOldBank) := by
  refine Prod.ext rfl ?_
  funext j
  change out ((seedNumber (residentDenseTapeCount 2)).symm (.inr j))=seedOldBank j
  have Slot (b : Bool) : seedOldAddress (2,b) =
      seedFixtureNum.symm (.inl (seedFixtureDestination,b)) := rfl
  by_cases H : ∃ b, seedFixtureNum j=.inl (seedFixtureDestination,b)
  · obtain ⟨b,K⟩ := H
    have H' := seedFixtureNum.symm_apply_eq.mpr K.symm
    rw [←H',←Slot]
    exact (Seed b).trans (seedOldAt 2 b).symm
  · rw [Keep j (fun b V => H ⟨b,V⟩)]
    by_cases F : ∃ i b, seedOldAddress (i,b)=j
    · obtain ⟨i,b,E⟩ := F
      have W : ∀ i : Fin 9, i=2 ∨ ∃ l : Fin 8, i=seedInsertSlot l := by decide
      rcases W i with U|⟨l,L⟩
      · subst i
        exact (H ⟨b,by rw [←E,Slot,Equiv.apply_symm_apply]⟩).elim
      · rw [←E,L,seedAddressMatches,seedF7LoadedAt,seedOldAt,seedWireMatches]
    · rw [seedOldBlank j (fun i b K => F ⟨i,b,K⟩)]
      refine seedF7LoadedAway _ (fun i b K => F ⟨seedInsertSlot i,b,?_⟩)
      rw [←seedAddressMatches] at K
      exact Sum.inr.inj ((seedNumber (residentDenseTapeCount 2)).symm.injective K)


private theorem seedF7LoadFused :
    seedF7SourceLoader.run 140 (prepackedInitial 0 seedF7Wire) =
      prepackedLift (Tape.mk₂ seedF7Wire.reverse []) (.inl 0,seedF7Loaded) := by
  exact (seed_origin CSLibReciprocalResidentF7
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentLoadRoute)
    seedF7SourceCore (.inl 0) seedF7LoadPort seedF7Fields seedF7Loaded rfl

private theorem seedF7FusedPreparation :
    ∃ entry : Fin seedF7Tapes → Tape Bool,
      seedF7SourceCore.run (18+12+107) (.inl 0,seedF7Loaded) =
        (.inr (.inr (.inr seedF7DenseEntry)),entry) ∧
      residentTapeView (seedDenseLanes (residentDenseTapeCount 2)) (seedF7DenseEntry,entry)=(seedF7DenseEntry,seedOldBank) := by
  obtain ⟨mid,div,N,M,V,P⟩ := mountedReciprocalSeedPreparation seedFixtureNum
    seedFixtureRuler seedFixtureDivisor seedFixtureMarks seedFixtureP seedF7Loaded
    (seedF7LoadedAt 3) (seedF7LoadedAt 2) seedF7AuxBlank
  rw [seedF7InitialSource] at V
  obtain ⟨out,Run,Seed,_,Keep⟩ := seedF7JoinedAfterPrep div V P
  have N' : seedF7SourceCore.run 18 (.inl 0,seedF7Loaded)=(.inr (.inl 0),mid) :=
    seedFusePrefix (seedNumeratorPrep seedFixtureNum seedFixtureRuler) seedF7ModulusAndCore
      (seedPrepGate (.inl 0)) (0,seedF7Loaded) (3,mid) (.inl 0) 17 N rfl
  have M' : seedF7ModulusAndCore.run 12 (.inl 0,mid) =
      (.inr (.inl (.inl (.ready .zero))),div) :=
    seedFusePrefix (seedModulusPrep seedFixtureNum seedFixtureDivisor) seedF7SeededCore
      (seedPrepGate (.inl (.inl (.ready .zero)))) (0,mid) (3,div) (.inl (.inl (.ready .zero))) 11 M rfl
  have D' : seedF7SeededCore.run 107 (.inl (.inl (.ready .zero)),div)=
      (.inr seedF7DenseEntry,out) :=
    mountedSeedEnterDense seedFixtureLayout seedF7DenseCore seedF7DenseEntry
      (.inl (.ready .zero),div) out 106 Run
  refine ⟨out,?_,seedF7DenseImage out Seed Keep⟩
  rw [show (18+12+107 : Nat)=18+(12+107) by omega,FixedBitMultitape.run_add,N']
  unfold seedF7SourceCore
  rw [seedFuseRightRun (seedNumeratorPrep seedFixtureNum seedFixtureRuler) seedF7ModulusAndCore
    (seedPrepGate (.inl 0)) (.inl 0,mid) (12+107),FixedBitMultitape.run_add,M']
  unfold seedF7ModulusAndCore
  rw [seedFuseRightRun (seedModulusPrep seedFixtureNum seedFixtureDivisor) seedF7SeededCore
    (seedPrepGate (.inl (.inl (.ready .zero)))) (.inl (.inl (.ready .zero)),div) 107,D']

private def seedF7OldBits : List Bool :=
  seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBits

private def seedF7ArithmeticBudget : Nat :=
  120+(seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldBudget)

private theorem seedF7Drain_injective : Function.Injective seedF7Drain := by
  intro b c E
  exact congrArg Prod.snd (Sum.inl.inj (seedFixtureNum.symm.injective
    (Sum.inr.inj ((seedNumber _).symm.injective (Fin.succ_inj.mp E)))))

private theorem seedF7SourceDenseRun (s : FixedBitMultitape.Config _ seedF7Tapes) (j : Nat) :
    seedF7SourceCore.run j (.inr (.inr (.inr s.1)),s.2)=
      let z := (residentTapeMachine (seedDenseLanes (residentDenseTapeCount 2)) seedF7DenseCore).run j s
      (.inr (.inr (.inr z.1)),z.2) := by
  unfold seedF7SourceCore
  rw [seedFuseRightRun (seedNumeratorPrep seedFixtureNum seedFixtureRuler) seedF7ModulusAndCore
    (seedPrepGate (.inl 0)) (.inr (.inr s.1),s.2) j]
  unfold seedF7ModulusAndCore
  rw [seedFuseRightRun (seedModulusPrep seedFixtureNum seedFixtureDivisor) seedF7SeededCore
    (seedPrepGate (.inl (.inl (.ready .zero)))) (.inr s.1,s.2) j]
  unfold seedF7SeededCore
  rw [seedDenseResidentPower seedFixtureLayout seedF7DenseCore seedF7DenseEntry s j]

private theorem seedF7SourceStop (s : FixedBitMultitape.Config _ seedF7Tapes)
    (H : seedF7DenseCore.step (residentTapeView (seedDenseLanes (residentDenseTapeCount 2)) s)=none) :
    seedF7SourceCore.step (.inr (.inr (.inr s.1)),s.2)=none := by
  unfold seedF7SourceCore
  rw [seedFuseRightStep (seedNumeratorPrep seedFixtureNum seedFixtureRuler) seedF7ModulusAndCore
    (seedPrepGate (.inl 0)) (.inr (.inr s.1),s.2)]
  unfold seedF7ModulusAndCore
  rw [seedFuseRightStep (seedModulusPrep seedFixtureNum seedFixtureDivisor) seedF7SeededCore
    (seedPrepGate (.inl (.inl (.ready .zero)))) (.inr s.1,s.2)]
  unfold seedF7SeededCore
  rw [seedDenseResidentStop seedFixtureLayout seedF7DenseCore seedF7DenseEntry s H]
  rfl

/-- All input, setup, arithmetic and drain rows belong to one genuine
finite conventional source execution. Its F7 wire contains no seed;
the exact recovered 19-bit output encodes the original residues 193. -/
theorem actual_f7_seed_free_dense_source :
    seedF7Wire.length=80 ∧ (prepackedField seedF7OldBits).length=19 ∧
    ∃ (d t : Nat) (out : FixedBitMultitape.Config _ (seedF7Tapes+2)),
      t≤d ∧ d≤140+18+12+107+seedF7ArithmeticBudget+42 ∧
      f7SeedFreeDenseSource.runToHalt d
        (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 seedF7Wire))=some (t,out) ∧
      out.2 0=Tape.mk₁ (prepackedField seedF7OldBits) ∧ represented id seedF7OldBits=193 := by
  obtain ⟨entry,Init,View⟩ := seedF7FusedPreparation
  obtain ⟨s,old,word,_,Runs,_,_,Proj,_,Pair,Word,Output,Value⟩ := actual_f7_dense_resident_correction
  obtain ⟨ticks,Cap,Run⟩ := Runs
  let core := (residentTapeMachine (seedDenseLanes (residentDenseTapeCount 2)) seedF7DenseCore)
  let final := core.run ticks (seedF7DenseEntry,entry)
  have TickRef := denseInvokeMultitape_run
    (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseNumber)
    (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseLeft)
    (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseRight)
    ((seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseResidentMachine)
      (by decide) (by decide))
    ((seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7OldEntry)
      (by decide)).1 (seedF7DenseEntry,seedOldBank) ticks
  change seedF7DenseCore.run ticks (seedF7DenseEntry,seedOldBank)=
    (execute ((seed_origin CSLibDenseOperandPack
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7DenseResidentTick) (by decide) (by decide))
      ticks (seedF7DenseEntry,seedOldBank)).1 at TickRef
  have Paid : seedF7DenseCore.run ticks (seedF7DenseEntry,seedOldBank)=(.compute s.1,s.2) :=
    TickRef.trans (congrArg Prod.fst Run)
  obtain ⟨Final,_⟩ := residentTapeRun (seedDenseLanes (residentDenseTapeCount 2)) seedF7DenseCore (seedF7DenseEntry,entry) ticks
  rw [View,Paid] at Final
  change residentTapeView (seedDenseLanes (residentDenseTapeCount 2)) final=(.compute s.1,s.2) at Final
  let endCfg : FixedBitMultitape.Config
      (Fin 4 ⊕ (Fin 4 ⊕ (SeedCombinedControl ⊕ DenseInvokePhase (ResidentControl 2 (by decide)))))
      seedF7Tapes := (.inr (.inr (.inr final.1)),final.2)
  have Reach : seedF7SourceCore.run (18+12+107+ticks) (.inl 0,seedF7Loaded)=endCfg := by
    rw [FixedBitMultitape.run_add,Init]
    exact seedF7SourceDenseRun (seedF7DenseEntry,entry) ticks
  let z := prepackedLift (m:=8) (Tape.mk₂ seedF7Wire.reverse []) endCfg
  have Ready : seedF7SourceLoader.run (140+(18+12+107+ticks)) (prepackedInitial 0 seedF7Wire)=z := by
    rw [FixedBitMultitape.run_add,seedF7LoadFused]
    change (prepackedMultitape seedF7SourceCore (.inl 0) (fun i b => seedF7LoadPort (i,b))).run
      (18+12+107+ticks) (prepackedLift (Tape.mk₂ seedF7Wire.reverse []) (.inl 0,seedF7Loaded))=z
    rw [prepackedMultitape_liftRun,Reach]
  have AH : seedF7DenseCore.step (.compute s.1,s.2)=none :=
    (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseCoreReady)
      2 (by decide) (by decide) s old Proj (congrArg Option.isSome Output)
  have F : seedF7SourceCore.step endCfg=none :=
    seedF7SourceStop final ((congrArg seedF7DenseCore.step Final).trans AH)
  have Stop : seedF7SourceLoader.step z=none := by
    change (prepackedMultitape seedF7SourceCore (.inl 0) (fun i b => seedF7LoadPort (i,b))).step
      (prepackedLift (Tape.mk₂ seedF7Wire.reverse []) endCfg)=none
    simp only [prepackedMultitape_liftStep,F,Option.map_none]
  have W (b : Bool) : z.2 (seedF7Drain b)=prepackedWordTape [] seedF7OldBits b := by
    rw [prepackedWordTape_eq]
    change final.2 ((seedDenseLanes (residentDenseTapeCount 2)).address (seedFixtureNum.symm (.inl (.inl 14,b))))=_
    exact (congrFun (congrArg Prod.snd Final) _).trans ((Pair b).trans (toomStandardWordTape_eq Word b))
  obtain ⟨d,D,t,T,All⟩ := mountedReciprocalSourceOutput seedF7SourceLoader
    seedF7Wire seedF7Drain seedF7Drain_injective (140+(18+12+107+ticks)) z seedF7OldBits Ready Stop W
  have L : 4*seedF7OldBits.length+6=42 := by decide
  change ticks≤seedF7ArithmeticBudget at Cap
  rw [L] at D
  exact ⟨by decide,by decide,d,t,_,T,D.trans (by omega),All,rfl,Value⟩

private theorem seedEncodeDivisor (bits : List Bool) :
    encode bits.length 0 0 (represented id bits)=bits.map (fun b => ⟨false,false,b⟩) := by
  induction bits with
  | nil => rfl
  | cons b bs IH =>
      have V : represented id (b::bs)=bitN b+2*represented id bs := rfl
      have L : low (bitN b+2*represented id bs)=b := by
        cases b
        · change decide ((0+2*represented id bs)%2=1)=false
          exact decide_eq_false (by omega)
        · change decide ((1+2*represented id bs)%2=1)=true
          exact decide_eq_true (by omega)
      have R : (bitN b+2*represented id bs)/2=represented id bs := by
        cases b
        · change (0+2*represented id bs)/2=represented id bs; omega
        · change (1+2*represented id bs)/2=represented id bs; omega
      simp only [List.length_cons,V,encode,L,R,List.map_cons]
      exact congrArg (List.cons ⟨false,false,b⟩) IH

private theorem seedRepresentedPower (w : Nat) :
    represented id (List.replicate w false++[true])=2^w := by
  induction w with
  | zero => rfl
  | succ w IH =>
      change 0+2*represented id (List.replicate w false++[true])=2^(w+1)
      rw [Nat.zero_add,IH,pow_succ,Nat.mul_comm]

private theorem seedPowerWord (w : Nat) :
    canonicalBits (w+1) (2^w)=List.replicate w false++[true] := by
  have B : 2^w<2^(w+1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos w
    omega
  have V := (seed_origin CSLibReciprocalSeedDivider
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.seedWordValue) (w+1) (2^w) B
  apply sameBits
  · simp only [canonicalBits_length,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add]
  · exact V.trans (seedRepresentedPower w).symm

private theorem seedRulerZeros (ruler : List Bool) :
    ruler.map (fun _ => false)=List.replicate ruler.length false := by
  induction ruler with
  | nil => rfl
  | cons _ xs IH => simp only [List.map_cons,List.length_cons,List.replicate_succ,IH]

/-- The measured physical preparation presents the original divider's
literal start, for every occupied ruler and divisor word. There is no
code here to manufacture a dividend, reshape a divisor, or infer a
cross-field width at run time. -/
theorem seedPreparedWork_eq_start (ruler divisor : List Bool) :
    seedPreparedWork ruler divisor =
      ⟨ConductorRemainderTape.start divisor.length (ruler.length+1) (2^ruler.length)
        (represented id divisor) [],[],[],[]⟩ := by
  unfold seedPreparedWork ConductorRemainderTape.start
  change (⟨ConductorRemainderTape.ready .zero (true::ruler.map (fun _ => false))
    (divisor.map (fun b => ⟨false,false,b⟩)) [],[],[],[]⟩ : Work) =
    ⟨ConductorRemainderTape.ready .zero (canonicalBits (ruler.length+1) (2^ruler.length)).reverse
      (encode divisor.length 0 0 (represented id divisor)) [],[],[],[]⟩
  rw [seedEncodeDivisor,seedPowerWord,seedRulerZeros,List.reverse_append,
    List.reverse_cons,List.reverse_nil,List.nil_append,List.reverse_replicate,List.singleton_append]

private theorem seedFirstHaltFuel {Q : Type} {n : Nat} (M : FixedBitMultitape Q n)
    (s out : FixedBitMultitape.Config Q n) (fuel ticks : Nat)
    (H : M.runToHalt fuel s=some (ticks,out)) :
    M.runToHalt ticks s=some (ticks,out) := by
  obtain ⟨R,Stop,Live⟩ := M.runToHalt_spec _ _ _ _ H
  obtain ⟨j,J,E⟩ := M.runToHalt_of_run s ticks (R.symm ▸ Stop)
  have Z : j=ticks := by
    by_contra C
    obtain ⟨R',S,_⟩ := M.runToHalt_spec _ _ _ _ E
    exact (Live j (lt_of_le_of_ne J C)) (R'.symm ▸ S)
  rwa [Z,R] at E

/-- Cap the first actual divider-done index on the exact prepared
bank. Both physical quotient cursors at that first index hold the
width-word and one extra occupied high zero. -/
theorem mountedReciprocalSeedFirstDone (ruler divisor : List Bool)
    (P : 1<represented id divisor) :
    let d := divisor.length
    let w := ruler.length
    let p := represented id divisor
    let seed := canonicalBits w (2^w/p)
    ∃ j≤ConductorRemainderTape.cost d (w+1), ∃ out : Work,
      quotientFixedMachine.runToHalt j (quotientConfig (seedPreparedWork ruler divisor)) =
        some (j,quotientConfig out) ∧
      out.core.mode=.done (ConductorRemainderTape.classify (2^w%p)) ∧
      out.expLeft=seed++[false] ∧ out.expRight=seed++[false] ∧
      ReciprocalCertificate p w (represented id seed) := by
  intro d w p seed
  obtain ⟨rows,_,_,_,Cert,Run,Stop⟩ := mountedReciprocalSeedQuotient d w p []
    (represented_lt id divisor) P
  change quotientFixedMachine.run (ConductorRemainderTape.cost d (w+1))
    (quotientConfig (⟨ConductorRemainderTape.start divisor.length (ruler.length+1)
      (2^ruler.length) (represented id divisor) [],[],[],[]⟩ : Work))=_ at Run
  rw [←seedPreparedWork_eq_start] at Run
  obtain ⟨j,J,F⟩ := quotientFixedMachine.runToHalt_of_run
    (quotientConfig (seedPreparedWork ruler divisor)) (ConductorRemainderTape.cost d (w+1)) (Run.symm ▸ Stop)
  rw [Run] at F
  exact ⟨j,J,_,seedFirstHaltFuel quotientFixedMachine _ _ _ j F,rfl,rfl,rfl,Cert⟩

private theorem seedResidentPortSource {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest ruler : Lane) (N : dest≠ruler) (b : Bool) :
    (seedResidentLanes number dest ruler N).address (seedPort 0 b)=
      prepDividerAddress n (.inr (false,b)) := by
  simp only [seedResidentLanes,seedLaneAddr,seedPort,Equiv.apply_symm_apply,ite_true,eq_self,
    prepDividerAddress,seedDividendLanes]

private theorem seedResidentPortDestination {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest ruler : Lane) (N : dest≠ruler) (b : Bool) :
    (seedResidentLanes number dest ruler N).address (seedPort 1 b)=prepResidentAddress number dest b := by
  simp only [seedResidentLanes,seedLaneAddr,seedPort,Equiv.apply_symm_apply,ite_true,eq_self,
    show (1:Fin 3)≠0 by decide,ite_false,prepResidentAddress]

private theorem seedResidentPortRuler {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest ruler : Lane) (N : dest≠ruler) (b : Bool) :
    (seedResidentLanes number dest ruler N).address (seedPort 2 b)=prepResidentAddress number ruler b := by
  simp only [seedResidentLanes,seedLaneAddr,seedPort,Equiv.apply_symm_apply,
    show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,ite_false,prepResidentAddress]

private theorem seedResidentDivisorPreserved {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest ruler : Lane) (N : dest≠ruler)
    (a b : Fin (14+n) → Tape Bool)
    (Park : ∀ j, (seedResidentLanes number dest ruler N).select j=none → b j=a j)
    (R : ∀ v, b ((seedResidentLanes number dest ruler N).address (seedPort 2 v))=
      a ((seedResidentLanes number dest ruler N).address (seedPort 2 v)))
    (j : Fin n) (J : ∀ v, number j≠.inl (dest,v)) :
    b ((seedNumber n).symm (.inr j))=a ((seedNumber n).symm (.inr j)) := by
  cases E : number j with
  | inr _ =>
      exact Park _ (by simp only [seedResidentLanes,seedLaneSelect,Equiv.apply_symm_apply,E])
  | inl v =>
      rcases v with ⟨l,c⟩
      have D : l≠dest := by intro V; exact J c (E.trans (by rw [V]))
      by_cases W : l=ruler
      · subst l
        have K := R c
        rw [seedResidentPortRuler,prepResidentAddress,←E,Equiv.symm_apply_apply] at K
        exact K
      · exact Park _ (by
          simp only [seedResidentLanes,seedLaneSelect,Equiv.apply_symm_apply,E,D,W,ite_false])

/-- Generic reached-board stage from prepared divider to the actual
resident LSB seed. The source first-done bound and the paid transfer
are charged once. All resident tapes except the designated seed pair
are retained exactly; this includes the ruler and original divisor. -/
theorem mountedReciprocalSeedResidentFirst {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest ruler : Lane) (N : dest≠ruler)
    (rulerBits divisor : List Bool) (bank : Fin (14+n) → Tape Bool)
    (Prime : 1<represented id divisor)
    (Q : residentTapeView (seedDividendLanes n) (.ready .zero,bank) =
      quotientConfig (seedPreparedWork rulerBits divisor))
    (D : ∀ b, bank (prepResidentAddress number dest b)=Tape.mk₂ [] [])
    (R : ∀ b, bank (prepResidentAddress number ruler b)=seedPlace ⟨[],rulerBits⟩ b) :
    let w := rulerBits.length
    let d := divisor.length
    let p := represented id divisor
    let seed := canonicalBits w (2^w/p)
    ∃ t≤ConductorRemainderTape.cost d (w+1)+(2*w+3), ∃ out : Fin (14+n) → Tape Bool,
      (seedCombinedFixed (seedResidentLanes number dest ruler N)).runToHalt t (.inl (.ready .zero),bank) =
        some (t,(.inr 3,out)) ∧
      (∀ b, out (prepResidentAddress number dest b)=seedPlace ⟨[],seed⟩ b) ∧
      (∀ j : Fin n, (∀ b, number j≠.inl (dest,b)) →
        out ((seedNumber n).symm (.inr j))=bank ((seedNumber n).symm (.inr j))) ∧
      ReciprocalCertificate p w (represented id seed) := by
  intro w d p seed
  let L := seedResidentLanes number dest ruler N
  let s : FixedBitMultitape.Config QuotientMode (14+n) := (.ready .zero,bank)
  obtain ⟨ticks,H,localOut,Run,Mode,Left,_,Cert⟩ :=
    mountedReciprocalSeedFirstDone rulerBits divisor Prime
  rw [←Q] at Run
  obtain ⟨mid,A,V,Park⟩ := residentExactHalt (seedDividendLanes n) quotientFixedMachine s
    (quotientConfig localOut) ticks ticks Run
  have PM (j : Fin n) : mid.2 ((seedNumber n).symm (.inr j))=bank ((seedNumber n).symm (.inr j)) :=
    Park _ (by simp only [seedDividendLanes,Equiv.apply_symm_apply])
  have M : mid.1=.done (ConductorRemainderTape.classify (2^w%p)) :=
    (congrArg Prod.fst V).trans Mode
  have S (b : Bool) : mid.2 (L.address (seedPort 0 b))=seedPlace ⟨seed++[false],[]⟩ b := by
    change mid.2 ((seedResidentLanes number dest ruler N).address (seedPort 0 b))=_
    rw [seedResidentPortSource]
    refine (congrFun (congrArg Prod.snd V) _).trans ?_
    simp only [quotientConfig,Equiv.apply_symm_apply]
    change seedPlace ⟨localOut.expLeft,[]⟩ b=_
    rw [Left]
  have B (b : Bool) : mid.2 (L.address (seedPort 1 b))=seedPlace ⟨[],[]⟩ b := by
    change mid.2 ((seedResidentLanes number dest ruler N).address (seedPort 1 b))=_
    rw [seedResidentPortDestination]
    exact (PM _).trans (D b)
  have C (b : Bool) : mid.2 (L.address (seedPort 2 b))=seedPlace ⟨[],rulerBits⟩ b := by
    change mid.2 ((seedResidentLanes number dest ruler N).address (seedPort 2 b))=_
    rw [seedResidentPortRuler]
    exact (PM _).trans (R b)
  have SZ : seed.length=rulerBits.length := (canonicalBits_length _ _)
  obtain ⟨out,F,E,_,G,u,U,Word⟩ := mountedReciprocalSeedTransfer L _ mid.2 seed rulerBits SZ S B C
  have A' : (seedDivider n).runToHalt ticks s=some (ticks,(.done (ConductorRemainderTape.classify (2^w%p)),mid.2)) :=
    A.trans (congrArg (fun z => some (ticks,z)) (Prod.ext M rfl))
  have J := seedCombinedJoin L s _ mid.2 out ticks (2*seed.length+3) A' F
  refine ⟨ticks+(2*w+3),Nat.add_le_add_right H _,out,?_,?_,?_,Cert⟩
  · rw [SZ] at J
    exact J
  · intro b
    rw [←seedResidentPortDestination number dest ruler N b]
    exact (Word b).trans (toomStandardWordTape_eq U b)
  · intro j C
    exact (seedResidentDivisorPreserved number dest ruler N mid.2 out E G j C).trans (PM j)

/-- Exact source-side allowance for the fresh seed and its dense
admission. Loading the input fields and running the dense machine
after admission are not part of this allowance. -/
def residentFreshSeedRows (w d : Nat) : Nat :=
  ConductorRemainderTape.cost d (w+1)+4*w+2*d+12

theorem residentFreshSeedRows_le_product (w d : Nat) :
    residentFreshSeedRows w d≤16*(w+1)*(d+1) := by
  calc
    _=2*(w*d)+7*w+4*d+16 := by unfold residentFreshSeedRows ConductorRemainderTape.cost; ring
    _≤16*(w*d)+16*w+16*d+16 := by omega
    _=_ := by ring

/-- Proof-only view of the original resident lane numbering after the
actual seed preparation; this is never executed by the machine. -/
def residentSeedImage {n : Nat} {Lane Frame : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest : Lane)
    (bank : Fin (14+n) → Tape Bool) (seed : List Bool) (j : Fin n) : Tape Bool :=
  match number j with
  | .inl (l,b) =>
      if l=dest then seedPlace ⟨[],seed⟩ b else bank ((seedNumber n).symm (.inr j))
  | .inr _ => bank ((seedNumber n).symm (.inr j))

private def seedResidentModulusAndDense {n : Nat} {Lane Frame Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest ruler div : Lane) (N : dest≠ruler)
    (M : FixedBitMultitape Q n) (enter : Q) :=
  seedFuseFixed (seedModulusPrep number div)
    (seedToDenseFixed (seedResidentLanes number dest ruler N) M enter)
    (seedPrepGate (.inl (.inl (.ready .zero))))

/-- Static expanded source controller using the two existing physical
prep scans, the actual variable-divisor drive and the LSB transfer.
The last gate selects the original dense machine at the same bank. -/
def residentFreshSeedCore {n : Nat} {Lane Frame Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest ruler div : Lane) (N : dest≠ruler)
    (M : FixedBitMultitape Q n) (enter : Q) :=
  seedFuseFixed (seedNumeratorPrep number ruler)
    (seedResidentModulusAndDense number dest ruler div N M enter)
    (seedPrepGate (.inl 0))

/-- On physical authenticated resident inputs, the generic prefix
installs the correct seed at the existing seed address, then performs
the real paid dense admission. Neither a quotient nor an arithmetic
trace is supplied. Every other original numbered resident tape is
literally unchanged. This receipt does not run the dense suffix. -/
theorem mountedReciprocalSeedDenseEntry {n : Nat} {Lane Frame Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ (Lane × Bool) ⊕ Frame) (dest ruler div : Lane) (N : dest≠ruler)
    (M : FixedBitMultitape Q n) (enter : Q)
    (rulerBits divisor : List Bool) (bank : Fin (14+n) → Tape Bool)
    (Prime : 1<represented id divisor)
    (R : ∀ b, bank (prepResidentAddress number ruler b)=seedPlace ⟨[],rulerBits⟩ b)
    (D : ∀ b, bank (prepResidentAddress number div b)=seedPlace ⟨[],divisor⟩ b)
    (BlankSeed : ∀ b, bank (prepResidentAddress number dest b)=Tape.mk₂ [] [])
    (BlankAux : ∀ a, bank (prepDividerAddress n a)=Tape.mk₂ [] []) :
    let w := rulerBits.length
    let d := divisor.length
    let p := represented id divisor
    let seed := canonicalBits w (2^w/p)
    ∃ t≤residentFreshSeedRows w d, ∃ out : Fin (14+n) → Tape Bool,
      (residentFreshSeedCore number dest ruler div N M enter).run t (.inl 0,bank) =
        (.inr (.inr (.inr enter)),out) ∧
      (∀ b, out (prepResidentAddress number dest b)=seedPlace ⟨[],seed⟩ b) ∧
      (∀ j : Fin n, out ((seedNumber n).symm (.inr j))=residentSeedImage number dest bank seed j) ∧
      ReciprocalCertificate p w (represented id seed) := by
  intro w d p seed
  obtain ⟨mid,ready,A,B,V,Keep⟩ :=
    mountedReciprocalSeedPreparation number ruler div rulerBits divisor bank R D BlankAux
  have BlankAt (b : Bool) : ready (prepResidentAddress number dest b)=Tape.mk₂ [] [] :=
    (Keep _).trans (BlankSeed b)
  have R' (b : Bool) : ready (prepResidentAddress number ruler b)=seedPlace ⟨[],rulerBits⟩ b :=
    (Keep _).trans (R b)
  obtain ⟨j,J,out,S,Word,Park,Cert⟩ :=
    mountedReciprocalSeedResidentFirst number dest ruler N rulerBits divisor ready Prime V BlankAt R'
  let G := seedResidentLanes number dest ruler N
  let core := seedToDenseFixed G M enter
  let md := seedResidentModulusAndDense number dest ruler div N M enter
  let next := seedPrepGate (Sum.inl (Sum.inl (ConductorRemainderTape.Mode.ready .zero)) :
    SeedCombinedControl ⊕ Q)
  have A' : (residentFreshSeedCore number dest ruler div N M enter).run
      ((2*w+3)+1) (.inl 0,bank)=(.inr (.inl 0),mid) :=
    seedFusePrefix (seedNumeratorPrep number ruler) md (seedPrepGate (.inl 0))
      (0,bank) (3,mid) (.inl 0) (2*w+3) A rfl
  have B' : md.run ((2*d+3)+1) (.inl 0,mid)=(.inr (.inl (.inl (.ready .zero))),ready) :=
    seedFusePrefix (seedModulusPrep number div) core next
      (0,mid) (3,ready) (.inl (.inl (.ready .zero))) (2*d+3) B rfl
  have S' : core.run (j+1) (.inl (.inl (.ready .zero)),ready)=(.inr enter,out) :=
    mountedSeedEnterDense G M enter (.inl (.ready .zero),ready) out j S
  refine ⟨((2*w+3)+1)+(((2*d+3)+1)+(j+1)),?_,out,?_,Word,?_,Cert⟩
  · have H : j≤ConductorRemainderTape.cost d (w+1)+(2*w+3) := J
    unfold residentFreshSeedRows
    omega
  · rw [FixedBitMultitape.run_add,A']
    change (seedFuseFixed (seedNumeratorPrep number ruler) md (seedPrepGate (.inl 0))).run
      (((2*d+3)+1)+(j+1)) (.inr (.inl 0),mid)=_
    rw [seedFuseRightRun (seedNumeratorPrep number ruler) md
      (seedPrepGate (.inl 0)) (.inl 0,mid) _,FixedBitMultitape.run_add,B']
    unfold md seedResidentModulusAndDense
    rw [seedFuseRightRun (seedModulusPrep number div) core next
      (.inl (.inl (.ready .zero)),ready) (j+1),S']
  · intro j
    unfold residentSeedImage
    cases E : number j with
    | inr _ => exact (Park j (by intro b K; rw [E] at K; contradiction)).trans (Keep j)
    | inl v =>
        rcases v with ⟨l,b⟩
        by_cases H : l=dest
        · subst l
          have F := Word b
          rw [prepResidentAddress,←E,Equiv.symm_apply_apply] at F
          change _ = if dest=dest then seedPlace ⟨[],seed⟩ b else _
          rw [ite_eq_left rfl]
          exact F
        · change _ = if l=dest then seedPlace ⟨[],seed⟩ b else _
          rw [ite_eq_right H]
          exact (Park j (by intro c K; rw [E] at K; exact H (congrArg Prod.fst (Sum.inl.inj K)))).trans (Keep j)


/-- The actual literal input has eight fields. Neither a seed field nor
a packed intermediate is present in the wire. -/
def residentSeedFreeFields (rawX rawY div rw marks ow width pad : List Bool) :
    Fin 8 → List Bool := ![rawX,rawY,div,rw,marks,ow,width,pad]

private def seedDomainNumber (k : Nat) := residentDenseNumber k
private abbrev seedDomainSize (k : Nat) := residentDenseTapeCount k
private def seedDomainDest (k : Nat) : ResidentDenseLane k := .inl 1
private def seedDomainRuler (k : Nat) : ResidentDenseLane k := .inl 4
private def seedDomainDivisor (k : Nat) : ResidentDenseLane k := .inl 7

private def seedDomainOldAddress (k : Nat) : Fin 9 × Bool ↪ Fin (seedDomainSize k) :=
  (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseLoadPort) k

private def seedDomainAddress (k : Nat) : Fin 8 × Bool ↪ Fin (14+seedDomainSize k) :=
  ⟨fun (i,b) => (seedNumber _).symm (.inr (seedDomainOldAddress k (seedInsertSlot i,b))),by
    rintro ⟨i,b⟩ ⟨j,c⟩ E
    have H := (seedDomainOldAddress k).injective (Sum.inr.inj ((seedNumber _).symm.injective E))
    have K : Function.Injective seedInsertSlot := by decide
    have G : b=c := congrArg Prod.snd H
    exact Prod.ext (K (congrArg Prod.fst H)) G⟩

private noncomputable def seedDomainLoaded (k : Nat) (fields : Fin 8 → List Bool) :
    Fin (14+seedDomainSize k) → Tape Bool :=
  (seed_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticPrepackedBank)
    (seedDomainAddress k) fields 8

private theorem seedDomainLoadedAt (k : Nat) (fields : Fin 8 → List Bool) (i : Fin 8) (b : Bool) :
    seedDomainLoaded k fields (seedDomainAddress k (i,b))=seedPlace ⟨[],fields i⟩ b := by
  unfold seedDomainLoaded
  rw [(seed_origin CSLibReciprocalCost
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_selected),ite_eq_left i.isLt]
  exact prepackedWordTape_eq _ _ _

private theorem seedDomainLoadedAway (k : Nat) (fields : Fin 8 → List Bool) (j : Fin (14+seedDomainSize k))
    (H : ∀ i b, seedDomainAddress k (i,b)≠j) : seedDomainLoaded k fields j=Tape.mk₂ [] [] := by
  unfold seedDomainLoaded
  rw [(seed_origin CSLibReciprocalCost
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_blank) (seedDomainAddress k) fields 8 j H]
  rfl

private theorem seedDomainOldLoaded (k : Nat) (payload : Fin 9 → List Bool) :
    (seed_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticPrepackedBank)
      (seedDomainOldAddress k) payload 9=
    (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldBankAt)
      k payload :=
  (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldLoadedAt)
    k payload

private theorem seedDomainOldAt (k : Nat) (payload : Fin 9 → List Bool) (i : Fin 9) (b : Bool) :
    (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldBankAt)
      k payload (seedDomainOldAddress k (i,b))=seedPlace ⟨[],payload i⟩ b := by
  rw [←seedDomainOldLoaded k payload,(seed_origin CSLibReciprocalCost
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_selected),ite_eq_left i.isLt]
  exact prepackedWordTape_eq _ _ _

/-- The exact arithmetic ingress compares one original bank image.
Only original field 2 is absent from the eight-field loader. Its
physical pair after seed computation has precisely that field's view. -/
private theorem seedDomainImage (k : Nat) (fields : Fin 8 → List Bool) (payload : Fin 9 → List Bool)
    (H : ∀ i, payload (seedInsertSlot i)=fields i) (j : Fin (seedDomainSize k)) :
    residentSeedImage (seedDomainNumber k) (seedDomainDest k) (seedDomainLoaded k fields) (payload 2) j=
      (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldBankAt)
        k payload j := by
  have Slot (b : Bool) : seedDomainOldAddress k (2,b) =
      (seedDomainNumber k).symm (.inl (seedDomainDest k,b)) := rfl
  by_cases D : ∃ b, seedDomainNumber k j=.inl (seedDomainDest k,b)
  · obtain ⟨b,K⟩ := D
    have E := (seedDomainNumber k).symm_apply_eq.mpr K.symm
    rw [←E,←Slot]
    have V : residentSeedImage (seedDomainNumber k) (seedDomainDest k) (seedDomainLoaded k fields) (payload 2)
        (seedDomainOldAddress k (2,b))=seedPlace ⟨[],payload 2⟩ b := by
      rw [Slot]
      simp only [residentSeedImage,Equiv.apply_symm_apply,eq_self,ite_true]
    exact V.trans (seedDomainOldAt k payload 2 b).symm
  · have V : residentSeedImage (seedDomainNumber k) (seedDomainDest k)
        (seedDomainLoaded k fields) (payload 2) j=seedDomainLoaded k fields ((seedNumber _).symm (.inr j)) := by
      unfold residentSeedImage
      cases E : seedDomainNumber k j with
      | inr _ => rfl
      | inl v =>
          rcases v with ⟨l,b⟩
          have N : l≠seedDomainDest k := by intro G; exact D ⟨b,E.trans (by rw [G])⟩
          change (if l=seedDomainDest k then seedPlace ⟨[],payload 2⟩ b else _) = _
          rw [ite_eq_right N]
    rw [V]
    by_cases F : ∃ i b, seedDomainOldAddress k (i,b)=j
    · obtain ⟨i,b,E⟩ := F
      have W : ∀ i : Fin 9, i=2 ∨ ∃ l : Fin 8, i=seedInsertSlot l := by decide
      rcases W i with U|⟨l,L⟩
      · subst i
        exact (D ⟨b,by rw [←E,Slot,Equiv.apply_symm_apply]⟩).elim
      · rw [←E,L]
        change seedDomainLoaded k fields (seedDomainAddress k (l,b))=_
        rw [seedDomainLoadedAt,seedDomainOldAt,H]
    · have C := seedDomainLoadedAway k fields ((seedNumber _).symm (.inr j))
        (fun i b K => F ⟨seedInsertSlot i,b,Sum.inr.inj ((seedNumber _).symm.injective K)⟩)
      rw [C,←seedDomainOldLoaded]
      exact ((seed_origin CSLibReciprocalCost
        PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_blank) (seedDomainOldAddress k)
          payload 9 j (fun i b K => F ⟨i,b,K⟩)).symm

private def seedDomainDenseCore (k : Nat) (hk : 0<k) (Hk : 1<k) :=
  (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseCore)
    k hk Hk

private def seedDomainHead (k : Nat) (hk : 0<k) : DenseInvokePhase (ResidentControl k hk) :=
  .pack (.left .choose)

private theorem seedDomainApart (k : Nat) : seedDomainDest k≠seedDomainRuler k :=
  fun E => (by decide : (1:Fin 21)≠4) (Sum.inl.inj E)

private def seedDomainSourceCore (k : Nat) (hk : 0<k) (Hk : 1<k) :=
  residentFreshSeedCore (seedDomainNumber k) (seedDomainDest k) (seedDomainRuler k)
    (seedDomainDivisor k) (seedDomainApart k)
    (seedDomainDenseCore k hk Hk) (seedDomainHead k hk)

private def seedDomainSourceLoader (k : Nat) (hk : 0<k) (Hk : 1<k) :=
  prepackedMultitape (seedDomainSourceCore k hk Hk) (.inl 0) (fun i b => seedDomainAddress k (i,b))

private def seedDomainDrain (k : Nat) (b : Bool) : Fin (14+seedDomainSize k+1) :=
  (prepResidentAddress (seedDomainNumber k) (.inl 14) b).succ

/-- For each fixed arity, the actual conventional loader, seed
preparation, original dense core and ordinary drain are one program. -/
def residentSeedFreeDenseSourceAt (k : Nat) (hk : 0<k) (Hk : 1<k) :=
  prepackedOutputMultitape (seedDomainSourceLoader k hk Hk) (seedDomainDrain k)

private theorem seedDomainDrain_injective (k : Nat) : Function.Injective (seedDomainDrain k) := by
  intro b c E
  exact congrArg Prod.snd (Sum.inl.inj ((seedDomainNumber k).symm.injective
    (Sum.inr.inj ((seedNumber _).symm.injective (Fin.succ_inj.mp E)))))

private theorem seedDomainLoadRun (k : Nat) (hk : 0<k) (Hk : 1<k) (fields : Fin 8 → List Bool) :
    (seedDomainSourceLoader k hk Hk).run (prepackedTicks (staticPrepackedFields fields))
      (prepackedInitial 0 (bootWire (List.ofFn fields))) =
      prepackedLift (Tape.mk₂ (bootWire (List.ofFn fields)).reverse []) (.inl 0,seedDomainLoaded k fields) :=
  (seed_origin CSLibReciprocalResidentF7
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentLoadRoute)
      (seedDomainSourceCore k hk Hk) (.inl 0) (seedDomainAddress k) fields (seedDomainLoaded k fields) rfl

private theorem seedDomainBlankAux (k : Nat) (fields : Fin 8 → List Bool) (a : QuotientAddr) :
    seedDomainLoaded k fields (prepDividerAddress (seedDomainSize k) a)=Tape.mk₂ [] [] := by
  refine seedDomainLoadedAway k fields _ ?_
  intro i b E
  cases (seedNumber _).symm.injective E

private theorem seedDomainBlankSeed (k : Nat) (fields : Fin 8 → List Bool) (b : Bool) :
    seedDomainLoaded k fields (prepResidentAddress (seedDomainNumber k) (seedDomainDest k) b)=Tape.mk₂ [] [] := by
  refine seedDomainLoadedAway k fields _ ?_
  intro i v E
  have H := Sum.inr.inj ((seedNumber _).symm.injective E)
  have C : seedDomainOldAddress k (seedInsertSlot i,v)=seedDomainOldAddress k (2,b) := H
  have Z : ∀ i : Fin 8, seedInsertSlot i≠2 := by decide
  exact Z i (congrArg Prod.fst ((seedDomainOldAddress k).injective C))

private theorem seedDomainPrefix (k : Nat) (hk : 0<k) (Hk : 1<k)
    (fields : Fin 8 → List Bool) (payload : Fin 9 → List Bool)
    (Fields : ∀ i, payload (seedInsertSlot i)=fields i)
    (P : 1<represented id (fields 2))
    (Seed : payload 2=canonicalBits (fields 3).length (2^(fields 3).length / represented id (fields 2))) :
    ∃ t≤residentFreshSeedRows (fields 3).length (fields 2).length,
      ∃ out : Fin (14+seedDomainSize k) → Tape Bool,
        (seedDomainSourceCore k hk Hk).run t (.inl 0,seedDomainLoaded k fields) =
          (.inr (.inr (.inr (seedDomainHead k hk))),out) ∧
        residentTapeView (seedDenseLanes (seedDomainSize k)) (seedDomainHead k hk,out) =
          (seedDomainHead k hk,
            (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldBankAt)
              k payload) := by
  obtain ⟨t,T,out,Run,_,Image,_⟩ :=
    mountedReciprocalSeedDenseEntry (seedDomainNumber k) (seedDomainDest k) (seedDomainRuler k)
      (seedDomainDivisor k) (seedDomainApart k) (seedDomainDenseCore k hk Hk) (seedDomainHead k hk)
      (fields 3) (fields 2) (seedDomainLoaded k fields) P
      (seedDomainLoadedAt k fields 3) (seedDomainLoadedAt k fields 2)
      (seedDomainBlankSeed k fields) (seedDomainBlankAux k fields)
  refine ⟨t,T,out,Run,Prod.ext rfl ?_⟩
  funext j
  change out ((seedNumber _).symm (.inr j))=_
  exact (Image j).trans (Seed ▸ seedDomainImage k fields payload Fields j)

private theorem seedDomainDenseRun (k : Nat) (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (DenseInvokePhase (ResidentControl k hk)) (14+seedDomainSize k)) (j : Nat) :
    (seedDomainSourceCore k hk Hk).run j (.inr (.inr (.inr s.1)),s.2)=
      let z := (residentTapeMachine (seedDenseLanes (seedDomainSize k)) (seedDomainDenseCore k hk Hk)).run j s
      (.inr (.inr (.inr z.1)),z.2) := by
  let md := seedResidentModulusAndDense (seedDomainNumber k) (seedDomainDest k) (seedDomainRuler k)
    (seedDomainDivisor k) (seedDomainApart k) (seedDomainDenseCore k hk Hk) (seedDomainHead k hk)
  let core := seedToDenseFixed (seedResidentLanes (seedDomainNumber k) (seedDomainDest k) (seedDomainRuler k)
    (seedDomainApart k)) (seedDomainDenseCore k hk Hk) (seedDomainHead k hk)
  unfold seedDomainSourceCore residentFreshSeedCore
  rw [seedFuseRightRun (seedNumeratorPrep (seedDomainNumber k) (seedDomainRuler k)) md
    (seedPrepGate (.inl 0)) (.inr (.inr s.1),s.2) j]
  unfold md seedResidentModulusAndDense
  rw [seedFuseRightRun (seedModulusPrep (seedDomainNumber k) (seedDomainDivisor k)) core
    (seedPrepGate (.inl (.inl (.ready .zero)))) (.inr s.1,s.2) j]
  unfold core
  rw [seedDenseResidentPower
    (seedResidentLanes (seedDomainNumber k) (seedDomainDest k) (seedDomainRuler k) (seedDomainApart k))
    (seedDomainDenseCore k hk Hk) (seedDomainHead k hk) s j]

private theorem seedDomainSourceStop (k : Nat) (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (DenseInvokePhase (ResidentControl k hk)) (14+seedDomainSize k))
    (H : (seedDomainDenseCore k hk Hk).step (residentTapeView (seedDenseLanes (seedDomainSize k)) s)=none) :
    (seedDomainSourceCore k hk Hk).step (.inr (.inr (.inr s.1)),s.2)=none := by
  let md := seedResidentModulusAndDense (seedDomainNumber k) (seedDomainDest k) (seedDomainRuler k)
    (seedDomainDivisor k) (seedDomainApart k) (seedDomainDenseCore k hk Hk) (seedDomainHead k hk)
  let core := seedToDenseFixed (seedResidentLanes (seedDomainNumber k) (seedDomainDest k) (seedDomainRuler k)
    (seedDomainApart k)) (seedDomainDenseCore k hk Hk) (seedDomainHead k hk)
  unfold seedDomainSourceCore residentFreshSeedCore
  rw [seedFuseRightStep (seedNumeratorPrep (seedDomainNumber k) (seedDomainRuler k)) md
    (seedPrepGate (.inl 0)) (.inr (.inr s.1),s.2)]
  unfold md seedResidentModulusAndDense
  rw [seedFuseRightStep (seedModulusPrep (seedDomainNumber k) (seedDomainDivisor k)) core
    (seedPrepGate (.inl (.inl (.ready .zero)))) (.inr s.1,s.2)]
  unfold core
  rw [seedDenseResidentStop _ _ _ s H]
  rfl


/-- The arithmetic and ordinary drain keep their existing tariff.
Remove just the seed's escaped field from the old paid loader and
add the separate fresh preparation and admission bound. -/
def residentSeedFreeSourceClockAt (k m a o D E d : Nat) : Nat :=
  residentDenseSourceClockAt k m a o D E (m+a) d - (3*(m+a)+4) +
    residentFreshSeedRows (m+a) d

private theorem residentSeedFreeSourceClock_split (k m a o D E d : Nat) :
    let w := m+a
    let n := D+E+1
    let budget := residentDensePackingBudget m a (D+1) (E+1)+1+
      residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) w d w n o
    residentSeedFreeSourceClockAt k m a o D E d =
      3*residentDenseInputSize m a o D E 0 d+32+
        residentFreshSeedRows w d+budget+(4*(o*n)+6) := by
  intro w n budget
  have K : residentDenseInputSize m a o D E w d=residentDenseInputSize m a o D E 0 d+w := by
    unfold residentDenseInputSize
    omega
  unfold residentSeedFreeSourceClockAt residentDenseSourceClockAt
  change 3*residentDenseInputSize m a o D E w d+36+budget+(4*(o*n)+6)-(3*w+4)+
    residentFreshSeedRows w d=_
  rw [K]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Fixed-arity conventional source on the authenticated eight-field
dense domain. The seed is computed from occupied divisor and ruler
fields on the same board. The actual generated seed and complete
bank equality admit the unchanged dense arithmetic and ordinary drain.
These are input-format hypotheses, not a malformed-wire validator. -/
theorem mountedSeedFreeDenseSourceAt {k p : Nat} [NeZero p]
    (hk : 0<k) (Hk : 1<k) (f g : Polynomial (ZMod p)) (m a o D E : Nat)
    (div : List Bool) (Pos : 0<m) (ModWidth : p≤2^m) (F : f.natDegree≤D) (G : g.natDegree≤E)
    (Order : E≤D) (Safe : (min D E+1)*(p-1)^2<2^(m+a)) (Small : o+1≤m+a)
    (Prime : 1<p) (Fits : p≤2^o) (Trial : div.length≤(D+E+1)*(m+a))
    (Divisor : represented id div=p) :
    let w := m+a
    let n := D+E+1
    let xs := residentDenseCoefficients m D f
    let ys := residentDenseCoefficients m E g
    let fields := residentSeedFreeFields xs.flatten ys.flatten div (List.replicate w false)
      (List.replicate n true) (List.replicate o false) (List.replicate m false) (List.replicate a false)
    let wire := bootWire (List.ofFn fields)
    let bits := packFixedBlocks o ((denseCoeffs (f*g) n).map ZMod.val)
    wire.length=2*residentDenseInputSize m a o D E 0 div.length+8 ∧
    (prepackedField bits).length=2*(o*n)+1 ∧
    ∃ (d t : Nat) (out : FixedBitMultitape.Config _ (14+residentDenseTapeCount k+2)),
      t≤d ∧ d≤residentSeedFreeSourceClockAt k m a o D E div.length ∧
      (residentSeedFreeDenseSourceAt k hk Hk).runToHalt d
        (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 wire))=some (t,out) ∧
      out.2 0=Tape.mk₁ (prepackedField bits) := by
  intro w n xs ys fields wire bits
  let seed := canonicalBits w (2^w/p)
  let payload := denseFieldPayload xs.flatten ys.flatten seed div (List.replicate w false)
      (List.replicate n true) (List.replicate o false) (List.replicate m false) (List.replicate a false)
  have SL : seed.length=w := canonicalBits_length _ _
  have FP : seed.length≤(2*(m+a))*(D+E+1) := by
    rw [SL]
    change w≤(2*w)*n
    have H := Nat.mul_le_mul_left (2*w) (show 1≤n by dsimp only [n]; omega)
    rw [Nat.mul_one] at H
    exact (by omega : w≤2*w).trans H
  have Cert := (canonicalReciprocalCertificate Prime w).2
  obtain ⟨s,old,word,Runs,Proj,Pair,Word,Output⟩ :=
    mountedDenseProductArithmeticAt hk Hk f g m a o D E seed div Pos ModWidth F G Order Safe
      Small Prime Fits FP Trial Divisor Cert
  obtain ⟨ticks,Cap,Run⟩ := Runs
  have FieldLink (i : Fin 8) : payload (seedInsertSlot i)=fields i := by
    fin_cases i <;> rfl
  have Prime' : 1<represented id (fields 2) := Divisor.symm ▸ Prime
  have Ident : payload 2=canonicalBits (fields 3).length (2^(fields 3).length / represented id (fields 2)) := by
    change seed=canonicalBits (List.replicate w false).length
      (2^(List.replicate w false).length / represented id div)
    rw [List.length_replicate,Divisor]
  obtain ⟨prep,Bound,entry,Init,View⟩ := seedDomainPrefix k hk Hk fields payload FieldLink Prime' Ident
  let core := residentTapeMachine (seedDenseLanes (seedDomainSize k)) (seedDomainDenseCore k hk Hk)
  let final := core.run ticks (seedDomainHead k hk,entry)
  have Ref := denseInvokeMultitape_run (residentDenseNumber k)
    ((seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseLeft) k)
    ((seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseRight) k)
    ((seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseMachineAt)
      k hk Hk)
    (.inl (.front .enter,
      (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentLayoutAt) k))
    (seedDomainHead k hk,
      (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldBankAt)
        k payload) ticks
  have Paid : (seedDomainDenseCore k hk Hk).run ticks
      (seedDomainHead k hk,
        (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseFieldBankAt)
          k payload)=(.compute s.1,s.2) := Ref.trans (congrArg Prod.fst Run)
  obtain ⟨Final,_⟩ :=
    residentTapeRun (seedDenseLanes (seedDomainSize k)) (seedDomainDenseCore k hk Hk)
      (seedDomainHead k hk,entry) ticks
  rw [View,Paid] at Final
  change residentTapeView (seedDenseLanes (seedDomainSize k)) final=(.compute s.1,s.2) at Final
  let endCfg : FixedBitMultitape.Config
      (Fin 4 ⊕ (Fin 4 ⊕ (SeedCombinedControl ⊕ DenseInvokePhase (ResidentControl k hk))))
      (14+seedDomainSize k) := (.inr (.inr (.inr final.1)),final.2)
  have Reach : (seedDomainSourceCore k hk Hk).run (prep+ticks) (.inl 0,seedDomainLoaded k fields)=endCfg := by
    rw [FixedBitMultitape.run_add,Init]
    exact seedDomainDenseRun k hk Hk (seedDomainHead k hk,entry) ticks
  let z := prepackedLift (m:=8) (Tape.mk₂ wire.reverse []) endCfg
  have Ready : (seedDomainSourceLoader k hk Hk).run (prepackedTicks (staticPrepackedFields fields)+(prep+ticks))
      (prepackedInitial 0 wire)=z := by
    rw [FixedBitMultitape.run_add,seedDomainLoadRun]
    change (prepackedMultitape (seedDomainSourceCore k hk Hk) (.inl 0) (fun i b => seedDomainAddress k (i,b))).run
      (prep+ticks) (prepackedLift (Tape.mk₂ wire.reverse []) (.inl 0,seedDomainLoaded k fields))=z
    rw [prepackedMultitape_liftRun,Reach]
  have AH : (seedDomainDenseCore k hk Hk).step (.compute s.1,s.2)=none :=
    (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentDenseCoreReady)
      k hk Hk s old Proj (congrArg Option.isSome Output)
  have Halt : (seedDomainSourceCore k hk Hk).step endCfg=none :=
    seedDomainSourceStop k hk Hk final ((congrArg (seedDomainDenseCore k hk Hk).step Final).trans AH)
  have Stop : (seedDomainSourceLoader k hk Hk).step z=none := by
    change (prepackedMultitape (seedDomainSourceCore k hk Hk) (.inl 0) (fun i b => seedDomainAddress k (i,b))).step
      (prepackedLift (Tape.mk₂ wire.reverse []) endCfg)=none
    simp only [prepackedMultitape_liftStep,Halt,Option.map_none]
  have W (b : Bool) : z.2 (seedDomainDrain k b)=prepackedWordTape [] bits b := by
    rw [prepackedWordTape_eq]
    change final.2 ((seedDenseLanes (seedDomainSize k)).address (seedDomainNumber k |>.symm (.inl (.inl 14,b))))=_
    exact (congrFun (congrArg Prod.snd Final) _).trans ((Pair b).trans (toomStandardWordTape_eq Word b))
  obtain ⟨d,J,t,T,All⟩ := mountedReciprocalSourceOutput (seedDomainSourceLoader k hk Hk)
    wire (seedDomainDrain k) (seedDomainDrain_injective k) (prepackedTicks (staticPrepackedFields fields)+(prep+ticks))
    z bits Ready Stop W
  have CX : xs.flatten.length=m*(D+1) :=
    (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseCoefficientLength) m D f
  have CY : ys.flatten.length=m*(E+1) :=
    (seed_origin CSLibDenseOperandPack PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.denseCoefficientLength) m E g
  have FieldSize : ((List.ofFn fields).map List.length).sum=residentDenseInputSize m a o D E 0 div.length := by
    change [xs.flatten.length,ys.flatten.length,div.length,(List.replicate w false).length,
      (List.replicate n true).length,(List.replicate o false).length,(List.replicate m false).length,
      (List.replicate a false).length].sum=_
    simp only [CX,CY,List.length_replicate,List.sum_cons,List.sum_nil,residentDenseInputSize,w,n]
    omega
  have Load : prepackedTicks (staticPrepackedFields fields)=3*residentDenseInputSize m a o D E 0 div.length+32 := by
    rw [densePacketLoadTicks,FieldSize]
  have OutLength : bits.length=o*n := by simp [bits,packFixedBlocksLength,denseCoeffs]
  have Size : wire.length=2*residentDenseInputSize m a o D E 0 div.length+8 := by
    rw [show wire=bootWire (List.ofFn fields) from rfl,bootWireLength,FieldSize,List.length_ofFn]
  have Budget : d≤residentSeedFreeSourceClockAt k m a o D E div.length := by
    rw [residentSeedFreeSourceClock_split]
    rw [Load,OutLength] at J
    change prep≤residentFreshSeedRows (List.replicate w false).length div.length at Bound
    rw [List.length_replicate] at Bound
    change ticks≤residentDensePackingBudget m a (D+1) (E+1)+1+
      residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) seed.length div.length w n o at Cap
    rw [SL] at Cap
    have Am : residentDensePackingBudget m a (D+1) (E+1)+1+
      residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) w div.length w n o =
      residentDensePackingBudget m a (D+1) (E+1)+1+
      residentOperandBudgetAt k ((m+a)*(D+1)) ((m+a)*(E+1)) (m+a) div.length (m+a) (D+E+1) o := rfl
    rw [Am] at Cap
    have Prep : prep≤residentFreshSeedRows (m+a) div.length := Bound
    have CJ : d≤3*residentDenseInputSize m a o D E 0 div.length+32+(prep+ticks)+(4*(o*(D+E+1))+6) := J
    omega
  refine ⟨Size,?_,d,t,_,T,Budget,All,rfl⟩
  rw [(seed_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.fieldLength),OutLength]


/-- The generic seed-free literal source is compiled once, with its own
measured first-halt witness. The distinct nine-field supplied-seed
entry and its arithmetic receipt are unchanged. -/
theorem mountedRawSeedFreeDensePackedProductAt {k p b : Nat} [NeZero p]
    (hk : 0<k) (Hk : 1<k)
    (C : BinaryCodec (DrainSymbol (14+residentDenseTapeCount k+2)) b)
    (f g : Polynomial (ZMod p)) (m a o D E : Nat)
    (div : List Bool) (Pos : 0<m) (ModWidth : p≤2^m) (F : f.natDegree≤D) (G : g.natDegree≤E)
    (Order : E≤D) (Safe : (min D E+1)*(p-1)^2<2^(m+a)) (Small : o+1≤m+a)
    (Prime : 1<p) (Fits : p≤2^o) (Trial : div.length≤(D+E+1)*(m+a))
    (Divisor : represented id div=p) :
    let w := m+a
    let n := D+E+1
    let xs := residentDenseCoefficients m D f
    let ys := residentDenseCoefficients m E g
    let fields := residentSeedFreeFields xs.flatten ys.flatten div (List.replicate w false)
      (List.replicate n true) (List.replicate o false) (List.replicate m false) (List.replicate a false)
    let bits := packFixedBlocks o ((denseCoeffs (f*g) n).map ZMod.val)
    (bootWire (List.ofFn fields)).length=2*residentDenseInputSize m a o D E 0 div.length+8 ∧
    (prepackedField bits).length=2*(o*n)+1 ∧
    ∃ t≤residentSeedFreeSourceClockAt k m a o D E div.length,
      RawReciprocalResult C (m:=7) (n:=14+residentDenseTapeCount k) (List.ofFn fields)
        (residentSeedFreeDenseSourceAt k hk Hk) bits t := by
  intro w n xs ys fields bits
  obtain ⟨L,R,d,t,out,A,B,Source,Word⟩ :=
    mountedSeedFreeDenseSourceAt hk Hk f g m a o D E div Pos ModWidth F G Order Safe
      Small Prime Fits Trial Divisor
  exact ⟨L,R,t,A.trans B,
    mountedRawReciprocal_of_source C (List.ofFn fields) (by simp)
      (residentSeedFreeDenseSourceAt k hk Hk) d t out bits Source Word⟩

private def seedCompilerRows (t : Nat) : Nat :=
  (t+2)*(Nat.log 2 (t+2)+1)

private theorem seedCompilerRows_add {a b t : Nat} (T : t≤a+b) :
    seedCompilerRows t≤4*(seedCompilerRows a+seedCompilerRows b) := by
  let v := max a b
  have V₁ : a≤v := le_max_left _ _
  have V₂ : b≤v := le_max_right _ _
  have N : t+2≤(v+2)*2 := by omega
  have L : Nat.log 2 (t+2)+1≤2*(Nat.log 2 (v+2)+1) := by
    have H := Nat.log_monotone (b:=2) N
    rw [Nat.log_mul_base (by decide : 1<2) (by omega)] at H
    omega
  have P : seedCompilerRows t≤4*seedCompilerRows v := by
    unfold seedCompilerRows
    calc
      _≤((v+2)*2)*(2*(Nat.log 2 (v+2)+1)) := Nat.mul_le_mul N L
      _=_ := by ring
  have E : seedCompilerRows v≤seedCompilerRows a+seedCompilerRows b := by
    rcases Nat.le_total a b with H|H
    · change seedCompilerRows (max a b)≤_
      rw [max_eq_right H]
      omega
    · change seedCompilerRows (max a b)≤_
      rw [max_eq_left H]
      omega
  exact P.trans (Nat.mul_le_mul_left 4 E)

private def seedWireClock (W L r : Nat) : Nat :=
  2*L*(W+1)+3+5*W*(61*L+r+12)+r*(2*W+8)+W+12

private theorem seedWireClock_mono {W L L' r : Nat} (H : L≤L') :
    seedWireClock W L r≤seedWireClock W L' r := by
  unfold seedWireClock
  gcongr

private theorem seedCompilerClock_split (q W L r t : Nat) :
    rawReciprocalClock q W L r t=seedWireClock W L r+10*W*(80*q+2)*seedCompilerRows t := by
  unfold rawReciprocalClock seedWireClock seedCompilerRows
  ring

private theorem seedCompilerClock_add {q W L L' r a s t : Nat}
    (Q : 2≤q) (Lle : L'≤L) (T : t≤a+s) :
    rawReciprocalClock (q+14) W L' r t≤
      32*rawReciprocalClock q W L r a+40*W*(80*(q+14)+2)*seedCompilerRows s := by
  let u := 80*q+2
  let v := 80*(q+14)+2
  have U : v≤8*u := by
    dsimp only [u,v]
    omega
  rw [seedCompilerClock_split,seedCompilerClock_split]
  change seedWireClock W L' r+10*W*v*seedCompilerRows t≤
    32*(seedWireClock W L r+10*W*u*seedCompilerRows a)+40*W*v*seedCompilerRows s
  calc
    _≤seedWireClock W L r+10*W*v*(4*(seedCompilerRows a+seedCompilerRows s)) :=
      Nat.add_le_add (seedWireClock_mono Lle) (Nat.mul_le_mul_left _ (seedCompilerRows_add T))
    _=seedWireClock W L r+40*W*v*seedCompilerRows a+40*W*v*seedCompilerRows s := by ring
    _≤32*seedWireClock W L r+40*W*(8*u)*seedCompilerRows a+40*W*v*seedCompilerRows s := by
      have A : seedWireClock W L r≤32*seedWireClock W L r := by omega
      exact Nat.add_le_add_right
        (Nat.add_le_add A (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ U))) _
    _=_ := by ring

/-- Only the fresh arithmetic setup contributes this additional
compiler term. W is the fixed physical block width of the codec,
independent of all operand lengths and of the reduction width w. -/
def residentFreshSeedBinaryCharge (k W w d : Nat) : Nat :=
  40*W*(80*(14+residentDenseTapeCount k+2)+2)*seedCompilerRows (residentFreshSeedRows w d)

/-- Direct comparison to the old numeric dense compiler bound. The
shorter wire does not increase serialization cost. We keep the old
bound as a comparison only: no supplied-seed machine is run. -/
theorem residentSeedFreeRawClockAt_le_existing {k m a o D E d W t : Nat}
    (Source : t≤residentSeedFreeSourceClockAt k m a o D E d) :
    let w := m+a
    let r := 2*(o*(D+E+1))+1
    let A := residentDenseSourceClockAt k m a o D E w d
    rawReciprocalClock (14+residentDenseTapeCount k+2) W
      (2*residentDenseInputSize m a o D E 0 d+8) r t≤
      32*rawReciprocalClock (residentDenseTapeCount k+2) W
        (2*residentDenseInputSize m a o D E w d+9) r A+
      residentFreshSeedBinaryCharge k W w d := by
  intro w r A
  have L₀ : residentDenseInputSize m a o D E 0 d≤residentDenseInputSize m a o D E w d := by
    unfold residentDenseInputSize
    omega
  have L : 2*residentDenseInputSize m a o D E 0 d+8≤2*residentDenseInputSize m a o D E w d+9 := by omega
  have T : t≤A+residentFreshSeedRows w d := by
    have E : t≤A-(3*w+4)+residentFreshSeedRows w d := Source
    omega
  have Compare := seedCompilerClock_add (q:=residentDenseTapeCount k+2) (W:=W) (r:=r)
    (by omega : 2≤residentDenseTapeCount k+2) L T
  rw [show residentDenseTapeCount k+2+14=14+residentDenseTapeCount k+2 by omega] at Compare
  exact Compare

/-- Existing fixed-arity dense bucket plus the independent charge
for fresh setup. No new exponent bound for the fresh seed is used. -/
theorem residentSeedFreeRawClockAt_le_bucket {k m a o D E d W t : Nat} (K : 2≤k)
    (Width : 1≤m+a) (Order : E≤D) (Small : o≤m+a) (Divisor : d≤(D+E+1)*(m+a))
    (Source : t≤residentSeedFreeSourceClockAt k m a o D E d) :
    let w := m+a
    let N := (D+E+1)*w
    let h := Nat.clog k (2*N+1)
    rawReciprocalClock (14+residentDenseTapeCount k+2) W
      (2*residentDenseInputSize m a o D E 0 d+8) (2*(o*(D+E+1))+1) t≤
      (32*residentDenseTwoTapeCoefficientAt k W)*(toomPointCount k)^h*(h+1)+
      residentFreshSeedBinaryCharge k W w d := by
  intro w N h
  have S : w≤(2*(m+a))*(D+E+1) := by
    have P := Nat.mul_le_mul_left (2*(m+a)) (show 1≤D+E+1 by omega)
    rw [Nat.mul_one] at P
    exact (by dsimp only [w]; omega : w≤2*(m+a)).trans P
  have B := residentDenseRawClockAt_le_bucket (W:=W) K Width Order Small S Divisor
    (le_rfl : residentDenseSourceClockAt k m a o D E w d≤_)
  have C := residentSeedFreeRawClockAt_le_existing (W:=W) Source
  exact C.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left 32 B) _).trans (by
    simp only [Nat.mul_assoc]; exact le_rfl))

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
