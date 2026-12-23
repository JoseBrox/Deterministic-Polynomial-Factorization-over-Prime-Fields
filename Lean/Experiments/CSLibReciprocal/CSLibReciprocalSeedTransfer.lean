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

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
