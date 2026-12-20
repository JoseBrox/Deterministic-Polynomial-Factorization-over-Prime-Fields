import FactorizationAlgebra.MountedToomBoundedRecursion

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Only the live physical ownership is in the packet, never the dormant parent. -/
abbrev ToomFlatPacket (B : Type) (k : Nat) :=
  ReusableProductPorts (ToomGlobalChildBank B k) × ToomRoleLayout k × ToomRoleStack k

private def flatTrap (B : Type) (k : Nat) :
    ToomGlobalChild B (Sum (ToomFlatPacket B k) (ToomFlatPacket B k)) k where
  enter p a z := .inl (p,a,z)
  tick c := (c,[])
  leave
    | .inl _ => none
    | .inr c => some c

private def flatLocalMachine (B : Type) (k : Nat) (hk : 0 < k) :=
  toomWidthDispatchedChild (toomRecursiveCutoff k) (mountedToomRoleBase B k)
    (mountedToomGlobalNonleaf (flatTrap B k) hk)

abbrev ToomFlatLocal (B : Type) (k : Nat) :=
  ToomWidthDispatchState B (ToomRoleBaseState B k)
    (ToomGlobalNonleafState B (Sum (ToomFlatPacket B k) (ToomFlatPacket B k)) k)
    k (toomRecursiveCutoff k)

/-- The extra track is a one-ended unary tape with its head always
at the end. `[]` observes its root sentinel; cons/tail writes/moves
over one marker only. No recursion capacity or saved host state is
present. All suspended parent words and control reside on the
existing tagged role stack. -/
structure ToomFlatState (B : Type) (k : Nat) where
  live : ToomFlatLocal B k
  marks : List Unit

private def flatEnter {B : Type} {k : Nat} (hk : 0 < k)
    (p : ToomFlatPacket B k) (marks : List Unit) : ToomFlatState B k :=
  ⟨(flatLocalMachine B k hk).enter p.1 p.2.1 p.2.2,marks⟩

private def flatReturnedRole {B S : Type} {k : Nat} (p : ToomFlatPacket B k) :
    ToomRoleArithmeticState B S k :=
  let r (i : Fin 3) := match i.val with | 0 => p.1.left | 1 => p.1.right | _ => p.1.product
  .restoring p.1.bank.1 (.ready p.2.1 (routeToomPhysical p.2.1 r p.1.bank.2) p.2.2 none [.returnFrame])

private def flatResume {B : Type} {k : Nat} (p : ToomFlatPacket B k) : ToomFlatLocal B k :=
  .toom (.layer (.sites (toomRoleArithmeticTick (flatTrap B k) (.active (.inr p))).1))

private def flatRequest {B : Type} {k : Nat} : ToomFlatLocal B k → Option (ToomFlatPacket B k)
  | .toom (.layer (.sites (.active (.inl p)))) => some p
  | _ => none

private def flatLocalLeave {B : Type} {k : Nat} (hk : 0 < k) (s : ToomFlatLocal B k) :=
  (flatLocalMachine B k hk).leave s

/-- Uniform local controller. The actual saved parent is recovered
by the original role pop, which reads its physical frame tag.
One additional step is charged to start each reified request. -/
def toomFlatTick {B : Type} {k : Nat} (hk : 0 < k)
    (s : ToomFlatState B k) : ToomFlatState B k × List Bool :=
  match flatRequest s.live with
  | some p => (flatEnter hk p (()::s.marks),[])
  | none =>
    match flatLocalLeave hk s.live, s.marks with
    | some p, _::ds => (⟨flatResume p,ds⟩,[])
    | some _, [] => (s,[])
    | none, _ =>
      let v := (flatLocalMachine B k hk).tick s.live
      (⟨v.1,s.marks⟩,v.2)

/-- Root/current-user return observes the same actual ports and
tagged stack, only when the distinct depth sentinel is visible. -/
def mountedToomFlatGlobal (B : Type) (k : Nat) (hk : 0 < k) :
    ToomGlobalChild B (ToomFlatState B k) k where
  enter p a z := flatEnter hk (p,a,z) []
  tick := toomFlatTick hk
  leave s := match s.marks with
    | [] => flatLocalLeave hk s.live
    | _::_ => none

private def appendFlatMarks {B : Type} {k : Nat}
    (tail : List Unit) (s : ToomFlatState B k) : ToomFlatState B k :=
  ⟨s.live,s.marks++tail⟩

private theorem flatRequestsNotDone {B : Type} {k : Nat} (hk : 0 < k)
    (s : ToomFlatLocal B k) (p : ToomFlatPacket B k) (H : flatRequest s = some p) :
    flatLocalLeave hk s = none := by
  cases s <;> try contradiction
  rename_i a
  cases a <;> try contradiction
  rename_i a
  cases a <;> try contradiction
  rfl

theorem toomFlatTick_idle {B : Type} {k : Nat} (hk : 0 < k) (s : ToomFlatState B k)
    (H : ((mountedToomFlatGlobal B k hk).leave s).isSome = true) :
    toomFlatTick hk s = (s,[]) := by
  rcases s with ⟨a,d⟩
  cases d with
  | cons _ _ => contradiction
  | nil =>
    change (flatLocalLeave hk a).isSome = true at H
    cases E : flatLocalLeave hk a with
    | none => rw [E] at H; contradiction
    | some p =>
      have J : flatRequest a = none := by
        cases F : flatRequest a with
        | none => rfl
        | some q => rw [flatRequestsNotDone hk a q F] at E; contradiction
      simp only [toomFlatTick,J,E]

/-- Adding an outside continuation below the current cursor is
transparent to every step until this activation returns to its
sentinel. Appending here is solely a proof relation: the machine
does one physical cons or tail at a time. -/
private theorem flatTick_append {B : Type} {k : Nat} (hk : 0 < k) (d : List Unit)
    (s : ToomFlatState B k) (H : (mountedToomFlatGlobal B k hk).leave s = none) :
    toomFlatTick hk (appendFlatMarks d s) =
      (appendFlatMarks d (toomFlatTick hk s).1,(toomFlatTick hk s).2) := by
  rcases s with ⟨a,marks⟩
  cases E : flatRequest a <;> cases F : flatLocalLeave hk a <;> cases marks <;>
    simp [toomFlatTick,appendFlatMarks,E,F,flatEnter,mountedToomFlatGlobal] at H ⊢

private abbrev FlatAbstractState (B : Type) (k : Nat) :=
  ToomWidthDispatchState B (ToomRoleBaseState B k)
    (ToomGlobalNonleafState B (ToomFlatState B k) k) k (toomRecursiveCutoff k)

private def flatAbstractMachine (B : Type) (k : Nat) (hk : 0 < k) :=
  toomWidthDispatchedChild (toomRecursiveCutoff k) (mountedToomRoleBase B k)
    (mountedToomGlobalNonleaf (mountedToomFlatGlobal B k hk) hk)

private def flatView {B : Type} {k : Nat} : FlatAbstractState B k → ToomFlatState B k
  | .probe s h => ⟨.probe s h,[]⟩
  | .base s => ⟨.base s,[]⟩
  | .toom (.prepare s a z) => ⟨.toom (.prepare s a z),[]⟩
  | .toom (.reclaim s) => ⟨.toom (.reclaim s),[]⟩
  | .toom (.returned p a z) => ⟨.toom (.returned p a z),[]⟩
  | .toom .malformed => ⟨.toom .malformed,[]⟩
  | .toom (.layer (.live s p a z)) => ⟨.toom (.layer (.live s p a z)),[]⟩
  | .toom (.layer (.sites s)) =>
    match s with
    | .active s => appendFlatMarks [()] s
    | .choose i b a p z => ⟨.toom (.layer (.sites (.choose i b a p z))),[]⟩
    | .saving b s => ⟨.toom (.layer (.sites (.saving b s))),[]⟩
    | .restoring b s => ⟨.toom (.layer (.sites (.restoring b s))),[]⟩
    | .ready b a p z => ⟨.toom (.layer (.sites (.ready b a p z))),[]⟩
    | .bad => ⟨.toom (.layer (.sites .bad)),[]⟩

private theorem flatView_leave {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatAbstractState B k) :
    (mountedToomFlatGlobal B k hk).leave (flatView s) = (flatAbstractMachine B k hk).leave s := by
  cases s with
  | probe _ _ => rfl
  | base _ => rfl
  | toom s =>
    cases s with
    | layer r =>
      cases r with
      | live _ _ _ _ => rfl
      | sites a =>
        cases a <;> try rfl
        rename_i d
        rcases d with ⟨_,m⟩
        cases m <;> rfl
    | _ => rfl


private theorem flatActiveTick {B : Type} {k : Nat} (hk : 0 < k) (s : ToomFlatState B k) :
    (flatAbstractMachine B k hk).tick (.toom (.layer (.sites (.active s)))) =
      let u := toomRoleArithmeticTick (mountedToomFlatGlobal B k hk) (.active s)
      (.toom (.layer (.sites u.1)),u.2) := rfl

private theorem flatChooseTick {B S : Type} {k : Nat} (P : ToomGlobalChild B S k)
    (i : ToomStackTag k) (b : B) (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (z : ToomRoleStack k) :
    toomGlobalNonleafTick P (.layer (.sites (.choose i b a p z))) =
      let u := toomRoleArithmeticTick P (.choose i b a p z)
      (.layer (.sites u.1),u.2) := rfl

private theorem toomFlatView_step {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatAbstractState B k) :
    let a := (flatAbstractMachine B k hk).tick s
    ∃ t ≤ 2, execute (toomFlatTick hk) t (flatView s) = (flatView a.1,a.2) := by
  dsimp only
  cases s with
  | probe s h =>
    rcases s with ⟨a,p⟩
    cases a with
    | probe _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
    | rewind _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
    | ready v => cases v <;> exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
  | base s =>
    refine ⟨1,by omega,?_⟩
    cases E : (mountedToomRoleBase B k).leave s with
    | none => simp [flatView,toomFlatTick,flatRequest,flatLocalLeave,flatLocalMachine,flatAbstractMachine,
        toomWidthDispatchedChild,E,execute.eq_2,execute.eq_1]
    | some p =>
      have I := (mountedToomRoleBaseBound B k 0 s.other).idle s (by simp only [E,Option.isSome_some])
      simp [flatView,toomFlatTick,flatRequest,flatLocalLeave,flatLocalMachine,flatAbstractMachine,
        toomWidthDispatchedChild,E,I,execute.eq_2,execute.eq_1]
  | toom s =>
    cases s with
    | prepare s a z =>
      cases s with
      | width _ _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
      | fan _ _ _ _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
      | ready u => cases u <;> exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
    | reclaim z =>
      refine ⟨1,by omega,?_⟩
      simp only [flatView,toomFlatTick,flatRequest,flatLocalLeave,flatLocalMachine,flatAbstractMachine,
        toomWidthDispatchedChild,mountedToomGlobalNonleaf,toomGlobalNonleafTick,execute.eq_2,execute.eq_1,List.append_nil]
      split <;> rfl
    | returned _ _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
    | malformed => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
    | layer z =>
      cases z with
      | live s p a z =>
        cases s with
        | left _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
        | right _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
        | children s _ => cases s <;> exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
        | readback v h =>
          cases v with
          | interpolate _ _ _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
          | normalize v _ => cases v <;> exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
      | sites s =>
        cases s with
        | choose i b a p z =>
          refine ⟨1,by omega,?_⟩
          by_cases H : i.val < toomPointCount k <;>
            simp [flatView,toomFlatTick,flatRequest,flatLocalLeave,flatLocalMachine,flatAbstractMachine,
              toomWidthDispatchedChild,mountedToomGlobalNonleaf,flatChooseTick,
              toomRoleArithmeticTick,execute.eq_2,execute.eq_1,H]
        | ready _ _ _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
        | bad => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
        | saving b s =>
          cases s with
          | push _ _ _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
          | pop _ _ _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
          | ready _ _ _ _ todo =>
            cases todo with
            | nil => exact ⟨2,by omega,rfl⟩
            | cons _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
        | restoring b s => cases s with
          | push _ _ _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
          | pop _ _ _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
          | ready _ _ _ i todo =>
            cases todo with
            | nil => cases i <;> exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
            | cons _ _ => exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,List.append_nil]; rfl⟩
        | active a =>
          refine ⟨1,by omega,?_⟩
          rw [flatActiveTick]
          cases H : (mountedToomFlatGlobal B k hk).leave a with
          | none =>
            have U : toomRoleArithmeticTick (mountedToomFlatGlobal B k hk) (.active a) =
                (.active (toomFlatTick hk a).1,(toomFlatTick hk a).2) := by
              simp only [toomRoleArithmeticTick,H,Option.isSome_none,Bool.false_eq_true,ite_false]
              rfl
            rw [U]
            change execute (toomFlatTick hk) 1 (appendFlatMarks [()] a) =
              (appendFlatMarks [()] (toomFlatTick hk a).1,(toomFlatTick hk a).2)
            simp only [execute.eq_2,flatTick_append hk [()] a H,execute.eq_1,List.append_nil]
          | some p =>
            have U : toomRoleArithmeticTick (mountedToomFlatGlobal B k hk) (.active a) =
                (flatReturnedRole p,[]) := by
              simp only [toomRoleArithmeticTick,H,Option.isSome_some,ite_true]
              change ((match (mountedToomFlatGlobal B k hk).leave a with
                | some (p,b,z) =>
                  let r (i : Fin 3) := match i.val with | 0 => p.left | 1 => p.right | _ => p.product
                  ToomRoleArithmeticState.restoring p.bank.1
                    (.ready b (routeToomPhysical b r p.bank.2) z none [.returnFrame])
                | none => ToomRoleArithmeticState.active a),[]) = _
              rw [H]
              rcases p with ⟨p,b,z⟩
              rfl
            rw [U]
            rcases a with ⟨l,m⟩
            cases m with
            | cons _ _ => contradiction
            | nil =>
              change flatLocalLeave hk l = some p at H
              have F : flatRequest l = none := by
                cases E : flatRequest l with
                | none => rfl
                | some q => rw [flatRequestsNotDone hk l q E] at H; contradiction
              simp only [execute.eq_2,flatView,appendFlatMarks,List.nil_append,toomFlatTick,H,F,
                execute.eq_1,flatResume]
              cases p with
              | mk p az => cases az; rfl

private theorem toomFlatView_execute {B : Type} {k : Nat} (hk : 0 < k)
    (t : Nat) (s : FlatAbstractState B k) :
    ∃ u ≤ 2*t, execute (toomFlatTick hk) u (flatView s) =
      let v := execute (flatAbstractMachine B k hk).tick t s
      (flatView v.1,v.2) := by
  induction t generalizing s with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ t ih =>
    obtain ⟨a,ha,A⟩ := toomFlatView_step hk s
    let r := (flatAbstractMachine B k hk).tick s
    obtain ⟨b,hb,F⟩ := ih r.1
    refine ⟨a+b,by omega,?_⟩
    rw [execute_add,A]
    change ((execute (toomFlatTick hk) b (flatView r.1)).1,
      r.2 ++ (execute (toomFlatTick hk) b (flatView r.1)).2) = _
    rw [F]
    rfl

private theorem mountedToomFlatOfAbstract {B : Type} {k : Nat} (hk : 0 < k)
    (bank : B) (N C : Nat) (H : ToomGlobalChildBound (flatAbstractMachine B k hk) bank N C) :
    ToomGlobalChildBound (mountedToomFlatGlobal B k hk) bank N (2*C) := by
  refine ⟨toomFlatTick_idle hk,?_⟩
  intro x y X Y a z
  let p : ReusableProductPorts (ToomGlobalChildBank B k) :=
    ⟨(bank,toomRoleBlankLoans k),⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩
  obtain ⟨u,hu,prod,U,Z,V,L⟩ := H.run x y X Y a z
  let start := (flatAbstractMachine B k hk).enter p a z
  have E : flatView start = (mountedToomFlatGlobal B k hk).enter p a z := rfl
  obtain ⟨v,hv,F⟩ := toomFlatView_execute hk u start
  refine ⟨v,by omega,prod,?_,?_,V,L⟩
  · have K := congrArg Prod.fst F
    change (mountedToomFlatGlobal B k hk).leave
      (execute (toomFlatTick hk) v ((mountedToomFlatGlobal B k hk).enter p a z)).1 = _
    rw [← E,K,flatView_leave]
    exact U
  · exact (congrArg Prod.snd F).trans Z

/-- This is a conservative recurrence in the actual composed tick
semantics. The factor two pays for reification, not a sharp bit
tariff; no fast arithmetic or multitape compilation is assumed. -/
def toomFlatGlobalBudget (k N : Nat) : Nat :=
  let T := toomRecursiveCutoff k
  if h : 2 ≤ k ∧ T < N then
    let w := toomRecursiveLimbWidth k N
    2*(mountedToomGlobalNonleafBudget k N w (toomFlatGlobalBudget k (toomPointWidth w k))+2*min N T+3)
  else
    2*(schoolbookBaseBudget N N+2*min N T+3)
termination_by N
decreasing_by exact toomRecursivePointWidth_lt h.1 h.2 (toomRecursiveLimbWidth_spec (by omega) N).2

/-- Uniform fixed-bank exact multiplication for every width, with
no depth input: strong induction is over the actual scanned width,
and all smaller invocations use the very same executable. -/
theorem mountedToomFlatGlobalBound (B : Type) (k : Nat) (hk : 2 ≤ k) (bank : B) (N : Nat) :
    ToomGlobalChildBound (mountedToomFlatGlobal B k (by omega)) bank N (toomFlatGlobalBudget k N) := by
  have hp : 0 < k := by omega
  let T := toomRecursiveCutoff k
  let P := mountedToomRoleBase B k
  let R := mountedToomFlatGlobal B k hp
  let Q := mountedToomGlobalNonleaf R hp
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have MP : ToomGlobalChildBound P bank N (schoolbookBaseBudget N N) :=
      mountedToomRoleBaseBound B k N bank
    have Iq (s : ToomGlobalNonleafState B (ToomFlatState B k) k)
        (H : (Q.leave s).isSome = true) : Q.tick s = (s,[]) := by
      cases s <;> first | rfl | contradiction
    rw [toomFlatGlobalBudget]
    by_cases H : T < N
    · have h : 2 ≤ k ∧ toomRecursiveCutoff k < N := ⟨hk,H⟩
      rw [dite_eq_left h]
      let w := toomRecursiveLimbWidth k N
      have W := toomRecursiveLimbWidth_spec hp N
      have D := toomRecursivePointWidth_lt hk H W.2
      have M : ToomGlobalChildBound R bank (toomPointWidth w k)
          (toomFlatGlobalBudget k (toomPointWidth w k)) := ih _ D
      have NQ := mountedToomGlobalNonleafBound R hp bank N w _ W.1 W.2 M
      exact mountedToomFlatOfAbstract hp bank N _
        (mountedToomWidthDispatchBound T P Q bank N _
          (fun U => False.elim (Nat.not_lt_of_ge U H)) (fun _ => NQ) MP.idle Iq)
    · have h : ¬ (2 ≤ k ∧ toomRecursiveCutoff k < N) := fun h => H h.2
      rw [dite_eq_right h]
      exact mountedToomFlatOfAbstract hp bank N _
        (mountedToomWidthDispatchBound T P Q bank N _
          (fun _ => MP) (fun U => False.elim (H U)) MP.idle Iq)

end PrimeFieldTapeLedger.ReducedAddTape
