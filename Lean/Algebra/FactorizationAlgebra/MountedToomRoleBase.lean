import FactorizationAlgebra.MountedToomRoleArithmetic
import FactorizationAlgebra.MountedSchoolbookBase

namespace PrimeFieldTapeLedger.ReducedAddTape

private abbrev GlobalBaseKeep (k : Nat) := Fin (toomStackSlots k+toomPointCount k+6) → WordHead

private def globalBaseKeep {k : Nat} (ports : Fin (toomRoleLoanCount k) → WordHead) : GlobalBaseKeep k :=
  fun i => ports (Fin.castAdd 3 i)

private def globalBaseWork {k : Nat} (ports : Fin (toomRoleLoanCount k) → WordHead) : SchoolbookWork :=
  let r (i : Fin 3) := ports (Fin.natAdd (toomStackSlots k+toomPointCount k+6) i)
  ⟨r 0,r 1,r 2⟩

private def globalBaseJoin {k : Nat} (keep : GlobalBaseKeep k) (work : SchoolbookWork) : Fin (toomRoleLoanCount k) → WordHead :=
  Fin.append (m := toomStackSlots k+toomPointCount k+6) (n := 3) keep (fun i : Fin 3 => match i.val with
    | 0 => work.acc
    | 1 => work.ruler
    | _ => work.delay)

private theorem blankGlobalJoin (k : Nat) :
    globalBaseJoin (globalBaseKeep (toomRoleBlankLoans k)) blankSchoolbookWork = toomRoleBlankLoans k := by
  funext i
  refine Fin.addCases (m := toomStackSlots k+toomPointCount k+6) (n := 3) (fun j => ?_) (fun j => ?_) i
  · rw [globalBaseJoin,Fin.append_left]
    rfl
  · rw [globalBaseJoin,Fin.append_right]
    change (match j.val with
      | 0 => (⟨[],[]⟩ : WordHead)
      | 1 => ⟨[],[]⟩
      | _ => ⟨[],[]⟩) = ⟨[],[]⟩
    split <;> rfl

structure ToomRoleBaseState (B : Type) (k : Nat) where
  live : SchoolbookProductState
  other : B
  keep : GlobalBaseKeep k
  layout : ToomRoleLayout k
  stack : ToomRoleStack k

private def toomRoleBaseWith {B : Type} {k : Nat} (s : ToomRoleBaseState B k)
    (live : SchoolbookProductState) : ToomRoleBaseState B k :=
  ⟨live,s.other,s.keep,s.layout,s.stack⟩

/-- The actual schoolbook base uses the three freshly released
parking heads as its
accumulator, ruler and shift scratch. No additional physical
base work tapes are supplied. Its unused ports remain stationary. -/
def mountedToomRoleBase (B : Type) (k : Nat) :
    ToomGlobalChild B (ToomRoleBaseState B k) k where
  enter p a stack := ⟨schoolbookMountedProduct.enter ⟨globalBaseWork p.bank.2,p.left,p.right,p.product⟩,
    p.bank.1,globalBaseKeep p.bank.2,a,stack⟩
  tick s := let r := schoolbookMountedProduct.tick s.live; (toomRoleBaseWith s r.1,r.2)
  leave s := (schoolbookMountedProduct.leave s.live).map fun p =>
    (⟨(s.other,globalBaseJoin s.keep p.bank),p.left,p.right,p.product⟩,s.layout,s.stack)

private theorem toomRoleBaseExecute {B : Type} {k : Nat} (u : Nat) (s : ToomRoleBaseState B k) :
    execute (mountedToomRoleBase B k).tick u s =
      let r := execute schoolbookMountedProduct.tick u s.live
      (toomRoleBaseWith s r.1,r.2) := by
  induction u generalizing s with
  | zero => cases s; rfl
  | succ u ih =>
    simp only [execute.eq_2]
    have H := ih (toomRoleBaseWith s (schoolbookMountedProduct.tick s.live).1)
    simp only [mountedToomRoleBase] at H ⊢
    rw [H]
    rfl

theorem mountedToomRoleBaseBound (B : Type) (k q : Nat) (bank : B) :
    ToomGlobalChildBound (mountedToomRoleBase B k) bank q (schoolbookBaseBudget q q) := by
  have M := mountedSchoolbookBaseBound q q
  constructor
  · intro s hs
    have H : (schoolbookMountedProduct.leave s.live).isSome = true := by
      simpa [mountedToomRoleBase] using hs
    have J := M.idle s.live H
    rcases s with ⟨f,b,d,p,old⟩
    change schoolbookMountedProduct.tick f = (f,[]) at J
    simp only [mountedToomRoleBase,J,toomRoleBaseWith]
  · intro x y hx hy a stack
    obtain ⟨u,hu,record,A,D,V,L⟩ := M.run x y hx hy
    let entered := schoolbookMountedProduct.enter ⟨blankSchoolbookWork,⟨[],x⟩,⟨[],y⟩,⟨[],[]⟩⟩
    let s : ToomRoleBaseState B k := ⟨entered,bank,globalBaseKeep (toomRoleBlankLoans k),a,stack⟩
    have R := toomRoleBaseExecute u s
    refine ⟨u,hu,record,?_,?_,V,by omega⟩
    · change (schoolbookMountedProduct.leave (execute (mountedToomRoleBase B k).tick u s).1.live).map
        (fun p => ((⟨((execute (mountedToomRoleBase B k).tick u s).1.other,
          globalBaseJoin (execute (mountedToomRoleBase B k).tick u s).1.keep p.bank),p.left,p.right,p.product⟩ :
          ReusableProductPorts (ToomGlobalChildBank B k)),
          (execute (mountedToomRoleBase B k).tick u s).1.layout,
          (execute (mountedToomRoleBase B k).tick u s).1.stack)) = _
      rw [R]
      simp only [toomRoleBaseWith,s,entered,A,Option.map_some,blankGlobalJoin]
    · change (execute (mountedToomRoleBase B k).tick u s).2 = []
      rw [R]
      exact D

end PrimeFieldTapeLedger.ReducedAddTape
