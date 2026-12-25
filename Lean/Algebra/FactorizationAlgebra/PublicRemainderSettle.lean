import FactorizationAlgebra.PublicRemainderSecond

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderSettle

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row)
open PublicRemainderSecond (Workspace blank)

inductive WipeMode where | begin | seek | erase | done | bad

structure Wipe (α : Type) where
  mode : WipeMode
  past : List α
  rest : List α

/-- Left-boundary check, seek to the real end, then erase one occupied
cell per left move. No host reset or count is part of the controller. -/
def wipeTick {α : Type} (s : Wipe α) : Wipe α × List Bool :=
  match s.mode with
  | .begin =>
    match s.past with
    | [] => ({s with mode := .seek},[])
    | _::_ => ({s with mode := .bad},[])
  | .seek =>
    match s.rest with
    | c::rs => (⟨.seek,c::s.past,rs⟩,[])
    | [] => ({s with mode := .erase},[])
  | .erase =>
    match s.past,s.rest with
    | _::cs,[] => (⟨.erase,cs,[]⟩,[])
    | [],[] => ({s with mode := .done},[])
    | _,_ => ({s with mode := .bad},[])
  | .done | .bad => (s,[])

private theorem seek {α : Type} (xs l : List α) :
    execute wipeTick (xs.length+1) ⟨.seek,l,xs⟩=(⟨.erase,xs.reverse++l,[]⟩,[]) := by
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp [wipeTick,ih,List.reverse_cons,List.append_assoc]

private theorem erase {α : Type} (xs : List α) :
    execute wipeTick (xs.length+1) ⟨.erase,xs,[]⟩=(⟨.done,[],[]⟩,[]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp [wipeTick,ih]

def wipeCost (n : Nat) := 1+((n+1)+(n+1))

theorem wipe_from_split {α : Type} (ls rs : List α) :
    execute wipeTick ((rs.length+1)+(rs.length+ls.length+1)) ⟨.seek,ls,rs⟩=(⟨.done,[],[]⟩,[]) := by
  rw [execute_add,seek]
  simpa only [List.length_append,List.length_reverse,List.nil_append] using erase (rs.reverse++ls)

theorem wipe_exact {α : Type} (xs : List α) :
    execute wipeTick (wipeCost xs.length) ⟨.begin,[],xs⟩=(⟨.done,[],[]⟩,[]) := by
  rw [wipeCost,execute_add]
  change execute wipeTick ((xs.length+1)+(xs.length+1)) ⟨.seek,[],xs⟩ = _
  exact wipe_from_split [] xs

theorem wipe_refuses_history {α : Type} (x : α) (xs rs : List α) :
    execute wipeTick 1 ⟨.begin,x::xs,rs⟩=(⟨.bad,x::xs,rs⟩,[]) := rfl

structure Held where
  row : Row
  divisor : PackedHead
  result : PackedHead
  factor : WordHead
  target : PackedHead

inductive State where
  | prior (s : PublicRemainderSecond.State)
  | wipePacked (s : Wipe PackedCell) (h : Held) (coef : WordHead)
  | wipeWord (s : Wipe Bool) (h : Held) (cleared : PackedHead)
  | finishing (s : PublicRemainderDecision.State) (w : Workspace)
  | ready (tag : PublicRemainderDecision.Tag) (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace)
  | zero (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace)
  | malformed (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace)
  | bypass (s : PublicRemainderDecision.State) (w : Workspace)

def enter : PublicRemainderSecond.State → Option State
  | .ready r g x b w => some (.wipePacked ⟨.begin,w.divisor.past,w.divisor.rest⟩
      ⟨r,g,x,b,w.target⟩ w.coefficient)
  | .other s w => some (.bypass s w)
  | _ => none

def admit (r : Row) (g x : PackedHead) (b : WordHead) : PublicRemainderDecision.State :=
  PublicRemainderDecision.admit (false,r,g,x,b)

def afterPacked (s : Wipe PackedCell) (h : Held) (c : WordHead) : State :=
  .wipeWord ⟨.begin,c.past,c.rest⟩ h ⟨s.past,s.rest⟩

def afterWord (s : Wipe Bool) (h : Held) (g : PackedHead) : State :=
  .finishing (admit h.row h.divisor h.result h.factor) ⟨h.target,g,⟨s.past,s.rest⟩⟩

def exit (w : Workspace) : PublicRemainderDecision.State → Option State
  | .ready t r g x b => some (.ready t r g x b w)
  | .zero r g x b => some (.zero r g x b w)
  | .malformed r g x b => some (.malformed r g x b w)
  | _ => none

def tick : State → State × List Bool
  | .prior s =>
    match enter s with
    | some z => (z,[])
    | none => let e := PublicRemainderSecond.tick s; (.prior e.1,e.2)
  | .wipePacked s h c =>
    match s.mode with
    | .done => (afterPacked s h c,[])
    | _ => let e := wipeTick s; (.wipePacked e.1 h c,e.2)
  | .wipeWord s h g =>
    match s.mode with
    | .done => (afterWord s h g,[])
    | _ => let e := wipeTick s; (.wipeWord e.1 h g,e.2)
  | .finishing s w =>
    match exit w s with
    | some z => (z,[])
    | none => let e := PublicRemainderDecision.tick s; (.finishing e.1 w,e.2)
  | z@(.ready ..) | z@(.zero ..) | z@(.malformed ..) | z@(.bypass ..) => (z,[])

def fromRaw (p : Nat) (bs : List Bool) : State := .prior (PublicRemainderSecond.fromRaw p bs)

private theorem single {S : Type} {step : S→S×List Bool} {s t : S}
    (h : step s=(t,[])) : execute step 1 s=(t,[]) := by simp [execute,h]
private theorem reaches {S T V : Type} (src : S → S × List Bool) (dst : T → T × List Bool)
    (test : S → Option V) (before : S → T) (after : V → T)
    (go : ∀ s, test s=none → dst (before s)=(before (src s).1,(src s).2))
    (stop : ∀ s v, test s=some v → dst (before s)=(after v,[]))
    (idle : ∀ s v, test s=some v → src s=(s,[]))
    (s z : S) (v : V) (out : List Bool) (n : Nat)
    (H : ChargedSegment src s z out n) (Q : test z=some v) :
    ChargedSegment dst (before s) (after v) out (n+1) := by
  obtain ⟨j,hj,H⟩ := H
  have E : ∃ k≤j+1, execute dst k (before s)=(after v,out) := by
    induction j generalizing s out with
    | zero =>
      simp only [execute.eq_1,Prod.mk.injEq] at H
      rcases H with ⟨rfl,rfl⟩
      exact ⟨1,by omega,single (stop _ v Q)⟩
    | succ j ih =>
      cases K : test s with
      | none =>
        have Wfst := congrArg Prod.fst H
        change (execute src j (src s).1).1=z at Wfst
        have W : execute src j (src s).1=(z,(execute src j (src s).1).2) := Prod.ext Wfst rfl
        obtain ⟨k,hk,D⟩ := ih (src s).1 _ (by omega) W
        refine ⟨k+1,by omega,?_⟩
        have Y := congrArg Prod.snd H
        simp only [execute.eq_2,go s K,D]
        exact congrArg (fun o => (after v,o)) Y
      | some w =>
        have W : ∀ k, execute src k s=(s,[]) := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih => simp only [execute.eq_2,idle s w K,ih,List.nil_append]
        rw [W] at H
        have eq := Prod.mk.inj H
        rcases eq with ⟨rfl,rfl⟩
        rw [Q] at K
        cases K
        exact ⟨1,by omega,single (stop s v Q)⟩
  obtain ⟨k,hk,E⟩ := E
  exact ⟨k,by omega,E⟩

private theorem throughPrior (s z : PublicRemainderSecond.State) (v : State)
    (out : List Bool) (n : Nat) (H : ChargedSegment PublicRemainderSecond.tick s z out n)
    (D : enter z=some v) : ChargedSegment tick (.prior s) v out (n+1) := by
  apply reaches PublicRemainderSecond.tick tick enter State.prior id _ _ _ _ _ _ _ _ H D
  · intro s h
    simp [tick,h]
  · intro s v h
    simp [tick,h]
  · intro s v h
    cases s <;> simp only [enter,reduceCtorEq] at h
    all_goals rfl

private def wiped {α : Type} (s : Wipe α) : Option (Wipe α) :=
  match s.mode with | .done => some s | _ => none

private theorem throughPacked (xs : List PackedCell) (h : Held) (c : WordHead) :
    ChargedSegment tick (.wipePacked ⟨.begin,[],xs⟩ h c)
      (afterPacked ⟨.done,[],[]⟩ h c) [] (wipeCost xs.length+1) := by
  apply reaches wipeTick tick wiped (fun s => .wipePacked s h c) (fun z => afterPacked z h c)
    _ _ _ _ _ _ _ _ ⟨_,Nat.le_refl _,wipe_exact xs⟩ rfl
  · intro s e
    cases W : s.mode <;> simp_all [wiped,tick]
  · intro s z e
    cases W : s.mode <;> simp_all [wiped,tick]
  · intro s z e
    cases W : s.mode <;> simp_all [wiped,wipeTick]

private theorem throughWord (xs : List Bool) (h : Held) (g : PackedHead) :
    ChargedSegment tick (.wipeWord ⟨.begin,[],xs⟩ h g)
      (afterWord ⟨.done,[],[]⟩ h g) [] (wipeCost xs.length+1) := by
  apply reaches wipeTick tick wiped (fun s => .wipeWord s h g) (fun z => afterWord z h g)
    _ _ _ _ _ _ _ _ ⟨_,Nat.le_refl _,wipe_exact xs⟩ rfl
  · intro s e
    cases W : s.mode <;> simp_all [wiped,tick]
  · intro s z e
    cases W : s.mode <;> simp_all [wiped,tick]
  · intro s z e
    cases W : s.mode <;> simp_all [wiped,wipeTick]

theorem throughDecision (s z : PublicRemainderDecision.State) (w : Workspace) (v : State)
    (out : List Bool) (n : Nat) (H : ChargedSegment PublicRemainderDecision.tick s z out n)
    (D : exit w z=some v) : ChargedSegment tick (.finishing s w) v out (n+1) := by
  apply reaches PublicRemainderDecision.tick tick (exit w) (fun s => .finishing s w) id
    _ _ _ _ _ _ _ _ H D
  · intro s h
    simp [tick,h]
  · intro s v h
    simp [tick,h]
  · intro s v h
    cases s <;> simp only [exit,reduceCtorEq] at h
    all_goals rfl

def cleanupCost (g c : Nat) := 1+(wipeCost g+1)+(wipeCost c+1)

/-- The scaled divisor and captured leading word are physically erased;
the result lane, original divisor, row and scalar are not moved during
cleanup. The successor is the original real range/trim controller,
starting at its authenticated front admission rather than a remount. -/
theorem cleanup_actual (s : PublicRemainderSecond.State) (r : Row) (g x : PackedHead)
    (b : WordHead) (gs : List PackedCell) (cs ev : List Bool) (t : Nat)
    (H : ChargedSegment PublicRemainderSecond.tick s
      (.ready r g x b ⟨⟨[],[]⟩,⟨[],gs⟩,⟨[],cs⟩⟩) ev t) :
    ChargedSegment tick (.prior s) (.finishing (admit r g x b) blank) ev
      (t+cleanupCost gs.length cs.length) := by
  let h : Held := ⟨r,g,x,b,⟨[],[]⟩⟩
  have A := throughPrior s _ (.wipePacked ⟨.begin,[],gs⟩ h ⟨[],cs⟩) ev t H rfl
  have B := throughPacked gs h ⟨[],cs⟩
  have C := throughWord cs h ⟨[],[]⟩
  simpa only [afterPacked,afterWord,h,blank,cleanupCost,Nat.add_assoc,List.append_nil] using (A.join B).join C

theorem bypass_actual (s : PublicRemainderSecond.State) (z : PublicRemainderDecision.State)
    (w : Workspace) (ev : List Bool) (t : Nat)
    (H : ChargedSegment PublicRemainderSecond.tick s (.other z w) ev t) :
    ChargedSegment tick (.prior s) (.bypass z w) ev (t+1) :=
  throughPrior s _ _ ev t H rfl

/-- Cancel the predecessor's inlet tick in its proof, and charge the
real new outlet tick instead. Runtime goes straight to its public
admission, with no manufactured predecessor return or re-encoding. -/
theorem throughAdmission (r : Row) (g x : PackedHead) (b : WordHead)
    (w : Workspace) (z : PublicRemainderDecision.State) (v : State) (n : Nat)
    (H : ChargedSegment PublicRemainderDecision.tick
      (.prior (.ready r g x b)) z [] n)
    (D : exit w z=some v) :
    ChargedSegment tick (.finishing (admit r g x b) w) v [] n := by
  obtain ⟨i,hi,H⟩ := H
  cases i with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at H
    rcases H with ⟨rfl,_⟩
    simp [exit] at D
  | succ i =>
    have S : PublicRemainderDecision.tick (.prior (.ready r g x b))=(admit r g x b,[]) := rfl
    simp only [execute.eq_2,S,List.nil_append] at H
    obtain ⟨j,hj,Hj⟩ := throughDecision _ _ w v [] i ⟨i,Nat.le_refl _,H⟩ D
    exact ⟨j,hj.trans hi,Hj⟩

section Field

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicRemainderDecision.mountedWidth p

/-- After an actual second-cancel receipt, both auxiliary lanes are
reclaimed and the original canonicalizer runs on the same updated
remainder and unchanged divisor. It physically distinguishes true
zero, strictly smaller, and continue; divisors are authenticated
canonical rows, not a supplied decision. -/
theorem classify_actual (s : PublicRemainderSecond.State) (r : Row) (b : WordHead)
    (cs gs : List (ZMod p)) (ne : cs≠[]) (G : CanonicalDense gs)
    (temp : List PackedCell) (coef ev : List Bool) (t : Nat)
    (q : r.frame.modulus=⟨[],canonicalBits (mountedWidth p) p⟩)
    (H : ChargedSegment PublicRemainderSecond.tick s
      (.ready r ⟨[],paddedCoefficients gs⟩ ⟨[],paddedCoefficients cs⟩ b
        ⟨⟨[],[]⟩,⟨[],temp⟩,⟨[],coef⟩⟩) ev t) :
    let clean := t+cleanupCost temp.length coef.length
    let g : PackedHead := ⟨[],paddedCoefficients gs⟩
    (ofDense cs=0 ∧ ChargedSegment tick (.prior s) (.zero r g ⟨[],[]⟩ b blank) ev
      (clean+PublicRemainderDecision.zeroCostTotal p cs.length)) ∨
    (ofDense cs≠0 ∧ ∃ (pre : List (ZMod p)) (a : ZMod p) (k : Nat),
      let tag := if (ofDense cs).natDegree < (ofDense gs).natDegree
        then PublicRemainderDecision.Tag.smaller else .again
      let x := paddedCoefficients (pre++[a])
      a≠0 ∧ cs=(pre++[a])++List.replicate k 0 ∧
      ChargedSegment tick (.prior s) (.ready tag r g ⟨[],x⟩ b blank) ev
        (clean+PublicRemainderDecision.finishCost p cs.length (paddedCoefficients pre).length k
          x.length (paddedCoefficients gs).length) ∧
      readPadded x=some (pre.length,ofDense cs)) := by
  let g : PackedHead := ⟨[],paddedCoefficients gs⟩
  let x : PackedHead := ⟨[],paddedCoefficients cs⟩
  let inlet : PublicRemainderCancel.Call := .ready r g x b
  have C := cleanup_actual s r g x b temp coef ev t H
  have trivialRun : ChargedSegment PublicRemainderCancel.callTick inlet inlet [] 0 := ⟨0,Nat.le_refl _,rfl⟩
  have S := PublicRemainderDecision.finish_classification inlet r b cs gs ne G [] 0 q trivialRun
  rcases S with ⟨Z,A⟩ | ⟨Z,pre,a,k,ha,rows,A,read⟩
  · have F := throughAdmission r g x b blank _ (.zero r g ⟨[],[]⟩ b blank) _ A rfl
    exact Or.inl ⟨Z,by simpa only [List.append_nil,Nat.zero_add] using C.join F⟩
  · let t' := if (ofDense cs).natDegree < (ofDense gs).natDegree
        then PublicRemainderDecision.Tag.smaller else .again
    let z : PackedHead := ⟨[],paddedCoefficients (pre++[a])⟩
    have F := throughAdmission r g x b blank _ (.ready t' r g z b blank) _ A rfl
    exact Or.inr ⟨Z,pre,a,k,ha,rows,by simpa only [List.append_nil,Nat.zero_add] using C.join F,read⟩

/-- Exact strict-smaller output on a nonzero cancellation result
below the unchanged divisor degree. No decision or new coefficient
word is an input to the controller. -/
theorem smaller_actual (s : PublicRemainderSecond.State) (r : Row) (b : WordHead)
    (cs gs : List (ZMod p)) (ne : cs≠[]) (G : CanonicalDense gs)
    (temp : List PackedCell) (coef ev : List Bool) (t : Nat)
    (q : r.frame.modulus=⟨[],canonicalBits (mountedWidth p) p⟩)
    (nz : ofDense cs≠0) (smaller : (ofDense cs).natDegree < (ofDense gs).natDegree)
    (H : ChargedSegment PublicRemainderSecond.tick s
      (.ready r ⟨[],paddedCoefficients gs⟩ ⟨[],paddedCoefficients cs⟩ b
        ⟨⟨[],[]⟩,⟨[],temp⟩,⟨[],coef⟩⟩) ev t) :
    ∃ (pre : List (ZMod p)) (a : ZMod p) (k : Nat),
      let x := paddedCoefficients (pre++[a])
      ChargedSegment tick (.prior s) (.ready .smaller r ⟨[],paddedCoefficients gs⟩ ⟨[],x⟩ b blank) ev
        (t+cleanupCost temp.length coef.length+
          PublicRemainderDecision.finishCost p cs.length (paddedCoefficients pre).length k
            x.length (paddedCoefficients gs).length) ∧
      readPadded x=some (pre.length,ofDense cs) := by
  rcases classify_actual s r b cs gs ne G temp coef ev t q H with ⟨Z,_⟩ | ⟨_,pre,a,k,_,_,W,E⟩
  · exact (nz Z).elim
  · exact ⟨pre,a,k,by simpa only [ite_eq_left smaller] using W,E⟩

end Field

end PrimeFieldTapeLedger.ReducedAddTape.PublicRemainderSettle
