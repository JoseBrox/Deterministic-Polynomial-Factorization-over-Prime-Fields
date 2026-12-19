import PrimeFieldFactorization.ReducedAddRemount
namespace PrimeFieldTapeLedger.ReducedAddTape

inductive ChainTag where | first | route | second | halted

/-- Fixed physical ports. midRight is the right side of the first output
tape; its left side is first.work.outPast. The second input X has no
separate tape: the second kernel uses that very intermediate head. -/
structure Chain where
  tag : ChainTag
  clock : List Bool
  first : Mounted
  midRight : List Bool
  routing : RemountMode
  secondMode : LoadMode
  secondY : WordHead
  secondP : WordHead
  secondWork : Heads

def Chain.routeView (s : Chain) : Remount :=
  ⟨s.routing,s.first.work.left,s.first.work.here,⟨s.first.work.outPast,s.midRight⟩⟩

def Chain.routePut (s : Chain) (r : Remount) : Chain :=
  let w := {s.first.work with left := r.rulerLeft, here := r.rulerHere, outPast := r.source.past}
  let f := {s.first with work := w}
  {s with routing := r.mode, midRight := r.source.rest, first := f}

def Chain.secondView (s : Chain) : Mounted :=
  ⟨s.secondMode,⟨s.first.work.outPast,s.midRight⟩,s.secondY,s.secondP,s.secondWork⟩

def Chain.secondPut (s : Chain) (m : Mounted) : Chain :=
  let w := {s.first.work with outPast := m.x.past}
  let f := {s.first with work := w}
  {s with secondMode := m.phase, secondY := m.y, secondP := m.p, secondWork := m.work,
          midRight := m.x.rest, first := f}

/-- Read one controller tape cell in addition to the active kernel's local
ports. True executes that kernel; false charges a stationary role switch.
The roles select which fixed slots are wired to the transition table. -/
def chainTick (s : Chain) : Chain × List Bool :=
  match s.tag,s.clock with
  | .first,true::cs =>
      let a := mountedTick s.first
      ({s with clock := cs,first := a.1},a.2)
  | .route,true::cs =>
      let a := remountTick s.routeView
      ({s.routePut a.1 with clock := cs},a.2)
  | .second,true::cs =>
      let a := mountedTick s.secondView
      ({s.secondPut a.1 with clock := cs},a.2)
  | .first,false::cs => ({s with tag := .route,clock := cs},[])
  | .route,false::cs => ({s with tag := .second,clock := cs},[])
  | .second,false::cs => ({s with tag := .halted,clock := cs},[])
  | _,_ => (s,[])

theorem Chain.routeView_put (s : Chain) (r : Remount) : (s.routePut r).routeView = r := by
  cases r with
  | mk mode l h src => cases src; rfl

theorem Chain.routePut_put (s : Chain) (r v : Remount) :
    (s.routePut r).routePut v = s.routePut v := rfl

theorem Chain.secondView_put (s : Chain) (m : Mounted) : (s.secondPut m).secondView = m := by
  cases m with
  | mk phase x y p work => cases x; rfl

theorem Chain.secondPut_put (s : Chain) (u v : Mounted) :
    (s.secondPut u).secondPut v = s.secondPut v := rfl

def gate (n : Nat) (tail : List Bool) : List Bool := List.replicate n true ++ tail

theorem runFirst (n : Nat) (s : Chain) (tail : List Bool) :
    execute chainTick n {s with tag := .first,clock := gate n tail} =
      let a := execute mountedTick n s.first
      ({s with tag := .first,clock := tail,first := a.1},a.2) := by
  induction n generalizing s with
  | zero => simp [execute,gate]
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [gate,List.replicate_succ,List.cons_append,chainTick]
    exact congrArg (fun q : Chain × List Bool => (q.1,(mountedTick s.first).2 ++ q.2))
      (ih {s with first := (mountedTick s.first).1})

theorem runRoute (n : Nat) (s : Chain) (tail : List Bool) :
    execute chainTick n {s with tag := .route,clock := gate n tail} =
      let a := execute remountTick n s.routeView
      ({s.routePut a.1 with tag := .route,clock := tail},a.2) := by
  induction n generalizing s with
  | zero => cases s; rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [gate,List.replicate_succ,List.cons_append,chainTick]
    have K := ih (s.routePut (remountTick s.routeView).1)
    rw [Chain.routeView_put] at K
    simp only [Chain.routePut_put] at K
    exact congrArg (fun q : Chain × List Bool => (q.1,(remountTick s.routeView).2 ++ q.2)) K

theorem runSecond (n : Nat) (s : Chain) (tail : List Bool) :
    execute chainTick n {s with tag := .second,clock := gate n tail} =
      let a := execute mountedTick n s.secondView
      ({s.secondPut a.1 with tag := .second,clock := tail},a.2) := by
  induction n generalizing s with
  | zero => cases s; rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [gate,List.replicate_succ,List.cons_append,chainTick]
    have K := ih (s.secondPut (mountedTick s.secondView).1)
    rw [Chain.secondView_put] at K
    simp only [Chain.secondPut_put] at K
    exact congrArg (fun q : Chain × List Bool => (q.1,(mountedTick s.secondView).2 ++ q.2)) K

def program (i j k : Nat) : List Bool :=
  gate i (false :: gate j (false :: gate k [false]))

def mountChain (first second : Mounted) (i j k : Nat) : Chain :=
  ⟨.first,program i j k,first,[],.enter,second.phase,second.y,second.p,second.work⟩

theorem joinedRun (f g : Mounted) (i j k : Nat) :
    let a := execute mountedTick i f
    let r := execute remountTick j (remountFrom a.1)
    let b := execute mountedTick k {g with x := r.1.source}
    execute chainTick (i+j+k+3) (mountChain f g i j k) =
      let s := {mountChain f g i j k with first := a.1}
      ({(s.routePut r.1).secondPut b.1 with tag := .halted,clock := []},a.2++r.2++b.2) := by
  let s := mountChain f g i j k
  let a := execute mountedTick i f
  let r := execute remountTick j (remountFrom a.1)
  let b := execute mountedTick k {g with x := r.1.source}
  let s₁ := {s with first := a.1}
  let s₂ := s₁.routePut r.1
  have E₁ : execute chainTick i s =
      ({s₁ with tag := .first,clock := false :: gate j (false :: gate k [false])},a.2) :=
    runFirst i s _
  have E₂ : execute chainTick j {s₁ with tag := .route,clock := gate j (false :: gate k [false])} =
      ({s₂ with tag := .route,clock := false :: gate k [false]},r.2) :=
    runRoute j s₁ _
  have E₃ : execute chainTick k {s₂ with tag := .second,clock := gate k [false]} =
      ({s₂.secondPut b.1 with tag := .second,clock := [false]},b.2) :=
    runSecond k s₂ _
  change execute chainTick (i+j+k+3) s =
    ({s₂.secondPut b.1 with tag := .halted,clock := []},a.2++r.2++b.2)
  rw [show i+j+k+3 = i + (1+(j+(1+(k+1)))) from by omega]
  have F₁ : execute chainTick 1
      {s₁ with tag := .first,clock := false :: gate j (false :: gate k [false])} =
      ({s₁ with tag := .route,clock := gate j (false :: gate k [false])},[]) := rfl
  have F₂ : execute chainTick 1 {s₂ with tag := .route,clock := false :: gate k [false]} =
      ({s₂ with tag := .second,clock := gate k [false]},[]) := rfl
  have F₃ : execute chainTick 1 {s₂.secondPut b.1 with tag := .second,clock := [false]} =
      ({s₂.secondPut b.1 with tag := .halted,clock := []},[]) := rfl
  simp only [execute_add,E₁,F₁,E₂,F₂,E₃,F₃,List.nil_append,List.append_nil,List.append_assoc]

def machineInput (n x y z p : Nat) (pad : Bool) (pre post : List Bool) : Chain :=
  mountChain (mountedInitial n x y p (pad::pre)) (mountedInitial n 0 z p post)
    (5*n+5) (n+2) (5*n+5)

theorem machine_out (n x y z p : Nat) (pad : Bool) (pre post : List Bool)
    (hp : p < 2^n) (hx : x < p) (hy : y < p) (hz : z < p) :
    let out := execute chainTick (11*n+15) (machineInput n x y z p pad pre post)
    out.1.tag = .halted ∧ out.1.clock = [] ∧ out.2.length = 2*n ∧
      represented id (out.2.take n) = (x+y)%p ∧
      represented id (out.2.drop n) = (((x+y)%p)+z)%p ∧
      out.1.first.work.outPast = (out.2.take n).reverse ++ (pad::pre) ∧
      out.1.secondWork.mode = .halt ∧
      out.1.secondWork.outPast = (out.2.drop n).reverse ++ post := by
  have T := twoMounted_exact n x y z p hp hx hy hz pad pre post
  let f := mountedInitial n x y p (pad::pre)
  let g := mountedInitial n 0 z p post
  let a := execute mountedTick (5*n+5) f
  let r := execute remountTick (n+2) (remountFrom a.1)
  let b := execute mountedTick (5*n+5) {g with x := r.1.source}
  have T' : r.1.source.past = pad::pre ∧ r.1.source.rest = a.2 ∧
      b.1.x.past = a.2.reverse ++ (pad::pre) ∧ b.1.work.mode = .halt ∧
      b.1.work.outPast = b.2.reverse ++ post ∧ a.2.length = n ∧ b.2.length = n ∧
      represented id a.2 = (x+y)%p ∧ represented id b.2 = (((x+y)%p)+z)%p := T
  have H := joinedRun f g (5*n+5) (n+2) (5*n+5)
  have R : r.2 = [] := by
    let ds := encode n x y p
    let sc := scanColumns ds false false
    have dn : ds.length = n := encode_length n x y p
    have ln : sc.cells.length = n := (scanColumns_length ds false false).trans dn
    let bits := sc.cells.map (selected (chooseDiff sc.carry sc.borrow))
    have L : sc.cells.length = bits.length := (List.length_map _).symm
    have AR : remountFrom a.1 = routeStart sc.cells bits (pad::pre) := by
      have K := runMachine ds [] (pad::pre)
      rw [dn] at K
      have M := mountedLoadRun ds (pad::pre)
      rw [dn] at M
      have A : a.1.work = finalState sc.cells (chooseDiff sc.carry sc.borrow) [] (pad::pre) := by
        change (execute mountedTick (5*n+5) (mountedInitial n x y p (pad::pre))).1.work = _
        rw [show 5*n+5 = (2*n+2)+(3*n+3) from by omega,execute_add,mountedInitial,M]
        simp only [mountedAddRun,K]
        rfl
      unfold remountFrom
      rw [A]
      rfl
    have W := routeRun sc.cells bits pad pre L
    rw [ln] at W
    change (execute remountTick (n+2) (remountFrom a.1)).2 = []
    rw [AR,W]
  obtain ⟨_,_,keep,halt,append,l₁,l₂,v₁,v₂⟩ := T'
  change (execute chainTick (11*n+15) (machineInput n x y z p pad pre post)).1.tag = .halted ∧ _
  rw [show 11*n+15 = (5*n+5)+(n+2)+(5*n+5)+3 from by omega,machineInput]
  rw [H]
  change ChainTag.halted = .halted ∧ ([] : List Bool) = [] ∧
    (a.2++r.2++b.2).length = 2*n ∧
    represented id ((a.2++r.2++b.2).take n) = _ ∧ represented id ((a.2++r.2++b.2).drop n) = _ ∧
    b.1.x.past = ((a.2++r.2++b.2).take n).reverse ++ (pad::pre) ∧
    b.1.work.mode = .halt ∧ b.1.work.outPast = ((a.2++r.2++b.2).drop n).reverse ++ post
  rw [R,List.append_nil]
  rw [← l₁,List.take_left,List.drop_left]
  exact ⟨rfl,rfl,by rw [List.length_append,l₂]; omega,v₁,v₂,keep,halt,append⟩

theorem program_length (i j k : Nat) : (program i j k).length = i+j+k+3 := by
  simp only [program,gate,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
  omega

example :
    let r := execute chainTick 37 (machineInput 2 1 1 1 2 false [true] [false])
    r.2 = [false,false,true,false] ∧ r.1.first.work.outPast = [false,false,false,true] ∧
    r.1.secondWork.outPast = [false,true,false] := by decide

end PrimeFieldTapeLedger.ReducedAddTape
