import FactorizationAlgebra.PublicRemainderFinite

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicEuclidRotation

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed)
open PublicHigherLeadingCapture (Work captureTick)
open PublicRemainderCancel (takeCapture releaseCapture CaptureHold)
open PublicRemainderSecond (Workspace blank)
open PublicRemainderSettle (Wipe wipeTick wipeCost)
open ConductorLiveAccumulation (Layout)

inductive Shape where | positive | singleton | bad

inductive ShapeMode where | first (seen : Bool) | ahead | back (shape : Shape) | done (shape : Shape)

structure Scan where
  mode : ShapeMode
  lane : PackedHead

def tailShape : List PackedCell → Shape
  | .data _::_ => .positive
  | [] => .singleton
  | _ => .bad

/-- Look only past the first terminator, then rewind the very same
new divisor lane. A singleton is a genuine boundary, not a
successful positive-degree rotation or a presumed inverse. -/
def shapeTick (s : Scan) : Scan × List Bool :=
  match s.mode with
  | .first seen =>
    match s.lane.rest with
    | .data b::rs => (⟨.first true,⟨.data b::s.lane.past,rs⟩⟩,[])
    | .sep::rs =>
      if seen then (⟨.ahead,⟨.sep::s.lane.past,rs⟩⟩,[])
      else ({s with mode := .back .bad},[])
    | [] => ({s with mode := .back .bad},[])
  | .ahead => ({s with mode := .back (tailShape s.lane.rest)},[])
  | .back t =>
    match s.lane.past with
    | [] => ({s with mode := .done t},[])
    | a::as => (⟨.back t,⟨as,a::s.lane.rest⟩⟩,[])
  | .done _ => (s,[])

private theorem first (xs : List Bool) (past rs : List PackedCell) (seen : Bool)
    (H : seen=true ∨ xs≠[]) :
    execute shapeTick (xs.length+1) ⟨.first seen,⟨past,packet xs++rs⟩⟩ =
      (⟨.ahead,⟨(packet xs).reverse++past,rs⟩⟩,[]) := by
  induction xs generalizing past seen with
  | nil =>
    have E : seen=true := H.resolve_right (by simp)
    subst seen
    rfl
  | cons x xs ih =>
    rw [List.length_cons,execute.eq_2]
    have I := ih (.data x::past) true (Or.inl rfl)
    change (let e := execute shapeTick (xs.length+1) ⟨.first true,⟨.data x::past,packet xs++rs⟩⟩; (e.1,[]++e.2)) =
      (⟨.ahead,⟨(PackedCell.data x::packet xs).reverse++past,rs⟩⟩,[])
    rw [I]
    simp [List.reverse_cons,List.append_assoc]

private theorem back (xs rs : List PackedCell) (tag : Shape) :
    execute shapeTick (xs.length+1) ⟨.back tag,⟨xs,rs⟩⟩=
      (⟨.done tag,⟨[],xs.reverse++rs⟩⟩,[]) := by
  induction xs generalizing rs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons,execute.eq_2]
    simp [shapeTick,ih,List.reverse_cons,List.append_assoc]

def shapeCost (n : Nat) := (n+1)+1+((n+1)+1)

theorem shape_exact (bs : List Bool) (tail : List PackedCell) (hne : bs≠[]) :
    execute shapeTick (shapeCost bs.length) ⟨.first false,⟨[],packet bs++tail⟩⟩ =
      (⟨.done (tailShape tail),⟨[],packet bs++tail⟩⟩,[]) := by
  have E := first bs [] tail false (Or.inr hne)
  have A : execute shapeTick 1 ⟨.ahead,⟨(packet bs).reverse,tail⟩⟩ =
      (⟨.back (tailShape tail),⟨(packet bs).reverse,tail⟩⟩,[]) := rfl
  have B := back (packet bs).reverse tail (tailShape tail)
  have L : (packet bs).length=bs.length+1 := by simp [packet]
  simp only [List.append_nil] at E
  simp only [List.length_reverse,List.reverse_reverse,L] at B
  rw [shapeCost,execute_add,execute_add,E]
  simp only [A,B,List.nil_append]

structure GuardHold where
  row : Row
  oldDiv : PackedHead
  b : WordHead
  w : Workspace

structure WipeHold where
  row : Row
  oldDiv : PackedHead
  newDiv : PackedHead
  w : Workspace

structure OtherLanes where
  oldDiv : PackedHead
  divisor : PackedHead
  coefficient : WordHead

inductive State where
  | prior (s : PublicRemainderCycle.State)
  | guarding (s : Scan) (h : GuardHold)
  | wiping (s : Wipe Bool) (h : WipeHold)
  | capturing (s : Work) (h : CaptureHold) (lanes : OtherLanes)
  | inlet (s : PublicRemainderCycle.State)
  | started (s : PublicRemainderCycle.State)
  | singleton (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace)
  | invalid (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace)
  | bypass (s : PublicRemainderSettle.State)

def enter : PublicRemainderCycle.State → Option State
  | .done (.ready .smaller r g x b w) => some (.guarding ⟨.first false,x⟩ ⟨r,g,b,w⟩)
  | .done z => some (.bypass z)
  | _ => none

def afterShape (s : Scan) (h : GuardHold) (t : Shape) : State :=
  match t with
  | .positive => .wiping ⟨.begin,h.b.past,h.b.rest⟩ ⟨h.row,h.oldDiv,s.lane,h.w⟩
  | .singleton => .singleton h.row h.oldDiv s.lane h.b h.w
  | .bad => .invalid h.row h.oldDiv s.lane h.b h.w

def afterWipe (s : Wipe Bool) (h : WipeHold) : State :=
  let a := takeCapture h.row h.newDiv h.w.target ⟨s.past,s.rest⟩
  .capturing a.1 a.2 ⟨h.oldDiv,h.w.divisor,h.w.coefficient⟩

def afterCapture (s : Work) (h : CaptureHold) (lanes : OtherLanes) : State :=
  let (r,held) := releaseCapture s h
  let old : Row := ⟨r.frame,held.oldMaster,held.oldInput,r.input,r.fixed⟩
  .inlet (.upstream (.ready .again old held.divisor lanes.oldDiv r.master
    ⟨r.output,lanes.divisor,lanes.coefficient⟩))

/-- The guarded positive-degree branch reclaims the old scalar on its
own word tape. The new scalar is copied from the real new divisor
into that same now-blank word tape. The old divisor, now the new
dividend, never moves; roles are transferred without copying it. -/
def tick : State → State × List Bool
  | .prior s =>
    match enter s with
    | some z => (z,[])
    | none => let e := PublicRemainderCycle.tick s; (.prior e.1,e.2)
  | .guarding s h =>
    match s.mode with
    | .done t => (afterShape s h t,[])
    | _ => let e := shapeTick s; (.guarding e.1 h,e.2)
  | .wiping s h =>
    match s.mode with
    | .done => (afterWipe s h,[])
    | _ => let e := wipeTick s; (.wiping e.1 h,e.2)
  | .capturing s h lanes =>
    match s.mode with
    | .ready => (afterCapture s h lanes,[])
    | _ => let e := captureTick s; (.capturing e.1 h lanes,e.2)
  | .inlet s =>
    let e := PublicRemainderCycle.tick s
    (.started e.1,e.2)
  | z@(.started ..) | z@(.singleton ..) | z@(.invalid ..) | z@(.bypass ..) => (z,[])

def fromRaw (p : Nat) (bs : List Bool) : State := .prior (PublicRemainderCycle.fromRaw p bs)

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

private theorem throughPrior (s z : PublicRemainderCycle.State) (v : State)
    (out : List Bool) (n : Nat) (H : ChargedSegment PublicRemainderCycle.tick s z out n)
    (D : enter z=some v) : ChargedSegment tick (.prior s) v out (n+1) := by
  apply reaches PublicRemainderCycle.tick tick enter State.prior id _ _ _ _ _ _ _ _ H D
  · intro s h
    simp [tick,h]
  · intro s v h
    simp [tick,h]
  · intro s v h
    cases s <;> simp only [enter,reduceCtorEq] at h
    rfl

private def scanned (s : Scan) : Option (Shape × Scan) :=
  match s.mode with | .done t => some (t,s) | _ => none

private theorem throughShape (s z : Scan) (h : GuardHold) (n : Nat) (t : Shape)
    (H : execute shapeTick n s=(z,[])) (D : z.mode=.done t) :
    ChargedSegment tick (.guarding s h) (afterShape z h t) [] (n+1) := by
  apply reaches shapeTick tick scanned (fun s => .guarding s h) (fun z => afterShape z.2 h z.1)
    _ _ _ s z (t,z) [] n ⟨n,Nat.le_refl _,H⟩ (by simp [scanned,D])
  · intro s h'
    cases m : s.mode <;> simp_all [scanned,tick]
  · intro s z h'
    cases m : s.mode <;> simp only [scanned,m,reduceCtorEq] at h'
    case done tag =>
      cases h'
      simp only [tick,m]
  · intro s z h'
    cases m : s.mode <;> simp_all [scanned,shapeTick]

private def wiped (s : Wipe Bool) : Option (Wipe Bool) :=
  match s.mode with | .done => some s | _ => none

private theorem throughWipe (xs : List Bool) (h : WipeHold) :
    ChargedSegment tick (.wiping ⟨.begin,[],xs⟩ h)
      (afterWipe ⟨.done,[],[]⟩ h) [] (wipeCost xs.length+1) := by
  apply reaches wipeTick tick wiped (fun s => .wiping s h) (fun z => afterWipe z h)
    _ _ _ _ _ _ _ _ ⟨_,Nat.le_refl _,PublicRemainderSettle.wipe_exact xs⟩ rfl
  · intro s h'
    cases m : s.mode <;> simp_all [wiped,tick]
  · intro s z h'
    cases m : s.mode <;> simp_all [wiped,tick]
  · intro s z h'
    cases m : s.mode <;> simp_all [wiped,wipeTick]

private def captured (s : Work) : Option Work :=
  match s.mode with | .ready => some s | _ => none

private theorem throughCapture (s z : Work) (h : CaptureHold) (a : OtherLanes) (n : Nat)
    (H : execute captureTick n s=(z,[])) (D : z.mode=.ready) :
    ChargedSegment tick (.capturing s h a) (afterCapture z h a) [] (n+1) := by
  apply reaches captureTick tick captured (fun s => .capturing s h a) (fun z => afterCapture z h a)
    _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,H⟩ (by simp [captured,D])
  · intro s h'
    cases m : s.mode <;> simp_all [captured,tick]
  · intro s z h'
    cases m : s.mode <;> simp_all [captured,tick]
  · intro s z h'
    cases m : s.mode <;> simp_all [captured,captureTick]

theorem zero_bypass (s : PublicRemainderCycle.State) (r : Row) (g x : PackedHead)
    (b : WordHead) (w : Workspace) (ev : List Bool) (n : Nat)
    (H : ChargedSegment PublicRemainderCycle.tick s (.done (.zero r g x b w)) ev n) :
    ChargedSegment tick (.prior s) (.bypass (.zero r g x b w)) ev (n+1) :=
  throughPrior s _ _ ev n H rfl

theorem guard_actual (s : PublicRemainderCycle.State) (r : Row) (g : PackedHead)
    (b : WordHead) (w : Workspace) (bs : List Bool) (tail : List PackedCell)
    (hne : bs≠[]) (ev : List Bool) (n : Nat)
    (H : ChargedSegment PublicRemainderCycle.tick s (.done (.ready .smaller r g ⟨[],packet bs++tail⟩ b w)) ev n) :
    let x : PackedHead := ⟨[],packet bs++tail⟩
    ChargedSegment tick (.prior s) (afterShape ⟨.done (tailShape tail),x⟩ ⟨r,g,b,w⟩ (tailShape tail)) ev
      (n+1+(shapeCost bs.length+1)) := by
  let x : PackedHead := ⟨[],packet bs++tail⟩
  let h : GuardHold := ⟨r,g,b,w⟩
  have B := throughPrior s _ (.guarding ⟨.first false,x⟩ h) ev n H rfl
  have C := throughShape ⟨.first false,x⟩ ⟨.done (tailShape tail),x⟩ h _ _ (shape_exact bs tail hne) rfl
  simpa only [List.append_nil] using B.join C

private theorem captured_inlet (r : Row) (oldDiv : PackedHead) (w : Workspace)
    (earlier : List PackedCell) (bs : List Bool) (ne : bs≠[]) :
    let newDiv : PackedHead := ⟨[],(earlier++[.sep])++packet bs⟩
    let a := takeCapture r newDiv w.target ⟨[],[]⟩
    ChargedSegment tick (.capturing a.1 a.2 ⟨oldDiv,w.divisor,w.coefficient⟩)
      (.inlet (.upstream (.ready .again r newDiv oldDiv ⟨[],bs⟩ w))) []
      (PublicHigherLeadingCapture.cost (earlier.length+1) bs.length+1) := by
  let newDiv : PackedHead := ⟨[],(earlier++[.sep])++packet bs⟩
  let a := takeCapture r newDiv w.target ⟨[],[]⟩
  let z := {a.1 with mode := PublicHigherLeadingCapture.Mode.ready,leading := ⟨[],bs⟩}
  have E := PublicHigherLeadingCapture.capture_exact a.1 earlier bs ne
  have K : execute captureTick (PublicHigherLeadingCapture.cost (earlier.length+1) bs.length) a.1=(z,[]) := by
    simpa only [List.length_append,List.length_cons,List.length_nil,a,z,takeCapture,newDiv] using E
  have T := throughCapture a.1 z a.2 ⟨oldDiv,w.divisor,w.coefficient⟩ _ K rfl
  have R : afterCapture z a.2 ⟨oldDiv,w.divisor,w.coefficient⟩ =
      .inlet (.upstream (.ready .again r newDiv oldDiv ⟨[],bs⟩ w)) := by
    simp [afterCapture,releaseCapture,a,z,takeCapture]
    cases r with
    | mk f _ _ _ _ =>
      cases f with
      | mk roles tapes _ _ _ _ =>
        cases roles <;> cases tapes <;> cases w <;> rfl
  rwa [R] at T

/-- This extra charged transition is exactly the existing finite-cycle
launch, on the just-rotated authentic front. -/
theorem launch_cycle (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace) :
    ChargedSegment tick (.inlet (.upstream (.ready .again r g x b w)))
      (.started (.running (PublicRemainderCycle.body r g x b w))) [] 1 :=
  ⟨1,Nat.le_refl _,rfl⟩

section Field

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicRemainderSecond.mountedWidth p

private theorem pad_cons (a : ZMod p) (xs : List (ZMod p)) :
    paddedCoefficients (a::xs)=packet (canonicalBits (mountedWidth p) a.val)++paddedCoefficients xs := by
  change packet (rawWord a++[false])++paddedCoefficients xs=_
  rw [PublicNonmonicPowerIngress.padded_word]
  rfl

private theorem pad_snoc (xs : List (ZMod p)) (a : ZMod p) :
    paddedCoefficients (xs++[a])=paddedCoefficients xs++packet (canonicalBits (mountedWidth p) a.val) := by
  induction xs with
  | nil =>
    change paddedCoefficients [a]=packet (canonicalBits (mountedWidth p) a.val)
    rw [pad_cons]
    simp [paddedCoefficients,framedWords]
  | cons x xs ih =>
    simp only [List.cons_append,pad_cons,ih,List.append_assoc]

omit [Fact (Nat.Prime p)] in
private theorem bits_ne (a : ZMod p) : canonicalBits (mountedWidth p) a.val≠[] := by
  intro E
  have H := canonicalBits_length (mountedWidth p) a.val
  rw [E,List.length_nil] at H
  unfold mountedWidth PublicRemainderSecond.mountedWidth PublicNonmonicPowerIngress.mountedWidth at H
  omega

private theorem tail_positive (xs : List (ZMod p)) (ne : xs≠[]) :
    tailShape (paddedCoefficients xs)=.positive := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    rw [pad_cons]
    have K := bits_ne a
    cases E : canonicalBits (mountedWidth p) a.val with
    | nil => exact (K E).elim
    | cons b bs => rfl

private theorem first_packet (pre : List (ZMod p)) (c : ZMod p) (hpre : pre≠[]) :
    ∃ (a : ZMod p) (tail : List PackedCell),
      paddedCoefficients (pre++[c])=packet (canonicalBits (mountedWidth p) a.val)++tail ∧
      tailShape tail=.positive := by
  cases pre with
  | nil => contradiction
  | cons a pre =>
    refine ⟨a,paddedCoefficients (pre++[c]),pad_cons a (pre++[c]),?_⟩
    exact tail_positive _ (by simp)

private theorem endingSep (pre : List (ZMod p)) (h : pre≠[]) :
    ∃ earlier, paddedCoefficients pre=earlier++[.sep] := by
  induction pre using List.reverseRecOn with
  | nil => contradiction
  | append_singleton pre a ih =>
    refine ⟨paddedCoefficients pre++(canonicalBits (mountedWidth p) a.val).map PackedCell.data,?_⟩
    rw [pad_snoc,packet,List.append_assoc]

def rotateCost (w lastPrefix : Nat) :=
  1+(shapeCost w+1)+(wipeCost w+1)+(PublicHigherLeadingCapture.cost lastPrefix w+1)

/-- On the authentic positive-degree smaller packet, charge the shape
probe, the erase of the old factor word, and the capture of the new
divisor factor. Both physical polynomial lanes are preserved and
their roles alone are exchanged. The parked Row and blank scratch
remain exact. This is the precise inlet of the existing cycle. -/
theorem rotate_inlet (s : PublicRemainderCycle.State) (r : Row) (old : PackedHead)
    (pre : List (ZMod p)) (b c : ZMod p) (hpre : pre≠[]) (ev : List Bool) (t : Nat)
    (H : ChargedSegment PublicRemainderCycle.tick s
      (.done (.ready .smaller r old ⟨[],paddedCoefficients (pre++[c])⟩
        ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank)) ev t) :
    ChargedSegment tick (.prior s)
      (.inlet (.upstream (.ready .again r ⟨[],paddedCoefficients (pre++[c])⟩ old
         ⟨[],canonicalBits (mountedWidth p) c.val⟩ blank))) ev
      (t+rotateCost (mountedWidth p) (paddedCoefficients pre).length) := by
  let w := mountedWidth p
  let g : PackedHead := ⟨[],paddedCoefficients (pre++[c])⟩
  let oldB : WordHead := ⟨[],canonicalBits w b.val⟩
  let newB : WordHead := ⟨[],canonicalBits w c.val⟩
  let h : WipeHold := ⟨r,old,g,blank⟩
  obtain ⟨first,tail,E,T⟩ := first_packet pre c hpre
  have H' := H
  rw [E] at H'
  have A := guard_actual s r old oldB blank (canonicalBits w first.val) tail (bits_ne first) ev t H'
  have G : (⟨[],packet (canonicalBits w first.val)++tail⟩ : PackedHead)=g := by
    change (⟨[],packet (canonicalBits w first.val)++tail⟩ : PackedHead)=⟨[],paddedCoefficients (pre++[c])⟩
    rw [E]
  rw [canonicalBits_length] at A
  dsimp only at A
  rw [G,T] at A
  change ChargedSegment tick (.prior s) (.wiping ⟨.begin,[],canonicalBits w b.val⟩ h) ev _ at A
  have B := throughWipe (canonicalBits w b.val) h
  rw [canonicalBits_length] at B
  obtain ⟨earlier,U⟩ := endingSep pre hpre
  have X : g = ⟨[],(earlier++[.sep])++packet (canonicalBits w c.val)⟩ := by
    change (⟨[],paddedCoefficients (pre++[c])⟩ : PackedHead)=_
    rw [pad_snoc,U]
  have C := captured_inlet r old blank earlier (canonicalBits w c.val) (bits_ne c)
  dsimp only at C
  have V : earlier.length+1=(paddedCoefficients pre).length := by rw [U,List.length_append]; rfl
  rw [← X,canonicalBits_length,V] at C
  change ChargedSegment tick (afterWipe ⟨.done,[],[]⟩ h)
    (.inlet (.upstream (.ready .again r g old newB blank))) [] _ at C
  simpa only [rotateCost,Nat.add_assoc,List.append_nil] using (A.join B).join C

/-- A real singleton previous smaller result is detected and returned
intact, before erasing the old leading word. We do not run the
positive-degree rotation or claim a gcd/normalization operation. -/
theorem singleton_intact (s : PublicRemainderCycle.State) (r : Row) (g : PackedHead)
    (a : ZMod p) (b : WordHead) (w : Workspace) (ev : List Bool) (t : Nat)
    (H : ChargedSegment PublicRemainderCycle.tick s
      (.done (.ready .smaller r g ⟨[],paddedCoefficients [a]⟩ b w)) ev t) :
    ChargedSegment tick (.prior s) (.singleton r g ⟨[],paddedCoefficients [a]⟩ b w) ev
      (t+1+(shapeCost (mountedWidth p)+1)) := by
  have E : paddedCoefficients [a]=packet (canonicalBits (mountedWidth p) a.val)++[] := by
    rw [pad_cons]
    rfl
  have H' := H
  rw [E] at H'
  have A := guard_actual s r g b w (canonicalBits (mountedWidth p) a.val) [] (bits_ne a) ev t H'
  rw [canonicalBits_length] at A
  simpa only [afterShape,tailShape,← E] using A

theorem rotate_launch (s : PublicRemainderCycle.State) (r : Row) (old : PackedHead)
    (pre : List (ZMod p)) (b c : ZMod p) (hpre : pre≠[]) (ev : List Bool) (t : Nat)
    (H : ChargedSegment PublicRemainderCycle.tick s
      (.done (.ready .smaller r old ⟨[],paddedCoefficients (pre++[c])⟩
        ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank)) ev t) :
    ChargedSegment tick (.prior s)
      (.started (.running (PublicRemainderCycle.body r ⟨[],paddedCoefficients (pre++[c])⟩ old
         ⟨[],canonicalBits (mountedWidth p) c.val⟩ blank))) ev
      (t+rotateCost (mountedWidth p) (paddedCoefficients pre).length+1) := by
  simpa only [List.append_nil] using
    (rotate_inlet s r old pre b c hpre ev t H).join
      (launch_cycle r ⟨[],paddedCoefficients (pre++[c])⟩ old ⟨[],canonicalBits (mountedWidth p) c.val⟩ blank)

/-- The actual new inlet is eligible for the already checked finite
same-divisor service. The old strict comparison justifies the new
order; the alignment split is proof-only and the new leading word
comes from the charged rotation. No outer Euclidean loop is asserted. -/
theorem rotate_finite (s : PublicRemainderCycle.State) (l : Layout) (old : Nat)
    (m : WordHead) (f : Fixed) (orig original : PackedHead)
    (hist : List Bool) (hf : f.spentExponent=⟨hist,[]⟩)
    (gs pre : List (ZMod p)) (b c : ZMod p) (hpre : pre≠[]) (nb : b≠0) (nc : c≠0)
    (smaller : (ofDense (pre++[c])).natDegree < (ofDense (gs++[b])).natDegree)
    (ev : List Bool) (t : Nat)
    (H : ChargedSegment PublicRemainderCycle.tick s (.done (.ready .smaller
      ⟨l.frame (mountedWidth p) p old [],m,orig,original,f⟩
      ⟨[],paddedCoefficients (gs++[b])⟩ ⟨[],paddedCoefficients (pre++[c])⟩
      ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank)) ev t) :
    let r : Row := ⟨l.frame (mountedWidth p) p old [],m,orig,original,f⟩
    let x : PackedHead := ⟨[],paddedCoefficients (gs++[b])⟩
    let g : PackedHead := ⟨[],paddedCoefficients (pre++[c])⟩
    let R := ofDense (gs++[b])
    let G := ofDense (pre++[c])
    let next : PublicRemainderCycle.State :=
      .upstream (.ready .again r g x ⟨[],canonicalBits (mountedWidth p) c.val⟩ blank)
    ChargedSegment tick (.prior s) (.inlet next) ev
      (t+rotateCost (mountedWidth p) (paddedCoefficients pre).length) ∧
    Nonempty (PublicRemainderFinite.Receipt (gs++[b]).length (R.natDegree-G.natDegree+1)
      next m f orig original g c R G) := by
  refine ⟨rotate_inlet s _ _ pre b c hpre ev t H,?_⟩
  have P : ¬ (ofDense (gs++[b])).natDegree < (ofDense (pre++[c])).natDegree := by omega
  obtain ⟨low,hi,E,L⟩ := PublicRemainderCycle.nextSplit gs pre b c nb nc P
  let q : PublicRemainderFinite.Front p := ⟨l,old,low,hi,b⟩
  have rows : q.rows=gs++[b] := by simp [q,PublicRemainderFinite.Front.rows,E,List.append_assoc]
  have F := PublicRemainderFinite.finite_from_again m f orig original hist hf pre c hpre nc q L nb
  dsimp only at F ⊢
  unfold PublicRemainderFinite.Front.inlet at F
  rw [rows] at F
  exact F

end Field

end PrimeFieldTapeLedger.ReducedAddTape.PublicEuclidRotation
