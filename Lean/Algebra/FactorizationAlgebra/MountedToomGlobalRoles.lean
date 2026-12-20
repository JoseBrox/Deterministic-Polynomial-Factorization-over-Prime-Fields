import FactorizationAlgebra.MountedToomChildStack

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Raw input/output triple, and the remaining physical ports:
three point banks, one delay bank, six common work heads, and three
parking heads. The count is fixed once the Toom arity is fixed. -/
def toomRoleLoanCount (k : Nat) : Nat := toomStackSlots k + toomPointCount k + 9

abbrev ToomGlobalRole (k : Nat) := Fin 3 ⊕ Fin (toomRoleLoanCount k)
abbrev ToomRoleLayout (k : Nat) := Equiv.Perm (ToomGlobalRole k)

def toomRolePoint {k : Nat} (i : Fin (toomPointCount k)) (rail : Fin 3) : ToomGlobalRole k :=
  .inr ⟨i.val+rail.val*toomPointCount k,by
    have H := Nat.mul_le_mul_right (toomPointCount k) (show rail.val ≤ 2 by have := rail.isLt; omega)
    simp only [Nat.two_mul] at H
    have := i.isLt
    unfold toomRoleLoanCount toomStackSlots
    omega⟩

def toomRolePark {k : Nat} (rail : Fin 3) : ToomGlobalRole k :=
  .inr (Fin.natAdd (toomStackSlots k+toomPointCount k) (Fin.natAdd 6 rail))

@[simp] private theorem rolePointEq {k : Nat} (i : Fin (toomPointCount k)) (r s : Fin 3) :
    toomRolePoint i r = toomRolePoint i s ↔ r=s := by
  constructor
  · intro H
    have E := congrArg Fin.val (Sum.inr.inj H)
    change i.val+r.val*toomPointCount k=i.val+s.val*toomPointCount k at E
    have K : r.val*toomPointCount k=s.val*toomPointCount k := by omega
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt) K)
  · rintro rfl; rfl

@[simp] private theorem roleParkEq {k : Nat} (r s : Fin 3) :
    toomRolePark (k := k) r = toomRolePark s ↔ r=s := by
  constructor
  · intro H
    exact Fin.natAdd_injective _ _ (Fin.natAdd_injective _ _ (Sum.inr.inj H))
  · rintro rfl; rfl

@[simp] private theorem rolePointNePark {k : Nat} (i : Fin (toomPointCount k)) (r s : Fin 3) :
    toomRolePoint i r ≠ toomRolePark s := by
  intro H
  have E := congrArg Fin.val (Sum.inr.inj H)
  change i.val+r.val*toomPointCount k=(toomStackSlots k+toomPointCount k)+(6+s.val) at E
  have K := Nat.mul_le_mul_right (toomPointCount k) (show r.val ≤ 2 by have := r.isLt; omega)
  simp only [Nat.two_mul] at K
  have := i.isLt
  unfold toomStackSlots at E
  omega

@[simp] private theorem roleParkNePoint {k : Nat} (i : Fin (toomPointCount k)) (r s : Fin 3) :
    toomRolePark r ≠ toomRolePoint i s := Ne.symm (rolePointNePark i s r)

@[simp] private theorem rolePointNeRaw {k : Nat} (i : Fin (toomPointCount k)) (r s : Fin 3) :
    toomRolePoint i r ≠ .inl s := by intro H; cases H

@[simp] private theorem roleParkNeRaw {k : Nat} (r s : Fin 3) :
    toomRolePark (k := k) r ≠ .inl s := by intro H; cases H

@[simp] private theorem roleRawNePoint {k : Nat} (i : Fin (toomPointCount k)) (r s : Fin 3) :
    Sum.inl r ≠ toomRolePoint i s := Ne.symm (rolePointNeRaw i s r)

@[simp] private theorem roleRawNePark {k : Nat} (r s : Fin 3) :
    Sum.inl r ≠ toomRolePark (k := k) s := Ne.symm (roleParkNeRaw s r)

private def toomRailCycle {k : Nat} (i : Fin (toomPointCount k)) (rail : Fin 3) : ToomRoleLayout k :=
  (Equiv.swap (toomRolePoint i rail) (.inl rail)).trans (Equiv.swap (.inl rail) (toomRolePark rail))

/-- The selected site becomes the child's argument/result triple;
the old parking triple replaces that site in the child point bank;
the former parent argument/result triple becomes the child's parking.
All other fixed physical tapes retain their logical role. -/
def toomCallRolePermutation {k : Nat} (i : Fin (toomPointCount k)) : ToomRoleLayout k :=
  ((toomRailCycle i 0).trans (toomRailCycle i 1)).trans (toomRailCycle i 2)

theorem toomRoleSelected {k : Nat} (i : Fin (toomPointCount k)) (rail : Fin 3) :
    toomCallRolePermutation i (.inl rail) = toomRolePoint i rail := by
  fin_cases rail <;> simp [toomCallRolePermutation,toomRailCycle,Equiv.swap_apply_def,Fin.ext_iff]

theorem toomRoleParked {k : Nat} (i : Fin (toomPointCount k)) (rail : Fin 3) :
    toomCallRolePermutation i (toomRolePark rail) = .inl rail := by
  fin_cases rail <;> simp [toomCallRolePermutation,toomRailCycle,Equiv.swap_apply_def,Fin.ext_iff]

theorem toomRoleReplacement {k : Nat} (i : Fin (toomPointCount k)) (rail : Fin 3) :
    toomCallRolePermutation i (toomRolePoint i rail) = toomRolePark rail := by
  fin_cases rail <;> simp [toomCallRolePermutation,toomRailCycle,Equiv.swap_apply_def,Fin.ext_iff]

private structure IndexedRoleTable (k : Nat) (A : Type) where
  raw : Vector A 3
  loan : Vector A (toomRoleLoanCount k)

@[noinline] private def makeRoleTable {k : Nat} {A : Type} (f : ToomGlobalRole k → A) :
    IndexedRoleTable k A :=
  ⟨Vector.ofFn (fun j => f (.inl j)),Vector.ofFn (fun j => f (.inr j))⟩

@[noinline] private def readRoleTable {k : Nat} {A : Type} (t : IndexedRoleTable k A) :
    ToomGlobalRole k → A
  | .inl i => t.raw[i.val]
  | .inr i => t.loan[i.val]

@[simp] private theorem roleTableRead {k : Nat} {A : Type} (f : ToomGlobalRole k → A)
    (j : ToomGlobalRole k) : readRoleTable (makeRoleTable f) j = f j := by
  cases j <;> simp [makeRoleTable,readRoleTable]

/-- At each call the forward and inverse roles are materialized as
arity-fixed tables, not composed closures growing with stack depth.
In the fixed-arity machine these tables are finite-control values. -/
def compactToomRoleLayout {k : Nat} (a : ToomRoleLayout k) : ToomRoleLayout k :=
  let forward := makeRoleTable a
  let inverse := makeRoleTable a.symm
  ⟨readRoleTable forward,readRoleTable inverse,
    fun j => by simp [forward,inverse],fun j => by simp [forward,inverse]⟩

@[simp] theorem compactToomRoleLayoutEq {k : Nat} (a : ToomRoleLayout k) :
    compactToomRoleLayout a = a := Equiv.ext (fun j => roleTableRead a j)

private def compactRolePorts {k : Nat} (p : ToomGlobalRole k → WordHead) :
    ToomGlobalRole k → WordHead :=
  let fixedBank := makeRoleTable p
  readRoleTable fixedBank

@[simp] private theorem compactRolePortsEq {k : Nat} (p : ToomGlobalRole k → WordHead) :
    compactRolePorts p = p := funext (roleTableRead p)

def toomChildRoleLayout {k : Nat} (layout : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    ToomRoleLayout k := compactToomRoleLayout ((toomCallRolePermutation i).trans layout)

/-- A frame delimiter carries a finite port permutation and a finite
site counter. There is no depth-dependent address in the alphabet. -/
structure ToomRoleTag (k : Nat) where
  parent : ToomRoleLayout k
  site : Fin (toomPointCount k)

abbrev ToomRoleStack (k : Nat) := List (WordFrameCell (ToomRoleTag k))
abbrev ToomPhysicalPorts (k : Nat) := ToomGlobalRole k → WordHead
abbrev ToomRoleFrame (k : Nat) := WordFrameState (ToomRoleTag k) (toomRoleLoanCount k)

def routeToomRaw {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) :
    Fin 3 → WordHead := fun i => p (a (.inl i))

def routeToomLoans {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) :
    Fin (toomRoleLoanCount k) → WordHead := fun i => p (a (.inr i))

def routeToomPhysical {k : Nat} (a : ToomRoleLayout k) (raw : Fin 3 → WordHead)
    (loans : Fin (toomRoleLoanCount k) → WordHead) : ToomPhysicalPorts k :=
  fun i => Sum.elim raw loans (a.symm i)

theorem routeToomRawPhysical {k : Nat} (a : ToomRoleLayout k) (r : Fin 3 → WordHead)
    (p : Fin (toomRoleLoanCount k) → WordHead) : routeToomRaw a (routeToomPhysical a r p) = r := by
  funext i; simp [routeToomRaw,routeToomPhysical]

theorem routeToomLoansPhysical {k : Nat} (a : ToomRoleLayout k) (r : Fin 3 → WordHead)
    (p : Fin (toomRoleLoanCount k) → WordHead) : routeToomLoans a (routeToomPhysical a r p) = p := by
  funext i; simp [routeToomLoans,routeToomPhysical]

theorem routeToomPhysicalInverse {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) :
    routeToomPhysical a (routeToomRaw a p) (routeToomLoans a p) = p := by
  funext i
  cases E : a.symm i with
  | inl j =>
    have H := congrArg a E
    simp only [routeToomPhysical,E,Sum.elim_inl,routeToomRaw]
    rw [← H,a.apply_symm_apply]
  | inr j =>
    have H := congrArg a E
    simp only [routeToomPhysical,E,Sum.elim_inr,routeToomLoans]
    rw [← H,a.apply_symm_apply]

theorem routeToomActualSite {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) (r : Fin 3) :
    routeToomRaw (toomChildRoleLayout a i) p r = p (a (toomRolePoint i r)) := by
  simp [routeToomRaw,toomChildRoleLayout,toomRoleSelected]

inductive ToomRoleCommand (k : Nat) where
  | call (site : Fin (toomPointCount k))
  | returnFrame

/-- This is the entire role-routing control. A descent stores the
continuation in the actual tape delimiter and carries only the new
finite layout. A ready activation carries no heap stack of layouts.
The directives are a read-once fixed-alphabet stream; a real
algorithm may issue the corresponding finite control transitions. -/
inductive ToomRoleMachine (k : Nat) where
  | ready (layout : ToomRoleLayout k) (p : ToomPhysicalPorts k) (stack : ToomRoleStack k)
      (resumed : Option (Fin (toomPointCount k))) (directives : List (ToomRoleCommand k))
  | push (layout : ToomRoleLayout k) (active : Fin 3 → WordHead) (f : ToomRoleFrame k)
      (directives : List (ToomRoleCommand k))
  | pop (layout : ToomRoleLayout k) (active : Fin 3 → WordHead) (f : ToomRoleFrame k)
      (directives : List (ToomRoleCommand k))

private def rolePushed {k : Nat} (f : ToomRoleFrame k) : Bool :=
  match f.phase with | .pushed => true | _ => false

private def rolePopped {k : Nat} (f : ToomRoleFrame k) : Bool :=
  match f.phase with | .popped _ => true | _ => false

private theorem rolePushIdle {k : Nat} (f : ToomRoleFrame k) (h : rolePushed f = true) :
    wordFrameTick f = (f,[]) := by
  rcases f with ⟨p,_,_⟩
  cases p <;> first | rfl | contradiction

private theorem rolePopIdle {k : Nat} (f : ToomRoleFrame k) (h : rolePopped f = true) :
    wordFrameTick f = (f,[]) := by
  rcases f with ⟨p,_,_⟩
  cases p <;> first | rfl | contradiction

def toomRoleBlankLoans (k : Nat) : Fin (toomRoleLoanCount k) → WordHead := fun _ => ⟨[],[]⟩

private def roleChildEntry {k : Nat} (layout : ToomRoleLayout k) (r : Fin 3 → WordHead)
    (todo : List (ToomRoleCommand k)) (f : ToomRoleFrame k) : ToomRoleMachine k :=
  .ready layout (compactRolePorts (routeToomPhysical layout r f.slots)) f.stack none todo

private def roleParentReturn {k : Nat} (layout : ToomRoleLayout k) (r : Fin 3 → WordHead)
    (todo : List (ToomRoleCommand k)) (f : ToomRoleFrame k) : ToomRoleMachine k :=
  match f.phase with
  | .popped tag => .ready tag.parent (compactRolePorts (routeToomPhysical layout r f.slots)) f.stack (some tag.site) todo
  | _ => .pop layout r f todo

/-- Selecting a finite route does not copy a word. The only memory
moves are those of the proved physical frame scanner. Parent layout
and site are recovered from the actual pop, not a held shadow state. -/
def toomGlobalRoleTick {k : Nat} : ToomRoleMachine k → ToomRoleMachine k × List Bool
  | .ready layout p stack _ (.call i::todo) =>
    let a := toomChildRoleLayout layout i
    (.push a (routeToomRaw a p) (wordFramePushInput ⟨compactToomRoleLayout layout,i⟩ (routeToomLoans a p) stack) todo,[])
  | .ready layout p stack _ (.returnFrame::todo) =>
    (.pop layout (routeToomRaw layout p) (wordFramePopInput (routeToomLoans layout p) stack) todo,[])
  | s@(.ready _ _ _ _ []) => (s,[])
  | .push a r f todo =>
    if rolePushed f then (roleChildEntry a r todo f,[])
    else let v := wordFrameTick f; (.push a r v.1 todo,v.2)
  | .pop a r f todo =>
    if rolePopped f then (roleParentReturn a r todo f,[])
    else let v := wordFrameTick f; (.pop a r v.1 todo,v.2)

private def toomRoleWordSpec {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (i : Nat) :
    List Bool := if h : i < toomRoleLoanCount k then (routeToomLoans a p ⟨i,h⟩).rest else []

def toomRoleImage {k : Nat} (parent : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) : ToomRoleStack k :=
  wordFrameImage (toomRoleWordSpec (toomChildRoleLayout parent i) p) (toomRoleLoanCount k)
    ⟨compactToomRoleLayout parent,i⟩ older

private theorem roleWordPorts {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (rewound : ∀ i, (p i).past = []) :
    (fun j : Fin (toomRoleLoanCount k) => (⟨[],toomRoleWordSpec a p j.val⟩ : WordHead)) = routeToomLoans a p := by
  funext j
  have H := rewound (a (.inr j))
  rw [toomRoleWordSpec,dite_eq_left j.isLt]
  change ⟨[],(p (a (.inr j))).rest⟩ = p (a (.inr j))
  cases E : p (a (.inr j))
  simp only [E] at H
  simp only [H]

def toomRolePushBudget (k D : Nat) : Nat :=
  2*(toomRoleLoanCount k*D)+3*toomRoleLoanCount k+4

def toomRolePopBudget (k D : Nat) : Nat :=
  2*(toomRoleLoanCount k*D)+3*toomRoleLoanCount k+3

/-- Exact finite routing plus physically charged save. No inactive
head remains live in an implicit per-depth control value. -/
theorem mountedToomRolePush {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) (resume : Option (Fin (toomPointCount k)))
    (todo : List (ToomRoleCommand k)) (D : Nat)
    (rewound : ∀ j, (p j).past = []) (fit : ∀ j, (p j).rest.length ≤ D) :
    let b := toomChildRoleLayout a i
    ChargedSegment toomGlobalRoleTick (.ready a p older resume (.call i::todo))
      (.ready b (routeToomPhysical b (routeToomRaw b p) (toomRoleBlankLoans k)) (toomRoleImage a i p older) none todo)
      [] (toomRolePushBudget k D) := by
  let b := toomChildRoleLayout a i
  let raw := routeToomRaw b p
  let word := toomRoleWordSpec b p
  let m := toomRoleLoanCount k
  let start := wordFramePushInput ⟨compactToomRoleLayout a,i⟩ (routeToomLoans b p) older
  let image := toomRoleImage a i p older
  let stop : ToomRoleFrame k := ⟨.pushed,toomRoleBlankLoans k,image⟩
  let W := wordFramePayload word m
  have E : execute wordFrameTick (2*W+3*m+2) start = (stop,[]) := by
    have H := mountedWordFramePush m word (⟨compactToomRoleLayout a,i⟩ : ToomRoleTag k) older
    rw [roleWordPorts b p rewound] at H
    exact H
  have F : W ≤ m*D := by
    apply wordFramePayloadBound
    intro j hj
    unfold word toomRoleWordSpec
    rw [dite_eq_left hj]
    exact fit (b (.inr ⟨j,hj⟩))
  have A : ChargedSegment toomGlobalRoleTick (.ready a p older resume (.call i::todo)) (.push b raw start todo) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have B := toomChargedRoute wordFrameTick toomGlobalRoleTick rolePushed
    (fun s => .push b raw s todo) (roleChildEntry b raw todo) rolePushIdle
    (fun s h => by simp [toomGlobalRoleTick,h]) (fun s h => by simp [toomGlobalRoleTick,h]) E rfl
  have Finishing : roleChildEntry b raw todo stop =
      .ready b (routeToomPhysical b raw (toomRoleBlankLoans k)) image none todo := by
    simp [roleChildEntry,stop]
  rw [Finishing] at B
  obtain ⟨cost,G,R⟩ := A.join B
  refine ⟨cost,?_,R⟩
  change cost ≤ 2*(m*D)+3*m+4
  omega

/-- Pop uses the child's returned physical ports and returned stack.
The argument triple is unrestricted (in particular its product port
may now hold the result), and the rest of the parent's physical words
are recovered unchanged. The parent permutation comes from the
actual frame header, not a retained control value. -/
theorem mountedToomRolePop {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (older : ToomRoleStack k) (raw : Fin 3 → WordHead)
    (resume : Option (Fin (toomPointCount k))) (todo : List (ToomRoleCommand k)) (D : Nat)
    (rewound : ∀ j, (p j).past = []) (fit : ∀ j, (p j).rest.length ≤ D) :
    let b := toomChildRoleLayout a i
    ChargedSegment toomGlobalRoleTick
      (.ready b (routeToomPhysical b raw (toomRoleBlankLoans k)) (toomRoleImage a i p older) resume (.returnFrame::todo))
      (.ready a (routeToomPhysical b raw (routeToomLoans b p)) older (some i) todo) [] (toomRolePopBudget k D) := by
  let b := toomChildRoleLayout a i
  let word := toomRoleWordSpec b p
  let m := toomRoleLoanCount k
  let image := toomRoleImage a i p older
  let start := wordFramePopInput (toomRoleBlankLoans k) image
  let stop : ToomRoleFrame k := ⟨.popped ⟨compactToomRoleLayout a,i⟩,routeToomLoans b p,older⟩
  let W := wordFramePayload word m
  have E : execute wordFrameTick (2*W+3*m+1) start = (stop,[]) := by
    have H := mountedWordFramePop m word (⟨compactToomRoleLayout a,i⟩ : ToomRoleTag k) older
    rw [roleWordPorts b p rewound] at H
    exact H
  have F : W ≤ m*D := by
    apply wordFramePayloadBound
    intro j hj
    unfold word toomRoleWordSpec
    rw [dite_eq_left hj]
    exact fit (b (.inr ⟨j,hj⟩))
  have A : ChargedSegment toomGlobalRoleTick
      (.ready b (routeToomPhysical b raw (toomRoleBlankLoans k)) image resume (.returnFrame::todo))
      (.pop b raw start todo) [] 1 := by
    refine ⟨1,Nat.le_refl _,?_⟩
    simp only [execute.eq_2,toomGlobalRoleTick,routeToomRawPhysical,routeToomLoansPhysical,start,execute.eq_1,List.nil_append]
  have B := toomChargedRoute wordFrameTick toomGlobalRoleTick rolePopped
    (fun s => .pop b raw s todo) (roleParentReturn b raw todo) rolePopIdle
    (fun s h => by simp [toomGlobalRoleTick,h]) (fun s h => by simp [toomGlobalRoleTick,h]) E rfl
  have Finishing : roleParentReturn b raw todo stop =
      .ready a (routeToomPhysical b raw (routeToomLoans b p)) older (some i) todo := by
    simp [roleParentReturn,stop]
  rw [Finishing] at B
  obtain ⟨cost,G,R⟩ := A.join B
  refine ⟨cost,?_,R⟩
  change cost ≤ 2*(m*D)+3*m+3
  omega

theorem toomRoleLayoutFinite (k : Nat) : Finite (ToomRoleLayout k) := inferInstance

theorem toomRoleTagFinite (k : Nat) : Finite (ToomRoleTag k) := by
  let e : ToomRoleTag k ≃ ToomRoleLayout k × Fin (toomPointCount k) :=
    ⟨fun a => (a.parent,a.site),fun a => ⟨a.1,a.2⟩,fun a => by cases a; rfl,fun _ => rfl⟩
  exact Finite.of_equiv _ e.symm

theorem toomRoleStackAlphabetFinite (k : Nat) : Finite (WordFrameCell (ToomRoleTag k)) := by
  let f : Fintype (Bool ⊕ (Unit ⊕ ToomRoleTag k)) := by
    letI : Fintype (ToomRoleTag k) := @Fintype.ofFinite _ (toomRoleTagFinite k)
    infer_instance
  let e : (WordFrameCell (ToomRoleTag k)) ≃ Bool ⊕ (Unit ⊕ ToomRoleTag k) :=
    ⟨fun | .data b => .inl b | .port => .inr (.inl ()) | .frame t => .inr (.inr t),
     fun | .inl b => .data b | .inr (.inl ()) => .port | .inr (.inr t) => .frame t,
     fun a => by cases a <;> rfl,
     fun a => by rcases a with b | ⟨⟨⟩ | t⟩ <;> rfl⟩
  exact @Finite.of_equiv _ _ (@Finite.of_fintype _ f) e.symm

/-- After a child returns, the actual updated triple goes to the
original physical site, independently of the depth or caller's
current permutation. -/
theorem toomRoleReattached {k : Nat} (a : ToomRoleLayout k) (p : ToomPhysicalPorts k)
    (i : Fin (toomPointCount k)) (raw : Fin 3 → WordHead) (r : Fin 3) :
    let b := toomChildRoleLayout a i
    routeToomPhysical b raw (routeToomLoans b p) (a (toomRolePoint i r)) = raw r := by
  let b := toomChildRoleLayout a i
  have E : b (.inl r) = a (toomRolePoint i r) := by simp [b,toomChildRoleLayout,toomRoleSelected]
  change routeToomPhysical b raw (routeToomLoans b p) (a (toomRolePoint i r)) = _
  rw [← E]
  simp [routeToomPhysical]

theorem toomRoleInactiveUnchanged {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k))
    (p : ToomPhysicalPorts k) (raw : Fin 3 → WordHead) (j : ToomGlobalRole k)
    (inactive : ∀ r, j ≠ a (toomRolePoint i r)) :
    let b := toomChildRoleLayout a i
    routeToomPhysical b raw (routeToomLoans b p) j = p j := by
  let b := toomChildRoleLayout a i
  change routeToomPhysical b raw (routeToomLoans b p) j = p j
  cases E : b.symm j with
  | inl r =>
    exfalso
    apply inactive r
    have H := congrArg b E
    simpa [b,toomChildRoleLayout,toomRoleSelected] using H
  | inr r =>
    have H := congrArg b E
    simp only [routeToomPhysical,E,Sum.elim_inr,routeToomLoans]
    rw [← H,b.apply_symm_apply]

/-- Comparison directive stream for an arbitrary-depth chain. Each
marker is read exactly once by the actual transition controller. -/
def toomRoleNestedCommands {k : Nat} :
    List (Fin (toomPointCount k)) → List (ToomRoleCommand k) → List (ToomRoleCommand k)
  | [],todo => todo
  | i::path,todo => .call i :: toomRoleNestedCommands path (.returnFrame::todo)

/-- No depth bound occurs in the control or tape count. Every chain
of requested descents and returns is supported on the same physical
ports and stack. This lemma isolates ownership: it does not assert
that a Toom arithmetic routine issued these directives or a bit-time
recurrence. Computation within a child can use the stronger pop
lemma, which permits a changed active triple. -/
theorem mountedToomRoleNested {k : Nat} (path : List (Fin (toomPointCount k)))
    (a : ToomRoleLayout k) (p : ToomPhysicalPorts k) (older : ToomRoleStack k)
    (resume : Option (Fin (toomPointCount k))) (todo : List (ToomRoleCommand k)) (D : Nat)
    (rewound : ∀ j, (p j).past = []) (fit : ∀ j, (p j).rest.length ≤ D) :
    ChargedSegment toomGlobalRoleTick (.ready a p older resume (toomRoleNestedCommands path todo))
      (.ready a p older (path.head?.or resume) todo)
      [] (path.length*(toomRolePushBudget k D+toomRolePopBudget k D)) := by
  induction path generalizing a p older resume todo with
  | nil => exact ⟨0,Nat.zero_le _,rfl⟩
  | cons i path ih =>
    let b := toomChildRoleLayout a i
    let r := routeToomRaw b p
    let ch := routeToomPhysical b r (toomRoleBlankLoans k)
    let image := toomRoleImage a i p older
    have R (j : ToomGlobalRole k) : (ch j).past = [] := by
      unfold ch routeToomPhysical
      cases b.symm j with
      | inl s => exact rewound (b (.inl s))
      | inr s => rfl
    have W (j : ToomGlobalRole k) : (ch j).rest.length ≤ D := by
      unfold ch routeToomPhysical
      cases b.symm j with
      | inl s => exact fit (b (.inl s))
      | inr s => exact Nat.zero_le D
    have A := mountedToomRolePush a i p older resume (toomRoleNestedCommands path (.returnFrame::todo)) D rewound fit
    have B := ih b ch image none (.returnFrame::todo) R W
    have C := mountedToomRolePop a i p older r (path.head?.or none) todo D rewound fit
    have Rest : routeToomPhysical b r (routeToomLoans b p) = p := routeToomPhysicalInverse b p
    change ChargedSegment toomGlobalRoleTick (.ready b ch image (path.head?.or none) (.returnFrame::todo))
      (.ready a (routeToomPhysical b r (routeToomLoans b p)) older (some i) todo) [] (toomRolePopBudget k D) at C
    rw [Rest] at C
    obtain ⟨pay,cap,Exe⟩ := (A.join B).join C
    refine ⟨pay,?_,Exe⟩
    rw [List.length_cons,Nat.succ_mul]
    omega

end PrimeFieldTapeLedger.ReducedAddTape
