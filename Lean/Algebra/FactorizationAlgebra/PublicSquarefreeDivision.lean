import FactorizationAlgebra.PublicEuclidMonic
import FactorizationAlgebra.SquarefreeResidual

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeDivision

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed)
open PublicEuclidMonic (Returned)
open PublicEuclidMonic.Copy (Rail)
open PublicRemainderSecond (Workspace blank)
open PublicRemainderSettle (Wipe wipeTick wipeCost)
open ConductorLiveAccumulation (Layout)
set_option maxHeartbeats 1500000
private theorem next {S : Type} {step : S → S × List Bool} {s z t : S} {out : List Bool}
    (T : step s=(z,[])) (n : Nat) (E : execute step n z=(t,out)) :
    execute step (n+1) s=(t,out) := by simp only [execute.eq_2,T,E,List.nil_append]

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
      exact ⟨1,by omega,next (stop _ v Q) 0 rfl⟩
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
        rcases Prod.mk.inj H with ⟨rfl,rfl⟩
        rw [Q] at K
        cases K
        exact ⟨1,by omega,next (stop s v Q) 0 rfl⟩
  obtain ⟨k,hk,E⟩ := E
  exact ⟨k,by omega,E⟩


def copyCell (_ : Bool) (c : PackedCell) := c

private theorem image_eq (bs : List PackedCell) (first : Bool) :
    PublicEuclidMonic.Copy.image copyCell first bs=bs := by
  induction bs generalizing first with
  | nil => rfl
  | cons c cs ih => simp [PublicEuclidMonic.Copy.image,copyCell,ih]

/-- Park every existing physical role other than the normalized input
passed into the copy sweep and the actual blank copy destination. -/
structure Hold where
  frame : CycleFrame
  master : WordHead
  raw : PackedHead
  fixed : Fixed
  oldG : PackedHead
  oldX : PackedHead
  oldB : WordHead
  c : PackedHead
  scalarScratch : WordHead

structure Prepared where
  row : Row
  dividend : PackedHead
  c : PackedHead
  oldB : WordHead

inductive State where
  | prior (s : PublicEuclidMonic.State)
  | copy (s : Rail PackedCell) (h : Hold)
  | clearG (s : Wipe PackedCell) (h : Prepared) (x : PackedHead) (a : WordHead)
  | clearX (s : Wipe PackedCell) (h : Prepared) (k : PackedHead) (a : WordHead)
  | clearA (s : Wipe Bool) (h : Prepared) (k l : PackedHead)
  | guard (s : PublicEuclidRotation.State)
  | divide (s : PublicRemainderCycle.State)
  | singleton (r : Row) (dividend c : PackedHead) (b : WordHead) (w : Workspace)
  | terminal (s : PublicRemainderSettle.State)
  | badGuard (s : PublicEuclidRotation.State)
  | unsupported (s : PublicEuclidChain.Stop)

def hold (r : Returned) : Hold :=
  ⟨r.row.frame,r.row.master,r.row.input,r.row.fixed,r.g,r.x,r.b,r.workspace.target,r.workspace.coefficient⟩

def admit (r : Returned) : State :=
  let f := r.row.output
  let k := r.workspace.divisor
  .copy ⟨.write true,f.past,f.rest,k.past,k.rest⟩ (hold r)

def afterCopy (s : Rail PackedCell) (h : Hold) : State :=
  .clearG ⟨.begin,h.oldG.past,h.oldG.rest⟩
    ⟨⟨h.frame,h.master,h.raw,⟨s.sourcePast,s.sourceRest⟩,h.fixed⟩,
      ⟨s.destPast,s.destRest⟩,h.c,h.oldB⟩ h.oldX h.scalarScratch

def startGuard (h : Prepared) (w : Workspace) : PublicEuclidRotation.State :=
  .guarding ⟨.first false,h.c⟩ ⟨h.row,h.dividend,h.oldB,w⟩

/-- The normalized source stays parked and is copied to the former
blank auxiliary divisor lane. The retired, superseded Euclidean G,
R and scalar scratch are erased before they are lent to a new run.
The actual newly emitted monic gcd is never erased or remounted. -/
def tick : State → State × List Bool
  | .prior (.ready r) => (admit r,[])
  | .prior (.unsupported z) => (.unsupported z,[])
  | .prior s => let v := PublicEuclidMonic.tick s; (.prior v.1,v.2)
  | .copy s h =>
    match s.mode with
    | .ready => (afterCopy s h,[])
    | _ => let v := PublicEuclidMonic.Copy.tick copyCell s; (.copy v.1 h,v.2)
  | .clearG s h x a =>
    match s.mode with
    | .done => (.clearX ⟨.begin,x.past,x.rest⟩ h ⟨s.past,s.rest⟩ a,[])
    | _ => let v := wipeTick s; (.clearG v.1 h x a,v.2)
  | .clearX s h k a =>
    match s.mode with
    | .done => (.clearA ⟨.begin,a.past,a.rest⟩ h k ⟨s.past,s.rest⟩,[])
    | _ => let v := wipeTick s; (.clearX v.1 h k a,v.2)
  | .clearA s h k l =>
    match s.mode with
    | .done => (.guard (startGuard h ⟨k,l,⟨s.past,s.rest⟩⟩),[])
    | _ => let v := wipeTick s; (.clearA v.1 h k l,v.2)
  | .guard (.started s) => (.divide s,[])
  | .guard (.singleton r x c b w) => (.singleton r x c b w,[])
  | .guard s@(.invalid ..) | .guard s@(.bypass _) => (.badGuard s,[])
  | .guard s => let v := PublicEuclidRotation.tick s; (.guard v.1,v.2)
  | .divide (.done z) => (.terminal z,[])
  | .divide s => let v := PublicRemainderCycle.tick s; (.divide v.1,v.2)
  | s@(.terminal _) | s@(.singleton ..) | s@(.badGuard _) | s@(.unsupported _) => (s,[])

def fromRaw (p : Nat) (bs : List Bool) : State :=
  .prior (PublicEuclidMonic.fromRaw p bs)

private def upstreamDone : PublicEuclidMonic.State → Option State
  | .ready r => some (admit r)
  | .unsupported z => some (.unsupported z)
  | _ => none

theorem throughMonic (s : PublicEuclidMonic.State) (r : Returned) (ev : List Bool) (n : Nat)
    (A : ChargedSegment PublicEuclidMonic.tick s (.ready r) ev n) :
    ChargedSegment tick (.prior s) (admit r) ev (n+1) := by
  apply reaches PublicEuclidMonic.tick tick upstreamDone State.prior id _ _ _ _ _ _ _ _ A rfl
  · intro s j
    cases s <;> first | rfl | simp [upstreamDone] at j
  · intro s v j
    cases s <;> simp only [upstreamDone,reduceCtorEq,Option.some.injEq] at j
    all_goals subst v; rfl
  · intro s v j
    cases s <;> first | rfl | simp [upstreamDone] at j

private def copyReady (s : Rail PackedCell) : Option (Rail PackedCell) :=
  match s.mode with | .ready => some s | _ => none

private theorem throughCopy (s z : Rail PackedCell) (h : Hold) (n : Nat)
    (A : execute (PublicEuclidMonic.Copy.tick copyCell) n s=(z,[])) (Q : copyReady z=some z) :
    ChargedSegment tick (.copy s h) (afterCopy z h) [] (n+1) := by
  apply reaches (PublicEuclidMonic.Copy.tick copyCell) tick copyReady (fun v => .copy v h)
    (fun v => afterCopy v h) _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,A⟩ Q
  · intro s j
    cases hs : s.mode <;> simp [tick,copyReady,hs] at j ⊢
  · intro s v j
    cases hs : s.mode <;> simp only [copyReady,hs,reduceCtorEq,Option.some.injEq] at j
    subst v
    simp [tick,hs]
  · intro s v j
    cases hs : s.mode <;> simp [PublicEuclidMonic.Copy.tick,copyReady,hs] at j ⊢

private def wiped {α : Type} (s : Wipe α) : Option (Wipe α) :=
  match s.mode with | .done => some s | _ => none

private theorem wipeLift {α : Type} (before after : Wipe α → State)
    (go : ∀ s, wiped s=none → tick (before s)=(before (wipeTick s).1,(wipeTick s).2))
    (stop : ∀ s v, wiped s=some v → tick (before s)=(after v,[]))
    (xs : List α) :
    ChargedSegment tick (before ⟨.begin,[],xs⟩) (after ⟨.done,[],[]⟩) [] (wipeCost xs.length+1) := by
  have E := PublicRemainderSettle.wipe_exact xs
  apply reaches wipeTick tick wiped before after go stop _ _ _ _ _ _ ⟨_,Nat.le_refl _,E⟩ rfl
  intro s v j
  cases hs : s.mode <;> simp [wipeTick,wiped,hs] at j ⊢

private theorem throughClearG (xs : List PackedCell) (h : Prepared) (x : PackedHead) (a : WordHead) :
    ChargedSegment tick (.clearG ⟨.begin,[],xs⟩ h x a)
      (.clearX ⟨.begin,x.past,x.rest⟩ h ⟨[],[]⟩ a) [] (wipeCost xs.length+1) := by
  apply wipeLift (fun s => .clearG s h x a)
    (fun s => .clearX ⟨.begin,x.past,x.rest⟩ h ⟨s.past,s.rest⟩ a) _ _ xs
  · intro s j
    cases hs : s.mode <;> simp [tick,wiped,hs] at j ⊢
  · intro s v j
    cases hs : s.mode <;> simp only [wiped,hs,reduceCtorEq,Option.some.injEq] at j
    subst v
    simp [tick,hs]

private theorem throughClearX (xs : List PackedCell) (h : Prepared) (k : PackedHead) (a : WordHead) :
    ChargedSegment tick (.clearX ⟨.begin,[],xs⟩ h k a)
      (.clearA ⟨.begin,a.past,a.rest⟩ h k ⟨[],[]⟩) [] (wipeCost xs.length+1) := by
  apply wipeLift (fun s => .clearX s h k a)
    (fun s => .clearA ⟨.begin,a.past,a.rest⟩ h k ⟨s.past,s.rest⟩) _ _ xs
  · intro s j
    cases hs : s.mode <;> simp [tick,wiped,hs] at j ⊢
  · intro s v j
    cases hs : s.mode <;> simp only [wiped,hs,reduceCtorEq,Option.some.injEq] at j
    subst v
    simp [tick,hs]

private theorem throughClearA (xs : List Bool) (h : Prepared) (k l : PackedHead) :
    ChargedSegment tick (.clearA ⟨.begin,[],xs⟩ h k l)
      (.guard (startGuard h ⟨k,l,⟨[],[]⟩⟩)) [] (wipeCost xs.length+1) := by
  apply wipeLift (fun s => .clearA s h k l)
    (fun s => .guard (startGuard h ⟨k,l,⟨s.past,s.rest⟩⟩)) _ _ xs
  · intro s j
    cases hs : s.mode <;> simp [tick,wiped,hs] at j ⊢
  · intro s v j
    cases hs : s.mode <;> simp only [wiped,hs,reduceCtorEq,Option.some.injEq] at j
    subst v
    simp [tick,hs]

def prepCost (n g x a : Nat) :=
  (PublicEuclidMonic.Copy.cost n+1)+(wipeCost g+1)+(wipeCost x+1)+(wipeCost a+1)

theorem prepare_exact (l : CycleFrame) (m : WordHead) (raw : PackedHead) (f : Fixed)
    (fs gs xs : List PackedCell) (c : PackedHead) (b : WordHead) (a : List Bool) :
    let r : Row := ⟨l,m,raw,⟨[],fs⟩,f⟩
    ChargedSegment tick
      (admit ⟨r,⟨[],gs⟩,⟨[],xs⟩,b,⟨c,⟨[],[]⟩,⟨[],a⟩⟩⟩)
      (.guard (startGuard ⟨r,⟨[],fs⟩,c,b⟩ blank)) [] (prepCost fs.length gs.length xs.length a.length) := by
  dsimp only
  let r : Row := ⟨l,m,raw,⟨[],fs⟩,f⟩
  let h : Prepared := ⟨r,⟨[],fs⟩,c,b⟩
  let old : Returned := ⟨r,⟨[],gs⟩,⟨[],xs⟩,b,⟨c,⟨[],[]⟩,⟨[],a⟩⟩⟩
  have C := PublicEuclidMonic.Copy.exact copyCell fs []
  simp only [image_eq] at C
  have V := throughCopy _ _ (hold old) _ C rfl
  have V' : ChargedSegment tick (admit old) (.clearG ⟨.begin,[],gs⟩ h ⟨[],xs⟩ ⟨[],a⟩) []
      (PublicEuclidMonic.Copy.cost fs.length+1) := V
  have H := throughClearG gs h ⟨[],xs⟩ ⟨[],a⟩
  have X := throughClearX xs h ⟨[],[]⟩ ⟨[],a⟩
  have A := throughClearA a h ⟨[],[]⟩ ⟨[],[]⟩
  simpa only [prepCost,blank,List.nil_append] using ((V'.join H).join X).join A

private def guardDone : PublicEuclidRotation.State → Option State
  | .started s => some (.divide s)
  | .singleton r x c b w => some (.singleton r x c b w)
  | s@(.invalid ..) | s@(.bypass _) => some (.badGuard s)
  | _ => none

private theorem throughGuard (s z : PublicEuclidRotation.State) (v : State) (ev : List Bool) (n : Nat)
    (H : ChargedSegment PublicEuclidRotation.tick s z ev n) (Q : guardDone z=some v) :
    ChargedSegment tick (.guard s) v ev (n+1) := by
  apply reaches PublicEuclidRotation.tick tick guardDone State.guard id _ _ _ _ _ _ _ _ H Q
  · intro s j
    cases s <;> first | rfl | simp [guardDone] at j
  · intro s v j
    cases s <;> simp only [guardDone,reduceCtorEq,Option.some.injEq] at j
    all_goals subst v; rfl
  · intro s v j
    cases s <;> first | rfl | simp [guardDone] at j

private def divisionDone : PublicRemainderCycle.State → Option PublicRemainderSettle.State
  | .done s => some s
  | _ => none

private theorem throughDivision (s : PublicRemainderCycle.State) (z : PublicRemainderSettle.State) (n : Nat)
    (H : ChargedSegment PublicRemainderCycle.tick s (.done z) [] n) :
    ChargedSegment tick (.divide s) (.terminal z) [] (n+1) := by
  apply reaches PublicRemainderCycle.tick tick divisionDone State.divide State.terminal _ _ _ _ _ _ _ _ H rfl
  · intro s j
    cases s <;> first | rfl | simp [divisionDone] at j
  · intro s v j
    cases s <;> simp only [divisionDone,reduceCtorEq,Option.some.injEq] at j
    subst v
    rfl
  · intro s v j
    cases s <;> first | rfl | simp [divisionDone] at j

section Field

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicEuclidRotation.mountedWidth p

private theorem leading_dense (xs : List (ZMod p)) (b : ZMod p) (hb : b≠0) :
    (ofDense (xs++[b])).leadingCoeff=b := by
  have C := PublicHigherDerivativeTrim.canonical_kept xs b hb
  change (xs++[b])[(ofDense (xs++[b])).natDegree]?.getD 0=b
  rw [ofDense_degree _ C,List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

theorem monic_dense (xs : List (ZMod p)) : (ofDense (xs++[1])).Monic :=
  leading_dense xs 1 one_ne_zero

private theorem dense_one : ofDense ([(1 : ZMod p)])=1 := by
  ext i
  change ([(1 : ZMod p)])[i]?.getD 0=(1 : (ZMod p)[X]).coeff i
  rw [Polynomial.coeff_one]
  cases i <;> simp

private theorem positive_dense (xs : List (ZMod p)) (h : xs≠[]) :
    0<(ofDense (xs++[1])).natDegree := by
  rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept xs 1 one_ne_zero)]
  simpa only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel]
    using List.length_pos_iff.mpr h

def guardBudget (w pref : Nat) := PublicEuclidRotation.rotateCost w pref+1

/-- Start the actual rotation guard, not a fictional old division
decision. The proof uses the checked Rotation path only after its
first selector tick; the controller enters that state directly. -/
theorem launch_monic (r : Row) (x : PackedHead) (gs : List (ZMod p))
    (hgs : gs≠[]) (old : ZMod p) :
    let n := mountedWidth p
    let g : PackedHead := ⟨[],paddedCoefficients (gs++[1])⟩
    let b : WordHead := ⟨[],canonicalBits n old.val⟩
    let one : WordHead := ⟨[],canonicalBits n ((1 : ZMod p).val)⟩
    ChargedSegment tick (.guard (startGuard ⟨r,x,g,b⟩ blank))
      (.divide (.running (PublicRemainderCycle.body r g x one blank))) []
      (guardBudget n (paddedCoefficients gs).length) := by
  dsimp only
  let n := mountedWidth p
  let g : PackedHead := ⟨[],paddedCoefficients (gs++[1])⟩
  let b : WordHead := ⟨[],canonicalBits n old.val⟩
  let one : WordHead := ⟨[],canonicalBits n ((1 : ZMod p).val)⟩
  let s : PublicRemainderCycle.State := .done (.ready .smaller r x g b blank)
  let a := startGuard ⟨r,x,g,b⟩ blank
  let z : PublicRemainderCycle.State := .running (PublicRemainderCycle.body r g x one blank)
  have oldTick : PublicEuclidRotation.tick (.prior s)=(a,[]) := rfl
  have A := PublicEuclidRotation.rotate_launch s r x gs old 1 hgs [] 0 ⟨0,Nat.le_refl _,rfl⟩
  obtain ⟨k,hk,A⟩ := A
  cases k with
  | zero => simp [execute] at A
  | succ k =>
    rw [execute.eq_2,oldTick] at A
    simp only [List.nil_append] at A
    have H : ChargedSegment PublicEuclidRotation.tick a (.started z) [] (PublicEuclidRotation.rotateCost n (paddedCoefficients gs).length) := by
      exact ⟨k,by change k+1≤0+PublicEuclidRotation.rotateCost n (paddedCoefficients gs).length+1 at hk; omega,A⟩
    exact throughGuard _ _ _ _ _ H rfl

theorem guard_singleton (r : Row) (x : PackedHead) (b : WordHead) :
    let g : PackedHead := ⟨[],paddedCoefficients [(1 : ZMod p)]⟩
    ChargedSegment tick (.guard (startGuard ⟨r,x,g,b⟩ blank))
      (.singleton r x g b blank) [] (PublicEuclidRotation.shapeCost (mountedWidth p)+2) := by
  dsimp only
  let g : PackedHead := ⟨[],paddedCoefficients [(1 : ZMod p)]⟩
  let s : PublicRemainderCycle.State := .done (.ready .smaller r x g b blank)
  let a := startGuard ⟨r,x,g,b⟩ blank
  have oldTick : PublicEuclidRotation.tick (.prior s)=(a,[]) := rfl
  have A := PublicEuclidRotation.singleton_intact s r x (1 : ZMod p) b blank [] 0 ⟨0,Nat.le_refl _,rfl⟩
  obtain ⟨k,hk,A⟩ := A
  cases k with
  | zero => simp [execute] at A
  | succ k =>
    rw [execute.eq_2,oldTick] at A
    simp only [List.nil_append] at A
    have H : ChargedSegment PublicEuclidRotation.tick a (.singleton r x g b blank) []
        (PublicEuclidRotation.shapeCost (mountedWidth p)+1) := by
      exact ⟨k,by change k+1≤0+1+(PublicEuclidRotation.shapeCost (mountedWidth p)+1) at hk; omega,A⟩
    simpa only [Nat.add_assoc] using throughGuard _ _ _ _ _ H rfl

def divideBudget (p records degGap : Nat) :=
  degGap*PublicRemainderFinite.passBudget p records+1

/-- After the real leading-one launch the checked pseudo-remainder
is ordinary: its accumulated leading-coefficient multiplier is 1.
Exact divisibility forces the observed terminal to be literal zero,
with the same monic divisor and parked input. No quotient cells are
emitted by this existing cancellation service. -/
theorem divide_exact (l : Layout) (old : Nat) (m : WordHead) (f : Fixed) (orig : PackedHead)
    (hist : List Bool) (hf : f.spentExponent=⟨hist,[]⟩) (fs gs : List (ZMod p))
    (hgs : gs≠[]) (dvd : ofDense (gs++[1]) ∣ ofDense (fs++[1])) :
    let n := mountedWidth p
    let R := ofDense (fs++[1])
    let G := ofDense (gs++[1])
    let h : PackedHead := ⟨[],paddedCoefficients (fs++[1])⟩
    let g : PackedHead := ⟨[],paddedCoefficients (gs++[1])⟩
    let b : WordHead := ⟨[],canonicalBits n ((1 : ZMod p).val)⟩
    let row : Row := ⟨l.frame n p old [],m,orig,h,f⟩
    ∃ (L : Layout) (last : Nat),
      ChargedSegment tick (.divide (.running (PublicRemainderCycle.body row g h b blank)))
        (.terminal (.zero ⟨L.frame n p last [],m,orig,h,f⟩ g ⟨[],[]⟩ b blank)) []
        (divideBudget p (fs++[1]).length (R.natDegree-G.natDegree+1))
      ∧ R %ₘ G=0 ∧ (R /ₘ G).Monic ∧ (R /ₘ G)*G=R := by
  dsimp only
  let n := mountedWidth p
  let R := ofDense (fs++[1])
  let G := ofDense (gs++[1])
  let h : PackedHead := ⟨[],paddedCoefficients (fs++[1])⟩
  let g : PackedHead := ⟨[],paddedCoefficients (gs++[1])⟩
  let b : WordHead := ⟨[],canonicalBits n ((1 : ZMod p).val)⟩
  have mR : R.Monic := monic_dense fs
  have mG : G.Monic := monic_dense gs
  have ge : ¬ R.natDegree<G.natDegree := not_lt.mpr (mG.natDegree_le_of_dvd mR.ne_zero dvd)
  obtain ⟨low,hi,H,L⟩ := PublicRemainderCycle.nextSplit fs gs (1 : ZMod p) 1 one_ne_zero one_ne_zero ge
  let q : PublicRemainderFinite.Front p := ⟨l,old,low,hi,1⟩
  have rows : q.rows=fs++[1] := by simp only [q,PublicRemainderFinite.Front.rows,H,List.append_assoc]
  obtain ⟨F⟩ := PublicRemainderFinite.finite_from_again m f orig h hist hf gs (1 : ZMod p)
    hgs one_ne_zero q L one_ne_zero
  have cong : G ∣ ofDense q.rows-F.value := by
    simpa only [one_pow,map_one,mul_one,G] using F.scaled
  have rE : ofDense q.rows=R := congrArg ofDense rows
  have congR : G ∣ R-F.value := (congrArg (fun T => G ∣ T-F.value) rE).mp cong
  have v0 : F.value=0 := by
    by_contra v
    have S := dvd_sub dvd congR
    change G ∣ R-(R-F.value) at S
    rw [sub_sub_cancel] at S
    have P := mG.natDegree_le_of_dvd v S
    have Q := F.smaller
    change F.value.natDegree<G.natDegree at Q
    omega
  have O := F.observed
  rcases O with ⟨_,Z⟩ | ⟨v,_,_,_,_,_⟩
  · have T := F.trace.executed
    rw [Z] at T
    have A := PublicEuclidChain.resume_seed .launched q m f orig h g (1 : ZMod p) _ _ T
    have D := throughDivision _ _ _ A
    have sz : q.rows.length=(fs++[1]).length := congrArg List.length rows
    have hbound : F.cuts≤R.natDegree-G.natDegree+1 :=
      F.count_le.trans (by rw [rE])
    have budget : F.cuts*PublicRemainderFinite.passBudget p q.rows.length ≤
        (R.natDegree-G.natDegree+1)*PublicRemainderFinite.passBudget p (fs++[1]).length :=
      (Nat.mul_le_mul_right _ hbound).trans_eq
        (congrArg (fun N => (R.natDegree-G.natDegree+1)*PublicRemainderFinite.passBudget p N) sz)
    have bound : PublicEuclidChain.restBudget .launched (F.cuts*PublicRemainderFinite.passBudget p q.rows.length)+1 ≤
        divideBudget p (fs++[1]).length (R.natDegree-G.natDegree+1) :=
      Nat.add_le_add_right ((Nat.sub_le _ _).trans budget) _
    have E : R %ₘ G=0 := (modByMonic_eq_zero_iff_dvd mG).mpr dvd
    have K : (R /ₘ G)*G=R := by
      have J := modByMonic_add_div R G
      rwa [E,zero_add,mul_comm] at J
    have Q : (R /ₘ G).Monic := mG.of_mul_monic_right (K.symm ▸ mR)
    obtain ⟨t,tb,D⟩ := D
    refine ⟨F.layout,F.last,⟨t,tb.trans bound,?_⟩,E,Q,K⟩
    have start : PublicEuclidChain.seed .launched q m f orig h g (1 : ZMod p) =
        .running (PublicRemainderCycle.body ⟨l.frame n p old [],m,orig,h,f⟩ g h b blank) := by
      change PublicRemainderCycle.State.running
        (PublicRemainderCycle.body ⟨l.frame n p old [],m,orig,h,f⟩ g ⟨[],paddedCoefficients q.rows⟩ b blank) = _
      rw [rows]
    rw [start] at D
    exact D
  · exact (v v0).elim

/-- Closed same-bank path from a positive-degree monic gcd packet:
pay every copy/reclaim/guard tick, then run genuine monic remainder.
The exact quotient is identified algebraically, not emitted. -/
theorem positive_actual (l : Layout) (old : Nat) (m : WordHead) (f : Fixed) (orig : PackedHead)
    (hist : List Bool) (hf : f.spentExponent=⟨hist,[]⟩)
    (fs gs : List (ZMod p)) (hgs : gs≠[]) (dvd : ofDense (gs++[1]) ∣ ofDense (fs++[1]))
    (oldG oldX : List PackedCell) (oldB : ZMod p) (oldA : List Bool) :
    let n := mountedWidth p
    let R := ofDense (fs++[1])
    let G := ofDense (gs++[1])
    let h : PackedHead := ⟨[],paddedCoefficients (fs++[1])⟩
    let g : PackedHead := ⟨[],paddedCoefficients (gs++[1])⟩
    let b : WordHead := ⟨[],canonicalBits n ((1 : ZMod p).val)⟩
    let row : Row := ⟨l.frame n p old [],m,orig,h,f⟩
    ∃ (L : Layout) (last : Nat),
      ChargedSegment tick
        (admit ⟨row,⟨[],oldG⟩,⟨[],oldX⟩,⟨[],canonicalBits n oldB.val⟩,⟨g,⟨[],[]⟩,⟨[],oldA⟩⟩⟩)
        (.terminal (.zero ⟨L.frame n p last [],m,orig,h,f⟩ g ⟨[],[]⟩ b blank)) []
        (prepCost h.rest.length oldG.length oldX.length oldA.length+
          guardBudget n (paddedCoefficients gs).length+
          divideBudget p (fs++[1]).length (R.natDegree-G.natDegree+1))
      ∧ R %ₘ G=0 ∧ (R /ₘ G).Monic ∧ (R /ₘ G)*G=R := by
  dsimp only
  let n := mountedWidth p
  let h : PackedHead := ⟨[],paddedCoefficients (fs++[1])⟩
  let g : PackedHead := ⟨[],paddedCoefficients (gs++[1])⟩
  let r : Row := ⟨l.frame n p old [],m,orig,h,f⟩
  have P := prepare_exact r.frame m orig f h.rest oldG oldX g ⟨[],canonicalBits n oldB.val⟩ oldA
  have Q := launch_monic r h gs hgs oldB
  obtain ⟨L,last,A,H⟩ := divide_exact l old m f orig hist hf fs gs hgs dvd
  exact ⟨L,last,by simpa only [List.nil_append] using (P.join Q).join A,H⟩

/-- In the actual singleton case f itself is the quotient, so the
parked original normalized row is the result without a synthetic
coefficient list. This route does not run positive-degree division. -/
theorem unit_actual (r : Row) (fs oldG oldX : List PackedCell) (oldB : WordHead) (oldA : List Bool)
    (h : r.output=⟨[],fs⟩) :
    let c : PackedHead := ⟨[],paddedCoefficients [(1 : ZMod p)]⟩
    ChargedSegment tick (admit ⟨r,⟨[],oldG⟩,⟨[],oldX⟩,oldB,⟨c,⟨[],[]⟩,⟨[],oldA⟩⟩⟩)
      (.singleton r ⟨[],fs⟩ c oldB blank) []
      (prepCost fs.length oldG.length oldX.length oldA.length+PublicEuclidRotation.shapeCost (mountedWidth p)+2) := by
  dsimp only
  let c : PackedHead := ⟨[],paddedCoefficients [(1 : ZMod p)]⟩
  have P := prepare_exact r.frame r.master r.input r.fixed fs oldG oldX c oldB oldA
  have J : (⟨r.frame,r.master,r.input,⟨[],fs⟩,r.fixed⟩ : Row)=r := by cases r; cases h; rfl
  rw [J] at P
  have Q := guard_singleton (p := p) r ⟨[],fs⟩ oldB
  simpa only [Nat.add_assoc,List.nil_append] using P.join Q

/-- Agree with the exact existing squarefree initializer. This
identifies the inputs and the mathematical quotient, not a proof
that the positive-degree quotient packet has been physically written. -/
theorem initializer_inputs (R G : (ZMod p)[X]) (hm : R.Monic)
    (H : G=normalize (EuclideanDomain.gcd R R.derivative)) :
    (squarefreeInitialize p R hm).c=G ∧
    (squarefreeInitialize p R hm).w=R /ₘ G ∧
    R %ₘ G=0 ∧ (squarefreeInitialize p R hm).w.Monic ∧
    (squarefreeInitialize p R hm).w*G=R := by
  subst G
  let S := squarefreeInitialize p R hm
  exact ⟨rfl,rfl,(modByMonic_eq_zero_iff_dvd S.c_monic).mpr
    (by exact ⟨S.w,by rw [mul_comm,S.reconstruct]⟩),S.w_monic,S.reconstruct⟩

/-- Use the authenticated actual gcd packet as the unchanged second
input of squarefreeInitialize. The first input is its parked f row. -/
theorem initializer_port (R : (ZMod p)[X]) (hm : R.Monic)
    {m : WordHead} {f : Fixed} {orig original : PackedHead} {s : Returned}
    (O : PublicEuclidMonic.Outcome m f orig original (normalize (EuclideanDomain.gcd R R.derivative)) s) :
    ∃ cs : List (ZMod p),
      s.workspace.target=⟨[],paddedCoefficients cs⟩ ∧ s.row.output=original ∧
      (squarefreeInitialize p R hm).c=ofDense cs ∧
      (squarefreeInitialize p R hm).w=R /ₘ ofDense cs := by
  obtain ⟨cs,_,E,P,_,_,_,F⟩ := O
  obtain ⟨C,Q,_,_,_⟩ := initializer_inputs R (ofDense cs) hm E
  exact ⟨cs,P,F,C,Q⟩

theorem unit_semantics (R : (ZMod p)[X]) :
    R /ₘ ofDense ([(1 : ZMod p)])=R ∧ R %ₘ ofDense ([(1 : ZMod p)])=0 := by
  rw [dense_one,divByMonic_one,modByMonic_one]
  exact ⟨rfl,rfl⟩

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeDivision
