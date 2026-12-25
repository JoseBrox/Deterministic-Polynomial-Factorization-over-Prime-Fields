import FactorizationAlgebra.PublicSquarefreeGcd

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeFirstQuotients

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientComplete (Ports Terminal bank bankRow saved oneWord)
open PublicQuotientTerminal (Saved)
open PublicQuotientFresh (Emitted)
open PublicHigherNormalizeRows (Row)
open PublicRemainderSecond (Workspace blank)
open PublicRemainderSettle (Wipe wipeTick wipeCost)
open ConductorLiveAccumulation (Layout)
open PublicSquarefreeGcd (virgin)

set_option maxHeartbeats 1500000

structure Hold where
  row : Row
  y : PackedHead
  b : WordHead
  w : PackedHead
  c : PackedHead
  q : PackedHead
  spare : PackedHead

structure Result where
  out : Saved
  z : PackedHead
  nextC : PackedHead

inductive State where
  | prior (s : PublicSquarefreeGcd.State)
  | wipeG (s : Wipe PackedCell) (h : Hold) (oldA : WordHead)
  | wipeA (s : Wipe Bool) (h : Hold) (vacant : PackedHead)
  | first (s : PublicQuotientLoop.State) (w : PackedHead)
  | last (s : PublicQuotientLoop.State) (nextC : PackedHead)
  | ready (r : Result)
  | refused (r : PublicSquarefreeGcd.Result)
  | outside (s : PublicQuotientLoop.State) (other : PackedHead)

/-- No extra fresh tape is created here. In particular q is the
actual retired remainder head from the preceding zero stop. -/
def bind (s : PublicSquarefreeDivision.State) (q : PackedHead) : PublicQuotientLoop.State :=
  .run (.first (.prior s q))

def preflight (r : PublicSquarefreeGcd.Result) : Bool :=
  let a := r.answer
  virgin a.x && virgin a.workspace.divisor && a.workspace.target.past.isEmpty &&
    a.g.past.isEmpty && a.b.past.isEmpty && a.workspace.coefficient.past.isEmpty &&
    r.restored.w.past.isEmpty && r.restored.c.past.isEmpty

def start (r : PublicSquarefreeGcd.Result) : State :=
  let a := r.answer
  .wipeG ⟨.begin,a.g.past,a.g.rest⟩
    ⟨a.row,a.workspace.target,a.b,r.restored.w,r.restored.c,a.x,a.workspace.divisor⟩
    a.workspace.coefficient

def afterG (s : Wipe PackedCell) (h : Hold) (oldA : WordHead) : State :=
  .wipeA ⟨.begin,oldA.past,oldA.rest⟩ h ⟨s.past,s.rest⟩

def afterA (s : Wipe Bool) (h : Hold) (vacant : PackedHead) : State :=
  let work : Workspace := ⟨vacant,h.spare,⟨s.past,s.rest⟩⟩
  .first (bind (.guard (PublicSquarefreeDivision.startGuard ⟨h.row,h.c,h.y,h.b⟩ work)) h.q) h.w

def nextDivision (out : Saved) (dividend : PackedHead) : PublicQuotientLoop.State :=
  bind (.divide (.running (PublicRemainderCycle.body out.row out.g dividend out.b out.work))) out.x

/-- Two original quotients use the same live divisor, residue lane,
arithmetic frame, and scratch. The rewound first answer c/y is parked
before the original w lane becomes the second dividend. -/
def tick : State → State × List Bool
  | .prior (.ready r) => if preflight r then (start r,[]) else (.refused r,[])
  | .prior s => let z := PublicSquarefreeGcd.tick s; (.prior z.1,z.2)
  | .wipeG s h oldA =>
    match s.mode with
    | .done => (afterG s h oldA,[])
    | _ => let z := wipeTick s; (.wipeG z.1 h oldA,z.2)
  | .wipeA s h vacant =>
    match s.mode with
    | .done => (afterA s h vacant,[])
    | _ => let z := wipeTick s; (.wipeA z.1 h vacant,z.2)
  | .first (.emit (.ready out nextC)) w => (.last (nextDivision out w) nextC,[])
  | .first s@(.emit (.unit ..)) w => (.outside s w,[])
  | .first s w => let z := PublicQuotientLoop.tick s; (.first z.1 w,z.2)
  | .last (.emit (.ready out z)) nextC => (.ready ⟨out,z,nextC⟩,[])
  | .last s@(.emit (.unit ..)) c => (.outside s c,[])
  | .last s c => let z := PublicQuotientLoop.tick s; (.last z.1 c,z.2)
  | s@(.ready _) | s@(.refused _) | s@(.outside ..) => (s,[])

def fromRaw (p : Nat) (bs : List Bool) : State := .prior (PublicSquarefreeGcd.fromRaw p bs)


private theorem relay {A : Type} (src : A→A×List Bool) (test : A→Bool)
    (wrap next : A→State)
    (go : ∀ s, test s=false → tick (wrap s)=(wrap (src s).1,(src s).2))
    (stop : ∀ s, test s=true → tick (wrap s)=(next s,[]))
    (idle : ∀ s, test s=true → src s=(s,[]))
    (n : Nat) (s z : A) (ev : List Bool)
    (H : execute src n s=(z,ev)) (Q : test z=true) :
    ChargedSegment tick (wrap s) (next z) ev (n+1) := by
  induction n generalizing s ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩
    exact ⟨1,Nat.le_refl _,by simp only [execute.eq_2,execute.eq_1,stop _ Q,List.nil_append]⟩
  | succ n ih =>
    cases K : test s with
    | false =>
      have W := congrArg Prod.fst H
      change (execute src n (src s).1).1=z at W
      have W' : execute src n (src s).1=(z,(execute src n (src s).1).2) := Prod.ext W rfl
      obtain ⟨t,tCap,R⟩ := ih (src s).1 _ W'
      refine ⟨t+1,by omega,?_⟩
      have Y := congrArg Prod.snd H
      simp only [execute.eq_2,go s K,R]
      exact congrArg (fun e => (next z,e)) Y
    | true =>
      have absorbed : ∀ m, execute src m s=(s,[]) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,idle s K,ih,List.nil_append]
      rw [absorbed] at H
      rcases Prod.mk.inj H with ⟨rfl,rfl⟩
      exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,stop _ K,List.nil_append]⟩

private def wipeDone {A : Type} (s : Wipe A) : Bool :=
  match s.mode with | .done => true | _ => false

private theorem clearedG (xs : List PackedCell) (h : Hold) (a : WordHead) :
    ChargedSegment tick (.wipeG ⟨.begin,[],xs⟩ h a)
      (.wipeA ⟨.begin,a.past,a.rest⟩ h ⟨[],[]⟩) [] (wipeCost xs.length+1) := by
  apply relay wipeTick wipeDone (fun s => .wipeG s h a) (fun s => afterG s h a) _ _ _
    _ _ _ [] (PublicRemainderSettle.wipe_exact xs) rfl
  all_goals intro s K; rcases s with ⟨m,_,_⟩; cases m <;> first | rfl | cases K

private theorem clearedA (xs : List Bool) (h : Hold) (g : PackedHead) :
    ChargedSegment tick (.wipeA ⟨.begin,[],xs⟩ h g)
      (afterA ⟨.done,[],[]⟩ h g) [] (wipeCost xs.length+1) := by
  apply relay wipeTick wipeDone (fun s => .wipeA s h g) (fun s => afterA s h g) _ _ _
    _ _ _ [] (PublicRemainderSettle.wipe_exact xs) rfl
  all_goals intro s K; rcases s with ⟨m,_,_⟩; cases m <;> first | rfl | cases K

private def divisionDone (s : PublicQuotientLoop.State) : Bool :=
  match s with | .emit (.ready ..) | .emit (.unit ..) => true | _ => false

private def finishFirst (s : PublicQuotientLoop.State) (w : PackedHead) : State :=
  match s with
  | .emit (.ready out nextC) => .last (nextDivision out w) nextC
  | .emit (.unit ..) => .outside s w
  | _ => .first s w

private def finishLast (s : PublicQuotientLoop.State) (c : PackedHead) : State :=
  match s with
  | .emit (.ready out z) => .ready ⟨out,z,c⟩
  | .emit (.unit ..) => .outside s c
  | _ => .last s c

theorem through_first (s : PublicQuotientLoop.State) (w : PackedHead)
    (out : Saved) (q : PackedHead) (n : Nat)
    (E : execute PublicQuotientLoop.tick n s=(.emit (.ready out q),[])) :
    ChargedSegment tick (.first s w) (.last (nextDivision out w) q) [] (n+1) := by
  apply relay PublicQuotientLoop.tick divisionDone (fun z => .first z w) (fun z => finishFirst z w)
    _ _ _ n s (.emit (.ready out q)) [] E rfl
  all_goals intro z h; cases z <;> first | rfl | rename_i z; cases z <;> first | rfl | cases h

theorem through_last (s : PublicQuotientLoop.State) (c : PackedHead)
    (out : Saved) (q : PackedHead) (n : Nat)
    (E : execute PublicQuotientLoop.tick n s=(.emit (.ready out q),[])) :
    ChargedSegment tick (.last s c) (.ready ⟨out,q,c⟩) [] (n+1) := by
  apply relay PublicQuotientLoop.tick divisionDone (fun z => .last z c) (fun z => finishLast z c)
    _ _ _ n s (.emit (.ready out q)) [] E rfl
  all_goals intro z h; cases z <;> first | rfl | rename_i z; cases z <;> first | rfl | cases h

private def gcdDone (s : PublicSquarefreeGcd.State) : Bool :=
  match s with | .ready _ => true | _ => false

/-- All events of the same original gcd computation precede the
paid handoff. No new lane is mounted when that result is received. -/
theorem through_gcd (s : PublicSquarefreeGcd.State) (r : PublicSquarefreeGcd.Result)
    (ev : List Bool) (n : Nat) (E : ChargedSegment PublicSquarefreeGcd.tick s (.ready r) ev n)
    (pre : preflight r=true) :
    ChargedSegment tick (.prior s) (start r) ev (n+1) := by
  obtain ⟨j,J,E⟩ := E
  let f : PublicSquarefreeGcd.State → State := fun x => (tick (.prior x)).1
  have H := relay PublicSquarefreeGcd.tick gcdDone State.prior f
    (by intro x h; cases x <;> first | rfl | cases h)
    (by
      intro x h
      cases x <;> try (solve | cases h)
      simp only [f,tick]
      split <;> rfl)
    (by intro x h; cases x <;> first | (solve | cases h) | rfl)
    j s (.ready r) ev E rfl
  obtain ⟨k,K,R⟩ := H
  exact ⟨k,by omega,by simpa only [f,tick,pre,ite_true] using R⟩

section Field
variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicQuotientFresh.mountedWidth p

/-- The arithmetic does not inspect the parked normalized raw
polynomial. This specialization of the old recorded cut and its
resident suffix keeps that very head, rather than borrowing it as
another copy of the active dividend. -/
theorem emit_parked (C : Ports) (l : Layout) (i : Nat) (xs ys : List (ZMod p))
    (hy : ys≠[]) (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (dvd : ofDense (ys++[1]) ∣ ofDense (xs++[1])) :
    Emitted C ys (ofDense (xs++[1])) (PublicQuotientFresh.freshInlet C l i xs ys) [] :=
  (PublicQuotientFresh.emit_from_inlet_parked_bounded C l i xs ys hy hist spent dvd).forget

private theorem launch_parked (C : Ports) (l : Layout) (i : Nat) (cs ys : List (ZMod p))
    (hy : ys≠[]) (old : ZMod p) :
    let r := bankRow (p := p) C l i
    let x := bank (cs++[1])
    let g := bank (ys++[1])
    let b : WordHead := ⟨[],canonicalBits (mountedWidth p) old.val⟩
    ChargedSegment PublicQuotientLoop.tick
      (bind (.guard (PublicSquarefreeDivision.startGuard ⟨r,x,g,b⟩ blank)) ⟨[],[]⟩)
      (PublicQuotientFresh.freshInlet C l i cs ys) []
      (PublicSquarefreeDivision.guardBudget (mountedWidth p) (paddedCoefficients ys).length) := by
  dsimp only
  let r := bankRow (p := p) C l i
  let x := bank (cs++[1])
  let g := bank (ys++[1])
  let b : WordHead := ⟨[],canonicalBits (mountedWidth p) old.val⟩
  let guard := PublicSquarefreeDivision.startGuard ⟨r,x,g,b⟩ blank
  let done := PublicRemainderCycle.State.done (.ready .smaller r x g b blank)
  let run := PublicRemainderCycle.State.running (PublicRemainderCycle.body r g x (oneWord p) blank)
  have init : PublicEuclidRotation.tick (.prior done)=(guard,[]) := rfl
  obtain ⟨j,J,K⟩ := PublicEuclidRotation.rotate_launch done r x ys old 1 hy [] 0
    ⟨0,Nat.le_refl _,rfl⟩
  have G : ChargedSegment PublicEuclidRotation.tick guard (.started run) []
      (PublicEuclidRotation.rotateCost (mountedWidth p) (paddedCoefficients ys).length) := by
    cases j with
    | zero => simp [execute] at K
    | succ k =>
      have ht : k≤PublicEuclidRotation.rotateCost (mountedWidth p) (paddedCoefficients ys).length := by
        change k+1≤0+PublicEuclidRotation.rotateCost (mountedWidth p) (paddedCoefficients ys).length+1 at J
        omega
      refine ⟨k,ht,?_⟩
      have W : PublicEuclidRotation.mountedWidth p=PublicRecordedCut.mountedWidth p := rfl
      simpa only [execute.eq_2,init,List.nil_append,Prod.mk.eta,run,oneWord,bank,g,W] using K
  exact PublicQuotientFresh.lift_guard G

def owned (C : Ports) (l : Layout) (i : Nat) (ws cs ys : List (ZMod p))
    (retired : List PackedCell) (b : ZMod p) (inv : List Bool) : PublicSquarefreeGcd.Result :=
  ⟨⟨bank (ws++[1]),bank (cs++[1])⟩,
    PublicQuotientFresh.owned C l i ys retired [] ⟨[],canonicalBits (mountedWidth p) b.val⟩ inv⟩

theorem owned_preflight (C : Ports) (l : Layout) (i : Nat) (ws cs ys : List (ZMod p))
    (retired : List PackedCell) (b : ZMod p) (inv : List Bool) :
    preflight (owned C l i ws cs ys retired b inv)=true := rfl

structure Outcome (C : Ports) (Y W G : (ZMod p)[X]) (r : Result) : Prop where
  y : ∃ ys : List (ZMod p), CanonicalDense ys ∧ r.out.g=bank ys ∧ ofDense ys=Y
  z : ∃ zs : List (ZMod p), CanonicalDense zs ∧ r.z=bank zs ∧ ofDense zs=W /ₘ Y
  nextC : ∃ cs : List (ZMod p), CanonicalDense cs ∧ r.nextC=bank cs ∧ ofDense cs=G /ₘ Y
  zero : W %ₘ Y=0 ∧ G %ₘ Y=0
  remainderBlank : r.out.x=⟨[],[]⟩
  parked : r.out.row.output=C.normalized ∧ r.out.row.input=C.original ∧
    r.out.row.master=C.word ∧ r.out.row.fixed=C.fixed

def ownedCost (p wPrefix cPrefix yCells retired inverse : ℕ) : ℕ :=
  (wipeCost retired+1)+(wipeCost inverse+1)+
    ((PublicSquarefreeDivision.guardBudget (mountedWidth p) yCells+
      PublicQuotientComplete.controllerBudget p (cPrefix+1)+1)+
      (PublicQuotientComplete.controllerBudget p (wPrefix+1)+1))

/-- Exact whole first filtration arithmetic on the recovered owned
ports, with c/y first and z=w/y second. The saved actual divisor,
zero remainder lane and clean scratch are used again, rather than
re-mounted. The parked raw input is not used as either dividend. -/
theorem both_from_owned_bounded (C : Ports) (l : Layout) (i : Nat) (ws cs ys : List (ZMod p))
    (hy : ys≠[]) (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (retired : List PackedCell) (b : ZMod p) (inv : List Bool)
    (dvdC : ofDense (ys++[1]) ∣ ofDense (cs++[1]))
    (dvdW : ofDense (ys++[1]) ∣ ofDense (ws++[1])) :
    ∃ r : Result,
      ChargedSegment tick (start (owned C l i ws cs ys retired b inv)) (.ready r) []
        (ownedCost p ws.length cs.length (paddedCoefficients ys).length retired.length inv.length) ∧
      Outcome C (ofDense (ys++[1])) (ofDense (ws++[1])) (ofDense (cs++[1])) r ∧
      r.out.work = blank ∧ (ofDense (ws++[1]) /ₘ ofDense (ys++[1])).Monic ∧
      ∃ last : Terminal p, r.out=saved C ys last := by
  let r := owned C l i ws cs ys retired b inv
  let h : Hold := ⟨bankRow (p := p) C l i,bank (ys++[1]),r.answer.b,bank (ws++[1]),bank (cs++[1]),
    ⟨[],[]⟩,⟨[],[]⟩⟩
  have G := clearedG retired h ⟨[],inv⟩
  have A := clearedA inv h ⟨[],[]⟩
  let startGuard := bind (.guard (PublicSquarefreeDivision.startGuard
    ⟨bankRow (p := p) C l i,bank (cs++[1]),bank (ys++[1]),r.answer.b⟩ blank)) ⟨[],[]⟩
  have S : ChargedSegment tick (start r) (.first startGuard (bank (ws++[1]))) []
      ((wipeCost retired.length+1)+(wipeCost inv.length+1)) := G.join A
  obtain ⟨prep,hprep,P⟩ := launch_parked C l i cs ys hy b
  obtain ⟨lastC,outC,nC,hC,E,canC,_,valC,_,zeroC⟩ :=
    PublicQuotientFresh.emit_from_inlet_parked_bounded C l i cs ys hy hist spent dvdC
  have EC : execute PublicQuotientLoop.tick (prep+nC) startGuard=(.emit (.ready (saved C ys lastC) (bank outC)),[]) := by
    simp only [execute_add,startGuard,r,owned,PublicQuotientFresh.owned,P,E,List.nil_append]
  have F := through_first _ (bank (ws++[1])) (saved C ys lastC) (bank outC) _ EC
  obtain ⟨lastW,outW,nW,hW,Q,canW,_,valW,monW,zeroW⟩ :=
    PublicQuotientFresh.emit_from_inlet_parked_bounded C lastC.layout lastC.pos ws ys hy hist spent dvdW
  have KW : execute PublicQuotientLoop.tick nW (nextDivision (saved C ys lastC) (bank (ws++[1])))=
      (.emit (.ready (saved C ys lastW) (bank outW)),[]) := Q
  have L := through_last _ (bank outC) (saved C ys lastW) (bank outW) nW KW
  obtain ⟨m,hm,M⟩ := S.join (F.join L)
  have cap := Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add hprep hC) 1) (Nat.add_le_add_right hW 1)
  have bound : m≤ownedCost p ws.length cs.length (paddedCoefficients ys).length retired.length inv.length :=
    hm.trans (Nat.add_le_add_left cap _)
  refine ⟨_,⟨m,bound,by simpa only [List.nil_append] using M⟩,?_⟩
  refine ⟨⟨⟨ys++[1],PublicHigherDerivativeTrim.canonical_kept ys 1 one_ne_zero,rfl,rfl⟩,
    ⟨outW,canW,rfl,valW⟩,⟨outC,canC,rfl,valC⟩,
    ⟨zeroW,zeroC⟩,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,lastW,rfl⟩
  rwa [← valW]


/-- Exact whole first filtration arithmetic on the recovered owned
ports, with c/y first and z=w/y second. The saved actual divisor,
zero remainder lane and clean scratch are used again, rather than
re-mounted. The parked raw input is not used as either dividend. -/
theorem both_from_owned (C : Ports) (l : Layout) (i : Nat) (ws cs ys : List (ZMod p))
    (hy : ys≠[]) (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (retired : List PackedCell) (b : ZMod p) (inv : List Bool)
    (dvdC : ofDense (ys++[1]) ∣ ofDense (cs++[1]))
    (dvdW : ofDense (ys++[1]) ∣ ofDense (ws++[1])) :
    ∃ (r : Result) (n : Nat),
      ChargedSegment tick (start (owned C l i ws cs ys retired b inv)) (.ready r) [] n ∧
      Outcome C (ofDense (ys++[1])) (ofDense (ws++[1])) (ofDense (cs++[1])) r := by
  obtain ⟨r,H,E,_,_⟩ := both_from_owned_bounded C l i ws cs ys hy hist spent retired b inv dvdC dvdW
  exact ⟨r,_,H,E⟩

/-- The nonunit finish exposes the same existing exact physical
ownership used by the normalizer's divisor theorem. This refines, but
does not reinterpret, the weaker polynomial-only gcd Outcome. -/
theorem gcd_owned_metered {s : PublicEuclidChain.State} {span : Nat} {R G : (ZMod p)[X]}
    (C : Ports) (ws cs : List (ZMod p))
    (E : PublicEuclidChain.Receipt span s C.word C.fixed C.original C.normalized R G)
    (auth : PublicEuclidMonic.Spent p C.fixed)
    (nonunit : normalize (EuclideanDomain.gcd R G)≠1) :
    ∃ (l : Layout) (i : Nat) (ys : List (ZMod p)) (retired : List PackedCell)
      (b : ZMod p) (e inv ev : List Bool),
      C.fixed.spentExponent=⟨e.reverse,[]⟩ ∧ retired.length=(ys.length+1)*(mountedWidth p+1) ∧
      inv.length=mountedWidth p ∧ ys≠[] ∧ ofDense (ys++[1])=normalize (EuclideanDomain.gcd R G) ∧
      ChargedSegment PublicSquarefreeGcd.tick
        (.run (.prior s) ⟨bank (ws++[1]),bank (cs++[1])⟩)
        (.ready (owned C l i ws cs ys retired b inv)) ev
        (E.budget+1+PublicEuclidMonic.divisorCost p (ys.length+1) e+1) := by
  have Run : ChargedSegment PublicEuclidChain.tick s (.done E.stop) [] E.budget :=
    ⟨E.budget,Nat.le_refl _,E.at_budget⟩
  have H := E.physical
  have Y := E.gcd
  generalize sameStop : E.stop = stop at Run H
  generalize sameValue : E.value = V at H Y
  cases H with
  | divisor l old gs b pos nb =>
    obtain ⟨e,he,_,power⟩ := auth
    obtain ⟨L,i,ev,A⟩ := PublicEuclidMonic.divisor_actual l old C.word C.original C.normalized C.fixed
      e he power (gs++[b]) b nb
    let ys := gs.map (· * b⁻¹)
    have yspos : ys≠[] := by simpa [ys] using pos
    have V : (gs++[b]).map (· * b⁻¹)=ys++[1] := by
      simp only [ys,List.map_append,List.map_cons,List.map_nil,mul_inv_cancel₀ nb]
    have AA : ChargedSegment PublicEuclidMonic.tick
        (PublicEuclidMonic.admit (.divisor (bankRow (p := p) C l old) (bank (gs++[b])) ⟨[],[]⟩
          ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank))
        (.ready (owned C L i ws cs ys (paddedCoefficients (gs++[b])) b
          (canonicalBits (mountedWidth p) (b⁻¹).val)).answer)
        ev (PublicEuclidMonic.divisorCost p (gs++[b]).length e) := by
      have W : PublicEuclidMonic.mountedWidth p=PublicRecordedCut.mountedWidth p := rfl
      simpa only [W,V,owned,PublicQuotientFresh.owned,bankRow,bank,mountedWidth,PublicQuotientFresh.mountedWidth] using A
    have B := PublicEuclidMonic.throughChain Run
    let oldHeads : PublicSquarefreeGcd.Masters := ⟨bank (ws++[1]),bank (cs++[1])⟩
    have Z := PublicSquarefreeGcd.through_monic (.prior s) oldHeads
      (owned C L i ws cs ys (paddedCoefficients (gs++[b])) b (canonicalBits (mountedWidth p) (b⁻¹).val)).answer
      ev (E.budget+1+PublicEuclidMonic.divisorCost p (gs++[b]).length e)
      (by simpa only [List.nil_append] using B.join AA)
    have value : ofDense (ys++[1])=normalize (EuclideanDomain.gcd R G) := by
      rw [← V,PublicEuclidMonic.normalized_dense gs b nb,Y]
    have sz : (paddedCoefficients (gs++[b])).length=(ys.length+1)*(mountedWidth p+1) := by
      rw [PublicRemainderFinite.paddedSpan]
      simp only [ys,List.length_map,List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
      rfl
    refine ⟨L,i,ys,paddedCoefficients (gs++[b]),b,e,canonicalBits (mountedWidth p) (b⁻¹).val,
      ev,he,sz,canonicalBits_length _ _,yspos,value,?_⟩
    simpa only [ys,List.length_map,List.length_append,List.length_cons,List.length_nil,Nat.zero_add,owned,oldHeads] using Z
  | unit l old oldG b a ha =>
    have U : IsUnit (Polynomial.C a : (ZMod p)[X]) := (isUnit_iff_ne_zero.mpr ha).map Polynomial.C
    exact (nonunit (Y.symm.trans (normalize_eq_one.mpr U))).elim

theorem gcd_owned {s : PublicEuclidChain.State} {span : Nat} {R G : (ZMod p)[X]}
    (C : Ports) (ws cs : List (ZMod p))
    (E : PublicEuclidChain.Receipt span s C.word C.fixed C.original C.normalized R G)
    (auth : PublicEuclidMonic.Spent p C.fixed)
    (nonunit : normalize (EuclideanDomain.gcd R G)≠1) :
    ∃ (l : Layout) (i : Nat) (ys : List (ZMod p)) (retired : List PackedCell)
      (b : ZMod p) (inv ev : List Bool) (n : Nat),
      ys≠[] ∧ ofDense (ys++[1])=normalize (EuclideanDomain.gcd R G) ∧
      ChargedSegment PublicSquarefreeGcd.tick
        (.run (.prior s) ⟨bank (ws++[1]),bank (cs++[1])⟩)
        (.ready (owned C l i ws cs ys retired b inv)) ev n := by
  obtain ⟨l,i,ys,retired,b,e,inv,ev,_,_,_,hy,Y,H⟩ := gcd_owned_metered C ws cs E auth nonunit
  exact ⟨l,i,ys,retired,b,inv,ev,_,hy,Y,H⟩

/-- Starting on the actual inner Euclid chain used by the general
mounted gcd route, compute y and both exact first quotients. The
order certificate only accounts for the two physically compared
masters; no extra polynomial or arithmetic answer is an input. -/
theorem both_after_chain {s : PublicEuclidChain.State} {span : Nat} {R G : (ZMod p)[X]}
    (C : Ports) (ws cs : List (ZMod p))
    (E : PublicEuclidChain.Receipt span s C.word C.fixed C.original C.normalized R G)
    (auth : PublicEuclidMonic.Spent p C.fixed)
    (same : normalize (EuclideanDomain.gcd R G)=
      normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
    (nonunit : normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1])))≠1) :
    ∃ (r : Result) (ev : List Bool) (n : Nat),
      ChargedSegment tick (.prior (.run (.prior s) ⟨bank (ws++[1]),bank (cs++[1])⟩)) (.ready r) ev n ∧
      Outcome C (normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))))
        (ofDense (ws++[1])) (ofDense (cs++[1])) r := by
  have nu : normalize (EuclideanDomain.gcd R G)≠1 := same ▸ nonunit
  obtain ⟨l,i,ys,retired,b,inv,ev,n,pos,Y,ownedRun⟩ := gcd_owned C ws cs E auth nu
  have g : ofDense (ys++[1])=normalize (EuclideanDomain.gcd (ofDense (ws++[1])) (ofDense (cs++[1]))) :=
    Y.trans same
  have dvdW : ofDense (ys++[1]) ∣ ofDense (ws++[1]) := by
    rw [g,normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_left _ _
  have dvdC : ofDense (ys++[1]) ∣ ofDense (cs++[1]) := by
    rw [g,normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_right _ _
  obtain ⟨e,he,_,_⟩ := auth
  have T := through_gcd _ _ _ _ ownedRun (owned_preflight C l i ws cs ys retired b inv)
  obtain ⟨r,k,Q,P⟩ := both_from_owned C l i ws cs ys pos e.reverse he retired b inv dvdC dvdW
  rw [g] at P
  exact ⟨r,ev,_,by simpa only [List.append_nil] using T.join Q,P⟩


private theorem lift_gcd_active {a z : PublicSquarefreeGcd.State} {n : Nat} {ev : List Bool}
    (E : execute PublicSquarefreeGcd.tick n a=(z,ev)) (Q : gcdDone z=false) :
    execute tick n (.prior a)=(.prior z,ev) := by
  induction n generalizing a ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at E
    rcases E with ⟨rfl,rfl⟩
    rfl
  | succ n ih =>
    have K : gcdDone a=false := by
      cases L : gcdDone a with
      | false => rfl
      | true =>
        have I : PublicSquarefreeGcd.tick a=(a,[]) := by
          cases a <;> first | rfl | cases L
        have idle (m : Nat) : execute PublicSquarefreeGcd.tick m a=(a,[]) := by
          induction m with
          | zero => rfl
          | succ m hm => simp only [execute.eq_2,I,hm,List.nil_append]
        have J : a=z := congrArg Prod.fst ((idle (n+1)).symm.trans E)
        rw [J,Q] at L
        contradiction
    have X : (execute PublicSquarefreeGcd.tick n (PublicSquarefreeGcd.tick a).1).1=z :=
      congrArg Prod.fst E
    have Y : (PublicSquarefreeGcd.tick a).2++
        (execute PublicSquarefreeGcd.tick n (PublicSquarefreeGcd.tick a).1).2=ev :=
      congrArg Prod.snd E
    have A : tick (.prior a)=(.prior (PublicSquarefreeGcd.tick a).1,(PublicSquarefreeGcd.tick a).2) := by
      cases a <;> first | rfl | cases K
    have H := ih (Prod.ext X rfl)
    rw [execute.eq_2,A]
    dsimp only
    rw [H,Y]

open PublicQuotientRaw (normPrefix raw normalized wantGcd)

/-- On the original admitted raw path, the actual inner monic
nonunit gcd is followed by both exact first-filtration quotients.
The original typed admission identifies the same spent exponent,
original master lanes, and the same arithmetic clock throughout.
The unit-y route and later filtration iterations are not claimed. -/
theorem from_raw (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (hn : 2≤pre.length)
    (deriv : 0<(normalized pre a).derivative.natDegree)
    (nonunit : wantGcd (normalized pre a)≠1)
    (nonunitY :
      let F := ofDense (normPrefix pre a++[1])
      let d := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense (normPrefix pre a))
      normalize (EuclideanDomain.gcd d.w d.c)≠1) :
    let F := ofDense (normPrefix pre a++[1])
    let d := squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense (normPrefix pre a))
    ∃ (C : Ports) (r : Result) (ev : List Bool) (n : Nat),
      ChargedSegment tick (fromRaw p (raw pre a)) (.ready r) ev n ∧
      Outcome C (normalize (EuclideanDomain.gcd d.w d.c)) d.w d.c r := by
  dsimp only at nonunitY ⊢
  obtain ⟨A⟩ := PublicSquarefreeGcd.from_raw_admission pre a ha hn deriv nonunit
  have K : normalize (EuclideanDomain.gcd (ofDense (A.ws++[1])) (ofDense (A.cs++[1])))≠1 := by
    rwa [A.w_eq,A.c_eq]
  have stored := congrArg₂ (fun W G : (ZMod p)[X] => normalize (EuclideanDomain.gcd W G)) A.w_eq A.c_eq
  have eq := A.gcd_eq.trans stored.symm
  obtain ⟨r,post,k,E,H⟩ := both_after_chain A.ports A.ws A.cs A.receipt A.auth eq K
  obtain ⟨n,N,V⟩ := A.launch
  have I : ChargedSegment tick (.prior (PublicSquarefreeGcd.fromRaw p (raw pre a)))
      (.prior (.run (.prior A.chain) ⟨bank (A.ws++[1]),bank (A.cs++[1])⟩)) A.events A.cost :=
    ⟨n,N,lift_gcd_active V rfl⟩
  rw [A.w_eq,A.c_eq] at H
  exact ⟨A.ports,r,A.events++post,A.cost+k,I.join E,H⟩

/-- Literal rewound outputs are exactly the three inputs to the
semantic first filtration update. The two reconstruction identities
come from the authenticated zero remainders, not from a new solve. -/
theorem read_first_action {C : Ports} {W G Y : (ZMod p)[X]} {r : Result}
    (H : Outcome C Y W G r) :
    ∃ (dy dz dc : Nat),
      readPadded r.out.g.rest=some (dy,Y) ∧
      readPadded r.z.rest=some (dz,W /ₘ Y) ∧
      readPadded r.nextC.rest=some (dc,G /ₘ Y) ∧
      Y*(W /ₘ Y)=W ∧ Y*(G /ₘ Y)=G := by
  obtain ⟨ys,Yc,Yh,Yv⟩ := H.y
  obtain ⟨zs,Zc,Zh,Zv⟩ := H.z
  obtain ⟨cs,Cc,Ch,Cv⟩ := H.nextC
  refine ⟨ys.length-1,zs.length-1,cs.length-1,?_,?_,?_,?_,?_⟩
  · rw [Yh,bank,readPadded_padded _ Yc,Yv]
  · rw [Zh,bank,readPadded_padded _ Zc,Zv]
  · rw [Ch,bank,readPadded_padded _ Cc,Cv]
  · simpa only [H.zero.1,zero_add] using modByMonic_add_div W Y
  · simpa only [H.zero.2,zero_add] using modByMonic_add_div G Y

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeFirstQuotients
