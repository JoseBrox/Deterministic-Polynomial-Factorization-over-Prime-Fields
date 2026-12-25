import FactorizationAlgebra.PublicQuotientComplete

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientFresh

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row Fixed)
open PublicEuclidMonic (Returned)
open PublicRemainderSecond (HoldDiff blank)
open ConductorLiveAccumulation (Layout)
open PublicQuotientComplete (Ports Cursor Terminal Frontier bankRow bank oneWord saved gap)
set_option maxHeartbeats 1500000

abbrev D := PublicSquarefreeDivision.State
abbrev R := PublicQuotientResident.State
abbrev S := PublicQuotientLoop.State

def fresh (s : D) : S := .run (.first (.prior s ⟨[],[]⟩))
def looking (s : D) (q : PackedHead) : S := .run (.looking s q)

private theorem next {S' : Type} {step : S' → S' × List Bool} {s z t : S'}
    {a b : List Bool} (T : step s=(z,a)) (n : Nat) (E : execute step n z=(t,b)) :
    execute step (n+1) s=(t,a++b) := by simp only [execute.eq_2,T,E]

/-- Lift an original finite execution until its real stopped stage,
preserving the carried tape and adding its actual handoff switch. -/
private theorem cross {A B C : Type} (src : A → A × List Bool) (dst : B → B × List Bool)
    (test : A → Option C) (start : A → B) (finish : C → B) (ok : A → Prop)
    (advance : ∀ a, ok a → test a=none → dst (start a)=(start (src a).1,(src a).2))
    (preserve : ∀ a, ok a → test a=none → ok (src a).1)
    (stop : ∀ a c, test a=some c → dst (start a)=(finish c,[]))
    (idle : ∀ a c, test a=some c → src a=(a,[]))
    {a z : A} {c : C} {n : Nat} {ev : List Bool}
    (H : ChargedSegment src a z ev n) (Q : test z=some c) (K : ok a) :
    ChargedSegment dst (start a) (finish c) ev (n+1) := by
  obtain ⟨j,hj,H⟩ := H
  have E : ∃ k≤j+1, execute dst k (start a)=(finish c,ev) := by
    induction j generalizing a ev with
    | zero =>
      simp only [execute.eq_1,Prod.mk.injEq] at H
      rcases H with ⟨rfl,rfl⟩
      exact ⟨1,by omega,next (stop _ _ Q) 0 rfl⟩
    | succ j ih =>
      cases L : test a with
      | none =>
        have X : (execute src j (src a).1).1=z := congrArg Prod.fst H
        have Y : (src a).2++(execute src j (src a).1).2=ev := congrArg Prod.snd H
        obtain ⟨k,bk,P⟩ := ih (a := (src a).1) (ev := (execute src j (src a).1).2)
          (preserve a K L) (by omega) (Prod.ext X rfl)
        rw [← Y]
        exact ⟨k+1,by omega,next (advance a K L) k P⟩
      | some v =>
        have alone : ∀ k, execute src k a=(a,[]) := by
          intro k
          induction k with
          | zero => rfl
          | succ k h => exact next (idle a v L) k h
        rw [alone] at H
        have X : a=z := congrArg Prod.fst H
        have Y : []=ev := congrArg Prod.snd H
        cases X
        rw [← Y]
        exact ⟨1,by omega,next (stop _ _ Q) 0 rfl⟩
  obtain ⟨k,B,H'⟩ := E
  exact ⟨k,by omega,H'⟩

private def prelude : D → Bool
  | .prior .. | .copy .. | .clearG .. | .clearX .. | .clearA .. | .guard .. => true
  | _ => false

private theorem left_prelude (s : D) (h : prelude s=false) :
    prelude (PublicSquarefreeDivision.tick s).1=false := by
  cases s <;> first | rfl | simp [prelude] at h
  rename_i a
  cases a <;> rfl

private theorem left_run (s : D) (h : prelude s=false) (n : Nat) :
    prelude (execute PublicSquarefreeDivision.tick n s).1=false := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih _ (left_prelude _ h)

theorem lift_preparation {s z : D} {n : Nat} {ev : List Bool}
    (H : execute PublicSquarefreeDivision.tick n s=(z,ev)) (K : prelude z=true) :
    execute PublicQuotientLoop.tick n (fresh s)=(fresh z,ev) := by
  induction n generalizing s ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩
    rfl
  | succ n ih =>
    have A : prelude s=true := by
      cases L : prelude s with
      | false =>
        have N := left_run s L (n+1)
        rw [H,K] at N
        contradiction
      | true => rfl
    have X : (execute PublicSquarefreeDivision.tick n (PublicSquarefreeDivision.tick s).1).1=z :=
      congrArg Prod.fst H
    have Y : (PublicSquarefreeDivision.tick s).2++
        (execute PublicSquarefreeDivision.tick n (PublicSquarefreeDivision.tick s).1).2=ev :=
      congrArg Prod.snd H
    have B : PublicQuotientLoop.tick (fresh s)=
        (fresh (PublicSquarefreeDivision.tick s).1,(PublicSquarefreeDivision.tick s).2) := by
      cases s <;> first | rfl | simp [prelude] at A
    rw [← Y]
    exact next B n (ih (Prod.ext X rfl))

private def guardStop : PublicEuclidRotation.State → Option D
  | .started s => some (.divide s)
  | .singleton r x c b w => some (.singleton r x c b w)
  | s@(.invalid ..) | s@(.bypass _) => some (.badGuard s)
  | _ => none

theorem lift_guard {s : PublicEuclidRotation.State} {z : PublicRemainderCycle.State}
    {n : Nat} {ev : List Bool}
    (H : ChargedSegment PublicEuclidRotation.tick s (.started z) ev n) :
    ChargedSegment PublicQuotientLoop.tick (fresh (.guard s)) (fresh (.divide z)) ev (n+1) := by
  apply cross PublicEuclidRotation.tick PublicQuotientLoop.tick guardStop (fun s => fresh (.guard s))
    fresh (fun _ => True) _ _ _ _ H rfl trivial
  · intro s _ T
    cases s <;> first | rfl | simp [guardStop] at T
  · intros; trivial
  · intro s d T
    cases s <;> simp only [guardStop,reduceCtorEq,Option.some.injEq] at T
    all_goals subst d; rfl
  · intro s d T
    cases s <;> first | rfl | simp [guardStop] at T

private def late : R → Bool
  | .walking .. | .recording .. | .join0 .. | .join1 .. | .resume .. | .settled .. => true
  | _ => false

private theorem late_step (s : R) (h : late s=true) :
    late (PublicQuotientResident.tick s).1=true := by
  cases s <;> first | rfl | simp [late] at h
  · simp only [PublicQuotientResident.tick]
    split <;> rfl
  · simp only [PublicQuotientResident.tick]
    split <;> rfl
  · rename_i d q
    cases d <;> rfl

private theorem late_run (s : R) (h : late s=true) (k : Nat) :
    late (execute PublicQuotientResident.tick k s).1=true := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih _ (late_step _ h)

/-- A measured original looking-to-looking execution cannot have
intercepted a watch early: the resident machine never reenters
looking after that interception without the outer loop route. -/
theorem lift_first_prefix {s z : D} {q : PackedHead} {n : Nat} {ev : List Bool}
    (H : execute PublicQuotientResident.tick n (.looking s q)=(.looking z q,ev))
    (endWatch : (PublicQuotientFirst.watch z).isSome=true) :
    execute PublicQuotientLoop.tick n (fresh s)=(fresh z,ev) := by
  induction n generalizing s ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq,PublicQuotientResident.State.looking.injEq,and_true] at H
    rcases H with ⟨rfl,rfl⟩
    rfl
  | succ n ih =>
    have W : PublicQuotientFirst.watch s=none := by
      cases K : PublicQuotientFirst.watch s with
      | none => rfl
      | some a =>
        have L : late (PublicQuotientResident.tick (.looking s q)).1=true := by
          rcases a with ⟨a,r,k,h⟩
          simp [PublicQuotientResident.tick,K,late]
        have N := late_run _ L n
        have E : (execute PublicQuotientResident.tick n
            (PublicQuotientResident.tick (.looking s q)).1).1=.looking z q := congrArg Prod.fst H
        rw [E] at N
        contradiction
    simp only [execute.eq_2,PublicQuotientResident.tick,W] at H
    have X := congrArg Prod.fst H
    have Y : (PublicSquarefreeDivision.tick s).2++
        (execute PublicQuotientResident.tick n (.looking (PublicSquarefreeDivision.tick s).1 q)).2=ev :=
      congrArg Prod.snd H
    have B : PublicQuotientLoop.tick (fresh s)=
        (fresh (PublicSquarefreeDivision.tick s).1,(PublicSquarefreeDivision.tick s).2) := by
      cases s <;> (simp [fresh,PublicQuotientLoop.tick,PublicQuotientLoop.route,
        PublicQuotientResident.tick,PublicQuotientResident.firstDone,PublicQuotientFirst.tick,W])
      rename_i r x c b w
      let v : R := .looking (.singleton r x c b w) q
      have stable : ∀ k, execute PublicQuotientResident.tick k v=(v,[]) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => exact next (s := v) (z := v) rfl k ih
      have J : v=.looking z q := by
        change (execute PublicQuotientResident.tick n v).1=.looking z q at X
        simpa only [stable] using X
      have E : (.singleton r x c b w : D)=z :=
        (PublicQuotientResident.State.looking.inj J).1
      rw [← E] at endWatch
      contradiction
    rw [← Y]
    exact next B n (ih (Prod.ext X rfl))

private def postSecond : PublicRemainderSecond.State → Bool
  | .difference (.aligning ..) _ => false
  | .difference _ _ | .copy .. | .ready .. | .other .. => true
  | _ => false

private theorem postSecond_step (s : PublicRemainderSecond.State) (H : postSecond s=true) :
    postSecond (PublicRemainderSecond.tick s).1=true := by
  cases s with
  | difference d h =>
    cases d with
    | aligning => contradiction
    | next x => rcases x with ⟨⟨xp,xr⟩,⟨gp,gr⟩,r,k⟩; cases xr <;> cases gr <;> rfl
    | difference x => rcases x with ⟨mode,x,g,r,k⟩; cases mode <;> rfl
    | rewindTarget x => rcases x with ⟨⟨xp,xr⟩,g,r,k⟩; cases xp <;> rfl
    | rewindDivisor x => rcases x with ⟨t,⟨gp,gr⟩,r,k⟩; cases gp <;> rfl
    | done x => rfl
    | bad x => rfl
  | copy c r g u b a => rcases c with ⟨mode,aux,current⟩; cases mode <;> rfl
  | _ => first | rfl | contradiction

private def post : PublicRemainderSettle.State → Bool
  | .prior s => postSecond s
  | _ => true

private theorem post_step (s : PublicRemainderSettle.State) (H : post s=true) :
    post (PublicRemainderSettle.tick s).1=true := by
  cases s with
  | prior a =>
    have K := postSecond_step a H
    cases a <;> exact K
  | wipePacked a h c => rcases a with ⟨mode,l,r⟩; cases mode <;> rfl
  | wipeWord a h c => rcases a with ⟨mode,l,r⟩; cases mode <;> rfl
  | finishing a w => cases a <;> rfl
  | _ => rfl

private theorem post_no_watch (s : PublicRemainderSettle.State) (H : post s=true) :
    PublicQuotientFirst.watch (.divide (.running s))=none := by
  cases s with
  | prior a =>
    cases a with
    | difference d h => cases d <;> first | rfl | contradiction
    | _ => rfl
  | _ => rfl

/-- After the fresh writer has joined the original difference, the
post-alignment and cleanup phases cannot reopen the watch. The true
exit switch is executed in looking mode, not a fictional resume. -/
theorem lift_settlement {s z : PublicRemainderSettle.State} {b : PublicRemainderCycle.State}
    {n : Nat} {ev : List Bool} (q : PackedHead)
    (H : ChargedSegment PublicRemainderSettle.tick s z ev n)
    (Q : PublicRemainderCycle.exit z=some b) (K : post s=true) :
    ChargedSegment PublicQuotientLoop.tick (looking (.divide (.running s)) q) (looking (.divide b) q) ev (n+1) := by
  apply cross PublicRemainderSettle.tick PublicQuotientLoop.tick PublicRemainderCycle.exit
    (fun s => looking (.divide (.running s)) q) (fun d => looking (.divide d) q)
    (fun s => post s=true) _ _ _ _ H Q K
  · intro s P E
    have N := post_no_watch s P
    simp [looking,PublicQuotientLoop.tick,PublicQuotientLoop.route,PublicQuotientResident.tick,
      N,PublicSquarefreeDivision.tick,PublicRemainderCycle.tick,E]
  · intro s P _
    exact post_step s P
  · intro s d E
    have W : PublicQuotientFirst.watch (.divide (.running s))=none := by
      cases s <;> first | rfl | simp [PublicRemainderCycle.exit] at E
    simp [looking,PublicQuotientLoop.tick,PublicQuotientLoop.route,PublicQuotientResident.tick,
      W,PublicSquarefreeDivision.tick,PublicRemainderCycle.tick,E]
  · intro s d E
    cases s <;> first | rfl | simp [PublicRemainderCycle.exit] at E

private def firstExit : PublicQuotientFirst.State → Option S
  | .rejoined z q => some (looking z q)
  | .prior (.singleton r x c b w) q => some (.emit (.unit ⟨r,c,x,b,w⟩ q))
  | _ => none

theorem lift_fresh_write {s : PublicQuotientFirst.State} {z : D} {q : PackedHead} {n : Nat}
    (A : ChargedSegment PublicQuotientFirst.tick s (.rejoined z q) [] n) :
    ChargedSegment PublicQuotientLoop.tick (.run (.first s)) (looking z q) [] (n+1) := by
  apply cross PublicQuotientFirst.tick PublicQuotientLoop.tick firstExit (fun s => .run (.first s))
    id (fun _ => True) _ _ _ _ A rfl trivial
  · intro s _ H
    cases s <;> first | rfl | simp [firstExit] at H
    rename_i d q
    cases d <;> first | rfl | simp at H
  · intros; trivial
  · intro s z H
    cases s <;> simp only [firstExit,reduceCtorEq,Option.some.injEq] at H
    · rename_i d q
      cases d <;> simp only [reduceCtorEq,Option.some.injEq] at H
      subst z
      rfl
    · subst z
      rfl
  · intro s z H
    cases s <;> first | rfl | simp [firstExit] at H
    rename_i d q
    cases d <;> first | rfl | simp at H

section Field
variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicRecordedCut.mountedWidth p

private theorem padded_cons (a : ZMod p) (xs : List (ZMod p)) :
    paddedCoefficients (a::xs)=packet (canonicalBits (mountedWidth p) a.val)++paddedCoefficients xs := by
  change packet (rawWord a++[false])++paddedCoefficients xs=_
  rw [PublicNonmonicPowerIngress.padded_word]
  rfl

omit [Fact (Nat.Prime p)] in
private theorem padded_append (xs ys : List (ZMod p)) :
    paddedCoefficients (xs++ys)=paddedCoefficients xs++paddedCoefficients ys := by
  simp only [paddedCoefficients,framedWords,List.map_append,List.flatMap_append]

private theorem padded_length (xs : List (ZMod p)) :
    (paddedCoefficients xs).length=xs.length*(mountedWidth p+1) := by
  induction xs with
  | nil => simp [paddedCoefficients,framedWords]
  | cons c cs ih =>
    rw [padded_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
    simp only [packet,List.length_append,List.length_map,canonicalBits_length,List.length_cons,List.length_nil]
    omega

private theorem zero_bits (n : Nat) : canonicalBits n 0=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [canonicalBits,encode,List.map_cons,List.replicate_succ,List.cons.injEq]
    exact ⟨rfl,ih⟩

private theorem zero_word (a : ZMod p) :
    PublicQuotientFirst.skeleton (packet (canonicalBits (mountedWidth p) a.val))=
    packet (canonicalBits (mountedWidth p) (0 : ZMod p).val) := by
  change PublicQuotientFirst.Record.zeroWord (canonicalBits (mountedWidth p) a.val)=_
  rw [PublicQuotientFirst.Record.zeroWord_shape,canonicalBits_length,ZMod.val_zero,zero_bits]
  simp [packet,List.map_replicate]

/-- The recorder's shape-only image consists of actual padded zero
rows, one for each physically encountered source coefficient. -/
theorem skeleton_padded (xs : List (ZMod p)) :
    PublicQuotientFirst.skeleton (paddedCoefficients xs)=
      paddedCoefficients (List.replicate xs.length (0 : ZMod p)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [padded_cons,List.length_cons,List.replicate_succ,padded_cons]
    rw [show ∀ x y, PublicQuotientFirst.skeleton (x++y)=
      PublicQuotientFirst.skeleton x++PublicQuotientFirst.skeleton y from
      fun _ _ => List.map_append]
    rw [zero_word,ih]

private theorem top_degree (xs : List (ZMod p)) (a : ZMod p) (ha : a≠0) :
    (ofDense (xs++[a])).natDegree=xs.length := by
  rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept xs a ha)]
  simp

def firstRows (p j k : Nat) : List (ZMod p) :=
  List.replicate j 0++1::List.replicate k 0

/-- The first genuinely recorded leading one is at the physical
shift. Proof subtraction below uses this, not a division callback. -/
theorem firstRows_value (j k : Nat) : ofDense (firstRows p j k)=X^j := by
  rw [firstRows,PublicQuotientLoop.replace_zero,List.length_replicate,map_one,one_mul]
  have Z : ofDense ((List.replicate j 0 : List (ZMod p))++0::List.replicate k 0)=0 := by
    ext i
    change ((List.replicate j 0 : List (ZMod p))++0::List.replicate k 0)[i]?.getD 0=0
    rw [← List.replicate_succ,← List.replicate_add,List.getElem?_replicate]
    split <;> rfl
  rw [Z,zero_add]

def active (C : Ports) (gs : List (ZMod p)) (s : Cursor p) : S :=
  looking (.divide (.upstream (.ready .again (bankRow (p := p) C s.layout s.pos)
    (bank (gs++[1])) (bank (s.pre++[s.top])) (oneWord p) blank))) (bank s.q)

def oldZero (C : Ports) (gs : List (ZMod p)) (s : Terminal p) : S :=
  let v := saved C gs s
  looking (.divide (.done (.zero v.row v.g v.x v.b v.work))) (bank s.q)

def freshInlet (C : Ports) (l : Layout) (i : Nat) (fs gs : List (ZMod p)) : S :=
  fresh (.divide (.running (PublicRemainderCycle.body (bankRow (p := p) C l i) (bank (gs++[1]))
    (bank (fs++[1])) (oneWord p) blank)))


/-- The newly blank lane first meets the real CR of the original
monic division. Its leading one is physically captured and written.
The original subtraction and cleanup then either establish the
actual resident frontier or reach true zero with the same lane. -/
theorem first_cut_bounded (C : Ports) (l : Layout) (i : Nat) (fs gs : List (ZMod p))
    (hgs : gs≠[]) (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (dvd : ofDense (gs++[1]) ∣ ofDense (fs++[1])) :
    let F := ofDense (fs++[1])
    let G := ofDense (gs++[1])
    let q0 := firstRows p (F.natDegree-G.natDegree) gs.length
    ∃ t≤PublicRecordedCut.recordedPassBudget p (fs.length+1),
      (∃ (z : Terminal p), z.q=q0 ∧
        execute PublicQuotientLoop.tick t (freshInlet C l i fs gs)=(oldZero C gs z,[]) ∧
        F=G*ofDense z.q) ∨
      (∃ (s : Cursor p), s.q=q0 ∧ gap gs s<F.natDegree-G.natDegree ∧
        execute PublicQuotientLoop.tick t (freshInlet C l i fs gs)=(active C gs s,[]) ∧
        Frontier gs F s) := by
  dsimp only
  let F' := ofDense (fs++[1])
  let G := ofDense (gs++[1])
  let w := mountedWidth p
  let r := bankRow (p := p) C l i
  let g := bank (gs++[1])
  let x := bank (fs++[1])
  let b := oneWord p
  let D0 : D := .divide (.running (PublicRemainderCycle.body r g x b blank))
  have FM : F'.Monic := PublicSquarefreeDivision.monic_dense fs
  have GM : G.Monic := PublicSquarefreeDivision.monic_dense gs
  have ge : G.natDegree≤F'.natDegree := GM.natDegree_le_of_dvd FM.ne_zero dvd
  have pos : 0<F'.natDegree := by
    have H := List.length_pos_iff.mpr hgs
    have J : G.natDegree=gs.length := top_degree _ _ one_ne_zero
    omega
  obtain ⟨lo,hi,splitF,span⟩ := PublicRemainderCycle.nextSplit fs gs (1 : ZMod p) 1
    one_ne_zero one_ne_zero (not_lt.mpr ge)
  have frows : lo++(hi++[(1 : ZMod p)])=fs++[1] := by rw [← List.append_assoc,← splitF]
  let early := paddedCoefficients lo
  let high := paddedCoefficients (hi++[(1 : ZMod p)])
  let ds := paddedCoefficients (gs++[(1 : ZMod p)])
  let q0 := firstRows p lo.length gs.length
  have xEq : x=⟨[],early++high⟩ := by
    change bank (fs++[1])=_
    rw [← frows]
    simp only [bank,padded_append,early,high]
  have target : lo.length=F'.natDegree-G.natDegree := by
    rw [show F'.natDegree=fs.length from top_degree _ _ one_ne_zero,
        show G.natDegree=gs.length from top_degree _ _ one_ne_zero]
    rw [splitF,List.length_append,span,Nat.add_sub_cancel]
  have rowSpan : (hi++[(1 : ZMod p)]).length=(gs++[(1 : ZMod p)]).length := by simp [span]
  have aligned : high.length=ds.length := by
    simpa only [high,ds,padded_length] using (congrArg (· * (mountedWidth p+1)) rowSpan)
  have Hp : high≠[] := by
    intro N
    have L := congrArg List.length N
    simp [high,padded_length] at L
  have Gp : ds≠[] := by
    intro N
    have L := congrArg List.length N
    simp [ds,padded_length] at L
  let empty : PackedHead := ⟨[],[]⟩
  let c1 := canonicalBits w ((1 : ZMod p).val)
  obtain ⟨u,last,t,A,tCap,B⟩ := PublicRecordedCut.clean_to_first_CR l i C.word C.fixed C.original C.normalized
    hist lo hi gs (1 : ZMod p) hgs span spent empty
  let r' := bankRow (p := p) C u last
  let held : HoldDiff := ⟨PublicRemainderDecision.park r',x,g,b,⟨[],c1⟩⟩
  let cr : PublicRemainderSecond.State := .difference
    (.aligning ⟨.seekTarget,⟨[],early++high⟩,⟨[],ds⟩⟩ r'.frame.modulus C.fixed.spentExponent) held
  let diff : PublicRemainderCancel.Diff :=
    ⟨.forward false false,⟨early.reverse,high⟩,⟨[],ds⟩,r'.frame.modulus,C.fixed.spentExponent⟩
  let after : PublicRemainderSecond.State := .difference (.difference diff) held
  let cs := PublicRemainderSecond.secondCoeffs lo (hi++[(1 : ZMod p)]) (gs++[1]) 1 1
  let P := ofDense cs
  let v : D := PublicRecordedCut.drive cr
  let old : D := .divide (.upstream (.ready .again r g x b blank))
  have X' : (⟨[],paddedCoefficients (lo++(hi++[(1 : ZMod p)]))⟩ : PackedHead)=x := by
    rw [frows]; rfl
  have scale : (gs++[(1 : ZMod p)]).map (· * 1)=gs++[1] := by simp
  have exactPrefix : execute PublicQuotientResident.tick t (.looking old empty)=(.looking v empty,[]) := by
    have J := A.original
    simpa only [PublicRecordedCut.looking,cr,v,old,held,r',r,bankRow,c1,w,b,oneWord,g,bank,ds,X',
      scale,xEq,mountedWidth] using J
  have rawLen : (paddedCoefficients (lo++(hi++[(1 : ZMod p)]))).length=(early++high).length := by
    rw [padded_append]
  have tail : ChargedSegment PublicRemainderSecond.tick cr
      (.ready r' g (bank cs) b ⟨⟨[],[]⟩,⟨[],ds⟩,⟨[],c1⟩⟩) []
      (PublicRemainderSecond.alignFinishCost w x.rest.length g.rest.length (gs++[(1 : ZMod p)]).length) := by
    simpa only [cr,held,r',bankRow,c1,w,b,oneWord,g,bank,ds,cs,X',scale,xEq,mountedWidth,rawLen] using B
  have start : PublicQuotientResident.tick (.looking old empty)=(.looking D0 empty,[]) := rfl
  have firstWatch : (PublicQuotientFirst.watch v).isSome=true := rfl
  have beforeCR : ChargedSegment PublicQuotientLoop.tick (freshInlet C l i fs gs) (fresh v) [] t := by
    cases t with
    | zero => simp [execute,old,v,PublicRecordedCut.drive,cr] at exactPrefix
    | succ k =>
      simp only [execute.eq_2,start,List.nil_append] at exactPrefix
      exact ⟨k,Nat.le_succ _,lift_first_prefix exactPrefix firstWatch⟩
  obtain ⟨pivot,hr,E⟩ := List.exists_cons_of_ne_nil (show hi++[(1 : ZMod p)]≠[] by simp)
  have hCells : high=packet (canonicalBits w pivot.val)++paddedCoefficients hr := by
    change paddedCoefficients (hi++[(1 : ZMod p)])=_
    rw [E,padded_cons]
  have LL : (packet (canonicalBits w pivot.val)++paddedCoefficients hr).length=ds.length :=
    hCells ▸ aligned
  have HH : (canonicalBits w pivot.val).length=c1.length := by simp only [c1,canonicalBits_length]
  have hrSize : hr.length=gs.length := by
    have N := congrArg List.length E
    simp only [List.length_append,List.length_cons,List.length_nil,span,Nat.zero_add] at N
    omega
  have image : (PublicQuotientFirst.skeleton early++packet c1)++
      PublicQuotientFirst.skeleton (paddedCoefficients hr)=paddedCoefficients q0 := by
    rw [show early=paddedCoefficients lo from rfl,skeleton_padded,skeleton_padded,hrSize]
    simp only [q0,firstRows,padded_append,padded_cons,c1,w,List.append_assoc]
  have first := PublicQuotientFirst.first_write early (canonicalBits w pivot.val) c1
    (paddedCoefficients hr) ds LL HH r'.frame.modulus C.fixed.spentExponent held rfl
  have first' : ChargedSegment PublicQuotientFirst.tick (.prior v empty)
      (.rejoined (PublicRecordedCut.drive after) (bank q0)) []
      (PublicQuotientFirst.cost (early++high).length ds.length w early.length) := by
    simpa only [← hCells,image,c1,canonicalBits_length,v,cr,after,diff,PublicRecordedCut.drive,
      PublicQuotientFirst.divisionAt,bank,empty] using first
  have write := lift_fresh_write first'
  have oldPart := PublicRecordedCut.old_to_difference early high ds aligned Hp Gp
    r'.frame.modulus C.fixed.spentExponent held
  have oldTail := PublicRecordedCut.suffix_from_ready oldPart tail
  have csLen : cs.length=fs.length+1 := by
    have Q := congrArg List.length frows
    simp only [List.length_append,List.length_cons,List.length_nil] at Q
    simp only [cs,PublicRemainderSecond.secondCoeffs,PublicRemainderCancel.crossCoeffs,List.length_append,
      List.length_zipWith,List.length_map,List.length_cons,List.length_nil,span,Nat.min_self]
    omega
  have nzcs : cs≠[] := by
    intro Z
    simp [Z] at csLen
  have pick := PublicRemainderSettle.classify_actual after r' b cs (gs++[1]) nzcs
    (PublicHigherDerivativeTrim.canonical_kept gs (1 : ZMod p) one_ne_zero) ds c1 [] _
    (PublicNonmonicNormalizedLower.liveModulus u w p last []) oldTail
  have cut := PublicQuotientFirst.first_term_identity lo hi gs (1 : ZMod p) span
  have balance : F'=G*ofDense q0+P := by
    simpa only [firstRows_value,q0,map_one,one_mul,frows,F',G,P,cs] using cut
  have drop : P.natDegree<F'.natDegree := by
    have H := PublicRemainderCancel.leading_drops FM pos ge
    have eq : P=F'-X^(F'.natDegree-G.natDegree)*G := by
      calc
        P = (G*ofDense q0+P)-G*ofDense q0 := (add_sub_cancel_left _ _).symm
        _ = F'-X^(F'.natDegree-G.natDegree)*G := by
          rw [← balance,show ofDense q0=X^lo.length from firstRows_value _ _,target,mul_comm G]
    rwa [GM,C_1,mul_one,← eq] at H
  let records := fs.length+1
  let L := records*(w+1)
  let entry := PublicRemainderSecond.alignEntryCost w x.rest.length g.rest.length records
    (gs++[(1 : ZMod p)]).length (paddedCoefficients (lo++hi)).length
  let ending := PublicRemainderSecond.alignFinishCost w x.rest.length g.rest.length (gs++[(1 : ZMod p)]).length
  let clean := PublicRemainderSettle.cleanupCost ds.length c1.length
  let record := PublicQuotientFirst.cost (early++high).length ds.length w early.length
  let J := max (PublicRemainderDecision.zeroCostTotal p records)
    (PublicRemainderDecision.finishCost p records L records L L)
  have sizeG : (gs++[(1 : ZMod p)]).length≤records := by
    have LD : G.natDegree=gs.length := top_degree _ _ one_ne_zero
    have LF : F'.natDegree=fs.length := top_degree _ _ one_ne_zero
    simp only [List.length_append,List.length_cons,List.length_nil,records]
    omega
  have lengthR : (lo++(hi++[(1 : ZMod p)])).length=records := by
    rw [frows]; simp only [records,List.length_append,List.length_cons,List.length_nil]
  have sizeEr : (lo++hi).length≤records := by
    simp only [List.length_append,List.length_cons,List.length_nil] at lengthR ⊢
    omega
  have sizeLo : lo.length≤records := by simp only [List.length_append] at sizeEr; omega
  have packCap (xs : List (ZMod p)) (h : xs.length≤records) :
      (paddedCoefficients xs).length≤L := by
    rw [padded_length]
    exact Nat.mul_le_mul_right _ h
  have xCap : x.rest.length≤L := packCap _ (by simp only [records,List.length_append,List.length_cons,List.length_nil,Nat.le_refl])
  have gCap : g.rest.length≤L := packCap _ sizeG
  have xCap' : (early++high).length≤L := by rw [← rawLen]; exact packCap _ lengthR.le
  have tLe : t≤entry+1 := by
    rw [lengthR,frows] at tCap
    exact tCap
  have rLe : record≤PublicQuotientResident.recordCost L L w L := by
    have H := packCap lo sizeLo
    unfold record PublicQuotientFirst.cost PublicQuotientResident.recordCost PublicRemainderCancel.alignCost
      PublicQuotientFirst.Record.cost
    gcongr <;> exact gCap
  have oldCap : 1+entry+ending+clean+1≤
      PublicRemainderCycle.cutCost w L L records records L L w := by
    have H := PublicRemainderFinite.cut_cost_le_span w x.rest.length g.rest.length records
      (gs++[(1 : ZMod p)]).length (paddedCoefficients (lo++hi)).length ds.length c1.length L records
      xCap gCap (Nat.le_refl _) sizeG (packCap _ sizeEr) gCap
      (by simp only [c1,canonicalBits_length,Nat.le_refl])
    simpa only [PublicRemainderCycle.cutCost,PublicRemainderSecond.secondCost,entry,ending,clean,
      PublicRemainderSecond.alignEntryCost,PublicRemainderSecond.alignFinishCost,Nat.add_assoc] using H
  have addCap (d : Nat) (D : d≤J) :
      t+(record+1)+(ending+clean+d+1)≤PublicRecordedCut.recordedPassBudget p records := by
    change _≤PublicRemainderCycle.cutCost w L L records records L L w+J+
      PublicQuotientResident.recordCost L L w L+1
    omega
  have preTrace := beforeCR.join write
  rcases pick with ⟨Z,T⟩ | ⟨NZ,pre,a,k,ha,rows,T,_⟩
  · let z : Terminal p := ⟨u,last,q0⟩
    have M := lift_settlement (bank q0) T
      (show PublicRemainderCycle.exit (.zero r' g ⟨[],[]⟩ b blank)=some (.done (.zero r' g ⟨[],[]⟩ b blank)) from rfl)
      (by rfl)
    have bound := addCap _ (PublicRemainderFinite.zero_cost_le_span p cs.length records L csLen.le)
    obtain ⟨ticks,H,E⟩ := preTrace.join M
    refine ⟨ticks,H.trans bound,Or.inl ⟨z,by rw [← target],?_,?_⟩⟩
    · simpa only [oldZero,saved,z,looking,r',g,b,List.nil_append] using E
    · change P=0 at Z
      simpa only [Z,add_zero,z] using balance
  · have nz : P≠0 := NZ
    have Pd : G ∣ P := by
      have K : G ∣ F'-G*ofDense q0 := dvd_sub dvd (dvd_mul_right _ _)
      rwa [balance,add_sub_cancel_left] at K
    have eligible : G.natDegree≤P.natDegree := GM.natDegree_le_of_dvd nz Pd
    rw [ite_eq_right (not_lt.mpr eligible)] at T
    let s : Cursor p := ⟨u,last,pre,a,q0⟩
    have Prows : P=ofDense (pre++[a]) := by
      change ofDense cs=_
      rw [rows,PublicHigherDerivativeTrim.trailing_zeros]
    have newDeg : P.natDegree=pre.length := by rw [Prows]; exact top_degree _ _ ha
    have gDeg : G.natDegree=gs.length := top_degree _ _ one_ne_zero
    have fDeg : F'.natDegree=fs.length := top_degree _ _ one_ne_zero
    have lt : gap gs s<lo.length := by
      dsimp [gap,s]
      omega
    have M := lift_settlement (bank q0) T
      (show PublicRemainderCycle.exit (.ready .again r' g (bank (pre++[a])) b blank)=
        some (.upstream (.ready .again r' g (bank (pre++[a])) b blank)) from rfl) (by rfl)
    have savedLength : cs.length=(pre++[a]).length+k := by
      rw [rows,List.length_append,List.length_replicate]
    have kept : (pre++[a]).length≤records := by omega
    have before : pre.length≤records := by
      simp only [List.length_append,List.length_cons,List.length_nil] at kept
      omega
    have bound := addCap _ (PublicRemainderFinite.finish_cost_le_span p cs.length _ k _ _ records L
      csLen.le (packCap _ before) (by omega) (packCap _ kept) gCap)
    obtain ⟨ticks,H,E⟩ := preTrace.join M
    refine ⟨ticks,H.trans bound,Or.inr ⟨s,by rw [← target],target ▸ lt,?_,?_⟩⟩
    · simpa only [active,s,looking,r',g,b,List.nil_append] using E
    have shape : gs.length≤pre.length := by simpa only [gDeg,newDeg] using eligible
    refine ⟨shape,?_,ha,?_,Prows ▸ balance⟩
    · change pre.length+1≤q0.length
      have HL := congrArg List.length splitF
      simp only [List.length_append,span] at HL
      simp only [q0,firstRows,List.length_append,List.length_cons,List.length_replicate]
      omega
    · intro j hj
      change (List.replicate lo.length (0 : ZMod p)++1::List.replicate gs.length 0)[j]?.getD 0=0
      have Q : j < (List.replicate lo.length (0 : ZMod p)).length := by
        rw [List.length_replicate]; omega
      rw [List.getElem?_append_left Q,List.getElem?_replicate,ite_eq_left (by omega)]
      rfl


/-- The newly blank lane first meets the real CR of the original
monic division. Its leading one is physically captured and written.
The original subtraction and cleanup then either establish the
actual resident frontier or reach true zero with the same lane. -/
theorem first_cut (C : Ports) (l : Layout) (i : Nat) (fs gs : List (ZMod p))
    (hgs : gs≠[]) (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (dvd : ofDense (gs++[1]) ∣ ofDense (fs++[1])) :
    let F := ofDense (fs++[1])
    let G := ofDense (gs++[1])
    let q0 := firstRows p (F.natDegree-G.natDegree) gs.length
    ∃ t,
      (∃ (z : Terminal p), z.q=q0 ∧
        execute PublicQuotientLoop.tick t (freshInlet C l i fs gs)=(oldZero C gs z,[]) ∧
        F=G*ofDense z.q) ∨
      (∃ (s : Cursor p), s.q=q0 ∧ gap gs s<F.natDegree-G.natDegree ∧
        execute PublicQuotientLoop.tick t (freshInlet C l i fs gs)=(active C gs s,[]) ∧
        Frontier gs F s) := by
  obtain ⟨t,_,R⟩ := first_cut_bounded C l i fs gs hgs hist spent dvd
  exact ⟨t,R⟩

/-- The suffix already starts in looking mode, so the existing
resident proof's initial resume switch has already been bypassed by
the fresh return. Consume exactly the remaining measured ticks. -/
theorem skip_resume {C : Ports} {gs cs : List (ZMod p)} {s : Cursor p} {z : Terminal p} {n : Nat}
    (H : execute PublicQuotientLoop.tick n (PublicQuotientComplete.again C gs s)=
      (.emit (.ready (saved C gs z) (bank cs)),[])) :
    execute PublicQuotientLoop.tick (n-1) (active C gs s)=
      (.emit (.ready (saved C gs z) (bank cs)),[]) := by
  cases n with
  | zero => simp [execute,PublicQuotientComplete.again] at H
  | succ k =>
    have step : PublicQuotientLoop.tick (PublicQuotientComplete.again C gs s)=(active C gs s,[]) := rfl
    simpa only [execute.eq_2,step,List.nil_append,Nat.add_sub_cancel] using H

/-- At first-cut zero, looking reaches the real trim a tick earlier
than resume. The two paths genuinely converge on the same state and
lane; neither branch may insert or remount an output row. -/
theorem skip_settled {C : Ports} {gs cs : List (ZMod p)} {z : Terminal p} {n : Nat}
    (H : execute PublicQuotientLoop.tick n (PublicQuotientComplete.done C gs z)=
      (.emit (.ready (saved C gs z) (bank cs)),[])) :
    execute PublicQuotientLoop.tick (n-1) (oldZero C gs z)=
      (.emit (.ready (saved C gs z) (bank cs)),[]) := by
  let v : S := .emit (.trim ⟨.seek,bank z.q⟩ (saved C gs z))
  have A : execute PublicQuotientLoop.tick 3 (PublicQuotientComplete.done C gs z)=(v,[]) := rfl
  have B : execute PublicQuotientLoop.tick 2 (oldZero C gs z)=(v,[]) := rfl
  have N : 3≤n := by
    by_contra N
    obtain (rfl|rfl|rfl) : n=0 ∨ n=1 ∨ n=2 := by omega
    all_goals simp [execute,PublicQuotientComplete.done,PublicQuotientLoop.tick,PublicQuotientLoop.route,
      PublicQuotientResident.tick,PublicSquarefreeDivision.tick] at H
  obtain ⟨k,E⟩ := Nat.exists_eq_add_of_le N
  subst n
  have H' : execute PublicQuotientLoop.tick k v=(.emit (.ready (saved C gs z) (bank cs)),[]) := by
    simpa only [execute_add,A,List.nil_append] using H
  rw [show 3+k-1=2+k by omega]
  simp only [execute_add,B,List.nil_append,H']

def Emitted (C : Ports) (gs : List (ZMod p)) (F : (ZMod p)[X]) (start : S) (ev : List Bool) : Prop :=
  ∃ (z : Terminal p) (cs : List (ZMod p)) (t : Nat),
    execute PublicQuotientLoop.tick t start=(.emit (.ready (saved C gs z) (bank cs)),ev) ∧
    CanonicalDense cs ∧ readCoeffsAt (mountedWidth p) cs.length (bank cs).rest=some (cs,[]) ∧
    ofDense cs=F /ₘ ofDense (gs++[1]) ∧ (ofDense cs).Monic ∧ F %ₘ ofDense (gs++[1])=0

def BoundedEmitted (cap : Nat) (C : Ports) (gs : List (ZMod p)) (F : (ZMod p)[X]) (start : S)
    (ev : List Bool) : Prop :=
  ∃ (z : Terminal p) (cs : List (ZMod p)) (t : Nat), t≤cap ∧
    execute PublicQuotientLoop.tick t start=(.emit (.ready (saved C gs z) (bank cs)),ev) ∧
    CanonicalDense cs ∧ readCoeffsAt (mountedWidth p) cs.length (bank cs).rest=some (cs,[]) ∧
    ofDense cs=F /ₘ ofDense (gs++[1]) ∧ (ofDense cs).Monic ∧ F %ₘ ofDense (gs++[1])=0

theorem BoundedEmitted.forget {cap : Nat} {C : Ports} {gs : List (ZMod p)} {F : (ZMod p)[X]}
    {s : S} {ev : List Bool} (E : BoundedEmitted cap C gs F s ev) : Emitted C gs F s ev := by
  obtain ⟨z,cs,t,_,R,K,Q,V,M,D⟩ := E
  exact ⟨z,cs,t,R,K,Q,V,M,D⟩

theorem emit_from_inlet_parked_bounded (C : Ports) (l : Layout) (i : Nat) (fs gs : List (ZMod p))
    (hgs : gs≠[]) (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (dvd : ofDense (gs++[1]) ∣ ofDense (fs++[1])) :
    BoundedEmitted (PublicQuotientComplete.controllerBudget p (fs.length+1))
      C gs (ofDense (fs++[1])) (freshInlet C l i fs gs) [] := by
  let N := fs.length+1
  let B := PublicRecordedCut.recordedPassBudget p N
  let T := PublicQuotientComplete.terminalBudget p N
  let F := ofDense (fs++[1])
  let G := ofDense (gs++[1])
  let j := F.natDegree-G.natDegree
  have LF : F.natDegree=fs.length := top_degree _ _ one_ne_zero
  have LG : G.natDegree=gs.length := top_degree _ _ one_ne_zero
  have hGF : G.natDegree≤F.natDegree := (PublicSquarefreeDivision.monic_dense gs).natDegree_le_of_dvd
    (PublicSquarefreeDivision.monic_dense fs).ne_zero dvd
  have qLen : (firstRows p j gs.length).length=N := by
    simp only [firstRows,List.length_append,List.length_replicate,List.length_cons]
    dsimp [j]
    omega
  obtain ⟨t,tCap,Z|A⟩ := first_cut_bounded C l i fs gs hgs hist spent dvd
  · obtain ⟨z,qs,Run,balance⟩ := Z
    have sz : z.q.length=N := qs ▸ qLen
    obtain ⟨cs,n,nCap,Q,K,R,value,monic,rem⟩ := PublicQuotientComplete.finish_bounded (C := C)
      (PublicSquarefreeDivision.monic_dense fs) balance N sz.le
    have cap : t+(n-1)≤PublicQuotientComplete.controllerBudget p N := by
      change _≤N*B+T
      have W : 1*B≤N*B := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      change t≤B at tCap
      change n≤T at nCap
      rw [Nat.one_mul] at W
      omega
    exact ⟨z,cs,t+(n-1),cap,by simp only [execute_add,Run,skip_settled Q,List.nil_append],
      K,R,value,monic,rem⟩
  · obtain ⟨s,qs,lower,Run,front⟩ := A
    have sz : s.q.length=N := qs ▸ qLen
    obtain ⟨z,stamps,cs,n,_,_,_,_,cap,_,_,_,Q,_,_,K,R,value,monic,rem⟩ :=
      PublicQuotientComplete.complete_and_emit_parked_bounded (PublicSquarefreeDivision.monic_dense fs)
        hgs spent dvd front
    rw [sz] at cap
    have W : 1*B+(gap gs s+1)*B≤N*B := by
      rw [← Nat.add_mul]
      apply Nat.mul_le_mul_right
      change gap gs s<j at lower
      dsimp [j,N] at lower ⊢
      omega
    rw [Nat.one_mul] at W
    change t≤B at tCap
    change stamps.sum+n≤(gap gs s+1)*B+T at cap
    have bound : t+(stamps.sum+n-1)≤PublicQuotientComplete.controllerBudget p N := by
      change _≤N*B+T
      omega
    exact ⟨z,cs,t+(stamps.sum+n-1),bound,
      by simp only [execute_add,Run,skip_resume Q,List.nil_append],K,R,value,monic,rem⟩

theorem emit_from_inlet_bounded (C : Ports) (l : Layout) (i : Nat) (fs gs : List (ZMod p))
    (hgs : gs≠[]) (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (_hout : C.normalized=bank (fs++[1]))
    (dvd : ofDense (gs++[1]) ∣ ofDense (fs++[1])) :
    BoundedEmitted (PublicQuotientComplete.controllerBudget p (fs.length+1))
      C gs (ofDense (fs++[1])) (freshInlet C l i fs gs) [] :=
  emit_from_inlet_parked_bounded C l i fs gs hgs hist spent dvd

theorem emit_from_inlet (C : Ports) (l : Layout) (i : Nat) (fs gs : List (ZMod p))
    (hgs : gs≠[]) (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (hout : C.normalized=bank (fs++[1]))
    (dvd : ofDense (gs++[1]) ∣ ofDense (fs++[1])) :
    Emitted C gs (ofDense (fs++[1])) (freshInlet C l i fs gs) [] := by
  exact (emit_from_inlet_bounded C l i fs gs hgs hist spent hout dvd).forget

/-- This is the ownership of the actual EuclidMonic divisor return,
not its weaker semantic Outcome: the normalized f and c retain
their lanes, the unused divisor target is blank, and old scratch
is rewound and available for actual reclamation. -/
def owned (C : Ports) (l : Layout) (i : Nat) (gs : List (ZMod p)) (oldG oldX : List PackedCell)
    (oldB : WordHead) (oldA : List Bool) : Returned :=
  ⟨bankRow (p := p) C l i,⟨[],oldG⟩,⟨[],oldX⟩,oldB,⟨bank (gs++[1]),⟨[],[]⟩,⟨[],oldA⟩⟩⟩

/-- Start from the literal admitted nonunit Euclid return, with the
already-owned extra q lane still fresh and blank. The original
copy and reclaim plus leading-one guard execute before first CR. -/
theorem from_owned_admit_bounded (C : Ports) (l : Layout) (i : Nat) (fs gs : List (ZMod p))
    (hgs : gs≠[]) (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (hout : C.normalized=bank (fs++[1]))
    (dvd : ofDense (gs++[1]) ∣ ofDense (fs++[1]))
    (oldG oldX : List PackedCell) (oldB : ZMod p) (oldA : List Bool) :
    BoundedEmitted (PublicSquarefreeDivision.prepCost (paddedCoefficients (fs++[1])).length
      oldG.length oldX.length oldA.length+
      PublicSquarefreeDivision.guardBudget (mountedWidth p) (paddedCoefficients gs).length+
      PublicQuotientComplete.controllerBudget p (fs.length+1)) C gs (ofDense (fs++[1])) (fresh (PublicSquarefreeDivision.admit
      (owned C l i gs oldG oldX ⟨[],canonicalBits (mountedWidth p) oldB.val⟩ oldA))) [] := by
  let r := bankRow (p := p) C l i
  let f := bank (fs++[1])
  let g := bank (gs++[1])
  let b : WordHead := ⟨[],canonicalBits (mountedWidth p) oldB.val⟩
  let inlet := owned C l i gs oldG oldX b oldA
  let guard := PublicSquarefreeDivision.startGuard ⟨r,f,g,b⟩ blank
  let run := PublicRemainderCycle.State.running (PublicRemainderCycle.body r g f (oneWord p) blank)
  have PP := PublicSquarefreeDivision.prepare_exact r.frame r.master r.input r.fixed f.rest oldG oldX g b oldA
  have row : (⟨r.frame,r.master,r.input,f,r.fixed⟩ : Row)=r := by
    cases C
    simp only [r,bankRow] at hout ⊢
    rw [hout]
  rw [show (⟨r.frame,r.master,r.input,⟨[],f.rest⟩,r.fixed⟩ : Row)=r from row] at PP
  obtain ⟨prep,pCap,P⟩ := PP
  have ch : execute PublicQuotientLoop.tick prep (fresh (PublicSquarefreeDivision.admit inlet))=
      (fresh (.guard guard),[]) := lift_preparation P rfl
  let done := PublicRemainderCycle.State.done (.ready .smaller r f g b blank)
  have init : PublicEuclidRotation.tick (.prior done)=(guard,[]) := rfl
  have guardRun := PublicEuclidRotation.rotate_launch done r f gs oldB 1 hgs [] 0
    ⟨0,Nat.le_refl _,rfl⟩
  obtain ⟨j,J,K⟩ := guardRun
  have q : ChargedSegment PublicEuclidRotation.tick guard (.started run) []
      (PublicEuclidRotation.rotateCost (mountedWidth p) (paddedCoefficients gs).length) := by
    cases j with
    | zero => simp [execute] at K
    | succ k =>
      have ht : k≤PublicEuclidRotation.rotateCost (mountedWidth p) (paddedCoefficients gs).length := by
        change k+1≤0+PublicEuclidRotation.rotateCost (mountedWidth p) (paddedCoefficients gs).length+1 at J
        omega
      refine ⟨k,ht,?_⟩
      have W : PublicEuclidRotation.mountedWidth p=PublicRecordedCut.mountedWidth p := rfl
      simpa only [execute.eq_2,init,List.nil_append,Prod.mk.eta,run,oneWord,bank,g,W] using K
  obtain ⟨guardTicks,gCap,H⟩ := lift_guard q
  obtain ⟨z,cs,n,nCap,A,B,R,Q,M,Z⟩ := emit_from_inlet_bounded C l i fs gs hgs hist spent hout dvd
  refine ⟨z,cs,prep+guardTicks+n,Nat.add_le_add (Nat.add_le_add pCap gCap) nCap,?_,B,R,Q,M,Z⟩
  have link : fresh (.divide run)=freshInlet C l i fs gs := rfl
  change execute PublicQuotientLoop.tick (prep+guardTicks+n) (fresh (PublicSquarefreeDivision.admit inlet))=_
  simp only [execute_add,ch,H,link,A,List.nil_append]


/-- Start from the literal admitted nonunit Euclid return, with the
already-owned extra q lane still fresh and blank. The original
copy and reclaim plus leading-one guard execute before first CR. -/
theorem from_owned_admit (C : Ports) (l : Layout) (i : Nat) (fs gs : List (ZMod p))
    (hgs : gs≠[]) (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (hout : C.normalized=bank (fs++[1]))
    (dvd : ofDense (gs++[1]) ∣ ofDense (fs++[1]))
    (oldG oldX : List PackedCell) (oldB : ZMod p) (oldA : List Bool) :
    Emitted C gs (ofDense (fs++[1])) (fresh (PublicSquarefreeDivision.admit
      (owned C l i gs oldG oldX ⟨[],canonicalBits (mountedWidth p) oldB.val⟩ oldA))) [] := by
  exact (from_owned_admit_bounded C l i fs gs hgs hist spent hout dvd oldG oldX oldB oldA).forget

def divisorToEmitBudget (p records divRows : Nat) (e : List Bool) : Nat :=
  let w := mountedWidth p
  PublicEuclidMonic.divisorCost p divRows e+1+
    (PublicSquarefreeDivision.prepCost (records*(w+1)) (divRows*(w+1)) 0 w+
      PublicSquarefreeDivision.guardBudget w ((divRows-1)*(w+1))+
      PublicQuotientComplete.controllerBudget p records)

/-- The nonunit branch starts with the actual retained nonmonic gcd
and authenticated spent exponent. Monic emission supplies all exact
side lanes required by the fresh consumer, rather than a weak
polynomial Outcome or caller-created bank. -/
theorem from_euclid_divisor_bounded (C : Ports) (l : Layout) (i : Nat)
    (fs oldGs : List (ZMod p)) (b : ZMod p) (hgs : oldGs≠[]) (hb : b≠0)
    (e : List Bool) (spent : C.fixed.spentExponent=⟨e.reverse,[]⟩)
    (power : ResultReissue.exponentFold e 0=p-2)
    (hout : C.normalized=bank (fs++[1]))
    (dvd : ofDense ((oldGs.map (· * b⁻¹))++[1]) ∣ ofDense (fs++[1])) :
    let gs := oldGs.map (· * b⁻¹)
    let stop : PublicEuclidChain.Stop := .divisor (bankRow (p := p) C l i) (bank (oldGs++[b]))
      ⟨[],[]⟩ ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank
    ∃ ev, BoundedEmitted (divisorToEmitBudget p (fs.length+1) (oldGs.length+1) e) C gs (ofDense (fs++[1])) (fresh (.prior (PublicEuclidMonic.admit stop))) ev := by
  dsimp only
  let gs := oldGs.map (· * b⁻¹)
  have gsne : gs≠[] := by
    cases oldGs <;> simp_all [gs]
  obtain ⟨u,last,ev,A⟩ := PublicEuclidMonic.divisor_actual l i C.word C.original C.normalized C.fixed
    e spent power (oldGs++[b]) b hb
  let o := owned C u last gs (paddedCoefficients (oldGs++[b])) []
    ⟨[],canonicalBits (mountedWidth p) b.val⟩ (canonicalBits (mountedWidth p) (b⁻¹).val)
  have O : (oldGs++[b]).map (· * b⁻¹)=gs++[1] := by
    simp only [List.map_append,List.map_cons,List.map_nil,mul_inv_cancel₀ hb,gs]
  have physical : ChargedSegment PublicEuclidMonic.tick
      (PublicEuclidMonic.admit (.divisor (bankRow (p := p) C l i) (bank (oldGs++[b]))
        ⟨[],[]⟩ ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank)) (.ready o)
      ev (PublicEuclidMonic.divisorCost p (oldGs++[b]).length e) := by
    have W : PublicEuclidMonic.mountedWidth p=PublicRecordedCut.mountedWidth p := rfl
    simpa only [o,owned,bankRow,bank,O,mountedWidth,W] using A
  obtain ⟨k,kCap,pre⟩ := PublicSquarefreeDivision.throughMonic _ _ _ _ physical
  have P := lift_preparation pre (by rfl)
  obtain ⟨z,cs,t,tCap,R,Cs,read,value,monic,rem⟩ := from_owned_admit_bounded C u last fs gs gsne e.reverse spent
    hout dvd (paddedCoefficients (oldGs++[b])) [] b (canonicalBits (mountedWidth p) (b⁻¹).val)
  refine ⟨ev,z,cs,k+t,?_,?_,Cs,read,value,monic,rem⟩
  · have H := Nat.add_le_add kCap tCap
    simpa only [divisorToEmitBudget,padded_length,canonicalBits_length,List.length_append,List.length_cons,
      List.length_nil,gs,List.length_map,Nat.add_sub_cancel] using H
  · simp only [execute_add,P,R,List.append_nil,o,gs]

/-- The nonunit branch starts with the actual retained nonmonic gcd
and authenticated spent exponent. Monic emission supplies all exact
side lanes required by the fresh consumer, rather than a weak
polynomial Outcome or caller-created bank. -/
theorem from_euclid_divisor (C : Ports) (l : Layout) (i : Nat)
    (fs oldGs : List (ZMod p)) (b : ZMod p) (hgs : oldGs≠[]) (hb : b≠0)
    (e : List Bool) (spent : C.fixed.spentExponent=⟨e.reverse,[]⟩)
    (power : ResultReissue.exponentFold e 0=p-2)
    (hout : C.normalized=bank (fs++[1]))
    (dvd : ofDense ((oldGs.map (· * b⁻¹))++[1]) ∣ ofDense (fs++[1])) :
    let gs := oldGs.map (· * b⁻¹)
    let stop : PublicEuclidChain.Stop := .divisor (bankRow (p := p) C l i) (bank (oldGs++[b]))
      ⟨[],[]⟩ ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank
    ∃ ev, Emitted C gs (ofDense (fs++[1])) (fresh (.prior (PublicEuclidMonic.admit stop))) ev := by
  obtain ⟨ev,E⟩ := from_euclid_divisor_bounded C l i fs oldGs b hgs hb e spent power hout dvd
  exact ⟨ev,E.forget⟩

/-- The nonunit tape operation consumes the original physical gcd
receipt. Its exact quotient is the existing squarefree initializer's
w, with the original normalized input still parked. -/
theorem squarefree_from_euclid_divisor (C : Ports) (l : Layout) (i : Nat)
    (fs oldGs : List (ZMod p)) (b : ZMod p) (hgs : oldGs≠[]) (hb : b≠0)
    (e : List Bool) (spent : C.fixed.spentExponent=⟨e.reverse,[]⟩)
    (power : ResultReissue.exponentFold e 0=p-2)
    (hout : C.normalized=bank (fs++[1]))
    (gcd : normalize (ofDense (oldGs++[b]))=
      normalize (EuclideanDomain.gcd (ofDense (fs++[1])) (ofDense (fs++[1])).derivative)) :
    let F := ofDense (fs++[1])
    let gs := oldGs.map (· * b⁻¹)
    let stop : PublicEuclidChain.Stop := .divisor (bankRow (p := p) C l i) (bank (oldGs++[b]))
      ⟨[],[]⟩ ⟨[],canonicalBits (mountedWidth p) b.val⟩ blank
    ∃ (ev : List Bool) (z : Terminal p) (cs : List (ZMod p)) (t : Nat),
      execute PublicQuotientLoop.tick t (fresh (.prior (PublicEuclidMonic.admit stop)))=
        (.emit (.ready (saved C gs z) (bank cs)),ev) ∧
      (saved C gs z).row.output=bank (fs++[1]) ∧
      CanonicalDense cs ∧ readCoeffsAt (mountedWidth p) cs.length (bank cs).rest=some (cs,[]) ∧
      ofDense cs=(squarefreeInitialize p F (PublicSquarefreeDivision.monic_dense fs)).w := by
  dsimp only
  let G := ofDense ((oldGs.map (· * b⁻¹))++[1])
  have A : G=normalize (ofDense (oldGs++[b])) := by
    simpa only [G,List.map_append,List.map_cons,List.map_nil,mul_inv_cancel₀ hb] using
      PublicEuclidMonic.normalized_dense oldGs b hb
  have B := PublicSquarefreeDivision.initializer_inputs (ofDense (fs++[1])) G
    (PublicSquarefreeDivision.monic_dense fs) (A.trans gcd)
  have dvd : G ∣ ofDense (fs++[1]) :=
    (modByMonic_eq_zero_iff_dvd (PublicSquarefreeDivision.monic_dense _)).mp B.2.2.1
  obtain ⟨ev,z,cs,t,R,K,Q,V,_,_⟩ := from_euclid_divisor C l i fs oldGs b hgs hb e spent power hout dvd
  exact ⟨ev,z,cs,t,R,hout,K,Q,V.trans B.2.1.symm⟩

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientFresh
