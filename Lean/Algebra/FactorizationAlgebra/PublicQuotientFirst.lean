import FactorizationAlgebra.PublicSquarefreeDivision

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientFirst

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicRemainderCancel (Align alignTick alignCost)
open PublicRemainderSecond (HoldDiff)
open PublicRemainderDecision (Parked)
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



def zeroCell : PackedCell → PackedCell
  | .data _ => .data false
  | .sep => .sep

def skeleton (xs : List PackedCell) : List PackedCell := xs.map zeroCell

namespace Mirror

structure Rail where
  align : Align
  q : PackedHead
  live : Bool

/-- Mirror actual target moves. In seekTarget, the new physical lane
is written once as zero-data cells with the original separators.
It is parked while the old divisor seeks. When the old alignment
retreats, the new lane makes the same one-cell left move. -/
def tick (s : Rail) : Rail × List Bool :=
  if !s.live then (s,[]) else
  let a := (alignTick s.align).1
  let bad := ({s with live := false},[])
  match s.align.mode with
  | .seekTarget =>
    match s.align.target.rest,s.q.rest with
    | c::_,[] => (⟨a,⟨zeroCell c::s.q.past,[]⟩,true⟩,[])
    | [],[] => (⟨a,s.q,true⟩,[])
    | _,_ => bad
  | .seekDivisor => (⟨a,s.q,true⟩,[])
  | .retreat =>
    match s.align.divisor.past,s.align.target.past,s.q.past with
    | [],_,_ => (⟨a,s.q,true⟩,[])
    | _::_,_::_,c::cs => (⟨a,⟨cs,c::s.q.rest⟩,true⟩,[])
    | _,_,_ => bad
  | .ready | .bad => (s,[])

private theorem seek (xs ps qs : List PackedCell) (g : PackedHead) :
    execute tick (xs.length+1) ⟨⟨.seekTarget,⟨ps,xs⟩,g⟩,⟨qs,[]⟩,true⟩ =
      (⟨⟨.seekDivisor,⟨xs.reverse++ps,[]⟩,g⟩,⟨(skeleton xs).reverse++qs,[]⟩,true⟩,[]) := by
  induction xs generalizing ps qs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons]
    apply next (step := tick) rfl
    simpa only [alignTick,skeleton,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
      using ih (c::ps) (zeroCell c::qs)

private theorem divisor (xs ps : List PackedCell) (target q : PackedHead) :
    execute tick (xs.length+1) ⟨⟨.seekDivisor,target,⟨ps,xs⟩⟩,q,true⟩ =
      (⟨⟨.retreat,target,⟨xs.reverse++ps,[]⟩⟩,q,true⟩,[]) := by
  induction xs generalizing ps with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons]
    apply next (step := tick) rfl
    simpa only [alignTick,List.reverse_cons,List.append_assoc,List.singleton_append] using ih (c::ps)

private theorem retreat (ts gs ps qs tr gr qr : List PackedCell) (L : ts.length=gs.length) :
    execute tick (gs.length+1)
      ⟨⟨.retreat,⟨ts++ps,tr⟩,⟨gs,gr⟩⟩,⟨skeleton ts++qs,qr⟩,true⟩ =
      (⟨⟨.ready,⟨ps,ts.reverse++tr⟩,⟨[],gs.reverse++gr⟩⟩,⟨qs,(skeleton ts).reverse++qr⟩,true⟩,[]) := by
  induction gs generalizing ts tr gr qr with
  | nil =>
    cases ts with
    | nil => rfl
    | cons c ts => simp at L
  | cons d gs ih =>
    cases ts with
    | nil => simp at L
    | cons c ts =>
      have he : ts.length=gs.length := by simpa using L
      rw [List.length_cons]
      apply next (step := tick) rfl
      simpa only [alignTick,skeleton,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append,List.append_eq,List.cons_append,List.nil_append]
        using ih ts (c::tr) (d::gr) (zeroCell c::qr) he

/-- Same literal target/divisor alignment and same measured clock as
the original controller. The extra quotient head is now at exactly
the same physical prefix length as the target head. -/
theorem exact (early high divisorRows : List PackedCell) (L : high.length=divisorRows.length) :
    execute tick (alignCost (early++high).length divisorRows.length)
      ⟨⟨.seekTarget,⟨[],early++high⟩,⟨[],divisorRows⟩⟩,⟨[],[]⟩,true⟩ =
      (⟨⟨.ready,⟨early.reverse,high⟩,⟨[],divisorRows⟩⟩,
        ⟨(skeleton early).reverse,skeleton high⟩,true⟩,[]) := by
  have S := seek (early++high) [] [] ⟨[],divisorRows⟩
  simp only [skeleton,List.map_append,List.reverse_append,List.append_nil] at S
  have D := divisor divisorRows []
    ⟨high.reverse++early.reverse,[]⟩ ⟨(skeleton high).reverse++(skeleton early).reverse,[]⟩
  simp only [skeleton,List.append_nil] at D
  have L' : high.reverse.length=divisorRows.reverse.length := by simpa only [List.length_reverse] using L
  have B := retreat high.reverse divisorRows.reverse early.reverse (skeleton early).reverse [] [] [] L'
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,skeleton,List.map_reverse] at B
  rw [alignCost,execute_add]
  simp only [execute_add tick ((early++high).length+1) (divisorRows.length+1),S,D,B,skeleton,List.nil_append]

end Mirror

namespace Record

inductive Mode where | write | back | rewind | done | malformed

structure Rail where
  mode : Mode
  coef : WordHead
  q : PackedHead

/-- The active word must match the existing zero-framed row. Writing
borrows real coefficient bits, never their numerical interpretation,
and rewinds the same coefficient head before returning to subtraction. -/
def tick (s : Rail) : Rail × List Bool :=
  let bad := ({s with mode := .malformed},[])
  match s.mode with
  | .write =>
    match s.coef.rest,s.q.rest with
    | b::bs,.data false::cs => (⟨.write,⟨b::s.coef.past,bs⟩,⟨.data b::s.q.past,cs⟩⟩,[])
    | [],.sep::_ => ({s with mode := .back},[])
    | _,_ => bad
  | .back =>
    match s.coef.past,s.q.past with
    | b::bs,c::cs => (⟨.back,⟨bs,b::s.coef.rest⟩,⟨cs,c::s.q.rest⟩⟩,[])
    | [],_ => ({s with mode := .rewind},[])
    | _,_ => bad
  | .rewind =>
    match s.q.past with
    | c::cs => ({s with q := ⟨cs,c::s.q.rest⟩},[])
    | [] => ({s with mode := .done},[])
  | .done | .malformed => (s,[])

def zeroWord (bs : List Bool) : List PackedCell :=
  skeleton (packet bs)

theorem zeroWord_shape (bs : List Bool) :
    zeroWord bs=List.replicate bs.length (.data false)++[.sep] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change PackedCell.data false::zeroWord bs=_
    rw [ih,List.length_cons,List.replicate_succ,List.cons_append]

private theorem write_exact (bs qp tail : List PackedCell) (bits past : List Bool)
    (Q : bs=List.replicate bits.length (.data false)) :
    execute tick (bits.length+1) ⟨.write,⟨past,bits⟩,⟨qp,bs++[.sep]++tail⟩⟩ =
      (⟨.back,⟨bits.reverse++past,[]⟩,⟨bits.reverse.map PackedCell.data++qp,.sep::tail⟩⟩,[]) := by
  subst bs
  induction bits generalizing past qp with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons]
    apply next (step := tick) rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.map_append,List.map_cons,List.map_nil,List.append_eq]
      using ih (.data b::qp) (b::past)

private theorem back_exact (bs rs : List Bool) (qs tail : List PackedCell) :
    execute tick (bs.length+1)
      ⟨.back,⟨bs,rs⟩,⟨bs.map PackedCell.data++qs,tail⟩⟩ =
      (⟨.rewind,⟨[],bs.reverse++rs⟩,⟨qs,bs.reverse.map PackedCell.data++tail⟩⟩,[]) := by
  induction bs generalizing rs tail with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons]
    apply next (step := tick) rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.map_append,List.map_cons,List.map_nil,List.append_eq]
      using ih (b::rs) (.data b::tail)

private theorem rewind_exact (qs tail : List PackedCell) (b : WordHead) :
    execute tick (qs.length+1) ⟨.rewind,b,⟨qs,tail⟩⟩ =
      (⟨.done,b,⟨[],qs.reverse++tail⟩⟩,[]) := by
  induction qs generalizing tail with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons]
    apply next (step := tick) rfl
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (c::tail)

def cost (w preceding : Nat) := (w+1)+(w+1)+(preceding+1)

theorem exact (bits row : List Bool) (preceding tail : List PackedCell) (H : row.length=bits.length) :
    execute tick (cost bits.length preceding.length)
      ⟨.write,⟨[],bits⟩,⟨preceding.reverse,zeroWord row++tail⟩⟩ =
      (⟨.done,⟨[],bits⟩,⟨[],preceding++packet bits++tail⟩⟩,[]) := by
  rw [zeroWord_shape,H]
  have A := write_exact _ preceding.reverse tail bits [] rfl
  simp only [List.append_nil,List.append_assoc,List.singleton_append] at A
  have B := back_exact bits.reverse [] preceding.reverse (.sep::tail)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at B
  have C := rewind_exact preceding.reverse (packet bits++tail) ⟨[],bits⟩
  simp only [List.length_reverse,List.reverse_reverse,packet,List.append_assoc,List.singleton_append] at C
  rw [cost,execute_add]
  simp only [execute_add tick (bits.length+1) (bits.length+1),A,B,C,packet,List.append_assoc,List.singleton_append,List.nil_append]

end Record

/-- The arithmetic snapshot retains every authoritative old physical
role. The live coefficient word is deliberately absent while it has
been loaned to the recorder. -/
structure Keep where
  align : Align
  ruler : WordHead
  scratch : WordHead
  parked : Parked
  residue : PackedHead
  divisor : PackedHead
  factor : WordHead

def Keep.hold (s : Keep) (coef : WordHead) : HoldDiff :=
  ⟨s.parked,s.residue,s.divisor,s.factor,coef⟩

def Keep.start (a : Align) (r k : WordHead) (h : HoldDiff) : Keep :=
  ⟨a,r,k,h.parked,h.residue,h.divisor,h.factor⟩

def divisionAt (s : PublicRemainderCancel.State) (h : HoldDiff) : PublicSquarefreeDivision.State :=
  .divide (.running (.prior (.difference s h)))

def watch : PublicSquarefreeDivision.State → Option (Align × WordHead × WordHead × HoldDiff)
  | .divide (.running (.prior (.difference (.aligning a r t) h))) =>
    match a.mode with
    | .seekTarget => some (a,r,t,h)
    | _ => none
  | _ => none

inductive State where
  | prior (s : PublicSquarefreeDivision.State) (q : PackedHead)
  | walking (s : Mirror.Rail) (r k : WordHead) (h : HoldDiff)
  | recording (s : Record.Rail) (f : Keep)
  | join0 (s : PublicSquarefreeDivision.State) (q : PackedHead)
  | join1 (s : PublicSquarefreeDivision.State) (q : PackedHead)
  | rejoined (s : PublicSquarefreeDivision.State) (q : PackedHead)

def mirrorDone (s : Mirror.Rail) : Option Mirror.Rail :=
  match s.align.mode,s.live with
  | .ready,true => some s
  | _,_ => none

def recordDone (s : Record.Rail) : Option Record.Rail :=
  match s.mode with
  | .done => some s
  | _ => none

def afterMirror (s : Mirror.Rail) (r k : WordHead) (h : HoldDiff) : State :=
  .recording ⟨.write,h.coefficient,s.q⟩ (Keep.start s.align r k h)

def afterRecord (s : Record.Rail) (f : Keep) : State :=
  .join0 (divisionAt (.aligning f.align f.ruler f.scratch) (f.hold s.coef)) s.q

/-- Pause exactly the first actual alignment, write once, and rejoin
by executing the existing two original switch ticks into difference.
The exposed boundary is not a claim that further cuts or quotient
trimming have happened. -/
def tick : State → State × List Bool
  | .prior s q =>
    match watch s with
    | some (a,r,k,h) => (.walking ⟨a,q,true⟩ r k h,[])
    | none => let v := PublicSquarefreeDivision.tick s; (.prior v.1 q,v.2)
  | .walking s r k h =>
    match mirrorDone s with
    | some z => (afterMirror z r k h,[])
    | none => let v := Mirror.tick s; (.walking v.1 r k h,v.2)
  | .recording s f =>
    match recordDone s with
    | some z => (afterRecord z f,[])
    | none => let v := Record.tick s; (.recording v.1 f,v.2)
  | .join0 s q => let v := PublicSquarefreeDivision.tick s; (.join1 v.1 q,v.2)
  | .join1 s q => let v := PublicSquarefreeDivision.tick s; (.rejoined v.1 q,v.2)
  | s@(.rejoined ..) => (s,[])

/-- Exactly one new blank output lane is mounted at the raw entry. -/
def fromRaw (p : Nat) (bs : List Bool) : State := .prior (PublicSquarefreeDivision.fromRaw p bs) ⟨[],[]⟩

private theorem throughMirror (s z : Mirror.Rail) (r k : WordHead) (h : HoldDiff) (n : Nat)
    (H : execute Mirror.tick n s=(z,[])) (Q : mirrorDone z=some z) :
    ChargedSegment tick (.walking s r k h) (afterMirror z r k h) [] (n+1) := by
  apply reaches Mirror.tick tick mirrorDone (fun s => .walking s r k h)
    (fun s => afterMirror s r k h) _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,H⟩ Q
  · intro s j
    simp [tick,j]
  · intro s v j
    simp [tick,j]
  · intro s v j
    cases L : s.live <;> cases A : s.align.mode <;> simp [mirrorDone,Mirror.tick,L,A] at j ⊢

private theorem throughWrite (s z : Record.Rail) (f : Keep) (n : Nat)
    (H : execute Record.tick n s=(z,[])) (Q : recordDone z=some z) :
    ChargedSegment tick (.recording s f) (afterRecord z f) [] (n+1) := by
  apply reaches Record.tick tick recordDone (fun s => .recording s f)
    (fun s => afterRecord s f) _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,H⟩ Q
  · intro s j
    simp [tick,j]
  · intro s v j
    simp [tick,j]
  · intro s v j
    cases A : s.mode <;> simp [recordDone,Record.tick,A] at j ⊢

def cost (target divisor width prior : Nat) :=
  1+(alignCost target divisor+1)+(Record.cost width prior+1)+2

/-- The nonempty aligned suffix reaches the existing subtraction,
not the terminal-blank or malformed branch. -/
theorem rejoin_exact (early high ds : List PackedCell) (r k : WordHead) (h : HoldDiff)
    (H : high≠[]) (D : ds≠[]) :
    let z : Align := ⟨.ready,⟨early.reverse,high⟩,⟨[],ds⟩⟩
    let d : PublicRemainderCancel.Diff := ⟨.forward false false,⟨early.reverse,high⟩,⟨[],ds⟩,r,k⟩
    execute PublicSquarefreeDivision.tick 2 (divisionAt (.aligning z r k) h) =
      (divisionAt (.difference d) h,[]) := by
  cases high <;> cases ds <;> first | rfl | contradiction

private theorem joinTwo (s z : PublicSquarefreeDivision.State) (q : PackedHead)
    (H : execute PublicSquarefreeDivision.tick 2 s=(z,[])) :
    execute tick 2 (.join0 s q)=(.rejoined z q,[]) := by
  have E := congrArg (fun v => (State.rejoined v.1 q,v.2)) H
  simpa only [execute.eq_2,execute.eq_1,tick,List.append_nil] using E

/-- The terminal state is the old controller's literal first
difference state, with the old arithmetic snapshot, divisor and
actual held coefficient restored. The only added effect is the
one rewound, padded quotient row at the original aligned shift. -/
theorem first_write (early : List PackedCell) (row bits : List Bool) (tail ds : List PackedCell)
    (L : (packet row++tail).length=ds.length) (H : row.length=bits.length)
    (r k : WordHead) (old : HoldDiff) (E : old.coefficient=⟨[],bits⟩) :
    let high := packet row++tail
    let a : Align := ⟨.seekTarget,⟨[],early++high⟩,⟨[],ds⟩⟩
    let v := divisionAt (.aligning a r k) old
    let d : PublicRemainderCancel.Diff := ⟨.forward false false,⟨early.reverse,high⟩,⟨[],ds⟩,r,k⟩
    ChargedSegment tick (.prior v ⟨[],[]⟩)
      (.rejoined (divisionAt (.difference d) old) ⟨[],(skeleton early++packet bits)++skeleton tail⟩) []
      (cost (early++high).length ds.length bits.length early.length) := by
  dsimp only
  let high := packet row++tail
  let a : Align := ⟨.seekTarget,⟨[],early++high⟩,⟨[],ds⟩⟩
  let z : Align := ⟨.ready,⟨early.reverse,high⟩,⟨[],ds⟩⟩
  let d : PublicRemainderCancel.Diff := ⟨.forward false false,⟨early.reverse,high⟩,⟨[],ds⟩,r,k⟩
  let v := divisionAt (.aligning a r k) old
  let f := Keep.start z r k old
  let q : PackedHead := ⟨[],(skeleton early++packet bits)++skeleton tail⟩
  have P : ChargedSegment tick (.prior v ⟨[],[]⟩) (.walking ⟨a,⟨[],[]⟩,true⟩ r k old) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have A := throughMirror _ _ r k old _ (Mirror.exact early high ds L) rfl
  have A' : ChargedSegment tick (.walking ⟨a,⟨[],[]⟩,true⟩ r k old)
      (.recording ⟨.write,old.coefficient,⟨(skeleton early).reverse,Record.zeroWord row++skeleton tail⟩⟩ f)
      [] (alignCost (early++high).length ds.length+1) := by
    simpa only [afterMirror,high,skeleton,List.map_append,Record.zeroWord] using A
  have B := throughWrite _ _ f _ (Record.exact bits row (skeleton early) (skeleton tail) H) rfl
  have FB : f.hold ⟨[],bits⟩=old := by
    cases old
    cases E
    rfl
  have B' : ChargedSegment tick
      (.recording ⟨.write,old.coefficient,⟨(skeleton early).reverse,Record.zeroWord row++skeleton tail⟩⟩ f)
      (.join0 (divisionAt (.aligning z r k) old) q) [] (Record.cost bits.length early.length+1) := by
    rw [E]
    simp only [afterRecord] at B
    rw [FB] at B
    simpa only [f,Keep.start,skeleton,List.length_map,q] using B
  have NN : high≠[] := by simp [high,packet,List.append_assoc]
  have DD : ds≠[] := by
    intro I
    have HN : 0<high.length := List.length_pos_iff.mpr NN
    rw [show high.length=ds.length from L,I] at HN
    exact (Nat.not_lt_zero _) HN
  have JR := rejoin_exact early high ds r k old NN DD
  have D : ChargedSegment tick (.join0 (divisionAt (.aligning z r k) old) q)
      (.rejoined (divisionAt (.difference d) old) q) [] 2 := ⟨2,Nat.le_refl _,joinTwo _ _ _ JR⟩
  simpa only [cost,List.nil_append] using ((P.join A').join B').join D

theorem rejoined_execute (z : PublicSquarefreeDivision.State) (q : PackedHead) (n : Nat) :
    execute tick n (.rejoined z q)=(.rejoined z q,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => exact next (step := tick) rfl n ih

section Field

variable {p : Nat} [Fact p.Prime]

/-- At the exact Align prefix of canonical packets, the mirrored
whole-row offset is the quotient monomial's degree. Length and
arithmetic are used in this proof only, never by the recorder. -/
theorem degree_offset (low hi gs : List (ZMod p)) (a b : ZMod p) (ha : a≠0) (hb : b≠0)
    (L : hi.length=gs.length) :
    (paddedCoefficients low).length/(PublicSquarefreeDivision.mountedWidth p+1)=
      (ofDense (low++(hi++[a]))).natDegree-(ofDense (gs++[b])).natDegree := by
  have P := ofDense_degree (low++hi++[a]) (PublicHigherDerivativeTrim.canonical_kept (low++hi) a ha)
  have G := ofDense_degree (gs++[b]) (PublicHigherDerivativeTrim.canonical_kept gs b hb)
  change (paddedCoefficients low).length/(PublicRemainderCycle.mountedWidth p+1)=_
  rw [PublicRemainderFinite.span_records,← List.append_assoc,P,G]
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,L]

/-- This is the one term accounted by the mirrored row: when G is
monic, the existing actual cross update subtracts exactly
G·(lc(R)·X^shift), without reducing or dividing again. -/
theorem first_term_identity (low hi gs : List (ZMod p)) (a : ZMod p) (L : hi.length=gs.length) :
    let R := ofDense (low++(hi++[a]))
    let G := ofDense (gs++[1])
    let R' := ofDense (PublicRemainderSecond.secondCoeffs low (hi++[a]) (gs++[1]) 1 a)
    R=G*(C a*X^low.length)+R' := by
  dsimp only
  have L' : (hi++[a]).length=(gs++[(1 : ZMod p)]).length := by simp only [List.length_append,List.length_cons,List.length_nil,L]
  rw [PublicRemainderSecond.second_formula _ _ _ _ _ L',map_one,mul_one]
  ring

end Field

end PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientFirst
