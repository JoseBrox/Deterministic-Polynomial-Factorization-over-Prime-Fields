import FactorizationAlgebra.PublicQuotientFirst

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientResident

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicRemainderCancel (Align alignTick alignCost)
open PublicRemainderSecond (HoldDiff)
open PublicQuotientFirst (Keep divisionAt watch skeleton zeroCell)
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




def sameKind : PackedCell → PackedCell → Bool
  | .data _,.data _ | .sep,.sep => true
  | _,_ => false

def Shape (xs ys : List PackedCell) : Prop := List.Forall₂ (fun x y => sameKind x y=true) xs ys

theorem Shape.length {xs ys : List PackedCell} (h : Shape xs ys) : xs.length=ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem Shape.append {xs ys zs ws : List PackedCell} (h : Shape xs ys) (k : Shape zs ws) :
    Shape (xs++zs) (ys++ws) := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact List.Forall₂.cons a ih

theorem shape_skeleton (xs : List PackedCell) : Shape xs (skeleton xs) := by
  induction xs with
  | nil => exact .nil
  | cons c cs ih => exact .cons (by cases c <;> rfl) ih

theorem shape_packet {a b : List Bool} (L : a.length=b.length) : Shape (packet a) (packet b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .cons rfl .nil
    | cons h t => simp at L
  | cons c cs ih =>
    cases b with
    | nil => simp at L
    | cons d ds =>
      have K : cs.length=ds.length := by simpa using L
      exact .cons rfl (ih K)

namespace Mirror

structure Rail where
  align : Align
  q : PackedHead
  live : Bool

/-- The extra output tape is now resident. Only its head moves, with
a delimiter-kind guard: neither old coefficient cells nor cells in
the untouched suffix are written during the mirrored original walk. -/
def tick (s : Rail) : Rail × List Bool :=
  if !s.live then (s,[]) else
  let a := (alignTick s.align).1
  let bad := ({s with live := false},[])
  match s.align.mode with
  | .seekTarget =>
    match s.align.target.rest,s.q.rest with
    | c::_,d::ds =>
      if sameKind c d then (⟨a,⟨d::s.q.past,ds⟩,true⟩,[]) else bad
    | [],_ => (⟨a,s.q,true⟩,[])
    | _,_ => bad
  | .seekDivisor => (⟨a,s.q,true⟩,[])
  | .retreat =>
    match s.align.divisor.past,s.align.target.past,s.q.past with
    | [],_,_ => (⟨a,s.q,true⟩,[])
    | _::_,_::_,c::cs => (⟨a,⟨cs,c::s.q.rest⟩,true⟩,[])
    | _,_,_ => bad
  | .ready | .bad => (s,[])

private theorem seek (xs ys ps qs tail : List PackedCell) (g : PackedHead) (A : Shape xs ys) :
    execute tick (xs.length+1) ⟨⟨.seekTarget,⟨ps,xs⟩,g⟩,⟨qs,ys++tail⟩,true⟩ =
      (⟨⟨.seekDivisor,⟨xs.reverse++ps,[]⟩,g⟩,⟨ys.reverse++qs,tail⟩,true⟩,[]) := by
  induction A generalizing ps qs with
  | nil => rfl
  | @cons c d cs ds K A ih =>
    have E : tick ⟨⟨.seekTarget,⟨ps,c::cs⟩,g⟩,⟨qs,(d::ds)++tail⟩,true⟩ =
        (⟨⟨.seekTarget,⟨c::ps,cs⟩,g⟩,⟨d::qs,ds++tail⟩,true⟩,[]) := by
      simp [tick,K,alignTick]
    rw [List.length_cons]
    apply next E
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (c::ps) (d::qs)

private theorem seekDivisor (xs ps : List PackedCell) (t q : PackedHead) :
    execute tick (xs.length+1) ⟨⟨.seekDivisor,t,⟨ps,xs⟩⟩,q,true⟩ =
      (⟨⟨.retreat,t,⟨xs.reverse++ps,[]⟩⟩,q,true⟩,[]) := by
  induction xs generalizing ps with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons]
    apply next (step := tick) rfl
    simpa only [alignTick,List.reverse_cons,List.append_assoc,List.singleton_append] using ih (c::ps)

private theorem retreat (ts gs us ps qs tr gr qr : List PackedCell)
    (L : ts.length=gs.length) (U : ts.length=us.length) :
    execute tick (gs.length+1) ⟨⟨.retreat,⟨ts++ps,tr⟩,⟨gs,gr⟩⟩,⟨us++qs,qr⟩,true⟩ =
      (⟨⟨.ready,⟨ps,ts.reverse++tr⟩,⟨[],gs.reverse++gr⟩⟩,⟨qs,us.reverse++qr⟩,true⟩,[]) := by
  induction gs generalizing ts us tr gr qr with
  | nil =>
    cases ts with
    | nil =>
      cases us with
      | nil => rfl
      | cons c cs => simp at U
    | cons c ts => simp at L
  | cons d gs ih =>
    cases ts with
    | nil => simp at L
    | cons c ts =>
      cases us with
      | nil => simp at U
      | cons u us =>
        have le : ts.length=gs.length := by simpa using L
        have ue : ts.length=us.length := by simpa using U
        rw [List.length_cons]
        apply next (step := tick) rfl
        simpa only [alignTick,List.reverse_cons,List.append_assoc,List.singleton_append,List.append_eq,
          List.cons_append,List.nil_append] using ih ts us (c::tr) (d::gr) (u::qr) le ue

/-- Same actual Align clock and arithmetic positions, but no writes.
An arbitrary suffix of the resident quotient is still present. -/
theorem exact (early high ds qa qb tail : List PackedCell)
    (L : high.length=ds.length) (A : Shape early qa) (B : Shape high qb) :
    execute tick (alignCost (early++high).length ds.length)
      ⟨⟨.seekTarget,⟨[],early++high⟩,⟨[],ds⟩⟩,⟨[],(qa++qb)++tail⟩,true⟩ =
      (⟨⟨.ready,⟨early.reverse,high⟩,⟨[],ds⟩⟩,⟨qa.reverse,qb++tail⟩,true⟩,[]) := by
  have S := seek (early++high) (qa++qb) [] [] tail ⟨[],ds⟩ (A.append B)
  simp only [List.reverse_append,List.append_nil] at S
  have D := seekDivisor ds [] ⟨high.reverse++early.reverse,[]⟩ ⟨qb.reverse++qa.reverse,tail⟩
  simp only [List.append_nil] at D
  have L' : high.reverse.length=ds.reverse.length := by simpa only [List.length_reverse] using L
  have B' : high.reverse.length=qb.reverse.length := by simpa only [List.length_reverse] using B.length
  have U := retreat high.reverse ds.reverse qb.reverse early.reverse qa.reverse [] [] tail L' B'
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at U
  rw [alignCost,execute_add]
  simp only [execute_add tick ((early++high).length+1) (ds.length+1),S,D,U,List.nil_append]

end Mirror

inductive State where
  | first (s : PublicQuotientFirst.State)
  | looking (s : PublicSquarefreeDivision.State) (q : PackedHead)
  | walking (s : Mirror.Rail) (r k : WordHead) (h : HoldDiff)
  | recording (s : PublicQuotientFirst.Record.Rail) (f : Keep)
  | join0 (s : PublicSquarefreeDivision.State) (q : PackedHead)
  | join1 (s : PublicSquarefreeDivision.State) (q : PackedHead)
  | resume (s : PublicSquarefreeDivision.State) (q : PackedHead)
  | settled (s : PublicRemainderSettle.State) (q : PackedHead)

def firstDone : PublicQuotientFirst.State → Option State
  | .rejoined s q => some (.looking s q)
  | _ => none

def mirrorDone (s : Mirror.Rail) : Option Mirror.Rail :=
  match s.align.mode,s.live with
  | .ready,true => some s
  | _,_ => none

def afterMirror (s : Mirror.Rail) (r k : WordHead) (h : HoldDiff) : State :=
  .recording ⟨.write,h.coefficient,s.q⟩ (Keep.start s.align r k h)

def afterRecord (s : PublicQuotientFirst.Record.Rail) (f : Keep) : State :=
  .join0 (divisionAt (.aligning f.align f.ruler f.scratch) (f.hold s.coef)) s.q

/-- Only the first recorder owns the new blank lane. Its returned
resident lane and the already-started original subtraction are
consumed as-is. The second interception leaves the residue exactly
where it would be in the original division, then settles normally. -/
def tick : State → State × List Bool
  | .first s =>
    match firstDone s with
    | some z => (z,[])
    | none => let v := PublicQuotientFirst.tick s; (.first v.1,v.2)
  | .looking s q =>
    match watch s with
    | some (a,r,k,h) => (.walking ⟨a,q,true⟩ r k h,[])
    | none => let v := PublicSquarefreeDivision.tick s; (.looking v.1 q,v.2)
  | .walking s r k h =>
    match mirrorDone s with
    | some z => (afterMirror z r k h,[])
    | none => let v := Mirror.tick s; (.walking v.1 r k h,v.2)
  | .recording s f =>
    match PublicQuotientFirst.recordDone s with
    | some z => (afterRecord z f,[])
    | none => let v := PublicQuotientFirst.Record.tick s; (.recording v.1 f,v.2)
  | .join0 s q => let v := PublicSquarefreeDivision.tick s; (.join1 v.1 q,v.2)
  | .join1 s q => let v := PublicSquarefreeDivision.tick s; (.resume v.1 q,v.2)
  | .resume (.terminal z) q => (.settled z q,[])
  | .resume s q => let v := PublicSquarefreeDivision.tick s; (.resume v.1 q,v.2)
  | z@(.settled ..) => (z,[])

def fromRaw (p : Nat) (bs : List Bool) : State := .first (PublicQuotientFirst.fromRaw p bs)

theorem throughFirst (s : PublicQuotientFirst.State) (z : PublicSquarefreeDivision.State)
    (q : PackedHead) (out : List Bool) (n : Nat)
    (H : ChargedSegment PublicQuotientFirst.tick s (.rejoined z q) out n) :
    ChargedSegment tick (.first s) (.looking z q) out (n+1) := by
  apply reaches PublicQuotientFirst.tick tick firstDone State.first id _ _ _ _ _ _ _ _ H rfl
  · intro s j
    simp [tick,j]
  · intro s v j
    simp [tick,j]
  · intro s v j
    cases s <;> first | rfl | simp [firstDone] at j

/-- Original physical ticks between watched alignments. Each step
must be the real source transition, and must not hide an alignment
that the recorder should have intercepted. -/
inductive Quiet : PublicSquarefreeDivision.State → PublicSquarefreeDivision.State → Nat → List Bool → Prop
  | nil (s : PublicSquarefreeDivision.State) : Quiet s s 0 []
  | cons {s z : PublicSquarefreeDivision.State} {n : Nat} {out : List Bool}
      (N : watch s=none) (Q : Quiet (PublicSquarefreeDivision.tick s).1 z n out) :
      Quiet s z (n+1) ((PublicSquarefreeDivision.tick s).2++out)

theorem Quiet.original {s z : PublicSquarefreeDivision.State} {n : Nat} {out : List Bool}
    (H : Quiet s z n out) :
    execute PublicSquarefreeDivision.tick n s=(z,out) := by
  induction H with
  | nil => rfl
  | cons _ _ ih => simp only [execute.eq_2,ih]

theorem Quiet.lift {s z : PublicSquarefreeDivision.State} {n : Nat} {out : List Bool}
    (H : Quiet s z n out) (q : PackedHead) :
    execute tick n (.looking s q)=(.looking z q,out) := by
  induction H with
  | nil => rfl
  | cons N _ ih => simp only [execute.eq_2,tick,N,ih]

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

private theorem throughWrite (s z : PublicQuotientFirst.Record.Rail) (f : Keep) (n : Nat)
    (H : execute PublicQuotientFirst.Record.tick n s=(z,[])) (Q : PublicQuotientFirst.recordDone z=some z) :
    ChargedSegment tick (.recording s f) (afterRecord z f) [] (n+1) := by
  apply reaches PublicQuotientFirst.Record.tick tick PublicQuotientFirst.recordDone (fun s => .recording s f)
    (fun s => afterRecord s f) _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,H⟩ Q
  · intro s j
    simp [tick,j]
  · intro s v j
    simp [tick,j]
  · intro s v j
    cases A : s.mode <;> simp [PublicQuotientFirst.recordDone,PublicQuotientFirst.Record.tick,A] at j ⊢

private theorem joinTwo (s z : PublicSquarefreeDivision.State) (q : PackedHead)
    (H : execute PublicSquarefreeDivision.tick 2 s=(z,[])) :
    execute tick 2 (.join0 s q)=(.resume z q,[]) := by
  have E := congrArg (fun v => (State.resume v.1 q,v.2)) H
  simpa only [execute.eq_2,execute.eq_1,tick,List.append_nil] using E

private def divisionDone : PublicSquarefreeDivision.State → Option PublicRemainderSettle.State
  | .terminal z => some z
  | _ => none

/-- Once a second word has been returned, ordinary subtraction and
the real settle cleanup use exactly the old machine. The recorder
does not touch its q tape for a single one of those ticks. -/
theorem throughSettle (s : PublicSquarefreeDivision.State) (z : PublicRemainderSettle.State)
    (q : PackedHead) (out : List Bool) (n : Nat)
    (H : ChargedSegment PublicSquarefreeDivision.tick s (.terminal z) out n) :
    ChargedSegment tick (.resume s q) (.settled z q) out (n+1) := by
  apply reaches PublicSquarefreeDivision.tick tick divisionDone (fun s => .resume s q)
    (fun z => .settled z q) _ _ _ _ _ _ _ _ H rfl
  · intro s j
    cases s <;> first | rfl | simp [divisionDone] at j
  · intro s v j
    cases s <;> simp only [divisionDone,reduceCtorEq,Option.some.injEq] at j
    subst v
    rfl
  · intro s v j
    cases s <;> first | rfl | simp [divisionDone] at j

def recordCost (target divisor width prior : Nat) :=
  1+(alignCost target divisor+1)+(PublicQuotientFirst.Record.cost width prior+1)+2

/-- The watched CR seam uses the actual resident output. The step
replaces exactly one zero-framed lower row: both its earlier prefix
and the entire later suffix (including prior writes and gaps) are
unchanged. The original controller and held coefficient rejoin at
the exact same arithmetic state as without the recorder. -/
theorem resident_write (early : List PackedCell) (row bits : List Bool)
    (tail ds qa qb extra : List PackedCell)
    (L : (packet row++tail).length=ds.length) (H : row.length=bits.length)
    (A : Shape early qa) (B : Shape (packet row++tail) (PublicQuotientFirst.Record.zeroWord row++qb))
    (r k : WordHead) (old : HoldDiff) (E : old.coefficient=⟨[],bits⟩) :
    let high := packet row++tail
    let a : Align := ⟨.seekTarget,⟨[],early++high⟩,⟨[],ds⟩⟩
    let v := divisionAt (.aligning a r k) old
    let d : PublicRemainderCancel.Diff := ⟨.forward false false,⟨early.reverse,high⟩,⟨[],ds⟩,r,k⟩
    ChargedSegment tick
      (.looking v ⟨[],(qa++(PublicQuotientFirst.Record.zeroWord row++qb))++extra⟩)
      (.resume (divisionAt (.difference d) old) ⟨[],(qa++packet bits)++(qb++extra)⟩) []
      (recordCost (early++high).length ds.length bits.length qa.length) := by
  dsimp only
  let high := packet row++tail
  let a : Align := ⟨.seekTarget,⟨[],early++high⟩,⟨[],ds⟩⟩
  let z : Align := ⟨.ready,⟨early.reverse,high⟩,⟨[],ds⟩⟩
  let d : PublicRemainderCancel.Diff := ⟨.forward false false,⟨early.reverse,high⟩,⟨[],ds⟩,r,k⟩
  let v := divisionAt (.aligning a r k) old
  let f := Keep.start z r k old
  let q : PackedHead := ⟨[],(qa++(PublicQuotientFirst.Record.zeroWord row++qb))++extra⟩
  let dQ : PackedHead := ⟨[],(qa++packet bits)++(qb++extra)⟩
  have P : ChargedSegment tick (.looking v q) (.walking ⟨a,q,true⟩ r k old) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have AB := throughMirror _ _ r k old _ (Mirror.exact early high ds qa
    (PublicQuotientFirst.Record.zeroWord row++qb) extra L A B) rfl
  have AB' : ChargedSegment tick (.walking ⟨a,q,true⟩ r k old)
      (.recording ⟨.write,old.coefficient,⟨qa.reverse,PublicQuotientFirst.Record.zeroWord row++(qb++extra)⟩⟩ f)
      [] (alignCost (early++high).length ds.length+1) := by
    simpa only [afterMirror,a,q,f,List.append_assoc] using AB
  have R := throughWrite _ _ f _ (PublicQuotientFirst.Record.exact bits row qa (qb++extra) H) rfl
  have F : f.hold ⟨[],bits⟩=old := by
    cases old
    cases E
    rfl
  have R' : ChargedSegment tick
      (.recording ⟨.write,old.coefficient,⟨qa.reverse,PublicQuotientFirst.Record.zeroWord row++(qb++extra)⟩⟩ f)
      (.join0 (divisionAt (.aligning z r k) old) dQ) [] (PublicQuotientFirst.Record.cost bits.length qa.length+1) := by
    rw [E]
    simp only [afterRecord] at R
    rw [F] at R
    exact R
  have NN : high≠[] := by simp [high,packet,List.append_assoc]
  have DD : ds≠[] := by
    intro I
    have HN : 0<high.length := List.length_pos_iff.mpr NN
    rw [show high.length=ds.length from L,I] at HN
    exact (Nat.not_lt_zero _) HN
  have J := PublicQuotientFirst.rejoin_exact early high ds r k old NN DD
  have D : ChargedSegment tick (.join0 (divisionAt (.aligning z r k) old) dQ)
      (.resume (divisionAt (.difference d) old) dQ) [] 2 := ⟨2,Nat.le_refl _,joinTwo _ _ _ J⟩
  simpa only [recordCost,List.nil_append] using ((P.join AB').join R').join D

/-- The closed join uses the already returned first lane and only
actual original ticks up to the second watched seam. -/
theorem join_resident {start : PublicQuotientFirst.State} {s z u : PublicSquarefreeDivision.State}
    {q q' : PackedHead} {out before after : List Bool} {a b d e : Nat} {final : PublicRemainderSettle.State}
    (F : ChargedSegment PublicQuotientFirst.tick start (.rejoined s q) out a)
    (Q : Quiet s z b before)
    (W : ChargedSegment tick (.looking z q) (.resume u q') [] d)
    (R : ChargedSegment PublicSquarefreeDivision.tick u (.terminal final) after e) :
    ChargedSegment tick (.first start) (.settled final q') (out++before++after) (a+1+b+d+(e+1)) := by
  have A := throughFirst _ _ _ _ _ F
  have B : ChargedSegment tick (.looking s q) (.looking z q) before b := ⟨b,Nat.le_refl _,Q.lift _⟩
  have E := throughSettle _ _ q' _ _ R
  simpa only [List.append_nil] using ((A.join B).join W).join E

theorem settled_execute (s : PublicRemainderSettle.State) (q : PackedHead) (n : Nat) :
    execute tick n (.settled s q)=(.settled s q,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => exact next (step := tick) rfl n ih

section Field

variable {p : Nat} [Fact p.Prime]

omit [Fact (Nat.Prime p)] in
private theorem pad_append (xs ys : List (ZMod p)) :
    paddedCoefficients (xs++ys)=paddedCoefficients xs++paddedCoefficients ys := by
  simp only [paddedCoefficients,framedWords,List.map_append,List.flatMap_append]

private theorem pad_cons (a : ZMod p) (xs : List (ZMod p)) :
    paddedCoefficients (a::xs)=packet (canonicalBits (PublicSquarefreeDivision.mountedWidth p) a.val)++
      paddedCoefficients xs := by
  change packet (rawWord a++[false])++paddedCoefficients xs=_
  rw [PublicNonmonicPowerIngress.padded_word]
  rfl

/-- Select a lower row of the first write's genuine zero prefix.
That row is still untouched, while the previous recorded word
is literally retained later on the same tape. -/
theorem lower_slot (before after : List (ZMod p)) (a : ZMod p) (first : List Bool)
    (tail : List PackedCell) :
    (skeleton (paddedCoefficients (before++a::after))++packet first)++tail =
      (skeleton (paddedCoefficients before)++
        PublicQuotientFirst.Record.zeroWord (canonicalBits (PublicSquarefreeDivision.mountedWidth p) a.val))++
        ((skeleton (paddedCoefficients after)++packet first)++tail) := by
  simp only [pad_append,pad_cons,PublicQuotientFirst.Record.zeroWord,skeleton,List.map_append,List.append_assoc]

/-- A genuine continuing degree drop moves the next shifted write
strictly below the previous one; no runtime comparison is added. -/
theorem shift_decreases (R R' G : (ZMod p)[X]) (drop : R'.natDegree<R.natDegree)
    (eligible : G.natDegree≤R'.natDegree) :
    R'.natDegree-G.natDegree<R.natDegree-G.natDegree := by omega

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientResident
