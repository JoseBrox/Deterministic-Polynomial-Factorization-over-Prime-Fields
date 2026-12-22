import FactorizationAlgebra.PublicQuotientTerminal

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientLoop

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicHigherNormalizeRows (Row)
open PublicRemainderSecond (HoldDiff Workspace)
open PublicRemainderCancel (Align alignCost)
open PublicQuotientFirst (Keep divisionAt)
open PublicQuotientResident (Shape)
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





inductive State where
  | run (s : PublicQuotientResident.State)
  | emit (s : PublicQuotientTerminal.State)

def finish (s : PublicRemainderSettle.State) (q : PackedHead) : PublicQuotientTerminal.State :=
  match s with
  | .zero r g x b w =>
    match x.past,x.rest with
    | [],[] => .trim ⟨.seek,q⟩ ⟨r,g,x,b,w⟩
    | _,_ => .refused s q
  | _ => .refused s q

/-- Only an actual cleaned, canonical ready-again state can restart
the resident watch. The phase switch retains the exact continuation
and q head. Real terminal-zero states, including after one cut, go
straight to the existing trim. Neither the shift nor a cut counter
is passed to the runtime. -/
def route : PublicQuotientResident.State → Option State
  | .resume s@(.divide (.upstream (.ready .again ..))) q => some (.run (.looking s q))
  | .settled z q | .looking (.terminal z) q => some (.emit (finish z q))
  | .first (.prior (.singleton r x c b w) q) => some (.emit (.unit ⟨r,c,x,b,w⟩ q))
  | _ => none

def tick : State → State × List Bool
  | .run s =>
    match route s with
    | some z => (z,[])
    | none => let v := PublicQuotientResident.tick s; (.run v.1,v.2)
  | .emit s => let v := PublicQuotientTerminal.tick s; (.emit v.1,v.2)

def fromRaw (p : Nat) (bs : List Bool) : State :=
  .run (PublicQuotientResident.fromRaw p bs)

theorem reenter_again (r : Row) (g x : PackedHead) (b : WordHead) (w : Workspace) (q : PackedHead) :
    let s : PublicSquarefreeDivision.State := .divide (.upstream (.ready .again r g x b w))
    execute tick 1 (.run (.resume s q))=(.run (.looking s q),[]) := rfl

/-- Each prefix step is the exact original transition, with no
intercepted event hidden in a supplied execution budget. -/
inductive Quiet : PublicQuotientResident.State → PublicQuotientResident.State → Nat → List Bool → Prop
  | nil (s : PublicQuotientResident.State) : Quiet s s 0 []
  | cons {s z : PublicQuotientResident.State} {n : Nat} {ev : List Bool}
      (Q : route s=none) (H : Quiet (PublicQuotientResident.tick s).1 z n ev) :
      Quiet s z (n+1) ((PublicQuotientResident.tick s).2++ev)

theorem Quiet.original {s z : PublicQuotientResident.State} {n : Nat} {ev : List Bool}
    (H : Quiet s z n ev) : execute PublicQuotientResident.tick n s=(z,ev) := by
  induction H with
  | nil => rfl
  | cons _ _ ih => simp only [execute.eq_2,ih]

theorem Quiet.lift {s z : PublicQuotientResident.State} {n : Nat} {ev : List Bool}
    (H : Quiet s z n ev) : execute tick n (.run s)=(.run z,ev) := by
  induction H with
  | nil => rfl
  | cons Q _ ih => simp only [execute.eq_2,tick,Q,ih]

theorem throughEmit (s z : PublicQuotientTerminal.State) (n : Nat) (ev : List Bool)
    (A : execute PublicQuotientTerminal.tick n s=(z,ev)) :
    execute tick n (.emit s)=(.emit z,ev) := by
  induction n generalizing s ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at A
    rcases A with ⟨rfl,rfl⟩
    rfl
  | succ n ih =>
    let v := PublicQuotientTerminal.tick s
    let B := execute PublicQuotientTerminal.tick n v.1
    have I : B.1=z := (congrArg Prod.fst A)
    have E : v.2++B.2=ev := (congrArg Prod.snd A)
    have R := ih v.1 B.2 (Prod.ext I rfl)
    rw [execute.eq_2]
    change ((execute tick n (.emit v.1)).1,v.2++(execute tick n (.emit v.1)).2)=_
    rw [R]
    exact congrArg (fun o => (State.emit z,o)) E

private theorem throughMirror (s z : PublicQuotientResident.Mirror.Rail) (r k : WordHead) (h : HoldDiff) (n : Nat)
    (H : execute PublicQuotientResident.Mirror.tick n s=(z,[])) (Q : PublicQuotientResident.mirrorDone z=some z) :
    ChargedSegment tick (.run (.walking s r k h))
      (.run (PublicQuotientResident.afterMirror z r k h)) [] (n+1) := by
  apply reaches PublicQuotientResident.Mirror.tick tick PublicQuotientResident.mirrorDone (fun s => .run (.walking s r k h))
    (fun s => .run (PublicQuotientResident.afterMirror s r k h))
    _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,H⟩ Q
  · intro s j
    simp [tick,route,PublicQuotientResident.tick,j]
  · intro s v j
    simp [tick,route,PublicQuotientResident.tick,j]
  · intro s v j
    cases L : s.live <;> cases A : s.align.mode <;> simp [PublicQuotientResident.mirrorDone,PublicQuotientResident.Mirror.tick,L,A] at j ⊢

private theorem throughWrite (s z : PublicQuotientFirst.Record.Rail) (f : Keep) (n : Nat)
    (H : execute PublicQuotientFirst.Record.tick n s=(z,[])) (Q : PublicQuotientFirst.recordDone z=some z) :
    ChargedSegment tick (.run (.recording s f))
      (.run (PublicQuotientResident.afterRecord z f)) [] (n+1) := by
  apply reaches PublicQuotientFirst.Record.tick tick PublicQuotientFirst.recordDone
    (fun s => .run (.recording s f)) (fun s => .run (PublicQuotientResident.afterRecord s f))
    _ _ _ _ _ _ _ _ ⟨n,Nat.le_refl _,H⟩ Q
  · intro s j
    simp [tick,route,PublicQuotientResident.tick,j]
  · intro s v j
    simp [tick,route,PublicQuotientResident.tick,j]
  · intro s v j
    cases A : s.mode <;> simp [PublicQuotientFirst.recordDone,PublicQuotientFirst.Record.tick,A] at j ⊢

private theorem joinTwo (s z : PublicSquarefreeDivision.State) (q : PackedHead)
    (H : execute PublicSquarefreeDivision.tick 2 s=(z,[])) :
    execute tick 2 (.run (.join0 s q))=(.run (.resume z q),[]) := by
  have E := congrArg (fun v => (State.run (.resume v.1 q),v.2)) H
  simpa only [execute.eq_2,execute.eq_1,tick,route,PublicQuotientResident.tick,List.append_nil] using E

open PublicQuotientResident (recordCost)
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
      (.run (.looking v ⟨[],(qa++(PublicQuotientFirst.Record.zeroWord row++qb))++extra⟩))
      (.run (.resume (divisionAt (.difference d) old) ⟨[],(qa++packet bits)++(qb++extra)⟩)) []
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
  have P : ChargedSegment tick (.run (.looking v q)) (.run (.walking ⟨a,q,true⟩ r k old)) [] 1 :=
    ⟨1,Nat.le_refl _,rfl⟩
  have AB := throughMirror _ _ r k old _ (PublicQuotientResident.Mirror.exact early high ds qa
    (PublicQuotientFirst.Record.zeroWord row++qb) extra L A B) rfl
  have AB' : ChargedSegment tick (.run (.walking ⟨a,q,true⟩ r k old))
      (.run (.recording ⟨.write,old.coefficient,⟨qa.reverse,PublicQuotientFirst.Record.zeroWord row++(qb++extra)⟩⟩ f))
      [] (alignCost (early++high).length ds.length+1) := by
    simpa only [PublicQuotientResident.afterMirror,a,q,f,List.append_assoc] using AB
  have R := throughWrite _ _ f _ (PublicQuotientFirst.Record.exact bits row qa (qb++extra) H) rfl
  have F : f.hold ⟨[],bits⟩=old := by
    cases old
    cases E
    rfl
  have R' : ChargedSegment tick
      (.run (.recording ⟨.write,old.coefficient,⟨qa.reverse,PublicQuotientFirst.Record.zeroWord row++(qb++extra)⟩⟩ f))
      (.run (.join0 (divisionAt (.aligning z r k) old) dQ)) [] (PublicQuotientFirst.Record.cost bits.length qa.length+1) := by
    rw [E]
    simp only [PublicQuotientResident.afterRecord] at R
    rw [F] at R
    exact R
  have NN : high≠[] := by simp [high,packet,List.append_assoc]
  have DD : ds≠[] := by
    intro I
    have HN : 0<high.length := List.length_pos_iff.mpr NN
    rw [show high.length=ds.length from L,I] at HN
    exact (Nat.not_lt_zero _) HN
  have J := PublicQuotientFirst.rejoin_exact early high ds r k old NN DD
  have D : ChargedSegment tick (.run (.join0 (divisionAt (.aligning z r k) old) dQ))
      (.run (.resume (divisionAt (.difference d) old) dQ)) [] 2 := ⟨2,Nat.le_refl _,joinTwo _ _ _ J⟩
  simpa only [recordCost,List.nil_append] using ((P.join AB').join R').join D


/-- Join the watched cut to the genuine cleaned ready-again state
and its ordinary original suffix. Both Quiet legs consist of real
old ticks and certify that no watched phase was silently skipped. -/
theorem repeatable_cut {c u : PublicSquarefreeDivision.State}
    {z : PublicQuotientResident.State} {q q' : PackedHead}
    {r : Row} {g x : PackedHead} {b : WordHead} {w : Workspace}
    {before after : List Bool} {n cut k : Nat}
    (P : Quiet (.looking (.divide (.upstream (.ready .again r g x b w))) q) (.looking c q) n before)
    (C : ChargedSegment tick (.run (.looking c q)) (.run (.resume u q')) [] cut)
    (S : Quiet (.resume u q') z k after) :
    ChargedSegment tick (.run (.resume (.divide (.upstream (.ready .again r g x b w))) q))
      (.run z) (before++after) (1+n+cut+k) := by
  have E := reenter_again r g x b w q
  have A : ChargedSegment tick _ _ [] 1 := ⟨1,Nat.le_refl _,E⟩
  have B : ChargedSegment tick _ _ before n := ⟨n,Nat.le_refl _,P.lift⟩
  have D : ChargedSegment tick _ _ after k := ⟨k,Nat.le_refl _,S.lift⟩
  simpa only [List.nil_append,List.append_nil] using ((A.join B).join C).join D

section Field

variable {p : Nat} [Fact p.Prime]

def mountedWidth (p : Nat) := PublicSquarefreeDivision.mountedWidth p

/-- Final trim from the same existing resident lane at genuine zero.
The loop does not go back through the finite two-cut guard. -/
theorem trim_zero (r : Row) (g : PackedHead) (b : WordHead) (w : Workspace)
    (pre : List (ZMod p)) (a : ZMod p) (ha : a≠0) (k : Nat) :
    let q := paddedCoefficients ((pre++[a])++List.replicate k 0)
    let o : PublicQuotientTerminal.Saved := ⟨r,g,⟨[],[]⟩,b,w⟩
    ChargedSegment tick (.run (.settled (.zero r g ⟨[],[]⟩ b w) ⟨[],q⟩))
      (.emit (.ready o ⟨[],paddedCoefficients (pre++[a])⟩)) []
      (1+PublicQuotientTerminal.cost p q.length (paddedCoefficients pre).length k) := by
  dsimp only
  let q := paddedCoefficients ((pre++[a])++List.replicate k 0)
  let o : PublicQuotientTerminal.Saved := ⟨r,g,⟨[],[]⟩,b,w⟩
  have H := PublicQuotientTerminal.trim_actual o pre a ha k
  obtain ⟨i,B,E⟩ := H
  have Z := throughEmit _ _ i [] E
  have S : tick (.run (.settled (.zero r g ⟨[],[]⟩ b w) ⟨[],q⟩))=(.emit (.trim ⟨.seek,⟨[],q⟩⟩ o),[]) := rfl
  exact ⟨i+1,by omega,next S i Z⟩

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
    simp only [packet,List.length_append,List.length_map,canonicalBits_length,List.length_cons,
      List.length_nil]
    omega

private theorem shape_padded (xs ys : List (ZMod p)) (H : xs.length=ys.length) :
    Shape (paddedCoefficients xs) (paddedCoefficients ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact .nil
    | cons h t => simp at H
  | cons x xs ih =>
    cases ys with
    | nil => simp at H
    | cons y ys =>
      have E : xs.length=ys.length := by simpa using H
      rw [padded_cons,padded_cons]
      exact PublicQuotientResident.Shape.append
        (PublicQuotientResident.shape_packet (by rw [canonicalBits_length,canonicalBits_length])) (ih _ E)

private theorem zero_bits (n : Nat) : canonicalBits n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [canonicalBits,encode,List.map_cons,List.replicate_succ,List.cons.injEq]
    exact ⟨rfl,ih⟩

private theorem zero_word (a : ZMod p) :
    PublicQuotientFirst.Record.zeroWord (canonicalBits (mountedWidth p) a.val)=
    packet (canonicalBits (mountedWidth p) (0 : ZMod p).val) := by
  rw [PublicQuotientFirst.Record.zeroWord_shape,canonicalBits_length,ZMod.val_zero,zero_bits]
  simp [packet,List.map_replicate]

private theorem dense_append (xs ys : List (ZMod p)) :
    ofDense (xs++ys)=ofDense xs+X^xs.length*ofDense ys := by
  ext j
  rw [coeff_add,coeff_X_pow_mul']
  by_cases L : xs.length≤j
  · rw [ite_eq_left L]
    change (xs++ys)[j]?.getD 0=xs[j]?.getD 0+ys[j-xs.length]?.getD 0
    rw [List.getElem?_append_right L,List.getElem?_eq_none L,Option.getD_none,zero_add]
  · rw [ite_eq_right L,add_zero]
    change (xs++ys)[j]?.getD 0=xs[j]?.getD 0
    rw [List.getElem?_append_left (by omega)]

private theorem dense_cons (c : ZMod p) (xs : List (ZMod p)) :
    ofDense (c::xs)=C c+X*ofDense xs := by
  have E : ofDense [c]=C c := by
    ext i
    change ([c] : List (ZMod p))[i]?.getD 0=(C c).coeff i
    rw [coeff_C]
    cases i <;> simp
  change ofDense ([c]++xs)=_
  rw [dense_append,E]
  simp

/-- Writing an actually zero row changes the recorded polynomial by
exactly its one shifted term, preserving every other row. -/
theorem replace_zero (left right : List (ZMod p)) (a : ZMod p) :
    ofDense (left++a::right)=ofDense (left++0::right)+C a*X^left.length := by
  rw [dense_append,dense_append,dense_cons,dense_cons,map_zero,zero_add]
  ring

private theorem leading_dense (xs : List (ZMod p)) (a : ZMod p) (h : a≠0) :
    (ofDense (xs++[a])).leadingCoeff=a := by
  change (xs++[a])[(ofDense (xs++[a])).natDegree]?.getD 0=a
  rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept xs a h),
    List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel,
    List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

/-- Actual resident CR step with fixed-width packed R and G, and an
authenticated already-zero row in the persistent quotient. The
decoder identity is at precisely the offset that was written. It
carries both the new balance and the strict residue degree drop. -/
theorem mounted_cut (low hi gs pre following extra hr : List (ZMod p))
    (a pivot : ZMod p) (ha : a≠0) (hg : gs≠[])
    (L : hi.length=gs.length) (H : hi++[a]=pivot::hr)
    (Q : low.length=pre.length) (QH : hr.length=following.length)
    (r k : WordHead) (old : HoldDiff)
    (E : old.coefficient=⟨[],canonicalBits (mountedWidth p) a.val⟩)
    (F : (ZMod p)[X])
    (balance : F=ofDense (gs++[1])*ofDense (pre++0::(following++extra))+
      ofDense (low++(hi++[a]))) :
    let early := paddedCoefficients low
    let high := paddedCoefficients (hi++[a])
    let ds := paddedCoefficients ((gs++[1]).map (· * a))
    let mode : Align := ⟨.seekTarget,⟨[],early++high⟩,⟨[],ds⟩⟩
    let d : PublicRemainderCancel.Diff := ⟨.forward false false,⟨early.reverse,high⟩,⟨[],ds⟩,r,k⟩
    let Out := PublicRemainderSecond.secondCoeffs low (hi++[a]) (gs++[1]) 1 a
    ChargedSegment tick (.run (.looking (divisionAt (.aligning mode r k) old)
      ⟨[],paddedCoefficients (pre++0::(following++extra))⟩))
      (.run (.resume (divisionAt (.difference d) old)
        ⟨[],paddedCoefficients (pre++a::(following++extra))⟩)) []
      (recordCost (early++high).length ds.length (mountedWidth p) (paddedCoefficients pre).length)
    ∧ F=ofDense (gs++[1])*ofDense (pre++a::(following++extra))+ofDense Out
    ∧ (ofDense Out).natDegree<(ofDense (low++(hi++[a]))).natDegree := by
  dsimp only
  let w := mountedWidth p
  let bs := canonicalBits w pivot.val
  let as := canonicalBits w a.val
  let ds := paddedCoefficients ((gs++[1]).map (· * a))
  have hiEq : paddedCoefficients (hi++[a])=packet bs++paddedCoefficients hr := by
    rw [H,padded_cons]
  have len : (packet bs++paddedCoefficients hr).length=ds.length := by
    rw [← hiEq,padded_length]
    change (hi++[a]).length*(w+1)=(paddedCoefficients ((gs++[1]).map (· * a))).length
    rw [padded_length,List.length_map]
    simp only [List.length_append,List.length_cons,List.length_nil,L,w]
  have A := shape_padded low pre Q
  have B : Shape (packet bs++paddedCoefficients hr)
      (PublicQuotientFirst.Record.zeroWord bs++paddedCoefficients following) := by
    rw [zero_word]
    exact PublicQuotientResident.Shape.append
      (PublicQuotientResident.shape_packet (by simp only [bs,canonicalBits_length,w])) (shape_padded _ _ QH)
  have readOld : paddedCoefficients (pre++0::(following++extra))=
      (paddedCoefficients pre++(PublicQuotientFirst.Record.zeroWord bs++paddedCoefficients following))++
        paddedCoefficients extra := by
    rw [zero_word]
    simp only [padded_append,padded_cons,List.append_assoc]
  have readNew : paddedCoefficients (pre++a::(following++extra))=
      (paddedCoefficients pre++packet as)++(paddedCoefficients following++paddedCoefficients extra) := by
    simp only [padded_append,padded_cons,List.append_assoc,as,w]
  have raw := resident_write (paddedCoefficients low) bs as (paddedCoefficients hr) ds
    (paddedCoefficients pre) (paddedCoefficients following) (paddedCoefficients extra)
    len (by simp only [bs,as,canonicalBits_length]) A B r k old E
  have Fst := PublicQuotientFirst.first_term_identity low hi gs a L
  dsimp only at Fst
  refine ⟨?_,?_,?_⟩
  · rw [readOld,readNew,hiEq]
    simpa only [as,canonicalBits_length] using raw
  · rw [replace_zero pre (following++extra) a,← Q]
    linear_combination balance + Fst
  · let R := ofDense (low++(hi++[a]))
    let G := ofDense (gs++[1])
    have hdR : R.natDegree=low.length+hi.length := by
      change (ofDense (low++(hi++[a]))).natDegree=_
      rw [← List.append_assoc,ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept (low++hi) a ha)]
      simp
    have hdG : G.natDegree=gs.length := by
      change (ofDense (gs++[1])).natDegree=_
      rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept gs 1 one_ne_zero)]
      simp
    have hpos : 0<R.natDegree := by
      rw [hdR,L]
      have hp := List.length_pos_iff.mpr hg
      omega
    have ge : G.natDegree≤R.natDegree := by rw [hdG,hdR,L]; omega
    have shift : R.natDegree-G.natDegree=low.length := by rw [hdR,hdG,L]; omega
    have RL : R.leadingCoeff=a := by
      change (ofDense (low++(hi++[a]))).leadingCoeff=a
      rw [← List.append_assoc]
      exact leading_dense _ a ha
    have GleadEq : G.leadingCoeff=1 := PublicSquarefreeDivision.monic_dense gs
    have E := PublicRemainderSecond.second_degree hpos ge
    rw [RL,GleadEq,shift] at E
    rw [PublicRemainderSecond.second_formula _ _ _ _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,L])]
    exact E

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicQuotientLoop
