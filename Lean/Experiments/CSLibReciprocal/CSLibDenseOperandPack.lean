import CSLibReciprocalSpread
import PrimeFieldFactorization.RadixInputEmitter

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing

/-- Raw source, payload ruler, packed destination, padding ruler are the
four start-allocated physical pairs. The rewind selector is finite. -/
inductive DensePackPhase where
  | choose | body (copy : Bool) | startBack (sel : Fin 3) | back (sel : Fin 3) | ready | bad

private def denseRuler (copy : Bool) : Fin 4 := if copy then 1 else 3
private def denseRewind (sel : Fin 3) : Fin 4 := (![1,3,2] : Fin 3 → Fin 4) sel
private def denseNext (sel : Fin 3) : DensePackPhase :=
  if sel=0 then .body false else if sel=1 then .choose else .ready

private def denseOne (i : Fin 4) (a : ReciprocalHighHeadAction) : Fin 4 → ReciprocalHighHeadAction :=
  Function.update (fun _ => .stay) i a

private def denseForward (rd : Fin 4 → Bool → Bool) (copy : Bool) (i : Fin 4) :
    ReciprocalHighHeadAction :=
  if i=denseRuler copy then .keep .right else
  if i=2 then .append (copy && rd 0 true) else
  if i=0 && copy then .keep .right else .stay

/-- One finite current-bit row. Occupied false is data; only absent
occupancy selects EOF. Every left boundary is read on a paid move. -/
def densePackPlan (rd : Fin 4 → Bool → Bool) : DensePackPhase →
    DensePackPhase × (Fin 4 → ReciprocalHighHeadAction)
  | .choose => (if rd 0 false then .body true else .startBack 2,fun _ => .stay)
  | .body c =>
    if rd (denseRuler c) false then
      if c && !rd 0 false then (.bad,fun _ => .stay)
      else (.body c,denseForward rd c)
    else (.startBack (if c then 0 else 1),fun _ => .stay)
  | .startBack j => (.back j,denseOne (denseRewind j) (.keep .left))
  | .back j =>
    if rd (denseRewind j) false then (.back j,denseOne (denseRewind j) (.keep .left))
    else (denseNext j,denseOne (denseRewind j) (.keep .right))
  | .ready => (.ready,fun _ => .stay)
  | .bad => (.bad,fun _ => .stay)

private abbrev DenseLocal := DensePackPhase × (Fin 4 → BaseBitPair)

private def denseLocalTick (s : DenseLocal) : DenseLocal × List Bool :=
  let g := densePackPlan (fun i v => (s.2 i v).current) s.1
  ((g.1,fun i => reciprocalHighHeadApply (g.2 i) (s.2 i)),[])

private theorem localStep {s t u : DenseLocal} {n : Nat}
    (H : denseLocalTick s=(t,[])) (T : execute denseLocalTick n t=(u,[])) :
    execute denseLocalTick (1+n) s=(u,[]) := by
  rw [Nat.add_comm,execute.eq_2,H]
  change ((execute denseLocalTick n t).1,[]++(execute denseLocalTick n t).2)=_
  rw [T]
  rfl

private theorem localJoin {s t u : DenseLocal} {m n : Nat}
    (H : execute denseLocalTick m s=(t,[])) (T : execute denseLocalTick n t=(u,[])) :
    execute denseLocalTick (m+n) s=(u,[]) := by
  rw [execute_add,H]
  change ((execute denseLocalTick n t).1,[]++(execute denseLocalTick n t).2)=_
  rw [T]
  rfl

private theorem denseStay (s : Fin 4 → BaseBitPair) :
    (fun i => reciprocalHighHeadApply .stay (s i))=s := rfl

private theorem denseKeep (p : BaseBitPair) (d : ContinuationBitMove) :
    reciprocalHighHeadApply (.keep d) p=wordBitKeep p d := rfl

private theorem denseBackStep (s : Fin 4 → BaseBitPair) (j : Fin 3) (o : Bool)
    (O : (s (denseRewind j) false).current=o) :
    denseLocalTick (.back j,s)=
      (((if o then .back j else denseNext j),Function.update s (denseRewind j)
          (wordBitKeep (s (denseRewind j)) (if o then .left else .right))),[]) := by
  unfold denseLocalTick
  simp only [densePackPlan,O]
  cases o <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    congr 2
    funext i
    by_cases E : i=denseRewind j
    · subst i; simp only [denseOne,Function.update_self,denseKeep]
    · simp only [denseOne,Function.update_of_ne E]; rfl

private theorem denseLeftStart (s : Fin 4 → BaseBitPair) (j : Fin 3) :
    denseLocalTick (.startBack j,s)=((.back j,Function.update s (denseRewind j)
      (wordBitKeep (s (denseRewind j)) .left)),[]) := by
  unfold denseLocalTick
  simp only [densePackPlan]
  congr 2
  funext i
  by_cases E : i=denseRewind j
  · subst i; simp only [denseOne,Function.update_self,denseKeep]
  · simp only [denseOne,Function.update_of_ne E]; rfl

private theorem denseProbe (j : Fin 3) (s : Fin 4 → BaseBitPair)
    (seen rem : List Bool) (x : Bool) (V : WordBitView (s (denseRewind j)) ⟨seen,x::rem⟩) :
    ∃ t, execute denseLocalTick (seen.length+2) (.back j,s)=((denseNext j,t),[]) ∧
      WordBitView (t (denseRewind j)) ⟨[],seen.reverse++x::rem⟩ ∧
      ∀ i, i≠denseRewind j → t i=s i := by
  let k := denseRewind j
  induction seen generalizing s rem x with
  | nil =>
    let u := Function.update s k (wordBitKeep (s k) .left)
    have E := denseBackStep s j true (V.current false)
    have O : (u k false).current=false := by
      simp only [u,Function.update_self]
      exact congrFun (wordBitView_probeEmpty _ _ V) false
    have H := denseBackStep u j false O
    let t := Function.update u k (wordBitKeep (u k) .right)
    change denseLocalTick (.back j,u)=((denseNext j,t),[]) at H
    exact ⟨t,localStep E (localStep (n:=0) H rfl),by
      simp only [t,u,k,Function.update_self,List.reverse_nil,List.nil_append]
      exact wordBitView_restoreEmpty _ _ V,fun i I => by simp only [t,u,k,Function.update_of_ne I]⟩
  | cons a rest IH =>
    let u := Function.update s k (wordBitKeep (s k) .left)
    have E := denseBackStep s j true (V.current false)
    have U : WordBitView (u k) ⟨rest,a::x::rem⟩ := by
      simp only [u,Function.update_self]
      exact wordBitView_moveLeft _ _ _ _ V
    obtain ⟨t,T,R,K⟩ := IH u (x::rem) a U
    exact ⟨t,by simpa only [List.length_cons,Nat.add_left_comm,Nat.add_comm] using localStep E T,
      by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using R,
      fun i I => (K i I).trans (by simp only [u,k,Function.update_of_ne I])⟩

private theorem denseRewindRun (j : Fin 3) (s : Fin 4 → BaseBitPair) (seen rem : List Bool)
    (V : WordBitView (s (denseRewind j)) ⟨seen,rem⟩) :
    ∃ t, execute denseLocalTick (seen.length+2) (.startBack j,s)=((denseNext j,t),[]) ∧
      WordBitView (t (denseRewind j)) ⟨[],seen.reverse++rem⟩ ∧
      ∀ i, i≠denseRewind j → t i=s i := by
  let k := denseRewind j
  let u := Function.update s k (wordBitKeep (s k) .left)
  have E := denseLeftStart s j
  cases seen with
  | nil =>
    have O : (u k false).current=false := by
      simp only [u,Function.update_self]
      exact congrFun (wordBitView_probeEmpty _ _ V) false
    have H := denseBackStep u j false O
    let t := Function.update u k (wordBitKeep (u k) .right)
    exact ⟨t,localStep E (localStep (n:=0) H rfl),by
      simp only [t,u,k,Function.update_self,List.reverse_nil,List.nil_append]
      exact wordBitView_restoreEmpty _ _ V,fun i I => by simp only [t,u,k,Function.update_of_ne I]⟩
  | cons a rest =>
    have U : WordBitView (u k) ⟨rest,a::rem⟩ := by
      simp only [u,Function.update_self]
      exact wordBitView_moveLeft _ _ _ _ V
    obtain ⟨t,T,R,K⟩ := denseProbe j u rest rem a U
    exact ⟨t,by simpa only [List.length_cons,Nat.add_left_comm,Nat.add_comm] using localStep E T,
      by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using R,
      fun i I => (K i I).trans (by simp only [u,k,Function.update_of_ne I])⟩

private theorem denseCopyRun (s : Fin 4 → BaseBitPair) (bits w tail seen widthPast outPast : List Bool)
    (L : bits.length=w.length)
    (R : WordBitView (s 0) ⟨seen,bits++tail⟩) (W : WordBitView (s 1) ⟨widthPast,w⟩)
    (X : WordBitView (s 2) ⟨outPast,[]⟩) :
    ∃ t, execute denseLocalTick (w.length+1) (.body true,s)=((.startBack 0,t),[]) ∧
      WordBitView (t 0) ⟨bits.reverse++seen,tail⟩ ∧
      WordBitView (t 1) ⟨w.reverse++widthPast,[]⟩ ∧
      WordBitView (t 2) ⟨bits.reverse++outPast,[]⟩ ∧ t 3=s 3 := by
  induction bits generalizing s w seen widthPast outPast with
  | nil =>
    cases w with
    | nil =>
      have B : (s 1 false).current=false := W.current false
      have E : denseLocalTick (.body true,s)=((.startBack 0,s),[]) := by
        simp [denseLocalTick,densePackPlan,denseRuler,B,denseStay]
      exact ⟨s,localStep (n:=0) E rfl,R,W,X,rfl⟩
    | cons a as => simp at L
  | cons x xs IH =>
    cases w with
    | nil => simp at L
    | cons a as =>
      have R₀ : (s 0 false).current=true := R.current false
      have R₁ : (s 0 true).current=x := R.current true
      have W₀ : (s 1 false).current=true := W.current false
      let u : Fin 4 → BaseBitPair :=
        ![wordBitKeep (s 0) .right,wordBitKeep (s 1) .right,wordBitMove (s 2) (wordBitCode x) .right,s 3]
      have E : denseLocalTick (.body true,s)=((.body true,u),[]) := by
        simp only [denseLocalTick,densePackPlan,denseRuler,R₀,W₀,ite_true,Bool.not_true,
          Bool.and_false,Bool.false_eq_true,ite_false]
        congr 2
        funext i
        fin_cases i <;> try rfl
        change wordBitMove (s 2) (wordBitCode ((s 0 true).current)) .right=_
        rw [R₁]
        rfl
      obtain ⟨t,T,Ru,Wu,Xu,K⟩ := IH u as _ _ _ (by simpa only [List.length_cons,Nat.succ_inj] using L)
        (wordBitView_gather _ _ _ _ R) (wordBitView_gather _ _ _ _ W) (wordBitView_writeRight _ _ _ X)
      refine ⟨t,?_,?_,?_,?_,K⟩
      · simpa only [List.length_cons,Nat.add_comm,Nat.add_assoc] using localStep E T
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using Ru
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using Wu
      · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using Xu

private theorem densePadRun (s : Fin 4 → BaseBitPair) (w widthPast outPast : List Bool)
    (W : WordBitView (s 3) ⟨widthPast,w⟩) (X : WordBitView (s 2) ⟨outPast,[]⟩) :
    ∃ t, execute denseLocalTick (w.length+1) (.body false,s)=((.startBack 1,t),[]) ∧
      t 0=s 0 ∧ t 1=s 1 ∧ WordBitView (t 3) ⟨w.reverse++widthPast,[]⟩ ∧
      WordBitView (t 2) ⟨List.replicate w.length false++outPast,[]⟩ := by
  induction w generalizing s widthPast outPast with
  | nil =>
    have B : (s 3 false).current=false := W.current false
    have E : denseLocalTick (.body false,s)=((.startBack 1,s),[]) := by
      simp [denseLocalTick,densePackPlan,denseRuler,B,denseStay]
    exact ⟨s,localStep (n:=0) E rfl,rfl,rfl,W,X⟩
  | cons a as IH =>
    have W₀ : (s 3 false).current=true := W.current false
    let u : Fin 4 → BaseBitPair :=
      ![s 0,s 1,wordBitMove (s 2) (wordBitCode false) .right,wordBitKeep (s 3) .right]
    have E : denseLocalTick (.body false,s)=((.body false,u),[]) := by
      simp only [denseLocalTick,densePackPlan,denseRuler,W₀,ite_true,
        Bool.false_and,Bool.false_eq_true,ite_false]
      congr 2
      funext i
      fin_cases i <;> rfl
    obtain ⟨t,T,A,B,Wu,Xu⟩ := IH u _ _
      (wordBitView_gather _ _ _ _ W) (wordBitView_writeRight _ _ false X)
    refine ⟨t,?_,A,B,?_,?_⟩
    · simpa only [List.length_cons,Nat.add_comm,Nat.add_assoc] using localStep E T
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using Wu
    · simpa only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append] using Xu


private theorem denseRecord (s : Fin 4 → BaseBitPair) (bits w p tail seen dest : List Bool)
    (L : bits.length=w.length) (Pos : 0<w.length)
    (R : WordBitView (s 0) ⟨seen,bits++tail⟩) (W : WordBitView (s 1) ⟨[],w⟩)
    (D : WordBitView (s 2) ⟨dest,[]⟩) (P : WordBitView (s 3) ⟨[],p⟩) :
    ∃ t, execute denseLocalTick (2*(w.length+p.length)+7) (.choose,s)=((.choose,t),[]) ∧
      WordBitView (t 0) ⟨bits.reverse++seen,tail⟩ ∧ WordBitView (t 1) ⟨[],w⟩ ∧
      WordBitView (t 2) ⟨(bits++List.replicate p.length false).reverse++dest,[]⟩ ∧
      WordBitView (t 3) ⟨[],p⟩ := by
  have H : (s 0 false).current=true := by
    cases bits with
    | nil => simp at L; omega
    | cons x xs => exact R.current false
  have Enter : denseLocalTick (.choose,s)=((.body true,s),[]) := by
    simp [denseLocalTick,densePackPlan,H,denseStay]
  obtain ⟨a,A,Ra,Wa,Da,Pa⟩ := denseCopyRun s bits w tail seen [] dest L R W D
  simp only [List.append_nil] at Wa
  obtain ⟨b,B,Wb,Kb⟩ := denseRewindRun 0 a w.reverse [] Wa
  have Db : WordBitView (b 2) ⟨bits.reverse++dest,[]⟩ := by rw [Kb 2 (by decide)]; exact Da
  have Pb : WordBitView (b 3) ⟨[],p⟩ := by rw [Kb 3 (by decide),Pa]; exact P
  obtain ⟨c,C,Rc,Wc,Pc,Dc⟩ := densePadRun b p [] _ Pb Db
  simp only [List.append_nil] at Pc
  obtain ⟨t,T,Pt,Kt⟩ := denseRewindRun 1 c p.reverse [] Pc
  have Count : 2*(w.length+p.length)+7 =
      1+((w.length+1)+(w.reverse.length+2+((p.length+1)+(p.reverse.length+2)))) := by
    simp only [List.length_reverse]
    omega
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · rw [Count]
    exact localStep Enter (localJoin A (localJoin B (localJoin C T)))
  · rw [Kt 0 (by decide),Rc,Kb 0 (by decide)]
    exact Ra
  · rw [Kt 1 (by decide),Wc]
    change WordBitView (b 1) ⟨[],w.reverse.reverse++[]⟩ at Wb
    simpa only [List.reverse_reverse,List.append_nil] using Wb
  · rw [Kt 2 (by decide)]
    simpa only [List.reverse_append,List.reverse_replicate,List.append_assoc] using Dc
  · change WordBitView (t 3) ⟨[],p.reverse.reverse++[]⟩ at Pt
    simpa only [List.reverse_reverse,List.append_nil] using Pt

private theorem denseAll (s : Fin 4 → BaseBitPair)
    (records : List (List Bool)) (w p seen dest : List Bool)
    (Shape : ∀ bits ∈ records, bits.length=w.length) (Pos : 0<w.length)
    (R : WordBitView (s 0) ⟨seen,records.flatten⟩) (W : WordBitView (s 1) ⟨[],w⟩)
    (D : WordBitView (s 2) ⟨dest,[]⟩) (P : WordBitView (s 3) ⟨[],p⟩) :
    ∃ t, execute denseLocalTick ((2*(w.length+p.length)+7)*records.length) (.choose,s)=((.choose,t),[]) ∧
      WordBitView (t 0) ⟨records.flatten.reverse++seen,[]⟩ ∧ WordBitView (t 1) ⟨[],w⟩ ∧
      WordBitView (t 2) ⟨(radixPadded p.length records).reverse++dest,[]⟩ ∧ WordBitView (t 3) ⟨[],p⟩ := by
  induction records generalizing s seen dest with
  | nil => exact ⟨s,rfl,R,W,D,P⟩
  | cons bits records IH =>
    obtain ⟨a,A,Ra,Wa,Da,Pa⟩ := denseRecord s bits w p records.flatten seen dest
      (Shape bits List.mem_cons_self) Pos R W D P
    obtain ⟨b,B,Rb,Wb,Db,Pb⟩ := IH a _ _ (fun x H => Shape x (List.mem_cons_of_mem _ H)) Ra Wa Da Pa
    refine ⟨b,?_,?_,Wb,?_,Pb⟩
    · rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact localJoin A B
    · simpa only [List.flatten_cons,List.reverse_append,List.append_assoc] using Rb
    · simpa only [radixPadded,List.flatMap_cons,List.reverse_append,List.append_assoc] using Db

private def densePrivate (m n : Lean.Name) : Lean.Name := (Lean.Name.num (`_private ++ m) 0) ++ n

local macro "dense_origin " m:ident x:ident : term =>
  pure ⟨Lean.mkIdent (densePrivate m.getId x.getId)⟩

/-- The measured physical schedule includes two paid left probes per
coefficient, the real raw EOF gate and one packed-output rewind. -/
def densePackClock (w pad count : Nat) : Nat := (3*(w+pad)+7)*count+3

private theorem denseFinish (s : Fin 4 → BaseBitPair)
    (records : List (List Bool)) (w p : List Bool)
    (Shape : ∀ bits ∈ records, bits.length=w.length) (Pos : 0<w.length)
    (R : WordBitView (s 0) ⟨[],records.flatten⟩) (W : WordBitView (s 1) ⟨[],w⟩)
    (D : WordBitView (s 2) ⟨[],[]⟩) (P : WordBitView (s 3) ⟨[],p⟩) :
    ∃ t, execute denseLocalTick (densePackClock w.length p.length records.length) (.choose,s)=((.ready,t),[]) ∧
      WordBitView (t 0) ⟨records.flatten.reverse,[]⟩ ∧ WordBitView (t 1) ⟨[],w⟩ ∧
      WordBitView (t 2) ⟨[],radixPadded p.length records⟩ ∧ WordBitView (t 3) ⟨[],p⟩ := by
  obtain ⟨a,A,Ra,Wa,Da,Pa⟩ := denseAll s records w p [] [] Shape Pos R W D P
  simp only [List.append_nil] at Ra Da
  have Empty : (a 0 false).current=false := Ra.current false
  have EOF : denseLocalTick (.choose,a)=((.startBack 2,a),[]) := by
    simp [denseLocalTick,densePackPlan,Empty,denseStay]
  obtain ⟨t,T,Dt,K⟩ := denseRewindRun 2 a (radixPadded p.length records).reverse [] Da
  have L := (dense_origin PrimeFieldFactorization.RadixInputEmitter
    PrimeFieldTapeLedger.ReducedAddTape.radixPaddedLength) records w.length p.length Shape
  have Count : densePackClock w.length p.length records.length=
      (2*(w.length+p.length)+7)*records.length+(1+((radixPadded p.length records).reverse.length+2)) := by
    rw [List.length_reverse,L,densePackClock]
    ring
  refine ⟨t,?_,?_,?_,?_,?_⟩
  · rw [Count]
    exact localJoin A (localStep EOF T)
  · rwa [K 0 (by decide)]
  · rwa [K 1 (by decide)]
  · change WordBitView (t 2) ⟨[],(radixPadded p.length records).reverse.reverse++[]⟩ at Dt
    simpa only [List.reverse_reverse,List.append_nil] using Dt
  · rwa [K 3 (by decide)]


abbrev DensePackFixed (n : Nat) := DensePackPhase × (Fin n → Tape Bool)

private def denseSharedRow {k : Nat} {Lane : Type} [DecidableEq Lane]
    (ports : Fin 4 ↪ Lane) (rd : Fin 4 → Bool → Bool) (g : Fin 4 → ReciprocalHighHeadAction) :
    ToomFixedScheduleAddr k Lane → Option (Bool × ContinuationBitMove) :=
  (dense_origin CSLibReciprocalSpread PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.spreadFixedRow) ports rd g

/-- Apply the exact same physical row dictionary as the mounted spread.
Unselected tapes have no applied action, even when nonblank. -/
def densePackFixedTick {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (s : DensePackFixed n) : DensePackFixed n × List Bool :=
  let rd := fun i v => (s.2 (number.symm (.inl (ports i,v)))).head
  let g := densePackPlan rd s.1
  ((g.1,toomFixedApplyRow number s.2 (denseSharedRow ports rd g.2)),[])

private def denseAligned {k n : Nat} {Lane : Type}
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (s : DenseLocal) (t : DensePackFixed n) : Prop :=
  s.1=t.1 ∧ ∀ i v, t.2 (number.symm (.inl (ports i,v)))=toomStandardBitTape (s.2 i v)

private theorem denseFixedStep {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (s : DenseLocal) (t : DensePackFixed n) (B : denseAligned number ports s t) :
    denseAligned number ports (denseLocalTick s).1 (densePackFixedTick number ports t).1 ∧
    ∀ a, spreadParked ports a → (densePackFixedTick number ports t).1.2 (number.symm a)=t.2 (number.symm a) := by
  let rd := fun i v => (s.2 i v).current
  have E : (fun i v => (t.2 (number.symm (.inl (ports i,v)))).head)=rd := by
    funext i v
    rw [B.2]
    rfl
  let g := densePackPlan rd s.1
  unfold densePackFixedTick denseLocalTick
  simp only [E,←B.1]
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro i v
    unfold toomFixedApplyRow
    dsimp only [Prod.snd]
    rw [Equiv.apply_symm_apply,B.2]
    change _ = toomStandardBitTape (reciprocalHighHeadApply (g.2 i) (s.2 i) v)
    have Here := (dense_origin CSLibReciprocalSpread
      PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.spreadPickHere) ports i
    have J : denseSharedRow (k:=k) ports rd g.2 (.inl (ports i,v))=
        reciprocalHighHeadInstruction (g.2 i) (rd i) v := by
      change ((dense_origin CSLibReciprocalSpread PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.spreadPick)
        ports (ports i)).bind _=_
      rw [Here]
      rfl
    change (dense_origin FactorizationAlgebra.MountedToomFixedSchedule
      PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleApply) (toomStandardBitTape (s.2 i v))
      (denseSharedRow (k:=k) ports rd g.2 (.inl (ports i,v)))=_
    rw [J]
    unfold reciprocalHighHeadApply
    cases I : reciprocalHighHeadInstruction (g.2 i) (rd i) v with
    | none => rfl
    | some row =>
      obtain ⟨write,move⟩ := row
      exact toomStandardBitInstruction_eq (s.2 i v) write move
  · intro a H
    unfold toomFixedApplyRow
    rw [Equiv.apply_symm_apply]
    have K : denseSharedRow ports rd g.2 a=none := by
      rcases a with ⟨j,v⟩|q
      · change ((dense_origin CSLibReciprocalSpread PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.spreadPick)
            ports j).bind _=_
        rw [(dense_origin CSLibReciprocalSpread PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.spreadPickAway)
          ports j H]
        rfl
      · rfl
    rw [K]
    rfl

private theorem denseFixedRun {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (ticks : Nat) (s : DenseLocal) (t : DensePackFixed n) (B : denseAligned number ports s t) :
    denseAligned number ports (execute denseLocalTick ticks s).1 (execute (densePackFixedTick number ports) ticks t).1 ∧
    ∀ a, spreadParked ports a →
      (execute (densePackFixedTick number ports) ticks t).1.2 (number.symm a)=t.2 (number.symm a) := by
  induction ticks generalizing s t with
  | zero => exact ⟨B,fun _ _ => rfl⟩
  | succ ticks IH =>
    obtain ⟨E,K⟩ := denseFixedStep number ports s t B
    obtain ⟨F,L⟩ := IH _ _ E
    exact ⟨F,fun a H => (L a H).trans (K a H)⟩

private theorem denseFixedQuiet {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (ticks : Nat) (s : DensePackFixed n) : (execute (densePackFixedTick number ports) ticks s).2=[] := by
  induction ticks generalizing s with
  | zero => rfl
  | succ ticks IH =>
    rw [execute.eq_2]
    exact IH _

/-- A destination is written only through actual occupied/data cells of
the initially blank pair. The existing ambient board is never rebuilt. -/
theorem mountedDenseOperandPack {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (bank : Fin n → Tape Bool) (s : Fin 4 → BaseBitPair) (records : List (List Bool)) (w p : List Bool)
    (Mount : ∀ i v, bank (number.symm (.inl (ports i,v)))=toomStandardBitTape (s i v))
    (Shape : ∀ bits ∈ records, bits.length=w.length) (Pos : 0<w.length)
    (R : WordBitView (s 0) ⟨[],records.flatten⟩) (W : WordBitView (s 1) ⟨[],w⟩)
    (D : WordBitView (s 2) ⟨[],[]⟩) (P : WordBitView (s 3) ⟨[],p⟩) :
    ∃ t : Fin 4 → BaseBitPair, let z := execute (densePackFixedTick number ports) (densePackClock w.length p.length records.length) (.choose,bank)
      z.1.1=.ready ∧ z.2=[] ∧
      (∀ i v, z.1.2 (number.symm (.inl (ports i,v)))=toomStandardBitTape (t i v)) ∧
      WordBitView (t 0) ⟨records.flatten.reverse,[]⟩ ∧ WordBitView (t 1) ⟨[],w⟩ ∧
      WordBitView (t 2) ⟨[],radixPadded p.length records⟩ ∧ WordBitView (t 3) ⟨[],p⟩ ∧
      ∀ a, spreadParked ports a → z.1.2 (number.symm a)=bank (number.symm a) := by
  obtain ⟨t,T,OutR,OutW,OutD,OutP⟩ := denseFinish s records w p Shape Pos R W D P
  have A : denseAligned number ports (.choose,s) (.choose,bank) := ⟨rfl,Mount⟩
  obtain ⟨E,K⟩ := denseFixedRun number ports (densePackClock w.length p.length records.length) _ _ A
  rw [T] at E
  exact ⟨t,E.1.symm,denseFixedQuiet number ports _ _,E.2,OutR,OutW,OutD,OutP,K⟩


inductive DensePairPhase where
  | left (p : DensePackPhase) | right (p : DensePackPhase)

abbrev DensePairFixed (n : Nat) := DensePairPhase × (Fin n → Tape Bool)

private def denseSettled (p : DensePackPhase) : Bool :=
  match p with | .ready => true | _ => false

/-- Both operands use one actual tape bank and one finite controller.
Only an original reached left-ready phase can take the stationary gate. -/
def densePairTick {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    (s : DensePairFixed n) : DensePairFixed n × List Bool :=
  match s.1 with
  | .left p =>
    if denseSettled p then ((.right .choose,s.2),[])
    else
      let g := densePackFixedTick number left (p,s.2)
      ((.left g.1.1,g.1.2),g.2)
  | .right p =>
    let g := densePackFixedTick number right (p,s.2)
    ((.right g.1.1,g.1.2),g.2)

private theorem denseFixedIdle {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (s : DensePackFixed n) (D : denseSettled s.1=true) :
    densePackFixedTick number ports s=(s,[]) := by
  rcases s with ⟨p,t⟩
  cases p <;> try contradiction
  change ((DensePackPhase.ready,toomFixedApplyRow number t (denseSharedRow ports _ (fun _ => .stay))),[])=_
  have S (rd : Fin 4 → Bool → Bool) : denseSharedRow ports rd (fun _ => .stay)=(fun _ => none :
      ToomFixedScheduleAddr k Lane → _) := by
    funext a
    rcases a with ⟨j,v⟩|q
    · change ((dense_origin CSLibReciprocalSpread PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.spreadPick)
        ports j).bind _=_
      cases (dense_origin CSLibReciprocalSpread PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.spreadPick)
        ports j <;> rfl
    · rfl
  rw [S]
  rfl

private theorem densePairRight {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    (ticks : Nat) (s : DensePackFixed n) :
    execute (densePairTick number left right) ticks (.right s.1,s.2)=
      let t := execute (densePackFixedTick number right) ticks s
      ((.right t.1.1,t.1.2),t.2) := by
  induction ticks generalizing s with
  | zero => rfl
  | succ ticks IH => simp only [execute.eq_2,densePairTick,IH]

/-- At the one real left-ready gate, the right pass inherits precisely
the left output machine's tapes, not a restored input image. -/
theorem mountedDensePairRoute {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    {start mid out : Fin n → Tape Bool} {l r : Nat}
    (L : execute (densePackFixedTick number left) l (.choose,start)=((.ready,mid),[]))
    (R : execute (densePackFixedTick number right) r (.choose,mid)=((.ready,out),[])) :
    ChargedSegment (densePairTick number left right) (.left .choose,start) (.right .ready,out) [] (l+1+r) := by
  have P := toomChargedRoute (densePackFixedTick number left) (densePairTick number left right)
    (fun p => denseSettled p.1) (fun p => (.left p.1,p.2)) (fun p => (.right .choose,p.2))
    (denseFixedIdle number left) (fun s D => by simp only [densePairTick,D,Bool.false_eq_true,ite_false])
    (fun s D => by simp only [densePairTick,D,ite_true]) L rfl
  have Q : ChargedSegment (densePairTick number left right) (.right .choose,mid) (.right .ready,out) [] r :=
    ⟨r,le_rfl,by rw [densePairRight number left right r (.choose,mid),R]⟩
  exact P.join Q


private abbrev F7DenseLane := Fin 21 ⊕ Fin (toomRoleLoanCount 2)

private def f7DenseNumber : Fin 668 ≃ ToomFixedScheduleAddr 2 F7DenseLane :=
  let e : F7DenseLane ≃ Fin (21+toomRoleLoanCount 2) := finSumFinEquiv
  toomFixedScheduleNumber (k:=2) e

private def f7DenseLeft : Fin 4 ↪ F7DenseLane :=
  ⟨![.inl 17,.inl 19,.inl 15,.inl 20],by
    intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def f7DenseRight : Fin 4 ↪ F7DenseLane :=
  ⟨![.inl 18,.inl 19,.inl 16,.inl 20],by
    intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def f7DenseXs := ([6,5] : List Nat).map (canonicalBits 3)
private def f7DenseYs := ([6,2] : List Nat).map (canonicalBits 3)
private def f7DenseWidth := List.replicate 3 false
private def f7DensePad := List.replicate 4 false
private def f7DenseSeed := canonicalBits 7 18
private def f7DenseDivisor := canonicalBits 4 7

private def f7DensePair (j : F7DenseLane) : BaseBitPair :=
  wordBitMount ⟨[],match j with
    | .inl i => (![[],f7DenseSeed,[],[],List.replicate 7 false,[],[true,true,true],f7DenseDivisor,
      [],List.replicate 3 false,[],[],[],[],[],[],[],f7DenseXs.flatten,f7DenseYs.flatten,
      f7DenseWidth,f7DensePad] : Fin 21 → List Bool) i
    | .inr _ => []⟩

private def f7DenseBank (i : Fin 668) : Tape Bool :=
  match f7DenseNumber i with
  | .inl (j,v) => toomStandardBitTape (f7DensePair j v)
  | .inr _ => Tape.mk₁ []

private theorem f7DenseAt (j : F7DenseLane) (v : Bool) :
    f7DenseBank (f7DenseNumber.symm (.inl (j,v)))=toomStandardBitTape (f7DensePair j v) := by
  simp only [f7DenseBank,Equiv.apply_symm_apply]

private theorem f7DenseShape (xs : List Nat) (bits : List Bool) (B : bits ∈ xs.map (canonicalBits 3)) :
    bits.length=f7DenseWidth.length := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp B
  exact canonicalBits_length 3 x

set_option maxRecDepth 10000 in
/-- Use one board allocated before either operand is packed. The two
actual six-bit coefficient sources occupy lanes 17 and 18; the original
operand numbers 15 and 16 start blank. The same two rulers are used by
both passes. No modulus, seed, width-count or carrier tape is recreated. -/
theorem actual_f7_dense_packed_operands :
    ∃ (out : Fin 668 → Tape Bool) (x y : BaseBitPair),
      ChargedSegment (densePairTick f7DenseNumber f7DenseLeft f7DenseRight)
        (.left .choose,f7DenseBank) (.right .ready,out) [] 119 ∧
      (∀ v, out (f7DenseNumber.symm (.inl (.inl 15,v)))=toomStandardBitTape (x v)) ∧
      (∀ v, out (f7DenseNumber.symm (.inl (.inl 16,v)))=toomStandardBitTape (y v)) ∧
      WordBitView x ⟨[],canonicalBits 14 646⟩ ∧ WordBitView y ⟨[],canonicalBits 14 262⟩ ∧
      (∀ a, spreadParked f7DenseLeft a → spreadParked f7DenseRight a →
        out (f7DenseNumber.symm a)=f7DenseBank (f7DenseNumber.symm a)) ∧
      (∀ v, out (f7DenseNumber.symm (.inl (.inl 19,v)))=prepackedWordTape [] f7DenseWidth v) ∧
      (∀ v, out (f7DenseNumber.symm (.inl (.inl 20,v)))=prepackedWordTape [] f7DensePad v) := by
  obtain ⟨a,AP,AQ,A,_,AW,AX,AD,KA⟩ :=
    mountedDenseOperandPack f7DenseNumber f7DenseLeft f7DenseBank (fun i => f7DensePair (f7DenseLeft i))
      f7DenseXs f7DenseWidth f7DensePad (fun i v => f7DenseAt (f7DenseLeft i) v) (f7DenseShape [6,5])
      (by decide) (wordBitMount_view _) (wordBitMount_view _) (wordBitMount_view _) (wordBitMount_view _)
  let mid := (execute (densePackFixedTick f7DenseNumber f7DenseLeft) 59 (.choose,f7DenseBank)).1.2
  have LA : execute (densePackFixedTick f7DenseNumber f7DenseLeft) 59 (.choose,f7DenseBank)=((.ready,mid),[]) :=
    Prod.ext (Prod.ext AP rfl) AQ
  let r : Fin 4 → BaseBitPair := ![f7DensePair (.inl 18),a 1,f7DensePair (.inl 16),a 3]
  have Mount (i : Fin 4) (v : Bool) :
      mid (f7DenseNumber.symm (.inl (f7DenseRight i,v)))=toomStandardBitTape (r i v) := by
    fin_cases i
    · exact (KA (.inl (.inl 18,v)) (by intro j; fin_cases j <;> decide)).trans (f7DenseAt (.inl 18) v)
    · exact A 1 v
    · exact (KA (.inl (.inl 16,v)) (by intro j; fin_cases j <;> decide)).trans (f7DenseAt (.inl 16) v)
    · exact A 3 v
  obtain ⟨b,BP,BQ,B,_,BW,BY,BD,KB⟩ := mountedDenseOperandPack f7DenseNumber f7DenseRight mid r
    f7DenseYs f7DenseWidth f7DensePad Mount (f7DenseShape [6,2]) (by decide) (wordBitMount_view _)
    AW (wordBitMount_view _) AD
  let out := (execute (densePackFixedTick f7DenseNumber f7DenseRight) 59 (.choose,mid)).1.2
  have LB : execute (densePackFixedTick f7DenseNumber f7DenseRight) 59 (.choose,mid)=((.ready,out),[]) :=
    Prod.ext (Prod.ext BP rfl) BQ
  have Rx : radixPadded f7DensePad.length f7DenseXs=canonicalBits 14 646 := by decide
  have Ry : radixPadded f7DensePad.length f7DenseYs=canonicalBits 14 262 := by decide
  refine ⟨out,a 2,b 2,mountedDensePairRoute f7DenseNumber f7DenseLeft f7DenseRight LA LB,?_,B 2,?_,?_,?_,?_,?_⟩
  · intro v
    exact (KB (.inl (.inl 15,v)) (by intro j; fin_cases j <;> decide)).trans (A 2 v)
  · exact Rx ▸ AX
  · exact Ry ▸ BY
  · intro j JL JR
    exact (KB j JR).trans (KA j JL)
  · intro v
    rw [prepackedWordTape_eq]
    exact (B 1 v).trans (toomStandardWordTape_eq BW v)
  · intro v
    rw [prepackedWordTape_eq]
    exact (B 3 v).trans (toomStandardWordTape_eq BD v)

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
