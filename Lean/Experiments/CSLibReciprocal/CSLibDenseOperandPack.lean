import CSLibReciprocalSpread
import PrimeFieldFactorization.RadixInputEmitter
import CSLibReciprocalResidentF7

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


/-- Four additional ordinary word pairs, with the original loan pool,
frame-code tracks, and depth address unchanged. -/
abbrev ResidentDenseLane (k : Nat) := Fin 21 ⊕ Fin (toomRoleLoanCount k)

def residentDenseTapeCount (k : Nat) : Nat :=
  (21+toomRoleLoanCount k)*2+(4+((3+toomRoleLoanCount k)*(3+toomRoleLoanCount k)+toomPointCount k)+1)

theorem residentDenseTapeCount_extra (k : Nat) :
    residentDenseTapeCount k = residentPackedTapeCount k+8 := by
  unfold residentDenseTapeCount residentPackedTapeCount
  omega

def residentDenseNumber (k : Nat) :
    Fin (residentDenseTapeCount k) ≃ ToomFixedScheduleAddr k (ResidentDenseLane k) :=
  toomFixedScheduleNumber (k:=k) (finSumFinEquiv : ResidentDenseLane k ≃ Fin (21+toomRoleLoanCount k))

private def denseOrdinary (k n : Nat) (ports : Fin n ↪ Fin 21) : Fin n ↪ ResidentDenseLane k :=
  ⟨fun i => .inl (ports i),fun _ _ H => ports.injective (Sum.inl.inj H)⟩

private def residentDenseLeft (k : Nat) : Fin 4 ↪ ResidentDenseLane k :=
  denseOrdinary k 4 ⟨![17,19,15,20],by
    intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩
private def residentDenseRight (k : Nat) : Fin 4 ↪ ResidentDenseLane k :=
  denseOrdinary k 4 ⟨![18,19,16,20],by
    intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private abbrev F7DenseLane := ResidentDenseLane 2
private def f7DenseNumber : Fin 668 ≃ ToomFixedScheduleAddr 2 F7DenseLane :=
  residentDenseNumber 2
private abbrev f7DenseLeft := residentDenseLeft 2
private abbrev f7DenseRight := residentDenseRight 2

private def f7DenseXs := ([6,5] : List Nat).map (canonicalBits 3)
private def f7DenseYs := ([6,2] : List Nat).map (canonicalBits 3)
private def f7DenseWidth := List.replicate 3 false
private def f7DensePad := List.replicate 4 false
private def f7DenseSeed := canonicalBits 7 18
private def f7DenseDivisor := canonicalBits 4 7

/-- The order read by the actual nine-field serial parser. Neither
packed operand nor any product is a field. -/
def denseFieldPayload (rawX rawY seed div rw marks ow width pad : List Bool) : Fin 9 → List Bool :=
  ![rawX,rawY,seed,div,rw,marks,ow,width,pad]

private abbrev f7DensePayload := denseFieldPayload f7DenseXs.flatten f7DenseYs.flatten f7DenseSeed f7DenseDivisor
  (List.replicate 7 false) [true,true,true] (List.replicate 3 false) f7DenseWidth f7DensePad

private def denseFieldPairAt (k : Nat) (payload : Fin 9 → List Bool) (j : (ResidentDenseLane k)) : BaseBitPair :=
  wordBitMount ⟨[],match j with
    | .inl i => (![[],payload 2,[],[],payload 4,[],payload 5,payload 3,
      [],payload 6,[],[],[],[],[],[],[],payload 0,payload 1,payload 7,payload 8] : Fin 21 → List Bool) i
    | .inr _ => []⟩

private def denseFieldBankAt (k : Nat) (payload : Fin 9 → List Bool) (i : Fin (residentDenseTapeCount k)) : Tape Bool :=
  match (residentDenseNumber k) i with
  | .inl (j,v) => toomStandardBitTape ((denseFieldPairAt k) payload j v)
  | .inr _ => Tape.mk₁ []

private theorem denseFieldAddress (k : Nat) (payload : Fin 9 → List Bool) (j : (ResidentDenseLane k)) (v : Bool) :
    (denseFieldBankAt k) payload ((residentDenseNumber k).symm (.inl (j,v)))=toomStandardBitTape ((denseFieldPairAt k) payload j v) := by
  simp only [denseFieldBankAt,Equiv.apply_symm_apply]


private theorem denseFieldCarrier (k : Nat) (payload : Fin 9 → List Bool)
    (j : ToomContinuationLane k ⊕ Unit) :
    denseFieldBankAt k payload ((residentDenseNumber k).symm (.inr j))=Tape.mk₁ [] := by
  simp only [denseFieldBankAt,Equiv.apply_symm_apply]

private abbrev denseFieldPair := denseFieldPairAt 2
private def denseFieldBank (payload : Fin 9 → List Bool) (i : Fin 668) : Tape Bool :=
  denseFieldBankAt 2 payload i

private abbrev f7DensePair := denseFieldPair f7DensePayload
private abbrev f7DenseBank := denseFieldBank f7DensePayload


private theorem denseFieldAt (payload : Fin 9 → List Bool) (j : F7DenseLane) (v : Bool) :
    denseFieldBank payload (f7DenseNumber.symm (.inl (j,v)))=toomStandardBitTape (denseFieldPair payload j v) :=
  denseFieldAddress 2 payload j v

private abbrev f7DenseAt := denseFieldAt f7DensePayload

private theorem f7DenseShape (xs : List Nat) (bits : List Bool) (B : bits ∈ xs.map (canonicalBits 3)) :
    bits.length=f7DenseWidth.length := by
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp B
  exact canonicalBits_length 3 x

/-- Exact cap of the two physical packing passes and their single paid
left-to-right route transition. -/
def residentDensePackingBudget (w pad nx ny : Nat) : Nat :=
  densePackClock w pad nx+1+densePackClock w pad ny

/-- Static address of a packed-input preparation lane. -/
def denseLivePairAddr (k : Nat) (i : Fin 6) (v : Bool) : Fin (residentDenseTapeCount k) :=
  (residentDenseNumber k).symm (.inl (.inl ((![17,19,15,20,18,16] : Fin 6 → Fin 21) i),v))

def denseLivePairWord (xs ys : List (List Bool)) (w p : List Bool) (i : Fin 6) : List Bool :=
  (![xs.flatten,w,[],p,ys.flatten,[]] : Fin 6 → List Bool) i

/-- The six word pairs read or written by the dense packer. All
other lanes can already hold live arithmetic or caller data. -/
def DenseLivePairInput (k : Nat) (bank : Fin (residentDenseTapeCount k) → Tape Bool)
    (xs ys : List (List Bool)) (w p : List Bool) : Prop :=
  ∀ (i : Fin 6) v, bank (denseLivePairAddr k i v) =
    toomStandardBitTape (wordBitMount ⟨[],denseLivePairWord xs ys w p i⟩ v)

set_option maxRecDepth 10000 in
/-- Pack two live raw streams without resetting the bank. The two
rulers are shared by the sequential passes, which leave every other
parked physical pair in place. -/
theorem mountedLiveDensePairAt_withRightSpent (k : Nat) (bank : Fin (residentDenseTapeCount k) → Tape Bool)
    (xs ys : List (List Bool)) (w p : List Bool) (bankIn : DenseLivePairInput k bank xs ys w p)
    (ShapeX : ∀ bits ∈ xs, bits.length=w.length) (ShapeY : ∀ bits ∈ ys, bits.length=w.length)
    (Pos : 0<w.length) :
    ∃ (out : Fin (residentDenseTapeCount k) → Tape Bool) (x y : BaseBitPair),
      ChargedSegment (densePairTick (residentDenseNumber k) (residentDenseLeft k) (residentDenseRight k))
        (.left .choose,bank) (.right .ready,out) []
        (residentDensePackingBudget w.length p.length xs.length ys.length) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 15,v)))=toomStandardBitTape (x v)) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 16,v)))=toomStandardBitTape (y v)) ∧
      WordBitView x ⟨[],radixPadded p.length xs⟩ ∧ WordBitView y ⟨[],radixPadded p.length ys⟩ ∧
      (∀ a, spreadParked (residentDenseLeft k) a → spreadParked (residentDenseRight k) a →
        out ((residentDenseNumber k).symm a)=bank ((residentDenseNumber k).symm a)) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 19,v)))=prepackedWordTape [] w v) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 20,v)))=prepackedWordTape [] p v) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 18,v)))=
        prepackedWordTape ys.flatten.reverse [] v) := by
  let l := densePackClock w.length p.length xs.length
  let rtime := densePackClock w.length p.length ys.length
  let s : Fin 4 → BaseBitPair :=
    ![wordBitMount ⟨[],xs.flatten⟩,wordBitMount ⟨[],w⟩,wordBitMount ⟨[],[]⟩,wordBitMount ⟨[],p⟩]
  have Left (i : Fin 4) (v : Bool) :
      bank ((residentDenseNumber k).symm (.inl ((residentDenseLeft k) i,v)))=toomStandardBitTape (s i v) := by
    fin_cases i
    · exact bankIn 0 v
    · exact bankIn 1 v
    · exact bankIn 2 v
    · exact bankIn 3 v
  obtain ⟨a,AP,AQ,A,_,AW,AX,AD,KA⟩ :=
    mountedDenseOperandPack (residentDenseNumber k) (residentDenseLeft k) bank s
      xs w p Left ShapeX Pos (wordBitMount_view _) (wordBitMount_view _) (wordBitMount_view _) (wordBitMount_view _)
  let mid := (execute (densePackFixedTick (residentDenseNumber k) (residentDenseLeft k)) l (.choose,bank)).1.2
  have LA : execute (densePackFixedTick (residentDenseNumber k) (residentDenseLeft k)) l (.choose,bank)=((.ready,mid),[]) :=
    Prod.ext (Prod.ext AP rfl) AQ
  let r : Fin 4 → BaseBitPair := ![wordBitMount ⟨[],ys.flatten⟩,a 1,wordBitMount ⟨[],[]⟩,a 3]
  have Mount (i : Fin 4) (v : Bool) :
      mid ((residentDenseNumber k).symm (.inl ((residentDenseRight k) i,v)))=toomStandardBitTape (r i v) := by
    fin_cases i
    · exact (KA (.inl (.inl 18,v)) (by intro j; fin_cases j <;> intro H <;> have E := Sum.inl.inj H <;> revert E <;> decide)).trans (bankIn 4 v)
    · exact A 1 v
    · exact (KA (.inl (.inl 16,v)) (by intro j; fin_cases j <;> intro H <;> have E := Sum.inl.inj H <;> revert E <;> decide)).trans (bankIn 5 v)
    · exact A 3 v
  obtain ⟨b,BP,BQ,B,BRaw,BW,BY,BD,KB⟩ := mountedDenseOperandPack (residentDenseNumber k) (residentDenseRight k) mid r
    ys w p Mount ShapeY Pos (wordBitMount_view _)
    AW (wordBitMount_view _) AD
  let out := (execute (densePackFixedTick (residentDenseNumber k) (residentDenseRight k)) rtime (.choose,mid)).1.2
  have LB : execute (densePackFixedTick (residentDenseNumber k) (residentDenseRight k)) rtime (.choose,mid)=((.ready,out),[]) :=
    Prod.ext (Prod.ext BP rfl) BQ
  refine ⟨out,a 2,b 2,mountedDensePairRoute (residentDenseNumber k) (residentDenseLeft k) (residentDenseRight k) LA LB,?_,B 2,AX,BY,?_,?_,?_,?_⟩
  · intro v
    exact (KB (.inl (.inl 15,v)) (by intro j; fin_cases j <;> intro H <;> have E := Sum.inl.inj H <;> revert E <;> decide)).trans (A 2 v)
  · intro j JL JR
    exact (KB j JR).trans (KA j JL)
  · intro v
    rw [prepackedWordTape_eq]
    exact (B 1 v).trans (toomStandardWordTape_eq BW v)
  · intro v
    rw [prepackedWordTape_eq]
    exact (B 3 v).trans (toomStandardWordTape_eq BD v)
  · intro v
    rw [prepackedWordTape_eq]
    exact (B 0 v).trans (toomStandardWordTape_eq BRaw v)

/-- The legacy readback from the same stronger physical witness. -/
theorem mountedLiveDensePairAt (k : Nat) (bank : Fin (residentDenseTapeCount k) → Tape Bool)
    (xs ys : List (List Bool)) (w p : List Bool) (bankIn : DenseLivePairInput k bank xs ys w p)
    (ShapeX : ∀ bits ∈ xs, bits.length=w.length) (ShapeY : ∀ bits ∈ ys, bits.length=w.length)
    (Pos : 0<w.length) :
    ∃ (out : Fin (residentDenseTapeCount k) → Tape Bool) (x y : BaseBitPair),
      ChargedSegment (densePairTick (residentDenseNumber k) (residentDenseLeft k) (residentDenseRight k))
        (.left .choose,bank) (.right .ready,out) []
        (residentDensePackingBudget w.length p.length xs.length ys.length) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 15,v)))=toomStandardBitTape (x v)) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 16,v)))=toomStandardBitTape (y v)) ∧
      WordBitView x ⟨[],radixPadded p.length xs⟩ ∧ WordBitView y ⟨[],radixPadded p.length ys⟩ ∧
      (∀ a, spreadParked (residentDenseLeft k) a → spreadParked (residentDenseRight k) a →
        out ((residentDenseNumber k).symm a)=bank ((residentDenseNumber k).symm a)) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 19,v)))=prepackedWordTape [] w v) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 20,v)))=prepackedWordTape [] p v) := by
  obtain ⟨out,x,y,Run,X,Y,VX,VY,Park,Width,Pad,_⟩ :=
    mountedLiveDensePairAt_withRightSpent k bank xs ys w p bankIn ShapeX ShapeY Pos
  exact ⟨out,x,y,Run,X,Y,VX,VY,Park,Width,Pad⟩


private theorem denseFieldLivePairInputAt (k : Nat) (xs ys : List (List Bool))
    (w p seed div rw marks ow : List Bool) :
    DenseLivePairInput k (denseFieldBankAt k
      (denseFieldPayload xs.flatten ys.flatten seed div rw marks ow w p)) xs ys w p := by
  let payload := denseFieldPayload xs.flatten ys.flatten seed div rw marks ow w p
  intro i v
  fin_cases i
  · exact denseFieldAddress k payload (.inl 17) v
  · exact denseFieldAddress k payload (.inl 19) v
  · exact denseFieldAddress k payload (.inl 15) v
  · exact denseFieldAddress k payload (.inl 20) v
  · exact denseFieldAddress k payload (.inl 18) v
  · exact denseFieldAddress k payload (.inl 16) v

set_option maxRecDepth 10000 in
/-- Both arbitrary dense streams use the same mounted rulers and live
numbered tape bank. It never writes a parked physical pair or resets a
cursor between the two runs. -/
theorem mountedResidentDensePairAt (k : Nat) (xs ys : List (List Bool)) (w p seed div rw marks ow : List Bool)
    (ShapeX : ∀ bits ∈ xs, bits.length=w.length) (ShapeY : ∀ bits ∈ ys, bits.length=w.length)
    (Pos : 0<w.length) :
    let payload := denseFieldPayload xs.flatten ys.flatten seed div rw marks ow w p
    ∃ (out : Fin (residentDenseTapeCount k) → Tape Bool) (x y : BaseBitPair),
      ChargedSegment (densePairTick (residentDenseNumber k) (residentDenseLeft k) (residentDenseRight k))
        (.left .choose,denseFieldBankAt k payload) (.right .ready,out) []
        (residentDensePackingBudget w.length p.length xs.length ys.length) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 15,v)))=toomStandardBitTape (x v)) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 16,v)))=toomStandardBitTape (y v)) ∧
      WordBitView x ⟨[],radixPadded p.length xs⟩ ∧ WordBitView y ⟨[],radixPadded p.length ys⟩ ∧
      (∀ a, spreadParked (residentDenseLeft k) a → spreadParked (residentDenseRight k) a →
        out ((residentDenseNumber k).symm a)=(denseFieldBankAt k) payload ((residentDenseNumber k).symm a)) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 19,v)))=prepackedWordTape [] w v) ∧
      (∀ v, out ((residentDenseNumber k).symm (.inl (.inl 20,v)))=prepackedWordTape [] p v) := by
  intro payload
  exact mountedLiveDensePairAt k (denseFieldBankAt k payload) xs ys w p
    (denseFieldLivePairInputAt k xs ys w p seed div rw marks ow) ShapeX ShapeY Pos


set_option maxRecDepth 10000 in
/-- Both arbitrary dense streams use the same mounted rulers and live
numbered tape bank. It never writes a parked physical pair or resets a
cursor between the two runs. -/
theorem mountedResidentDensePair (xs ys : List (List Bool)) (w p seed div rw marks ow : List Bool)
    (ShapeX : ∀ bits ∈ xs, bits.length=w.length) (ShapeY : ∀ bits ∈ ys, bits.length=w.length)
    (Pos : 0<w.length) :
    let payload := denseFieldPayload xs.flatten ys.flatten seed div rw marks ow w p
    ∃ (out : Fin 668 → Tape Bool) (x y : BaseBitPair),
      ChargedSegment (densePairTick f7DenseNumber f7DenseLeft f7DenseRight)
        (.left .choose,denseFieldBank payload) (.right .ready,out) []
        (residentDensePackingBudget w.length p.length xs.length ys.length) ∧
      (∀ v, out (f7DenseNumber.symm (.inl (.inl 15,v)))=toomStandardBitTape (x v)) ∧
      (∀ v, out (f7DenseNumber.symm (.inl (.inl 16,v)))=toomStandardBitTape (y v)) ∧
      WordBitView x ⟨[],radixPadded p.length xs⟩ ∧ WordBitView y ⟨[],radixPadded p.length ys⟩ ∧
      (∀ a, spreadParked f7DenseLeft a → spreadParked f7DenseRight a →
        out (f7DenseNumber.symm a)=denseFieldBank payload (f7DenseNumber.symm a)) ∧
      (∀ v, out (f7DenseNumber.symm (.inl (.inl 19,v)))=prepackedWordTape [] w v) ∧
      (∀ v, out (f7DenseNumber.symm (.inl (.inl 20,v)))=prepackedWordTape [] p v) :=
  mountedResidentDensePairAt 2 xs ys w p seed div rw marks ow ShapeX ShapeY Pos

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
  obtain ⟨out,x,y,Run,X,Y,VX,VY,Park,W,P⟩ :=
    mountedResidentDensePair f7DenseXs f7DenseYs f7DenseWidth f7DensePad f7DenseSeed f7DenseDivisor
      (List.replicate 7 false) [true,true,true] (List.replicate 3 false)
      (f7DenseShape [6,5]) (f7DenseShape [6,2]) (by decide)
  have Rx : radixPadded f7DensePad.length f7DenseXs=canonicalBits 14 646 := by decide
  have Ry : radixPadded f7DensePad.length f7DenseYs=canonicalBits 14 262 := by decide
  exact ⟨out,x,y,Run,X,Y,Rx ▸ VX,Ry ▸ VY,Park,W,P⟩

/-- Static addresses for treating an old finite row as a row on more
physical tapes. In particular `select` is a supplied executable finite
index selector, not a search through any tape. -/
structure ResidentTapeLanes (m n : Nat) where
  address : Fin m → Fin n
  select : Fin n → Option (Fin m)
  selected : ∀ i, select (address i)=some i
  exactSelect : ∀ j i, select j=some i → address i=j

def residentTapeView {Q : Type} {m n : Nat} (E : ResidentTapeLanes m n)
    (s : FixedBitMultitape.Config Q n) : FixedBitMultitape.Config Q m :=
  (s.1,fun i => s.2 (E.address i))

/-- The old transition reads only its old heads at static addresses and
writes its chosen row directly to the live array. Outside heads stay;
there is no second tape array or intermediate state reconstruction. -/
def residentTapeMachine {Q : Type} {m n : Nat} (E : ResidentTapeLanes m n)
    (M : FixedBitMultitape Q m) : FixedBitMultitape Q n where
  controlFinite := M.controlFinite
  transition p heads := (M.transition p (fun i => heads (E.address i))).map fun (q,row) =>
    (q,fun j => match E.select j with | some i => row i | none => (heads j,none))

set_option linter.unusedSimpArgs false in
theorem residentTapeAdvance {Q : Type} {m n : Nat} (E : ResidentTapeLanes m n)
    (M : FixedBitMultitape Q m) (s : FixedBitMultitape.Config Q n) :
    residentTapeView E ((residentTapeMachine E M).advance s)=M.advance (residentTapeView E s) ∧
    ∀ j, E.select j=none → ((residentTapeMachine E M).advance s).2 j=s.2 j := by
  rcases s with ⟨p,t⟩
  simp only [FixedBitMultitape.advance,FixedBitMultitape.step,residentTapeMachine,residentTapeView,
    Prod.fst,Prod.snd]
  cases R : M.transition p (fun i => (t (E.address i)).head) with
  | none => exact ⟨rfl,fun _ _ => rfl⟩
  | some row =>
    rcases row with ⟨q,row⟩
    simp only [Option.map_some,Option.getD_some]
    refine ⟨?_,?_⟩
    · congr 1
      funext i
      rw [E.selected]
    · intro j J
      rw [J]
      exact Tape.write_self _

/-- Exact same transition count, and every address unselected by the
original machine is literally unchanged throughout this execution. -/
theorem residentTapeRun {Q : Type} {m n : Nat} (E : ResidentTapeLanes m n)
    (M : FixedBitMultitape Q m) (s : FixedBitMultitape.Config Q n) (ticks : Nat) :
    residentTapeView E ((residentTapeMachine E M).run ticks s)=M.run ticks (residentTapeView E s) ∧
    ∀ j, E.select j=none → ((residentTapeMachine E M).run ticks s).2 j=s.2 j := by
  induction ticks generalizing s with
  | zero => exact ⟨rfl,fun _ _ => rfl⟩
  | succ ticks IH =>
    obtain ⟨At,Keep⟩ := residentTapeAdvance E M s
    obtain ⟨Later,Park⟩ := IH ((residentTapeMachine E M).advance s)
    exact ⟨Later.trans (congrArg (M.run ticks) At),fun j J => (Park j J).trans (Keep j J)⟩

inductive DenseInvokePhase (Q : Type) where
  | pack (p : DensePairPhase)
  | compute (p : Q)

abbrev DenseInvokeFixed (Q : Type) (n : Nat) := DenseInvokePhase Q × (Fin n → Tape Bool)

private def densePairReady (s : DensePairFixed n) : Bool :=
  match s.1 with | .right .ready => true | _ => false

/-- After the actual right-ready packer state, exactly one stationary
row adopts the original multiplication entry code, not an input image. -/
def denseInvokeTick {k n : Nat} {Lane Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    (M : FixedBitMultitape Q n) (enter : Q) :
    DenseInvokeFixed Q n → DenseInvokeFixed Q n × List Bool
  | (.pack p,bank) =>
    if densePairReady (p,bank) then ((.compute enter,bank),[])
    else
      let s := densePairTick number left right (p,bank)
      ((.pack s.1.1,s.1.2),s.2)
  | (.compute p,bank) =>
    let s := M.advance (p,bank)
    ((.compute s.1,s.2),[])

private theorem densePairIdle {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    (s : DensePairFixed n) (R : densePairReady s=true) :
    densePairTick number left right s=(s,[]) := by
  rcases s with ⟨p,t⟩
  cases p with
  | left p => contradiction
  | right p =>
    cases p <;> try contradiction
    simp only [densePairTick,denseFixedIdle number right (.ready,t) (by rfl)]

theorem mountedDenseInvoke {k n : Nat} {Lane Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    (M : FixedBitMultitape Q n) (enter : Q) (start bank : Fin n → Tape Bool) (bound : Nat)
    (Packed : ChargedSegment (densePairTick number left right) (.left .choose,start) (.right .ready,bank) [] bound) :
    ChargedSegment (denseInvokeTick number left right M enter)
      (.pack (.left .choose),start) (.compute enter,bank) [] (bound+1) := by
  obtain ⟨ticks,T,Run⟩ := Packed
  obtain ⟨i,I,J⟩ := toomChargedRoute (densePairTick number left right) (denseInvokeTick number left right M enter)
    densePairReady (fun s => (.pack s.1,s.2)) (fun s => (.compute enter,s.2)) (densePairIdle number left right)
    (fun s D => by simp only [denseInvokeTick,D,Bool.false_eq_true,ite_false])
    (fun s D => by simp only [denseInvokeTick,D,ite_true]) Run rfl
  exact ⟨i,I.trans (Nat.succ_le_succ T),J⟩

theorem mountedDenseInvokeRun {k n : Nat} {Lane Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    (M : FixedBitMultitape Q n) (enter : Q) (s : FixedBitMultitape.Config Q n) (ticks : Nat) :
    execute (denseInvokeTick number left right M enter) ticks (.compute s.1,s.2) =
      let t := M.run ticks s
      ((.compute t.1,t.2),[]) := by
  induction ticks generalizing s with
  | zero => rfl
  | succ ticks IH =>
    simp only [execute.eq_2,denseInvokeTick,FixedBitMultitape.run,IH,List.nil_append]


private abbrev F7OldLane := Fin 17 ⊕ Fin (toomRoleLoanCount 2)

private abbrev f7OldNumber : Fin 660 ≃ ToomFixedScheduleAddr 2 F7OldLane :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7ResidentNumber
private abbrev f7OldPrimary :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7Primary
private abbrev f7OldSpread :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7ResidentPorts
private abbrev f7OldWires :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7BatchWires
private abbrev f7OldCorrection :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7CorrectionPorts
private abbrev f7OldPayload :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7ResidentPayload
private abbrev f7OldStart :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7ResidentStart
private abbrev f7OldBits :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.f7Result
private abbrev f7OldBudget : Nat :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.F7ResidentBudget
private def f7OldMachine (hk : 0<2) (Hk : 1<2) :=
  residentMultitape hk Hk f7OldNumber f7OldPrimary f7OldSpread f7OldWires

private abbrev f7OldEntry (hk : 0<2) : FixedBitMultitape.Config (ResidentControl 2 hk) 660 :=
  (dense_origin CSLibReciprocalResidentF7
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentEnterFields) hk f7OldPayload

private def residentDenseLiftAddr (k : Nat) : ToomFixedScheduleAddr k (ResidentPackedLane k) → ToomFixedScheduleAddr k (ResidentDenseLane k)
  | .inl (.inl i,b) => .inl (.inl ⟨i.val,i.isLt.trans (by decide : 17<21)⟩,b)
  | .inl (.inr i,b) => .inl (.inr i,b)
  | .inr c => .inr c

private def residentDenseSelectAddr (k : Nat) : ToomFixedScheduleAddr k (ResidentDenseLane k) →
    Option (ToomFixedScheduleAddr k (ResidentPackedLane k))
  | .inl (.inl i,b) => if H : i.val<17 then some (.inl (.inl ⟨i.val,H⟩,b)) else none
  | .inl (.inr i,b) => some (.inl (.inr i,b))
  | .inr c => some (.inr c)

private theorem residentDenseSelectLift (k : Nat) (a : ToomFixedScheduleAddr k (ResidentPackedLane k)) :
    (residentDenseSelectAddr k) ((residentDenseLiftAddr k) a)=some a := by
  rcases a with ⟨lane,v⟩|c
  · rcases lane with i|i
    · simp only [residentDenseLiftAddr,residentDenseSelectAddr,dite_eq_left i.isLt]
    · rfl
  · rfl

private theorem residentDenseLiftSelect (k : Nat) (b : ToomFixedScheduleAddr k (ResidentDenseLane k))
    (a : ToomFixedScheduleAddr k (ResidentPackedLane k)) (H : (residentDenseSelectAddr k) b=some a) :
    (residentDenseLiftAddr k) a=b := by
  rcases b with ⟨lane,v⟩|c
  · rcases lane with i|i
    · by_cases S : i.val<17
      · simp only [residentDenseSelectAddr,dite_eq_left S] at H
        rw [←Option.some.inj H]
        rfl
      · simp only [residentDenseSelectAddr,dite_eq_right S] at H
        cases H
    · rw [←Option.some.inj H]; rfl
  · rw [←Option.some.inj H]; rfl

/-- Old rows address precisely the original lanes, and the eight new
physical tapes have no old address. Selection uses only the finite
hardware address; no tape is read or copied. -/
def residentDenseInclusion (k : Nat) : ResidentTapeLanes (residentPackedTapeCount k) (residentDenseTapeCount k) where
  address i := (residentDenseNumber k).symm ((residentDenseLiftAddr k) ((residentPackedNumber k) i))
  select j := ((residentDenseSelectAddr k) ((residentDenseNumber k) j)).map (residentPackedNumber k).symm
  selected i := by
    simp only [Equiv.apply_symm_apply,residentDenseSelectLift,Option.map_some,Equiv.symm_apply_apply]
  exactSelect j i H := by
    cases C : (residentDenseSelectAddr k) ((residentDenseNumber k) j) with
    | none => rw [C] at H; cases H
    | some a =>
      rw [C] at H
      have A : (residentPackedNumber k).symm a=i := Option.some.inj H
      rw [←A,Equiv.apply_symm_apply,residentDenseLiftSelect k _ _ C,Equiv.symm_apply_apply]


/-- The extra ordinary raw/ruler pairs are never selected by an arithmetic
row; their occupied and data tapes therefore remain literally parked. -/
theorem residentDenseInclusion_extra (k : Nat) (i : Fin 21) (Extra : 17 ≤ i.val) (v : Bool) :
    (residentDenseInclusion k).select ((residentDenseNumber k).symm (.inl (.inl i,v)))=none := by
  simp only [residentDenseInclusion,Equiv.apply_symm_apply,residentDenseSelectAddr,
    dite_eq_right (not_lt_of_ge Extra),Option.map_none]

private abbrev f7DenseLiftAddr := residentDenseLiftAddr 2
private def f7DenseInclusion : ResidentTapeLanes 660 668 :=
  residentDenseInclusion 2

private abbrev residentOldStart (payload : Fin 7 → List Bool) : ToomAmbientRootState 2 F7OldLane :=
  (dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentOperandStart) payload
private abbrev residentOldEntry (hk : 0<2) (payload : Fin 7 → List Bool) :
    FixedBitMultitape.Config (ResidentControl 2 hk) 660 :=
  (dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentEnterFields)
    hk payload

private abbrev residentPrimaryAt :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentPrimary
private abbrev residentSpreadAt :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentSpreadPorts
private abbrev residentWiresAt :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentBatchWires
private abbrev residentCorrectionAt :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentCorrectionPorts
private abbrev residentLayoutAt :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentLayout
private abbrev residentStartAt :=
  dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentOperandStartAt

private def residentEntryAt (k : Nat) (hk : 0<k) (payload : Fin 7 → List Bool) :
    FixedBitMultitape.Config (ResidentControl k hk) (residentPackedTapeCount k) :=
  (.inl (.front .enter,residentLayoutAt k),
    (toomFixedProductAmbient hk (residentPrimaryAt k) (residentPackedNumber k)
      (residentStartAt k payload)).tapes)

private theorem residentBankAddressAt (k : Nat) (hk : 0<k) (payload : Fin 7 → List Bool)
    (addr : ToomFixedScheduleAddr k (ResidentPackedLane k)) :
    (residentEntryAt k hk payload).2 ((residentPackedNumber k).symm addr)=
      toomStandardBitTape (match addr with
        | .inl (j,v) => (residentStartAt k payload).bank j v
        | .inr (.inl j) => (residentStartAt k payload).stack j
        | .inr (.inr j) => (residentStartAt k payload).depth j) := by
  let b := residentPrimaryAt k
  let s := residentStartAt k payload
  let n := residentPackedNumber k
  change toomStandardBitTape ((dense_origin FactorizationAlgebra.MountedToomFixedSchedule
    PrimeFieldTapeLedger.ReducedAddTape.toomFixedScheduleLane) b
    ⟨fun i => s.bank (b.wire i),s.stack,s.depth⟩ s.bank (n (n.symm addr)))=_
  rw [Equiv.apply_symm_apply]
  rcases addr with ⟨lane,v⟩|carrier
  · rcases lane with j|j
    · fin_cases j <;> rfl
    · rfl
  · rcases carrier with j|j
    · rfl
    · cases j
      rfl

set_option maxRecDepth 10000 in
/-- Proof-side equality of every original tape at the actual ready gate.
The two variable packed operands are the physical words just produced. -/
theorem mountedDenseReadyViewAt (k : Nat) (hk : 0<k) (rawX rawY seed div width pad packedX packedY : List Bool)
    (w count o : Nat) (bank : Fin (residentDenseTapeCount k) → Tape Bool) (x y : BaseBitPair)
    (X : ∀ v, bank ((residentDenseNumber k).symm (.inl (.inl 15,v)))=toomStandardBitTape (x v))
    (Y : ∀ v, bank ((residentDenseNumber k).symm (.inl (.inl 16,v)))=toomStandardBitTape (y v))
    (VX : WordBitView x ⟨[],packedX⟩) (VY : WordBitView y ⟨[],packedY⟩)
    (K : ∀ a, spreadParked (residentDenseLeft k) a → spreadParked (residentDenseRight k) a →
      bank ((residentDenseNumber k).symm a)=(denseFieldBankAt k) (denseFieldPayload rawX rawY seed div (List.replicate w false)
        (List.replicate count true) (List.replicate o false) width pad) ((residentDenseNumber k).symm a)) :
    let old := (residentEntryAt k) hk (residentOperandFields packedX packedY seed div w count o)
    residentTapeView (residentDenseInclusion k) (old.1,bank)=old := by
  let payload := denseFieldPayload rawX rawY seed div (List.replicate w false)
    (List.replicate count true) (List.replicate o false) width pad
  let oldPayload := residentOperandFields packedX packedY seed div w count o
  change residentTapeView (residentDenseInclusion k) (((residentEntryAt k) hk oldPayload).1,bank)=(residentEntryAt k) hk oldPayload
  refine Prod.ext rfl (funext fun i => ?_)
  rw [←Equiv.symm_apply_apply (residentPackedNumber k) i]
  change bank ((residentDenseNumber k).symm ((residentDenseLiftAddr k) ((residentPackedNumber k) ((residentPackedNumber k).symm ((residentPackedNumber k) i)))))=
    ((residentEntryAt k) hk oldPayload).2 ((residentPackedNumber k).symm ((residentPackedNumber k) i))
  rw [Equiv.apply_symm_apply,residentBankAddressAt]
  generalize (residentPackedNumber k) i=a
  rcases a with ⟨lane,v⟩|c
  · rcases lane with j|j
    · fin_cases j
      all_goals first
        | exact (X v).trans (toomStandardWordTape_eq VX v)
        | exact (Y v).trans (toomStandardWordTape_eq VY v)
        | (simp only [residentDenseLiftAddr]
           rw [K _ (by intro l; fin_cases l <;> intro H <;> have E := Sum.inl.inj H <;> revert E <;> decide) (by intro l; fin_cases l <;> intro H <;> have E := Sum.inl.inj H <;> revert E <;> decide),denseFieldAddress k payload]
           rfl)
    · simp only [residentDenseLiftAddr]
      rw [K _ (by intro l E; fin_cases l <;> cases E) (by intro l E; fin_cases l <;> cases E),denseFieldAddress k payload]
      rfl
  · rcases c with j|j
    · simp only [residentDenseLiftAddr,K (.inr (.inl j)) trivial trivial,denseFieldBankAt,Equiv.apply_symm_apply]
      rfl
    · cases j
      simp only [residentDenseLiftAddr,K (.inr (.inr ())) trivial trivial,denseFieldBankAt,Equiv.apply_symm_apply]
      rfl


set_option maxRecDepth 10000 in
/-- Proof-side equality of every original tape at the actual ready gate.
The two variable packed operands are the physical words just produced. -/
theorem mountedDenseReadyView (hk : 0<2) (rawX rawY seed div width pad packedX packedY : List Bool)
    (w count o : Nat) (bank : Fin 668 → Tape Bool) (x y : BaseBitPair)
    (X : ∀ v, bank (f7DenseNumber.symm (.inl (.inl 15,v)))=toomStandardBitTape (x v))
    (Y : ∀ v, bank (f7DenseNumber.symm (.inl (.inl 16,v)))=toomStandardBitTape (y v))
    (VX : WordBitView x ⟨[],packedX⟩) (VY : WordBitView y ⟨[],packedY⟩)
    (K : ∀ a, spreadParked f7DenseLeft a → spreadParked f7DenseRight a →
      bank (f7DenseNumber.symm a)=denseFieldBank (denseFieldPayload rawX rawY seed div (List.replicate w false)
        (List.replicate count true) (List.replicate o false) width pad) (f7DenseNumber.symm a)) :
    let old := residentOldEntry hk (residentOperandFields packedX packedY seed div w count o)
    residentTapeView f7DenseInclusion (old.1,bank)=old :=
  mountedDenseReadyViewAt 2 hk rawX rawY seed div width pad packedX packedY w count o bank x y X Y VX VY K

set_option maxRecDepth 10000 in
/-- Authentication of the actual right-ready tape bank. It establishes
all original addresses, including the complete stack/depth and supplied
seed; the two operand pairs are justified by the paid producer. It
does not install the mathematical comparison bank. -/
theorem actual_f7_dense_ready_view (hk : 0<2) (bank : Fin 668 → Tape Bool) (x y : BaseBitPair)
    (X : ∀ v, bank (f7DenseNumber.symm (.inl (.inl 15,v)))=toomStandardBitTape (x v))
    (Y : ∀ v, bank (f7DenseNumber.symm (.inl (.inl 16,v)))=toomStandardBitTape (y v))
    (VX : WordBitView x ⟨[],canonicalBits 14 646⟩) (VY : WordBitView y ⟨[],canonicalBits 14 262⟩)
    (K : ∀ a, spreadParked f7DenseLeft a → spreadParked f7DenseRight a →
      bank (f7DenseNumber.symm a)=f7DenseBank (f7DenseNumber.symm a)) :
    residentTapeView f7DenseInclusion ((f7OldEntry hk).1,bank)=f7OldEntry hk := by
  exact mountedDenseReadyView hk f7DenseXs.flatten f7DenseYs.flatten f7DenseSeed f7DenseDivisor
    f7DenseWidth f7DensePad (canonicalBits 14 646) (canonicalBits 14 262) 7 3 3 bank x y X Y VX VY K

private def residentMachineAt (k : Nat) (hk : 0<k) (Hk : 1<k) :=
  residentMultitape hk Hk (residentPackedNumber k) (residentPrimaryAt k) (residentSpreadAt k) (residentWiresAt k)

private def residentDenseMachineAt (k : Nat) (hk : 0<k) (Hk : 1<k) :=
  residentTapeMachine (residentDenseInclusion k) ((residentMachineAt k) hk Hk)

private def residentDenseTickAt (k : Nat) (hk : 0<k) (Hk : 1<k) :=
  denseInvokeTick (residentDenseNumber k) (residentDenseLeft k) (residentDenseRight k) ((residentDenseMachineAt k) hk Hk) (.inl (.front .enter,residentLayoutAt k))

private def f7DenseResidentMachine (hk : 0<2) (Hk : 1<2) :
    FixedBitMultitape (ResidentControl 2 hk) 668 :=
  residentDenseMachineAt 2 hk Hk

private def f7DenseResidentTick (hk : 0<2) (Hk : 1<2) :
    DenseInvokeFixed (ResidentControl 2 hk) 668 → DenseInvokeFixed (ResidentControl 2 hk) 668 × List Bool :=
  residentDenseTickAt 2 hk Hk

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Run the original arithmetic from the exact live packed-entry view.
The entry board is the actual argument, not rebuilt from the payload.
This is the paid multiplication and reduction suffix only; acquiring
its exact packed operands and prepared registers is separate. -/
theorem mountedLiveResidentArithmeticAtWithSpareLoans {k : Nat} (hk : 0<k) (Hk : 1<k)
    (entry : Fin (residentDenseTapeCount k) → Tape Bool)
    (x y seed div : List Bool) (w o p : Nat) (ds : List Nat) (tail : List Bool)
    (E : residentTapeView (residentDenseInclusion k)
      ((residentEntryAt k hk (residentOperandFields x y seed div w ds.length o)).1,entry)=
      residentEntryAt k hk (residentOperandFields x y seed div w ds.length o))
    (Longer : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w ds++tail)
    (Raw : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w ds))
    (Bound : ∀ i ∈ ds, i<2^w) (First : seed.length≤(2*w)*ds.length)
    (Trial : div.length≤ds.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let oldPayload := residentOperandFields x y seed div w ds.length o
    let bits := packFixedBlocks o (ds.map (·%p))
    let maxTicks := residentOperandBudgetAt k x.length y.length seed.length div.length w ds.length o
    ∃ ticks≤maxTicks, ∃ (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
         (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair),
      (residentDenseMachineAt k hk Hk).run ticks ((residentEntryAt k hk oldPayload).1,entry)=out ∧
      residentTapeView (residentDenseInclusion k) out=residentConfig (.reciprocal old) ∧
      (∀ j, (residentDenseInclusion k).select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],bits⟩ ∧ toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=
        some (fun v => toomStandardBitTape (word v)) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 9,v)))=
        prepackedWordTape [] (List.replicate o false) v) ∧
      (∀ (j : Fin (toomRoleLoanCount k)) (v : Bool),
        out.2 ((residentDenseNumber k).symm (.inl (.inr j,v)))=Tape.mk₁ []) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 6,v)))=
        prepackedWordTape (List.replicate ds.length true) [] v) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 7,v)))=prepackedWordTape [] div v) ∧
      ∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 10,v)))=Tape.mk₁ [] := by
  intro oldPayload bits maxTicks
  obtain ⟨result,⟨ticks,Bound,Run⟩,Observe,Word,Count,Width,Loans,CutPrime,CutBlank⟩ :=
    mountedResidentOperandsAtWithSpareLoans hk Hk (residentPackedNumber k) x y seed div w o p ds tail Longer Slots Raw Bound First Trial Small Prime Output Divisor Seed
  let old := toomFixedBatchAmbient hk (residentPackedNumber k) (.correction (.ready result))
  have Ref := residentMultitape_run hk Hk (residentPackedNumber k) (residentPrimaryAt k) (residentSpreadAt k) (residentWiresAt k) ticks
    (.convolution (toomFixedProductAmbient hk (residentPrimaryAt k) (residentPackedNumber k) ((residentStartAt k) oldPayload)))
  rw [Run] at Ref
  have Ref' : ((residentMachineAt k) hk Hk).run ticks ((residentEntryAt k) hk oldPayload)=residentConfig (.reciprocal old) := Ref
  let M := (residentDenseMachineAt k) hk Hk
  let out := M.run ticks (((residentEntryAt k) hk oldPayload).1,entry)
  obtain ⟨Projected,Preserved⟩ :=
    residentTapeRun (residentDenseInclusion k) ((residentMachineAt k) hk Hk) (((residentEntryAt k) hk oldPayload).1,entry) ticks
  rw [E,Ref'] at Projected
  let word := result.bank ((residentCorrectionAt k) 9)
  have On : WordBitView word ⟨[],bits⟩ := Word
  have Observed : toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=
      some (fun v => toomStandardBitTape (word v)) :=
    (toomFixedBatchOutput_ready hk (residentCorrectionAt k) (residentPackedNumber k) result)
  have TapeAt (l : ResidentPackedLane k) (v : Bool) :
      out.2 ((residentDenseNumber k).symm (residentDenseLiftAddr k (.inl (l,v))))=
        toomStandardBitTape (result.bank l v) := by
    let j := (residentPackedNumber k).symm (.inl (l,v))
    have L := congrFun (congrArg Prod.snd Projected) j
    have H : (residentDenseInclusion k).address j=
        (residentDenseNumber k).symm (residentDenseLiftAddr k (.inl (l,v))) := by
      change (residentDenseNumber k).symm (residentDenseLiftAddr k
        ((residentPackedNumber k) ((residentPackedNumber k).symm (.inl (l,v)))))=_
      rw [Equiv.apply_symm_apply]
    change out.2 ((residentDenseInclusion k).address j)=old.tapes j at L
    rw [H] at L
    refine L.trans ?_
    change toomStandardBitTape ((dense_origin FactorizationAlgebra.MountedToomFixedSchedule
      PrimeFieldTapeLedger.ReducedAddTape.fixedBatchTape) result.bank result.stack result.depth
        ((residentPackedNumber k) ((residentPackedNumber k).symm (.inl (l,v)))))=_
    rw [Equiv.apply_symm_apply]; rfl
  have Width' (v : Bool) : out.2 ((residentDenseNumber k).symm (.inl (.inl 9,v)))=
      prepackedWordTape [] (List.replicate o false) v :=
    (TapeAt (.inl 9) v).trans ((toomStandardWordTape_eq Width v).trans
      (prepackedWordTape_eq [] (List.replicate o false) v).symm)
  have Loans' (j : Fin (toomRoleLoanCount k)) (v : Bool) :
      out.2 ((residentDenseNumber k).symm (.inl (.inr j,v)))=Tape.mk₁ [] :=
    (TapeAt (.inr j) v).trans (toomStandardWordTape_eq (Loans j) v)
  have Output' (v : Bool) : out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=
      toomStandardBitTape (word v) := TapeAt ((residentCorrectionAt k) 9) v
  have Count' (v : Bool) : out.2 ((residentDenseNumber k).symm (.inl (.inl 6,v)))=
      prepackedWordTape (List.replicate ds.length true) [] v :=
    (TapeAt (.inl 6) v).trans ((toomStandardWordTape_eq Count v).trans
      (prepackedWordTape_eq (List.replicate ds.length true) [] v).symm)
  have CutPrime' (v : Bool) : out.2 ((residentDenseNumber k).symm (.inl (.inl 7,v)))=
      prepackedWordTape [] div v :=
    (TapeAt (.inl 7) v).trans ((toomStandardWordTape_eq CutPrime v).trans
      (prepackedWordTape_eq [] div v).symm)
  have CutBlank' (v : Bool) : out.2 ((residentDenseNumber k).symm (.inl (.inl 10,v)))=
      Tape.mk₁ [] :=
    (TapeAt (.inl 10) v).trans (toomStandardWordTape_eq CutBlank v)
  exact ⟨ticks,Bound,out,old,word,rfl,Projected,Preserved,Output',On,Observed,Width',Loans',Count',
    CutPrime',CutBlank'⟩

/-- Legacy first product readback, retaining the original single-loan interface. -/
theorem mountedLiveResidentArithmeticAtWithCutLanes {k : Nat} (hk : 0<k) (Hk : 1<k)
    (entry : Fin (residentDenseTapeCount k) → Tape Bool)
    (x y seed div : List Bool) (w o p : Nat) (ds : List Nat) (tail : List Bool)
    (E : residentTapeView (residentDenseInclusion k)
      ((residentEntryAt k hk (residentOperandFields x y seed div w ds.length o)).1,entry)=
      residentEntryAt k hk (residentOperandFields x y seed div w ds.length o))
    (Longer : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w ds++tail)
    (Raw : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w ds))
    (Bound : ∀ i ∈ ds, i<2^w) (First : seed.length≤(2*w)*ds.length)
    (Trial : div.length≤ds.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let oldPayload := residentOperandFields x y seed div w ds.length o
    let bits := packFixedBlocks o (ds.map (·%p))
    let maxTicks := residentOperandBudgetAt k x.length y.length seed.length div.length w ds.length o
    ∃ ticks≤maxTicks, ∃ (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
         (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair),
      (residentDenseMachineAt k hk Hk).run ticks ((residentEntryAt k hk oldPayload).1,entry)=out ∧
      residentTapeView (residentDenseInclusion k) out=residentConfig (.reciprocal old) ∧
      (∀ j, (residentDenseInclusion k).select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],bits⟩ ∧ toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=
        some (fun v => toomStandardBitTape (word v)) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 9,v)))=
        prepackedWordTape [] (List.replicate o false) v) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v)))=Tape.mk₁ []) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 6,v)))=
        prepackedWordTape (List.replicate ds.length true) [] v) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 7,v)))=prepackedWordTape [] div v) ∧
      ∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 10,v)))=Tape.mk₁ [] := by
  intro oldPayload bits maxTicks
  obtain ⟨ticks,Cost,out,old,word,Run,Proj,Frame,Read,Value,Observed,Width,Loans,Count,CutPrime,CutBlank⟩ :=
    mountedLiveResidentArithmeticAtWithSpareLoans hk Hk entry x y seed div w o p ds tail E
      Longer Slots Raw Bound First Trial Small Prime Output Divisor Seed
  exact ⟨ticks,Cost,out,old,word,Run,Proj,Frame,Read,Value,Observed,Width,
    Loans (residentDrainLoanIndex k),Count,CutPrime,CutBlank⟩

theorem mountedLiveResidentArithmeticAtWithDrain {k : Nat} (hk : 0<k) (Hk : 1<k)
    (entry : Fin (residentDenseTapeCount k) → Tape Bool)
    (x y seed div : List Bool) (w o p : Nat) (ds : List Nat) (tail : List Bool)
    (E : residentTapeView (residentDenseInclusion k)
      ((residentEntryAt k hk (residentOperandFields x y seed div w ds.length o)).1,entry)=
      residentEntryAt k hk (residentOperandFields x y seed div w ds.length o))
    (Longer : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w ds++tail)
    (Raw : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w ds))
    (Bound : ∀ i ∈ ds, i<2^w) (First : seed.length≤(2*w)*ds.length)
    (Trial : div.length≤ds.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let oldPayload := residentOperandFields x y seed div w ds.length o
    let bits := packFixedBlocks o (ds.map (·%p))
    let maxTicks := residentOperandBudgetAt k x.length y.length seed.length div.length w ds.length o
    ∃ ticks≤maxTicks, ∃ (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
         (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair),
      (residentDenseMachineAt k hk Hk).run ticks ((residentEntryAt k hk oldPayload).1,entry)=out ∧
      residentTapeView (residentDenseInclusion k) out=residentConfig (.reciprocal old) ∧
      (∀ j, (residentDenseInclusion k).select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],bits⟩ ∧ toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=
        some (fun v => toomStandardBitTape (word v)) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 9,v)))=
        prepackedWordTape [] (List.replicate o false) v) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v)))=Tape.mk₁ []) ∧
      ∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 6,v)))=
        prepackedWordTape (List.replicate ds.length true) [] v := by
  intro oldPayload bits maxTicks
  obtain ⟨ticks,T,out,old,word,Run,Proj,Keep,On,View,Found,Width,Loan,Count,_,_⟩ :=
    mountedLiveResidentArithmeticAtWithCutLanes hk Hk entry x y seed div w o p ds tail E Longer
      Slots Raw Bound First Trial Small Prime Output Divisor Seed
  exact ⟨ticks,T,out,old,word,Run,Proj,Keep,On,View,Found,Width,Loan,Count⟩

theorem mountedLiveResidentArithmeticAt {k : Nat} (hk : 0<k) (Hk : 1<k)
    (entry : Fin (residentDenseTapeCount k) → Tape Bool)
    (x y seed div : List Bool) (w o p : Nat) (ds : List Nat) (tail : List Bool)
    (E : residentTapeView (residentDenseInclusion k)
      ((residentEntryAt k hk (residentOperandFields x y seed div w ds.length o)).1,entry)=
      residentEntryAt k hk (residentOperandFields x y seed div w ds.length o))
    (Longer : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w ds++tail)
    (Raw : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w ds))
    (Bound : ∀ i ∈ ds, i<2^w) (First : seed.length≤(2*w)*ds.length)
    (Trial : div.length≤ds.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let oldPayload := residentOperandFields x y seed div w ds.length o
    let bits := packFixedBlocks o (ds.map (·%p))
    let maxTicks := residentOperandBudgetAt k x.length y.length seed.length div.length w ds.length o
    ∃ ticks≤maxTicks, ∃ (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
         (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair),
      (residentDenseMachineAt k hk Hk).run ticks ((residentEntryAt k hk oldPayload).1,entry)=out ∧
      residentTapeView (residentDenseInclusion k) out=residentConfig (.reciprocal old) ∧
      (∀ j, (residentDenseInclusion k).select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],bits⟩ ∧ toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=
        some (fun v => toomStandardBitTape (word v)) := by
  intro oldPayload bits maxTicks
  obtain ⟨ticks,T,out,old,word,Run,Proj,Keep,On,View,Found,_,_,_⟩ :=
    mountedLiveResidentArithmeticAtWithDrain hk Hk entry x y seed div w o p ds tail E Longer
      Slots Raw Bound First Trial Small Prime Output Divisor Seed
  exact ⟨ticks,T,out,old,word,Run,Proj,Keep,On,View,Found⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The same paid execution from actual arbitrarily long dense streams
into the exact resident arithmetic, on a single numbered bank. Neither
the arithmetic result nor an execution trace is supplied. -/
theorem mountedResidentDenseArithmeticAt {k : Nat} (hk : 0<k) (Hk : 1<k)
    (xs ys : List (List Bool)) (x y seed div width pad : List Bool) (w o p : Nat)
    (ds : List Nat) (tail : List Bool)
    (ShapeX : ∀ z ∈ xs, z.length=width.length)
    (ShapeY : ∀ z ∈ ys, z.length=width.length) (Pos : 0<width.length)
    (PX : radixPadded pad.length xs=x) (PY : radixPadded pad.length ys=y)
    (Longer : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w ds++tail)
    (Raw : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w ds))
    (Bound : ∀ i ∈ ds, i<2^w) (First : seed.length≤(2*w)*ds.length)
    (Trial : div.length≤ds.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let payload := denseFieldPayload xs.flatten ys.flatten seed div
      (List.replicate w false) (List.replicate ds.length true) (List.replicate o false) width pad
    let bits := packFixedBlocks o (ds.map (·%p))
    let packingBudget := residentDensePackingBudget width.length pad.length xs.length ys.length
    let arithmeticBudget := (residentOperandBudgetAt k) x.length y.length seed.length div.length w ds.length o
    ∃ (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
        (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair) (entry : Fin (residentDenseTapeCount k) → Tape Bool),
      ChargedSegment ((residentDenseTickAt k) hk Hk)
        (.pack (.left .choose),denseFieldBankAt k payload) (.compute out.1,out.2) []
        (packingBudget+1+arithmeticBudget) ∧
      ChargedSegment ((residentDenseTickAt k) hk Hk)
        (.pack (.left .choose),denseFieldBankAt k payload) (.compute (.inl (.front .enter,residentLayoutAt k)),entry) [] (packingBudget+1) ∧
      residentTapeView (residentDenseInclusion k) ((.inl (.front .enter,residentLayoutAt k)),entry)=
        (residentEntryAt k) hk (residentOperandFields x y seed div w ds.length o) ∧
      residentTapeView (residentDenseInclusion k) out=residentConfig (.reciprocal old) ∧
      (∀ j, (residentDenseInclusion k).select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],bits⟩ ∧ toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=
        some (fun v => toomStandardBitTape (word v)) := by
  intro payload bits packingBudget arithmeticBudget
  obtain ⟨entry,bx,by',Packed,X,Y,VX,VY,Keep,_,_⟩ := mountedResidentDensePairAt k xs ys width pad seed div
    (List.replicate w false) (List.replicate ds.length true) (List.replicate o false) ShapeX ShapeY Pos
  let oldPayload := residentOperandFields x y seed div w ds.length o
  have E := mountedDenseReadyViewAt k hk xs.flatten ys.flatten seed div width pad x y w ds.length o
    entry bx by' X Y (PX ▸ VX) (PY ▸ VY) Keep
  have Gate : ChargedSegment ((residentDenseTickAt k) hk Hk)
      (.pack (.left .choose),((denseFieldBankAt k) payload)) (.compute ((residentEntryAt k) hk oldPayload).1,entry) [] (packingBudget+1) :=
    mountedDenseInvoke (residentDenseNumber k) (residentDenseLeft k) (residentDenseRight k) ((residentDenseMachineAt k) hk Hk)
      ((residentEntryAt k) hk oldPayload).1 ((denseFieldBankAt k) payload) entry packingBudget Packed
  obtain ⟨ticks,Bound,out,old,word,R,Projected,Preserved,Pair,On,Observed⟩ :=
    mountedLiveResidentArithmeticAt hk Hk entry x y seed div w o p ds tail E Longer Slots Raw Bound First
      Trial Small Prime Output Divisor Seed
  let M := (residentDenseMachineAt k) hk Hk
  have Paid : ChargedSegment ((residentDenseTickAt k) hk Hk) (.compute ((residentEntryAt k) hk oldPayload).1,entry)
      (.compute out.1,out.2) [] ticks := by
    refine ⟨ticks,le_rfl,?_⟩
    have H := mountedDenseInvokeRun (residentDenseNumber k) (residentDenseLeft k) (residentDenseRight k) M
      ((residentEntryAt k) hk oldPayload).1 ((residentEntryAt k hk oldPayload).1,entry) ticks
    rw [R] at H
    exact H
  obtain ⟨j,J,Whole⟩ := Gate.join Paid
  refine ⟨out,old,word,entry,⟨j,J.trans (Nat.add_le_add_left Bound (packingBudget+1)),Whole⟩,Gate,E,
    Projected,Preserved,Pair,On,Observed⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The same paid execution from actual arbitrarily long dense streams
into the exact resident arithmetic, on a single numbered bank. Neither
the arithmetic result nor an execution trace is supplied. -/
theorem mountedResidentDenseArithmetic
    (xs ys : List (List Bool)) (x y seed div width pad : List Bool) (w o p : Nat)
    (ds : List Nat) (tail : List Bool)
    (ShapeX : ∀ z ∈ xs, z.length=width.length)
    (ShapeY : ∀ z ∈ ys, z.length=width.length) (Pos : 0<width.length)
    (PX : radixPadded pad.length xs=x) (PY : radixPadded pad.length ys=y)
    (Longer : y.length≤x.length)
    (Slots : flatBaseMixedProduct x y=packFixedBlocks w ds++tail)
    (Raw : represented id (flatBaseMixedProduct x y)=represented id (packFixedBlocks w ds))
    (Bound : ∀ i ∈ ds, i<2^w) (First : seed.length≤(2*w)*ds.length)
    (Trial : div.length≤ds.length*w) (Small : o+1≤w) (Prime : 1<p) (Output : p≤2^o)
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p w (represented id seed)) :
    let hk : 0<2 := by decide
    let Hk : 1<2 := by decide
    let payload := denseFieldPayload xs.flatten ys.flatten seed div
      (List.replicate w false) (List.replicate ds.length true) (List.replicate o false) width pad
    let bits := packFixedBlocks o (ds.map (·%p))
    let packingBudget := residentDensePackingBudget width.length pad.length xs.length ys.length
    let arithmeticBudget := residentOperandBudget x.length y.length seed.length div.length w ds.length o
    ∃ (out : FixedBitMultitape.Config (ResidentControl 2 hk) 668)
        (old : ToomFixedBatchState 2 660 hk) (word : BaseBitPair) (entry : Fin 668 → Tape Bool),
      ChargedSegment (f7DenseResidentTick hk Hk)
        (.pack (.left .choose),denseFieldBank payload) (.compute out.1,out.2) []
        (packingBudget+1+arithmeticBudget) ∧
      ChargedSegment (f7DenseResidentTick hk Hk)
        (.pack (.left .choose),denseFieldBank payload) (.compute (f7OldEntry hk).1,entry) [] (packingBudget+1) ∧
      residentTapeView f7DenseInclusion ((f7OldEntry hk).1,entry)=
        residentOldEntry hk (residentOperandFields x y seed div w ds.length o) ∧
      residentTapeView f7DenseInclusion out=residentConfig (.reciprocal old) ∧
      (∀ j, f7DenseInclusion.select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 (f7DenseNumber.symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],bits⟩ ∧ toomFixedBatchOutput f7OldCorrection f7OldNumber old=
        some (fun v => toomStandardBitTape (word v)) := by
  intro hk Hk
  exact mountedResidentDenseArithmeticAt hk Hk xs ys x y seed div width pad w o p ds tail
    ShapeX ShapeY Pos PX PY Longer Slots Raw Bound First Trial Small Prime Output Divisor Seed

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The actual six-bit dense input pairs run through both physical
packers, one paid multiplication-entry retag, and the unchanged
resident arithmetic on one preallocated bank. The final occupied/data
pair at original residue address 14 is not a copied or mounted answer. -/
theorem actual_f7_dense_resident_correction_withCount :
    let hk : 0<2 := by decide
    let Hk : 1<2 := by decide
    ∃ (out : FixedBitMultitape.Config (ResidentControl 2 hk) 668)
        (old : ToomFixedBatchState 2 660 hk) (word : BaseBitPair) (entry : Fin 668 → Tape Bool),
      ChargedSegment (f7DenseResidentTick hk Hk)
        (.pack (.left .choose),f7DenseBank) (.compute out.1,out.2) [] (120+f7OldBudget) ∧
      ChargedSegment (f7DenseResidentTick hk Hk)
        (.pack (.left .choose),f7DenseBank) (.compute (f7OldEntry hk).1,entry) [] 120 ∧
      residentTapeView f7DenseInclusion ((f7OldEntry hk).1,entry)=f7OldEntry hk ∧
      residentTapeView f7DenseInclusion out=residentConfig (.reciprocal old) ∧
      (∀ j, f7DenseInclusion.select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 (f7DenseNumber.symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],f7OldBits⟩ ∧ toomFixedBatchOutput f7OldCorrection f7OldNumber old=
        some (fun v => toomStandardBitTape (word v)) ∧ represented id f7OldBits=193 ∧
      (∀ v, out.2 (f7DenseNumber.symm (.inl (.inl 6,v)))=toomStandardBitTape (wordBitMount ⟨[true,true,true],[]⟩ v)) := by
  intro hk Hk
  obtain ⟨entry,x,y,Packed,X,Y,VX,VY,Keep,_,_⟩ := actual_f7_dense_packed_operands
  have E := actual_f7_dense_ready_view hk entry x y X Y VX VY Keep
  have Gate : ChargedSegment (f7DenseResidentTick hk Hk)
      (.pack (.left .choose),f7DenseBank) (.compute (f7OldEntry hk).1,entry) [] 120 :=
    mountedDenseInvoke f7DenseNumber f7DenseLeft f7DenseRight (f7DenseResidentMachine hk Hk)
      (f7OldEntry hk).1 f7DenseBank entry 119 Packed
  obtain ⟨result,⟨ticks,Bound,Run⟩,Observe,Word,Value,Count⟩ :=
    actual_f7_resident_spread_correction_withCount f7OldNumber
  let old := toomFixedBatchAmbient hk f7OldNumber (.correction (.ready result))
  have Ref := residentMultitape_run hk Hk f7OldNumber f7OldPrimary f7OldSpread f7OldWires ticks
    (.convolution (toomFixedProductAmbient hk f7OldPrimary f7OldNumber f7OldStart))
  rw [Run] at Ref
  have Ref' : (f7OldMachine hk Hk).run ticks (f7OldEntry hk)=residentConfig (.reciprocal old) := Ref
  let M := f7DenseResidentMachine hk Hk
  let out := M.run ticks ((f7OldEntry hk).1,entry)
  obtain ⟨Projected,Preserved⟩ :=
    residentTapeRun f7DenseInclusion (f7OldMachine hk Hk) ((f7OldEntry hk).1,entry) ticks
  rw [E,Ref'] at Projected
  have Paid : ChargedSegment (f7DenseResidentTick hk Hk) (.compute (f7OldEntry hk).1,entry)
      (.compute out.1,out.2) [] ticks :=
    ⟨ticks,le_rfl,mountedDenseInvokeRun f7DenseNumber f7DenseLeft f7DenseRight M (f7OldEntry hk).1
      ((f7OldEntry hk).1,entry) ticks⟩
  obtain ⟨j,J,Whole⟩ := Gate.join Paid
  let word := result.bank (f7OldCorrection 9)
  have On : WordBitView word ⟨[],f7OldBits⟩ := Word
  have Observed : toomFixedBatchOutput f7OldCorrection f7OldNumber old=
      some (fun v => toomStandardBitTape (word v)) :=
    (toomFixedBatchOutput_ready hk f7OldCorrection f7OldNumber result)
  have Physical : ticks≤f7OldBudget := Bound
  have Prefix : j≤120+ticks := J
  have Charge : j≤120+f7OldBudget := Prefix.trans (Nat.add_le_add_left Physical 120)
  have Joined : ChargedSegment (f7DenseResidentTick hk Hk)
      (.pack (.left .choose),f7DenseBank) (.compute out.1,out.2) [] (120+f7OldBudget) :=
    ⟨j,Charge,Whole⟩
  have Spent (v : Bool) : out.2 (f7DenseNumber.symm (.inl (.inl 6,v)))=
      toomStandardBitTape (wordBitMount ⟨[true,true,true],[]⟩ v) := by
    let i := f7OldNumber.symm (.inl (.inl 6,v))
    have Port := congrFun (congrArg Prod.snd Projected) i
    have Addr : f7DenseInclusion.address i=f7DenseNumber.symm (.inl (.inl 6,v)) := by
      change f7DenseNumber.symm (f7DenseLiftAddr (f7OldNumber (f7OldNumber.symm (.inl (.inl 6,v)))))=_
      rw [Equiv.apply_symm_apply]
      rfl
    change out.2 (f7DenseInclusion.address i)=old.tapes i at Port
    rw [Addr] at Port
    refine Port.trans ?_
    change (toomFixedBatchAmbient hk f7OldNumber (.correction (.ready result))).tapes
      (f7OldNumber.symm (.inl (.inl 6,v)))=_
    change toomStandardBitTape
      ((dense_origin FactorizationAlgebra.MountedToomFixedSchedule PrimeFieldTapeLedger.ReducedAddTape.fixedBatchTape)
        result.bank result.stack result.depth (f7OldNumber (f7OldNumber.symm (.inl (.inl 6,v)))))=_
    rw [Equiv.apply_symm_apply]
    exact toomStandardWordTape_eq Count v
  refine ⟨out,old,word,entry,Joined,Gate,E,Projected,Preserved,?_,On,Observed,Value,Spent⟩
  intro v
  let i := f7OldNumber.symm (.inl (f7OldCorrection 9,v))
  have Port := congrFun (congrArg Prod.snd Projected) i
  have Address : f7DenseInclusion.address i=f7DenseNumber.symm (.inl (.inl 14,v)) := by
    change f7DenseNumber.symm (f7DenseLiftAddr (f7OldNumber (f7OldNumber.symm (.inl (f7OldCorrection 9,v)))))=_
    rw [Equiv.apply_symm_apply]
    rfl
  change out.2 (f7DenseInclusion.address i)=old.tapes i at Port
  rw [Address] at Port
  exact Port.trans (toomFixedBatchOutput_pair f7OldCorrection f7OldNumber old _ Observed v)

theorem actual_f7_dense_resident_correction :
    let hk : 0<2 := by decide
    let Hk : 1<2 := by decide
    ∃ (out : FixedBitMultitape.Config (ResidentControl 2 hk) 668)
        (old : ToomFixedBatchState 2 660 hk) (word : BaseBitPair) (entry : Fin 668 → Tape Bool),
      ChargedSegment (f7DenseResidentTick hk Hk)
        (.pack (.left .choose),f7DenseBank) (.compute out.1,out.2) [] (120+f7OldBudget) ∧
      ChargedSegment (f7DenseResidentTick hk Hk)
        (.pack (.left .choose),f7DenseBank) (.compute (f7OldEntry hk).1,entry) [] 120 ∧
      residentTapeView f7DenseInclusion ((f7OldEntry hk).1,entry)=f7OldEntry hk ∧
      residentTapeView f7DenseInclusion out=residentConfig (.reciprocal old) ∧
      (∀ j, f7DenseInclusion.select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 (f7DenseNumber.symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],f7OldBits⟩ ∧ toomFixedBatchOutput f7OldCorrection f7OldNumber old=
        some (fun v => toomStandardBitTape (word v)) ∧ represented id f7OldBits=193 := by
  intro hk Hk
  obtain ⟨out,old,word,entry,R,G,E,V,K,O,W,P,N,_⟩ := actual_f7_dense_resident_correction_withCount
  exact ⟨out,old,word,entry,R,G,E,V,K,O,W,P,N⟩


private def densePackPhaseCode : DensePackPhase → Fin 5 ⊕ Fin 3 ⊕ Fin 3
  | .choose => .inl 0 | .body false => .inl 1 | .body true => .inl 2
  | .ready => .inl 3 | .bad => .inl 4
  | .startBack i => .inr (.inl i) | .back i => .inr (.inr i)

private def densePackPhaseDecode : Fin 5 ⊕ Fin 3 ⊕ Fin 3 → DensePackPhase
  | .inl i => match i.val with | 0 => .choose | 1 => .body false | 2 => .body true | 3 => .ready | _ => .bad
  | .inr (.inl i) => .startBack i | .inr (.inr i) => .back i

set_option linter.style.haveILetI false in
private theorem denseInvokeFinite {Q : Type} (F : Finite Q) : Finite (DenseInvokePhase Q) := by
  letI : Finite Q := F
  letI : Finite DensePackPhase := Finite.of_injective densePackPhaseCode
    (show Function.LeftInverse densePackPhaseDecode densePackPhaseCode from by
      intro p
      cases p with
      | body b => cases b <;> rfl
      | choose | startBack | back | ready | bad => rfl).injective
  let Code : DenseInvokePhase Q → (Bool × DensePackPhase) ⊕ Q :=
    fun | .pack (.left p) => .inl (false,p) | .pack (.right p) => .inl (true,p) | .compute p => .inr p
  let Decode : (Bool × DensePackPhase) ⊕ Q → DenseInvokePhase Q :=
    fun | .inl (false,p) => .pack (.left p) | .inl (true,p) => .pack (.right p) | .inr p => .compute p
  exact Finite.of_injective Code (show Function.LeftInverse Decode Code from by
    intro p
    cases p with | pack p => cases p <;> rfl | compute p => rfl).injective

private def denseInputRow {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (p : DensePackPhase) (heads : Fin n → Bool) : DensePackPhase × (Fin n → Bool × Option Dir) :=
  let rd := fun i v => heads (number.symm (.inl (ports i,v)))
  let g := densePackPlan rd p
  (g.1,fun j => (dense_origin FactorizationAlgebra.MountedToomFixedSchedule
    PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction) (heads j)
      (denseSharedRow ports rd g.2 (number j)))

private theorem denseInputRow_eq {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (p : DensePackPhase) (t : Fin n → Tape Bool) :
    let g := denseInputRow number ports p (fun j => (t j).head)
    (g.1,fun j => match (g.2 j).2 with
      | none => (t j).write (g.2 j).1
      | some d => ((t j).write (g.2 j).1).move d)=(densePackFixedTick number ports (p,t)).1 := by
  intro g
  refine Prod.ext rfl (funext fun j => ?_)
  exact (dense_origin FactorizationAlgebra.MountedToomFixedSchedule
    PrimeFieldTapeLedger.ReducedAddTape.toomConventionalAction_eq) (t j) _

/-- Conventional finite-control presentation of the very same mounted
dense-input path. The packing rows use the original head selector; no
new arithmetic row or additional tape array is introduced. -/
def denseInvokeMultitape {k n : Nat} {Lane Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    (M : FixedBitMultitape Q n) (enter : Q) : FixedBitMultitape (DenseInvokePhase Q) n where
  controlFinite := denseInvokeFinite M.controlFinite
  transition p heads :=
    match p with
    | .pack (.left p) =>
      if denseSettled p then some (.pack (.right .choose),fun i => (heads i,none))
      else let g := denseInputRow number left p heads; some (.pack (.left g.1),g.2)
    | .pack (.right p) =>
      if denseSettled p then some (.compute enter,fun i => (heads i,none))
      else let g := denseInputRow number right p heads; some (.pack (.right g.1),g.2)
    | .compute p => (M.transition p heads).map fun (q,row) => (.compute q,row)

private theorem denseConventionalComputeStep {k n : Nat} {Lane Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    (M : FixedBitMultitape Q n) (enter : Q) (s : FixedBitMultitape.Config Q n) :
    (denseInvokeMultitape number left right M enter).step (.compute s.1,s.2)=
      (M.step s).map (fun q => (.compute q.1,q.2)) := by
  simp only [FixedBitMultitape.step,denseInvokeMultitape]
  generalize M.transition s.1 (fun i => (s.2 i).head)=r
  rcases r with _|⟨p,row⟩ <;> rfl

set_option linter.unusedSimpArgs false in
theorem denseInvokeMultitape_advance {k n : Nat} {Lane Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    (M : FixedBitMultitape Q n) (enter : Q) (s : DenseInvokeFixed Q n) :
    (denseInvokeMultitape number left right M enter).advance s=(denseInvokeTick number left right M enter s).1 := by
  rcases s with ⟨p,t⟩
  cases p with
  | pack p =>
    cases p with
    | left p =>
      by_cases D : denseSettled p=true
      · simp only [FixedBitMultitape.advance,FixedBitMultitape.step,denseInvokeMultitape,denseInvokeTick,
          densePairReady,densePairTick,D,ite_true,Bool.false_eq_true,ite_false,Option.map_some,Option.getD_some,
          Tape.write_self]
      · simp only [FixedBitMultitape.advance,FixedBitMultitape.step,denseInvokeMultitape,denseInvokeTick,
          densePairReady,densePairTick,ite_eq_right D,Bool.false_eq_true,ite_false,Option.map_some,Option.getD_some]
        exact congrArg (fun x : DensePackFixed n => (DenseInvokePhase.pack (Q:=Q) (.left x.1),x.2)) (denseInputRow_eq number left p t)
    | right p =>
      have R : densePairReady (.right p,t)=denseSettled p := by cases p <;> rfl
      by_cases D : denseSettled p=true
      · simp only [FixedBitMultitape.advance,FixedBitMultitape.step,denseInvokeMultitape,denseInvokeTick,
          R,D,ite_true,Option.map_some,Option.getD_some,Tape.write_self]
      · simp only [FixedBitMultitape.advance,FixedBitMultitape.step,denseInvokeMultitape,denseInvokeTick,
          R,densePairTick,ite_eq_right D,Option.map_some,Option.getD_some]
        exact congrArg (fun x : DensePackFixed n => (DenseInvokePhase.pack (Q:=Q) (.right x.1),x.2)) (denseInputRow_eq number right p t)
  | compute p =>
    rw [FixedBitMultitape.advance,denseConventionalComputeStep number left right M enter (p,t)]
    change _ = (let q := (M.step (p,t)).getD (p,t); (DenseInvokePhase.compute q.1,q.2))
    generalize M.step (p,t)=z
    cases z <;> rfl

theorem denseInvokeMultitape_run {k n : Nat} {Lane Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    (M : FixedBitMultitape Q n) (enter : Q) (s : DenseInvokeFixed Q n) (ticks : Nat) :
    (denseInvokeMultitape number left right M enter).run ticks s=
      (execute (denseInvokeTick number left right M enter) ticks s).1 := by
  induction ticks generalizing s with
  | zero => rfl
  | succ ticks IH => simp only [FixedBitMultitape.run,denseInvokeMultitape_advance,IH,execute.eq_2]

set_option maxRecDepth 10000 in
/-- Install the original computation control on the already live
board, following the two charged packing passes and one stationary
routing transition. This only certifies entry, not the execution of M. -/
theorem mountedLiveDenseInvokeAt_withRightSpent {Q : Type} (k : Nat)
    (M : FixedBitMultitape Q (residentDenseTapeCount k)) (enter : Q)
    (bank : Fin (residentDenseTapeCount k) → Tape Bool)
    (xs ys : List (List Bool)) (w p : List Bool) (bankIn : DenseLivePairInput k bank xs ys w p)
    (ShapeX : ∀ bits ∈ xs, bits.length=w.length) (ShapeY : ∀ bits ∈ ys, bits.length=w.length)
    (Pos : 0<w.length) :
    let number := residentDenseNumber k
    let C := denseInvokeMultitape number (residentDenseLeft k) (residentDenseRight k) M enter
    ∃ (i : ℕ) (out : Fin (residentDenseTapeCount k) → Tape Bool),
      i ≤ residentDensePackingBudget w.length p.length xs.length ys.length+1 ∧
      C.run i (.pack (.left .choose),bank)=(.compute enter,out) ∧
      (∀ v, out (number.symm (.inl (.inl 15,v)))=prepackedWordTape [] (radixPadded p.length xs) v) ∧
      (∀ v, out (number.symm (.inl (.inl 16,v)))=prepackedWordTape [] (radixPadded p.length ys) v) ∧
      (∀ v, out (number.symm (.inl (.inl 19,v)))=prepackedWordTape [] w v) ∧
      (∀ v, out (number.symm (.inl (.inl 20,v)))=prepackedWordTape [] p v) ∧
      (∀ a, spreadParked (residentDenseLeft k) a → spreadParked (residentDenseRight k) a →
        out (number.symm a)=bank (number.symm a)) ∧
      ∀ v, out (number.symm (.inl (.inl 18,v)))=prepackedWordTape ys.flatten.reverse [] v := by
  let number := residentDenseNumber k
  obtain ⟨out,x,y,packed,X,Y,VX,VY,K,W,P,Spent⟩ :=
    mountedLiveDensePairAt_withRightSpent k bank xs ys w p bankIn ShapeX ShapeY Pos
  obtain ⟨i,B,R⟩ := mountedDenseInvoke number (residentDenseLeft k) (residentDenseRight k) M enter
    bank out (residentDensePackingBudget w.length p.length xs.length ys.length) packed
  refine ⟨i,out,B,?_,?_,?_,W,P,K,Spent⟩
  · rw [denseInvokeMultitape_run,R]
  · intro v
    rw [prepackedWordTape_eq]
    exact (X v).trans (toomStandardWordTape_eq VX v)
  · intro v
    rw [prepackedWordTape_eq]
    exact (Y v).trans (toomStandardWordTape_eq VY v)

/-- The legacy readback from the same stronger physical witness. -/
theorem mountedLiveDenseInvokeAt {Q : Type} (k : Nat)
    (M : FixedBitMultitape Q (residentDenseTapeCount k)) (enter : Q)
    (bank : Fin (residentDenseTapeCount k) → Tape Bool)
    (xs ys : List (List Bool)) (w p : List Bool) (bankIn : DenseLivePairInput k bank xs ys w p)
    (ShapeX : ∀ bits ∈ xs, bits.length=w.length) (ShapeY : ∀ bits ∈ ys, bits.length=w.length)
    (Pos : 0<w.length) :
    let number := residentDenseNumber k
    let C := denseInvokeMultitape number (residentDenseLeft k) (residentDenseRight k) M enter
    ∃ (i : ℕ) (out : Fin (residentDenseTapeCount k) → Tape Bool),
      i ≤ residentDensePackingBudget w.length p.length xs.length ys.length+1 ∧
      C.run i (.pack (.left .choose),bank)=(.compute enter,out) ∧
      (∀ v, out (number.symm (.inl (.inl 15,v)))=prepackedWordTape [] (radixPadded p.length xs) v) ∧
      (∀ v, out (number.symm (.inl (.inl 16,v)))=prepackedWordTape [] (radixPadded p.length ys) v) ∧
      (∀ v, out (number.symm (.inl (.inl 19,v)))=prepackedWordTape [] w v) ∧
      (∀ v, out (number.symm (.inl (.inl 20,v)))=prepackedWordTape [] p v) ∧
      ∀ a, spreadParked (residentDenseLeft k) a → spreadParked (residentDenseRight k) a →
        out (number.symm a)=bank (number.symm a) := by
  dsimp only
  obtain ⟨i,out,B,Run,X,Y,Width,Pad,Park,_⟩ :=
    mountedLiveDenseInvokeAt_withRightSpent k M enter bank xs ys w p bankIn ShapeX ShapeY Pos
  exact ⟨i,out,B,Run,X,Y,Width,Pad,Park⟩

private theorem residentTapeStop {Q : Type} {m n : Nat} (E : ResidentTapeLanes m n)
    (M : FixedBitMultitape Q m) (s : FixedBitMultitape.Config Q n)
    (Halt : M.step (residentTapeView E s)=none) :
    (residentTapeMachine E M).step s=none := by
  rcases s with ⟨p,t⟩
  simp only [FixedBitMultitape.step,residentTapeView,residentTapeMachine] at Halt ⊢
  cases T : M.transition p (fun i => (t (E.address i)).head)
  · rfl
  · rw [T] at Halt
    cases Halt

theorem denseInvokeMultitape_halt {k n : Nat} {Lane Q : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (left right : Fin 4 ↪ Lane)
    (M : FixedBitMultitape Q n) (enter : Q) (s : FixedBitMultitape.Config Q n)
    (Halt : M.step s=none) :
    (denseInvokeMultitape number left right M enter).step (.compute s.1,s.2)=none := by
  rw [denseConventionalComputeStep,Halt]
  rfl


private def f7DenseWireInput : List (List Bool) := List.ofFn f7DensePayload

private def residentDenseLoadLane : Fin 9 ↪ Fin 21 :=
  ⟨![17,18,1,7,4,6,9,19,20],by
    intro i j E; fin_cases i <;> fin_cases j <;> first | rfl | contradiction⟩

private def residentDenseLoadPort (k : Nat) : Fin 9 × Bool ↪ Fin (residentDenseTapeCount k) :=
  ⟨fun (i,v) => (residentDenseNumber k).symm (.inl (.inl (residentDenseLoadLane i),v)),by
    intro i j E
    have H := Sum.inl.inj ((residentDenseNumber k).symm.injective E)
    exact Prod.ext (residentDenseLoadLane.injective (Sum.inl.inj (congrArg Prod.fst H)))
      (congrArg (fun z : (ResidentDenseLane k) × Bool => z.2) H)⟩

set_option maxRecDepth 10000 in
private theorem denseFieldLoadedAt (k : Nat) (payload : Fin 9 → List Bool) :
    (dense_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticPrepackedBank)
      (residentDenseLoadPort k) payload 9=(denseFieldBankAt k) payload := by
  funext j
  by_cases E : ∃ i v, (residentDenseLoadPort k) (i,v)=j
  · obtain ⟨i,v,rfl⟩ := E
    rw [(dense_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_selected),
      ite_eq_left i.isLt,
      show (residentDenseLoadPort k) (i,v)=(residentDenseNumber k).symm (.inl (.inl (residentDenseLoadLane i),v)) from rfl,
      (denseFieldAddress k),prepackedWordTape_eq]
    fin_cases i <;> rfl
  · rw [(dense_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticBank_blank)
      (residentDenseLoadPort k) payload 9 j (fun i v H => E ⟨i,v,H⟩)]
    generalize J : (residentDenseNumber k) j=addr
    have N : (residentDenseNumber k).symm addr=j := by rw [←J,Equiv.symm_apply_apply]
    rw [←N]
    rcases addr with ⟨word,v⟩|carrier
    · rw [(denseFieldAddress k)]
      rcases word with i|i
      · have Away (q : Fin 9) : residentDenseLoadLane q≠i := by
          intro H
          apply E
          refine ⟨q,v,?_⟩
          change (residentDenseNumber k).symm (.inl (.inl (residentDenseLoadLane q),v))=j
          rw [H]
          exact N
        fin_cases i
        all_goals first
          | (cases v <;> rfl)
          | (exfalso; exact Away 0 rfl)
          | (exfalso; exact Away 1 rfl)
          | (exfalso; exact Away 2 rfl)
          | (exfalso; exact Away 3 rfl)
          | (exfalso; exact Away 4 rfl)
          | (exfalso; exact Away 5 rfl)
          | (exfalso; exact Away 6 rfl)
          | (exfalso; exact Away 7 rfl)
          | (exfalso; exact Away 8 rfl)
      · cases v <;> rfl
    · exact (denseFieldCarrier k payload carrier).symm

private def residentDenseCore (k : Nat) (hk : 0<k) (Hk : 1<k) :=
  denseInvokeMultitape (residentDenseNumber k) (residentDenseLeft k) (residentDenseRight k) ((residentDenseMachineAt k) hk Hk) (.inl (.front .enter,residentLayoutAt k))

private def residentDenseLoader (k : Nat) (hk : 0<k) (Hk : 1<k) :=
  prepackedMultitape ((residentDenseCore k) hk Hk) (.pack (.left .choose)) (fun i v => (residentDenseLoadPort k) (i,v))

private def residentDenseDrain (k : Nat) (v : Bool) : Fin (residentDenseTapeCount k+1) :=
  ((residentDenseNumber k).symm (.inl (.inl 14,v))).succ

private theorem residentDenseDrain_injective (k : Nat) : Function.Injective (residentDenseDrain k) := by
  intro v u E
  exact congrArg Prod.snd (Sum.inl.inj ((residentDenseNumber k).symm.injective (Fin.succ_inj.mp E)))

/-- The same conventional nine-field loader and output drain, numbered
only by the fixed chosen arity. No width-dependent control field. -/
def residentDenseSource (k : Nat) (hk : 0<k) (Hk : 1<k) :=
  prepackedOutputMultitape ((residentDenseLoader k) hk Hk) (residentDenseDrain k)

private def f7DenseSource (hk : 0<2) (Hk : 1<2) :
    FixedBitMultitape ((PrepackedControl 9 (DenseInvokePhase (ResidentControl 2 hk))) ⊕ PrepackedDrainPhase) 670 :=
  residentDenseSource 2 hk Hk

/-- Unescaped payload bits in the actual nine literal fields. -/
def denseFieldSize (payload : Fin 9 → List Bool) : Nat := ((List.ofFn payload).map List.length).sum

theorem denseFieldWireLength (payload : Fin 9 → List Bool) :
    (bootWire (List.ofFn payload)).length=2*denseFieldSize payload+9 := by
  rw [bootWireLength,List.length_ofFn,denseFieldSize]

private theorem denseLoaderCount {m : Nat} (fields : List (Fin m × List Bool)) :
    prepackedTicks fields=3*(fields.map (fun x => x.2.length)).sum+4*fields.length := by
  induction fields with
  | nil => rfl
  | cons a rest IH =>
    change prepackedFieldTicks a.2+prepackedTicks rest=
      3*(a.2.length+(rest.map (fun x => x.2.length)).sum)+4*(rest.length+1)
    rw [IH,prepackedFieldTicks]
    omega

theorem densePacketLoadTicks {m : Nat} (payload : Fin (m+1) → List Bool) :
    prepackedTicks (staticPrepackedFields payload)=3*((List.ofFn payload).map List.length).sum+4*(m+1) := by
  have E : ((staticPrepackedFields payload).map (fun x => x.2.length))=(List.ofFn payload).map List.length := by
    change (staticPrepackedFields payload).map (List.length ∘ Prod.snd)=_
    rw [←List.map_map]
    rw [(dense_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.staticMap)]
  rw [denseLoaderCount,E,staticPrepackedFields,List.length_ofFn]

theorem denseFieldLoadTicks (payload : Fin 9 → List Bool) :
    prepackedTicks (staticPrepackedFields payload)=3*denseFieldSize payload+36 :=
  densePacketLoadTicks payload

private theorem denseFieldLoadRunAt (k : Nat) (hk : 0<k) (Hk : 1<k) (payload : Fin 9 → List Bool) :
    ((residentDenseLoader k) hk Hk).run (3*denseFieldSize payload+36) (prepackedInitial 0 (bootWire (List.ofFn payload))) =
      prepackedLift (Tape.mk₂ (bootWire (List.ofFn payload)).reverse [])
        (.pack (.left .choose),(denseFieldBankAt k) payload) := by
  have P := (dense_origin CSLibReciprocalResidentF7
    PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentLoadRoute)
    ((residentDenseCore k) hk Hk) (.pack (.left .choose)) (residentDenseLoadPort k) payload ((denseFieldBankAt k) payload)
    ((denseFieldLoadedAt k) payload)
  rw [denseFieldLoadTicks payload] at P
  exact P

private theorem residentDenseCoreReady (k : Nat) (hk : 0<k) (Hk : 1<k)
    (s : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k)) (old : ToomFixedBatchState k (residentPackedTapeCount k) hk)
    (Proj : residentTapeView (residentDenseInclusion k) s=residentConfig (.reciprocal old))
    (Seen : (toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old).isSome=true) :
    ((residentDenseCore k) hk Hk).step (.compute s.1,s.2)=none := by
  have Old : ((residentMachineAt k) hk Hk).step (residentConfig (.reciprocal old))=none :=
    residentMultitape_ready hk Hk (residentPackedNumber k) (residentPrimaryAt k) (residentSpreadAt k) (residentWiresAt k) old Seen
  have Full : ((residentDenseMachineAt k) hk Hk).step s=none :=
    residentTapeStop (residentDenseInclusion k) ((residentMachineAt k) hk Hk) s (by rw [Proj]; exact Old)
  exact denseInvokeMultitape_halt (residentDenseNumber k) (residentDenseLeft k) (residentDenseRight k)
    ((residentDenseMachineAt k) hk Hk) (.inl (.front .enter,residentLayoutAt k)) s Full

/-- The arithmetic output pair inside the already serialized cold source;
the two outer tapes are ordinary output and ordinary input. -/
def residentDenseOutputAddress (k : Nat) (v : Bool) : Fin (residentDenseTapeCount k+2) :=
  (residentDenseDrain k v).succ

/-- These two restored residue tracks are distinct even after both
ordinary source tapes were added. -/
theorem residentDenseOutputAddress_injective (k : Nat) :
    Function.Injective (residentDenseOutputAddress k) := by
  intro v u E
  exact residentDenseDrain_injective k (Fin.succ_inj.mp E)

private theorem denseSourceFreezeFrom {Q : Type} {N : Nat}
    (M : FixedBitMultitape Q N) (s : FixedBitMultitape.Config Q N) (j r : Nat)
    (J : j≤r) (Stop : M.step (M.run j s)=none) :
    M.run r s=M.run j s := by
  have Freeze (a : Nat) : M.run a (M.run j s)=M.run j s := by
    induction a with
    | zero => rfl
    | succ a ih =>
      simpa only [FixedBitMultitape.run,FixedBitMultitape.advance,Stop,Option.getD_none] using ih
  calc
    M.run r s = M.run (j+(r-j)) s := congrArg (fun b => M.run b s) (by omega)
    _ = _ := by rw [FixedBitMultitape.run_add]; exact Freeze _

/-- Literal initial view of the existing dense source on its selected
    engine rails. This is a reference for the inlet receipt, not a row
    that installs a board. -/
def residentDenseLoadInitialAt (k : Nat) (hk : 0<k) (payload : Fin 9 → List Bool) :
    FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk)) ⊕ PrepackedDrainPhase)
      (residentDenseTapeCount k+2) :=
  prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire (List.ofFn payload)))

/-- The existing first packer phase with all nine input fields loaded.
    The input is spent and the ordinary output is still blank. -/
def residentDenseLoadReadyAt (k : Nat) (hk : 0<k) (payload : Fin 9 → List Bool) :
    FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk)) ⊕ PrepackedDrainPhase)
      (residentDenseTapeCount k+2) :=
  prepackedOutputLift (Tape.mk₁ [])
    (prepackedLift (Tape.mk₂ (bootWire (List.ofFn payload)).reverse [])
      (.pack (.left .choose),denseFieldBankAt k payload))

/-- The actual native source's nine-field live prefix, stopping before
    the weight/pack phase takes any row. No arithmetic witness is used. -/
theorem mountedResidentDenseLoadOnlyAt (k : Nat) (hk : 0<k) (Hk : 1<k)
    (payload : Fin 9 → List Bool) :
    let ticks := 3*denseFieldSize payload+36
    let C := residentDenseSource k hk Hk
    let init := residentDenseLoadInitialAt k hk payload
    C.run ticks init=residentDenseLoadReadyAt k hk payload ∧
      ∀ j < ticks, C.step (C.run j init)≠none := by
  intro ticks C init
  let L := residentDenseLoader k hk Hk
  let src := bootWire (List.ofFn payload)
  let beginLoad : FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk))) (residentDenseTapeCount k+1) :=
    prepackedInitial 0 src
  let loaded : FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk))) (residentDenseTapeCount k+1) :=
    prepackedLift (Tape.mk₂ src.reverse []) (.pack (.left .choose),denseFieldBankAt k payload)
  have Load : L.run ticks beginLoad=loaded := denseFieldLoadRunAt k hk Hk payload
  have Hit : L.step loaded≠none := by
    intro E
    change some _=none at E
    cases E
  have Live (j : Nat) (J : j < ticks) : L.step (L.run j beginLoad)≠none := by
    intro E
    have H := denseSourceFreezeFrom L beginLoad j ticks J.le E
    rw [Load] at H
    exact Hit (H.symm ▸ E)
  refine ⟨?_,?_⟩
  · change (prepackedOutputMultitape L (residentDenseDrain k)).run ticks
      (prepackedOutputLift (Tape.mk₁ []) beginLoad)=prepackedOutputLift (Tape.mk₁ []) loaded
    rw [prepackedOutput_runOld L (residentDenseDrain k) _ beginLoad ticks Live,Load]
  · intro j J
    change (prepackedOutputMultitape L (residentDenseDrain k)).step
      ((prepackedOutputMultitape L (residentDenseDrain k)).run j
        (prepackedOutputLift (Tape.mk₁ []) beginLoad))≠none
    rw [prepackedOutput_runOld L (residentDenseDrain k) _ beginLoad j
      (fun i I => Live i (I.trans J)),prepackedOutput_liftStep]
    exact Option.some_ne_none _

/-- Native compute-entry observation after the two original pack passes.
    The actual ordinary input and output tapes are not moved here. -/
def residentDenseComputeEntryAt (k : Nat) (hk : 0<k)
    (loaded : FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk)) ⊕ PrepackedDrainPhase)
      (residentDenseTapeCount k+2))
    (packed : Fin (residentDenseTapeCount k) → Tape Bool) :
    FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk)) ⊕ PrepackedDrainPhase)
      (residentDenseTapeCount k+2) :=
  prepackedOutputLift (loaded.2 0)
    (prepackedLift (loaded.2 1) (.compute (.inl (.front .enter,residentLayoutAt k)),packed))

/-- Literal frame of the two packing passes, on the reached engine bank.
    It includes the seed, divisor, arithmetic rulers, stack and depth. -/
def ResidentDensePackedFrameAt (k : Nat)
    (loaded packed : Fin (residentDenseTapeCount k) → Tape Bool) : Prop :=
  ∀ a, spreadParked (residentDenseLeft k) a → spreadParked (residentDenseRight k) a →
    packed ((residentDenseNumber k).symm a)=loaded ((residentDenseNumber k).symm a)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Use the existing whole packer on the actually loaded resident view.
    Stops at the original arithmetic entry; no arithmetic row is taken. -/
theorem mountedResidentDensePackAfterLoadAt_withFrame (k : Nat) (hk : 0<k) (Hk : 1<k)
    (xs ys : List (List Bool)) (width pad seed div rw marks ow : List Bool)
    (loaded : FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk)) ⊕ PrepackedDrainPhase)
      (residentDenseTapeCount k+2))
    (On : loaded=residentDenseLoadReadyAt k hk
      (denseFieldPayload xs.flatten ys.flatten seed div rw marks ow width pad))
    (ShapeX : ∀ bits ∈ xs, bits.length=width.length)
    (ShapeY : ∀ bits ∈ ys, bits.length=width.length) (Pos : 0<width.length) :
    let C := residentDenseSource k hk Hk
    ∃ (i : Nat) (packed : Fin (residentDenseTapeCount k) → Tape Bool),
      i≤residentDensePackingBudget width.length pad.length xs.length ys.length+1 ∧
      C.run i loaded=residentDenseComputeEntryAt k hk loaded packed ∧
      (∀ j < i, C.step (C.run j loaded)≠none) ∧
      (∀ v, packed ((residentDenseNumber k).symm (.inl (.inl 15,v)))=
        prepackedWordTape [] (radixPadded pad.length xs) v) ∧
      (∀ v, packed ((residentDenseNumber k).symm (.inl (.inl 16,v)))=
        prepackedWordTape [] (radixPadded pad.length ys) v) ∧
      ResidentDensePackedFrameAt k (fun j => loaded.2 j.succ.succ) packed := by
  intro C
  let bank : Fin (residentDenseTapeCount k) → Tape Bool := fun j => loaded.2 j.succ.succ
  let pay := denseFieldPayload xs.flatten ys.flatten seed div rw marks ow width pad
  have Bank : bank=denseFieldBankAt k pay := by
    funext j
    exact congrFun (congrArg Prod.snd On) j.succ.succ
  have Input : DenseLivePairInput k bank xs ys width pad := by
    rw [Bank]
    exact denseFieldLivePairInputAt k xs ys width pad seed div rw marks ow
  let enter : ResidentControl k hk := .inl (.front .enter,residentLayoutAt k)
  obtain ⟨i,packed,Cost,Pack,X,Y,_,_,Keep⟩ := mountedLiveDenseInvokeAt k
    (residentDenseMachineAt k hk Hk) enter bank xs ys width pad Input ShapeX ShapeY Pos
  let A := residentDenseCore k hk Hk
  let boot : FixedBitMultitape.Config (DenseInvokePhase (ResidentControl k hk)) (residentDenseTapeCount k) :=
    (.pack (.left .choose),bank)
  have Arrived : A.run i boot=(.compute enter,packed) := Pack
  have ReadyLive : A.step (.compute enter,packed)≠none := by
    intro N
    change some _=none at N
    cases N
  have Live (j : Nat) (J : j < i) : A.step (A.run j boot)≠none := by
    intro N
    have H := denseSourceFreezeFrom A boot j i J.le N
    rw [Arrived] at H
    exact ReadyLive (H.symm ▸ N)
  let L := residentDenseLoader k hk Hk
  let src := prepackedLift (m:=9) (loaded.2 1) boot
  let shell (s : FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk)) ⊕ PrepackedDrainPhase)
      (residentDenseTapeCount k+2)) : FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk)) ⊕ PrepackedDrainPhase)
      (residentDenseTapeCount k+2) :=
    prepackedOutputLift (s.2 0) (prepackedLift (m:=9) (s.2 1)
      (.pack (.left .choose),fun j => s.2 j.succ.succ))
  have Ref : residentDenseLoadReadyAt k hk pay=shell (residentDenseLoadReadyAt k hk pay) := rfl
  have Init : loaded=prepackedOutputLift (loaded.2 0) src :=
    On.trans (Ref.trans (congrArg shell On.symm))
  have Lift (j : Nat) :
      L.run j src=prepackedLift (m:=9) (loaded.2 1) (A.run j boot) :=
    prepackedMultitape_liftRun A (.pack (.left .choose))
      (fun p v => residentDenseLoadPort k (p,v)) (loaded.2 1) boot j
  have LoaderLive (j : Nat) (J : j < i) : L.step (L.run j src)≠none := by
    have Step : L.step (prepackedLift (m:=9) (loaded.2 1) (A.run j boot))=
        (A.step (A.run j boot)).map (prepackedLift (m:=9) (loaded.2 1)) :=
      prepackedMultitape_liftStep A (.pack (.left .choose))
        (fun p v => residentDenseLoadPort k (p,v)) (loaded.2 1) (A.run j boot)
    rw [Lift j,Step]
    cases E : A.step (A.run j boot) with
    | none => exact (Live j J E).elim
    | some u => exact Option.some_ne_none _
  have At (j : Nat) (J : j ≤ i) :
      C.run j loaded=prepackedOutputLift (loaded.2 0) (prepackedLift (m:=9) (loaded.2 1) (A.run j boot)) := by
    calc
      C.run j loaded = C.run j (prepackedOutputLift (loaded.2 0) src) :=
        congrArg (C.run j) Init
      _ = prepackedOutputLift (loaded.2 0) (L.run j src) :=
        prepackedOutput_runOld L (residentDenseDrain k) (loaded.2 0) src j (fun l H => LoaderLive l (H.trans_le J))
      _ = _ := congrArg (prepackedOutputLift (loaded.2 0)) (Lift j)
  refine ⟨i,packed,Cost,?_,?_,X,Y,Keep⟩
  · exact (At i le_rfl).trans
      (congrArg (fun s => prepackedOutputLift (loaded.2 0) (prepackedLift (m:=9) (loaded.2 1) s)) Arrived)
  · intro j J
    rw [At j J.le]
    change (prepackedOutputMultitape L (residentDenseDrain k)).step
      (prepackedOutputLift (loaded.2 0) (prepackedLift (m:=9) (loaded.2 1) (A.run j boot)))≠none
    rw [prepackedOutput_liftStep]
    exact Option.some_ne_none _
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
/-- Original packing interface, forgetting the parked-lane readbacks. -/
theorem mountedResidentDensePackAfterLoadAt (k : Nat) (hk : 0<k) (Hk : 1<k)
    (xs ys : List (List Bool)) (width pad seed div rw marks ow : List Bool)
    (loaded : FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk)) ⊕ PrepackedDrainPhase)
      (residentDenseTapeCount k+2))
    (On : loaded=residentDenseLoadReadyAt k hk
      (denseFieldPayload xs.flatten ys.flatten seed div rw marks ow width pad))
    (ShapeX : ∀ bits ∈ xs, bits.length=width.length)
    (ShapeY : ∀ bits ∈ ys, bits.length=width.length) (Pos : 0<width.length) :
    let C := residentDenseSource k hk Hk
    ∃ (i : Nat) (packed : Fin (residentDenseTapeCount k) → Tape Bool),
      i≤residentDensePackingBudget width.length pad.length xs.length ys.length+1 ∧
      C.run i loaded=residentDenseComputeEntryAt k hk loaded packed ∧
      (∀ j < i, C.step (C.run j loaded)≠none) ∧
      (∀ v, packed ((residentDenseNumber k).symm (.inl (.inl 15,v)))=
        prepackedWordTape [] (radixPadded pad.length xs) v) ∧
      ∀ v, packed ((residentDenseNumber k).symm (.inl (.inl 16,v)))=
        prepackedWordTape [] (radixPadded pad.length ys) v := by
  obtain ⟨i,packed,Cost,Run,Live,X,Y,_⟩ :=
    mountedResidentDensePackAfterLoadAt_withFrame k hk Hk xs ys width pad seed div rw marks ow
      loaded On ShapeX ShapeY Pos
  exact ⟨i,packed,Cost,Run,Live,X,Y⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The same paid source also retains its original input tape and the
actual startup loader duration on that very first-halt witness. -/
theorem mountedResidentDenseSourceAt_withInputView (k : Nat) (payload : Fin 9 → List Bool) (bits : List Bool) (budget : Nat)
    (hk : 0<k) (Hk : 1<k) (s : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
    (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair)
    (Run : ChargedSegment ((residentDenseTickAt k) hk Hk)
      (.pack (.left .choose),(denseFieldBankAt k) payload) (.compute s.1,s.2) [] budget)
    (Proj : residentTapeView (residentDenseInclusion k) s=residentConfig (.reciprocal old))
    (Pair : ∀ v, s.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v))
    (View : WordBitView word ⟨[],bits⟩)
    (Output : toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=some (fun v => toomStandardBitTape (word v))) :
    ∃ (d t : Nat) (out : FixedBitMultitape.Config _ (residentDenseTapeCount k+2)),
      t≤d ∧ d≤3*denseFieldSize payload+36+budget+(4*bits.length+6) ∧
      ((residentDenseSource k) hk Hk).runToHalt d
        (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire (List.ofFn payload))))=some (t,out) ∧
      out.2 0=Tape.mk₁ (prepackedField bits) ∧ out.1=.inr .done ∧
      (∀ v, out.2 (residentDenseOutputAddress k v)=prepackedWordTape [] bits v) ∧
      out.2 1=Tape.mk₂ (bootWire (List.ofFn payload)).reverse [] ∧
      3*denseFieldSize payload+36≤t := by
  obtain ⟨ticks,Cap,Run⟩ := Run
  let src := bootWire (List.ofFn payload)
  let z := prepackedLift (m:=9) (Tape.mk₂ src.reverse []) (DenseInvokePhase.compute s.1,s.2)
  have Paid := denseInvokeMultitape_run (residentDenseNumber k) (residentDenseLeft k) (residentDenseRight k)
    ((residentDenseMachineAt k) hk Hk) (.inl (.front .enter,residentLayoutAt k)) (.pack (.left .choose),((denseFieldBankAt k) payload)) ticks
  change ((residentDenseCore k) hk Hk).run ticks (.pack (.left .choose),((denseFieldBankAt k) payload))=
    (execute ((residentDenseTickAt k) hk Hk) ticks (.pack (.left .choose),((denseFieldBankAt k) payload))).1 at Paid
  rw [Run] at Paid
  have Ready : ((residentDenseLoader k) hk Hk).run (3*denseFieldSize payload+36+ticks) (prepackedInitial 0 src)=z := by
    rw [FixedBitMultitape.run_add,(denseFieldLoadRunAt k) hk Hk payload]
    change (prepackedMultitape ((residentDenseCore k) hk Hk) (.pack (.left .choose)) (fun i v => (residentDenseLoadPort k) (i,v))).run ticks
      (prepackedLift (Tape.mk₂ src.reverse []) (.pack (.left .choose),((denseFieldBankAt k) payload)))=_
    rw [prepackedMultitape_liftRun]
    exact congrArg (prepackedLift (m:=9) (Tape.mk₂ src.reverse [])) Paid
  have Halt : ((residentDenseCore k) hk Hk).step (.compute s.1,s.2)=none :=
    (residentDenseCoreReady k) hk Hk s old Proj (by rw [Output]; rfl)
  have Stop : ((residentDenseLoader k) hk Hk).step z=none := by
    change (prepackedMultitape ((residentDenseCore k) hk Hk) (.pack (.left .choose)) (fun i v => (residentDenseLoadPort k) (i,v))).step
      (prepackedLift (Tape.mk₂ src.reverse []) (.compute s.1,s.2))=none
    simp only [prepackedMultitape_liftStep,Halt,Option.map_none]
  have Word (v : Bool) : z.2 ((residentDenseDrain k) v)=prepackedWordTape [] bits v := by
    rw [prepackedWordTape_eq]
    exact (Pair v).trans (toomStandardWordTape_eq View v)
  obtain ⟨d,D,t,T,All⟩ := mountedReciprocalSourceOutput ((residentDenseLoader k) hk Hk)
    src (residentDenseDrain k) (residentDenseDrain_injective k) (3*denseFieldSize payload+36+ticks) z bits Ready Stop Word
  let loadTicks := 3*denseFieldSize payload+36
  let L := (residentDenseLoader k) hk Hk
  let initial : FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk))) (residentDenseTapeCount k+1) :=
    prepackedInitial 0 src
  let loaded : FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk))) (residentDenseTapeCount k+1) :=
    prepackedLift (Tape.mk₂ src.reverse [])
    (DenseInvokePhase.pack (.left .choose),(denseFieldBankAt k) payload)
  have Load : L.run loadTicks initial=loaded := denseFieldLoadRunAt k hk Hk payload
  have LoaderLive (j : Nat) (J : j<loadTicks) : L.step (L.run j initial)≠none := by
    intro N
    have H := denseSourceFreezeFrom L initial j loadTicks J.le N
    have K := denseSourceFreezeFrom L initial j (loadTicks+ticks) (by omega) N
    have E : z=loaded := Ready.symm.trans (K.trans (H.symm.trans Load))
    have Contra := congrArg Prod.fst E
    cases Contra
  let C := (residentDenseSource k) hk Hk
  let init := prepackedOutputLift (Tape.mk₁ []) initial
  let terminal : FixedBitMultitape.Config
      ((PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk))) ⊕ PrepackedDrainPhase)
      (residentDenseTapeCount k+2) :=
    prepackedDrainBoard .done (Tape.mk₁ (prepackedField bits)) z.2
  have RunEnd : C.runToHalt d init=some (t,terminal) := All
  obtain ⟨AtEnd,Idle,_⟩ := C.runToHalt_spec _ _ _ _ RunEnd
  have AtLoad : C.run loadTicks init=prepackedOutputLift (Tape.mk₁ []) loaded := by
    change (prepackedOutputMultitape L (residentDenseDrain k)).run loadTicks
      (prepackedOutputLift (Tape.mk₁ []) initial)=_
    rw [prepackedOutput_runOld L (residentDenseDrain k) _ initial loadTicks LoaderLive,Load]
  have PaidLoad : loadTicks≤t := by
    by_contra Bad
    have HaltAt : C.step (C.run t init)=none := by rw [AtEnd]; exact Idle
    have E := denseSourceFreezeFrom C init t loadTicks (by omega) HaltAt
    have BadTag := congrArg Prod.fst (AtLoad.symm.trans (E.trans AtEnd))
    cases BadTag
  refine ⟨d,t,_,T,D.trans (Nat.add_le_add_right (Nat.add_le_add_left Cap _) _),All,rfl,rfl,?_,rfl,PaidLoad⟩
  intro v
  exact Word v

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Use the same physical nine-field loader and output drain, without
a caller-specific source serializer or a second computation. The
escaped field and its original restored resident pair are both returned. -/
theorem mountedResidentDenseSourceAt_withView (k : Nat) (payload : Fin 9 → List Bool) (bits : List Bool) (budget : Nat)
    (hk : 0<k) (Hk : 1<k) (s : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
    (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair)
    (Run : ChargedSegment ((residentDenseTickAt k) hk Hk)
      (.pack (.left .choose),(denseFieldBankAt k) payload) (.compute s.1,s.2) [] budget)
    (Proj : residentTapeView (residentDenseInclusion k) s=residentConfig (.reciprocal old))
    (Pair : ∀ v, s.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v))
    (View : WordBitView word ⟨[],bits⟩)
    (Output : toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=some (fun v => toomStandardBitTape (word v))) :
    ∃ (d t : Nat) (out : FixedBitMultitape.Config _ (residentDenseTapeCount k+2)),
      t≤d ∧ d≤3*denseFieldSize payload+36+budget+(4*bits.length+6) ∧
      ((residentDenseSource k) hk Hk).runToHalt d
        (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire (List.ofFn payload))))=some (t,out) ∧
      out.2 0=Tape.mk₁ (prepackedField bits) ∧ out.1=.inr .done ∧
      ∀ v, out.2 (residentDenseOutputAddress k v)=prepackedWordTape [] bits v := by
  obtain ⟨d,t,out,T,D,RunEnd,Esc,Tag,Words,_,_⟩ :=
    mountedResidentDenseSourceAt_withInputView k payload bits budget hk Hk s old word
      Run Proj Pair View Output
  exact ⟨d,t,out,T,D,RunEnd,Esc,Tag,Words⟩

/-- Ordinary escaped output projection of the same paid source and drain. -/
theorem mountedResidentDenseSourceAt (k : Nat) (payload : Fin 9 → List Bool) (bits : List Bool) (budget : Nat)
    (hk : 0<k) (Hk : 1<k) (s : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
    (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair)
    (Run : ChargedSegment ((residentDenseTickAt k) hk Hk)
      (.pack (.left .choose),(denseFieldBankAt k) payload) (.compute s.1,s.2) [] budget)
    (Proj : residentTapeView (residentDenseInclusion k) s=residentConfig (.reciprocal old))
    (Pair : ∀ v, s.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v))
    (View : WordBitView word ⟨[],bits⟩)
    (Output : toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=some (fun v => toomStandardBitTape (word v))) :
    ∃ (d t : Nat) (out : FixedBitMultitape.Config _ (residentDenseTapeCount k+2)),
      t≤d ∧ d≤3*denseFieldSize payload+36+budget+(4*bits.length+6) ∧
      ((residentDenseSource k) hk Hk).runToHalt d
        (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire (List.ofFn payload))))=some (t,out) ∧
      out.2 0=Tape.mk₁ (prepackedField bits) := by
  obtain ⟨d,t,z,T,D,R,W,_,_⟩ :=
    mountedResidentDenseSourceAt_withView k payload bits budget hk Hk s old word Run Proj Pair View Output
  exact ⟨d,t,z,T,D,R,W⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Use the same physical nine-field loader and output drain, without
a caller-specific source serializer or a second computation. -/
theorem mountedResidentDenseSource (payload : Fin 9 → List Bool) (bits : List Bool) (budget : Nat)
    (hk : 0<2) (Hk : 1<2) (s : FixedBitMultitape.Config (ResidentControl 2 hk) 668)
    (old : ToomFixedBatchState 2 660 hk) (word : BaseBitPair)
    (Run : ChargedSegment (f7DenseResidentTick hk Hk)
      (.pack (.left .choose),denseFieldBank payload) (.compute s.1,s.2) [] budget)
    (Proj : residentTapeView f7DenseInclusion s=residentConfig (.reciprocal old))
    (Pair : ∀ v, s.2 (f7DenseNumber.symm (.inl (.inl 14,v)))=toomStandardBitTape (word v))
    (View : WordBitView word ⟨[],bits⟩)
    (Output : toomFixedBatchOutput f7OldCorrection f7OldNumber old=some (fun v => toomStandardBitTape (word v))) :
    ∃ (d t : Nat) (out : FixedBitMultitape.Config _ 670),
      t≤d ∧ d≤3*denseFieldSize payload+36+budget+(4*bits.length+6) ∧
      (f7DenseSource hk Hk).runToHalt d
        (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire (List.ofFn payload))))=some (t,out) ∧
      out.2 0=Tape.mk₁ (prepackedField bits) :=
  mountedResidentDenseSourceAt 2 payload bits budget hk Hk s old word Run Proj Pair View Output

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Nine literal fields are physically loaded: two dense operands,
the supplied reciprocal seed and divisor, reduction
ruler/count/output ruler, and the two genuine packing rulers. The
whole mounted run then drains its actual 19-bit ordinary output once. -/
theorem actual_f7_dense_ordinary_io :
    let hk : 0<2 := by decide
    let Hk : 1<2 := by decide
    (bootWire f7DenseWireInput).length=95 ∧ (prepackedField f7OldBits).length=19 ∧
    ∃ (d t : Nat) (out : FixedBitMultitape.Config _ 670),
      t≤d ∧ d≤165+(120+f7OldBudget)+42 ∧
      (f7DenseSource hk Hk).runToHalt d
        (prepackedOutputLift (Tape.mk₁ []) (prepackedInitial 0 (bootWire f7DenseWireInput)))=some (t,out) ∧
      out.2 0=Tape.mk₁ (prepackedField f7OldBits) ∧ represented id f7OldBits=193 := by
  intro hk Hk
  obtain ⟨s,old,word,_,Run,_,_,Proj,_,Pair,View,Output,Value⟩ := actual_f7_dense_resident_correction
  obtain ⟨d,t,out,T,D,E,Word⟩ := mountedResidentDenseSource f7DensePayload f7OldBits (120+f7OldBudget)
    hk Hk s old word Run Proj Pair View Output
  have Loader : 3*denseFieldSize f7DensePayload+36=165 := by decide
  have Drain : 4*f7OldBits.length+6=42 := by decide
  rw [Loader,Drain] at D
  exact ⟨by decide,by decide,d,t,out,T,D,E,Word,Value⟩

/-- The existing verified binary compiler is invoked once with the
complete genuine first-halt trace of the nine-field dense driver. -/
theorem actual_f7_dense_raw_binary {w : Nat} (C : BinaryCodec (DrainSymbol 670) w) :
    let hk : 0<2 := by decide
    let Hk : 1<2 := by decide
    ∃ t≤165+(120+f7OldBudget)+42,
      RawReciprocalResult C (m:=8) (n:=668) f7DenseWireInput (f7DenseSource hk Hk) f7OldBits t := by
  intro hk Hk
  obtain ⟨_,_,d,t,out,T,D,E,Word,_⟩ := actual_f7_dense_ordinary_io
  exact ⟨t,T.trans D,mountedRawReciprocal_of_source C f7DenseWireInput (by decide)
    (f7DenseSource hk Hk) d t out f7OldBits E Word⟩


/-- The caller's actual coefficient records, in increasing degree. Width
is specified on the wire by an occupied ruler, not inferred from a value. -/
def residentDenseCoefficients {p : Nat} (m D : Nat) (f : Polynomial (ZMod p)) : List (List Bool) :=
  ((denseCoeffs f (D+1)).map ZMod.val).map (canonicalBits m)

private theorem denseCoefficientCount {p : Nat} (m D : Nat) (f : Polynomial (ZMod p)) :
    (residentDenseCoefficients m D f).length=D+1 := by
  simp [residentDenseCoefficients,denseCoeffs]

private theorem denseCoefficientShape {p : Nat} (m D : Nat) (f : Polynomial (ZMod p))
    (z : List Bool) (Z : z ∈ residentDenseCoefficients m D f) : z.length=m := by
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp Z
  exact canonicalBits_length m a

private theorem denseFlatLength (m : Nat) (as : List Nat) :
    ((as.map (canonicalBits m)).flatten).length=m*as.length := by
  induction as with
  | nil => rfl
  | cons a rest IH =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,canonicalBits_length,IH,List.length_cons,Nat.mul_succ]
    omega

private theorem denseCoefficientLength {p : Nat} (m D : Nat) (f : Polynomial (ZMod p)) :
    (residentDenseCoefficients m D f).flatten.length=m*(D+1) := by
  unfold residentDenseCoefficients
  rw [denseFlatLength,List.length_map,denseCoeffs,List.length_map,List.length_range]

private theorem denseResiduePadding (m a : Nat) (xs : List Nat) (Fit : ∀ x ∈ xs, x<2^m) :
    radixPadded a (xs.map (canonicalBits m))=packFixedBlocks (m+a) xs := by
  let V := (dense_origin FactorizationAlgebra.PackedFieldProduct
    PrimeFieldTapeLedger.ReducedAddTape.rawCanonicalValue)
  have Z (n : Nat) : represented id (List.replicate n false)=0 :=
    (dense_origin CSLibReciprocalResidentF7 PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.residentZeroBits) n
  have One (x : Nat) (H : x<2^m) : canonicalBits m x++List.replicate a false=canonicalBits (m+a) x := by
    apply sameBits
    · simp only [List.length_append,canonicalBits_length,List.length_replicate]
    · rw [(dense_origin FactorizationAlgebra.PackedFieldProduct PrimeFieldTapeLedger.ReducedAddTape.concatValue),
        Z,Nat.mul_zero,Nat.add_zero,V m x H]
      exact (V (m+a) x (H.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  induction xs with
  | nil => rfl
  | cons x xs IH =>
    change (canonicalBits m x++List.replicate a false)++radixPadded a (xs.map (canonicalBits m))=
      canonicalBits (m+a) x++packFixedBlocks (m+a) xs
    rw [One x (Fit x List.mem_cons_self),IH (fun a A => Fit a (List.mem_cons_of_mem _ A))]

private theorem denseCoefficientPadding {p : Nat} [NeZero p] (m a D : Nat) (f : Polynomial (ZMod p))
    (P : p≤2^m) :
    radixPadded a (residentDenseCoefficients m D f)=packedResidueBits (m+a) D f := by
  unfold residentDenseCoefficients packedResidueBits
  apply denseResiduePadding
  intro x X
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp X
  exact (ZMod.val_lt c).trans_le P

/-- All supplied bits, before escape tags and the nine field delimiters. -/
def residentDenseInputSize (m a o D E seedLength divisorLength : Nat) : Nat :=
  m*(D+1)+m*(E+1)+seedLength+divisorLength+(m+a)+(D+E+1)+o+m+a

/-- Measured loader, both source packers, one original multiplication
route, both reciprocal products, and the final one-tape drain. -/
def residentDenseSourceClockAt (k : Nat) (m a o D E seedLength divisorLength : Nat) : Nat :=
  let w := m+a
  let n := D+E+1
  3*residentDenseInputSize m a o D E seedLength divisorLength+36+
    (residentDensePackingBudget m a (D+1) (E+1)+1+
      residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) seedLength divisorLength w n o)+(4*(o*n)+6)

def residentDenseSourceClock := residentDenseSourceClockAt 2

private theorem denseFieldSize_eq (rawX rawY seed div rw marks ow width pad : List Bool) :
    denseFieldSize (denseFieldPayload rawX rawY seed div rw marks ow width pad)=
      rawX.length+rawY.length+seed.length+div.length+rw.length+marks.length+ow.length+width.length+pad.length := by
  change [rawX.length,rawY.length,seed.length,div.length,rw.length,marks.length,ow.length,width.length,pad.length].sum=_
  simp only [List.sum_cons,List.sum_nil]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The polynomial-level result of arithmetic on the authenticated
packed-ready board, independent of how that board was reached. The
given bank is the one the original fixed machine actually advances. -/
theorem mountedLiveDenseProductAtWithSpareLoans {k p : Nat} [NeZero p] (hk : 0<k) (Hk : 1<k)
    (entry : Fin (residentDenseTapeCount k) → Tape Bool)
    (f g : Polynomial (ZMod p)) (w o D E : Nat) (seed div : List Bool)
    (F : f.natDegree≤D) (G : g.natDegree≤E) (Order : E≤D)
    (P : p≤2^w) (Safe : (min D E+1)*(p-1)^2<2^w) (Small : o+1≤w)
    (Prime : 1<p) (Fits : p≤2^o) (First : seed.length≤(2*w)*(D+E+1))
    (Trial : div.length≤(D+E+1)*w) (Divisor : represented id div=p)
    (Seed : ReciprocalCertificate p w (represented id seed))
    (Input :
      let active := residentEntryAt k hk (residentOperandFields
        (packedResidueBits w D f) (packedResidueBits w E g) seed div w (D+E+1) o)
      residentTapeView (residentDenseInclusion k) (active.1,entry)=active) :
    let n := D+E+1
    let x := packedResidueBits w D f
    let y := packedResidueBits w E g
    let active := residentEntryAt k hk (residentOperandFields x y seed div w n o)
    let bits := packFixedBlocks o ((denseCoeffs (f*g) n).map ZMod.val)
    ∃ (ticks : ℕ) (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
         (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair),
      ticks≤residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) seed.length div.length w n o ∧
      (residentDenseMachineAt k hk Hk).run ticks (active.1,entry)=out ∧
      residentTapeView (residentDenseInclusion k) out=residentConfig (.reciprocal old) ∧
      (∀ j, (residentDenseInclusion k).select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],bits⟩ ∧ toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=
        some (fun v => toomStandardBitTape (word v)) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 9,v)))=
        prepackedWordTape [] (List.replicate o false) v) ∧
      (∀ (j : Fin (toomRoleLoanCount k)) (v : Bool),
        out.2 ((residentDenseNumber k).symm (.inl (.inr j,v)))=Tape.mk₁ []) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 6,v)))=
        prepackedWordTape (List.replicate n true) [] v) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 7,v)))=prepackedWordTape [] div v) ∧
      ∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 10,v)))=Tape.mk₁ [] := by
  intro n x y active bits
  let ds := liftedProductDigits D E f g
  have Pos : 0<w := by omega
  obtain ⟨N,Bound,Slots,Raw,Correct⟩ := residentPackedDigits f g w D E F G Pos P Safe
  have DN : ds.length=n := N
  have XL : x.length=w*(D+1) := packedResidueBitsLength w D f
  have YL : y.length=w*(E+1) := packedResidueBitsLength w E g
  have Long : y.length≤x.length := by
    rw [XL,YL]
    exact Nat.mul_le_mul_left w (Nat.succ_le_succ Order)
  have V : residentTapeView (residentDenseInclusion k)
      ((residentEntryAt k hk (residentOperandFields x y seed div w ds.length o)).1,entry)=
      residentEntryAt k hk (residentOperandFields x y seed div w ds.length o) := by
    rw [DN]
    exact Input
  obtain ⟨j,J,out,old,word,R,H,K,On,W,O,Width,Loans,Count,CutPrime,CutBlank⟩ :=
    mountedLiveResidentArithmeticAtWithSpareLoans hk Hk entry x y seed div w o p
      ds (List.replicate w false) V Long Slots Raw Bound (by rw [DN]; exact First)
      (by rw [DN]; exact Trial) Small Prime Fits Divisor Seed
  rw [XL,YL,DN] at J
  rw [DN] at R
  change WordBitView word ⟨[],packFixedBlocks o (ds.map (·%p))⟩ at W
  rw [Correct] at W
  rw [DN] at Count
  exact ⟨j,out,old,word,J,R,H,K,On,W,O,Width,Loans,Count,CutPrime,CutBlank⟩

/-- Legacy first product readback, retaining the original single-loan interface. -/
theorem mountedLiveDenseProductAtWithCutLanes {k p : Nat} [NeZero p] (hk : 0<k) (Hk : 1<k)
    (entry : Fin (residentDenseTapeCount k) → Tape Bool)
    (f g : Polynomial (ZMod p)) (w o D E : Nat) (seed div : List Bool)
    (F : f.natDegree≤D) (G : g.natDegree≤E) (Order : E≤D)
    (P : p≤2^w) (Safe : (min D E+1)*(p-1)^2<2^w) (Small : o+1≤w)
    (Prime : 1<p) (Fits : p≤2^o) (First : seed.length≤(2*w)*(D+E+1))
    (Trial : div.length≤(D+E+1)*w) (Divisor : represented id div=p)
    (Seed : ReciprocalCertificate p w (represented id seed))
    (Input :
      let active := residentEntryAt k hk (residentOperandFields
        (packedResidueBits w D f) (packedResidueBits w E g) seed div w (D+E+1) o)
      residentTapeView (residentDenseInclusion k) (active.1,entry)=active) :
    let n := D+E+1
    let x := packedResidueBits w D f
    let y := packedResidueBits w E g
    let active := residentEntryAt k hk (residentOperandFields x y seed div w n o)
    let bits := packFixedBlocks o ((denseCoeffs (f*g) n).map ZMod.val)
    ∃ (ticks : ℕ) (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
         (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair),
      ticks≤residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) seed.length div.length w n o ∧
      (residentDenseMachineAt k hk Hk).run ticks (active.1,entry)=out ∧
      residentTapeView (residentDenseInclusion k) out=residentConfig (.reciprocal old) ∧
      (∀ j, (residentDenseInclusion k).select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],bits⟩ ∧ toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=
        some (fun v => toomStandardBitTape (word v)) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 9,v)))=
        prepackedWordTape [] (List.replicate o false) v) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v)))=Tape.mk₁ []) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 6,v)))=
        prepackedWordTape (List.replicate n true) [] v) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 7,v)))=prepackedWordTape [] div v) ∧
      ∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 10,v)))=Tape.mk₁ [] := by
  intro n x y active bits
  obtain ⟨j,out,old,word,J,R,H,K,On,W,O,Width,Loans,Count,CutPrime,CutBlank⟩ :=
    mountedLiveDenseProductAtWithSpareLoans hk Hk entry f g w o D E seed div F G Order P Safe Small
      Prime Fits First Trial Divisor Seed Input
  exact ⟨j,out,old,word,J,R,H,K,On,W,O,Width,Loans (residentDrainLoanIndex k),Count,CutPrime,CutBlank⟩

theorem mountedLiveDenseProductAtWithDrain {k p : Nat} [NeZero p] (hk : 0<k) (Hk : 1<k)
    (entry : Fin (residentDenseTapeCount k) → Tape Bool)
    (f g : Polynomial (ZMod p)) (w o D E : Nat) (seed div : List Bool)
    (F : f.natDegree≤D) (G : g.natDegree≤E) (Order : E≤D)
    (P : p≤2^w) (Safe : (min D E+1)*(p-1)^2<2^w) (Small : o+1≤w)
    (Prime : 1<p) (Fits : p≤2^o) (First : seed.length≤(2*w)*(D+E+1))
    (Trial : div.length≤(D+E+1)*w) (Divisor : represented id div=p)
    (Seed : ReciprocalCertificate p w (represented id seed))
    (Input :
      let active := residentEntryAt k hk (residentOperandFields
        (packedResidueBits w D f) (packedResidueBits w E g) seed div w (D+E+1) o)
      residentTapeView (residentDenseInclusion k) (active.1,entry)=active) :
    let n := D+E+1
    let x := packedResidueBits w D f
    let y := packedResidueBits w E g
    let active := residentEntryAt k hk (residentOperandFields x y seed div w n o)
    let bits := packFixedBlocks o ((denseCoeffs (f*g) n).map ZMod.val)
    ∃ (ticks : ℕ) (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
         (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair),
      ticks≤residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) seed.length div.length w n o ∧
      (residentDenseMachineAt k hk Hk).run ticks (active.1,entry)=out ∧
      residentTapeView (residentDenseInclusion k) out=residentConfig (.reciprocal old) ∧
      (∀ j, (residentDenseInclusion k).select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],bits⟩ ∧ toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=
        some (fun v => toomStandardBitTape (word v)) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 9,v)))=
        prepackedWordTape [] (List.replicate o false) v) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inr (residentDrainLoanIndex k),v)))=Tape.mk₁ []) ∧
      ∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 6,v)))=
        prepackedWordTape (List.replicate n true) [] v := by
  intro n x y active bits
  obtain ⟨j,out,old,word,J,R,H,K,On,W,O,Width,Loan,Count,_,_⟩ :=
    mountedLiveDenseProductAtWithCutLanes hk Hk entry f g w o D E seed div F G Order P Safe Small
      Prime Fits First Trial Divisor Seed Input
  exact ⟨j,out,old,word,J,R,H,K,On,W,O,Width,Loan,Count⟩

theorem mountedLiveDenseProductAt {k p : Nat} [NeZero p] (hk : 0<k) (Hk : 1<k)
    (entry : Fin (residentDenseTapeCount k) → Tape Bool)
    (f g : Polynomial (ZMod p)) (w o D E : Nat) (seed div : List Bool)
    (F : f.natDegree≤D) (G : g.natDegree≤E) (Order : E≤D)
    (P : p≤2^w) (Safe : (min D E+1)*(p-1)^2<2^w) (Small : o+1≤w)
    (Prime : 1<p) (Fits : p≤2^o) (First : seed.length≤(2*w)*(D+E+1))
    (Trial : div.length≤(D+E+1)*w) (Divisor : represented id div=p)
    (Seed : ReciprocalCertificate p w (represented id seed))
    (Input :
      let active := residentEntryAt k hk (residentOperandFields
        (packedResidueBits w D f) (packedResidueBits w E g) seed div w (D+E+1) o)
      residentTapeView (residentDenseInclusion k) (active.1,entry)=active) :
    let n := D+E+1
    let x := packedResidueBits w D f
    let y := packedResidueBits w E g
    let active := residentEntryAt k hk (residentOperandFields x y seed div w n o)
    let bits := packFixedBlocks o ((denseCoeffs (f*g) n).map ZMod.val)
    ∃ (ticks : ℕ) (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
         (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair),
      ticks≤residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) seed.length div.length w n o ∧
      (residentDenseMachineAt k hk Hk).run ticks (active.1,entry)=out ∧
      residentTapeView (residentDenseInclusion k) out=residentConfig (.reciprocal old) ∧
      (∀ j, (residentDenseInclusion k).select j=none → out.2 j=entry j) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],bits⟩ ∧ toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=
        some (fun v => toomStandardBitTape (word v)) := by
  intro n x y active bits
  obtain ⟨j,out,old,word,J,R,H,K,On,W,O,_,_,_⟩ :=
    mountedLiveDenseProductAtWithDrain hk Hk entry f g w o D E seed div F G Order P Safe Small
      Prime Fits First Trial Divisor Seed Input
  exact ⟨j,out,old,word,J,R,H,K,On,W,O⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Finish the original square from the actual packed C0 inlet. Only
    multiplication/reduction and the native output drain are charged. -/
theorem mountedResidentDenseSquareAfterPackAt {k p : Nat} [NeZero p] (hk : 0<k) (Hk : 1<k)
    (m a e : Nat) (R : Polynomial (ZMod p))
    (Prime : 1<p) (Fits : p≤2^m) (Pad : 0<a) (Degree : R.natDegree≤e)
    (Safe : (e+1)*(p-1)^2<2^(m+a))
    (packed : Fin (residentDenseTapeCount k) → Tape Bool) :
    let w := m+a
    let n := e+e+1
    let xs := residentDenseCoefficients m e R
    let seed := canonicalBits w (2^w/p)
    let div := canonicalBits (m+1) p
    let payload := denseFieldPayload xs.flatten xs.flatten seed div (List.replicate w false)
      (List.replicate n true) (List.replicate m false) (List.replicate m false) (List.replicate a false)
    let loaded := residentDenseLoadReadyAt k hk payload
    let C := residentDenseSource k hk Hk
    let start := residentDenseComputeEntryAt k hk loaded packed
    let bits := packFixedBlocks m ((denseCoeffs (R*R) n).map ZMod.val)
    ResidentDensePackedFrameAt k (fun j => loaded.2 j.succ.succ) packed →
    (∀ v, packed ((residentDenseNumber k).symm (.inl (.inl 15,v)))=
      prepackedWordTape [] (radixPadded a xs) v) →
    (∀ v, packed ((residentDenseNumber k).symm (.inl (.inl 16,v)))=
      prepackedWordTape [] (radixPadded a xs) v) →
    ∃ (j : Nat) (finish : FixedBitMultitape.Config _ (residentDenseTapeCount k+2)),
      j≤residentOperandBudgetAt k (w*(e+1)) (w*(e+1)) w (m+1) w n m+(4*bits.length+6) ∧
      C.run j start=finish ∧ (∀ i < j, C.step (C.run i start)≠none) ∧
      finish.1=.inr .done ∧ finish.2 0=Tape.mk₁ (prepackedField bits) ∧
      finish.2 1=Tape.mk₂ (bootWire (List.ofFn payload)).reverse [] ∧
      ∀ v, finish.2 (residentDenseOutputAddress k v)=prepackedWordTape [] bits v := by
  intro w n xs seed div payload loaded C start bits Keep X Y
  let x := packedResidueBits w e R
  let z := wordBitMount ⟨[],x⟩
  let enter : ResidentControl k hk := .inl (.front .enter,residentLayoutAt k)
  have PX : radixPadded a xs=x := denseCoefficientPadding m a e R Fits
  have K : ∀ b, spreadParked (residentDenseLeft k) b → spreadParked (residentDenseRight k) b →
      packed ((residentDenseNumber k).symm b)=denseFieldBankAt k payload ((residentDenseNumber k).symm b) :=
    Keep
  have X' (v : Bool) : packed ((residentDenseNumber k).symm (.inl (.inl 15,v)))=
      toomStandardBitTape (z v) := by
    rw [X v,PX,prepackedWordTape_eq]
  have Y' (v : Bool) : packed ((residentDenseNumber k).symm (.inl (.inl 16,v)))=
      toomStandardBitTape (z v) := by
    rw [Y v,PX,prepackedWordTape_eq]
  have In := mountedDenseReadyViewAt k hk xs.flatten xs.flatten seed div
    (List.replicate m false) (List.replicate a false) x x w n m packed z z X' Y'
    (wordBitMount_view ⟨[],x⟩) (wordBitMount_view ⟨[],x⟩) K
  have Small : m+1≤w := by dsimp only [w]; omega
  have Power : p≤2^w := Fits.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [w]; omega))
  have N : 1≤n := by dsimp only [n]; omega
  have SeedBound : seed.length≤(2*w)*n := by
    rw [show seed.length=w from canonicalBits_length _ _]
    exact (by omega : w≤2*w).trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*w) N)
  have DivBound : div.length≤n*w := by
    rw [show div.length=m+1 from canonicalBits_length _ _]
    exact Small.trans (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right w N)
  have DivP : represented id div=p := by
    have Fit' : p<2^(m+1) := by rw [pow_succ]; have H := Nat.two_pow_pos m; omega
    exact (dense_origin FactorizationAlgebra.PackedFieldProduct
      PrimeFieldTapeLedger.ReducedAddTape.rawCanonicalValue) (m+1) p Fit'
  obtain ⟨ticks,arith,old,word,Cost,Run,Proj,_,Pair,View,Seen⟩ :=
    mountedLiveDenseProductAt hk Hk packed R R w m e e seed div Degree Degree le_rfl Power
      (by simpa only [Nat.min_self] using Safe) Small Prime Fits SeedBound DivBound DivP
      (canonicalReciprocalCertificate Prime w).2 In
  let M := residentDenseMachineAt k hk Hk
  let A := residentDenseCore k hk Hk
  let L := residentDenseLoader k hk Hk
  let inlet := prepackedLift (m:=9) (loaded.2 1) (DenseInvokePhase.compute enter,packed)
  let reached := prepackedLift (m:=9) (loaded.2 1) (DenseInvokePhase.compute arith.1,arith.2)
  change M.run ticks (enter,packed)=arith at Run
  have Core : A.run ticks (.compute enter,packed)=(.compute arith.1,arith.2) := by
    change (denseInvokeMultitape (residentDenseNumber k) (residentDenseLeft k)
      (residentDenseRight k) M enter).run ticks (.compute enter,packed)=_
    rw [denseInvokeMultitape_run]
    have H := mountedDenseInvokeRun (residentDenseNumber k) (residentDenseLeft k)
      (residentDenseRight k) M enter (enter,packed) ticks
    rw [Run] at H
    exact congrArg Prod.fst H
  have LR : L.run ticks inlet=reached :=
    (prepackedMultitape_liftRun A (.pack (.left .choose))
      (fun i v => residentDenseLoadPort k (i,v)) (loaded.2 1) (.compute enter,packed) ticks).trans
      (congrArg (prepackedLift (m:=9) (loaded.2 1)) Core)
  have AStop : A.step (.compute arith.1,arith.2)=none :=
    residentDenseCoreReady k hk Hk arith old Proj (by rw [Seen]; rfl)
  have LStop : L.step reached=none := by
    change (prepackedMultitape A (.pack (.left .choose)) (fun i v => residentDenseLoadPort k (i,v))).step
      (prepackedLift (loaded.2 1) (.compute arith.1,arith.2))=none
    simp only [prepackedMultitape_liftStep,AStop,Option.map_none]
  obtain ⟨i,I,Find⟩ := L.runToHalt_of_run inlet ticks (LR.symm ▸ LStop)
  rw [LR] at Find
  obtain ⟨At,Halt,Live⟩ := L.runToHalt_spec inlet ticks i reached Find
  have Word (v : Bool) : reached.2 (residentDenseDrain k v)=prepackedWordTape [] bits v := by
    rw [prepackedWordTape_eq]
    exact (Pair v).trans (toomStandardWordTape_eq View v)
  let finish : FixedBitMultitape.Config
      (PrepackedControl 9 (DenseInvokePhase (ResidentControl k hk)) ⊕ PrepackedDrainPhase)
      (residentDenseTapeCount k+2) :=
    prepackedDrainBoard .done (Tape.mk₁ (prepackedField bits)) reached.2
  have Done : C.run (i+(4*bits.length+6)) start=finish := by
    change (prepackedOutputMultitape L (residentDenseDrain k)).run (i+(4*bits.length+6))
      (prepackedOutputLift (Tape.mk₁ []) inlet)=finish
    rw [FixedBitMultitape.run_add,prepackedOutput_runOld L (residentDenseDrain k) _ inlet i Live,At]
    exact prepackedOutput_serialize L (residentDenseDrain k) (residentDenseDrain_injective k) reached bits Halt Word
  have Stop : C.step finish=none := prepackedOutput_done L (residentDenseDrain k) _ _
  obtain ⟨j,J,End⟩ := C.runToHalt_of_run start (i+(4*bits.length+6)) (Done.symm ▸ Stop)
  rw [Done] at End
  obtain ⟨RunEnd,_,LiveEnd⟩ := C.runToHalt_spec start (i+(4*bits.length+6)) j finish End
  rw [show seed.length=w from canonicalBits_length _ _,show div.length=m+1 from canonicalBits_length _ _] at Cost
  exact ⟨j,finish,J.trans (Nat.add_le_add_right (I.trans Cost) _),RunEnd,LiveEnd,rfl,rfl,rfl,Word⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- The arithmetic receipt for lawful dense coefficient inputs, before
any choice of serial loader. Both seeded source drivers use this
same actual mounted multiplication and residue proof. -/
theorem mountedDenseProductArithmeticAt {k p : Nat} [NeZero p]
    (hk : 0<k) (Hk : 1<k)
    (f g : Polynomial (ZMod p)) (m a o D E : Nat)
    (seed div : List Bool) (Pos : 0<m) (ModWidth : p≤2^m) (F : f.natDegree≤D) (G : g.natDegree≤E)
    (Order : E≤D) (Safe : (min D E+1)*(p-1)^2<2^(m+a)) (Small : o+1≤m+a)
    (Prime : 1<p) (Fits : p≤2^o) (First : seed.length≤(2*(m+a))*(D+E+1))
    (Trial : div.length≤(D+E+1)*(m+a))
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p (m+a) (represented id seed)) :
    let w := m+a
    let n := D+E+1
    let xs := residentDenseCoefficients m D f
    let ys := residentDenseCoefficients m E g
    let payload := denseFieldPayload xs.flatten ys.flatten seed div (List.replicate w false)
      (List.replicate n true) (List.replicate o false) (List.replicate m false) (List.replicate a false)
    let bits := packFixedBlocks o ((denseCoeffs (f*g) n).map ZMod.val)
    let budget := residentDensePackingBudget m a (D+1) (E+1)+1+
      residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) seed.length div.length w n o
    ∃ (out : FixedBitMultitape.Config (ResidentControl k hk) (residentDenseTapeCount k))
        (old : ToomFixedBatchState k (residentPackedTapeCount k) hk) (word : BaseBitPair),
      ChargedSegment ((residentDenseTickAt k) hk Hk)
        (.pack (.left .choose),denseFieldBankAt k payload) (.compute out.1,out.2) [] budget ∧
      residentTapeView (residentDenseInclusion k) out=residentConfig (.reciprocal old) ∧
      (∀ v, out.2 ((residentDenseNumber k).symm (.inl (.inl 14,v)))=toomStandardBitTape (word v)) ∧
      WordBitView word ⟨[],bits⟩ ∧ toomFixedBatchOutput (residentCorrectionAt k) (residentPackedNumber k) old=
        some (fun v => toomStandardBitTape (word v)) := by
  intro w n xs ys payload bits budget
  let x := packedResidueBits w D f
  let y := packedResidueBits w E g
  let ds := liftedProductDigits D E f g
  have P : p≤2^w := ModWidth.trans (Nat.pow_le_pow_right (by decide) (by unfold w; omega))
  obtain ⟨N,Bound,Slots,Raw,Correct⟩ := residentPackedDigits f g w D E F G (by unfold w; omega) P Safe
  have DN : ds.length=n := N
  have CX : xs.length=D+1 := denseCoefficientCount m D f
  have CY : ys.length=E+1 := denseCoefficientCount m E g
  have XL : x.length=w*(D+1) := packedResidueBitsLength w D f
  have YL : y.length=w*(E+1) := packedResidueBitsLength w E g
  have Right : y.length≤x.length := by
    rw [XL,YL]
    exact Nat.mul_le_mul_left w (Nat.succ_le_succ Order)
  have EQX : radixPadded (List.replicate a false).length xs=x := by
    rw [List.length_replicate]
    exact denseCoefficientPadding m a D f ModWidth
  have EQY : radixPadded (List.replicate a false).length ys=y := by
    rw [List.length_replicate]
    exact denseCoefficientPadding m a E g ModWidth
  obtain ⟨out,old,word,_,Run,_,_,View,_,Pair,OW,Observe⟩ :=
    mountedResidentDenseArithmeticAt hk Hk xs ys x y seed div (List.replicate m false) (List.replicate a false)
      w o p ds (List.replicate w false)
      (fun z Z => by rw [List.length_replicate]; exact denseCoefficientShape m D f z Z)
      (fun z Z => by rw [List.length_replicate]; exact denseCoefficientShape m E g z Z)
      (by rw [List.length_replicate]; exact Pos) EQX EQY Right Slots Raw Bound
      (by rw [DN]; exact First) (by rw [DN]; exact Trial) Small Prime Fits Divisor Seed
  rw [DN] at Run
  have RV : WordBitView word ⟨[],bits⟩ := by
    change WordBitView word ⟨[],packFixedBlocks o (ds.map (·%p))⟩ at OW
    rw [Correct] at OW
    exact OW
  have Paid : ChargedSegment ((residentDenseTickAt k) hk Hk)
      (.pack (.left .choose),(denseFieldBankAt k) payload) (.compute out.1,out.2) [] budget := by
    simpa only [budget,List.length_replicate,CX,CY,XL,YL] using Run
  exact ⟨out,old,word,Paid,View,Pair,RV,Observe⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- For each fixed chosen arity, one head program on all lawful variable-length
dense inputs, with the longer operand first. Nine literal input fields
consume their paid physical loader; both binary output and first halt
come from compiling this single complete execution. The caller supplies
valid seed/divisor words and the stated occupied rulers, not any packed
operand, product, intermediate run or output. -/
theorem mountedRawDensePackedProductAt {k p b : Nat} [NeZero p]
    (hk : 0<k) (Hk : 1<k)
    (C : BinaryCodec (DrainSymbol (residentDenseTapeCount k+2)) b) (f g : Polynomial (ZMod p)) (m a o D E : Nat)
    (seed div : List Bool) (Pos : 0<m) (ModWidth : p≤2^m) (F : f.natDegree≤D) (G : g.natDegree≤E)
    (Order : E≤D) (Safe : (min D E+1)*(p-1)^2<2^(m+a)) (Small : o+1≤m+a)
    (Prime : 1<p) (Fits : p≤2^o) (First : seed.length≤(2*(m+a))*(D+E+1))
    (Trial : div.length≤(D+E+1)*(m+a))
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p (m+a) (represented id seed)) :
    let w := m+a
    let n := D+E+1
    let xs := residentDenseCoefficients m D f
    let ys := residentDenseCoefficients m E g
    let payload := denseFieldPayload xs.flatten ys.flatten seed div (List.replicate w false)
      (List.replicate n true) (List.replicate o false) (List.replicate m false) (List.replicate a false)
    let bits := packFixedBlocks o ((denseCoeffs (f*g) n).map ZMod.val)
    (bootWire (List.ofFn payload)).length=2*residentDenseInputSize m a o D E seed.length div.length+9 ∧
    (prepackedField bits).length=2*(o*n)+1 ∧
    ∃ t≤residentDenseSourceClockAt k m a o D E seed.length div.length,
      RawReciprocalResult C (m:=8) (n:=residentDenseTapeCount k) (List.ofFn payload) ((residentDenseSource k) hk Hk) bits t := by
  intro w n xs ys payload bits
  obtain ⟨out,old,word,Paid,View,Pair,RV,Observe⟩ :=
    mountedDenseProductArithmeticAt hk Hk f g m a o D E seed div Pos ModWidth F G Order Safe
      Small Prime Fits First Trial Divisor Seed
  have FieldSize : denseFieldSize payload=residentDenseInputSize m a o D E seed.length div.length := by
    change denseFieldSize (denseFieldPayload xs.flatten ys.flatten seed div (List.replicate w false)
      (List.replicate n true) (List.replicate o false) (List.replicate m false) (List.replicate a false))=_
    rw [denseFieldSize_eq,denseCoefficientLength,denseCoefficientLength]
    simp only [List.length_replicate,residentDenseInputSize,w,n]
  have OutLength : bits.length=o*n := by
    simp [bits,packFixedBlocksLength,denseCoeffs]
  let budget := residentDensePackingBudget m a (D+1) (E+1)+1+
    residentOperandBudgetAt k (w*(D+1)) (w*(E+1)) seed.length div.length w n o
  obtain ⟨d,t,last,T,Cap,Source,Word⟩ :=
    mountedResidentDenseSourceAt k payload bits budget hk Hk out old word Paid View Pair RV Observe
  have FinalCap : d≤residentDenseSourceClockAt k m a o D E seed.length div.length := by
    simpa only [FieldSize,OutLength,budget,residentDenseSourceClockAt,w,n] using Cap
  refine ⟨(denseFieldWireLength payload).trans (by rw [FieldSize]),?_,t,T.trans FinalCap,?_⟩
  · rw [(dense_origin CSLibReciprocalCost PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter.fieldLength),OutLength]
  · exact mountedRawReciprocal_of_source C (List.ofFn payload) (by simp)
      ((residentDenseSource k) hk Hk) d t last bits Source Word



set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- One fixed arity-two head program on all lawful variable-length
dense inputs, with the longer operand first. Nine literal input fields
consume their paid physical loader; both binary output and first halt
come from compiling this single complete execution. The caller supplies
valid seed/divisor words and the stated occupied rulers, not any packed
operand, product, intermediate run or output. -/
theorem mountedRawDensePackedProduct {p b : Nat} [NeZero p]
    (C : BinaryCodec (DrainSymbol 670) b) (f g : Polynomial (ZMod p)) (m a o D E : Nat)
    (seed div : List Bool) (Pos : 0<m) (ModWidth : p≤2^m) (F : f.natDegree≤D) (G : g.natDegree≤E)
    (Order : E≤D) (Safe : (min D E+1)*(p-1)^2<2^(m+a)) (Small : o+1≤m+a)
    (Prime : 1<p) (Fits : p≤2^o) (First : seed.length≤(2*(m+a))*(D+E+1))
    (Trial : div.length≤(D+E+1)*(m+a))
    (Divisor : represented id div=p) (Seed : ReciprocalCertificate p (m+a) (represented id seed)) :
    let hk : 0<2 := by decide
    let Hk : 1<2 := by decide
    let w := m+a
    let n := D+E+1
    let xs := residentDenseCoefficients m D f
    let ys := residentDenseCoefficients m E g
    let payload := denseFieldPayload xs.flatten ys.flatten seed div (List.replicate w false)
      (List.replicate n true) (List.replicate o false) (List.replicate m false) (List.replicate a false)
    let bits := packFixedBlocks o ((denseCoeffs (f*g) n).map ZMod.val)
    (bootWire (List.ofFn payload)).length=2*residentDenseInputSize m a o D E seed.length div.length+9 ∧
    (prepackedField bits).length=2*(o*n)+1 ∧
    ∃ t≤residentDenseSourceClock m a o D E seed.length div.length,
      RawReciprocalResult C (m:=8) (n:=668) (List.ofFn payload) (f7DenseSource hk Hk) bits t := by
  intro hk Hk
  exact mountedRawDensePackedProductAt hk Hk C f g m a o D E seed div Pos ModWidth F G Order Safe
    Small Prime Fits First Trial Divisor Seed

/-- Uniform in the dense operand lengths: three actual roots at fixed arity k,
plus the bounded packing, reciprocal and serial transport stages. -/
def residentDenseSourceCoefficientAt (k : Nat) : Nat :=
  3*(toomFullAmbientChildBodyBaseCap k + toomFullAmbientChildLevelCharge k)+
    12*toomRecursiveCutoff k+100

def residentDenseSourceCoefficient := residentDenseSourceCoefficientAt 2

private theorem residentDensePoints_ge {k : Nat} (K : 2≤k) : k≤toomPointCount k := by
  unfold toomPointCount
  omega

private theorem residentDenseRootBucket {k X Y h : Nat} (K : 2≤k) (Order : Y≤X) (Width : X<k^h) :
    toomFullAmbientRootPhysicalBudget k X Y≤
      (toomFullAmbientChildBodyBaseCap k+toomFullAmbientChildLevelCharge k)*(toomPointCount k)^h+
        (4*toomRecursiveCutoff k+8) := by
  have Body := toomFullAmbientChildBodyBudget_bucket K h X (by omega)
  have Root := toomFullAmbientRootPhysicalBudget_le_body K Order
  have Cap := min_le_right X (toomRecursiveCutoff k)
  omega

private theorem residentDenseInputSize_le {m a o D E s d : Nat}
    (Width : 1≤m+a) (Small : o≤m+a)
    (Seed : s≤(2*(m+a))*(D+E+1)) (Divisor : d≤(D+E+1)*(m+a)) :
    residentDenseInputSize m a o D E s d≤9*((D+E+1)*(m+a)) := by
  let w := m+a
  let n := D+E+1
  let N := n*w
  have WN : w≤N := by
    simpa only [one_mul] using Nat.mul_le_mul_right w (show 1≤n by dsimp only [n]; omega)
  have NN : n≤N := by
    simpa only [mul_one] using Nat.mul_le_mul_left n Width
  have SN : s≤2*N := by
    simpa only [N,w,n,mul_assoc,Nat.mul_comm w n] using Seed
  have DN : d≤N := Divisor
  have MN : m*(D+1)+m*(E+1)≤2*N := by
    rw [← Nat.mul_add]
    have K₁ : m*(D+1+(E+1))≤w*(n+1) := by
      have K : D+1+(E+1)=n+1 := by dsimp only [n]; omega
      rw [K]
      exact Nat.mul_le_mul_right _ (show m≤m+a by omega)
    have K₂ : w*(n+1)=N+w := by dsimp only [N]; ring
    omega
  have OW : o≤w := Small
  change m*(D+1)+m*(E+1)+s+d+(m+a)+n+o+m+a≤9*N
  change m+a≤N at WN
  change o≤m+a at OW
  omega

set_option maxHeartbeats 1300000 in
/-- The measured source cap is at most a fixed constant times the
fixed-arity recursion bucket for twice the occupied packed width plus one.
All nine supplied fields and the ordinary drain are included. -/
theorem residentDenseSourceClockAt_le_bucket {k m a o D E s d : Nat} (K : 2≤k)
    (Width : 1≤m+a) (Order : E≤D) (Small : o≤m+a)
    (Seed : s≤(2*(m+a))*(D+E+1)) (Divisor : d≤(D+E+1)*(m+a)) :
    let N := (D+E+1)*(m+a)
    let h := Nat.clog k (2*N+1)
    residentDenseSourceClockAt k m a o D E s d ≤ residentDenseSourceCoefficientAt k*(toomPointCount k)^h := by
  intro N h
  let w := m+a
  let n := D+E+1
  have wN : w≤N := by
    change w≤n*w
    simpa only [one_mul] using Nat.mul_le_mul_right w (show 1≤n by dsimp only [n]; omega)
  have nN : n≤N := by
    change n≤n*w
    simpa only [mul_one] using Nat.mul_le_mul_left n Width
  have Lw : w*(D+1)≤N := by
    rw [Nat.mul_comm w]
    exact Nat.mul_le_mul_right w (show D+1≤D+E+1 by omega)
  have Lorder : w*(E+1)≤w*(D+1) := Nat.mul_le_mul_left w (by omega)
  have B : 2*N+1≤k^h := Nat.le_pow_clog (show 1<k by omega) _
  have B₃ : 2*N+1≤(toomPointCount k)^h := B.trans (Nat.pow_le_pow_left (residentDensePoints_ge K) _)
  have S₂ : s≤2*N := by simpa only [N,w,n,mul_assoc,Nat.mul_comm w n] using Seed
  have O : o*n≤N := by
    rw [Nat.mul_comm o]
    exact Nat.mul_le_mul_left n Small
  have Input : residentDenseInputSize m a o D E s d≤9*N :=
    residentDenseInputSize_le Width Small Seed Divisor
  have Pack : residentDensePackingBudget m a (D+1) (E+1)≤20*N+7 := by
    have L : (3*w+7)*(n+1)≤(10*w)*(n+1) :=
      Nat.mul_le_mul_right _ (by change 1≤w at Width; omega)
    have R : (10*w)*(n+1)=10*N+10*w := by simp only [N,Nat.mul_add,Nat.mul_one]; ring
    have A : (3*w+7)*(D+1)+(3*w+7)*(E+1)=(3*w+7)*(n+1) := by dsimp only [n]; ring
    simp only [residentDensePackingBudget,densePackClock]
    change (3*w+7)*(D+1)+3+1+((3*w+7)*(E+1)+3)≤20*N+7
    omega
  have Spread : n*(7*w+8)+8≤15*N+8 := by
    rw [Nat.mul_add]
    have K : n*(7*w)=7*N := by dsimp only [N]; ring
    rw [K,Nat.mul_comm n 8]
    omega
  have R₀ := residentDenseRootBucket (h:=h) K Lorder (lt_of_le_of_lt Lw (by omega : N<k^h))
  have R₁ := residentDenseRootBucket (h:=h) K S₂ (by omega : 2*N<k^h)
  have R₂ := residentDenseRootBucket (h:=h) K (show d≤N from Divisor) (by omega : N<k^h)
  have Corr := reciprocalBatchToomCorrectionBudget_le k (2*N) s n w d 0 (o*n) Width O
  let C := (toomFullAmbientChildBodyBaseCap k+toomFullAmbientChildLevelCharge k)
  let c := toomRecursiveCutoff k
  let p := (toomPointCount k)^h
  have D₀ : 1≤p := Nat.one_le_pow _ _ (lt_of_lt_of_le (by omega : 0<k) (residentDensePoints_ge K))
  have Extra : (12*c)*1≤(12*c)*p := Nat.mul_le_mul_left _ D₀
  have R : (2*w)*n=2*N := by dsimp only [N]; ring
  change 3*residentDenseInputSize m a o D E s d+36+
    (residentDensePackingBudget m a (D+1) (E+1)+1+
      (toomFullAmbientRootPhysicalBudget k (w*(D+1)) (w*(E+1))+1+
        ((n*(7*w+8)+8)+1)+reciprocalBatchToomCorrectionBudget k ((2*w)*n) s n w d 0 (o*n)))+
    (4*(o*n)+6) ≤ (3*C+12*c+100)*p
  have Total : (3*C+12*c+100)*p=3*(C*p)+(12*c)*p+100*p := by ring
  rw [R,Total]
  change reciprocalBatchToomCorrectionBudget k (2*N) s n w d 0 (o*n)≤
    toomFullAmbientRootPhysicalBudget k (2*N) s+toomFullAmbientRootPhysicalBudget k N d+(60*N+16) at Corr
  change toomFullAmbientRootPhysicalBudget k (w*(D+1)) (w*(E+1))≤C*p+(4*c+8) at R₀
  change toomFullAmbientRootPhysicalBudget k (2*N) s≤C*p+(4*c+8) at R₁
  change toomFullAmbientRootPhysicalBudget k N d≤C*p+(4*c+8) at R₂
  rw [Nat.mul_one] at Extra
  omega

/-- The measured source cap is at most a fixed constant times the
arity-two recursion bucket for twice the occupied packed width plus one.
All nine supplied fields and the ordinary drain are included. -/
theorem residentDenseSourceClock_le_bucket {m a o D E s d : Nat}
    (Width : 1≤m+a) (Order : E≤D) (Small : o≤m+a)
    (Seed : s≤(2*(m+a))*(D+E+1)) (Divisor : d≤(D+E+1)*(m+a)) :
    let N := (D+E+1)*(m+a)
    let h := Nat.clog 2 (2*N+1)
    residentDenseSourceClock m a o D E s d ≤ residentDenseSourceCoefficient*3^h := by
  simpa only [residentDenseSourceClock,residentDenseSourceCoefficient,show toomPointCount 2=3 by decide] using
    residentDenseSourceClockAt_le_bucket (le_rfl : 2≤2) Width Order Small Seed Divisor

/-- Fixed physical implementation constants: `W` is the binary
block width of the proved compiler, not a length-dependent radix. -/
def residentDenseTwoTapeCoefficientAt (k W : Nat) : Nat :=
  let c := residentDenseSourceCoefficientAt k
  let d := Nat.clog 2 (c+2)
  let j := Nat.clog 2 (toomPointCount k)
  18*(W+1)+5*W*(562+2*((80*(residentDenseTapeCount k+2)+2)*(c+2)*(d+j)))+(2*W+8)+W+15

def residentDenseTwoTapeCoefficient := residentDenseTwoTapeCoefficientAt 2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Total two-tape tariff on the same returned first-halt witness of
`mountedRawDensePackedProductAt`: one fixed-k bucket times one log factor, where
`h = Nat.clog k (2*(D+E+1)*(m+a)+1)`. No stage or field
is replaced by an uncharged numerical evaluation. -/
theorem residentDenseRawClockAt_le_bucket {k m a o D E s d W t : Nat} (K : 2≤k)
    (Width : 1≤m+a) (Order : E≤D) (Small : o≤m+a)
    (Seed : s≤(2*(m+a))*(D+E+1)) (Divisor : d≤(D+E+1)*(m+a))
    (Source : t≤residentDenseSourceClockAt k m a o D E s d) :
    let N := (D+E+1)*(m+a)
    let h := Nat.clog k (2*N+1)
    rawReciprocalClock (residentDenseTapeCount k+2) W (2*residentDenseInputSize m a o D E s d+9) (2*(o*(D+E+1))+1) t
      ≤ residentDenseTwoTapeCoefficientAt k W*(toomPointCount k)^h*(h+1) := by
  intro N h
  let n := D+E+1
  let c := residentDenseSourceCoefficientAt k
  let e := Nat.clog 2 (c+2)
  let j := Nat.clog 2 (toomPointCount k)
  let G := (toomPointCount k)^h
  let P := G*(h+1)
  have B : 2*N+1≤k^h := Nat.le_pow_clog (show 1<k by omega) _
  have B₃ : 2*N+1≤G := B.trans (Nat.pow_le_pow_left (residentDensePoints_ge K) _)
  have G₀ : 1≤G := Nat.one_le_pow _ _ (lt_of_lt_of_le (by omega : 0<k) (residentDensePoints_ge K))
  have GP : G≤P := by
    simpa only [mul_one] using Nat.mul_le_mul_left G (show 1≤h+1 by omega)
  have P₀ : 1≤P := G₀.trans GP
  have O : o*n≤N := by
    rw [Nat.mul_comm o]
    exact Nat.mul_le_mul_left n Small
  have Input : residentDenseInputSize m a o D E s d≤9*N :=
    residentDenseInputSize_le Width Small Seed Divisor
  have L : 2*residentDenseInputSize m a o D E s d+9≤9*P := by omega
  have R : 2*(o*n)+1≤P := by omega
  have T : t≤c*G := Source.trans (residentDenseSourceClockAt_le_bucket K Width Order Small Seed Divisor)
  have T₂ : t+2≤(c+2)*G := by rw [Nat.add_mul]; omega
  have Pow : G≤2^(j*h) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
  have Ex : t+2≤2^(e+j*h) := by
    rw [pow_add]
    exact T₂.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) _) Pow)
  have Log : Nat.log 2 (t+2)+1≤(e+j)*(h+1) := by
    have H := Nat.log_monotone (b:=2) Ex
    rw [Nat.log_pow (by decide)] at H
    have J : 1≤j := Nat.clog_pos (by decide) (by have := residentDensePoints_ge K; omega)
    have Expand : (e+j)*(h+1)=e*h+j*h+e+j := by ring
    rw [Expand]
    omega
  let u := 80*(residentDenseTapeCount k+2)+2
  have HS : u*(t+2)*(Nat.log 2 (t+2)+1)≤(u*(c+2)*(e+j))*P :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left u T₂) Log).trans (by dsimp only [P]; ring_nf; exact le_rfl)
  let A := 2*residentDenseInputSize m a o D E s d+9
  let r := 2*(o*n)+1
  have M : 61*A+2*(u*(t+2)*(Nat.log 2 (t+2)+1))+r+12≤
      (562+2*(u*(c+2)*(e+j)))*P := by
    calc
      _≤61*(9*P)+2*((u*(c+2)*(e+j))*P)+P+12*P := by
        gcongr
        simpa only [mul_one] using Nat.mul_le_mul_left 12 P₀
      _=_ := by ring
  unfold rawReciprocalClock residentDenseTwoTapeCoefficientAt
  change 2*A*(W+1)+3+5*W*(61*A+2*(u*(t+2)*(Nat.log 2 (t+2)+1))+r+12)+r*(2*W+8)+W+12 ≤
    (18*(W+1)+5*W*(562+2*(u*(c+2)*(e+j)))+(2*W+8)+W+15)*G*(h+1)
  calc
    _ ≤ 2*(9*P)*(W+1)+3*P+5*W*((562+2*(u*(c+2)*(e+j)))*P)+P*(2*W+8)+W*P+12*P := by
      gcongr
      · simpa only [mul_one] using Nat.mul_le_mul_left 3 P₀
      · simpa only [mul_one] using Nat.mul_le_mul_left W P₀
      · simpa only [mul_one] using Nat.mul_le_mul_left 12 P₀
    _ = _ := by dsimp only [P]; ring

/-- Total two-tape tariff on the same returned first-halt witness of
`mountedRawDensePackedProduct`: `O(3^h (h+1))`, where
`h = Nat.clog 2 (2*(D+E+1)*(m+a)+1)`. No stage or field
is replaced by an uncharged numerical evaluation. -/
theorem residentDenseRawClock_le_bucket {m a o D E s d W t : Nat}
    (Width : 1≤m+a) (Order : E≤D) (Small : o≤m+a)
    (Seed : s≤(2*(m+a))*(D+E+1)) (Divisor : d≤(D+E+1)*(m+a))
    (Source : t≤residentDenseSourceClock m a o D E s d) :
    let N := (D+E+1)*(m+a)
    let h := Nat.clog 2 (2*N+1)
    rawReciprocalClock 670 W (2*residentDenseInputSize m a o D E s d+9) (2*(o*(D+E+1))+1) t
      ≤ residentDenseTwoTapeCoefficient W*3^h*(h+1) := by
  simpa only [residentDenseTwoTapeCoefficient,show residentDenseTapeCount 2+2=670 by decide,
    show toomPointCount 2=3 by decide] using
    residentDenseRawClockAt_le_bucket (le_rfl : 2≤2) Width Order Small Seed Divisor Source

private theorem residentDenseChooseArity (δ : ℝ) (D : 0<δ) :
    ∃ k : Nat, 2≤k ∧ toomFullAmbientChildExponent k≤1+δ := by
  obtain ⟨q,Q⟩ := exists_nat_ge (1/δ)
  have Qp : (0:ℝ)<q := (one_div_pos.mpr D).trans_le Q
  have Qn : 1≤q := by exact_mod_cast Qp
  let k := 2^q
  have K : 2≤k := by
    change 2^1≤2^q
    exact Nat.pow_le_pow_right (by decide) Qn
  have Kp : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
  have K₀ : (0:ℝ)<k := by linarith
  have Bp : (0:ℝ)<(toomPointCount k : ℝ) := by
    have H : 0<toomPointCount k := by unfold toomPointCount; omega
    exact_mod_cast H
  have BK : (toomPointCount k : ℝ)≤2*(k : ℝ) := by
    exact_mod_cast (show toomPointCount k≤2*k by unfold toomPointCount; omega)
  have QD : 1≤δ*(q:ℝ) := by
    have H := (div_le_iff₀ D).mp Q
    simpa only [mul_comm] using H
  have L₂ : Real.log 2≤δ*Real.log (k:ℝ) := by
    have Lpos : 0≤Real.log 2 := (Real.log_pos (by norm_num)).le
    have L := mul_le_mul_of_nonneg_right QD Lpos
    rw [one_mul,mul_assoc] at L
    simpa only [k,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using L
  refine ⟨k,K,?_⟩
  unfold toomFullAmbientChildExponent
  rw [div_le_iff₀ (Real.log_pos Kp),add_mul,one_mul]
  calc
    Real.log (toomPointCount k : ℝ)≤Real.log (2*(k:ℝ)) := Real.log_le_log Bp BK
    _=Real.log (k:ℝ)+Real.log 2 := by rw [Real.log_mul (by norm_num) K₀.ne',add_comm]
    _≤_ := add_le_add_right L₂ _

private theorem residentDenseBucketPower {k B : Nat} (K : 2≤k) (B0 : 1≤B) {δ : ℝ}
    (D : 0<δ) (Exponent : toomFullAmbientChildExponent k≤1+δ) :
    let h := Nat.clog k B
    ((toomPointCount k : ℝ)^h)*((h:ℝ)+1) ≤
      (toomPointCount k : ℝ)*(2+1/(δ*Real.log k))*(B:ℝ)^(1+2*δ) := by
  intro h
  let b := toomPointCount k
  let a := toomFullAmbientChildExponent k
  have Kn : 1<k := by omega
  have K1 : (1:ℝ)<k := by exact_mod_cast Kn
  have K0 : (0:ℝ)<k := by linarith
  have Lk := Real.log_pos K1
  have B1 : (1:ℝ)≤B := by exact_mod_cast B0
  have Bp : (0:ℝ)<B := by linarith
  have AB : 0≤a := (toomFullAmbientChildExponent_pos K).le
  have Pow : k^h≤k*B := by
    by_cases Small : B≤1
    · have E : h=0 := Nat.clog_of_right_le_one Small k
      rw [E,pow_zero]
      exact Nat.mul_pos (by omega) (by omega)
    · have BS : 1<B := by omega
      have HP : 1≤h := Nat.clog_pos Kn BS
      have P := (Nat.pow_pred_clog_lt_self k BS).le
      change k^(h-1)≤B at P
      calc
        k^h=k^(h-1+1) := by rw [Nat.sub_add_cancel HP]
        _=k^(h-1)*k := pow_succ _ _
        _≤B*k := Nat.mul_le_mul_right k P
        _=k*B := Nat.mul_comm _ _
  have PReal : (k : ℝ)^h≤(k : ℝ)*(B:ℝ) := by exact_mod_cast Pow
  have Arity : (k : ℝ)^a=(b : ℝ) :=
    (dense_origin FactorizationAlgebra.MountedToomAmbientRootEntry
      PrimeFieldTapeLedger.ReducedAddTape.toomFullAmbientChildArityRpow) K
  have PExp : ((k : ℝ)^h)^a=(b : ℝ)^h := by
    rw [← Real.rpow_natCast (k:ℝ) h,← Real.rpow_mul K0.le,
      mul_comm (h:ℝ),Real.rpow_mul K0.le,Arity,Real.rpow_natCast]
  have GP : (b:ℝ)^h≤(b:ℝ)*(B:ℝ)^(1+δ) := by
    have L := Real.rpow_le_rpow (by positivity : 0≤(k:ℝ)^h) PReal AB
    rw [PExp,Real.mul_rpow K0.le Bp.le,Arity] at L
    exact L.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le B1 Exponent) (by positivity))
  have HL : (h:ℝ)+1≤2+Real.log (B:ℝ)/Real.log (k:ℝ) := by
    have H := Real.log_le_log (by positivity : 0<(k:ℝ)^h) PReal
    rw [Real.log_pow,Real.log_mul K0.ne' Bp.ne'] at H
    have HH : (h:ℝ)-1≤Real.log (B:ℝ)/Real.log (k:ℝ) := by
      rw [le_div_iff₀ Lk,sub_mul,one_mul]
      linarith
    linarith
  have LD : Real.log (B:ℝ)≤(B:ℝ)^δ/δ := by
    have H := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos Bp δ)
    rw [Real.log_rpow Bp] at H
    rw [le_div_iff₀ D]
    linarith
  have BD : (1:ℝ)≤(B:ℝ)^δ := Real.one_le_rpow B1 D.le
  have HFull : (h:ℝ)+1≤(2+1/(δ*Real.log k))*(B:ℝ)^δ := by
    calc
      _≤2+Real.log (B:ℝ)/Real.log k := HL
      _≤2+((B:ℝ)^δ/δ)/Real.log k :=
        add_le_add_right ((div_le_div_iff_of_pos_right Lk).2 LD) _
      _≤2*(B:ℝ)^δ+(B:ℝ)^δ/(δ*Real.log k) := by
        rw [div_div]
        have H2 : (2:ℝ)≤2*(B:ℝ)^δ := by linarith
        exact add_le_add H2 (le_refl _)
      _=_ := by ring
  change (b:ℝ)^h*((h:ℝ)+1)≤(b:ℝ)*(2+1/(δ*Real.log k))*(B:ℝ)^(1+2*δ)
  calc
    _≤((b:ℝ)*(B:ℝ)^(1+δ))*((2+1/(δ*Real.log k))*(B:ℝ)^δ) :=
      mul_le_mul GP HFull (by positivity) (by positivity)
    _=(b:ℝ)*(2+1/(δ*Real.log k))*((B:ℝ)^(1+δ)*(B:ℝ)^δ) := by ring
    _=_ := by rw [← Real.rpow_add Bp]; congr 2; ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1300000 in
/-- Each positive exponent slack admits one fixed arity, before the
input and all of its widths are chosen. This bounds precisely the
two-binary-tape cap of the verified dense product, including the
compiler's logarithm, under the same supplied-field ceilings. -/
theorem residentDenseRawClock_uniform_epsilon (ε : ℝ) (Eps : 0<ε) :
    ∃ k : Nat, 2≤k ∧ ∃ cap : Nat → ℝ,
      ∀ {m a o D E s d W t : Nat},
      1≤m+a → E≤D → o≤m+a →
      s≤(2*(m+a))*(D+E+1) → d≤(D+E+1)*(m+a) →
      t≤residentDenseSourceClockAt k m a o D E s d →
      let N := (D+E+1)*(m+a)
      (rawReciprocalClock (residentDenseTapeCount k+2) W
        (2*residentDenseInputSize m a o D E s d+9) (2*(o*(D+E+1))+1) t : ℝ)
        ≤ cap W*(2*N+1 : Nat)^(1+ε) := by
  let δ := ε/2
  have D0 : 0<δ := by dsimp only [δ]; positivity
  obtain ⟨k,K,G⟩ := residentDenseChooseArity δ D0
  let c := fun W => (residentDenseTwoTapeCoefficientAt k W : ℝ)*
    ((toomPointCount k : ℝ)*(2+1/(δ*Real.log k)))
  refine ⟨k,K,c,?_⟩
  intro m a o D E s d W t Width Order Small Seed Divisor Source N
  let B := 2*N+1
  let h := Nat.clog k B
  have B0 : 1≤B := by dsimp only [B]; omega
  have Lift := residentDenseBucketPower K B0 D0 G
  have NatBound := residentDenseRawClockAt_le_bucket (W:=W) K Width Order Small Seed Divisor Source
  let clock := rawReciprocalClock (residentDenseTapeCount k+2) W
    (2*residentDenseInputSize m a o D E s d+9) (2*(o*(D+E+1))+1) t
  change clock≤residentDenseTwoTapeCoefficientAt k W*(toomPointCount k)^h*(h+1) at NatBound
  have Clock : (clock:ℝ)≤(residentDenseTwoTapeCoefficientAt k W : ℝ)*
      (toomPointCount k : ℝ)^h*((h:ℝ)+1) := by exact_mod_cast NatBound
  change (clock:ℝ)≤c W*(B:ℝ)^(1+ε)
  have S : 1+ε=1+2*δ := by dsimp only [δ]; ring
  rw [S]
  calc
    _≤_ := Clock
    _=(residentDenseTwoTapeCoefficientAt k W:ℝ)*((toomPointCount k : ℝ)^h*((h:ℝ)+1)) := by ring
    _≤(residentDenseTwoTapeCoefficientAt k W:ℝ)*
        ((toomPointCount k : ℝ)*(2+1/(δ*Real.log k))*(B:ℝ)^(1+2*δ)) :=
      mul_le_mul_of_nonneg_left Lift (by positivity)
    _=_ := by dsimp only [c]; ring

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
