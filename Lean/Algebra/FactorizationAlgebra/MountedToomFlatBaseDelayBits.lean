import FactorizationAlgebra.MountedToomFlatBaseFirstRowBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Literal retained pairs, including the tagged stack and unary depth.
The predicate identifies the selected base roles not modified in this pass. -/
structure FlatBaseLaneKeep (s t : FlatBaseBitBank) (keep : Fin 6 → Prop) : Prop where
  layout : t.layout=s.layout
  stack : t.stack=s.stack
  depth : t.depth=s.depth
  cells : ∀ i, keep i → flatBaseCell t i=flatBaseCell s i
  other : ∀ x, (∀ i, x ≠ flatBaseRole s.layout i) → t.bank x=s.bank x

theorem FlatBaseLaneKeep.refl (s : FlatBaseBitBank) (p : Fin 6 → Prop) :
    FlatBaseLaneKeep s s p := ⟨rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem FlatBaseLaneKeep.trans {s t u : FlatBaseBitBank} {p : Fin 6 → Prop}
    (A : FlatBaseLaneKeep s t p) (B : FlatBaseLaneKeep t u p) :
    FlatBaseLaneKeep s u p :=
  ⟨B.layout.trans A.layout,B.stack.trans A.stack,B.depth.trans A.depth,
    fun j H => (B.cells j H).trans (A.cells j H),
    fun x H => (B.other x (by rw [A.layout]; exact H)).trans (A.other x H)⟩

theorem FlatBaseLaneKeep.mono {s t : FlatBaseBitBank} {p q : Fin 6 → Prop}
    (A : FlatBaseLaneKeep s t p) (H : ∀ j, q j → p j) :
    FlatBaseLaneKeep s t q := ⟨A.layout,A.stack,A.depth,fun j J => A.cells j (H j J),A.other⟩

theorem FlatBaseLaneKeep.install (s : FlatBaseBitBank) (u : Fin 6 → Option BaseBitPair) (p : Fin 6 → Prop)
    (H : ∀ i, p i → u i=none) : FlatBaseLaneKeep s (flatBaseInstall s u) p := by
  refine ⟨rfl,rfl,rfl,?_,flatBaseInstallOther s u⟩
  intro i I
  rw [flatBaseInstallCell,H i I]
  rfl

private def unaryDelayWrite (s : FlatBaseBitBank) (p : BaseBitPair) : FlatBaseBitBank :=
  flatBaseInstall s (fun i => if i=5 then some p else none)

private theorem unaryDelayCell (s : FlatBaseBitBank) (p : BaseBitPair) :
    flatBaseCell (unaryDelayWrite s p) 5=p := by
  rw [unaryDelayWrite,flatBaseInstallCell]
  rfl

private theorem unaryDelayKeep (s : FlatBaseBitBank) (p : BaseBitPair) :
    FlatBaseLaneKeep s (unaryDelayWrite s p) (fun j => j ≠ 5) :=
  FlatBaseLaneKeep.install s _ _ (fun _ H => ite_eq_right H)

private theorem unaryDelaySeek (s : FlatBaseBitBank) (past rest : List Bool)
    (V : WordBitView (flatBaseCell s 5) ⟨past,rest⟩) :
    ∃ t, execute flatBaseDelayTick (rest.length+1) ⟨.seek,s⟩=(⟨.back,t⟩,[]) ∧
      WordBitView (flatBaseCell t 5) ⟨true::(rest.reverse++past),[]⟩ ∧
      FlatBaseLaneKeep s t (fun j => j ≠ 5) := by
  induction rest generalizing s past with
  | nil =>
    let t := unaryDelayWrite s (wordBitMove (flatBaseCell s 5) (wordBitCode true) .right)
    have H : (flatBaseCell s 5 false).current=false := V.current false
    have E : flatBaseDelayTick ⟨.seek,s⟩=(⟨.back,t⟩,[]) := by
      simp only [flatBaseDelayTick,H,Bool.false_eq_true,ite_false]
      rfl
    refine ⟨t,by simp only [execute.eq_2,execute.eq_1,List.length_nil,Nat.zero_add,E,List.nil_append],?_,unaryDelayKeep _ _⟩
    change WordBitView (flatBaseCell (unaryDelayWrite s _) 5) ⟨true::past,[]⟩
    rw [unaryDelayCell]
    exact wordBitView_writeRight _ _ _ V
  | cons b bs ih =>
    let u := unaryDelayWrite s (wordBitKeep (flatBaseCell s 5) .right)
    have H : (flatBaseCell s 5 false).current=true := V.current false
    have E : flatBaseDelayTick ⟨.seek,s⟩=(⟨.seek,u⟩,[]) := by
      simp only [flatBaseDelayTick,H,ite_true]
      rfl
    have U : WordBitView (flatBaseCell u 5) ⟨b::past,bs⟩ := by
      rw [show flatBaseCell u 5=wordBitKeep (flatBaseCell s 5) .right from unaryDelayCell _ _]
      exact wordBitView_gather _ _ _ _ V
    obtain ⟨t,T,P,K⟩ := ih u (b::past) U
    refine ⟨t,?_,?_,(unaryDelayKeep s _).trans K⟩
    · rw [List.length_cons,execute.eq_2,E]
      change ((execute flatBaseDelayTick (bs.length+1) ⟨.seek,u⟩).1,
        []++(execute flatBaseDelayTick (bs.length+1) ⟨.seek,u⟩).2) = _
      rw [T]
      rfl
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using P

private theorem unaryDelayBack (s : FlatBaseBitBank) (past rest : List Bool)
    (V : WordBitView (flatBaseCell s 5) ⟨past,rest⟩) :
    ∃ t, execute flatBaseDelayTick (2*(past.length+1)) ⟨.back,s⟩=(⟨.ready,t⟩,[]) ∧
      WordBitView (flatBaseCell t 5) ⟨[],past.reverse++rest⟩ ∧
      FlatBaseLaneKeep s t (fun j => j ≠ 5) := by
  induction past generalizing s rest with
  | nil =>
    let u := unaryDelayWrite s (wordBitKeep (flatBaseCell s 5) .left)
    let t := unaryDelayWrite u (wordBitKeep (flatBaseCell u 5) .right)
    have A : flatBaseDelayTick ⟨.back,s⟩=(⟨.probe,u⟩,[]) := rfl
    have H : (flatBaseCell u 5 false).current=false := by
      rw [show flatBaseCell u 5=wordBitKeep (flatBaseCell s 5) .left from unaryDelayCell _ _]
      exact congrFun (wordBitView_probeEmpty _ _ V) false
    have B : flatBaseDelayTick ⟨.probe,u⟩=(⟨.ready,t⟩,[]) := by
      simp only [flatBaseDelayTick,H,Bool.false_eq_true,ite_false]
      rfl
    refine ⟨t,by simp only [List.length_nil,Nat.zero_add,Nat.mul_one,execute.eq_2,execute.eq_1,A,B,List.nil_append],
      ?_,(unaryDelayKeep s _).trans (unaryDelayKeep u _)⟩
    change WordBitView (flatBaseCell (unaryDelayWrite u _) 5) ⟨[],rest⟩
    rw [unaryDelayCell,show flatBaseCell u 5=wordBitKeep (flatBaseCell s 5) .left from unaryDelayCell _ _]
    exact wordBitView_restoreEmpty _ _ V
  | cons b bs ih =>
    let u := unaryDelayWrite s (wordBitKeep (flatBaseCell s 5) .left)
    have A : flatBaseDelayTick ⟨.back,s⟩=(⟨.probe,u⟩,[]) := rfl
    have U : WordBitView (flatBaseCell u 5) ⟨bs,b::rest⟩ := by
      rw [show flatBaseCell u 5=wordBitKeep (flatBaseCell s 5) .left from unaryDelayCell _ _]
      exact wordBitView_moveLeft _ _ _ _ V
    have H : (flatBaseCell u 5 false).current=true := U.current false
    have B : flatBaseDelayTick ⟨.probe,u⟩=(⟨.back,u⟩,[]) := by
      simp only [flatBaseDelayTick,H,ite_true]
    obtain ⟨t,T,P,K⟩ := ih u (b::rest) U
    have E : execute flatBaseDelayTick 2 ⟨.back,s⟩=(⟨.back,u⟩,[]) := by
      simp only [execute.eq_2,execute.eq_1,A,B,List.nil_append]
    refine ⟨t,?_,?_,(unaryDelayKeep s _).trans K⟩
    · rw [show 2*((b::bs).length+1)=2+2*(bs.length+1) by simp only [List.length_cons]; omega,execute_add,E]
      simp only [T,List.nil_append]
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using P

/-- The actual shift head scans all occupied old marks, writes one new
true marker at the first blank, and physically rewinds the same pair. -/
theorem mountedToomFlatBaseDelayBits (s : FlatBaseBitBank) (j : Nat)
    (V : WordBitView (flatBaseCell s 5) ⟨[],List.replicate j true⟩) :
    ∃ t, execute flatBaseDelayTick (3*j+5) ⟨.seek,s⟩=(⟨.ready,t⟩,[]) ∧
      WordBitView (flatBaseCell t 5) ⟨[],List.replicate (j+1) true⟩ ∧
      FlatBaseLaneKeep s t (fun i => i ≠ 5) := by
  obtain ⟨u,A,U,K⟩ := unaryDelaySeek s [] (List.replicate j true) V
  simp only [List.length_replicate,List.reverse_replicate,List.append_nil] at A U
  obtain ⟨t,B,T,L⟩ := unaryDelayBack u (true::List.replicate j true) [] U
  simp only [← List.replicate_succ,List.length_replicate,List.reverse_replicate,List.append_nil] at B T
  refine ⟨t,?_,T,K.trans L⟩
  rw [show 3*j+5=(j+1)+2*(j+1+1) by omega,execute_add,A]
  simp only [B,List.nil_append]

end PrimeFieldTapeLedger.ReducedAddTape
