import CSLibReciprocalBinary

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

inductive RawBlockControl (m w : Nat)
  | read (q : BootControl m)
  | write (q : BootControl m) (b : Bool) (j : Fin (w+1))
  | debt
  | rewind (j : Fin (w+1))
  | ready

private def rawTag {m w : Nat} :
    RawBlockControl m w → (BootControl m ⊕ (BootControl m × Bool × Fin (w+1))) ⊕
      (Fin (w+1) ⊕ Bool)
  | .read q => .inl (.inl q)
  | .write q b j => .inl (.inr (q,b,j))
  | .debt => .inr (.inr false)
  | .rewind j => .inr (.inl j)
  | .ready => .inr (.inr true)

instance {m w : Nat} : Finite (RawBlockControl m w) :=
  .of_injective rawTag (by intro a b E; cases a <;> cases b <;> simp_all [rawTag])

private def countedSlot {w : Nat} {Q : Type} (g : Fin (w+1) → Q) (q : Q) (r : Nat) : Q :=
  if H : r<w+1 then g ⟨r,H⟩ else q

private theorem slotZero (w : Nat) : (⟨0,Nat.zero_lt_succ w⟩ : Fin (w+1))=0 := by
  apply Fin.ext
  simp

/-- A raw character is read at the A head, not supplied by an
occupied-track oracle. After reading, that cell is charged as one
temporary true marker. The fixed block is emitted on B in order.
The original finite escape parser decides whether the next raw zero
is data or the actual final field delimiter. -/
def rawBlockRow {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (q : RawBlockControl m w) (h : Fin 2 → Option Unit) : Action 2 Unit (RawBlockControl m w) :=
  match q with
  | .read (.scan r d) =>
    let b := (h 0).isSome
    ⟨0,![(some (some ()),1),(none,0)],none,some (.write (bootNext r d b) b 0)⟩
  | .write q b j =>
    ⟨0,![(none,0),(some (letter (C.encode (drainLetter b) j)),1)],none,
      some (countedSlot (.write q b) (.read q) (j.val+1))⟩
  | .read .fence => ⟨0,![(none,-1),(none,0)],none,some .debt⟩
  | .debt =>
    if (h 0).isSome then ⟨0,![(some none,-1),(none,0)],none,some (.rewind 0)⟩
    else ⟨0,![(none,1),(none,0)],none,some .ready⟩
  | .rewind j =>
    ⟨0,![(none,0),(none,-1)],none,some (countedSlot .rewind .debt (j.val+1))⟩
  | .read _ | .ready => ⟨0,fun _ => (none,0),none,none⟩

def rawBlockMachine {n w : Nat} (m : Nat) (C : BinaryCodec (DrainSymbol n) w) :
    MultiTapeTM 2 Unit (RawBlockControl m w) :=
  MultiTapeTM.ofTr (.read (.scan (Fin.last m) false)) (fun q _ => rawBlockRow C q)

private def packet {m w : Nat} (q : RawBlockControl m w) (A B : ℤ→Option Unit) (x y : ℤ) :
    Cfg 2 Unit (RawBlockControl m w) [] := ⟨some q,0,![A,B],![x,y],[]⟩

/-- Tape A contains the literal ordinary wire (one physical cell
per raw bit); there is no ruler or occupied-bit track at input. -/
def rawSource (v : List Bool) (j : Nat) (z : ℤ) : Option Unit :=
  if 0≤z then if z<j then some () else letter (v.getD z.toNat false) else none

def rawBlockStart {m w : Nat} (v : List Bool) : Cfg 2 Unit (RawBlockControl m w) [] :=
  packet (.read (.scan (Fin.last m) false)) (rawSource v 0) (fun _ => none) 0 0

private def debtTape (j : Nat) (z : ℤ) : Option Unit :=
  if 0≤z ∧ z<j then some () else none

private def written (A : ℤ→Option Unit) (j : Nat) (z : ℤ) : Option Unit :=
  if 0≤z ∧ z<j then A z else none

private theorem advanceRaw (v : List Bool) (j : Nat) :
    Function.update (rawSource v j) (j:ℤ) (some ()) = rawSource v (j+1) := by
  funext z
  by_cases E : z=(j:ℤ)
  · rw [E,Function.update_self]
    simp [rawSource]
  · have H : (z<(j:ℤ))=(z<((j+1:Nat):ℤ)) := propext (by omega)
    rw [Function.update_of_ne E]
    simp only [rawSource,H]

private theorem advanceWritten (B : ℤ→Option Unit) (j : Nat) :
    Function.update (written B j) (j:ℤ) (B j) = written B (j+1) := by
  funext z
  by_cases E : z=(j:ℤ)
  · rw [E,Function.update_self]
    simp [written]
  · have H : (z<(j:ℤ))=(z<((j+1:Nat):ℤ)) := propext (by omega)
    rw [Function.update_of_ne E]
    simp only [written,H]

private def target {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (v : List Bool) :
    ℤ→Option Unit := (blockImage C (bootStart (m:=m) v)).workTapes 0

private theorem targetDigit {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (v : List Bool)
    (z : Nat) (j : Fin (w+1)) :
    target (m:=m) C v ((z*(w+1)+j.val:Nat):ℤ) =
      letter (C.encode (drainLetter (v.getD z false)) j) := by
  rw [Nat.cast_add,Nat.cast_mul]
  change (blockImage C _).workTapes 0 _ = _
  rw [blockImage_bit]
  have A : (bootStart (n:=n) (m:=m) v).workTapes 0 z=drainLetter (v.getD z false) := by
    simp [bootStart,bootBoard,bootInput]
  rw [A]
  cases C.encode (drainLetter (v.getD z false)) j <;> rfl

private theorem linearSegment {Q : Type} (M : MultiTapeTM 2 Unit Q) (c : Nat → Cfg 2 Unit Q [])
    (n : Nat) (H : ∀ j<n, M.step (c j)=c (j+1)) : M.runFrom (c 0) n = c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MultiTapeTM.runFrom_succ,ih (fun j J => H j (by omega))]
    exact H n (by omega)

private theorem readStep {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (v : List Bool)
    (r : Fin (m+1)) (d : Bool) (j : Nat) (B : ℤ→Option Unit) (y : ℤ) :
    (rawBlockMachine m C).step (packet (.read (.scan r d)) (rawSource v j) B j y) =
      packet (.write (bootNext r d (v.getD j false)) (v.getD j false) 0)
        (rawSource v (j+1)) B (j+1:Nat) y := by
  rw [MultiTapeTM.step_of_state rfl,rawBlockMachine,MultiTapeTM.tr_ofTr]
  have E : (rawSource v j j).isSome=v.getD j false := by simp [rawSource,letter_read]
  simp only [rawBlockRow,Cfg.workTapeSymbols,packet,Matrix.cons_val_zero,E]
  apply Cfg.ext
  · rfl
  · rfl
  · funext i
    fin_cases i
    · exact advanceRaw v j
    · rfl
  · funext i
    fin_cases i <;> simp [Action.apply]
  · rfl

private theorem writeRun {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (v : List Bool)
    (q : BootControl m) (j : Nat) (A : ℤ→Option Unit) (x : ℤ) :
    (rawBlockMachine m C).runFrom
        (packet (.write q (v.getD j false) 0) A (written (target (m:=m) C v) (j*(w+1))) x
          ((j*(w+1):Nat):ℤ)) (w+1) =
      packet (.read q) A (written (target (m:=m) C v) ((j+1)*(w+1))) x
        (((j+1)*(w+1):Nat):ℤ) := by
  let c (r : Nat) : Cfg 2 Unit (RawBlockControl m w) [] := packet (countedSlot (.write q (v.getD j false)) (.read q) r)
    A (written (target (m:=m) C v) (j*(w+1)+r)) x ((j*(w+1)+r:Nat):ℤ)
  have E := linearSegment (rawBlockMachine m C) c (w+1) ?_
  · simpa only [c,countedSlot,dite_eq_left (Nat.zero_lt_succ w),slotZero,
      dite_eq_right (Nat.lt_irrefl _),Nat.add_zero,Nat.add_mul,Nat.one_mul] using E
  · intro r H
    have S : (c r).state=some (.write q (v.getD j false) ⟨r,H⟩) := by
      simp only [c,packet,countedSlot,dite_eq_left H]
    rw [MultiTapeTM.step_of_state S,rawBlockMachine,MultiTapeTM.tr_ofTr]
    apply Cfg.ext
    · rfl
    · rfl
    · funext i
      fin_cases i
      · rfl
      · change Function.update (written (target (m:=m) C v) (j*(w+1)+r))
          ((j*(w+1)+r:Nat):ℤ) (letter (C.encode (drainLetter (v.getD j false)) ⟨r,H⟩)) =
          written (target (m:=m) C v) (j*(w+1)+(r+1))
        rw [←targetDigit (m:=m) C v j ⟨r,H⟩]
        exact advanceWritten _ _
    · funext i
      fin_cases i
      · change x+0=x; omega
      · change ((j*(w+1)+r:Nat):ℤ)+1=((j*(w+1)+(r+1):Nat):ℤ)
        omega
    · rfl

private theorem readRun {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (v : List Bool)
    {q f : BootControl m} {bs : List Bool} (P : BootRead q bs f)
    (j : Nat) (E : v.drop j=bs) :
    (rawBlockMachine m C).runFrom
        (packet (.read q) (rawSource v j) (written (target (m:=m) C v) (j*(w+1))) j (j*(w+1):Nat))
        (bs.length*(1+(w+1))) =
      packet (.read f) (rawSource v (j+bs.length))
        (written (target (m:=m) C v) ((j+bs.length)*(w+1))) (j+bs.length:Nat)
        (((j+bs.length)*(w+1):Nat):ℤ) := by
  induction P generalizing j with
  | nil => simp only [List.length_nil,zero_mul,add_zero,MultiTapeTM.runFrom,Function.iterate_zero,id_eq]
  | cons r d b tail f P IH =>
    have B : v.getD j false=b := by
      have Q := congrArg (fun l : List Bool => l[0]?) E
      have U : v[j]?=some b := by
        simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using Q
      simp only [List.getD_eq_getElem?_getD,U,Option.getD_some]
    have R : v.drop (j+1)=tail := by rw [←List.drop_drop,E]; rfl
    simp only [List.length_cons]
    rw [Nat.add_mul,Nat.one_mul,add_comm (tail.length*(1+(w+1))),MultiTapeTM.runFrom_add,
      MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,readStep,writeRun,B,IH (j+1) R]
    rw [show j+1+tail.length=j+(tail.length+1) by omega]

private theorem rawDone (v : List Bool) : rawSource v v.length=debtTape v.length := by
  funext z
  by_cases P : 0≤z
  · by_cases S : z<(v.length:ℤ)
    · simp [rawSource,debtTape,P,S]
    · have H : v.length≤z.toNat := by omega
      simp only [rawSource,debtTape,P,S,true_and,ite_true,ite_false,List.getD_eq_default v false H]
      rfl
  · simp [rawSource,debtTape,P]

private theorem targetSupport {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (v : List Bool) :
    written (target (m:=m) C v) (v.length*(w+1))=target (m:=m) C v := by
  have A (a : ℤ) (A : a<0 ∨ (v.length:ℤ)≤a) : (bootStart (m:=m) (n:=n) v).workTapes 0 a=none := by
    change bootInput (n:=n) none v 0 a=none
    rcases A with A|A
    · simp [bootInput,not_le_of_gt A]
    · have P : 0≤a := by omega
      have L : v.length≤a.toNat := by omega
      simp only [bootInput,Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false,
        Nat.cast_zero,P,ite_true,List.getD_eq_default v false L]
      rfl
  funext z
  by_cases E : 0≤z ∧ z<((v.length*(w+1):Nat):ℤ)
  · rw [written,ite_eq_left E]
  · rw [written,ite_eq_right E]
    symm
    apply blockImage_support C (bootStart (m:=m) v) 0 v.length A z
    rw [Nat.cast_mul] at E
    omega

private theorem closeFence {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (A B : ℤ→Option Unit) (x y : ℤ) :
    (rawBlockMachine m C).step (packet (.read .fence) A B x y) = packet .debt A B (x-1) y := by
  rw [MultiTapeTM.step_of_state rfl,rawBlockMachine,MultiTapeTM.tr_ofTr]
  apply Cfg.ext
  · rfl
  · rfl
  · funext i; fin_cases i <;> rfl
  · funext i; fin_cases i <;> simp [rawBlockRow,Action.apply,packet,sub_eq_add_neg]
  · rfl

private theorem consumeDebt (j : Nat) :
    Function.update (debtTape (j+1)) (j:ℤ) none=debtTape j := by
  funext z
  by_cases E : z=(j:ℤ)
  · rw [E,Function.update_self]
    simp [debtTape]
  · have H : (z<(j:ℤ))=(z<((j+1:Nat):ℤ)) := propext (by omega)
    rw [Function.update_of_ne E]
    simp only [debtTape,H]

private theorem debtStep {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (B : ℤ→Option Unit) (j : Nat) (y : ℤ) :
    (rawBlockMachine m C).step (packet .debt (debtTape (j+1)) B j y) =
      packet (.rewind 0) (debtTape j) B ((j:ℤ)-1) y := by
  rw [MultiTapeTM.step_of_state rfl,rawBlockMachine,MultiTapeTM.tr_ofTr]
  have E : (debtTape (j+1) j).isSome=true := by simp [debtTape]
  simp only [rawBlockRow,Cfg.workTapeSymbols,packet,Matrix.cons_val_zero,E,ite_true]
  apply Cfg.ext
  · rfl
  · rfl
  · funext i
    fin_cases i
    · exact consumeDebt j
    · rfl
  · funext i; fin_cases i <;> simp [Action.apply,sub_eq_add_neg]
  · rfl

private theorem rewindRun {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (A B : ℤ→Option Unit) (x y : ℤ) :
    (rawBlockMachine m C).runFrom (packet (.rewind 0) A B x y) (w+1) =
      packet .debt A B x (y-((w+1:Nat):ℤ)) := by
  let c (r : Nat) : Cfg 2 Unit (RawBlockControl m w) [] := packet (countedSlot .rewind .debt r) A B x (y-r)
  have E := linearSegment (rawBlockMachine m C) c (w+1) ?_
  · simpa only [c,countedSlot,dite_eq_left (Nat.zero_lt_succ w),slotZero,
      dite_eq_right (Nat.lt_irrefl _),Nat.cast_zero,sub_zero] using E
  · intro j H
    have S : (c j).state=some (.rewind ⟨j,H⟩) := by
      simp only [c,packet,countedSlot,dite_eq_left H]
    rw [MultiTapeTM.step_of_state S,rawBlockMachine,MultiTapeTM.tr_ofTr]
    apply Cfg.ext
    · rfl
    · rfl
    · funext i; fin_cases i <;> rfl
    · funext i
      fin_cases i
      · change x+0=x; omega
      · change y-(j:ℤ)+(-1)=y-((j+1:Nat):ℤ)
        omega
    · rfl

private theorem backStop {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (B : ℤ→Option Unit) :
    (rawBlockMachine m C).step (packet .debt (debtTape 0) B (-1) 0) =
      packet .ready (fun _ => none) B 0 0 := by
  rw [MultiTapeTM.step_of_state rfl,rawBlockMachine,MultiTapeTM.tr_ofTr]
  have E : (debtTape 0 (-1)).isSome=false := rfl
  simp only [rawBlockRow,Cfg.workTapeSymbols,packet,Matrix.cons_val_zero,E,Bool.false_eq_true,ite_false]
  apply Cfg.ext
  · rfl
  · rfl
  · funext i z
    fin_cases i
    · change debtTape 0 z=none
      simp [debtTape,show ¬(0≤z ∧ z<0) from by omega]
    · rfl
  · funext i; fin_cases i <;> rfl
  · rfl

private theorem debtRun {m n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (B : ℤ→Option Unit) (j : Nat) :
    (rawBlockMachine m C).runFrom (packet .debt (debtTape j) B ((j:ℤ)-1) (j*(w+1):Nat))
        (j*(1+(w+1))+1) = packet .ready (fun _ => none) B 0 0 := by
  induction j with
  | zero =>
    simpa only [Nat.zero_mul,zero_add,Nat.cast_zero,zero_sub,MultiTapeTM.runFrom_one] using
      backStop (m:=m) C B
  | succ j ih =>
    have K : (j+1)*(1+(w+1))+1=(1+(w+1))+(j*(1+(w+1))+1) := by rw [Nat.add_mul,Nat.one_mul]; omega
    have X : (((j+1:Nat):ℤ)-1)=(j:ℤ) := by omega
    have Y : (((j+1)*(w+1):Nat):ℤ)-((w+1:Nat):ℤ)=((j*(w+1):Nat):ℤ) := by
      rw [Nat.add_mul,Nat.one_mul,Nat.cast_add,add_sub_cancel_right]
    have Step : (rawBlockMachine m C).runFrom
        (packet .debt (debtTape (j+1)) B j (((j+1)*(w+1):Nat):ℤ)) (1+(w+1)) =
        packet .debt (debtTape j) B ((j:ℤ)-1) ((j*(w+1):Nat):ℤ) := by
      rw [MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,debtStep,rewindRun,Y]
    rw [K,X,MultiTapeTM.runFrom_add,Step]
    exact ih

/-- Swap the fixed two physical addresses in the controller, not the
contents or positions of any actual tape. -/
def reverseHeads {Γ Q : Type} (c : Cfg 2 Γ Q []) : Cfg 2 Γ Q [] :=
  ⟨c.state,c.inputPos,fun i => c.workTapes i.rev,fun i => c.workTapePos i.rev,c.output⟩

noncomputable def reverseTwoTape {Γ Q : Type} (M : MultiTapeTM 2 Γ Q) : MultiTapeTM 2 Γ Q :=
  MultiTapeTM.ofTr M.q₀ fun q s h =>
    let a := M.tr q s (fun i => h i.rev)
    ⟨a.inputTape,fun i => a.workTapes i.rev,a.output,a.state⟩

theorem reverseTwoTape_run {Γ Q : Type} (M : MultiTapeTM 2 Γ Q) (c : Cfg 2 Γ Q []) (t : Nat) :
    (reverseTwoTape M).runFrom (reverseHeads c) t=reverseHeads (M.runFrom c t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [MultiTapeTM.runFrom_succ,ih,MultiTapeTM.runFrom_succ]
    let s := M.runFrom c t
    change (reverseTwoTape M).step (reverseHeads s)=reverseHeads (M.step s)
    cases S : s.state with
    | none =>
      rw [MultiTapeTM.step_of_halt S,MultiTapeTM.step_of_halt (by exact S)]
    | some q =>
      have P : (reverseHeads s).state=some q := S
      rw [MultiTapeTM.step_of_state P,MultiTapeTM.step_of_state S]
      have W : (fun i => (reverseHeads s).workTapeSymbols i.rev)=s.workTapeSymbols := by
        funext i
        simp [Cfg.workTapeSymbols,reverseHeads]
      have I : (reverseHeads s).inputSymbol=s.inputSymbol := rfl
      simp only [reverseTwoTape,MultiTapeTM.tr_ofTr,W,I]
      rfl

private theorem blankWritten (B : ℤ→Option Unit) : written B 0=fun _ => none := by
  funext z
  simp [written,show ¬(0≤z ∧ z<0) from by omega]

/-- Paid genuine raw input conversion, using the original escaped
parser rather than a host length counter. The returned tapes and
heads are *exactly* those of the existing binary macro start with
the two addresses reversed. The old raw tape is physically cleared. -/
theorem mountedRawBlockBoot {m n w : Nat} {Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (fields : List (List Bool)) (H : fields.length=m+1) :
    let v := bootWire fields
    let ticks := 2*(v.length*(1+(w+1)))+2
    (rawBlockMachine m C).runFrom (rawBlockStart v) ticks =
      (reverseHeads (blockImage C (serialTwoTapeStart (m:=m) (Q:=Q) v))).mapState
        (fun _ => some .ready) := by
  intro v ticks
  let B := target (m:=m) C v
  have P : BootRead (.scan (Fin.last m) false) v .fence := bootWire_read (Fin.last m) fields H
  have F := readRun C v P 0 List.drop_zero
  have F' : (rawBlockMachine m C).runFrom (rawBlockStart v) (v.length*(1+(w+1))) =
      packet (.read .fence) (debtTape v.length) B (v.length:ℤ) ((v.length*(w+1):Nat):ℤ) := by
    simpa only [B,Nat.zero_mul,Nat.cast_zero,blankWritten,zero_add,rawBlockStart,
      rawDone,targetSupport] using F
  have Split : ticks=(v.length*(1+(w+1)))+(1+(v.length*(1+(w+1))+1)) := by
    dsimp [ticks]; omega
  rw [Split,MultiTapeTM.runFrom_add,F',MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,closeFence,debtRun]
  apply Cfg.ext
  · rfl
  · rfl
  · funext i
    fin_cases i
    · exact (binaryBlock_blank C (serialTwoTapeStart (m:=m) (Q:=Q) v) 1 rfl).symm
    · rfl
  · funext i
    fin_cases i <;> (change (0:ℤ)=0*((w+1:Nat):ℤ)+0; simp)
  · rfl

private def taggedAction {Q R : Type} (f : Q → R) (a : Action 2 Unit Q) : Action 2 Unit R :=
  ⟨a.inputTape,a.workTapes,a.output,a.state.map f⟩

/-- Add one paid stationary entry to the already fixed two-head rows.
The second branch uses a controller whose two logical addresses may
be physically reversed; no tape state is reset at either boundary. -/
noncomputable def rawThenBinary {n w : Nat} {R : Type} (m : Nat) (C : BinaryCodec (DrainSymbol n) w)
    (N : MultiTapeTM 2 Unit R) : MultiTapeTM 2 Unit (RawBlockControl m w ⊕ R) :=
  MultiTapeTM.ofTr (.inl (.read (.scan (Fin.last m) false))) fun q s h =>
    match q with
    | .inl .ready => ⟨0,fun _ => (none,0),none,some (.inr N.q₀)⟩
    | .inl p => taggedAction Sum.inl (rawBlockRow C p h)
    | .inr p => taggedAction Sum.inr (N.tr p s h)

private theorem taggedRun {Q R : Type} (M : MultiTapeTM 2 Unit Q) (N : MultiTapeTM 2 Unit R)
    (tag : Q→R) (pass : Q→Prop) (s : Cfg 2 Unit Q []) (t : Nat)
    (Rows : ∀ q, pass q → ∀ inp h, N.tr (tag q) inp h=taggedAction tag (M.tr q inp h))
    (Good : ∀ j<t, ∀ q, (M.runFrom s j).state=some q → pass q) :
    N.runFrom (s.mapState (Option.map tag)) t=(M.runFrom s t).mapState (Option.map tag) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [MultiTapeTM.runFrom_succ,ih (fun j J => Good j (by omega)),MultiTapeTM.runFrom_succ]
    let c := M.runFrom s t
    change N.step (c.mapState (Option.map tag))=(M.step c).mapState (Option.map tag)
    cases S : c.state with
    | none =>
      rw [MultiTapeTM.step_of_halt S,MultiTapeTM.step_of_halt (by simp [S])]
    | some q =>
      have P : (c.mapState (Option.map tag)).state=some (tag q) := by simp [S]
      rw [MultiTapeTM.step_of_state P,MultiTapeTM.step_of_state S,
        Rows q (Good t (Nat.lt_succ_self _) q S)]
      rfl

private theorem rawPart {m n w : Nat} {R : Type} (C : BinaryCodec (DrainSymbol n) w)
    (N : MultiTapeTM 2 Unit R) (s : Cfg 2 Unit (RawBlockControl m w) []) (t : Nat)
    (L : ((rawBlockMachine m C).runFrom s t).state≠none) :
    (rawThenBinary m C N).runFrom (s.mapState (Option.map Sum.inl)) t =
      ((rawBlockMachine m C).runFrom s t).mapState (Option.map Sum.inl) := by
  apply taggedRun (rawBlockMachine m C) _ Sum.inl (·≠.ready) s t
  · intro q P inp h
    simp only [rawThenBinary,rawBlockMachine,MultiTapeTM.tr_ofTr]
  · intro j J q S E
    subst q
    have H : ((rawBlockMachine m C).runFrom s (j+1)).state=none := by
      rw [MultiTapeTM.runFrom_succ,MultiTapeTM.step_of_state S,rawBlockMachine,MultiTapeTM.tr_ofTr]
      rfl
    exact L (by rw [(rawBlockMachine m C).runFrom_eq_of_halt s (by omega) H]; exact H)

private theorem enteredBinary {m n w : Nat} {R : Type} (C : BinaryCodec (DrainSymbol n) w)
    (N : MultiTapeTM 2 Unit R) (s : Cfg 2 Unit R []) (K : s.state=some N.q₀) :
    (rawThenBinary m C N).step ((s.mapState (fun _ => some .ready)).mapState (Option.map Sum.inl)) =
      s.mapState (Option.map Sum.inr) := by
  rw [MultiTapeTM.step_of_state rfl,rawThenBinary,MultiTapeTM.tr_ofTr]
  apply Cfg.ext
  · simp [K,Action.apply,Cfg.mapState]
  · simp [Action.apply,Cfg.mapState]
  · rfl
  · simp [Action.apply,Cfg.mapState]
  · simp [Action.apply,Cfg.mapState]

theorem rawThenBinary_finite {m w : Nat} {R : Type} [Finite R] :
    Finite ((RawBlockControl m w ⊕ R) × (Fin 2 → Option Unit)) := inferInstance

/-- Adding the raw parser and its paid gate introduces no stream use
when the physical two-head continuation does not use a stream. -/
theorem rawThenBinary_ports {n w : Nat} {R : Type} (m : Nat) (C : BinaryCodec (DrainSymbol n) w)
    (N : MultiTapeTM 2 Unit R) (Safe : ∀ q s h,
      (N.tr q s h).inputTape=0 ∧ (N.tr q s h).output=none)
    (q : RawBlockControl m w ⊕ R) (s : Option Unit) (h : Fin 2 → Option Unit) :
    ((rawThenBinary m C N).tr q s h).inputTape=0 ∧ ((rawThenBinary m C N).tr q s h).output=none := by
  simp only [rawThenBinary,MultiTapeTM.tr_ofTr]
  cases q with
  | inr q => exact Safe q s h
  | inl p =>
    cases p with
    | read q => cases q <;> exact ⟨rfl,rfl⟩
    | debt => simp only [rawBlockRow,taggedAction]; split <;> trivial
    | _ => exact ⟨rfl,rfl⟩

/-- Every macro tick of the old compiled binary run occurs on the
same two physical tapes just produced by the raw scanner. The sole
transition between them is an explicit stationary paid entry, and
the simulation thereafter uses only a fixed address permutation. -/
theorem mountedRawThenBinary {m n w : Nat} {Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (fields : List (List Bool)) (H : fields.length=m+1) (i o : Fin n)
    (M : FixedBitMultitape Q n) (q₀ : Q) (T : Nat) :
    let v := bootWire fields
    let P := binaryBlockMachine C (serialTwoTape m i o M q₀)
    let N := reverseTwoTape P
    let T₀ := 2*(v.length*(1+(w+1)))+2
    (rawThenBinary m C N).runFrom ((rawBlockStart v).mapState (Option.map Sum.inl)) (T₀+1+T) =
      (reverseHeads (P.runFrom (blockImage C (serialTwoTapeStart v)) T)).mapState (Option.map Sum.inr) := by
  intro v P N T₀
  let c := blockImage C (serialTwoTapeStart (m:=m) (Q:=Q) v)
  have Boot := mountedRawBlockBoot (Q:=Q) C fields H
  have B : (rawBlockMachine m C).runFrom (rawBlockStart v) T₀ =
      (reverseHeads c).mapState (fun _ => some .ready) := Boot
  have K : (reverseHeads c).state=some N.q₀ := rfl
  rw [MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_add,rawPart _ _ _ _ (by rw [B]; exact Option.some_ne_none _),
    B,MultiTapeTM.runFrom_one,enteredBinary C N _ K]
  rw [taggedRun N _ Sum.inr (fun _ => True) _ _ (fun _ _ _ _ => by
    simp only [rawThenBinary,MultiTapeTM.tr_ofTr]) (fun _ _ _ _ => trivial)]
  rw [reverseTwoTape_run]

theorem rawSerialBinary_finite {m n w : Nat} {Q : Type} (M : FixedBitMultitape Q n) :
    Finite ((RawBlockControl m w ⊕ BinaryControl w (SerialTwoTapeControl m n Q)) ×
      (Fin 2 → Option Unit)) := by
  let : Finite Q := M.controlFinite
  infer_instance

theorem rawSerialBinary_ports {m n w : Nat} {Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (i o : Fin n) (M : FixedBitMultitape Q n) (q₀ : Q)
    (q : RawBlockControl m w ⊕ BinaryControl w (SerialTwoTapeControl m n Q))
    (s : Option Unit) (h : Fin 2 → Option Unit) :
    let N := rawThenBinary m C (reverseTwoTape (binaryBlockMachine C (serialTwoTape m i o M q₀)))
    (N.tr q s h).inputTape=0 ∧ (N.tr q s h).output=none := by
  apply rawThenBinary_ports
  intro p inp cells
  simp only [reverseTwoTape,MultiTapeTM.tr_ofTr]
  exact (binaryBlock_ports C (serialTwoTape m i o M q₀) p inp (fun i => cells i.rev)).2

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
