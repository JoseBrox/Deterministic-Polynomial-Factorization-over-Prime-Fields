import CSLibReciprocalAdapter

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

abbrev DrainSymbol (n : Nat) := HSym n Unit

inductive DrainControl
  | enter
  | scan (digit : Bool)
  | rewind
  | done
  deriving DecidableEq

private def drainCode : DrainControl → Option (Bool ⊕ Bool)
  | .enter => some (.inr true)
  | .scan d => some (.inl d)
  | .rewind => some (.inr false)
  | .done => none

private def drainDecode : Option (Bool ⊕ Bool) → DrainControl
  | some (.inr true) => .enter
  | some (.inl d) => .scan d
  | some (.inr false) => .rewind
  | none => .done

instance : Finite DrainControl :=
  Finite.of_injective drainCode
    (show Function.LeftInverse drainDecode drainCode from fun s => by cases s <;> rfl).injective

def drainLetter {n : Nat} (b : Bool) : Option (DrainSymbol n) :=
  (letter b).map Sum.inl

/-- The selected track's outer occupancy is retained by the local
read. In particular a vacant slot is not a recorded false bit. -/
def drainSeen {n : Nat} (i : Fin n) (d : Bool) (a : Option (ACell n Unit)) :
    DrainControl × Bool × Option Bool :=
  match a with
  | none => (if d then .scan false else .rewind,false,some false)
  | some a => match a.r i with
    | none => (.scan d,true,none)
    | some b =>
      if !d && b.isNone then (.rewind,false,some false)
      else (.scan (!d),true,some b.isSome)

private def rightIf (b : Bool) : SignType := if b then 1 else 0

/-- One write/move action per tape, selected solely by the two scanned
head cells and finite control. No external channels are used. -/
def drainRow {n : Nat} (i : Fin n) :
    DrainControl → Option (DrainSymbol n) → (Fin 2 → Option (DrainSymbol n)) →
    Action 2 (DrainSymbol n) DrainControl
  | .enter,_,_ => ⟨0,fun _ => (none,0),none,some (.scan false)⟩
  | .scan d,_,w =>
    let s := drainSeen i d (readA (w 0))
    ⟨0, ![(none,rightIf s.2.1),(s.2.2.map drainLetter,rightIf s.2.2.isSome)],none,some s.1⟩
  | .rewind,_,w =>
    if (readB (w 1)).home then ⟨0,![(none,0),(some none,1)],none,some .done⟩
    else ⟨0,![(none,0),(none,-1)],none,some .rewind⟩
  | .done,_,_ => ⟨0,fun _ => (none,0),none,none⟩

def drainMachine {n : Nat} (i : Fin n) : MultiTapeTM 2 (DrainSymbol n) DrainControl :=
  MultiTapeTM.ofTr .enter (drainRow i)

def drainBoard {n : Nat} (q : DrainControl) (A B : ℤ → Option (DrainSymbol n)) (x y : ℤ) :
    Cfg 2 (DrainSymbol n) DrainControl [] :=
  ⟨some q,0,![A,B],![x,y],[]⟩

/-- Proof description of the occupied region already emitted into B.
Position 0 is its existing home marker. The final ordinary word begins
at position 1, with physical blank representing false. -/
def drainTape {n : Nat} (home : Bool) (bs : List Bool) (z : ℤ) : Option (DrainSymbol n) :=
  if z=0 then if home then some (.inr (.inr homeCell)) else none
  else if 0<z then drainLetter (bs.getD (z.toNat-1) false) else none

private theorem update_drainTape {n : Nat} (p : List Bool) (b : Bool) :
    Function.update (drainTape (n:=n) true p) (p.length+1 : ℤ) (drainLetter b) =
      drainTape true (p++[b]) := by
  funext z
  by_cases Z : z=0
  · subst z
    rw [Function.update_of_ne (by omega)]
    rfl
  by_cases P : 0<z
  · have K : (p.length+1 : ℤ).toNat=p.length+1 := by omega
    by_cases E : z=(p.length+1 : ℤ)
    · subst z
      simp only [Function.update_self,drainTape,Z,P,↓reduceIte,K,Nat.add_sub_cancel]
      congr 1
      simp
    · rw [Function.update_of_ne E]
      simp only [drainTape,Z,P,↓reduceIte]
      congr 1
      by_cases W : z.toNat-1 < p.length
      · exact (List.getD_append _ _ _ _ W).symm
      · have W' : p.length+1 ≤ z.toNat-1 := by omega
        rw [List.getD_eq_default p false (by omega),List.getD_eq_default (p++[b]) false (by simp; omega)]
  · rw [Function.update_of_ne (by omega)]
    simp [drainTape,Z,P]

private theorem clear_drainHome {n : Nat} (p : List Bool) :
    Function.update (drainTape (n:=n) true p) 0 none = drainTape false p := by
  funext z
  by_cases E : z=0
  · subst z; rfl
  · simp [drainTape,E]

@[simp] private theorem readB_drainTape_pos {n : Nat} (p : List Bool) {z : ℤ} (P : 0<z) :
    (readB (drainTape (n:=n) true p z)).home=false := by
  rw [drainTape,ite_eq_right (by omega),ite_eq_left P]
  cases p.getD (z.toNat-1) false <;> rfl

private theorem toInt_rightIf (b : Bool) :
    ((rightIf b : SignType) : ℤ) = if b then 1 else 0 := by cases b <;> rfl

private theorem scan_step {n : Nat} (i : Fin n) (d : Bool) (A : ℤ → Option (DrainSymbol n))
    (x : ℤ) (p : List Bool) :
    let a := drainSeen i d (readA (A x))
    (drainMachine i).step (drainBoard (.scan d) A (drainTape true p) x (p.length+1 : ℤ)) =
      drainBoard a.1 A (drainTape true (p++a.2.2.toList)) (x+if a.2.1 then 1 else 0)
        ((p++a.2.2.toList).length+1 : ℤ) := by
  intro a
  rw [MultiTapeTM.step_of_state rfl]
  simp only [drainMachine,MultiTapeTM.tr_ofTr,Cfg.workTapeSymbols,drainBoard,drainRow,
    Matrix.cons_val_zero]
  change (Action.apply ⟨0,![(none,rightIf a.2.1),(a.2.2.map drainLetter,rightIf a.2.2.isSome)],none,some a.1⟩ _) = _
  apply Cfg.ext
  · rfl
  · simp only [Action.apply,moveInputPos_zero]
  · funext j
    fin_cases j
    · rfl
    · cases E : a.2.2 with
      | none => simp [Action.apply]
      | some b =>
        simpa [Action.apply,E,Matrix.cons_val_succ] using update_drainTape (n:=n) p b
  · funext j
    fin_cases j
    · exact congrArg (x+·) (toInt_rightIf a.2.1)
    · change (p.length+1 : ℤ) + (rightIf a.2.2.isSome : ℤ) = _
      cases a.2.2 <;> simp [toInt_rightIf]
  · rfl

private theorem rewind_zero {n : Nat} (i : Fin n) (A : ℤ → Option (DrainSymbol n))
    (x : ℤ) (p : List Bool) :
    (drainMachine i).step (drainBoard .rewind A (drainTape true p) x 0) =
      drainBoard .done A (drainTape false p) x 1 := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [drainMachine,MultiTapeTM.tr_ofTr,Cfg.workTapeSymbols,drainBoard,drainRow]
  change (Action.apply ⟨0,![(none,0),(some none,1)],none,some DrainControl.done⟩ _) = _
  apply Cfg.ext
  · rfl
  · simp only [Action.apply,moveInputPos_zero]
  · funext j
    fin_cases j
    · rfl
    · exact clear_drainHome p
  · funext j
    fin_cases j
    · change x+(0:ℤ)=x; omega
    · rfl
  · rfl

private theorem rewind_positive {n : Nat} (i : Fin n) (A : ℤ → Option (DrainSymbol n))
    (x : ℤ) (p : List Bool) {y : ℤ} (P : 0<y) :
    (drainMachine i).step (drainBoard .rewind A (drainTape true p) x y) =
      drainBoard .rewind A (drainTape true p) x (y-1) := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [drainMachine,MultiTapeTM.tr_ofTr,Cfg.workTapeSymbols,drainBoard,drainRow,
    Matrix.cons_val_zero,Matrix.cons_val_one,readB_drainTape_pos _ P,Bool.false_eq_true,↓reduceIte]
  apply Cfg.ext
  · rfl
  · simp only [Action.apply,moveInputPos_zero]
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j
    · change x+(0:ℤ)=x; omega
    · change y+(-1:ℤ)=y-1; omega
  · rfl

theorem drainRewind {n : Nat} (i : Fin n) (A : ℤ → Option (DrainSymbol n))
    (x : ℤ) (bits : List Bool) (y : Nat) :
    (drainMachine i).runFrom (drainBoard .rewind A (drainTape true bits) x y) (y+1) =
      drainBoard .done A (drainTape false bits) x 1 := by
  induction y with
  | zero => exact rewind_zero i A x bits
  | succ y ih =>
    rw [show y+1+1=1+(y+1) by omega,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,
      rewind_positive i A x bits (by omega)]
    convert ih using 3; omega


/-- Proof-only clock and exact output of the physical scan. -/
structure DrainTrace where
  bits : List Bool
  steps : Nat
  moves : Nat

private def DrainTrace.next (g : DrainTrace) (b : Option Bool) : DrainTrace :=
  ⟨b.toList++g.bits,1+g.steps,1+g.moves⟩

def drainTrace {n : Nat} (i : Fin n) (d : Bool) : List (ACell n Unit) → DrainTrace
  | [] => if d then ⟨[false,false],2,0⟩ else ⟨[false],1,0⟩
  | a::as => match a.r i with
    | none => (drainTrace i d as).next none
    | some b =>
      if !d && b.isNone then ⟨[false],1,0⟩ else (drainTrace i (!d) as).next (some b.isSome)

private structure DrainCells {n : Nat} (A : ℤ → Option (DrainSymbol n))
    (x : ℤ) (as : List (ACell n Unit)) : Prop where
  here : ∀ j (h : j<as.length), readA (A (x+j)) = some as[j]
  endBlank : readA (A (x+as.length)) = none

private theorem DrainCells.head {n : Nat} {A : ℤ → Option (DrainSymbol n)} {x : ℤ}
    {a : ACell n Unit} {as : List (ACell n Unit)} (V : DrainCells A x (a::as)) :
    readA (A x) = some a := by
  have H := V.here 0 (by simp)
  change readA (A (x+0)) = some a at H
  simpa only [add_zero] using H

private theorem DrainCells.tail {n : Nat} {A : ℤ → Option (DrainSymbol n)} {x : ℤ}
    {a : ACell n Unit} {as : List (ACell n Unit)} (V : DrainCells A x (a::as)) :
    DrainCells A (x+1) as := by
  constructor
  · intro j h
    have H := V.here (j+1) (by simpa using h)
    change readA (A (x+((j+1:Nat):ℤ))) = some as[j] at H
    simpa only [Int.natCast_succ,add_assoc,add_comm (1:ℤ)] using H
  · simpa [add_assoc,add_comm (1:ℤ)] using V.endBlank

private theorem scan_run {n : Nat} (i : Fin n) (A : ℤ → Option (DrainSymbol n))
    (x : ℤ) (as : List (ACell n Unit)) (V : DrainCells A x as) (d : Bool) (p : List Bool) :
    let tr := drainTrace i d as
    (drainMachine i).runFrom (drainBoard (.scan d) A (drainTape true p) x (p.length+1 : ℤ)) tr.steps =
      drainBoard .rewind A (drainTape true (p++tr.bits)) (x+tr.moves) ((p++tr.bits).length+1 : ℤ) := by
  dsimp only
  induction as generalizing d x p with
  | nil =>
    have H : readA (A x) = none := by simpa using V.endBlank
    cases d
    · simpa [drainTrace,MultiTapeTM.runFrom_one,H,drainSeen] using scan_step i false A x p
    · have S1 := scan_step i true A x p
      have S2 := scan_step i false A x (p++[false])
      have A1 : (drainMachine i).step (drainBoard (.scan true) A (drainTape true p) x (p.length+1 : ℤ)) =
          drainBoard (.scan false) A (drainTape true (p++[false])) x ((p++[false]).length+1 : ℤ) := by
        simpa only [H,drainSeen,Bool.false_eq_true,ite_true,ite_false,Option.toList_some,add_zero] using S1
      have A2 : (drainMachine i).step (drainBoard (.scan false) A (drainTape true (p++[false])) x
          ((p++[false]).length+1 : ℤ)) =
          drainBoard .rewind A (drainTape true ((p++[false])++[false])) x
            (((p++[false])++[false]).length+1 : ℤ) := by
        simpa only [H,drainSeen,Bool.false_eq_true,ite_true,ite_false,Option.toList_some,add_zero] using S2
      simp only [drainTrace,ite_true]
      change (drainMachine i).runFrom _ (1+1) = _
      rw [MultiTapeTM.runFrom_add]
      simp only [MultiTapeTM.runFrom_one,A1,A2,List.append_assoc,List.singleton_append,
        Int.natCast_zero,add_zero]
  | cons a as IH =>
    have S := scan_step i d A x p
    simp only [V.head,drainSeen] at S
    cases E : a.r i with
    | none =>
      simp only [drainTrace,E,DrainTrace.next,Option.toList_none,List.nil_append]
      rw [MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one]
      simp only [E,ite_true,Option.toList_none,List.append_nil] at S
      rw [S,IH (x+1) V.tail d p]
      simp [add_assoc]
    | some b =>
      simp only [E] at S
      by_cases W : (!d && b.isNone)=true
      · simpa [drainTrace,E,W,MultiTapeTM.runFrom_one] using S
      · simp only [drainTrace,E,W,ite_false,Bool.false_eq_true,DrainTrace.next,Option.toList_some]
        rw [MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one]
        simp only [W,ite_false,Bool.false_eq_true,ite_true,Option.toList_some] at S
        rw [S,IH (x+1) V.tail (!d) (p++[b.isSome])]
        simp [List.append_assoc,add_assoc]

theorem drainTrace_steps {n : Nat} (i : Fin n) (d : Bool) (as : List (ACell n Unit)) :
    (drainTrace i d as).steps ≤ as.length+2 := by
  induction as generalizing d with
  | nil => cases d <;> simp [drainTrace]
  | cons a as IH =>
    simp only [drainTrace,List.length_cons]
    split
    · change 1+(drainTrace i d as).steps ≤ _
      have := IH d
      omega
    · split
      · change 1 ≤ _
        omega
      · change 1+(drainTrace i (!d) as).steps ≤ _
        have := IH (!d)
        omega

/-- Only logical output values are padded. The physical scan
distinguishes every vacant slot before using this default rule. -/
def drainParse (d : Bool) : List Bool → List Bool
  | [] => if d then [false,false] else [false]
  | b::bs => if !d && !b then [false] else b::drainParse (!d) bs

private theorem trace_bits {n : Nat} (i : Fin n) (d : Bool) (as : List (ACell n Unit)) :
    (drainTrace i d as).bits = drainParse d ((as.filterMap fun a => a.r i).map Option.isSome) := by
  induction as generalizing d with
  | nil => cases d <;> rfl
  | cons a as IH =>
    cases E : a.r i with
    | none => simpa [drainTrace,E,DrainTrace.next] using IH d
    | some b =>
      cases b <;> cases d <;> simp [drainTrace,drainParse,E,DrainTrace.next,IH]

private theorem parse_zero (d : Bool) (l : List Bool)
    (E : ∀ j, l.getD j false = false) :
    drainParse d l = drainParse d [] := by
  induction l generalizing d with
  | nil => rfl
  | cons b l IH =>
    have J : b=false := by simpa using E 0
    subst b
    cases d
    · rfl
    · simp [drainParse,IH false (fun j => by simpa using E (j+1))]

private theorem parse_congr (d : Bool) (l r : List Bool)
    (E : ∀ j, l.getD j false = r.getD j false) :
    drainParse d l = drainParse d r := by
  induction l generalizing d r with
  | nil => exact (parse_zero d r (fun j => by simpa using (E j).symm)).symm
  | cons b l IH =>
    cases r with
    | nil => exact parse_zero d (b::l) (fun j => by simpa using E j)
    | cons c r =>
      have B : b=c := by simpa using E 0
      subst c
      simp only [drainParse]
      rw [IH (!d) r (fun j => by simpa using E (j+1))]

private theorem parse_field (bits : List Bool) :
    drainParse false (prepackedField bits) = prepackedField bits := by
  induction bits with
  | nil => rfl
  | cons b bs IH => simpa [prepackedField,drainParse] using congrArg (fun r => true::b::r) IH


def drainCellsOf {n : Nat} (Z : Fin n → ZTrack Unit) (J : Nat) :
    List (ACell n Unit) :=
  (List.range (zs J)).map fun j => (aCell Z J none j).getD (centerCell Z)

private theorem aCell_some {n : Nat} (Z : Fin n → ZTrack Unit) (J : Nat) {j : Nat}
    (h : j<zs J) : aCell Z J none j = some ((aCell Z J none j).getD (centerCell Z)) := by
  by_cases P : j=0
  · subst j; rfl
  · have K := lvl_lt_of_lt_zs (by omega : 1≤j) h
    simp [aCell,P,K]

private theorem drainCellsOf_here {n : Nat} (Z : Fin n → ZTrack Unit) (J : Nat) :
    DrainCells (encA Z J none) 0 (drainCellsOf Z J) := by
  constructor
  · intro j h
    simp only [drainCellsOf,List.length_map,List.length_range] at h
    simp only [zero_add,readA_encA_nat,drainCellsOf,List.getElem_map,List.getElem_range]
    exact aCell_some Z J h
  · simp only [drainCellsOf,List.length_map,List.length_range,zero_add,readA_encA_nat]
    rw [aCell,lvl_zs,ite_eq_right (by have := one_le_zs J; omega),ite_eq_right (Nat.lt_irrefl _)]

private theorem drainCellsOf_succ {n : Nat} (Z : Fin n → ZTrack Unit) (J : Nat) :
    drainCellsOf Z (J+1) =
      drainCellsOf Z J ++ ((List.range (2^(J+1))).map fun u => zoneCell Z none (zs J+u)) := by
  have E : ∀ j ∈ List.range (zs J), aCell Z (J+1) none j = aCell Z J none j := by
    intro j h
    rw [List.mem_range] at h
    by_cases U : j=0
    · simp [U,aCell]
    · have R := lvl_lt_of_lt_zs (by omega : 1≤j) h
      simp [aCell,U,R,R.trans (Nat.lt_succ_self _)]
  have F : ∀ u ∈ List.range (2^(J+1)),
      aCell Z (J+1) none (zs J+u) = some (zoneCell Z none (zs J+u)) := by
    intro u h
    rw [List.mem_range] at h
    have N := one_le_zs J
    have B : zs J+u<zs (J+1) := by rw [zs_succ]; omega
    have H := lvl_lt_of_lt_zs (by omega : 1≤zs J+u) B
    simp only [aCell,ite_eq_right (show zs J+u≠0 by omega),ite_eq_left H]
  unfold drainCellsOf
  rw [zs_succ,List.range_add,List.map_append,List.map_map]
  apply congrArg₂ List.append
  · exact List.map_congr_left (fun j h => by rw [E j h])
  · exact List.map_congr_left (fun u h => by dsimp only [Function.comp_apply]; rw [F u h]; rfl)

private theorem filterMap_range_get {α : Type} (l : List α) (m : Nat) :
    ((List.range m).filterMap fun j => l[j]?) = l.take m := by
  induction m generalizing l with
  | zero => rfl
  | succ m IH =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.range_succ_eq_map]
      simpa [List.filterMap_map,Function.comp_def] using congrArg (b::·) (IH l)

private theorem drainCells_payload {n : Nat} (Z : Fin n → ZTrack Unit) (J : Nat) (i : Fin n)
    (V : ∀ j<J, ((Z i).zone .R j).length ≤ 2^(j+1)) :
    ((drainCellsOf Z J).filterMap fun a => a.r i) = (Z i).center :: (Z i).flat J .R := by
  induction J with
  | zero => rfl
  | succ J IH =>
    have V' (j : Nat) (h : j<J) := V j (h.trans (Nat.lt_succ_self _))
    rw [drainCellsOf_succ,List.filterMap_append,List.filterMap_map,IH V']
    have E (u : Nat) (U : u ∈ List.range (2^(J+1))) :
        (zoneCell Z none (zs J+u)).r i = ((Z i).zone .R J)[u]? := by
      rw [List.mem_range] at U
      have H : zs J+u<zs (J+1) := by rw [zs_succ]; omega
      have B := lvl_eq (Nat.le_add_right _ _) H
      simp [zoneCell,B,off_eq (Nat.le_add_right _ _) H]
    simp only [Function.comp_def]
    rw [List.filterMap_congr rfl E,filterMap_range_get,List.take_of_length_le (V J (Nat.lt_succ_self _))]
    simp only [ZTrack.flat,List.range_succ,List.flatMap_append,List.flatMap_singleton,List.cons_append]


private theorem projected_getD {n : Nat} (Z : Fin n → ZTrack Unit) (J : Nat) (i : Fin n)
    (V : (Z i).Valid J) (j : Nat) :
    (((drainCellsOf Z J).filterMap fun a => a.r i).map Option.isSome).getD j false =
      recordedBit (Z i) J (j:ℤ) := by
  rw [drainCells_payload Z J i (fun q _ => V.zone_length_le .R q)]
  cases j with
  | zero => rfl
  | succ j =>
    rw [List.map_cons,List.getD_cons_succ]
    exact List.getD_map ((Z i).flat J .R) none Option.isSome

private theorem enter_step {n : Nat} (i : Fin n) (A B : ℤ → Option (DrainSymbol n)) (x y : ℤ) :
    (drainMachine i).step (drainBoard .enter A B x y) = drainBoard (.scan false) A B x y := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [drainMachine,MultiTapeTM.tr_ofTr,drainBoard,drainRow]
  apply Cfg.ext
  · rfl
  · simp only [Action.apply,moveInputPos_zero]
  · rfl
  · simp only [Action.apply,SignType.coe_zero,add_zero]
  · rfl

private theorem encB_home {n : Nat} :
    (encB (k:=n) (Symbol:=Unit) [] []) = drainTape true [] := by
  funext z
  by_cases Z : z=0
  · subst z; rfl
  by_cases P : 0<z
  · simp [encB,drainTape,Z,P,bWrite,bCell,BCell.isEmpty,drainLetter,letter]
  · simp [encB,drainTape,Z,P]

/-- At the verified simulator-ready observation adopt exactly the two
physical tapes and two live cursors. The first drain transition is an
explicit paid gate, itself a no-op on both tapes. -/
def drainStart {n : Nat} {Q : Type} (s : Cfg 2 (DrainSymbol n) (HState n Q) []) :
    Cfg 2 (DrainSymbol n) DrainControl [] :=
  ⟨some .enter,0,s.workTapes,s.workTapePos,[]⟩

/-- Paid A→B extraction on the two physical tapes of a live Rep.
The completed output head is placed at B position 1 after the real
rewind. The starting extent is not estimated by a visited-space claim. -/
theorem mountedDrain {n : Nat} {Q : Type} {c : Cfg n Unit Q []}
    {Z : Fin n → ZTrack Unit} {J : Nat} {s : Cfg 2 (DrainSymbol n) (HState n Q) []}
    (R : Rep c Z J s) (i : Fin n) (bits : List Bool)
    (E : ∀ j : Nat, recordedBit (Z i) J j = (prepackedField bits).getD j false) :
    let tr := drainTrace i false (drainCellsOf Z J)
    ∃ (T : Nat) (x : ℤ), T = 1+(tr.steps+(tr.bits.length+1+1)) ∧ x=tr.moves ∧
      T ≤ zs J+(prepackedField bits).length+5 ∧
      (drainMachine i).runFrom (drainStart s) T =
        drainBoard .done (s.workTapes 0) (drainTape false (prepackedField bits)) x 1 := by
  intro tr
  let A := encA Z J none
  let as := drainCellsOf Z J
  have X : tr.bits=prepackedField bits := by
    change (drainTrace i false as).bits=_
    rw [trace_bits,←parse_field bits]
    exact parse_congr false _ _ (fun j => (projected_getD Z J i (R.valid i) j).trans (E j))
  have S := scan_run i A 0 as (drainCellsOf_here Z J) false []
  simp only [List.nil_append,zero_add,List.length_nil,Nat.cast_zero] at S
  change (drainMachine i).runFrom (drainBoard (.scan false) A (drainTape true []) 0 1) tr.steps =
    drainBoard .rewind A (drainTape true tr.bits) tr.moves (tr.bits.length+1 : ℤ) at S
  have P : drainStart s = drainBoard .enter A (drainTape true []) 0 1 := by
    rw [R.eq,←encB_home]
    rfl
  have Y : s.workTapes 0 = A := by rw [R.eq]; rfl
  have B : tr.steps≤zs J+2 := by simpa [tr,as,drainCellsOf] using drainTrace_steps i false as
  refine ⟨1+(tr.steps+(tr.bits.length+1+1)),tr.moves,rfl,rfl,by rw [X]; omega,?_⟩
  rw [P,Y,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,enter_step,MultiTapeTM.runFrom_add,S]
  have F := drainRewind i A (tr.moves:ℤ) tr.bits (tr.bits.length+1)
  have K : (((tr.bits.length+1:Nat):ℤ))=(tr.bits.length+1:ℤ) := by push_cast; rfl
  rw [K,X] at F
  rw [X]
  exact F

/-- A unit-speed physical head cannot write a cell to the right of
its initial position plus the number of paid steps. -/
theorem rightWriteEnvelope {k : Nat} {Γ Q : Type} {input : List Γ}
    (M : MultiTapeTM k Γ Q) (c : Cfg k Γ Q input) (i : Fin k) (t : Nat) :
    (M.runFrom c t).workTapePos i ≤ c.workTapePos i+t ∧
    ∀ z, c.workTapePos i+t<z → (M.runFrom c t).workTapes i z = c.workTapes i z := by
  induction t with
  | zero => exact ⟨by simp [MultiTapeTM.runFrom],fun _ _ => rfl⟩
  | succ t IH =>
    rw [MultiTapeTM.runFrom_succ]
    let s := M.runFrom c t
    have H := (abs_le.mp (MultiTapeNTM.Step.workTapePos_le (MultiTapeTM.step_iff.mpr rfl :
      M.toMultiTapeNTM.Step s (M.step s)) i)).2
    have P := IH.1
    change s.workTapePos i ≤ _ at P
    refine ⟨?_,?_⟩
    · change (M.step s).workTapePos i ≤ c.workTapePos i+((t+1:Nat):ℤ)
      omega
    intro z Z
    have W := IH.2 z (by omega)
    change (M.step s).workTapes i z = _
    cases S : s.state with
    | none => rw [MultiTapeTM.step_of_halt S]; exact W
    | some q =>
      rw [MultiTapeTM.step_workTapes_of_state S i]
      split
      · exact W
      · rw [Function.update_of_ne (by omega)]
        exact W

/-- Extent of the final actual simulator board. Untouched preloaded
cells are bounded by their initial extent, not the simulated clock. -/
theorem drainExtent_le {n : Nat} {Q : Type}
    (M : MultiTapeTM 2 (DrainSymbol n) Q) (initial observed : Cfg 2 (DrainSymbol n) Q [])
    (before after : Fin n → ZTrack Unit) (J₀ J T : Nat)
    (I : initial.workTapes 0 = encA before J₀ none) (P : initial.workTapePos 0=0)
    (F : observed.workTapes 0 = encA after J none) (Run : M.runFrom initial T=observed) :
    zs J ≤ max (zs J₀) (T+1) := by
  by_contra C
  have B : max (zs J₀) (T+1)<zs J := Nat.lt_of_not_ge C
  have J0 := le_max_left (zs J₀) (T+1)
  have TT := le_max_right (zs J₀) (T+1)
  let z := zs J-1
  have A0 : zs J₀≤z := by dsimp [z]; omega
  have Tz : T<z := by dsimp [z]; omega
  have AZ : z<zs J := by dsimp [z]; omega
  have Poz : 1≤z := (one_le_zs J₀).trans A0
  have N : z≠0 := by omega
  have Lv : ¬lvl z<J₀ := fun h => (Nat.not_lt_of_ge A0) (lt_zs_of_lvl_lt Poz h)
  have H := (rightWriteEnvelope M initial 0 T).2 (z:ℤ) (by rw [P]; omega)
  rw [Run,F,I,encA_natCast,encA_natCast,
    show aCell before J₀ none z=none from by simp only [aCell,ite_eq_right N,ite_eq_right Lv],
    aCell_some after J AZ] at H
  cases H

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
