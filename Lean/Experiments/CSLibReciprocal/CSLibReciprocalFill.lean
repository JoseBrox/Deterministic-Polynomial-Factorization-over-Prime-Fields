import CSLibReciprocalZone

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

inductive FillPhase
  | approach | fill | backA (eof : Bool) | backB (eof : Bool) | returned (eof : Bool) | reject
  deriving DecidableEq

private def fillEncode : FillPhase → (Bool ⊕ Bool ⊕ Bool) ⊕ Fin 3
  | .backA e => .inl (.inl e)
  | .backB e => .inl (.inr (.inl e))
  | .returned e => .inl (.inr (.inr e))
  | .approach => .inr 0
  | .fill => .inr 1
  | .reject => .inr 2

private def fillDecode : (Bool ⊕ Bool ⊕ Bool) ⊕ Fin 3 → FillPhase
  | .inl (.inl e) => .backA e
  | .inl (.inr (.inl e)) => .backB e
  | .inl (.inr (.inr e)) => .returned e
  | .inr i => match i.val with | 0 => .approach | 1 => .fill | _ => .reject

instance : Finite FillPhase :=
  Finite.of_injective fillEncode
    (show Function.LeftInverse fillDecode fillEncode from fun q => by cases q <;> rfl).injective

def inputFillCell {n : Nat} (i : Fin n) (a : ACell n Unit) (v : Option Unit) :
    Option (DrainSymbol n) := some (.inr (.inl (a.setPart .R i (some v))))

structure FillAction (n : Nat) where
  a : Option (Option (DrainSymbol n))
  ma : SignType
  b : Option (Option (DrainSymbol n))
  mb : SignType
  next : Option FillPhase

/-- EOF is checked first, even at the first outer cell. The inner
write keeps its outer occupancy, updates only the selected right
track, consumes the exact B token and advances both heads. -/
def fillPlan {n : Nat} (i : Fin n) : FillPhase → Option (ACell n Unit) → BCell Unit → FillAction n
  | .approach,_,b =>
    if b.s.isSome || b.mark then ⟨none,0,none,0,some .fill⟩
    else ⟨none,0,none,-1,some .approach⟩
  | .fill,a,b =>
    if b.mark then ⟨none,0,some none,0,some (.backA true)⟩ else
    match a,b.s with
    | some c,some v =>
      if c.inner then ⟨some (inputFillCell i c v),1,some none,-1,some .fill⟩
      else ⟨none,0,none,0,some (.backA false)⟩
    | _,_ => ⟨none,0,none,0,some .reject⟩
  | .backA e,a,_ =>
    if a.any (·.center) then ⟨none,0,none,0,some (.backB e)⟩
    else ⟨none,-1,none,0,some (.backA e)⟩
  | .backB e,_,b =>
    if b.home then ⟨none,0,none,1,some (.returned e)⟩ else ⟨none,0,none,1,some (.backB e)⟩
  | .returned _,_,_ | .reject,_,_ => ⟨none,0,none,0,none⟩

def fillMachine {n : Nat} (i : Fin n) : MultiTapeTM 2 (DrainSymbol n) FillPhase :=
  MultiTapeTM.ofTr .approach fun q _ w =>
    let p := fillPlan i q (readA (w 0)) (readB (w 1))
    ⟨0,![(p.a,p.ma),(p.b,p.mb)],none,p.next⟩

def fillBoard {n : Nat} (q : Option FillPhase) (A B : ℤ → Option (DrainSymbol n)) (x y : ℤ) :
    Cfg 2 (DrainSymbol n) FillPhase [] := ⟨q,0,![A,B],![x,y],[]⟩

def fillStart {n : Nat} (s : Cfg 2 (DrainSymbol n) ZoneBootPhase []) :
    Cfg 2 (DrainSymbol n) FillPhase [] := ⟨some .approach,0,s.workTapes,s.workTapePos,[]⟩

private def fillWrite {n : Nat} (A : ℤ → Option (DrainSymbol n)) (p : ℤ) :
    Option (Option (DrainSymbol n)) → ℤ → Option (DrainSymbol n)
  | none => A
  | some a => Function.update A p a

private theorem fillStep {n : Nat} (i : Fin n) (q : FillPhase) (A B : ℤ → Option (DrainSymbol n)) (x y : ℤ) :
    let a := fillPlan i q (readA (A x)) (readB (B y))
    (fillMachine i).step (fillBoard (some q) A B x y) =
      fillBoard a.next (fillWrite A x a.a) (fillWrite B y a.b) (x+a.ma) (y+a.mb) := by
  intro a
  rw [MultiTapeTM.step_of_state rfl]
  simp only [fillMachine,MultiTapeTM.tr_ofTr]
  apply Cfg.ext
  · rfl
  · simp [Action.apply,moveInputPos_zero,fillBoard]
  · funext j z
    fin_cases j
    · simp [Action.apply,Cfg.workTapeSymbols,fillBoard,fillWrite,a]
      cases (fillPlan i q (readA (A x)) (readB (B y))).a
      · simp
      · by_cases Eq : z=x <;> simp [Function.update,Eq]
    · simp [Action.apply,Cfg.workTapeSymbols,fillBoard,fillWrite,a]
      cases (fillPlan i q (readA (A x)) (readB (B y))).b
      · simp
      · by_cases Eq : z=y <;> simp [Function.update,Eq]
  · funext j
    fin_cases j <;> rfl
  · rfl

private theorem fillRows {n : Nat} (i : Fin n) (C : Nat → Cfg 2 (DrainSymbol n) FillPhase []) (t : Nat)
    (H : ∀ j<t, (fillMachine i).step (C j) = C (j+1)) :
    (fillMachine i).runFrom (C 0) t = C t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [MultiTapeTM.runFrom_succ,ih (fun j h => H j (h.trans (Nat.lt_succ_self _))),H t (Nat.lt_succ_self _)]

/-- The current B buffer, with already consumed cells physically blank.
A literal EOF is independent of every occupied bit. -/
def fillMirror {n : Nat} (raw : List Bool) (stored spent : Nat) (fenced : Bool) :
    ℤ → Option (DrainSymbol n)
  | .ofNat 0 => bootHome
  | .ofNat (_+1) => none
  | .negSucc j => if spent≤j ∧ j<stored then bootToken (raw.getD (j+1) false)
    else if fenced && j==stored then bootEOF else none

theorem fillMirror_initial {n : Nat} (raw : List Bool) (stored : Nat) :
    fillMirror (n:=n) raw stored 0 true = bootMirrorTape raw stored true := by
  funext z
  cases z with
  | ofNat j => cases j <;> rfl
  | negSucc j => simp [fillMirror,bootMirrorTape]

private theorem fillMirror_token {n : Nat} (raw : List Bool) {stored spent : Nat} (H : spent<stored) :
    fillMirror (n:=n) raw stored spent true (.negSucc spent) = bootToken (raw.getD (spent+1) false) := by
  simp [fillMirror,H]

private theorem fillMirror_eof {n : Nat} (raw : List Bool) (stored : Nat) :
    fillMirror (n:=n) raw stored stored true (.negSucc stored) = bootEOF := by simp [fillMirror]

private theorem fillMirror_erase {n : Nat} (raw : List Bool) (stored spent : Nat) (H : spent<stored) :
    Function.update (fillMirror raw stored spent true) (.negSucc spent) none =
      (fillMirror (n:=n) raw stored (spent+1) true) := by
  funext z
  cases z with
  | ofNat j =>
    rw [Function.update_of_ne (show Int.ofNat j≠Int.negSucc spent from fun E => Int.noConfusion E)]
    cases j <;> rfl
  | negSucc j =>
    by_cases E : j=spent
    · subst j; simp [fillMirror,show spent≠stored by omega]
    · rw [Function.update_of_ne (show Int.negSucc j≠Int.negSucc spent by omega)]
      have K : (spent≤j ∧ j<stored)=(spent+1≤j ∧ j<stored) := propext (by omega)
      simp only [fillMirror,K]

private theorem fillMirror_unfence {n : Nat} (raw : List Bool) (stored : Nat) :
    Function.update (fillMirror raw stored stored true) (.negSucc stored) none =
      (fillMirror (n:=n) raw stored stored false) := by
  funext z
  cases z with
  | ofNat j =>
    rw [Function.update_of_ne (show Int.ofNat j≠Int.negSucc stored from fun E => Int.noConfusion E)]
    cases j <;> rfl
  | negSucc j =>
    by_cases E : j=stored
    · subst j; simp [fillMirror]
    · rw [Function.update_of_ne (show Int.negSucc j≠Int.negSucc stored by omega)]
      simp [fillMirror,E]

def filledA {n : Nat} (i : Fin n) (A : ℤ → Option (DrainSymbol n))
    (raw : List Bool) (p spent used : Nat) (z : ℤ) : Option (DrainSymbol n) :=
  if (p:ℤ)≤z ∧ z<((p+used:Nat):ℤ) then
    (readA (A z)).bind fun a => inputFillCell i a (letter (raw.getD (spent+(z.toNat-p)+1) false))
  else A z

private theorem filled_empty {n : Nat} (i : Fin n) (A : ℤ → Option (DrainSymbol n))
    (raw : List Bool) (p spent : Nat) : filledA i A raw p spent 0 = A := by
  funext z
  have K : ¬((p:ℤ)≤z ∧ z<(p:ℤ)) := by omega
  simp [filledA,K]

private theorem filled_next {n : Nat} (i : Fin n) (A : ℤ → Option (DrainSymbol n))
    (raw : List Bool) (p spent j : Nat) (a : ACell n Unit) (V : readA (A ((p+j:Nat):ℤ))=some a) :
    Function.update (filledA i A raw p spent j) ((p+j:Nat):ℤ)
      (inputFillCell i a (letter (raw.getD (spent+j+1) false))) =
      filledA i A raw p spent (j+1) := by
  funext z
  by_cases Z : z=((p+j:Nat):ℤ)
  · subst z
    have H : (p:ℤ)≤((p+j:Nat):ℤ) ∧ ((p+j:Nat):ℤ)<((p+(j+1):Nat):ℤ) := by omega
    rw [Function.update_self]
    simp only [filledA,ite_eq_left H,V,Option.bind_some]
    rw [show (((p+j:Nat):ℤ)).toNat-p=j by omega]
  · rw [Function.update_of_ne Z]
    have K : ((p:ℤ)≤z ∧ z<((p+j:Nat):ℤ)) = ((p:ℤ)≤z ∧ z<((p+(j+1):Nat):ℤ)) :=
      propext (by omega)
    simp only [filledA,K]

structure FillFootprint {n : Nat} (A : ℤ → Option (DrainSymbol n)) (p w : Nat) : Prop where
  positive : 0<p
  inner : ∀ j<w, ∃ a : ACell n Unit, readA (A ((p+j:Nat):ℤ))=some a ∧ a.inner=true
  outer : ∃ a : ACell n Unit, readA (A ((p+w:Nat):ℤ))=some a ∧ a.inner=false
  centre : (readA (A 0)).any (·.center)=true
  notCentre : ∀ z>0, (readA (A z)).any (·.center)=false

private theorem approach_pass {n : Nat} (raw : List Bool) (stored spent : Nat)
    (H : spent≤stored) {z : ℤ} (P : -(spent:ℤ)≤z) :
    ((readB (fillMirror (n:=n) raw stored spent true z)).s.isSome ||
      (readB (fillMirror (n:=n) raw stored spent true z)).mark) = false := by
  cases z with
  | ofNat d => cases d <;> rfl
  | negSucc d =>
    have K : d<spent := by omega
    have U : ¬(spent≤d ∧ d<stored) := by omega
    have E : d≠stored := by omega
    simp [fillMirror,U,E,readB,BCell.empty]

private theorem approach_at {n : Nat} (raw : List Bool) (stored spent : Nat) (H : spent≤stored) :
    ((readB (fillMirror (n:=n) raw stored spent true (.negSucc spent))).s.isSome ||
      (readB (fillMirror (n:=n) raw stored spent true (.negSucc spent))).mark) = true := by
  rcases H.lt_or_eq with L|E
  · rw [fillMirror_token raw L]; rfl
  · subst spent; rw [fillMirror_eof]; rfl

private theorem approachRun {n : Nat} (i : Fin n) (A : ℤ → Option (DrainSymbol n))
    (p : Nat) (raw : List Bool) (stored spent : Nat) (H : spent≤stored) :
    (fillMachine i).runFrom (fillBoard (some .approach) A (fillMirror raw stored spent true) p 1) (spent+3) =
      fillBoard (some .fill) A (fillMirror raw stored spent true) p (.negSucc spent) := by
  let C (j : Nat) := fillBoard (some .approach) A (fillMirror raw stored spent true) p (1-(j:ℤ))
  have E := fillRows i C (spent+2) (fun j h => by
    have V := approach_pass (n:=n) raw stored spent H (z:=1-(j:ℤ)) (by omega)
    simp only [C,fillStep,fillPlan,V,Bool.false_eq_true,ite_false,fillWrite,SignType.coe_zero,
      SignType.coe_neg_one,add_zero,Int.natCast_succ]
    rw [show (1:ℤ)-j+(-1:ℤ)=1-(j+1:ℤ) by omega])
  have K : (1:ℤ)-((spent+2:Nat):ℤ)=Int.negSucc spent := by omega
  simp only [C,Nat.cast_zero,sub_zero,K] at E
  rw [show spent+3=(spent+2)+1 by omega,MultiTapeTM.runFrom_add,E,MultiTapeTM.runFrom_one,fillStep]
  simp [fillPlan,approach_at (n:=n) raw stored spent H,fillWrite]

private theorem consumeRun {n : Nat} (i : Fin n) {A : ℤ → Option (DrainSymbol n)}
    {p w : Nat} (F : FillFootprint A p w) (raw : List Bool) (stored spent u : Nat)
    (U : u≤w) (S : spent+u≤stored) :
    (fillMachine i).runFrom (fillBoard (some .fill) A (fillMirror raw stored spent true) p (.negSucc spent)) u =
      fillBoard (some .fill) (filledA i A raw p spent u) (fillMirror raw stored (spent+u) true)
        ((p+u:Nat):ℤ) (.negSucc (spent+u)) := by
  let C (j : Nat) := fillBoard (some .fill) (filledA i A raw p spent j)
    (fillMirror raw stored (spent+j) true) ((p+j:Nat):ℤ) (.negSucc (spent+j))
  have E := fillRows i C u (fun j h => by
    obtain ⟨a,V,I⟩ := F.inner j (by omega)
    have K : ¬((p:ℤ)≤((p+j:Nat):ℤ) ∧ ((p+j:Nat):ℤ)<((p+j:Nat):ℤ)) := by omega
    have H : spent+j<stored := by omega
    have T := fillMirror_token (n:=n) raw H
    simp only [C,fillStep,filledA,ite_eq_right K,V,T,bootToken,readB,BCell.empty,fillPlan,
      Bool.false_eq_true,ite_false,I,ite_true,fillWrite,SignType.coe_one,SignType.coe_neg_one]
    rw [filled_next i A raw p spent j a V,fillMirror_erase raw stored (spent+j) H]
    rw [show ((p+j:Nat):ℤ)+1=((p+(j+1):Nat):ℤ) by omega,
      show Int.negSucc (spent+j)+(-1:ℤ)=Int.negSucc (spent+(j+1)) by omega]
    rfl)
  simpa only [C,Nat.add_zero,filled_empty] using E

private theorem finishFill {n : Nat} (i : Fin n) {A : ℤ → Option (DrainSymbol n)}
    {p w : Nat} (F : FillFootprint A p w) (raw : List Bool) (stored spent u : Nat)
    (S : spent+u≤stored) (Full : u=w ∨ spent+u=stored) :
    let eof := decide (spent+u=stored)
    (fillMachine i).step (fillBoard (some .fill) (filledA i A raw p spent u)
        (fillMirror raw stored (spent+u) true) ((p+u:Nat):ℤ) (.negSucc (spent+u))) =
      fillBoard (some (.backA eof)) (filledA i A raw p spent u)
        (fillMirror raw stored (spent+u) (!eof)) ((p+u:Nat):ℤ) (.negSucc (spent+u)) := by
  intro eof
  by_cases E : spent+u=stored
  · have V : (readB (fillMirror (n:=n) raw stored (spent+u) true (.negSucc (spent+u)))).mark=true := by
      rw [E,fillMirror_eof]; rfl
    simp only [fillStep,fillPlan,V,ite_true,fillWrite,SignType.coe_zero,add_zero]
    have K : Function.update (fillMirror (n:=n) raw stored (spent+u) true)
          (.negSucc (spent+u)) none = fillMirror raw stored (spent+u) false := by
      rw [E]; exact fillMirror_unfence raw stored
    rw [K]
    simp [eof,E]
  · have U : u=w := Full.resolve_right E
    subst u
    obtain ⟨a,V,I⟩ := F.outer
    have K : ¬((p:ℤ)≤((p+w:Nat):ℤ) ∧ ((p+w:Nat):ℤ)<((p+w:Nat):ℤ)) := by omega
    have T := fillMirror_token (n:=n) raw (show spent+w<stored by omega)
    simp only [fillStep,fillPlan,filledA,ite_eq_right K,V,T,bootToken,readB,BCell.empty,
      Bool.false_eq_true,ite_false,I,fillWrite,SignType.coe_zero,add_zero]
    simp [eof,E]

private theorem filled_atZero {n : Nat} (i : Fin n) {A : ℤ → Option (DrainSymbol n)}
    {p w : Nat} (F : FillFootprint A p w) (raw : List Bool) (spent u : Nat) :
    (readA (filledA i A raw p spent u 0)).any (·.center)=true := by
  have P := F.positive
  simpa only [filledA,ite_eq_right (by omega : ¬((p:ℤ)≤0 ∧ (0:ℤ)<((p+u:Nat):ℤ)))] using F.centre

private theorem filled_notCentre {n : Nat} (i : Fin n) {A : ℤ → Option (DrainSymbol n)}
    {p w : Nat} (F : FillFootprint A p w) (raw : List Bool) (spent u : Nat) {z : ℤ} (P : 0<z) :
    (readA (filledA i A raw p spent u z)).any (·.center)=false := by
  by_cases E : (p:ℤ)≤z ∧ z<((p+u:Nat):ℤ)
  · have V := F.notCentre z P
    simp only [filledA,ite_eq_left E]
    cases H : readA (A z) with
    | none => rfl
    | some a =>
      rw [H] at V
      exact V
  · simpa only [filledA,ite_eq_right E] using F.notCentre z P

private theorem returnA {n : Nat} (i : Fin n) {A : ℤ → Option (DrainSymbol n)}
    {p w : Nat} (F : FillFootprint A p w) (raw : List Bool) (spent u x : Nat) (eof : Bool)
    (B : ℤ → Option (DrainSymbol n)) (y : ℤ) :
    let A' := filledA i A raw p spent u
    (fillMachine i).runFrom (fillBoard (some (.backA eof)) A' B x y) (x+1) =
      fillBoard (some (.backB eof)) A' B 0 y := by
  intro A'
  let C (j : Nat) := fillBoard (some (.backA eof)) A' B ((x:ℤ)-j) y
  have E := fillRows i C x (fun j h => by
    have V : (readA (A' ((x:ℤ)-j))).any (·.center)=false :=
      filled_notCentre i F raw spent u (by omega)
    simp only [C,fillStep,fillPlan,V,Bool.false_eq_true,ite_false,fillWrite,SignType.coe_neg_one,
      SignType.coe_zero,add_zero,Int.natCast_succ]
    rw [show (x:ℤ)-j+(-1:ℤ)=(x:ℤ)-(j+1:ℤ) by omega])
  simp only [C,Nat.cast_zero,sub_zero,sub_self] at E
  have V : (readA (A' 0)).any (·.center)=true := filled_atZero i F raw spent u
  rw [MultiTapeTM.runFrom_add,E,MultiTapeTM.runFrom_one,fillStep]
  simp [fillPlan,V,fillWrite]

private theorem prefix_home_neg {n : Nat} (raw : List Bool) (stored spent : Nat) (eof : Bool)
    {z : ℤ} (P : z<0) :
    (readB (fillMirror (n:=n) raw stored spent (!eof) z)).home=false := by
  cases z with
  | ofNat j => exact ((not_lt_of_ge (Int.natCast_nonneg j)) P).elim
  | negSucc j =>
    simp only [fillMirror]
    split
    · rfl
    · split <;> rfl

private theorem returnB {n : Nat} (i : Fin n) (A : ℤ → Option (DrainSymbol n))
    (raw : List Bool) (stored spent : Nat) (eof : Bool) :
    let B := fillMirror raw stored spent (!eof)
    (fillMachine i).runFrom (fillBoard (some (.backB eof)) A B 0 (.negSucc spent)) (spent+2) =
      fillBoard (some (.returned eof)) A B 0 1 := by
  intro B
  let C (j : Nat) := fillBoard (some (.backB eof)) A B 0 ((Int.negSucc spent:ℤ)+j)
  have E := fillRows i C (spent+1) (fun j h => by
    have V : (readB (B (Int.negSucc spent+(j:ℤ)))).home=false := prefix_home_neg
      raw stored spent eof (by omega)
    simp [C,fillStep,fillPlan,V,fillWrite,add_assoc])
  have K : Int.negSucc spent+((spent+1:Nat):ℤ)=0 := by omega
  simp only [C,Nat.cast_zero,add_zero,K] at E
  rw [show spent+2=(spent+1)+1 by omega,MultiTapeTM.runFrom_add,E,MultiTapeTM.runFrom_one,fillStep]
  have V : (readB (B 0)).home=true := rfl
  simp [fillPlan,V,fillWrite]

/-- Exactly one approach through the spent prefix, one simultaneous
move per loaded token and one return per head. The bool in the terminal
state records real EOF consumption (even at a full half boundary). -/
theorem mountedFill {n : Nat} (i : Fin n) {A : ℤ → Option (DrainSymbol n)}
    {p w : Nat} (F : FillFootprint A p w) (raw : List Bool) (stored spent : Nat) (H : spent≤stored) :
    let u := min w (stored-spent)
    let eof := decide (spent+u=stored)
    (fillMachine i).runFrom (fillBoard (some .approach) A (fillMirror raw stored spent true) p 1)
        (p+2*spent+3*u+7) =
      fillBoard (some (.returned eof)) (filledA i A raw p spent u)
        (fillMirror raw stored (spent+u) (!eof)) 0 1 := by
  intro u eof
  have U : u≤w := min_le_left _ _
  have K : u≤stored-spent := min_le_right _ _
  have S : spent+u≤stored := by omega
  have Full : u=w ∨ spent+u=stored := by
    dsimp only [u]
    by_cases V : w≤stored-spent
    · exact Or.inl (min_eq_left V)
    · rw [min_eq_right (by omega)]
      exact Or.inr (by omega)
  rw [show p+2*spent+3*u+7=(spent+3)+(u+(1+((p+u+1)+(spent+u+2)))) by omega,
    MultiTapeTM.runFrom_add,approachRun i A p raw stored spent H,
    MultiTapeTM.runFrom_add,consumeRun i F raw stored spent u U S,
    MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,finishFill i F raw stored spent u S Full,
    MultiTapeTM.runFrom_add]
  rw [returnA i F raw spent u (p+u) eof (fillMirror raw stored (spent+u) (!eof)) (.negSucc (spent+u))]
  exact returnB i (filledA i A raw p spent u) raw stored (spent+u) eof

theorem encodedFillFootprint {n : Nat} (Z : Fin n → ZTrack Unit) (J : Nat) :
    FillFootprint (encA Z (J+1) none) (zs J) (2^J) := by
  refine ⟨one_le_zs J,?_,?_,rfl,?_⟩
  · intro j h
    let x := zs J+j
    have H₁ : zs J≤x := Nat.le_add_right _ _
    have H₂ : x<zs (J+1) := by rw [zs_succ]; dsimp [x]; omega
    have L := lvl_eq H₁ H₂
    have O := off_eq H₁ H₂
    have N : x≠0 := by have := one_le_zs J; omega
    refine ⟨zoneCell Z none x,?_,?_⟩
    · change readA (encA Z (J+1) none (x:ℤ))=some (zoneCell Z none x)
      rw [readA_encA_nat]
      simp only [aCell,ite_eq_right N,L,ite_eq_left (Nat.lt_succ_self _)]
    · have R : x-zs J<2^J := by dsimp [x]; omega
      simp [zoneCell,O,L,R]
  · let x := zs J+2^J
    have H₁ : zs J≤x := Nat.le_add_right _ _
    have hW : (0:Nat)<2^J := by positivity
    have H₂ : x<zs (J+1) := by
      rw [zs_succ,pow_succ]
      change zs J+2^J<zs J+2^J*2
      omega
    have L := lvl_eq H₁ H₂
    have O := off_eq H₁ H₂
    have N : x≠0 := by have := one_le_zs J; omega
    refine ⟨zoneCell Z none x,?_,?_⟩
    · change readA (encA Z (J+1) none (x:ℤ))=some (zoneCell Z none x)
      rw [readA_encA_nat]
      simp only [aCell,ite_eq_right N,L,ite_eq_left (Nat.lt_succ_self _)]
    · have R : x-zs J=2^J := by dsimp [x]; omega
      simp [zoneCell,O,L,R]
  · intro z P
    have N : z.toNat≠0 := by omega
    have K : (z.toNat:ℤ)=z := Int.toNat_of_nonneg (by omega)
    rw [←K,readA_encA_nat]
    by_cases V : lvl z.toNat<J+1 <;> simp [aCell,N,V]

/-- The official post-fill virtual tracks, preserving all other
tracks, all original centres and all other zone lists. -/
def filledTracks {n : Nat} (i : Fin n) (Z : Fin n → ZTrack Unit) (J : Nat)
    (raw : List Bool) (spent u : Nat) (k : Fin n) : ZTrack Unit :=
  ⟨(Z k).center,fun s q =>
    if k=i ∧ s=.R ∧ q=J then List.ofFn (fun j : Fin (2^J) =>
      if j.val<u then letter (raw.getD (spent+j.val+1) false) else none)
    else (Z k).zone s q⟩

private theorem filled_zoneCell {n : Nat} (i : Fin n) (Z : Fin n → ZTrack Unit)
    (J : Nat) (raw : List Bool) (spent u : Nat) (U : u≤2^J)
    (W : (Z i).zone .R J=List.replicate (2^J) none) (j : Nat) :
    zoneCell (filledTracks i Z J raw spent u) none j =
      if lvl j=J ∧ off j<u then
        (zoneCell Z none j).setPart .R i (some (letter (raw.getD (spent+off j+1) false)))
      else zoneCell Z none j := by
  by_cases P : lvl j=J ∧ off j<u
  · rw [ite_eq_left P]
    apply ACell.ext
    all_goals try rfl
    · funext k
      by_cases E : k=i
      · subst k
        have S : off j<2^J := P.2.trans_le U
        simp only [zoneCell,ACell.setPart,Function.update_self,filledTracks,P.1,true_and,ite_true,
          List.getElem?_ofFn,dite_eq_left S,ite_eq_left P.2]
      · simp [zoneCell,ACell.setPart,filledTracks,E]
    · funext k
      simp [zoneCell,ACell.setPart,filledTracks]
  · rw [ite_eq_right P]
    apply ACell.ext
    all_goals try rfl
    · funext k
      by_cases E : k=i
      · subst k
        by_cases L : lvl j=J
        · have V : ¬off j<u := fun h => P ⟨L,h⟩
          by_cases S : off j<2^J
          · simp only [zoneCell,filledTracks,L,true_and,ite_true,List.getElem?_ofFn,dite_eq_left S,
              ite_eq_right V,W,List.getElem?_replicate,ite_eq_left S]
          · simp only [zoneCell,filledTracks,L,true_and,ite_true,List.getElem?_ofFn,dite_eq_right S,
              W,List.getElem?_replicate,ite_eq_right S]
        · simp [zoneCell,filledTracks,L]
      · simp [zoneCell,filledTracks,E]
    · funext k
      simp [zoneCell,filledTracks]

/-- The exact final A bit pattern is the official fold of the new
virtual track. No claim is made about levels not yet allocated. -/
theorem fillA_encoded {n : Nat} (i : Fin n) (Z : Fin n → ZTrack Unit)
    (J : Nat) (raw : List Bool) (spent u : Nat) (U : u≤2^J)
    (W : (Z i).zone .R J=List.replicate (2^J) none) :
    filledA i (encA Z (J+1) none) raw (zs J) spent u =
      encA (filledTracks i Z J raw spent u) (J+1) none := by
  funext z
  cases z with
  | negSucc j =>
    have H : ¬((zs J:ℤ)≤Int.negSucc j ∧ Int.negSucc j<((zs J+u:Nat):ℤ)) := by omega
    simp only [filledA,ite_eq_right H,encA,ite_eq_right (by omega : ¬(0:ℤ)≤Int.negSucc j)]
  | ofNat j =>
    change filledA i (encA Z (J+1) none) raw (zs J) spent u (j:ℤ) =
      encA (filledTracks i Z J raw spent u) (J+1) none (j:ℤ)
    by_cases H : (zs J:ℤ)≤(j:ℤ) ∧ (j:ℤ)<((zs J+u:Nat):ℤ)
    · have P₁ : zs J≤j := by omega
      have P₂ : j<zs (J+1) := by
        rw [zs_succ,pow_succ]; omega
      have N : j≠0 := by have := one_le_zs J; omega
      have L := lvl_eq P₁ P₂
      have O := off_eq P₁ P₂
      have K : off j<u := by rw [O]; omega
      rw [filledA,ite_eq_left H,readA_encA_nat,encA_natCast]
      simp only [aCell,ite_eq_right N,L,ite_eq_left (Nat.lt_succ_self _),Option.bind_some,Option.map_some]
      rw [filled_zoneCell i Z J raw spent u U W j,ite_eq_left (show lvl j=J ∧ off j<u from ⟨L,K⟩),O]
      rfl
    · rw [filledA,ite_eq_right H,encA_natCast,encA_natCast]
      by_cases N : j=0
      · subst j; rfl
      · simp only [aCell,ite_eq_right N]
        split
        · rename_i L
          have K : ¬(lvl j=J ∧ off j<u) := by
            intro ⟨E,V⟩
            have R := zs_lvl_le (by omega : 1≤j)
            rw [E] at R
            rw [off_eq R.1 R.2] at V
            apply H
            omega
          rw [filled_zoneCell i Z J raw spent u U W j,ite_eq_right K]
        · rfl

/-- Fill on the exact native bank returned by allocation. The raw
parameters determine the measured theorem, not the current-head rows. -/
theorem mountedEncodedFill {n : Nat} (i : Fin n) (Z : Fin n → ZTrack Unit)
    (J : Nat) (raw : List Bool) (stored spent : Nat) (H : spent≤stored)
    (W : (Z i).zone .R J=List.replicate (2^J) none) :
    let u := min (2^J) (stored-spent)
    let eof := decide (spent+u=stored)
    (fillMachine i).runFrom (fillStart (zoneBoard (some .allocated) (encA Z (J+1) none)
      (fillMirror raw stored spent true) (zs J:ℤ) 1)) (zs J+2*spent+3*u+7) =
      fillBoard (some (.returned eof)) (encA (filledTracks i Z J raw spent u) (J+1) none)
        (fillMirror raw stored (spent+u) (!eof)) 0 1 := by
  intro u eof
  have E := mountedFill i (encodedFillFootprint Z J) raw stored spent H
  dsimp only at E
  rw [fillA_encoded i Z J raw spent u (min_le_left _ _) W] at E
  exact E

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
