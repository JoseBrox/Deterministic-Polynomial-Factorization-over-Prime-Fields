import CSLibReciprocalDrain

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

inductive BootControl (m : Nat)
  | seed
  | scan (remaining : Fin (m+1)) (digit : Bool)
  | fence
  | backA
  | backB
  | ready
  deriving DecidableEq

private def bootEncode {m : Nat} : BootControl m → Fin (m+1) × Bool ⊕ Fin 5
  | .seed => .inr 0
  | .scan r d => .inl (r,d)
  | .fence => .inr 1
  | .backA => .inr 2
  | .backB => .inr 3
  | .ready => .inr 4

private def bootDecode {m : Nat} : Fin (m+1) × Bool ⊕ Fin 5 → BootControl m
  | .inl (r,d) => .scan r d
  | .inr r => match r.val with
    | 0 => .seed | 1 => .fence | 2 => .backA | 3 => .backB | _ => .ready

instance {m : Nat} : Finite (BootControl m) :=
  Finite.of_injective bootEncode
    (show Function.LeftInverse bootDecode bootEncode from fun c => by cases c <;> rfl).injective

def bootPred {m : Nat} (r : Fin (m+1)) : Fin (m+1) :=
  ⟨r.val-1,(Nat.sub_le _ _).trans_lt r.isLt⟩

def bootNext {m : Nat} (r : Fin (m+1)) (digit b : Bool) : BootControl m :=
  if digit then .scan r false else
  if b then .scan r true else
  if r.val=0 then .fence else .scan (bootPred r) false

def bootToken {n : Nat} (b : Bool) : Option (DrainSymbol n) :=
  some (.inr (.inr { BCell.empty with s := some (letter b) }))

def bootEOF {n : Nat} : Option (DrainSymbol n) :=
  some (.inr (.inr { BCell.empty with mark := true }))

def bootHome {n : Nat} : Option (DrainSymbol n) :=
  some (.inr (.inr homeCell))

def bootCentre {n : Nat} (i : Fin n) (b : Bool) : ACell n Unit :=
  ⟨true,false,false,false,fun j => some (if j=i then letter b else none),fun _ => none⟩

private def bootRaw {n : Nat} : Option (DrainSymbol n) → Bool
  | some (.inl _) => true
  | _ => false

private theorem bootRaw_letter {n : Nat} (b : Bool) :
    bootRaw (drainLetter (n:=n) b)=b := by cases b <;> rfl

/-- Literal two-head, finite-control rows. The seed retains input
coordinate zero as the real encoded centre. The scan consumes a
self-delimiting fixed number of escaped fields in one forward pass;
B moves left once per remaining raw bit, including false bits. -/
def bootRow {n m : Nat} (i : Fin n) :
    BootControl m → Option (DrainSymbol n) → (Fin 2 → Option (DrainSymbol n)) →
    Action 2 (DrainSymbol n) (BootControl m)
  | .seed,_,w =>
    let b := bootRaw (w 0)
    ⟨0,![(some (some (.inr (.inl (bootCentre i b)))),1),(some bootHome,-1)],none,
      some (bootNext (Fin.last m) false b)⟩
  | .scan r d,_,w =>
    let b := bootRaw (w 0)
    ⟨0,![(some none,1),(some (bootToken b),-1)],none,some (bootNext r d b)⟩
  | .fence,_,_ => ⟨0,![(none,0),(some bootEOF,0)],none,some .backA⟩
  | .backA,_,w =>
    if (readA (w 0)).any (·.center) then ⟨0,fun _ => (none,0),none,some .backB⟩
    else ⟨0,![(none,-1),(none,0)],none,some .backA⟩
  | .backB,_,w =>
    if (readB (w 1)).home then ⟨0,![(none,0),(none,1)],none,some .ready⟩
    else ⟨0,![(none,0),(none,1)],none,some .backB⟩
  | .ready,_,_ => ⟨0,fun _ => (none,0),none,none⟩

def bootMachine {n : Nat} (m : Nat) (i : Fin n) : MultiTapeTM 2 (DrainSymbol n) (BootControl m) :=
  MultiTapeTM.ofTr .seed (bootRow i)

def bootBoard {n m : Nat} (q : BootControl m) (A B : ℤ → Option (DrainSymbol n)) (x y : ℤ) :
    Cfg 2 (DrainSymbol n) (BootControl m) [] :=
  ⟨some q,0,![A,B],![x,y],[]⟩

/-- Absolute input position, with strictly earlier cells already
cleared except for the actual newly written centre. -/
def bootInput {n : Nat} (centre : Option (ACell n Unit)) (raw : List Bool) (x : Nat)
    (z : ℤ) : Option (DrainSymbol n) :=
  if z=0 && centre.isSome then centre.map (fun a => .inr (.inl a))
  else if (x:ℤ)≤z then drainLetter (raw.getD z.toNat false) else none

/-- Actual mirrored tokens left of the second tape's real home; a
false token is occupied and a fence is distinct from any token. -/
def bootMirrorTape {n : Nat} (raw : List Bool) (copied : Nat) (fenced : Bool) :
    ℤ → Option (DrainSymbol n)
  | .ofNat 0 => bootHome
  | .ofNat (_+1) => none
  | .negSucc j =>
    if j<copied then bootToken (raw.getD (j+1) false)
    else if fenced && j==copied then bootEOF else none

def bootStart {n m : Nat} (raw : List Bool) : Cfg 2 (DrainSymbol n) (BootControl m) [] :=
  bootBoard .seed (bootInput none raw 0) (fun _ => none) 0 0

def bootMiddle {n m : Nat} (i : Fin n) (q : BootControl m) (raw : List Bool) (j : Nat) :
    Cfg 2 (DrainSymbol n) (BootControl m) [] :=
  bootBoard q (bootInput (some (bootCentre i (raw.getD 0 false))) raw (j+1))
    (bootMirrorTape raw j false) (j+1 : ℤ) (.negSucc j)

def centreOnly {n : Nat} (c : ACell n Unit) (z : ℤ) : Option (DrainSymbol n) :=
  if z=0 then some (.inr (.inl c)) else none

private theorem centre_empty {n : Nat} (c : ACell n Unit) (raw : List Bool) :
    bootInput (some c) raw raw.length = centreOnly c := by
  funext z
  by_cases Z : z=0
  · subst z; rfl
  · by_cases P : (raw.length:ℤ)≤z
    · have h : raw.length≤z.toNat := by omega
      have N : (decide (z=0) && (some c).isSome)=false := by simp [Z]
      rw [bootInput,centreOnly,ite_eq_right Z]
      simp only [N,Bool.false_eq_true,ite_false,ite_eq_left P,List.getD_eq_default raw false h]
      rfl
    · simp [bootInput,centreOnly,Z,P]

private theorem seedInput {n : Nat} (c : ACell n Unit) (raw : List Bool) :
    Function.update (bootInput none raw 0) 0 (some (.inr (.inl c))) = bootInput (some c) raw 1 := by
  funext z
  by_cases Z : z=0
  · subst z; rfl
  · rw [Function.update_of_ne Z]
    have H : ((0:ℤ)≤z) = ((1:ℤ)≤z) := propext (by omega)
    simp [bootInput,Z,H]

private theorem clearInput {n : Nat} (c : ACell n Unit) (raw : List Bool) (j : Nat) :
    Function.update (bootInput (some c) raw (j+1)) ((j:ℤ)+1) none =
      bootInput (some c) raw (j+1+1) := by
  funext z
  by_cases Z : z=(j:ℤ)+1
  · subst z
    rw [Function.update_self]
    simp only [bootInput,show (j:ℤ)+1≠0 by omega,decide_false,Bool.false_and]
    exact (ite_eq_right (by omega)).symm
  · rw [Function.update_of_ne Z]
    have H : (((j+1:Nat):ℤ)≤z) = (((j+1+1:Nat):ℤ)≤z) := propext (by omega)
    simp only [bootInput,H]

private theorem mirrorInit {n : Nat} (w : List Bool) :
    Function.update (fun _ : ℤ => (none : Option (DrainSymbol n))) 0 bootHome =
      bootMirrorTape w 0 false := by
  funext z
  cases z with
  | ofNat z => cases z <;> rfl
  | negSucc z => simp [bootMirrorTape]

private theorem mirrorWrite {n : Nat} (w : List Bool) (j : Nat) :
    Function.update (bootMirrorTape w j false) (.negSucc j) (bootToken (w.getD (j+1) false)) =
      (bootMirrorTape (n:=n) w (j+1) false) := by
  funext z
  cases z with
  | ofNat z =>
    rw [Function.update_of_ne (show Int.ofNat z≠Int.negSucc j from fun h => Int.noConfusion h)]
    cases z <;> rfl
  | negSucc z =>
    by_cases E : z=j
    · subst z; simp [bootMirrorTape]
    · rw [Function.update_of_ne (show Int.negSucc z≠Int.negSucc j by omega)]
      have H : (z<j)=(z<j+1) := propext (by omega)
      simp [bootMirrorTape,H]

private theorem mirrorFence {n : Nat} (w : List Bool) (j : Nat) :
    Function.update (bootMirrorTape w j false) (.negSucc j) bootEOF =
      (bootMirrorTape (n:=n) w j true) := by
  funext z
  cases z with
  | ofNat z =>
    rw [Function.update_of_ne (show Int.ofNat z≠Int.negSucc j from fun h => Int.noConfusion h)]
    cases z <;> rfl
  | negSucc z =>
    by_cases E : z=j
    · subst z; simp [bootMirrorTape]
    · rw [Function.update_of_ne (show Int.negSucc z≠Int.negSucc j by omega)]
      simp [bootMirrorTape,E]

private theorem seed_step {n m : Nat} (i : Fin n) (raw : List Bool) :
    (bootMachine m i).step (bootStart (m:=m) raw) =
      bootMiddle i (bootNext (Fin.last m) false (raw.getD 0 false)) raw 0 := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [bootMachine,MultiTapeTM.tr_ofTr,Cfg.workTapeSymbols,bootStart,bootBoard,bootRow,
    Matrix.cons_val_zero]
  have H : bootRaw (bootInput none raw 0 0 : Option (DrainSymbol n)) = raw.getD 0 false :=
    bootRaw_letter _
  simp only [H]
  apply Cfg.ext
  · rfl
  · simp only [Action.apply,moveInputPos_zero,bootMiddle,bootBoard]
  · funext j
    fin_cases j
    · exact seedInput _ _
    · exact mirrorInit _
  · funext j
    fin_cases j <;> rfl
  · rfl

private theorem mirror_step {n m : Nat} (i : Fin n) (r : Fin (m+1)) (d : Bool)
    (raw : List Bool) (j : Nat) :
    (bootMachine m i).step (bootMiddle i (.scan r d) raw j) =
      bootMiddle i (bootNext r d (raw.getD (j+1) false)) raw (j+1) := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [bootMachine,MultiTapeTM.tr_ofTr,Cfg.workTapeSymbols,bootMiddle,bootBoard,bootRow,
    Matrix.cons_val_zero]
  have H : bootRaw (bootInput (some (bootCentre i (raw.getD 0 false))) raw (j+1) (j+1 : ℤ)) =
      raw.getD (j+1) false := by
    have H0 : (j:ℤ)+1≠0 := by omega
    have H1 : ((j+1:Nat):ℤ)≤(j:ℤ)+1 := by omega
    simpa [bootInput,H0,H1] using bootRaw_letter (n:=n) (raw.getD (j+1) false)
  simp only [H]
  apply Cfg.ext
  · rfl
  · simp only [Action.apply,moveInputPos_zero]
  · funext q
    fin_cases q
    · exact clearInput _ _ _
    · exact mirrorWrite _ _
  · funext q
    fin_cases q
    · change (j:ℤ)+1+1=(j:ℤ)+1+1; rfl
    · rfl
  · rfl

/-- Proof-only language certificate. Every cons is a scanner step;
no runtime row consults this route or the source length. -/
inductive BootRead {m : Nat} : BootControl m → List Bool → BootControl m → Prop
  | nil (q) : BootRead q [] q
  | cons (r d b xs q) (H : BootRead (bootNext r d b) xs q) :
      BootRead (.scan r d) (b::xs) q

private theorem BootRead.append {m : Nat} {q r s : BootControl m} {a b : List Bool}
    (A : BootRead q a r) (B : BootRead r b s) : BootRead q (a++b) s := by
  induction A with
  | nil => exact B
  | cons r d bit bs q H IH => exact BootRead.cons r d bit (bs++b) s (IH B)

private theorem read_field {m : Nat} (r : Fin (m+1)) (p : List Bool) :
    BootRead (.scan r false) (prepackedField p) (bootNext r false false) := by
  induction p with
  | nil => exact .cons r false false [] _ (.nil _)
  | cons b bs IH =>
    exact .cons r false true (b::prepackedField bs) _ (.cons r true b _ _ IH)

def bootWire (fields : List (List Bool)) : List Bool := fields.flatMap prepackedField

private theorem read_wire {m : Nat} (r : Fin (m+1)) (fields : List (List Bool))
    (H : fields.length=r.val+1) : BootRead (.scan r false) (bootWire fields) .fence := by
  induction fields generalizing r with
  | nil => simp at H
  | cons a fs IH =>
    have F := read_field r a
    cases fs with
    | nil =>
      have Z : r.val=0 := by simpa using H.symm
      simpa [bootWire,bootNext,Z] using F
    | cons b bs =>
      have P : r.val≠0 := by simp at H; omega
      have N : (b::bs).length = (bootPred r).val+1 := by simp [bootPred] at *; omega
      change BootRead (.scan r false) (prepackedField a ++ bootWire (b::bs)) .fence
      apply BootRead.append F
      simpa only [bootNext,Bool.false_eq_true,ite_false,P] using IH (bootPred r) N

private theorem mirror_run {n m : Nat} (i : Fin n) (raw : List Bool)
    {q f : BootControl m} {bs : List Bool} (P : BootRead q bs f)
    (j : Nat) (E : raw.drop (j+1)=bs) :
    (bootMachine m i).runFrom (bootMiddle i q raw j) bs.length =
      bootMiddle i f raw (j+bs.length) := by
  induction P generalizing j with
  | nil => simp only [List.length_nil,Nat.add_zero,MultiTapeTM.runFrom,Function.iterate_zero, id_eq]
  | cons r d b tail f P IH =>
    have B : raw.getD (j+1) false=b := by
      have Q := congrArg (fun l : List Bool => l[0]?) E
      have U : raw[j+1]?=some b := by
        simpa only [List.getElem?_drop,Nat.add_zero,List.getElem?_cons_zero] using Q
      simp only [List.getD_eq_getElem?_getD,U,Option.getD_some]
    have R : raw.drop (j+1+1)=tail := by
      rw [←List.drop_drop,E]
      rfl
    simp only [List.length_cons]
    rw [show tail.length+1=1+tail.length by omega,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,
      mirror_step,B,IH (j+1) R]
    congr 1
    omega

private theorem moved_board {n m : Nat} (q q' : BootControl m)
    (A B : ℤ → Option (DrainSymbol n)) (x y : ℤ) (dx dy : SignType) :
    (Action.apply ⟨0,![(none,dx),(none,dy)],none,some q'⟩ (bootBoard q A B x y)) =
      bootBoard q' A B (x+dx) (y+dy) := by
  apply Cfg.ext
  · rfl
  · simp only [Action.apply,bootBoard,moveInputPos_zero]
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j <;> rfl
  · rfl

private theorem boot_fence_step {n m : Nat} (i : Fin n) (w : List Bool) (j : Nat) :
    (bootMachine m i).step (bootMiddle i .fence w j) =
      bootBoard .backA (bootInput (some (bootCentre i (w.getD 0 false))) w (j+1))
        (bootMirrorTape w j true) (j+1 : ℤ) (.negSucc j) := by
  rw [MultiTapeTM.step_of_state rfl]
  simp only [bootMachine,MultiTapeTM.tr_ofTr,bootMiddle,bootBoard,bootRow]
  apply Cfg.ext
  · rfl
  · simp only [Action.apply,moveInputPos_zero]
  · funext q
    fin_cases q
    · rfl
    · exact mirrorFence _ _
  · funext q
    fin_cases q
    · change (j:ℤ)+1+0=(j:ℤ)+1; omega
    · rfl
  · rfl

private theorem boot_backA_step {n m : Nat} (i : Fin n) (c : ACell n Unit) (C : c.center=true)
    (B : ℤ → Option (DrainSymbol n)) (y : ℤ) (x : Nat) :
    (bootMachine m i).step (bootBoard .backA (centreOnly c) B x y) =
      if x=0 then bootBoard .backB (centreOnly c) B 0 y
      else bootBoard .backA (centreOnly c) B ((x:ℤ)-1) y := by
  rw [MultiTapeTM.step_of_state rfl]
  cases x with
  | zero =>
    simp only [bootMachine,MultiTapeTM.tr_ofTr,Cfg.workTapeSymbols,bootRow,bootBoard,Matrix.cons_val_zero,
      Nat.cast_zero,centreOnly,ite_true,readA,Option.any_some,C]
    apply Cfg.ext
    · rfl
    · simp only [Action.apply,moveInputPos_zero]
    · rfl
    · simp only [Action.apply,SignType.coe_zero,add_zero]
    · rfl
  | succ x =>
    have H : (readA (centreOnly c ((x+1:Nat):ℤ))).any (·.center) = false := by
      simp [centreOnly,show (x:ℤ)+1≠0 by omega,readA]
    have K := moved_board (BootControl.backA (m:=m)) .backA (centreOnly c) B (x+1 : Nat) y (-1) 0
    simp only [SignType.coe_neg_one,SignType.coe_zero,add_zero,←sub_eq_add_neg] at K
    simpa only [bootMachine,MultiTapeTM.tr_ofTr,Cfg.workTapeSymbols,bootRow,bootBoard,Matrix.cons_val_zero,
      H,Bool.false_eq_true,ite_false,Nat.succ_ne_zero] using K

private theorem boot_backA {n m : Nat} (i : Fin n) (c : ACell n Unit) (C : c.center=true)
    (B : ℤ → Option (DrainSymbol n)) (y : ℤ) (x : Nat) :
    (bootMachine m i).runFrom (bootBoard .backA (centreOnly c) B x y) (x+1) =
      bootBoard .backB (centreOnly c) B 0 y := by
  induction x with
  | zero =>
    simpa only [Nat.cast_zero,ite_true,←MultiTapeTM.runFrom_one] using boot_backA_step (m:=m) i c C B y 0
  | succ x IH =>
    rw [show x+1+1=1+(x+1) by omega,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,
      boot_backA_step i c C B y (x+1)]
    simpa only [Nat.succ_ne_zero,ite_false,Int.natCast_succ,add_sub_cancel_right] using IH

private theorem mirrorHome_neg {n : Nat} (raw : List Bool) (j d : Nat) :
    (readB (bootMirrorTape (n:=n) raw j true (.negSucc d))).home=false := by
  simp only [bootMirrorTape]
  split
  · rfl
  · split <;> rfl

private theorem boot_backB_step {n m : Nat} (i : Fin n) (A : ℤ → Option (DrainSymbol n))
    (w : List Bool) (j y : Nat) :
    (bootMachine m i).step (bootBoard .backB A (bootMirrorTape w j true) 0 (-(y:ℤ))) =
      if y=0 then bootBoard .ready A (bootMirrorTape w j true) 0 1
      else bootBoard .backB A (bootMirrorTape w j true) 0 (-(y:ℤ)+1) := by
  rw [MultiTapeTM.step_of_state rfl]
  cases y with
  | zero =>
    have K := moved_board (BootControl.backB (m:=m)) .ready A (bootMirrorTape w j true) 0 0 0 1
    simpa only [Nat.cast_zero,Int.neg_zero,ite_true,bootMachine,MultiTapeTM.tr_ofTr,bootRow,
      Cfg.workTapeSymbols,bootBoard,Matrix.cons_val_one,Matrix.cons_val_zero,bootMirrorTape,bootHome,readB,homeCell,
      SignType.coe_zero,SignType.coe_one,zero_add] using K
  | succ y =>
    have H : (readB (bootMirrorTape (n:=n) w j true (-((y+1:Nat):ℤ)))).home=false :=
      mirrorHome_neg w j y
    have K := moved_board (BootControl.backB (m:=m)) .backB A (bootMirrorTape w j true)
      0 (-((y+1:Nat):ℤ)) 0 1
    simpa only [Nat.succ_ne_zero,ite_false,bootMachine,MultiTapeTM.tr_ofTr,bootRow,
      Cfg.workTapeSymbols,bootBoard,Matrix.cons_val_one,Matrix.cons_val_zero,H,Bool.false_eq_true,
      SignType.coe_zero,SignType.coe_one,zero_add] using K

private theorem boot_backB {n m : Nat} (i : Fin n) (A : ℤ → Option (DrainSymbol n))
    (w : List Bool) (j y : Nat) :
    (bootMachine m i).runFrom (bootBoard .backB A (bootMirrorTape w j true) 0 (-(y:ℤ))) (y+1) =
      bootBoard .ready A (bootMirrorTape w j true) 0 1 := by
  induction y with
  | zero => simpa only [ite_true,←MultiTapeTM.runFrom_one] using boot_backB_step (m:=m) i A w j 0
  | succ y IH =>
    rw [show y+1+1=1+(y+1) by omega,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,
      boot_backB_step i A w j (y+1)]
    simp only [Nat.succ_ne_zero,ite_false,Int.natCast_succ]
    rw [show -((y:ℤ)+1)+1=-(y:ℤ) by omega]
    exact IH

/-- Genuine ordinary-input ingress to the fenced token buffer. The
first source bit occupies exactly the real folded centre; all remaining
ordinary cells of A have been cleared. No zone is preinstalled.
Both heads return once, after a single monotone read/clear/mirror sweep. -/
theorem mountedBootMirror {n : Nat} (i : Fin n) (m : Nat) (fields : List (List Bool))
    (H : fields.length=m+1) :
    let w := bootWire fields
    (bootMachine m i).runFrom (bootStart (m:=m) w) (3*w.length+3) =
      bootBoard .ready (centreOnly (bootCentre i (w.getD 0 false)))
        (bootMirrorTape w (w.length-1) true) 0 1 := by
  intro w
  have P : BootRead (.scan (Fin.last m) false) w .fence := read_wire _ fields H
  cases E : w with
  | nil => rw [E] at P; cases P
  | cons b bs =>
    rw [E] at P
    cases P with
    | cons r d b xs q Tail =>
      have S := mirror_run i (b::bs) Tail 0 (by rfl)
      have V : (bootMachine m i).runFrom (bootStart (m:=m) (b::bs)) (1+bs.length) =
          bootMiddle i .fence (b::bs) bs.length := by
        rw [MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,seed_step,List.getD_cons_zero]
        simpa only [Nat.zero_add] using S
      simp only [List.length_cons,Nat.add_sub_cancel]
      rw [show 3*(bs.length+1)+3=(1+bs.length)+(1+((bs.length+1+1)+(bs.length+1+1))) by omega,
        MultiTapeTM.runFrom_add,V,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,boot_fence_step i]
      have C := centre_empty (bootCentre i ((b::bs).getD 0 false)) (b::bs)
      simp only [List.length_cons] at C
      rw [C,MultiTapeTM.runFrom_add]
      have A := boot_backA (m:=m) i (bootCentre i ((b::bs).getD 0 false)) rfl
        (bootMirrorTape (b::bs) bs.length true) (.negSucc bs.length) (bs.length+1)
      rw [Int.natCast_succ] at A
      rw [A]
      exact boot_backB (m:=m) i (centreOnly (bootCentre i ((b::bs).getD 0 false)))
        (b::bs) bs.length (bs.length+1)

/-- The produced A is the actual zone-zero A codec for the one
ordinary input track and blank other tracks. This only describes A's
centre: it does not assert that zone zero represents the nonempty
remaining input or that temporary tape B has been emptied. -/
theorem mirrorCentre_eq {n : Nat} (i : Fin n) (w : List Bool) :
    let bank (j : Fin n) (z : ℤ) := if j=i ∧ 0≤z then letter (w.getD z.toNat false) else none
    centreOnly (bootCentre i (w.getD 0 false)) =
      encA (fun j => ZTrack.ofTape (bank j) 0) 0 none := by
  intro bank
  have C : bootCentre i (w.getD 0 false) =
      centerCell (fun j => ZTrack.ofTape (bank j) 0) := by
    apply ACell.ext
    all_goals try rfl
    funext j
    simp [bootCentre,centerCell,ZTrack.ofTape,bank]
  funext z
  by_cases Z : z=0
  · subst z; rw [C]; rfl
  · by_cases P : 0≤z
    · have N : z.toNat≠0 := by omega
      simp [centreOnly,Z,encA,P,aCell,N]
    · simp [centreOnly,Z,encA,P]

/-- The same escaped-wire certificate used by the physical mirror,
also available to a binary ingress using the identical parser. -/
theorem bootWire_read {m : Nat} (r : Fin (m+1)) (fields : List (List Bool))
    (H : fields.length=r.val+1) : BootRead (.scan r false) (bootWire fields) .fence :=
  read_wire r fields H

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
