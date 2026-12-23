import CSLibReciprocalRawBoot

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

inductive DeblockControl (w : Nat)
  | begin | beginGuard
  | readBlock (q : BootControl 0) (j : Fin (w+1)) (saved : Fin (w+1)→Bool)
  | emitMarker (q : BootControl 0) (b : Bool)
  | emitDigit (q : BootControl 0) (b : Bool)
  | backData (wide : Bool) | backMarker (wide : Bool)
  | shiftWide (j : Fin (w+1)) | leaveFence (wide : Bool)
  | home (j : Fin (w+1)) | outHome
  | outMarker | outDigit | done

private def debCode {w : Nat} :
    DeblockControl w → (BootControl 0 × Fin (w+1) × (Fin (w+1)→Bool)) ⊕
      (Bool × BootControl 0 × Bool) ⊕ (Fin 3 × Bool) ⊕ (Bool × Fin (w+1)) ⊕ Fin 6
  | .readBlock q j b => .inl (q,j,b)
  | .emitMarker q b => .inr (.inl (false,q,b))
  | .emitDigit q b => .inr (.inl (true,q,b))
  | .backData b => .inr (.inr (.inl (0,b)))
  | .backMarker b => .inr (.inr (.inl (1,b)))
  | .leaveFence b => .inr (.inr (.inl (2,b)))
  | .shiftWide j => .inr (.inr (.inr (.inl (false,j))))
  | .home j => .inr (.inr (.inr (.inl (true,j))))
  | .begin => .inr (.inr (.inr (.inr 0)))
  | .beginGuard => .inr (.inr (.inr (.inr 1)))
  | .outHome => .inr (.inr (.inr (.inr 2)))
  | .outMarker => .inr (.inr (.inr (.inr 3)))
  | .outDigit => .inr (.inr (.inr (.inr 4)))
  | .done => .inr (.inr (.inr (.inr 5)))

instance {w : Nat} : Finite (DeblockControl w) :=
  .of_injective debCode (by intro a b E; cases a <;> cases b <;> simp_all [debCode])

private def atSlot {w : Nat} {R : Type} (g : Fin (w+1)→R) (r : R) (j : Nat) : R :=
  if H : j<w+1 then g ⟨j,H⟩ else r

private theorem slotZero (w : Nat) : (⟨0,Nat.zero_lt_succ w⟩ : Fin (w+1))=0 := by
  apply Fin.ext
  simp

private def beginRead {w : Nat} (q : BootControl 0) : DeblockControl w :=
  .readBlock q 0 (fun _ => false)

private def stepAction {w : Nat} (q : DeblockControl w)
    (a b : Option (Option Unit)) (da db : SignType) : Action 2 Unit (DeblockControl w) :=
  ⟨0,![(a,da),(b,db)],none,some q⟩

private def decodedBit {n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (b : Fin (w+1)→Bool) : Bool :=
  match C.decode b with | some (.inl _) => true | _ => false

private theorem decodedLetter {n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (b : Bool) :
    decodedBit C (C.encode (drainLetter b))=b := by
  unfold decodedBit
  rw [C.exact]
  cases b <;> rfl

/-- Two literal binary heads. A's coded output is read and cleared;
B receives an explicit temporary marker/data strip at its existing
head. No blank assumption on the surrounding B tape is used. -/
def deblockRow {n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (q : DeblockControl w) (h : Fin 2→Option Unit) : Action 2 Unit (DeblockControl w) :=
  match q with
  | .begin => stepAction .beginGuard none (some none) 0 1
  | .beginGuard => stepAction (beginRead (.scan 0 false)) none (some none) 0 1
  | .readBlock (.scan r d) j saved =>
    let saved' := fun k => if k=j then (h 0).isSome else saved k
    let b := decodedBit C saved'
    stepAction (atSlot (.readBlock (.scan r d) · saved') (.emitMarker (bootNext r d b) b) (j.val+1))
      (some none) none 1 0
  | .emitMarker q b => stepAction (.emitDigit q b) none (some (some ())) 0 1
  | .emitDigit q b => stepAction (beginRead q) none (some (letter b)) 0 1
  | .readBlock .fence _ _ => stepAction (.backData true) none (some none) 0 (-1)
  | .backData wide => stepAction (.backMarker wide) none none 0 (-1)
  | .backMarker wide =>
    if (h 1).isSome then
      if wide then stepAction (.shiftWide 0) none none 0 (-1)
      else stepAction (.backData false) none none (-1) (-1)
    else stepAction (.leaveFence wide) none none 0 1
  | .shiftWide j => stepAction (atSlot .shiftWide (.backData true) (j.val+1)) none none (-1) 0
  | .leaveFence wide => stepAction (if wide then .home 0 else .done) none none 0 1
  | .home j => stepAction (atSlot .home .outHome (j.val+1)) none none (-1) 0
  | .outHome => stepAction .outMarker none none 1 0
  | .outMarker =>
    if (h 1).isSome then stepAction .outDigit none none 0 1
    else stepAction (.backData false) none none 0 (-1)
  | .outDigit => stepAction .outMarker (some (h 1)) none 1 1
  | .readBlock _ _ _ | .done => ⟨0,fun _ => (none,0),none,none⟩

def deblockMachine {n w : Nat} (C : BinaryCodec (DrainSymbol n) w) :
    MultiTapeTM 2 Unit (DeblockControl w) :=
  MultiTapeTM.ofTr .begin (fun q _ => deblockRow C q)

private def board {w : Nat} (q : DeblockControl w) (A B : ℤ→Option Unit) (x y : ℤ) :
    Cfg 2 Unit (DeblockControl w) [] := ⟨some q,0,![A,B],![x,y],[]⟩

private def cleared (A : ℤ→Option Unit) (a : ℤ) (z : ℤ) : Option Unit :=
  if z<a then none else A z

private theorem clearNext (A : ℤ→Option Unit) (a : ℤ) :
    Function.update (cleared A a) a none=cleared A (a+1) := by
  funext z
  by_cases Z : z=a
  · subst z; simp [cleared]
  · have E : (z<a)=(z<a+1) := propext (by omega)
    rw [Function.update_of_ne Z]
    simp only [cleared,E]

private def over (B : ℤ→Option Unit) (y : ℤ) (p : List Bool) (z : ℤ) : Option Unit :=
  if y≤z ∧ z<y+p.length then letter (p.getD (z-y).toNat false) else B z

private theorem appendBit (B : ℤ→Option Unit) (y : ℤ) (p : List Bool) (b : Bool) :
    Function.update (over B y p) (y+p.length) (letter b)=over B y (p++[b]) := by
  funext z
  by_cases E : z=y+p.length
  · rw [E,Function.update_self]
    have K : (y+(p.length:ℤ)-y).toNat=p.length := by omega
    have H : y≤y+(p.length:ℤ) ∧ y+(p.length:ℤ)<y+((p++[b]).length:ℤ) := by simp
    rw [over,ite_eq_left H,K]
    simp
  · rw [Function.update_of_ne E]
    have D : (y≤z ∧ z<y+p.length)=(y≤z ∧ z<y+(p++[b]).length) := by
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.cast_succ]; exact propext (by omega)
    simp only [over,D]
    split
    · rename_i H
      congr 1
      apply (List.getD_append _ _ _ _ _).symm
      simp only [List.length_append,List.length_cons,List.length_nil,Nat.cast_succ] at H
      omega
    · rfl

private def token (b : Bool) : List Bool := [true,b]
private def temp (v : List Bool) : List Bool := [false,false]++v.flatMap token

private theorem tempLen (v : List Bool) : (temp v).length=2+2*v.length := by
  induction v with
  | nil => rfl
  | cons b v IH =>
    simp [temp,token] at IH ⊢
    omega

private theorem tempAppend (v : List Bool) (b : Bool) : temp (v++[b])=temp v++token b := by
  simp [temp,token]

private theorem linearSegment {Q : Type} (M : MultiTapeTM 2 Unit Q) (c : Nat → Cfg 2 Unit Q [])
    (n : Nat) (H : ∀ j<n, M.step (c j)=c (j+1)) : M.runFrom (c 0) n = c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MultiTapeTM.runFrom_succ,ih (fun j J => H j (by omega))]
    exact H n (by omega)

private def recBits {w : Nat} (b : Fin (w+1)→Bool) (j : Nat) : Fin (w+1)→Bool :=
  fun k => if k.val<j then b k else false

private theorem capture {w : Nat} (b : Fin (w+1)→Bool) (j : Fin (w+1)) :
    (fun k => if k=j then b j else recBits b j.val k)=recBits b (j.val+1) := by
  funext k
  by_cases E : k=j
  · subst k; simp [recBits]
  · have D : (k.val<j.val)=(k.val<j.val+1) := propext (by have H : k.val≠j.val := fun H => E (Fin.ext H); omega)
    simp only [E,ite_false,recBits,D]

private theorem recBitsZero {w : Nat} (b : Fin (w+1)→Bool) : recBits b 0=fun _ => false := by
  funext j; simp [recBits]

private theorem recBitsFull {w : Nat} (b : Fin (w+1)→Bool) : recBits b (w+1)=b := by
  funext j; simp [recBits,j.isLt]

private theorem readBlockRun {n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (A B : ℤ→Option Unit) (x y : ℤ) (r : Fin 1) (d b : Bool)
    (H : ∀ j : Fin (w+1), (A (x+j.val)).isSome=C.encode (drainLetter b) j) :
    (deblockMachine C).runFrom (board (beginRead (.scan r d)) (cleared A x) B x y) (w+1) =
      board (.emitMarker (bootNext r d b) b) (cleared A (x+((w+1:Nat):ℤ))) B
        (x+((w+1:Nat):ℤ)) y := by
  let bs := C.encode (drainLetter b)
  let c (j : Nat) := board (if h:j<w+1 then .readBlock (.scan r d) ⟨j,h⟩ (recBits bs j)
      else .emitMarker (bootNext r d (decodedBit C (recBits bs j))) (decodedBit C (recBits bs j)))
    (cleared A (x+j)) B (x+j) y
  have E := linearSegment (deblockMachine C) c (w+1) ?_
  · simpa only [c,dite_eq_left (Nat.zero_lt_succ w),dite_eq_right (Nat.lt_irrefl _),slotZero,
      recBitsZero,recBitsFull,bs,decodedLetter,beginRead,Nat.cast_zero,add_zero] using E
  · intro j J
    have S : (c j).state=some (.readBlock (.scan r d) ⟨j,J⟩ (recBits bs j)) := by
      simp only [c,board,dite_eq_left J]
    rw [MultiTapeTM.step_of_state S,deblockMachine,MultiTapeTM.tr_ofTr]
    have HH : ((c j).workTapeSymbols 0).isSome=bs ⟨j,J⟩ := by
      change (cleared A (x+j) (x+j)).isSome=_
      rw [cleared,ite_eq_right (lt_irrefl _)]
      exact H ⟨j,J⟩
    simp only [deblockRow,HH,capture bs ⟨j,J⟩]
    apply Cfg.ext
    · simp [c,board,stepAction,atSlot]
    · rfl
    · funext i
      fin_cases i
      · change Function.update (cleared A (x+j)) (x+j) none=cleared A (x+((j+1:Nat):ℤ))
        rw [Nat.cast_succ,←add_assoc,clearNext]
      · rfl
    · funext i
      fin_cases i <;> simp [stepAction,c,board,Action.apply,add_assoc]
    · rfl

private def put (A : ℤ→Option Unit) (x : ℤ) : Option (Option Unit) → ℤ→Option Unit
  | none => A
  | some a => Function.update A x a

private theorem rowStep {n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (p q : DeblockControl w) (A B : ℤ→Option Unit) (x y : ℤ)
    (a b : Option (Option Unit)) (da db : SignType)
    (E : deblockRow C p ![A x,B y]=stepAction q a b da db) :
    (deblockMachine C).step (board p A B x y) = board q (put A x a) (put B y b) (x+da) (y+db) := by
  rw [MultiTapeTM.step_of_state rfl,deblockMachine,MultiTapeTM.tr_ofTr]
  change (deblockRow C p ![A x,B y]).apply _ = _
  rw [E]
  apply Cfg.ext
  · rfl
  · rfl
  · funext i
    fin_cases i
    · cases a <;> rfl
    · cases b <;> rfl
  · funext i; fin_cases i <;> rfl
  · rfl

private theorem overNil (B : ℤ→Option Unit) (y : ℤ) : over B y []=B := by
  funext z
  simp [over,show ¬(y≤z ∧ z<y) from by omega]

private theorem emitRun {n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (q : BootControl 0) (b : Bool) (A B : ℤ→Option Unit) (x y : ℤ) (p : List Bool) :
    (deblockMachine C).runFrom (board (.emitMarker q b) A (over B y p) x (y+p.length)) 2 =
      board (beginRead q) A (over B y (p++token b)) x (y+(p++token b).length) := by
  change (deblockMachine C).runFrom _ (1+1)=_
  rw [MultiTapeTM.runFrom_add]
  simp only [MultiTapeTM.runFrom_one]
  rw [rowStep C _ _ _ _ _ _ _ _ _ _ rfl]
  simp only [put,SignType.coe_zero,SignType.coe_one,add_zero]
  have F : Function.update (over B y p) (y+p.length) (some ()) = over B y (p++[true]) :=
    appendBit B y p true
  rw [F,show y+(p.length:ℤ)+1=y+((p++[true]).length:ℤ) by simp [add_assoc]]
  rw [rowStep C _ _ _ _ _ _ _ _ _ _ rfl]
  simp only [put,SignType.coe_zero,SignType.coe_one,add_zero,appendBit,token,List.append_assoc]
  congr 1
  simp [add_assoc]

private def blockAt (w j : Nat) : ℤ := (((j+1)*(w+1):Nat):ℤ)

private theorem nextBlockAt (w j : Nat) : blockAt w j+((w+1:Nat):ℤ)=blockAt w (j+1) := by
  simp only [blockAt,Nat.add_mul,Nat.one_mul,Nat.cast_add]

private def coded {n w : Nat} {Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (c : Cfg 2 (DrainSymbol n) Q []) := (blockImage C c).workTapes 1

private theorem codedDigit {n w : Nat} {Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (c : Cfg 2 (DrainSymbol n) Q []) (v : List Bool) (S : c.workTapes 1=drainTape false v)
    (j : Nat) (k : Fin (w+1)) :
    (coded C c (blockAt w j+(k.val:ℤ))).isSome=C.encode (drainLetter (v.getD j false)) k := by
  have H : (c.workTapes 1 (j+1:Nat))=drainLetter (v.getD j false) := by
    rw [S]
    simp [drainTape,show (j:ℤ)+1≠0 by omega]
  simp only [coded,blockAt,Nat.cast_mul]
  rw [blockImage_bit,H]
  cases C.encode (drainLetter (v.getD j false)) k <;> rfl

private theorem codedOutside {n w : Nat} {Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (c : Cfg 2 (DrainSymbol n) Q []) (v : List Bool) (S : c.workTapes 1=drainTape false v)
    (z : ℤ) (Z : z<blockAt w 0 ∨ blockAt w v.length≤z) : coded C c z=none := by
  have E (a : ℤ) (J : a<1 ∨ ((v.length+1:Nat):ℤ)≤a) : c.workTapes 1 a=none := by
    rw [S]
    rcases J with J|J
    · by_cases E : a=0 <;> simp [drainTape,E,show ¬0<a from by omega]
    · have P : 0<a := by omega
      have L : v.length≤a.toNat-1 := by omega
      simp only [drainTape,show a≠0 by omega,ite_false,P,ite_true,List.getD_eq_default v false L]
      rfl
  apply blockImage_shiftedSupport C c 1 1 ((v.length+1:Nat):ℤ) E z
  simpa only [blockAt,Nat.zero_add,Nat.one_mul,Nat.cast_mul,Nat.cast_one,one_mul] using Z

private theorem forward {n w : Nat} {Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (c : Cfg 2 (DrainSymbol n) Q []) (v : List Bool) (S : c.workTapes 1=drainTape false v)
    (B : ℤ→Option Unit) (y : ℤ)
    {q f : BootControl 0} {bs : List Bool} (P : BootRead q bs f) (p : List Bool) (E : v=p++bs) :
    (deblockMachine C).runFrom
        (board (beginRead q) (cleared (coded C c) (blockAt w p.length))
          (over B y (temp p)) (blockAt w p.length) (y+(temp p).length))
        (bs.length*((w+1)+2)) =
      board (beginRead f) (cleared (coded C c) (blockAt w (p++bs).length))
        (over B y (temp (p++bs))) (blockAt w (p++bs).length) (y+(temp (p++bs)).length) := by
  induction P generalizing p with
  | nil => simp only [List.append_nil,List.length_nil,zero_mul,MultiTapeTM.runFrom,Function.iterate_zero,id_eq]
  | cons r d b bs f P IH =>
    have H : v.getD p.length false=b := by rw [E]; simp
    have Step := readBlockRun (C:=C) (coded C c) (over B y (temp p)) (blockAt w p.length)
      (y+(temp p).length) r d b (fun j => by rw [←H]; exact codedDigit C c v S p.length j)
    simp only [nextBlockAt] at Step
    have Split : (b::bs).length*((w+1)+2)=(w+1)+(2+bs.length*((w+1)+2)) := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega
    rw [Split,MultiTapeTM.runFrom_add,Step,MultiTapeTM.runFrom_add,emitRun]
    have K : v=(p++[b])++bs := by simpa [List.append_assoc] using E
    have L : (p++[b]).length=p.length+1 := by simp
    rw [←tempAppend,←L,IH (p++[b]) K]
    simp [List.append_assoc]

private def strip (B : ℤ→Option Unit) (y : ℤ) (v : List Bool) := over B y (temp v++[false])

private theorem overAt (B : ℤ→Option Unit) (y : ℤ) (p : List Bool) (j : Nat) (H : j<p.length) :
    over B y p (y+(j:ℤ))=letter (p.getD j false) := by
  rw [over,ite_eq_left (by omega : y≤y+(j:ℤ) ∧ y+(j:ℤ)<y+p.length)]
  simp

private theorem tokenAt (v : List Bool) (j : Nat) (H : j<v.length) :
    (v.flatMap token).getD (2*j) false=true ∧
      (v.flatMap token).getD (2*j+1) false=v.getD j false := by
  induction v generalizing j with
  | nil => simp at H
  | cons b v IH =>
    cases j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j =>
      have K : j<v.length := by simpa using H
      simpa only [List.flatMap_cons,token,List.cons_append,List.nil_append,Nat.mul_succ,
        Nat.reduceAdd,List.getD_cons_succ,show 2*j+2+1=2*j+1+1+1 by omega] using IH j K

private theorem markerAt (B : ℤ→Option Unit) (y : ℤ) (v : List Bool) (j : Nat) (H : j<v.length) :
    strip B y v (y+2+2*j)=some () := by
  have E : 2+2*j<(temp v).length := by rw [tempLen]; omega
  rw [show y+2+2*(j:ℤ)=y+((2+2*j:Nat):ℤ) by push_cast; ring]
  rw [strip,overAt B y _ _ (by simp; omega),List.getD_append _ _ _ _ E]
  have F := (tokenAt v j H).1
  change letter (((false::false::v.flatMap token)).getD (2+2*j) false)=_
  rw [show 2+2*j=2*j+1+1 by omega,List.getD_cons_succ,List.getD_cons_succ,F]
  rfl

private theorem digitAt (B : ℤ→Option Unit) (y : ℤ) (v : List Bool) (j : Nat) (H : j<v.length) :
    strip B y v (y+2+2*j+1)=letter (v.getD j false) := by
  have E : 2+2*j+1<(temp v).length := by rw [tempLen]; omega
  rw [show y+2+2*(j:ℤ)+1=y+((2+2*j+1:Nat):ℤ) by push_cast; ring]
  rw [strip,overAt B y _ _ (by simp; omega),List.getD_append _ _ _ _ E]
  change letter (((false::false::v.flatMap token)).getD (2+2*j+1) false)=_
  rw [show 2+2*j+1=2*j+1+1+1 by omega,List.getD_cons_succ,List.getD_cons_succ,(tokenAt v j H).2]

private theorem leftFence (B : ℤ→Option Unit) (y : ℤ) (v : List Bool) : strip B y v y=none := by
  have K := overAt B y (temp v++[false]) 0 (by simp [temp])
  change over B y (temp v++[false]) (y+((0:Nat):ℤ))=none at K
  simpa only [strip,Nat.cast_zero,add_zero] using K

private theorem rightFence (B : ℤ→Option Unit) (y : ℤ) (v : List Bool) :
    strip B y v (y+2+2*v.length)=none := by
  rw [show y+2+2*(v.length:ℤ)=y+((temp v).length:ℤ) by rw [tempLen]; push_cast; ring]
  rw [strip,overAt B y _ _ (by simp)]
  simp [letter]

private def leftPhase {w : Nat} (mode : Bool) (j : Fin (w+1)) : DeblockControl w :=
  if mode then .home j else .shiftWide j

private def leftNext {w : Nat} (mode : Bool) : DeblockControl w :=
  if mode then .outHome else .backData true

private theorem leftRun {n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (mode : Bool) (A B : ℤ→Option Unit) (x y : ℤ) :
    (deblockMachine C).runFrom (board (leftPhase mode 0) A B x y) (w+1) =
      board (leftNext mode) A B (x-((w+1:Nat):ℤ)) y := by
  let c (r : Nat) : Cfg 2 Unit (DeblockControl w) [] := board (atSlot (leftPhase mode) (leftNext mode) r) A B (x-r) y
  have E := linearSegment (deblockMachine C) c (w+1) ?_
  · simpa only [c,atSlot,dite_eq_left (Nat.zero_lt_succ w),slotZero,dite_eq_right (Nat.lt_irrefl _),
      Nat.cast_zero,sub_zero] using E
  · intro j H
    have V : c (j+1)=board (atSlot (leftPhase mode) (leftNext mode) (j+1)) A B ((x-(j:ℤ))-1) y := by
      have K : x-((j+1:Nat):ℤ)=x-(j:ℤ)-1 := by omega
      simp only [c,K]
    rw [V]
    change (deblockMachine C).step (board (atSlot (leftPhase mode) (leftNext mode) j) A B (x-j) y)=_
    rw [atSlot,dite_eq_left H]
    cases mode <;> (rw [rowStep C _ _ _ _ _ _ _ _ _ _ rfl]; simp [leftNext,put,sub_eq_add_neg]; rfl)

private def stride (w : Nat) (wide : Bool) : Nat := if wide then w+1 else 1
private def backCost (w : Nat) (wide : Bool) : Nat := if wide then 2+(w+1) else 2

private theorem backOne {n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (wide : Bool)
    (A B : ℤ→Option Unit) (y x : ℤ) (v : List Bool) (j : Nat) (H : j<v.length) :
    (deblockMachine C).runFrom (board (.backData wide) A (strip B y v) x (y+2*(j+1)+1))
        (backCost w wide) =
      board (.backData wide) A (strip B y v) (x-(stride w wide:ℤ)) (y+2*j+1) := by
  let F := strip B y v
  have A₁ : (deblockMachine C).step (board (.backData wide) A F x (y+2*(j+1)+1)) =
      board (.backMarker wide) A F x (y+2+2*j) := by
    rw [rowStep C _ _ _ _ _ _ _ _ _ _ rfl]
    congr 1
    · exact add_zero x
    · change y+2*((j:ℤ)+1)+1+(-1)=y+2+2*j; ring
  have Mark : (F (y+2+2*j)).isSome=true := by simp [F,markerAt B y v j H]
  have A₂ :
      (deblockMachine C).step (board (.backMarker wide) A F x (y+2+2*j)) =
        if wide then board (.shiftWide 0) A F x (y+2*j+1)
        else board (.backData false) A F (x-1) (y+2*j+1) := by
    cases wide
    · have R := rowStep C (.backMarker false) (.backData false) A F x (y+2+2*j)
        none none (-1) (-1) (by simp [deblockRow,Mark])
      simpa only [put,SignType.coe_neg_one,sub_eq_add_neg,Bool.false_eq_true,ite_false,show y+2+2*(j:ℤ)+(-1)=y+2*j+1 by ring] using R
    · have R := rowStep C (.backMarker true) (.shiftWide 0) A F x (y+2+2*j)
        none none 0 (-1) (by simp [deblockRow,Mark])
      simpa only [put,SignType.coe_zero,SignType.coe_neg_one,add_zero,ite_true,
        show y+2+2*(j:ℤ)+(-1)=y+2*j+1 by ring] using R
  cases wide
  · change (deblockMachine C).runFrom (board (.backData false) A F x _) (1+1)=_
    rw [MultiTapeTM.runFrom_add]
    simp only [MultiTapeTM.runFrom_one,A₁,A₂]
    rfl
  · change (deblockMachine C).runFrom (board (.backData true) A F x _) (2+(w+1))=_
    rw [show 2+(w+1)=1+(1+(w+1)) by omega,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,A₁,
      MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,A₂]
    exact leftRun C false A F x (y+2*j+1)

private theorem backEnd {n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (wide : Bool)
    (A B : ℤ→Option Unit) (x y : ℤ) (v : List Bool) (k : Nat) (K : k≤v.length) :
    (deblockMachine C).runFrom
        (board (.backData wide) A (strip B y v) (x+(k:ℤ)*(stride w wide:ℤ)) (y+2*k+1))
        (k*backCost w wide+3) =
      board (if wide then .home 0 else .done) A (strip B y v) x (y+2) := by
  let F := strip B y v
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero]
    change (deblockMachine C).runFrom _ (1+(1+1))=_
    rw [MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one]
    have R := rowStep C (.backData wide) (.backMarker wide) A F x (y+1)
      none none 0 (-1) rfl
    simp only [put,SignType.coe_zero,SignType.coe_neg_one,add_zero,add_neg_cancel_right] at R
    rw [R,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one]
    have L := rowStep C (.backMarker wide) (.leaveFence wide) A F x y
      none none 0 1 (by simp [deblockRow,F,leftFence])
    simp only [put,SignType.coe_zero,SignType.coe_one,add_zero] at L
    simp only [MultiTapeTM.runFrom_one]
    rw [L,rowStep C _ _ _ _ _ _ _ _ _ _ rfl]
    simp [put,add_assoc,F]
  | succ k ih =>
    have H : k<v.length := by omega
    have Split : (k+1)*backCost w wide+3=backCost w wide+(k*backCost w wide+3) := by
      rw [Nat.add_mul,Nat.one_mul]; omega
    rw [Split,MultiTapeTM.runFrom_add]
    rw [show y+2*(((k+1:Nat):ℤ))+1=y+2*((k:ℤ)+1)+1 by push_cast; ring]
    rw [backOne C wide A B y _ v k H]
    have X : x+((k+1:Nat):ℤ)*(stride w wide:ℤ)-(stride w wide:ℤ)=x+(k:ℤ)*(stride w wide:ℤ) := by
      push_cast; ring
    rw [X]
    exact ih (by omega)

private theorem beginRun {n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (A B : ℤ→Option Unit) (x y : ℤ) :
    (deblockMachine C).runFrom (board .begin A B x y) 2 =
      board (beginRead (.scan 0 false)) A (over B y (temp [])) x (y+2) := by
  change (deblockMachine C).runFrom _ (1+1)=_
  rw [MultiTapeTM.runFrom_add]
  simp only [MultiTapeTM.runFrom_one]
  rw [rowStep C _ _ _ _ _ _ _ _ _ _ rfl]
  simp only [put,SignType.coe_zero,SignType.coe_one,add_zero]
  have F : Function.update B y none=over B y [false] := by
    simpa only [overNil,List.length_nil,Nat.cast_zero,add_zero,letter,List.nil_append] using
      appendBit B y [] false
  rw [F,rowStep C _ _ _ _ _ _ _ _ _ _ rfl]
  simp only [put,SignType.coe_zero,SignType.coe_one,add_zero]
  have E := appendBit B y [false] false
  simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.cast_one,letter] at E
  rw [E]
  congr 1
  ring

private theorem closeTemp {n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (A B : ℤ→Option Unit) (x y : ℤ) (v : List Bool) :
    (deblockMachine C).step (board (beginRead .fence) A (over B y (temp v))
        x (y+(temp v).length)) = board (.backData true) A (strip B y v) x (y+2*v.length+1) := by
  rw [rowStep C _ _ _ _ _ _ _ _ _ _ rfl]
  have E := appendBit B y (temp v) false
  simp only [put,SignType.coe_zero,SignType.coe_neg_one,add_zero,letter] at E ⊢
  rw [E,tempLen]
  congr 1
  push_cast
  ring

/-- The canonical ordinary binary answer, beginning at cell one. -/
def ordinaryDeblockWord (v : List Bool) (z : ℤ) : Option Unit :=
  if z=0 then none else if 0<z then letter (v.getD (z.toNat-1) false) else none

private theorem writtenRaw (v : List Bool) : over (fun _ => none) 1 v = ordinaryDeblockWord v := by
  unfold ordinaryDeblockWord
  funext z
  by_cases Z : z=0
  · subst z; rfl
  · by_cases Q : 0<z
    · have H : (1:ℤ)≤z := by omega
      have G : (z-1).toNat=z.toNat-1 := by omega
      by_cases W : z<1+v.length
      · simp [over,Z,Q,H,G,W]
      · have K : v.length≤z.toNat-1 := by omega
        simp only [over,H,W,true_and,ite_false,Z,Q,ite_true,List.getD_eq_default v false K]
        rfl
    · have H : ¬(1:ℤ)≤z := by omega
      simp [over,Z,Q,H]

private theorem outOne {n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (A B : ℤ→Option Unit)
    (y : ℤ) (v : List Bool) (j : Nat) (H : j<v.length) :
    (deblockMachine C).runFrom
        (board .outMarker (over A 1 (v.take j)) (strip B y v) (1+j) (y+2+2*j)) 2 =
      board .outMarker (over A 1 (v.take (j+1))) (strip B y v) (1+(j+1:Nat)) (y+2+2*(j+1)) := by
  let F := strip B y v
  have Mark : (F (y+2+2*j)).isSome=true := by simp [F,markerAt B y v j H]
  have A₁ := rowStep C .outMarker .outDigit (over A 1 (v.take j)) F (1+j) (y+2+2*j)
    none none 0 1 (by simp [deblockRow,Mark])
  have A₂ := rowStep C .outDigit .outMarker (over A 1 (v.take j)) F (1+j) (y+2+2*j+1)
    (some (letter (v.getD j false))) none 1 1 (by simp [deblockRow,F,digitAt B y v j H])
  change (deblockMachine C).runFrom _ (1+1)=_
  rw [MultiTapeTM.runFrom_add]

  simp only [MultiTapeTM.runFrom_one]
  change (deblockMachine C).step ((deblockMachine C).step
      (board .outMarker (over A 1 (v.take j)) F (1+j) (y+2+2*j))) = _
  rw [A₁]
  simp only [put,SignType.coe_zero,SignType.coe_one,add_zero]
  rw [A₂]
  simp only [put,SignType.coe_one]
  have J : (v.take j).length=j := by simp [Nat.min_eq_left H.le]
  have E : v.take (j+1)=v.take j++[v.getD j false] := by
    rw [List.take_succ_eq_append_getElem H]
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem H]
  rw [E,←appendBit A 1 (v.take j) (v.getD j false),J]
  congr 1; ring

private theorem outRun {n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (A B : ℤ→Option Unit)
    (y : ℤ) (v : List Bool) (j : Nat) (J : j≤v.length) :
    (deblockMachine C).runFrom (board .outMarker A (strip B y v) 1 (y+2)) (2*j) =
      board .outMarker (over A 1 (v.take j)) (strip B y v) (1+j) (y+2+2*j) := by
  induction j with
  | zero => simp [overNil,MultiTapeTM.runFrom]
  | succ j ih =>
    rw [Nat.mul_succ,MultiTapeTM.runFrom_add,ih (by omega),outOne C A B y v j (by omega)]
    push_cast
    rfl

private theorem outStop {n w : Nat} (C : BinaryCodec (DrainSymbol n) w) (A B : ℤ→Option Unit)
    (x y : ℤ) (v : List Bool) :
    (deblockMachine C).step (board .outMarker A (strip B y v) x (y+2+2*v.length)) =
      board (.backData false) A (strip B y v) x (y+2*v.length+1) := by
  have E := rowStep C .outMarker (.backData false) A (strip B y v) x (y+2+2*v.length)
    none none 0 (-1) (by simp [deblockRow,rightFence B y v])
  simpa only [put,SignType.coe_zero,SignType.coe_neg_one,add_zero,
    show y+2+2*(v.length:ℤ)+(-1)=y+2*v.length+1 by ring] using E

/-- Exact local charge: two opening writes, one source scan/erase and
temporary strip write, one wide return, one anchor return, one raw
emit, one narrow return and the true halt. -/
def deblockTime (w L : Nat) := L*(2*(w+1)+8)+(w+1)+12

def deblockStart {n w : Nat} {Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (c : Cfg 2 (DrainSymbol n) Q []) : Cfg 2 Unit (DeblockControl w) [] :=
  (reverseHeads (blockImage C c)).mapState (fun _ => some .begin)

private theorem localStop {n w : Nat} (C : BinaryCodec (DrainSymbol n) w)
    (A B : ℤ→Option Unit) (x y : ℤ) :
    (deblockMachine C).step (board .done A B x y) = (board (w:=w) .done A B x y).mapState (fun _ => none) := by
  rw [MultiTapeTM.step_of_state rfl,deblockMachine,MultiTapeTM.tr_ofTr]
  apply Cfg.ext
  · rfl
  · rfl
  · rfl
  · funext i; simp [deblockRow,Action.apply]
  · rfl

/-- The actual source blocks on physical A become the canonical raw
output at coordinate 1, with A blank everywhere else. The arbitrary
other tape is overwritten only on the explicit fenced local strip
starting at its *current* head. The diagnostic result is the real first
halt of the deblocker, not a readback oracle. -/
theorem mountedDeblock {n w : Nat} {Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (c : Cfg 2 (DrainSymbol n) Q []) (bits : List Bool) (S : c.workTapes 1=drainTape false (prepackedField bits))
    (At : c.workTapePos 1=1) :
    let v := prepackedField bits
    let d := deblockStart C c
    let B := d.workTapes 1
    let y := d.workTapePos 1
    let ticks := deblockTime w v.length
    (deblockMachine C).runFrom d ticks =
      (board (w:=w) .done (over (fun _ => none) 1 v) (strip B y v) 1 (y+2)).mapState (fun _ => none) ∧
    ∀ j<ticks, ((deblockMachine C).runFrom d j).state≠none := by
  intro v d B y ticks
  let A := coded C c
  let W := w+1
  let L := v.length
  have P : BootRead (.scan (0:Fin 1) false) v .fence := by
    simpa [bootWire,v] using bootWire_read (m:=0) 0 [bits] (by simp)
  have Ps : cleared A (blockAt w 0)=A := by
    funext z
    by_cases Z : z<blockAt w 0
    · rw [cleared,ite_eq_left Z]
      exact (codedOutside C c v S z (.inl Z)).symm
    · rw [cleared,ite_eq_right Z]
  have Pe : cleared A (blockAt w L)=fun _ => none := by
    funext z
    by_cases Z : z<blockAt w L
    · rw [cleared,ite_eq_left Z]
    · rw [cleared,ite_eq_right Z]
      exact codedOutside C c v S z (.inr (le_of_not_gt Z))
  have Ax : d.workTapePos 0=blockAt w 0 := by
    change c.workTapePos 1*((w+1:Nat):ℤ)+0=_
    simp [At,blockAt]
  have Start : d=board .begin A B (blockAt w 0) y := by
    apply Cfg.ext
    · rfl
    · rfl
    · funext i; fin_cases i <;> rfl
    · funext i
      fin_cases i
      · exact Ax
      · rfl
    · rfl
  have Begin := beginRun C A B (blockAt w 0) y
  have Y0 : y+2=y+((temp []).length:ℤ) := rfl
  rw [Y0,←Ps] at Begin
  have Scan : (deblockMachine C).runFrom
      (board (beginRead (.scan 0 false)) (cleared A (blockAt w 0)) (over B y (temp []))
        (blockAt w 0) (y+(temp []).length)) (L*(W+2)) =
      board (beginRead .fence) (fun _ => none) (over B y (temp v)) (blockAt w L) (y+(temp v).length) := by
    have F := forward C c v S B y P [] (List.nil_append v).symm
    simpa only [L,W,A,List.length_nil,List.nil_append,Pe] using F
  have Close := closeTemp C (fun _ => none) B (blockAt w L) y v
  have Wide := backEnd C true (fun _ => none) B (W:ℤ) y v L (by rfl)
  have X : blockAt w L=(W:ℤ)+(L:ℤ)*((stride w true:Nat):ℤ) := by
    simp only [blockAt,W,stride,ite_true,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring
  have Wider :
      (deblockMachine C).runFrom (board (.backData true) (fun _ => none) (strip B y v) (blockAt w L)
        (y+2*v.length+1)) (L*(W+2)+3) =
       board (.home 0) (fun _ => none) (strip B y v) (W:ℤ) (y+2) := by
    rw [X]
    have K : L*(W+2)+3=L*backCost w true+3 := by simp [backCost,W,add_comm]
    rw [K]
    exact Wide
  have Home : (deblockMachine C).runFrom (board (.home 0) (fun _ => none) (strip B y v) (W:ℤ) (y+2))
      W=board .outHome (fun _ => none) (strip B y v) 0 (y+2) := by
    simpa only [W,leftPhase,leftNext,ite_true,sub_self] using
      leftRun C true (fun _ => none) (strip B y v) (W:ℤ) (y+2)
  have HomeGate : (deblockMachine C).step (board .outHome (fun _ => none) (strip B y v) 0 (y+2)) =
      board .outMarker (fun _ => none) (strip B y v) 1 (y+2) := by
    simpa [put] using rowStep C .outHome .outMarker (fun _ => none) (strip B y v) 0 (y+2) none none 1 0 rfl
  have Emit : (deblockMachine C).runFrom (board .outMarker (fun _ => none) (strip B y v) 1 (y+2)) (2*L) =
      board .outMarker (over (fun _ => none) 1 v) (strip B y v) (1+L) (y+2+2*L) := by
    simpa only [L,List.take_length] using outRun C (fun _ => none) B y v L (by rfl)
  have EmitEnd := outStop C (over (fun _ => none) 1 v) B (1+L) y v
  have Narrow : (deblockMachine C).runFrom
      (board (.backData false) (over (fun _ => none) 1 v) (strip B y v) (1+L) (y+2*L+1))
        (2*L+3) = board .done (over (fun _ => none) 1 v) (strip B y v) 1 (y+2) := by
    simpa [stride,backCost,L,mul_comm] using backEnd C false (over (fun _ => none) 1 v) B 1 y v L (by rfl)
  let liveTicks := 2+(L*(W+2)+(1+(L*(W+2)+3+(W+(1+(2*L+(1+(2*L+3))))))))
  have Arr : (deblockMachine C).runFrom d liveTicks =
       board .done (over (fun _ => none) 1 v) (strip B y v) 1 (y+2) := by
    dsimp only [liveTicks]
    rw [Start,MultiTapeTM.runFrom_add,←Ps,Begin,MultiTapeTM.runFrom_add,Scan,
      MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,Close,MultiTapeTM.runFrom_add,Wider,
      MultiTapeTM.runFrom_add,Home,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,HomeGate,
      MultiTapeTM.runFrom_add,Emit,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,EmitEnd,Narrow]
  have Total : ticks=liveTicks+1 := by
    dsimp only [ticks,deblockTime,liveTicks,W,L]
    ring
  refine ⟨?_,?_⟩
  · rw [Total,MultiTapeTM.runFrom_add,MultiTapeTM.runFrom_one,Arr,localStop]
  · intro j J E
    rw [Total] at J
    have K := (deblockMachine C).runFrom_eq_of_halt d (by omega : j≤liveTicks) E
    rw [Arr] at K
    have F := congrArg Cfg.state K
    rw [E] at F
    cases F

private def beforeDeblock {R : Type} {w : Nat} (q : Option R) : Option (R ⊕ DeblockControl w) :=
  some (q.elim (.inr .begin) Sum.inl)

/-- The old true halt is redirected to a live decoder on the same
two heads. The original transition's actual writes and motions
are retained; no subsequent tape remount is inserted. -/
noncomputable def deblockAfter {n w : Nat} {R : Type} (C : BinaryCodec (DrainSymbol n) w)
    (M : MultiTapeTM 2 Unit R) : MultiTapeTM 2 Unit (R ⊕ DeblockControl w) :=
  MultiTapeTM.ofTr (.inl M.q₀) fun q s h =>
    match q with
    | .inl p =>
      let a := M.tr p s h
      ⟨a.inputTape,a.workTapes,a.output,beforeDeblock a.state⟩
    | .inr p =>
      let a := deblockRow C p h
      ⟨a.inputTape,a.workTapes,a.output,a.state.map Sum.inr⟩

private theorem beforeRun {n w : Nat} {R : Type} (C : BinaryCodec (DrainSymbol n) w)
    (M : MultiTapeTM 2 Unit R) (c : Cfg 2 Unit R []) (t : Nat)
    (L : ∀ j<t, (M.runFrom c j).state≠none) :
    (deblockAfter C M).runFrom (c.mapState beforeDeblock) t=(M.runFrom c t).mapState beforeDeblock := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [MultiTapeTM.runFrom_succ,ih (fun j H => L j (by omega)),MultiTapeTM.runFrom_succ]
    let s := M.runFrom c t
    obtain ⟨q,S⟩ := Option.ne_none_iff_exists'.1 (L t (Nat.lt_succ_self _))
    have R : (s.mapState (beforeDeblock (w:=w))).state=some (.inl q) := by
      change beforeDeblock (M.runFrom c t).state=_
      rw [S]
      rfl
    rw [MultiTapeTM.step_of_state R,MultiTapeTM.step_of_state S]
    simp only [deblockAfter,MultiTapeTM.tr_ofTr]
    rfl

private theorem afterRun {n w : Nat} {R : Type} (C : BinaryCodec (DrainSymbol n) w)
    (M : MultiTapeTM 2 Unit R) (c : Cfg 2 Unit (DeblockControl w) []) (t : Nat) :
    (deblockAfter C M).runFrom (c.mapState (Option.map Sum.inr)) t =
      ((deblockMachine C).runFrom c t).mapState (Option.map Sum.inr) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [MultiTapeTM.runFrom_succ,ih,MultiTapeTM.runFrom_succ]
    let s := (deblockMachine C).runFrom c t
    change (deblockAfter C M).step (s.mapState (Option.map Sum.inr)) =
      ((deblockMachine C).step s).mapState (Option.map Sum.inr)
    cases S : s.state with
    | none =>
      rw [MultiTapeTM.step_of_halt S,MultiTapeTM.step_of_halt (by simp [S])]
    | some q =>
      have P : (s.mapState (Option.map (Sum.inr : DeblockControl w → R ⊕ DeblockControl w))).state =
          some (.inr q) := by simp [S]
      rw [MultiTapeTM.step_of_state P,MultiTapeTM.step_of_state S]
      simp only [deblockAfter,deblockMachine,MultiTapeTM.tr_ofTr]
      rfl

theorem deblockAfter_finite {w : Nat} {R : Type} [Finite R] :
    Finite ((R ⊕ DeblockControl w) × (Fin 2 → Option Unit)) := inferInstance

theorem deblockAfter_ports {n w : Nat} {R : Type} (C : BinaryCodec (DrainSymbol n) w)
    (M : MultiTapeTM 2 Unit R)
    (Safe : ∀ q s h, (M.tr q s h).inputTape=0 ∧ (M.tr q s h).output=none)
    (q : R ⊕ DeblockControl w) (s : Option Unit) (h : Fin 2→Option Unit) :
    ((deblockAfter C M).tr q s h).inputTape=0 ∧ ((deblockAfter C M).tr q s h).output=none := by
  simp only [deblockAfter,MultiTapeTM.tr_ofTr]
  cases q with
  | inl p => exact Safe p s h
  | inr p =>
    cases p with
    | readBlock q j b => cases q <;> exact ⟨rfl,rfl⟩
    | backMarker wide =>
      cases wide <;> simp only [deblockRow,stepAction] <;> split <;> trivial
    | outMarker => simp only [deblockRow,stepAction]; split <;> trivial
    | _ => exact ⟨rfl,rfl⟩

/-- Connect the exact physical old first halt to the decoder and
retain a genuine first halt for the combined run. The old result
hypothesis specifies the full reached board, not newly mounted data. -/
theorem mountedDeblockAfter {n w : Nat} {R Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (M : MultiTapeTM 2 Unit R) (s : Cfg 2 Unit R []) (t : Nat)
    (c : Cfg 2 (DrainSymbol n) Q []) (bits : List Bool)
    (I : (M.runFrom s t)= (reverseHeads (blockImage C c)).mapState (fun _ => none))
    (L : ∀ j<t, (M.runFrom s j).state≠none)
    (S : c.workTapes 1=drainTape false (prepackedField bits)) (At : c.workTapePos 1=1) :
    let v := prepackedField bits
    let N := deblockAfter C M
    let start := s.mapState (beforeDeblock (w:=w))
    let clock := t+deblockTime w v.length
    let result := N.runFrom start clock
    result.state=none ∧ result.workTapePos 0=1 ∧ result.workTapes 0=ordinaryDeblockWord v ∧
    result.output=[] ∧ ∀ j<clock, (N.runFrom start j).state≠none := by
  intro v N start clock result
  let d := deblockStart C c
  obtain ⟨D,Live⟩ := mountedDeblock C c bits S At
  have E (u : Nat) : N.runFrom start (t+u)=
      ((deblockMachine C).runFrom d u).mapState (Option.map Sum.inr) := by
    rw [MultiTapeTM.runFrom_add,beforeRun C M s t L,I]
    exact afterRun C M d u
  have F : result = ((deblockMachine C).runFrom d (deblockTime w v.length)).mapState
      (Option.map Sum.inr) := E _
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [F,D]; rfl
  · rw [F,D]; rfl
  · rw [F,D]; exact writtenRaw v
  · rw [F,D]; rfl
  · intro j J
    let localTicks := deblockTime w v.length
    have P : 0<localTicks := by dsimp [localTicks,deblockTime]; omega
    have K : j≤t+(localTicks-1) := by change j<t+localTicks at J; omega
    have R : (N.runFrom start (t+(localTicks-1))).state≠none := by
      rw [E]
      have h : localTicks-1<localTicks := Nat.sub_lt P (by decide)
      have S := Live (localTicks-1) h
      intro G
      exact S (Option.map_eq_none_iff.1 G)
    intro H
    exact R (by rw [N.runFrom_eq_of_halt start K H]; exact H)

def deblockInitial {w : Nat} {R : Type} (s : Cfg 2 Unit R []) :
    Cfg 2 Unit (R ⊕ DeblockControl w) [] := s.mapState beforeDeblock

/-- Single paid physical computation from a literal escaped input to
ordinary output. Only the exact original *symbol* run is assumed; the
raw loading, binary transport, intercepted first halt and ordinary
output drain are all realised by this two-head controller. -/
theorem mountedRawThenDeblock {m n w : Nat} {Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (fields : List (List Bool)) (H : fields.length=m+1) (i o : Fin n)
    (M : FixedBitMultitape Q n) (q₀ : Q) (t : Nat) (bits : List Bool)
    (Done : let P := serialTwoTape m i o M q₀
      let c := P.runFrom (serialTwoTapeStart (bootWire fields)) t
      c.state=none ∧ c.workTapes 1=drainTape false (prepackedField bits) ∧ c.workTapePos 1=1)
    (Live : ∀ j<t, ((serialTwoTape m i o M q₀).runFrom (serialTwoTapeStart (bootWire fields)) j).state≠none) :
    let v := bootWire fields
    let P := binaryBlockMachine C (serialTwoTape m i o M q₀)
    let N := deblockAfter C (rawThenBinary m C (reverseTwoTape P))
    let start := deblockInitial (w:=w) ((rawBlockStart v).mapState (Option.map Sum.inl))
    let cost := 2*(v.length*(1+(w+1)))+2+1+t*(5*(w+1))+deblockTime w (prepackedField bits).length
    let result := N.runFrom start cost
    result.state=none ∧ result.workTapePos 0=1 ∧ result.workTapes 0=ordinaryDeblockWord (prepackedField bits) ∧
    result.output=[] ∧ ∀ j<cost, (N.runFrom start j).state≠none := by
  intro v P N start cost result
  let P₀ := serialTwoTape m i o M q₀
  let source := serialTwoTapeStart (m:=m) (n:=n) (Q:=Q) v
  let big := P₀.runFrom source t
  let old := rawThenBinary m C (reverseTwoTape P)
  let rawStart : Cfg 2 Unit (RawBlockControl m w ⊕ BinaryControl w (SerialTwoTapeControl m n Q)) [] :=
    (rawBlockStart v).mapState (Option.map Sum.inl)
  let a := 2*(v.length*(1+(w+1)))+2+1
  let u := t*(5*(w+1))
  obtain ⟨Halt,S,At⟩ := Done
  have B := binaryBlock_firstHalt C P₀ source t Halt Live
  have E (j : Nat) : old.runFrom rawStart (a+j) =
      (reverseHeads (P.runFrom (blockImage C source) j)).mapState (Option.map Sum.inr) :=
    mountedRawThenBinary C fields H i o M q₀ j
  have Inst : old.runFrom rawStart (a+u) = (reverseHeads (blockImage C big)).mapState (fun _ => none) := by
    rw [E]
    dsimp only [u,P,big]
    rw [binaryBlock_run]
    apply Cfg.ext <;> try rfl
    have H₀ : (P₀.runFrom source t).state=none := Halt
    simp only [Cfg.mapState_state,reverseHeads,blockImage,H₀,Option.map_none]
  have tpos : 0<t := by
    by_contra K
    have Z : t=0 := by omega
    change (P₀.runFrom source t).state=none at Halt
    rw [Z] at Halt
    change some _=none at Halt
    cases Halt
  have uPos : 0<u := Nat.mul_pos tpos (Nat.mul_pos (by decide : 0<5) (Nat.succ_pos w))
  have Earlier (j : Nat) (J : j<a+u) : (old.runFrom rawStart j).state≠none := by
    have last : (old.runFrom rawStart (a+(u-1))).state≠none := by
      rw [E]
      have G := B.2 (u-1) (Nat.sub_lt uPos (by decide : 0<1))
      intro K
      exact G (Option.map_eq_none_iff.1 K)
    intro K
    exact last (by rw [old.runFrom_eq_of_halt rawStart (by omega : j≤a+(u-1)) K]; exact K)
  exact mountedDeblockAfter C old rawStart (a+u) big bits Inst Earlier S At

theorem rawDeblock_finite {m n w : Nat} {Q : Type} (M : FixedBitMultitape Q n) :
    Finite (((RawBlockControl m w ⊕ BinaryControl w (SerialTwoTapeControl m n Q)) ⊕
      DeblockControl w) × (Fin 2 → Option Unit)) := by
  let : Finite Q := M.controlFinite
  infer_instance

theorem rawDeblock_ports {m n w : Nat} {Q : Type} (C : BinaryCodec (DrainSymbol n) w)
    (i o : Fin n) (M : FixedBitMultitape Q n) (q₀ : Q)
    (q : (RawBlockControl m w ⊕ BinaryControl w (SerialTwoTapeControl m n Q)) ⊕ DeblockControl w)
    (s : Option Unit) (h : Fin 2 → Option Unit) :
    let N := deblockAfter C (rawThenBinary m C (reverseTwoTape (binaryBlockMachine C (serialTwoTape m i o M q₀))))
    (N.tr q s h).inputTape=0 ∧ (N.tr q s h).output=none :=
  deblockAfter_ports C _ (rawSerialBinary_ports C i o M q₀) q s h

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
