import CSLibReciprocalTwoTape

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open Turing.MultiTapeTM.HennieStearns

structure BinaryCodec (Γ : Type) (w : Nat) where
  encode : Option Γ → Fin (w+1) → Bool
  decode : (Fin (w+1) → Bool) → Option Γ
  exact : ∀ a, decode (encode a) = a
  blank : encode none = fun _ => false

private def unaryBlock {Γ : Type} {s : Nat} (e : Γ ≃ Fin s) :
    Option Γ → Fin (s+1) → Bool
  | none => fun _ => false
  | some a => fun j => decide (j.val = (e a).val)

private theorem unaryBlock_injective {Γ : Type} {s : Nat} (e : Γ ≃ Fin s) :
    Function.Injective (unaryBlock e) := by
  intro a b E
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have F := congrFun E (e b).castSucc
      simp [unaryBlock] at F
  | some a =>
    have F := congrFun E (e a).castSucc
    cases b with
    | none => simp [unaryBlock] at F
    | some b =>
      have H : (e a).val=(e b).val := by simpa [unaryBlock] using F.symm
      exact congrArg some (e.injective (Fin.ext H))

/-- A fixed code, not an array of variable-size tape symbols. The code
for literal blank is all zeros. Decoding the complete block is only a
finite transition-table lookup on previously scanned bits. -/
noncomputable def standardBinaryCodec (Γ : Type) [Fintype Γ] : BinaryCodec Γ (Fintype.card Γ) :=
  let enc := unaryBlock (Fintype.equivFin Γ)
  ⟨enc,Function.invFun enc,(Function.leftInverse_invFun (f:=enc) (unaryBlock_injective _)),rfl⟩

abbrev BlockBits (w : Nat) := Fin 2 → Fin (w+1) → Bool
abbrev BlockBank (w : Nat) := Fin 2 → ℤ → Fin (w+1) → Bool

private def bitLetter (b : Bool) : Option Unit := if b then some () else none

private theorem bitLetter_seen (b : Bool) : (bitLetter b).isSome = b := by cases b <;> rfl

private def slot {w : Nat} (z : ℤ) : Fin (w+1) :=
  ⟨(z%(w+1:Nat)).toNat, by
    have H := Int.emod_lt_of_pos z (show (0:ℤ)<((w+1:Nat):ℤ) by omega)
    omega⟩

private def addr (w : Nat) (p : ℤ) (j : Nat) := p*((w+1:Nat):ℤ)+(j:ℤ)

private theorem block_addr (w : Nat) (p : ℤ) (j : Fin (w+1)) :
    addr w p j.val / ((w+1:Nat):ℤ)=p := by
  rw [addr,add_comm,Int.add_mul_ediv_right _ _ (by omega)]
  have Z : (j.val:ℤ) / ((w+1:Nat):ℤ)=0 := Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.isLt)
  rw [Z,zero_add]

private theorem slot_addr (w : Nat) (p : ℤ) (j : Fin (w+1)) :
    slot (w:=w) (addr w p j.val)=j := by
  apply Fin.ext
  change ((p*((w+1:Nat):ℤ)+(j.val:ℤ)) % ((w+1:Nat):ℤ)).toNat=j.val
  rw [Int.mul_add_emod_self_right,Int.emod_eq_of_lt (by omega) (by exact_mod_cast j.isLt),
    Int.toNat_natCast]

private theorem addr_slot {w : Nat} (z : ℤ) :
    addr w (z/((w+1:Nat):ℤ)) (slot (w:=w) z).val=z := by
  have P := Int.emod_nonneg z (by omega : ((w+1:Nat):ℤ)≠0)
  rw [addr,show ((slot (w:=w) z).val:ℤ)=z%((w+1:Nat):ℤ) from Int.toNat_of_nonneg P,
    Int.ediv_mul_add_emod]

private def paint {w : Nat} (B : BlockBank w) (i : Fin 2) (z : ℤ) : Option Unit :=
  bitLetter (B i (z/((w+1:Nat):ℤ)) (slot z))

private theorem paint_addr {w : Nat} (B : BlockBank w) (i : Fin 2) (p : ℤ) (j : Fin (w+1)) :
    paint B i (addr w p j.val)=bitLetter (B i p j) := by
  rw [paint,block_addr,slot_addr]

private structure Pending (w : Nat) (Q : Type) where
  bits : BlockBits w
  moves : Fin 2 → SignType
  next : Option Q

private instance {w : Nat} {Q : Type} [Finite Q] : Finite (Pending w Q) := by
  apply Finite.of_injective (fun a : Pending w Q => (a.bits,a.moves,a.next))
  intro a b E
  cases a; cases b; simp_all

private inductive Walk | returnHome | landFirst | landSecond
  deriving DecidableEq

private instance : Finite Walk :=
  .of_injective (fun p => match p with | .returnHome => (0 : Fin 3) | .landFirst => 1 | .landSecond => 2)
    (by intro a b E; cases a <;> cases b <;> first | rfl | contradiction)

inductive BinaryControl (w : Nat) (Q : Type)
  | readBlock (q : Q) (j : Fin (w+1)) (saved : BlockBits w)
  | walk (kind : Walk) (p : Pending w Q) (j : Fin (w+1))
  | rewriteBlock (p : Pending w Q) (j : Fin (w+1))

private def controlCode {w : Nat} {Q : Type} :
    BinaryControl w Q → (Q × Fin (w+1) × BlockBits w) ⊕
      (Walk × Pending w Q × Fin (w+1)) ⊕ (Pending w Q × Fin (w+1))
  | .readBlock q j b => .inl (q,j,b)
  | .walk kind p j => .inr (.inl (kind,p,j))
  | .rewriteBlock p j => .inr (.inr (p,j))

instance {w : Nat} {Q : Type} [Finite Q] : Finite (BinaryControl w Q) :=
  .of_injective controlCode (by intro x y E; cases x <;> cases y <;> simp_all [controlCode])

private def initialPhase {w : Nat} {Q : Type} (q : Q) : BinaryControl w Q :=
  .readBlock q 0 (fun _ _ => false)

private def atSlot {w : Nat} {R : Type} (f : Fin (w+1) → R) (rest : Option R) (j : Nat) :
    Option R :=
  if H : j<w+1 then some (f ⟨j,H⟩) else rest

private def capture {w : Nat} (b : BlockBits w) (j : Fin (w+1)) (h : Fin 2→Option Unit) :
    BlockBits w :=
  fun i k => if k=j then (h i).isSome else b i k

private noncomputable def issue {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q)
    (q : Q) (b : BlockBits w) : Pending w Q :=
  let a := M.tr q none (fun i => C.decode (b i))
  ⟨fun i => match (a.workTapes i).1 with | none => b i | some s => C.encode s,
    fun i => (a.workTapes i).2,a.state⟩

private def walkMove {w : Nat} {Q : Type} (p : Pending w Q) : Walk → Fin 2 → SignType
  | .returnHome, _ => -1
  | .landFirst, i => if p.moves i=1 then 0 else -1
  | .landSecond, i => if p.moves i= -1 then -1 else 0

private def walkNext {w : Nat} {Q : Type} (p : Pending w Q) : Walk → Option (BinaryControl w Q)
  | .returnHome => some (.rewriteBlock p 0)
  | .landFirst => some (.walk .landSecond p 0)
  | .landSecond => p.next.map initialPhase

/-- Literally two physical binary heads. A bounded read sweep remembers
the fixed block in finite control; three head-only walks and one
rewrite sweep finish the same macro-step. If the original row halts,
the final head move still happens before the binary controller halts. -/
noncomputable def binaryBlockRow {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q)
    (q : BinaryControl w Q) (h : Fin 2→Option Unit) : Action 2 Unit (BinaryControl w Q) :=
  match q with
  | .readBlock q j b =>
    let b' := capture b j h
    ⟨0,fun _ => (none,1),none,atSlot (.readBlock q · b') (some (.walk .returnHome (issue C M q b') 0)) (j.val+1)⟩
  | .walk kind p j =>
    ⟨0,fun i => (none,walkMove p kind i),none,atSlot (.walk kind p) (walkNext p kind) (j.val+1)⟩
  | .rewriteBlock p j =>
    ⟨0,fun i => (some (bitLetter (p.bits i j)),1),none,
      atSlot (.rewriteBlock p) (some (.walk .landFirst p 0)) (j.val+1)⟩

noncomputable def binaryBlockMachine {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q) :
    MultiTapeTM 2 Unit (BinaryControl w Q) :=
  MultiTapeTM.ofTr (initialPhase M.q₀) (fun q _ => binaryBlockRow C M q)

def blockImage {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (c : Cfg 2 Γ Q []) :
    Cfg 2 Unit (BinaryControl w Q) [] :=
  ⟨c.state.map initialPhase,0,paint (fun i z => C.encode (c.workTapes i z)),
    fun i => addr w (c.workTapePos i) 0,[]⟩

theorem binaryBlock_finite {w : Nat} {Q : Type} [Finite Q] :
    Finite (BinaryControl w Q × (Fin 2 → Option Unit)) := inferInstance

theorem reciprocalBinary_finite {n : Nat} {Q : Type} (M : FixedBitMultitape Q n) (m : Nat) :
    Finite (BinaryControl (Fintype.card (DrainSymbol n)) (SerialTwoTapeControl m n Q) ×
      (Fin 2 → Option Unit)) := by
  let : Finite Q := M.controlFinite
  infer_instance

theorem binaryBlock_ports {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q)
    (q : BinaryControl w Q) (inp : Option Unit) (h : Fin 2→Option Unit) :
    let a := (binaryBlockMachine C M).tr q inp h
    a = (binaryBlockMachine C M).tr q none h ∧ a.inputTape=0 ∧ a.output=none := by
  simp only [binaryBlockMachine,MultiTapeTM.tr_ofTr]
  cases q <;> simp [binaryBlockRow]

private def board {w : Nat} {Q : Type} (q : Option (BinaryControl w Q)) (T : Fin 2→ℤ→Option Unit)
    (g : Fin 2→ℤ) : Cfg 2 Unit (BinaryControl w Q) [] := ⟨q,0,T,g,[]⟩

private theorem linearSegment {Q : Type} (M : MultiTapeTM 2 Unit Q) (c : Nat → Cfg 2 Unit Q [])
    (n : Nat) (H : ∀ j<n, M.step (c j)=c (j+1)) : M.runFrom (c 0) n = c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MultiTapeTM.runFrom_succ,ih (fun j J => H j (by omega))]
    exact H n (by omega)

private def readPrefix {w : Nat} (B : BlockBank w) (p : Fin 2→ℤ) (r : Nat) : BlockBits w :=
  fun i j => if j.val<r then B i (p i) j else false

private theorem capturePrefix {w : Nat} (B : BlockBank w) (p : Fin 2→ℤ) (j : Fin (w+1)) :
    capture (readPrefix B p j.val) j (fun i => paint B i (addr w (p i) j.val)) =
      readPrefix B p (j.val+1) := by
  funext i k
  rw [capture,paint_addr,bitLetter_seen]
  by_cases E : k=j
  · subst k; simp [readPrefix]
  · have H : k.val≠j.val := fun F => E (Fin.ext F)
    have D : (k.val<j.val) = (k.val<j.val+1) := propext (by omega)
    simp only [E,ite_false,readPrefix,D]

private theorem readPrefix_end {w : Nat} (B : BlockBank w) (p : Fin 2→ℤ) :
    readPrefix B p (w+1)=fun i => B i (p i) := by
  funext i j
  simp [readPrefix,j.isLt]

private theorem zeroSlot (w : Nat) : (⟨0,Nat.zero_lt_succ w⟩ : Fin (w+1))=0 := by
  apply Fin.ext
  simp

private theorem readPrefix_zero {w : Nat} (B : BlockBank w) (p : Fin 2→ℤ) :
    readPrefix B p 0 = fun _ _ => false := by
  funext i j
  simp [readPrefix]

private theorem readSweep {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q)
    (q : Q) (B : BlockBank w) (p : Fin 2→ℤ) :
    (binaryBlockMachine C M).runFrom (board (some (initialPhase q)) (paint B) (fun i => addr w (p i) 0))
        (w+1) = board (some (.walk .returnHome (issue C M q (fun i => B i (p i))) 0))
          (paint B) (fun i => addr w (p i) (w+1)) := by
  let c (r : Nat) :=
    board (atSlot (fun j => .readBlock q j (readPrefix B p r))
      (some (.walk .returnHome (issue C M q (readPrefix B p r)) 0)) r)
        (paint B) (fun i => addr w (p i) r)
  have E := linearSegment (binaryBlockMachine C M) c (w+1) ?_
  · simpa only [c,atSlot,dite_eq_left (Nat.zero_lt_succ w),dite_eq_right (Nat.lt_irrefl _),readPrefix_end,initialPhase,readPrefix_zero,zeroSlot] using E
  · intro j H
    have S : (c j).state=some (.readBlock q ⟨j,H⟩ (readPrefix B p j)) := by
      simp only [c,board,atSlot,dite_eq_left H]
    rw [MultiTapeTM.step_of_state S,binaryBlockMachine,MultiTapeTM.tr_ofTr]
    have K : (c j).workTapeSymbols = fun i => paint B i (addr w (p i) j) := rfl
    simp only [binaryBlockRow,K]
    rw [capturePrefix B p ⟨j,H⟩]
    apply Cfg.ext
    · simp [c,board,Action.apply,atSlot]
    · rfl
    · rfl
    · funext i
      simp [c,board,Action.apply,addr,add_assoc]
    · rfl

private theorem walkPrefix {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q)
    (mode : Walk) (P : Pending w Q) (B : Fin 2 → ℤ → Option Unit) (p : Fin 2 → ℤ) (r : Nat) (R : r≤w+1) :
    (binaryBlockMachine C M).runFrom (board (some (.walk mode P 0)) B p) r =
      board (atSlot (.walk mode P) (walkNext P mode) r) B (fun i => p i+(r:ℤ)*(walkMove P mode i : ℤ)) := by
  let c (r : Nat) := board (atSlot (.walk mode P) (walkNext P mode) r) B
    (fun i => p i+(r:ℤ)*(walkMove P mode i : ℤ))
  have E := linearSegment (binaryBlockMachine C M) c r ?_
  · simpa only [c,atSlot,dite_eq_left (Nat.zero_lt_succ w),Nat.cast_zero,zero_mul,add_zero,zeroSlot] using E
  · intro j h
    have H : j<w+1 := by omega
    have S : (c j).state=some (.walk mode P ⟨j,H⟩) := by
      simp only [c,board,atSlot,dite_eq_left H]
    rw [MultiTapeTM.step_of_state S,binaryBlockMachine,MultiTapeTM.tr_ofTr]
    apply Cfg.ext
    · rfl
    · rfl
    · rfl
    · funext i
      simp only [binaryBlockRow,c,board,Action.apply,Nat.cast_succ,add_mul,one_mul,add_assoc]
    · rfl

private theorem walkSweep {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q)
    (mode : Walk) (P : Pending w Q) (B : Fin 2 → ℤ → Option Unit) (p : Fin 2 → ℤ) :
    (binaryBlockMachine C M).runFrom (board (some (.walk mode P 0)) B p) (w+1) =
      board (walkNext P mode) B (fun i => p i+((w+1:Nat):ℤ)*(walkMove P mode i : ℤ)) := by
  rw [walkPrefix C M mode P B p (w+1) le_rfl,atSlot,dite_eq_right (Nat.lt_irrefl _)]

private def plant {w : Nat} (B : BlockBank w) (p : Fin 2→ℤ) (u : BlockBits w) (r : Nat) :
    BlockBank w :=
  fun i z j => if z=p i ∧ j.val<r then u i j else B i z j

private theorem paintPlant {w : Nat} (B : BlockBank w) (p : Fin 2→ℤ) (u : BlockBits w)
    (i : Fin 2) (j : Fin (w+1)) :
    Function.update (paint (plant B p u j.val) i) (addr w (p i) j.val) (bitLetter (u i j)) =
      paint (plant B p u (j.val+1)) i := by
  funext z
  by_cases E : z=addr w (p i) j.val
  · rw [E,Function.update_self,paint_addr]
    simp [plant]
  · rw [Function.update_of_ne E]
    have K : ¬(z/((w+1:Nat):ℤ)=p i ∧ (slot (w:=w) z).val=j.val) := by
      intro A
      exact E (by rw [←addr_slot (w:=w) z,A.1,A.2])
    have Z : (z/((w+1:Nat):ℤ)=p i ∧ (slot (w:=w) z).val<j.val) =
        (z/((w+1:Nat):ℤ)=p i ∧ (slot (w:=w) z).val<j.val+1) := propext (by omega)
    simp only [paint,plant,Z]

private theorem plant_zero {w : Nat} (B : BlockBank w) (p : Fin 2→ℤ) (u : BlockBits w) :
    plant B p u 0 = B := by
  funext i z j
  simp [plant]

private theorem writeSweep {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q)
    (P : Pending w Q) (B : BlockBank w) (p : Fin 2→ℤ) :
    (binaryBlockMachine C M).runFrom
        (board (some (.rewriteBlock P 0)) (paint B) fun i => addr w (p i) 0) (w+1) =
      board (some (.walk .landFirst P 0)) (paint (plant B p P.bits (w+1)))
        (fun i => addr w (p i) (w+1)) := by
  let c (r : Nat) := board (atSlot (.rewriteBlock P) (some (.walk .landFirst P 0)) r)
    (paint (plant B p P.bits r)) (fun i => addr w (p i) r)
  have E := linearSegment (binaryBlockMachine C M) c (w+1) ?_
  · simpa only [c,atSlot,dite_eq_left (Nat.zero_lt_succ w),dite_eq_right (Nat.lt_irrefl _),
      plant_zero,zeroSlot] using E
  · intro j H
    have S : (c j).state=some (.rewriteBlock P ⟨j,H⟩) := by
      simp only [c,board,atSlot,dite_eq_left H]
    rw [MultiTapeTM.step_of_state S,binaryBlockMachine,MultiTapeTM.tr_ofTr]
    apply Cfg.ext
    · rfl
    · rfl
    · funext i
      exact paintPlant B p P.bits i ⟨j,H⟩
    · funext i
      simp [binaryBlockRow,c,board,Action.apply,addr,add_assoc]
    · rfl

private theorem homeAddress {w : Nat} {Q : Type} (P : Pending w Q) (p : Fin 2→ℤ) :
    (fun i => addr w (p i) (w+1)+((w+1:Nat):ℤ)*(walkMove P .returnHome i : ℤ)) =
      fun i => addr w (p i) 0 := by
  funext i
  simp [addr,walkMove]; omega

private theorem landedAddress {w : Nat} {Q : Type} (P : Pending w Q) (p : Fin 2→ℤ) :
    (fun i => addr w (p i) (w+1)+((w+1:Nat):ℤ)*(walkMove P .landFirst i : ℤ)+
        ((w+1:Nat):ℤ)*(walkMove P .landSecond i : ℤ)) =
      fun i => addr w (p i+(P.moves i : ℤ)) 0 := by
  funext i
  cases E : P.moves i <;> simp [addr,walkMove,E] <;> ring

/-- One complete symbol step is a prescribed sequence of 5*(w+1)
paid binary steps on the same two heads. Every intermediate read/write
is a literal bit action. Only macro boundary tapes must be correctly
block-encoded. -/
theorem binaryBlock_step {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q)
    (c : Cfg 2 Γ Q []) (q : Q) (L : c.state=some q) :
    (binaryBlockMachine C M).runFrom (blockImage C c) (5*(w+1)) =
      blockImage C (M.step c) := by
  let p := c.workTapePos
  let B : BlockBank w := fun i z => C.encode (c.workTapes i z)
  let a := M.tr q none c.workTapeSymbols
  let P := issue C M q (fun i => B i (p i))
  have I : c.inputSymbol=none :=
    inputSymbol_eq_none_of_boundary (by have := c.inputPos.isLt; simp at this; simp; omega)
  have Decode : (fun i => C.decode (B i (p i)))=c.workTapeSymbols := by
    funext i
    exact C.exact _
  have Pnext : P.next=a.state := by
    dsimp only [P,issue,a]
    rw [Decode]
  have Pmove : P.moves=fun i => (a.workTapes i).2 := by
    dsimp only [P,issue,a]
    rw [Decode]
  have Layer : plant B p P.bits (w+1) = fun i z => C.encode ((M.step c).workTapes i z) := by
    funext i z j
    rw [MultiTapeTM.step_of_state L,I]
    change plant B p P.bits (w+1) i z j = C.encode ((a.apply c).workTapes i z) j
    have F : P.bits i = match (a.workTapes i).1 with | none => B i (p i) | some x => C.encode x := by
      dsimp only [P,issue,a]
      rw [Decode]
    simp only [plant,j.isLt,and_true,F,Action.apply]
    cases W : (a.workTapes i).1 with
    | none => split <;> simp_all [B,p]
    | some x =>
      by_cases Z : z=p i
      · subst z; simp [p]
      · simp [Z,B,p]
  have Start : blockImage C c = board (some (initialPhase q)) (paint B) (fun i => addr w (p i) 0) := by
    simp only [blockImage,L,Option.map_some]; rfl
  have Five : 5*(w+1) = (w+1)+((w+1)+((w+1)+((w+1)+(w+1)))) := by omega
  rw [Five,Start,MultiTapeTM.runFrom_add,readSweep,MultiTapeTM.runFrom_add,walkSweep,homeAddress,
    walkNext,MultiTapeTM.runFrom_add,writeSweep,MultiTapeTM.runFrom_add,walkSweep,walkNext,walkSweep,walkNext]
  rw [landedAddress P p,Layer]
  change board (P.next.map initialPhase) _ _ = _
  rw [Pnext,Pmove,MultiTapeTM.step_of_state L,I]
  rfl

/-- The enlarged-symbol run is simulated on the binary tape pair
without an extra physical tape or an input-dependent macro cost. -/
theorem binaryBlock_run {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q)
    (c : Cfg 2 Γ Q []) (T : Nat) :
    (binaryBlockMachine C M).runFrom (blockImage C c) (T*(5*(w+1))) =
      blockImage C (M.runFrom c T) := by
  induction T with
  | zero => simp only [zero_mul]; rfl
  | succ T ih =>
    rw [Nat.succ_mul,MultiTapeTM.runFrom_add,ih,MultiTapeTM.runFrom_succ]
    cases H : (M.runFrom c T).state with
    | none =>
      rw [MultiTapeTM.step_of_halt H]
      have h : (blockImage C (M.runFrom c T)).state=none := by simp [blockImage,H]
      exact (binaryBlockMachine C M).runFrom_eq_of_halt _ (Nat.zero_le _) h
    | some q => exact binaryBlock_step C M _ q H


private theorem finalMicroLive {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q)
    (c : Cfg 2 Γ Q []) (q : Q) (L : c.state=some q) :
    ((binaryBlockMachine C M).runFrom (blockImage C c) (5*(w+1)-1)).state≠none := by
  let p := c.workTapePos
  let B : BlockBank w := fun i z => C.encode (c.workTapes i z)
  have Start : blockImage C c = board (some (initialPhase q)) (paint B) (fun i => addr w (p i) 0) := by
    simp only [blockImage,L,Option.map_some]; rfl
  have K : 5*(w+1)-1 = (w+1)+((w+1)+((w+1)+((w+1)+w))) := by omega
  rw [K,Start,MultiTapeTM.runFrom_add,readSweep,MultiTapeTM.runFrom_add,walkSweep,homeAddress,walkNext,
    MultiTapeTM.runFrom_add,writeSweep,MultiTapeTM.runFrom_add,walkSweep,walkNext,walkPrefix _ _ _ _ _ _ _ (by omega)]
  simp [board,atSlot]

/-- A genuine first halt transfers to the last microtick of its exact
final macro, not just to an upper bound or a live ready state. -/
theorem binaryBlock_firstHalt {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (M : MultiTapeTM 2 Γ Q)
    (c : Cfg 2 Γ Q []) (T : Nat) (H : (M.runFrom c T).state=none)
    (L : ∀ t<T, (M.runFrom c t).state≠none) :
    ((binaryBlockMachine C M).runFrom (blockImage C c) (T*(5*(w+1)))).state=none ∧
      ∀ j<T*(5*(w+1)), ((binaryBlockMachine C M).runFrom (blockImage C c) j).state≠none := by
  refine ⟨?_,?_⟩
  · rw [binaryBlock_run]
    change (Option.map initialPhase (M.runFrom c T).state)=none
    rw [H]
    rfl
  · intro j J
    cases T with
    | zero => simp at J
    | succ t =>
      let N := binaryBlockMachine C M
      let S := blockImage C c
      let K := 5*(w+1)
      change j<(t+1)*K at J
      have P : 0<K := by dsimp [K]; omega
      have le : j≤t*K+(K-1) := by rw [Nat.succ_mul] at J; omega
      obtain ⟨q,Q⟩ := Option.ne_none_iff_exists'.1 (L t (Nat.lt_succ_self _))
      have Live : (N.runFrom S (t*K+(K-1))).state≠none := by
        dsimp only [N,S,K]
        rw [MultiTapeTM.runFrom_add,binaryBlock_run]
        exact finalMicroLive C M _ q Q
      intro A
      exact Live (by rw [N.runFrom_eq_of_halt S le A]; exact A)

/-- Decoding the physical block at any signed cell coordinate recovers
the literal source tape symbol, not just its under-head observation. -/
theorem binaryBlock_symbol {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (c : Cfg 2 Γ Q [])
    (i : Fin 2) (z : ℤ) :
    C.decode (fun j => ((blockImage C c).workTapes i (z*((w+1:Nat):ℤ)+(j.val:ℤ))).isSome) =
      c.workTapes i z := by
  have E : (fun j : Fin (w+1) =>
      ((blockImage C c).workTapes i (z*((w+1:Nat):ℤ)+(j.val:ℤ))).isSome) =
      C.encode (c.workTapes i z) := by
    funext j
    change (paint (fun k a => C.encode (c.workTapes k a)) i (addr w z j.val)).isSome = _
    rw [paint_addr,bitLetter_seen]
  rw [E,C.exact]

theorem binaryBlock_blank {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (c : Cfg 2 Γ Q [])
    (i : Fin 2) (B : c.workTapes i=fun _ => none) :
    (blockImage C c).workTapes i=fun _ => none := by
  funext z
  change bitLetter (C.encode (c.workTapes i (z/((w+1:Nat):ℤ))) (slot z)) = none
  rw [B,C.blank]
  rfl

/-- Bit-level address form of the macro representation used by the
physical loader. Unlike decoding agreement it identifies each bit. -/
theorem blockImage_bit {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (c : Cfg 2 Γ Q [])
    (i : Fin 2) (z : ℤ) (j : Fin (w+1)) :
    (blockImage C c).workTapes i (z*((w+1:Nat):ℤ)+(j.val:ℤ)) =
      (if C.encode (c.workTapes i z) j then some () else none) := by
  change paint (fun k a => C.encode (c.workTapes k a)) i (addr w z j.val) = _
  exact paint_addr _ _ _ _

/-- Blank source cells outside the finite input interval remain
literally blank outside the multiplied binary interval. -/
theorem blockImage_support {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w) (c : Cfg 2 Γ Q [])
    (i : Fin 2) (L : Nat) (B : ∀ z, z<0 ∨ (L:ℤ)≤z → c.workTapes i z=none)
    (z : ℤ) (Z : z<0 ∨ ((L:ℤ)*((w+1:Nat):ℤ))≤z) :
    (blockImage C c).workTapes i z=none := by
  have P : 0<((w+1:Nat):ℤ) := by omega
  have E : z/((w+1:Nat):ℤ)<0 ∨ (L:ℤ)≤z/((w+1:Nat):ℤ) := by
    rcases Z with Z|Z
    · left
      apply lt_of_not_ge
      intro N
      have K := (Int.le_ediv_iff_mul_le P).1 N
      omega
    · exact Or.inr ((Int.le_ediv_iff_mul_le P).2 Z)
  change bitLetter (C.encode (c.workTapes i (z/((w+1:Nat):ℤ))) (slot z)) = none
  rw [B _ E,C.blank]
  rfl

/-- The compiler also preserves support in a shifted source interval.
This is used for the real output word starting at logical cell one. -/
theorem blockImage_shiftedSupport {w : Nat} {Γ Q : Type} (C : BinaryCodec Γ w)
    (c : Cfg 2 Γ Q []) (i : Fin 2) (lo hi : ℤ)
    (B : ∀ z, z<lo ∨ hi≤z → c.workTapes i z=none)
    (z : ℤ) (Z : z<lo*((w+1:Nat):ℤ) ∨ hi*((w+1:Nat):ℤ)≤z) :
    (blockImage C c).workTapes i z=none := by
  have P : 0<((w+1:Nat):ℤ) := by omega
  have H : z/((w+1:Nat):ℤ)<lo ∨ hi≤z/((w+1:Nat):ℤ) := by
    rcases Z with Z|Z
    · exact Or.inl (lt_of_not_ge (fun E => (not_le_of_gt Z) ((Int.le_ediv_iff_mul_le P).1 E)))
    · exact Or.inr ((Int.le_ediv_iff_mul_le P).2 Z)
  change bitLetter (C.encode (c.workTapes i (z/((w+1:Nat):ℤ))) (slot z)) = none
  rw [B _ H,C.blank]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
