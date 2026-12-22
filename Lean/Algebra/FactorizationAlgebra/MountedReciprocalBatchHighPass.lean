import FactorizationAlgebra.MountedReciprocalBatchHighSlot

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Proof-only reference: in each width-`2*w` slot, discard the low
half and append exactly `w` high-half bits, padding short input. -/
def reciprocalHighBlocks (w : Nat) : Nat → List Bool → List Bool
  | 0,_ => []
  | m+1,src =>
    (reciprocalBatchWindow (2*w) src 0).drop w ++ reciprocalHighBlocks w m (src.drop (2*w))

theorem reciprocalHighBlocks_length (w m : Nat) (src : List Bool) :
    (reciprocalHighBlocks w m src).length=m*w := by
  induction m generalizing src with
  | zero => simp only [reciprocalHighBlocks,List.length_nil,Nat.zero_mul]
  | succ m ih =>
    simp only [reciprocalHighBlocks,List.length_append,List.length_drop,reciprocalBatchWindow,
      paddedWindowLength,ih,Nat.succ_mul]
    omega

inductive ReciprocalHighPassPhase where
  | choose | slot | done | bad

structure ReciprocalHighPassBoard (k : Nat) (Lane : Type) where
  phase : ReciprocalHighPassPhase
  board : ReciprocalHighSlotBoard k Lane

private def highPassSlotDone {k : Nat} {Lane : Type} (s : ReciprocalHighSlotBoard k Lane) : Bool :=
  if s.high then (match s.phase with | .ready => true | _ => false) else false

private def highPassNext {k : Nat} {Lane : Type} [DecidableEq Lane]
    (count : Lane) (s : ReciprocalHighSlotBoard k Lane) : ReciprocalHighSlotBoard k Lane :=
  {s with high:=false,phase:=.skip,bank:=fun j =>
    if j=count then wordBitKeep (s.bank count) .right else s.bank j}

/-- The mounted count pair gates the next slot. Occupied true consumes
one request, occupied false rejects and physical blank ends the pass.
The destination is never rewound. No step inspects a list length. -/
def reciprocalHighPassTick {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane) :
    ReciprocalHighPassBoard k Lane → ReciprocalHighPassBoard k Lane × List Bool
  | ⟨.choose,s⟩ =>
    if (s.bank count false).current then
      if (s.bank count true).current then (⟨.slot,highPassNext count s⟩,[])
      else (⟨.bad,s⟩,[])
    else (⟨.done,s⟩,[])
  | ⟨.slot,s⟩ =>
    if highPassSlotDone s then (⟨.choose,s⟩,[])
    else let t := reciprocalHighSlotTick b s; (⟨.slot,t.1⟩,t.2)
  | s => (s,[])

theorem reciprocalHighPassBlank {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane) (s : ReciprocalHighSlotBoard k Lane)
    (C : (s.bank count false).current=false) :
    reciprocalHighPassTick b count ⟨.choose,s⟩=(⟨.done,s⟩,[]) := by
  simp only [reciprocalHighPassTick,C,Bool.false_eq_true,ite_false]

theorem reciprocalHighPassBadMark {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane) (s : ReciprocalHighSlotBoard k Lane)
    (C : (s.bank count false).current=true) (V : (s.bank count true).current=false) :
    reciprocalHighPassTick b count ⟨.choose,s⟩=(⟨.bad,s⟩,[]) := by
  simp only [reciprocalHighPassTick,C,V,Bool.false_eq_true,ite_true,ite_false]

private theorem highPassSlotIdle {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (s : ReciprocalHighSlotBoard k Lane) (Done : highPassSlotDone s=true) :
    reciprocalHighSlotTick b s=(s,[]) := by
  rcases s with ⟨h,p,bank,stack,depth⟩
  cases h <;> cases p <;> try contradiction
  have E : (fun j => if j=b 0 then bank (b 0) else
      if j=b 1 then bank (b 1) else if j=b 2 then bank (b 2) else bank j)=bank := by
    funext j
    split <;> rename_i A
    · rw [A]
    · split <;> rename_i B
      · rw [B]
      · split <;> rename_i C
        · rw [C]
        · rfl
  change ((⟨true,.ready,(fun j => if j=b 0 then bank (b 0) else
    if j=b 1 then bank (b 1) else if j=b 2 then bank (b 2) else bank j),stack,depth⟩ :
    ReciprocalHighSlotBoard k Lane),[])=(⟨true,.ready,bank,stack,depth⟩,[])
  rw [E]

private theorem highPassOne {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane)
    {s t : ReciprocalHighSlotBoard k Lane} {src ruler pre outPre : List Bool}
    (Q : ReciprocalHighSlotReceipt b src ruler pre outPre s t) :
    ChargedSegment (reciprocalHighPassTick b count) ⟨.slot,s⟩ ⟨.choose,t⟩ [] (6*ruler.length+8) := by
  obtain ⟨n,C,E⟩ := Q.physical
  have Z : highPassSlotDone t=true := by simp only [highPassSlotDone,Q.phase.1,Q.phase.2,ite_true]
  obtain ⟨j,J,R⟩ := toomChargedRoute (reciprocalHighSlotTick b) (reciprocalHighPassTick b count)
    highPassSlotDone (fun p => ⟨.slot,p⟩) (fun p => ⟨.choose,p⟩)
    (highPassSlotIdle b)
    (fun p H => by simp only [reciprocalHighPassTick,H,Bool.false_eq_true,ite_false])
    (fun p H => by simp only [reciprocalHighPassTick,H,ite_true]) E Z
  exact ⟨j,by omega,R⟩

private theorem highPassNextKeep {k : Nat} {Lane : Type} [DecidableEq Lane]
    (count : Lane) (s : ReciprocalHighSlotBoard k Lane) {j : Lane} (N : j≠count) :
    (highPassNext count s).bank j=s.bank j := by simp only [highPassNext,ite_eq_right N]

structure ReciprocalHighPassReceipt {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane) (m : Nat)
    (src ruler pre outPre countPre : List Bool) (start stop : ReciprocalHighSlotBoard k Lane) : Prop where
  physical : ChargedSegment (reciprocalHighPassTick b count) ⟨.choose,start⟩ ⟨.done,stop⟩ []
    (m*(6*ruler.length+9)+1)
  source : WordBitView (stop.bank (b 0))
    ⟨(src.take (m*(2*ruler.length))).reverse++pre,src.drop (m*(2*ruler.length))⟩
  rulerRestored : WordBitView (stop.bank (b 1)) ⟨[],ruler⟩
  compact : WordBitView (stop.bank (b 2)) ⟨(reciprocalHighBlocks ruler.length m src).reverse++outPre,[]⟩
  compactHistory : ∀ lane, (stop.bank (b 2) lane).left =
    (reciprocalHighBlocks ruler.length m src).reverse.map (fun x => wordBitCode x lane)++
      (start.bank (b 2) lane).left
  countDone : WordBitView (stop.bank count) ⟨List.replicate m true++countPre,[]⟩
  stack : stop.stack=start.stack
  depth : stop.depth=start.depth
  other : ∀ j, j≠count → (∀ i, j≠b i) → stop.bank j=start.bank j

set_option maxHeartbeats 1300000 in
/-- Finish the resident compact quotient pass on one physical board,
using one real occupied count marker before each slot and a final
blank test. Histories grow in place; only the slot ruler rewinds. -/
theorem mountedReciprocalHighPass {k : Nat} {Lane : Type} [DecidableEq Lane]
    (b : Fin 3 ↪ Lane) (count : Lane) (N : ∀ i, b i≠count)
    (m : Nat) (s : ReciprocalHighSlotBoard k Lane) (src ruler pre outPre countPre : List Bool)
    (P : WordBitView (s.bank (b 0)) ⟨pre,src⟩)
    (R : WordBitView (s.bank (b 1)) ⟨[],ruler⟩)
    (Q : WordBitView (s.bank (b 2)) ⟨outPre,[]⟩)
    (M : WordBitView (s.bank count) ⟨countPre,List.replicate m true⟩) :
    ∃ t, ReciprocalHighPassReceipt b count m src ruler pre outPre countPre s t := by
  induction m generalizing s src pre outPre countPre with
  | zero =>
    have End := reciprocalHighPassBlank b count s (M.current false)
    refine ⟨s,⟨⟨1,by omega,?_⟩,?_,R,?_,?_,M,rfl,rfl,fun _ _ _ => rfl⟩⟩
    · simp only [execute.eq_2,End,execute.eq_1,List.nil_append]
    · simpa only [Nat.zero_mul,List.take_zero,List.reverse_nil,List.nil_append,List.drop_zero] using P
    · simpa only [reciprocalHighBlocks,List.reverse_nil,List.nil_append] using Q
    · intro j
      simp only [reciprocalHighBlocks,List.reverse_nil,List.map_nil,List.nil_append]
  | succ m ih =>
    let s₁ := highPassNext count s
    have Hc : (s.bank count false).current=true := M.current false
    have Hd : (s.bank count true).current=true := M.current true
    have Go : ChargedSegment (reciprocalHighPassTick b count) ⟨.choose,s⟩ ⟨.slot,s₁⟩ [] 1 := by
      refine ⟨1,Nat.le_refl _,?_⟩
      simp only [execute.eq_2,reciprocalHighPassTick,Hc,Hd,ite_true,s₁,execute.eq_1,List.nil_append]
    have C₁ : WordBitView (s₁.bank count) ⟨true::countPre,List.replicate m true⟩ := by
      simpa only [s₁,highPassNext,ite_true] using
        wordBitView_gather (s.bank count) countPre (List.replicate m true) true M
    have P₁ := (highPassNextKeep count s (N 0)).symm ▸ P
    have R₁ := (highPassNextKeep count s (N 1)).symm ▸ R
    have Q₁ := (highPassNextKeep count s (N 2)).symm ▸ Q
    change WordBitView (s₁.bank (b 0)) ⟨pre,src⟩ at P₁
    change WordBitView (s₁.bank (b 1)) ⟨[],ruler⟩ at R₁
    change WordBitView (s₁.bank (b 2)) ⟨outPre,[]⟩ at Q₁
    obtain ⟨t₁,S⟩ := mountedReciprocalHighSlot b s₁ src ruler pre outPre rfl rfl P₁ R₁ Q₁
    have Run := highPassOne b count S
    have CT := (S.other count (fun i => (N i).symm)).symm ▸ C₁
    obtain ⟨t,F⟩ := ih t₁ _ _ _ _ S.source S.rulerRestored S.compact CT
    have C := (Go.join Run).join F.physical
    refine ⟨t,⟨?_,?_,F.rulerRestored,?_,?_,?_,F.stack.trans S.stack,F.depth.trans S.depth,?_⟩⟩
    · obtain ⟨n,B,Exec⟩ := C
      refine ⟨n,?_,by simpa only [List.nil_append] using Exec⟩
      rw [Nat.succ_mul]
      omega
    · have X := F.source
      rw [List.drop_drop] at X
      rw [Nat.succ_mul,Nat.add_comm (m*(2*ruler.length)),List.take_add,
        List.reverse_append,List.append_assoc]
      exact X
    · simpa only [reciprocalHighBlocks,List.reverse_append,List.append_assoc] using F.compact
    · intro j
      rw [reciprocalHighBlocks,List.reverse_append,List.map_append,List.append_assoc,
        F.compactHistory j,S.compactHistory j]
      rw [highPassNextKeep count s (N 2)]
    · simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using F.countDone
    · intro j J Not
      exact (F.other j J Not).trans ((S.other j Not).trans (highPassNextKeep count s J))

end PrimeFieldTapeLedger.ReducedAddTape
