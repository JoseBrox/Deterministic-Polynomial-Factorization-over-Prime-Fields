import FactorizationAlgebra.MountedToomFixedSchedule
import PrimeFieldFactorization.ConductorRemainderTape

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

open Turing
open ConductorRemainderTape (Class)
abbrev QuotientMode := ConductorRemainderTape.Mode
open ConductorRemainderTape.Quotient (Work drive)

/-- Synchronized, static input and column tracks, and two original
quotient destinations. Every ordinary false digit has an occupied track. -/
abbrev QuotientAddr := (Bool ⊕ Fin 8) ⊕ (Bool × Bool)

def quotientNumber : Fin 14 ≃ QuotientAddr :=
  ((Equiv.sumCongr
    ((Equiv.sumCongr finTwoEquiv.symm (Equiv.refl (Fin 8))).trans finSumFinEquiv)
    ((Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv)).trans
    finSumFinEquiv).symm

private def columnBits : Option Cell → Fin 8 → Bool
  | none => fun _ => false
  | some .start => ![true,false,false,false,false,false,false,false]
  | some .stop => ![false,true,false,false,false,false,false,false]
  | some (.raw d) => ![true,true,false,d.x,d.y,d.p,false,false]
  | some (.done d) => ![false,false,true,d.original.x,d.original.y,d.original.p,d.sum,d.diff]

private def readColumn (rd : Fin 8 → Bool) : Option Cell :=
  let d : Digit := ⟨rd 3,rd 4,rd 5⟩
  if rd 2 then some (.done ⟨d,rd 6,rd 7⟩)
  else if rd 0 && rd 1 then some (.raw d)
  else if rd 0 then some .start
  else if rd 1 then some .stop
  else none

private theorem readColumn_bits (c : Option Cell) : readColumn (columnBits c)=c := by
  rcases c with _|(_|_|d|d) <;> rfl

private def workColumn (l r : List Cell) (j : Fin 8) : ContinuationBitTape :=
  ⟨l.map (fun x => columnBits (some x) j),columnBits r.head? j,
    r.tail.map (fun x => columnBits (some x) j)⟩

private def quotientSnapshot (s : Work) : QuotientAddr → ContinuationBitTape
  | .inl (.inl i) => wordBitMount ⟨s.qPast,s.core.input⟩ i
  | .inl (.inr i) => workColumn s.core.left s.core.right i
  | .inr (false,i) => wordBitMount ⟨s.expLeft,[]⟩ i
  | .inr (true,i) => wordBitMount ⟨s.expRight,[]⟩ i

/-- Proof-side representation at the actual cursors, not a row of the
machine. The machine never applies this map to a tape at runtime. -/
def quotientConfig (s : Work) : FixedBitMultitape.Config QuotientMode 14 :=
  (s.core.mode,fun i => toomStandardBitTape (quotientSnapshot s (quotientNumber i)))

private def quotientClassCode : Class → Fin 3
  | .zero => 0
  | .one => 1
  | .other => 2

private theorem quotientModeFinite : Finite QuotientMode := by
  let code : QuotientMode → (Fin 3 ⊕ (Bool × Bool)) ⊕ ((Bool × Fin 3) ⊕ (Fin 3 ⊕ Unit))
    | .ready f => .inl (.inl (quotientClassCode f))
    | .scan a b => .inl (.inr (a,b))
    | .back a f => .inr (.inl (a,quotientClassCode f))
    | .done f => .inr (.inr (.inl (quotientClassCode f)))
    | .bad => .inr (.inr (.inr ()))
  let c : Fin 3 → Class := fun i => if i=0 then .zero else if i=1 then .one else .other
  let decode : (Fin 3 ⊕ (Bool × Bool)) ⊕ ((Bool × Fin 3) ⊕ (Fin 3 ⊕ Unit)) → QuotientMode
    | .inl (.inl i) => .ready (c i)
    | .inl (.inr (a,b)) => .scan a b
    | .inr (.inl (a,i)) => .back a (c i)
    | .inr (.inr (.inl i)) => .done (c i)
    | .inr (.inr (.inr _)) => .bad
  have H : Function.LeftInverse decode code := by
    intro x
    cases x with
    | ready f => cases f <;> rfl
    | scan a b => rfl
    | back a f => cases f <;> rfl
    | done f => cases f <;> rfl
    | bad => rfl
  exact Finite.of_injective code H.injective

private inductive QuotientAction where
  | stay | take | scan (d : PairBit) | choose (b : Bool) | writeback (d : Digit) | home

private def quotientPlan : QuotientMode → Option Bool → Option Cell → Option (QuotientMode × QuotientAction)
  | .ready f,none,_ => some (.done f,.stay)
  | .ready _,some b,_ => some (.scan b false,.take)
  | .scan c b,_,some (.raw d) =>
    let z := addColumn ⟨d.x,d.x,d.p⟩ c b
    some (.scan z.2.1 z.2.2,.scan z.1)
  | .scan c b,_,some .stop =>
    let u := chooseDiff c b
    some (.back u .zero,.choose u)
  | .back u f,_,some (.done d) =>
    let z := selected u d
    some (.back u (ConductorRemainderTape.push z f),.writeback ⟨z,z,d.original.p⟩)
  | .back _ f,_,some .start => some (.ready f,.home)
  | .done _,_,_ | .bad,_,_ => none
  | _,_,_ => some (.bad,.stay)

private def quotientRow (rd : QuotientAddr → Bool) :
    QuotientAction → QuotientAddr → Option (Bool × ContinuationBitMove)
  | .take,j@(.inl (.inl _)) => some (rd j,.right)
  | .scan d,.inl (.inr j) => some (columnBits (some (.done d)) j,.right)
  | .choose _,j@(.inl (.inr _)) => some (rd j,.left)
  | .choose b,.inr (_,j) => some (wordBitCode b j,.right)
  | .writeback d,.inl (.inr j) => some (columnBits (some (.raw d)) j,.left)
  | .home,j@(.inl (.inr _)) => some (rd j,.right)
  | _,_ => none

private def quotientDirection : ContinuationBitMove → Option Dir
  | .stay => none
  | .left => some .left
  | .right => some .right

private def quotientInstruction (b : Bool) :
    Option (Bool × ContinuationBitMove) → Bool × Option Dir
  | none => (b,none)
  | some (w,d) => (w,quotientDirection d)

/-- One ordinary numbered Boolean row per existing good drive step.
Only scanned bits and the original finite carry/borrow mode are read. -/
def quotientFixedMachine : FixedBitMultitape QuotientMode 14 where
  controlFinite := quotientModeFinite
  transition mode heads :=
    let rd := fun j => heads (quotientNumber.symm j)
    let input := if rd (.inl (.inl false)) then some (rd (.inl (.inl true))) else none
    let cell := readColumn (fun j => rd (.inl (.inr j)))
    (quotientPlan mode input cell).map fun (q,a) =>
      (q,fun i => quotientInstruction (heads i) (quotientRow rd a (quotientNumber i)))

private def snapshotStep (t : ContinuationBitTape) :
    Option (Bool × ContinuationBitMove) → ContinuationBitTape
  | none => t
  | some (b,d) => continuationBitStep t b d

private theorem instruction_eq (t : ContinuationBitTape) (a : Option (Bool × ContinuationBitMove)) :
    let row := quotientInstruction t.current a
    (match row.2 with
      | none => (toomStandardBitTape t).write row.1
      | some d => ((toomStandardBitTape t).write row.1).move d)=toomStandardBitTape (snapshotStep t a) := by
  rcases a with _|⟨b,d⟩
  · change (toomStandardBitTape t).write t.current=toomStandardBitTape t
    exact Tape.write_self (toomStandardBitTape t)
  · cases d
    · exact toomStandardBitInstruction_eq t b .left
    · exact toomStandardBitInstruction_eq t b .stay
    · exact toomStandardBitInstruction_eq t b .right

private def quotientHeads (s : Work) (j : QuotientAddr) := (quotientSnapshot s j).current

private theorem inputSymbol (s : Work) :
    (if quotientHeads s (.inl (.inl false)) then some (quotientHeads s (.inl (.inl true))) else none)=s.core.input.head? := by
  rcases s with ⟨⟨m,bs,l,r⟩,q,x,y⟩
  cases bs <;> rfl

private theorem columnSymbol (s : Work) :
    readColumn (fun j => quotientHeads s (.inl (.inr j)))=s.core.right.head? :=
  readColumn_bits _

private theorem quotientAdvancePlan (s : Work) :
    quotientFixedMachine.advance (quotientConfig s)=
      ((quotientPlan s.core.mode s.core.input.head? s.core.right.head?).map fun (q,a) =>
        (q,fun i => toomStandardBitTape (snapshotStep (quotientSnapshot s (quotientNumber i))
          (quotientRow (quotientHeads s) a (quotientNumber i))))).getD (quotientConfig s) := by
  unfold FixedBitMultitape.advance FixedBitMultitape.step quotientFixedMachine
  change (((quotientPlan s.core.mode _ _).map _).map _).getD _=_
  have Heads (j : QuotientAddr) :
      ((quotientConfig s).2 (quotientNumber.symm j)).head=quotientHeads s j := by
    simp only [quotientConfig,Equiv.apply_symm_apply,quotientHeads,toomStandardBitTape]
  simp only [Heads,inputSymbol,columnSymbol]
  cases E : quotientPlan s.core.mode s.core.input.head? s.core.right.head? with
  | none => rfl
  | some z =>
    rcases z with ⟨q,a⟩
    simp only [Option.map_some,Option.getD_some]
    congr 1
    funext i
    exact instruction_eq _ _

private theorem workColumn_right (l r : List Cell) (a b : Cell) (j : Fin 8) :
    continuationBitStep (workColumn l (a::r) j) (columnBits (some b) j) .right =
      workColumn (b::l) r j := by
  cases r <;> rfl

private theorem workColumn_left (l r : List Cell) (a b c : Cell) (j : Fin 8) :
    continuationBitStep (workColumn (a::l) (b::r) j) (columnBits (some c) j) .left =
      workColumn l (a::c::r) j := rfl

private theorem input_right (p : List Bool) (b : Bool) (bs : List Bool) (j : Bool) :
    continuationBitStep (wordBitMount ⟨p,b::bs⟩ j) (wordBitCode b j) .right =
      wordBitMount ⟨b::p,bs⟩ j := by
  cases bs <;> rfl

private theorem append_right (p : List Bool) (b j : Bool) :
    continuationBitStep (wordBitMount ⟨p,[]⟩ j) (wordBitCode b j) .right =
      wordBitMount ⟨b::p,[]⟩ j := rfl

set_option maxHeartbeats 1300000 in
/-- Each step of the original quotient drive that does not reject
executes on the same numbered bank at exactly one physical row. The
left bound needed by the old zipper is justified by nonrejection;
the standard row does not inspect a neighbour. -/
theorem quotientFixed_advance (s : Work)
    (Live : (drive s).1.core.mode≠.bad) :
    quotientFixedMachine.advance (quotientConfig s)=quotientConfig (drive s).1 := by
  rw [quotientAdvancePlan]
  rcases s with ⟨⟨m,bs,l,r⟩,q,x,y⟩
  cases m with
  | ready f =>
    cases bs with
    | nil =>
      simp only [List.head?_nil,quotientPlan,Option.map_some,Option.getD_some]
      rfl
    | cons b bs =>
      simp only [List.head?_cons,quotientPlan,Option.map_some,Option.getD_some]
      congr 1
      funext i
      generalize quotientNumber i=j
      rcases j with (j|j)|⟨a,j⟩
      · exact congrArg toomStandardBitTape (input_right q b bs j)
      · rfl
      · cases a <;> rfl
  | scan c b =>
    cases r with
    | nil => exact False.elim (Live rfl)
    | cons z r =>
      cases z with
      | start => exact False.elim (Live rfl)
      | done z => exact False.elim (Live rfl)
      | raw d =>
        simp only [List.head?_cons,quotientPlan,Option.map_some,Option.getD_some]
        congr 1
        funext i
        generalize quotientNumber i=j
        rcases j with (j|j)|⟨a,j⟩
        · rfl
        · exact congrArg toomStandardBitTape (workColumn_right l r (.raw d) (.done (addColumn ⟨d.x,d.x,d.p⟩ c b).1) j)
        · cases a <;> rfl
      | stop =>
        cases l with
        | nil => exact False.elim (Live rfl)
        | cons a l =>
          simp only [List.head?_cons,quotientPlan,Option.map_some,Option.getD_some]
          congr 1
          funext i
          generalize quotientNumber i=j
          rcases j with (j|j)|⟨v,j⟩
          · rfl
          · exact congrArg toomStandardBitTape (workColumn_left l r a .stop .stop j)
          · cases v
            · exact congrArg toomStandardBitTape (append_right x (chooseDiff c b) j)
            · exact congrArg toomStandardBitTape (append_right y (chooseDiff c b) j)
  | back u f =>
    cases r with
    | nil => exact False.elim (Live rfl)
    | cons z r =>
      cases z with
      | stop => exact False.elim (Live rfl)
      | raw d => exact False.elim (Live rfl)
      | start =>
        simp only [List.head?_cons,quotientPlan,Option.map_some,Option.getD_some]
        congr 1
        funext i
        generalize quotientNumber i=j
        rcases j with (j|j)|⟨a,j⟩
        · rfl
        · exact congrArg toomStandardBitTape (workColumn_right l r .start .start j)
        · cases a <;> rfl
      | done d =>
        cases l with
        | nil => exact False.elim (Live rfl)
        | cons a l =>
          simp only [List.head?_cons,quotientPlan,Option.map_some,Option.getD_some]
          congr 1
          funext i
          generalize quotientNumber i=j
          rcases j with (j|j)|⟨v,j⟩
          · rfl
          · exact congrArg toomStandardBitTape
              (workColumn_left l r a (.done d) (.raw ⟨selected u d,selected u d,d.original.p⟩) j)
          · cases v <;> rfl
  | done f => rfl
  | bad => exact False.elim (Live rfl)

private theorem quotientBadIdle (s : Work) (H : s.core.mode=.bad) (n : Nat) :
    (execute drive n s).1=s := by
  have E : drive s=(s,[]) := by
    rcases s with ⟨⟨m,bs,l,r⟩,q,x,y⟩
    change m=.bad at H
    subst m
    rfl
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,E,ih]

/-- Every prefix of an old successful drive admits the same physical
row sequence. A rejecting old mode is absorbing, so the final good
mode supplies all earlier boundary guards. -/
theorem quotientFixed_run (s : Work) (n : Nat)
    (Live : (execute drive n s).1.core.mode≠.bad) :
    quotientFixedMachine.run n (quotientConfig s)=quotientConfig (execute drive n s).1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have H : (execute drive n (drive s).1).1.core.mode≠.bad := by
      simpa only [execute.eq_2] using Live
    have First : (drive s).1.core.mode≠.bad := by
      intro B
      exact H ((congrArg (fun w : Work => w.core.mode) (quotientBadIdle (drive s).1 B n)).trans B)
    simp only [FixedBitMultitape.run,execute.eq_2,quotientFixed_advance s First,ih _ H]

local macro "quotient_horner_reverse" : term =>
  pure ⟨Lean.mkIdent ((Lean.Name.num (`_private ++ `PrimeFieldFactorization.ConductorRemainderTape) 0) ++
    `PrimeFieldTapeLedger.ConductorRemainderTape.horner_reverse)⟩

private theorem seedHorner (bs : List Bool) :
    ConductorRemainderTape.horner bs 0=represented id bs.reverse := by
  simpa only [List.reverse_reverse,Nat.mul_zero,Nat.zero_add] using quotient_horner_reverse bs.reverse 0

private theorem seedWordValue (w x : Nat) (Fit : x<2^w) :
    represented id (canonicalBits w x)=x := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read w x 0 0 Fit (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem seedHighZero (bs : List Bool) :
    represented id (bs++[false])=represented id bs := by
  induction bs with
  | nil => rfl
  | cons b bs IH => simp only [List.cons_append,represented,IH]

/-- At the original divider endpoint, both physical quotient heads
hold the low width-w seed digits followed by one occupied high zero on
their left stacks. The charge starts on the authenticated dividend/divisor
layout; preparing it and returning a rewound resident seed are separate. -/
theorem mountedReciprocalSeedQuotient (n w p : Nat) (tail : List Cell)
    (Divisor : p<2^n) (Prime : 1<p) :
    let seed := canonicalBits w (2^w/p)
    let start : Work := ⟨ConductorRemainderTape.start n (w+1) (2^w) p tail,[],[],[]⟩
    let cost := ConductorRemainderTape.cost n (w+1)
    ∃ (rows : List Digit),
      rows.length=n ∧ represented Digit.p rows=p ∧ represented Digit.x rows=2^w%p ∧
      ReciprocalCertificate p w (represented id seed) ∧
      let done : Work := ⟨{ConductorRemainderTape.ready (ConductorRemainderTape.classify (2^w%p))
          [] rows tail with mode := .done (ConductorRemainderTape.classify (2^w%p))},
        canonicalBits (w+1) (2^w),seed++[false],seed++[false]⟩
      quotientFixedMachine.run cost (quotientConfig start)=quotientConfig done ∧
      quotientFixedMachine.step (quotientConfig done)=none := by
  intro seed start cost
  have P : 0<p := by omega
  have Pos : 0<2^w := Nat.two_pow_pos _
  have High : 2^w<2^(w+1) := by rw [pow_succ]; omega
  obtain ⟨out,rows,L,Q,R,PD,Rem,Run⟩ :=
    ConductorRemainderTape.Quotient.drive_run n (w+1) (2^w) p tail [] [] [] High Divisor P
  have F : 2^w/p<2^w :=
    (Nat.div_lt_iff_lt_mul P).2 (by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left Prime Pos)
  have Word : out.reverse=seed++[false] := by
    apply sameBits
    · simp [L,seed,canonicalBits_length]
    · rw [← seedHorner,Q,seedHighZero]
      exact (seedWordValue w _ F).symm
  simp only [Word,List.append_nil] at Run
  change execute drive cost start=_ at Run
  have Eq := quotientFixed_run start cost (by rw [Run]; simp)
  rw [Run] at Eq
  refine ⟨rows,R,PD,Rem,(canonicalReciprocalCertificate Prime w).2,Eq,?_⟩
  rfl

/-- Genuine reached-board check: the existing physical quotient drive
reads 128 and the four occupied divisor digits of 7. One quotient
cursor still has eight occupied cells, including the high zero; its
literal low seven bits are the width-seven word for 18. -/
theorem actual_w7_p7_seed_quotient :
    let start : Work := ⟨ConductorRemainderTape.start 4 8 128 7 [],[],[],[]⟩
    let out := quotientFixedMachine.run 89 (quotientConfig start)
    let occupied := quotientNumber.symm (.inr (false,false))
    let digit := quotientNumber.symm (.inr (false,true))
    out.1=.done .other ∧
      (out.2 occupied).left=Turing.ListBlank.mk (List.replicate 8 true) ∧
      (out.2 digit).left=Turing.ListBlank.mk [false,true,false,false,true,false,false,false] := by
  intro start out occupied digit
  obtain ⟨rows,_,_,_,_,Run,_⟩ :=
    mountedReciprocalSeedQuotient 4 7 7 [] (by decide) (by decide)
  change quotientFixedMachine.run 89 (quotientConfig start)=_ at Run
  change out=_ at Run
  have Seed : canonicalBits 7 (2^7/7)=[false,true,false,false,true,false,false] := by decide
  rw [Run,Seed]
  refine ⟨rfl,?_,?_⟩
  · simp only [occupied,quotientConfig,Equiv.apply_symm_apply]
    rfl
  · simp only [digit,quotientConfig,Equiv.apply_symm_apply]
    rfl

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
