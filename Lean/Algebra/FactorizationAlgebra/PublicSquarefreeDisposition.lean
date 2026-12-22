import FactorizationAlgebra.PublicSquarefreeFirst

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeDisposition

open PrimeFieldFactorization Polynomial PublicFactorInputCodec PublicFactorOutputCodec
open PublicQuotientComplete (Ports Terminal bank bankRow saved oneWord)
open PublicQuotientTerminal (Saved)
open PublicEuclidRotation (Scan Shape shapeTick shapeCost)
open PublicQuotientInner (Decoded)
open PublicSquarefreeFirst (FirstAction firstBlock)
open PublicHigherNormalizeRows (Row)

set_option maxHeartbeats 1500000

inductive UnitMode where | issue | backSource | backOutput | done | bad

structure UnitWriter where
  mode : UnitMode
  source : WordHead
  lane : PackedHead

/-- Copy the actual mounted bits, append one delimiter, then restore
both heads. No separate leading-one word or uncharged reset is used. -/
def unitTick (s : UnitWriter) : UnitWriter × List Bool :=
  match s.mode with
  | .issue =>
    match s.source.rest,s.lane.rest with
    | b::bs,[] => (⟨.issue,s.source.advance b bs,⟨.data b::s.lane.past,[]⟩⟩,[])
    | [],[] =>
      if s.lane.past.isEmpty then ({s with mode := .bad},[])
      else (⟨.backSource,s.source,⟨.sep::s.lane.past,[]⟩⟩,[])
    | _,_ => ({s with mode := .bad},[])
  | .backSource =>
    match s.source.past with
    | [] => ({s with mode := .backOutput},[])
    | b::bs => ({s with source := ⟨bs,b::s.source.rest⟩},[])
  | .backOutput =>
    match s.lane.past with
    | [] => ({s with mode := .done},[])
    | b::bs => ({s with lane := ⟨bs,b::s.lane.rest⟩},[])
  | .done | .bad => (s,[])

private theorem forward_word (bs past : List Bool) (out : List PackedCell) :
    execute unitTick bs.length ⟨.issue,⟨past,bs⟩,⟨out,[]⟩⟩ =
      (⟨.issue,⟨bs.reverse++past,[]⟩,⟨bs.reverse.map PackedCell.data++out,[]⟩⟩,[]) := by
  induction bs generalizing past out with
  | nil => rfl
  | cons b bs ih =>
    simp [execute.eq_2,unitTick,ih,List.reverse_cons,List.append_assoc,WordHead.advance]

private theorem back_source (past rest : List Bool) (out : PackedHead) :
    execute unitTick (past.length+1) ⟨.backSource,⟨past,rest⟩,out⟩ =
      (⟨.backOutput,⟨[],past.reverse++rest⟩,out⟩,[]) := by
  induction past generalizing rest with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute unitTick (bs.length+1) ⟨.backSource,⟨bs,b::rest⟩,out⟩
      ; (e.1,[]++e.2)) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem back_output (past rest : List PackedCell) (src : WordHead) :
    execute unitTick (past.length+1) ⟨.backOutput,src,⟨past,rest⟩⟩ =
      (⟨.done,src,⟨[],past.reverse++rest⟩⟩,[]) := by
  induction past generalizing rest with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute unitTick (bs.length+1) ⟨.backOutput,src,⟨bs,b::rest⟩⟩
      ; (e.1,[]++e.2)) = _
    rw [ih]
    simp [List.reverse_cons,List.append_assoc]

def unitCost (w : Nat) : Nat := ((w+1)+(w+1))+(w+2)

theorem unit_exact (bs : List Bool) (ne : bs≠[]) :
    execute unitTick (unitCost bs.length) ⟨.issue,⟨[],bs⟩,⟨[],[]⟩⟩ =
      (⟨.done,⟨[],bs⟩,⟨[],packet bs⟩⟩,[]) := by
  have E := forward_word bs [] []
  simp only [List.append_nil] at E
  let past := bs.reverse.map PackedCell.data
  have hp : past.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    simp [past,ne]
  have sep : unitTick ⟨.issue,⟨bs.reverse,[]⟩,⟨past,[]⟩⟩ =
      (⟨.backSource,⟨bs.reverse,[]⟩,⟨.sep::past,[]⟩⟩,[]) := by simp [unitTick,hp]
  have S := back_source bs.reverse [] ⟨.sep::past,[]⟩
  have L : (.sep::past : List PackedCell).length+1=bs.length+2 := by simp [past]
  have O := back_output (.sep::past) [] ⟨[],bs⟩
  rw [L] at O
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at S O
  have J : execute unitTick 1 ⟨.issue,⟨bs.reverse,[]⟩,⟨past,[]⟩⟩ =
      (⟨.backSource,⟨bs.reverse,[]⟩,⟨.sep::past,[]⟩⟩,[]) := by
    simp only [execute.eq_2,sep,execute.eq_1,List.nil_append]
  have A : execute unitTick (bs.length+1) ⟨.issue,⟨[],bs⟩,⟨[],[]⟩⟩ =
      (⟨.backSource,⟨bs.reverse,[]⟩,⟨.sep::past,[]⟩⟩,[]) := by
    rw [execute_add,E]
    change ((execute unitTick 1 ⟨.issue,⟨bs.reverse,[]⟩,⟨past,[]⟩⟩).1,
      []++(execute unitTick 1 ⟨.issue,⟨bs.reverse,[]⟩,⟨past,[]⟩⟩).2)=_
    rw [J]
    rfl
  rw [unitCost,execute_add,execute_add,A]
  dsimp only
  rw [S]
  dsimp only
  rw [O]
  simp [past,packet,List.reverse_cons,List.map_reverse]


inductive TagMode where | oneBit | oneEnd | twoLow | twoHigh | twoEnd | back | done | bad

structure TagWriter where
  mode : TagMode
  lane : PackedHead

private def put (s : TagWriter) (next : TagMode) (cell : PackedCell) : TagWriter :=
  match s.lane.rest with
  | [] => ⟨next,⟨cell::s.lane.past,[]⟩⟩
  | _::_ => {s with mode := .bad}

/-- Fixed finite writer for the existing canonical natural frames.
It emits only the multiplicity lanes, not a byte-stream factor list. -/
def tagTick (s : TagWriter) : TagWriter × List Bool :=
  (match s.mode with
    | .oneBit => put s .oneEnd (.data true)
    | .oneEnd => put s .twoLow .sep
    | .twoLow => put s .twoHigh (.data false)
    | .twoHigh => put s .twoEnd (.data true)
    | .twoEnd => put s .back .sep
    | .back => match s.lane.past with
      | [] => {s with mode := .done}
      | b::bs => {s with lane := ⟨bs,b::s.lane.rest⟩}
    | .done | .bad => s,[])

def tagStart (emitOne : Bool) : TagMode := if emitOne then .oneBit else .twoLow

def tagCells (emitOne : Bool) : List PackedCell :=
  (if emitOne then natFrame 1 else [])++natFrame 2

def tagCost (emitOne : Bool) : Nat := if emitOne then 11 else 7

theorem tags_exact (emitOne : Bool) :
    execute tagTick (tagCost emitOne) ⟨tagStart emitOne,⟨[],[]⟩⟩=
      (⟨.done,⟨[],tagCells emitOne⟩⟩,[]) := by
  cases emitOne <;> rfl

theorem tags_parse : (readNat (tagCells true))=some (1,natFrame 2) ∧
    readNat (tagCells false)=some (2,[]) := by
  change readNat (natFrame 1++natFrame 2)=some (1,natFrame 2) ∧ readNat (natFrame 2)=some (2,[])
  exact ⟨readNat_frame 1 (natFrame 2),by simpa only [List.append_nil] using readNat_frame 2 []⟩

structure Carry where
  row : Row
  z : PackedHead
  nextW : PackedHead
  spareDivisor : PackedHead
  spareCoefficient : WordHead

structure UnitHold where
  carry : Carry
  tagLane : PackedHead

structure Result where
  emitOne : Bool
  carry : Carry
  previousOne : WordHead
  nextC : PackedHead
  tags : PackedHead

inductive State where
  | prior (s : PublicSquarefreeFirst.State)
  | scanning (s : Scan) (out : Saved)
  | unit (emitOne : Bool) (s : UnitWriter) (hold : UnitHold)
  | tags (emitOne : Bool) (s : TagWriter) (carry : Carry) (one : WordHead) (c : PackedHead)
  | ready (r : Result)

def carryOf (out : Saved) (z : PackedHead) : Carry :=
  ⟨out.row,z,out.g,out.work.divisor,out.work.coefficient⟩

def issueUnit (out : Saved) (z : PackedHead) (emitOne : Bool) : State :=
  .unit emitOne ⟨.issue,out.b,out.x⟩ ⟨carryOf out z,out.work.target⟩

def tick : State → State × List Bool
  | .prior s@(.divide (.emit (.ready out q))) =>
    if q.past=[] ∧ out.b.past=[] ∧ out.x.past=[] ∧ out.x.rest=[] ∧
        out.work.target.past=[] ∧ out.work.target.rest=[] then
      (.scanning ⟨.first false,q⟩ out,[])
    else (.prior s,[])
  | .prior s => (.prior s,[])
  | .scanning a out =>
    match a.mode with
    | .done .positive => (issueUnit out a.lane true,[])
    | .done .singleton => (issueUnit out a.lane false,[])
    | _ => let t := shapeTick a; (.scanning t.1 out,t.2)
  | .unit emitOne a h =>
    match a.mode with
    | .done => (.tags emitOne ⟨tagStart emitOne,h.tagLane⟩ h.carry a.source a.lane,[])
    | _ => let t := unitTick a; (.unit emitOne t.1 h,t.2)
  | .tags emitOne a h one c =>
    match a.mode with
    | .done => (.ready ⟨emitOne,h,one,c,a.lane⟩,[])
    | _ => let t := tagTick a; (.tags emitOne t.1 h one c,t.2)
  | s@(.ready _) => (s,[])

private theorem reaches {A : Type} (src : A→A×List Bool) (test : A→Bool)
    (wrap next : A→State)
    (go : ∀ s, test s=false → tick (wrap s)=(wrap (src s).1,(src s).2))
    (stop : ∀ s, test s=true → tick (wrap s)=(next s,[]))
    (idle : ∀ s, test s=true → src s=(s,[]))
    (n : Nat) (s z : A) (ev : List Bool)
    (H : execute src n s=(z,ev)) (Q : test z=true) :
    ChargedSegment tick (wrap s) (next z) ev (n+1) := by
  induction n generalizing s ev with
  | zero =>
    simp only [execute.eq_1,Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩
    exact ⟨1,Nat.le_refl _,by simp only [execute.eq_2,execute.eq_1,stop _ Q,List.nil_append]⟩
  | succ n ih =>
    cases K : test s with
    | false =>
      have W := congrArg Prod.fst H
      change (execute src n (src s).1).1=z at W
      have W' : execute src n (src s).1=(z,(execute src n (src s).1).2) := Prod.ext W rfl
      obtain ⟨t,tCap,R⟩ := ih (src s).1 _ W'
      refine ⟨t+1,by omega,?_⟩
      have Y := congrArg Prod.snd H
      simp only [execute.eq_2,go s K,R]
      exact congrArg (fun e => (next z,e)) Y
    | true =>
      have absorbed : ∀ m, execute src m s=(s,[]) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => simp only [execute.eq_2,idle s K,ih,List.nil_append]
      rw [absorbed] at H
      rcases Prod.mk.inj H with ⟨rfl,rfl⟩
      exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,stop _ K,List.nil_append]⟩

private def zTest (s : Scan) : Bool :=
  match s.mode with | .done .positive | .done .singleton => true | _ => false

private theorem scan_to_unit (out : Saved) (s z : Scan) (n : Nat)
    (H : execute shapeTick n s=(z,[])) (Q : zTest z=true) :
    ChargedSegment tick (.scanning s out)
      (issueUnit out z.lane (match z.mode with | .done .positive => true | _ => false)) [] (n+1) := by
  apply reaches shapeTick zTest (fun s => .scanning s out)
    (fun s => issueUnit out s.lane (match s.mode with | .done .positive => true | _ => false))
    _ _ _ n s z [] H Q
  · intro s I
    cases s with
    | mk m q =>
      cases m with
      | done sh => cases sh <;> first | rfl | simp [zTest] at I
      | _ => rfl
  · intro s I
    cases s with
    | mk m q =>
      cases m with
      | done sh => cases sh <;> first | rfl | simp [zTest] at I
      | _ => simp [zTest] at I
  · intro s I
    cases s with
    | mk m q =>
      cases m <;> first | rfl | simp [zTest] at I

private def unitTest (s : UnitWriter) : Bool := match s.mode with | .done => true | _ => false

private theorem unit_to_tags (emitOne : Bool) (h : UnitHold) (s z : UnitWriter) (n : Nat)
    (H : execute unitTick n s=(z,[])) (Q : unitTest z=true) :
    ChargedSegment tick (.unit emitOne s h)
      (.tags emitOne ⟨tagStart emitOne,h.tagLane⟩ h.carry z.source z.lane) [] (n+1) := by
  apply reaches unitTick unitTest (fun s => .unit emitOne s h)
    (fun s => .tags emitOne ⟨tagStart emitOne,h.tagLane⟩ h.carry s.source s.lane)
    _ _ _ n s z [] H Q
  · intro s I
    rcases s with ⟨m,_,_⟩
    cases m <;> first | rfl | simp [unitTest] at I
  · intro s I
    rcases s with ⟨m,_,_⟩
    cases m <;> first | rfl | simp [unitTest] at I
  · intro s I
    rcases s with ⟨m,_,_⟩
    cases m <;> first | rfl | simp [unitTest] at I

private def tagTest (s : TagWriter) : Bool := match s.mode with | .done => true | _ => false

private theorem tags_to_ready (emitOne : Bool) (h : Carry) (b : WordHead) (u : PackedHead)
    (s z : TagWriter) (n : Nat) (H : execute tagTick n s=(z,[])) (Q : tagTest z=true) :
    ChargedSegment tick (.tags emitOne s h b u)
      (.ready ⟨emitOne,h,b,u,z.lane⟩) [] (n+1) := by
  apply reaches tagTick tagTest (fun s => .tags emitOne s h b u)
    (fun s => .ready ⟨emitOne,h,b,u,s.lane⟩) _ _ _ n s z [] H Q
  · intro s I
    rcases s with ⟨m,_⟩
    cases m <;> first | rfl | simp [tagTest] at I
  · intro s I
    rcases s with ⟨m,_⟩
    cases m <;> first | rfl | simp [tagTest] at I
  · intro s I
    rcases s with ⟨m,_⟩
    cases m <;> first | rfl | simp [tagTest] at I

section Field
variable {p : Nat} [Fact p.Prime]

def useFirst (zs : List (ZMod p)) : Bool := !zs.tail.isEmpty

theorem useFirst_iff (zs : List (ZMod p)) (can : CanonicalDense zs) (hm : (ofDense zs).Monic) :
    useFirst zs=true ↔ ofDense zs≠1 := by
  cases zs with
  | nil => rcases can with H|H <;> simp at H
  | cons a rest =>
    cases rest with
    | nil =>
      have H : (ofDense [a]).natDegree=0 := ofDense_degree [a] (Or.inl rfl)
      have I := Polynomial.eq_one_of_monic_natDegree_zero hm H
      simp [useFirst,I]
    | cons b bs =>
      have H := ofDense_degree (a::b::bs) can
      have I : ofDense (a::b::bs)≠1 := by
        intro I
        rw [I,natDegree_one] at H
        simp at H
      simp [useFirst,I]

private theorem packed_cons (a : ZMod p) (xs : List (ZMod p)) :
    paddedCoefficients (a::xs)=packet (canonicalBits (PublicQuotientFresh.mountedWidth p) a.val)++
      paddedCoefficients xs := by
  change packet (rawWord a++[false])++paddedCoefficients xs=_
  rw [PublicNonmonicPowerIngress.padded_word]
  rfl

private theorem mounted_shape (zs : List (ZMod p)) (can : CanonicalDense zs) :
    execute shapeTick (shapeCost (PublicQuotientFresh.mountedWidth p)) ⟨.first false,bank zs⟩ =
      (⟨.done (if useFirst zs then .positive else .singleton),bank zs⟩,[]) := by
  cases zs with
  | nil => rcases can with H|H <;> simp at H
  | cons a zs =>
    have H : (canonicalBits (PublicQuotientFresh.mountedWidth p) a.val)≠[] := by
      intro N
      have L := canonicalBits_length (PublicQuotientFresh.mountedWidth p) a.val
      rw [N,List.length_nil] at L
      change 0=rawWidth p+1 at L
      omega
    have B := PublicEuclidRotation.shape_exact _ (paddedCoefficients zs) H
    rw [canonicalBits_length,← packed_cons] at B
    cases zs with
    | nil => exact B
    | cons b bs =>
      have T : PublicEuclidRotation.tailShape (paddedCoefficients (b::bs))=.positive := by
        rw [packed_cons]
        have W : (canonicalBits (PublicQuotientFresh.mountedWidth p) b.val).length=rawWidth p+1 :=
          canonicalBits_length _ _
        cases J : canonicalBits (PublicQuotientFresh.mountedWidth p) b.val with
        | nil => simp [J] at W
        | cons d ds => rfl
      rw [T] at B
      exact B

def actualResult (out : Saved) (z : PackedHead) (emitOne : Bool) (p : Nat) [Fact p.Prime] : Result :=
  ⟨emitOne,carryOf out z,out.b,bank [(1 : ZMod p)],⟨[],tagCells emitOne⟩⟩

def finishBudget (p : Nat) (emitOne : Bool) : Nat :=
  let w := PublicQuotientFresh.mountedWidth p
  1+(shapeCost w+1)+(unitCost w+1)+(tagCost emitOne+1)

/-- The old dividend remainder and workspace target are truly blank
at the first physical cut's ready endpoint. The original z scan,
the unit-source head, and the two written lanes are all rewound. -/
theorem finish_actual (C : Ports) (gs zs : List (ZMod p)) (last : Terminal p)
    (can : CanonicalDense zs) :
    let out := saved C gs last
    let emitOne := useFirst zs
    ChargedSegment tick (.prior (.divide (.emit (.ready out (bank zs)))))
      (.ready (actualResult out (bank zs) emitOne p)) [] (finishBudget p emitOne) := by
  dsimp only
  let out := saved C gs last
  let z := bank zs
  let emitOne := useFirst zs
  let w := PublicQuotientFresh.mountedWidth p
  let one := canonicalBits w ((1 : ZMod p).val)
  let m := if emitOne then Shape.positive else .singleton
  have scan := mounted_shape zs can
  have zDone : zTest ⟨.done m,z⟩=true := by
    dsimp only [m]
    cases emitOne <;> rfl
  have scanRun := scan_to_unit out ⟨.first false,z⟩ ⟨.done m,z⟩ (shapeCost w) scan zDone
  have select : (match (PublicEuclidRotation.ShapeMode.done m) with | .done .positive => true | _ => false)=emitOne := by
    dsimp only [m]
    cases emitOne <;> rfl
  rw [select] at scanRun
  have enter : ChargedSegment tick (.prior (.divide (.emit (.ready out z))))
      (.scanning ⟨.first false,z⟩ out) [] 1 := ⟨1,Nat.le_refl _,rfl⟩
  have nonempty : one≠[] := by
    intro N
    have L := canonicalBits_length w ((1 : ZMod p).val)
    change one.length=w at L
    rw [N,List.length_nil] at L
    change 0=rawWidth p+1 at L
    omega
  have u := unit_exact one nonempty
  have K : packet one=paddedCoefficients [(1 : ZMod p)] := by
    change packet one=packet (rawWord (1 : ZMod p)++[false])++[]
    rw [List.append_nil,PublicNonmonicPowerIngress.padded_word]
    rfl
  have run : execute unitTick (unitCost w) ⟨.issue,out.b,out.x⟩=
      (⟨.done,out.b,bank [(1 : ZMod p)]⟩,[]) := by
    rw [canonicalBits_length] at u
    rw [K] at u
    exact u
  let h : UnitHold := ⟨carryOf out z,out.work.target⟩
  have A := unit_to_tags emitOne h _ _ (unitCost w) run rfl
  have B := tags_to_ready emitOne h.carry out.b (bank [(1 : ZMod p)]) _
    ⟨.done,⟨[],tagCells emitOne⟩⟩ (tagCost emitOne) (tags_exact emitOne) rfl
  simpa only [issueUnit,h,out,actualResult,finishBudget,List.nil_append] using ((enter.join scanRun).join A).join B

/-- Reference readout of the physically split disposition: z and c
keep their polynomial lanes and the actual multiplicity tokens are
read with the existing natural reader. This is not a public I/O
factorization byte stream. -/
def readBlocks (r : Result) : Option (List ((ZMod p)[X]×Nat)) := do
  let (_,c) ← readPadded r.carry.nextW.rest
  let (m,left) ← readNat r.tags.rest
  if r.emitOne then
    let (_,z) ← readPadded r.carry.z.rest
    let (n,tail) ← readNat left
    if tail=[] then some [(z,m),(c,n)] else none
  else
    if left=[] then some [(c,m)] else none

private theorem readBlocks_actual (C : Ports) (gs zs : List (ZMod p)) (last : Terminal p)
    (can : CanonicalDense zs) (hm : (ofDense zs).Monic) :
    readBlocks (actualResult (saved C gs last) (bank zs) (useFirst zs) p)=
      some (firstBlock (ofDense zs)++[(ofDense (gs++[1]),2)]) := by
  have HC := PublicHigherDerivativeTrim.canonical_kept gs (1 : ZMod p) one_ne_zero
  have G := readPadded_padded _ HC
  have Z := readPadded_padded _ can
  cases E : useFirst zs with
  | false =>
    have H : ofDense zs=1 := by
      by_contra N
      have W := (useFirst_iff zs can hm).mpr N
      rw [E] at W
      contradiction
    simp [readBlocks,actualResult,carryOf,saved,bank,G,tags_parse.2,firstBlock,H]
  | true =>
    have H := (useFirst_iff zs can hm).mp E
    have B : readNat (natFrame 2)=some (2,[]) := tags_parse.2
    simp [readBlocks,actualResult,carryOf,saved,bank,G,Z,tags_parse.1,B,firstBlock,H]

private theorem dense_one : ofDense ([1] : List (ZMod p))=1 := by
  rw [← Polynomial.C_1]
  ext i
  change ([1] : List (ZMod p))[i]?.getD 0=(Polynomial.C (1 : ZMod p)).coeff i
  rw [coeff_C]
  cases i <;> simp

theorem unit_read (C : Ports) (gs : List (ZMod p)) (last : Terminal p) (z : PackedHead) (b : Bool) :
    readPadded (actualResult (saved C gs last) z b p).nextC.rest=some (0,(1 : (ZMod p)[X])) := by
  have H := readPadded_padded ([1] : List (ZMod p))
    (PublicHigherDerivativeTrim.canonical_kept [] (1 : ZMod p) one_ne_zero)
  rw [dense_one] at H
  exact H

private theorem inner_unit_unit {w c : (ZMod p)[X]} (hw : w.Monic) (hc : c.Monic)
    (W : w=1) (C : c=1) (i : Nat) :
    let r := squarefreeInner w c i hw hc
    (r.emitted,r.residual)=([],1) := by
  subst w
  subst c
  rw [squarefreeInner.eq_def (1 : (ZMod p)[X]) 1 i hw hc]
  simp only [dite_eq_left True.intro]

/-- The semantic (c,1) tail emits the actual retained c at tag two
and stops with residual one. No physical gcd is used in this lemma. -/
theorem old_unit_tail (c : (ZMod p)[X]) (hc : c.Monic) (h : c≠1) :
    let r := squarefreeInner c 1 2 hc monic_one
    (r.emitted,r.residual)=([(c,2)],1) := by
  dsimp only
  rw [squarefreeInner.eq_def c 1 2 hc monic_one]
  simp only [dite_eq_right h,id_eq]
  generalize squarefreeFiltrationStep c 1 hc monic_one h = step
  obtain ⟨hy,hz,hm,hwy,hcy,dec,rec⟩ := step
  have Y : normalize (EuclideanDomain.gcd c (1 : (ZMod p)[X]))=1 :=
    (normalize_eq_normalize (EuclideanDomain.gcd_dvd_right _ _)
      (EuclideanDomain.dvd_gcd (one_dvd _) dvd_rfl)).trans (normalize_one)
  have Z : c /ₘ normalize (EuclideanDomain.gcd c (1 : (ZMod p)[X]))=c := by
    rw [Y,divByMonic_one]
  have C : (1 : (ZMod p)[X]) /ₘ normalize (EuclideanDomain.gcd c (1 : (ZMod p)[X]))=1 := by
    rw [Y,divByMonic_one]
  have K := Prod.mk.inj (inner_unit_unit hy hm Y C (2+1))
  simp only [K.1,K.2,Z,dite_eq_right h]

/-- Continue the genuine previous exact-divisor action. The original
q has undergone its original first division once; the new part is
only the charged shape, unit-word and canonical tag framing. Each
parsed disposition agrees with the exact legacy inner result. -/
theorem from_saved_divisible {F : (ZMod p)[X]} {hf : F.Monic} (C : Ports)
    (gs : List (ZMod p)) (old : Terminal p) (q : PackedHead)
    (d : Decoded F hf (saved C gs old) q) (hgs : gs≠[])
    (hist : List Bool) (spent : C.fixed.spentExponent=⟨hist,[]⟩)
    (dvd : d.c ∣ d.w) :
    ∃ (last : Terminal p) (zs : List (ZMod p)) (t : Nat),
      let out := saved C gs last
      let z := bank zs
      let r := actualResult out z (useFirst zs) p
      execute PublicSquarefreeFirst.tick t (.prior (.emit (.ready (saved C gs old) q)))=
        (.divide (.emit (.ready out z)),[]) ∧
      ChargedSegment tick (.prior (.divide (.emit (.ready out z))))
        (.ready r) [] (finishBudget p (useFirst zs)) ∧
      r.carry.z=z ∧ r.carry.nextW=(saved C gs old).g ∧
      r.carry.row.output=(saved C gs old).row.output ∧
      r.previousOne=(saved C gs old).b ∧
      readPadded r.nextC.rest=some (0,(1 : (ZMod p)[X])) ∧
      readBlocks r=some d.inner.emitted ∧ d.inner.residual=1 ∧
      r.tags=⟨[],tagCells (useFirst zs)⟩ := by
  dsimp only
  obtain ⟨last,zs,t,R,_,_,_,can,_,A⟩ :=
    PublicSquarefreeFirst.from_saved_divisible C gs old q d hgs hist spent dvd
  have sameC : ofDense (gs++[1])=d.c := by
    have H := readPadded_padded (gs++[1]) (PublicHigherDerivativeTrim.canonical_kept gs 1 one_ne_zero)
    have E := d.read_c
    change readPadded (paddedCoefficients (gs++[1]))=_ at E
    rw [H] at E
    exact congrArg Prod.snd (Option.some.inj E)
  have cN : d.c≠1 := by
    intro E
    have H := congrArg Polynomial.natDegree (sameC.trans E)
    rw [ofDense_degree _ (PublicHigherDerivativeTrim.canonical_kept gs 1 one_ne_zero),natDegree_one] at H
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_sub_cancel] at H
    exact hgs (List.length_eq_zero_iff.mp H)
  have I := A.inner_data d
  dsimp only at I
  have K := Prod.mk.inj (old_unit_tail d.c d.c_monic cN)
  rw [K.1,K.2] at I
  obtain ⟨E,Z⟩ := Prod.mk.inj I
  refine ⟨last,zs,t,R,finish_actual C gs zs last can,rfl,rfl,rfl,rfl,unit_read C gs last _ _,?_,Z,rfl⟩
  rw [E,readBlocks_actual C gs zs last can A.monic,sameC]

end Field
end PrimeFieldTapeLedger.ReducedAddTape.PublicSquarefreeDisposition
