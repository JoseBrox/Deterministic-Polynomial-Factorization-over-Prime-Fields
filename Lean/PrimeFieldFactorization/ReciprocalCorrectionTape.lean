import PrimeFieldFactorization.ReciprocalBlockReduction

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive ReciprocalCorrectionPhase where
  | scan (borrow0 borrow1 : Bool)
  | back (borrow : Bool)
  | emit (borrow : Bool)
  | skip | erase | ready | bad

structure ReciprocalCorrectionState where
  phase : ReciprocalCorrectionPhase
  block : WordHead
  trial : WordHead
  divisor : WordHead
  width : WordHead
  outputWidth : WordHead
  past : List (Bool × Bool)
  rest : List (Bool × Bool)
  out : WordHead

private def wordRight (h : WordHead) : WordHead :=
  match h.rest with
  | [] => h
  | b::bs => h.advance b bs

private def wordLeft (h : WordHead) : WordHead :=
  match h.past with
  | [] => h
  | b::bs => ⟨bs,b::h.rest⟩

private def eraseLeft (h : WordHead) : WordHead :=
  match h.past with
  | [] => h
  | _::bs => ⟨bs,h.rest⟩

/-- Each tick reads or moves only the current cells of the mounted heads.
Two difference bits are stored as one fixed alphabet cell. After copying
the requested output, the same work strip and the input block are blank
at their origins; the divisor and trial product are restored. -/
def reciprocalCorrectionTick (s : ReciprocalCorrectionState) :
    ReciprocalCorrectionState × List Bool :=
  match s.phase with
  | .scan a b =>
    match s.width.rest with
    | [] =>
      if a then ({s with phase := .bad},[]) else ({s with phase := .back b},[])
    | _::_ =>
      let c := reciprocalColumn (s.block.rest.headD false) (s.trial.rest.headD false)
        (s.divisor.rest.headD false) a b
      ({s with phase := .scan c.2.1 c.2.2,block := wordRight s.block, trial := wordRight s.trial,divisor := wordRight s.divisor,width := wordRight s.width, past := c.1::s.past},[])
  | .back b =>
    match s.past with
    | [] => ({s with phase := .emit b},[])
    | c::cs =>
      ({s with block := eraseLeft s.block,trial := wordLeft s.trial, divisor := wordLeft s.divisor,width := wordLeft s.width,past := cs,rest := c::s.rest},[])
  | .emit b =>
    match s.outputWidth.rest,s.rest with
    | [],_ => ({s with phase := .skip},[])
    | _::_,[] => ({s with phase := .bad},[])
    | _::_,c::cs =>
      let v := selectReciprocalColumn b c
      ({s with outputWidth := wordRight s.outputWidth,past := c::s.past,rest := cs, out := ⟨v::s.out.past,[]⟩},[v])
  | .skip =>
    match s.rest with
    | [] => ({s with phase := .erase},[])
    | c::cs => ({s with past := c::s.past,rest := cs},[])
  | .erase =>
    match s.past with
    | [] => ({s with phase := .ready},[])
    | _::cs => ({s with outputWidth := wordLeft s.outputWidth,past := cs},[])
  | .ready | .bad => (s,[])

private def afterScan (x : List Bool) (w : Nat) (ps : List Bool) : WordHead :=
  ⟨(x.take w).reverse++ps,x.drop w⟩

private theorem scanRun (s : ReciprocalCorrectionState) (x v p xr vr pr w wr : List Bool)
    (a b : Bool) :
    let r := reciprocalScan w.length x v p a b
    execute reciprocalCorrectionTick w.length
      {s with phase := .scan a b,block := ⟨xr,x⟩,trial := ⟨vr,v⟩, divisor := ⟨pr,p⟩,width := ⟨wr,w⟩} =
      ({s with phase := .scan r.2.1 r.2.2,block := afterScan x w.length xr, trial := afterScan v w.length vr,divisor := afterScan p w.length pr, width := ⟨w.reverse++wr,[]⟩,past := r.1.reverse++s.past},[]) := by
  induction w generalizing s x v p xr vr pr wr a b with
  | nil => rfl
  | cons k ks ih =>
    let col := reciprocalColumn (x.headD false) (v.headD false) (p.headD false) a b
    have I := ih {s with past := col.1::s.past} x.tail v.tail p.tail
      (wordRight ⟨xr,x⟩).past (wordRight ⟨vr,v⟩).past (wordRight ⟨pr,p⟩).past
      (k::wr) col.2.1 col.2.2
    cases x <;> cases v <;> cases p <;>
      simp only [col,wordRight,WordHead.advance,List.headD_nil,List.headD_cons,
        List.tail_nil,List.tail_cons] at I
    all_goals
      simp only [List.length_cons,execute.eq_2,reciprocalCorrectionTick,wordRight,WordHead.advance,
        List.headD_nil,List.headD_cons,List.nil_append]
      rw [I]
      simp [reciprocalScan,afterScan,List.reverse_cons,List.append_assoc]

private def afterBack (n : Nat) (h : WordHead) : WordHead :=
  ⟨h.past.drop n,(h.past.take n).reverse++h.rest⟩

private def afterErase (n : Nat) (h : WordHead) : WordHead :=
  ⟨h.past.drop n,h.rest⟩

private theorem backStep (n : Nat) (h : WordHead) :
    afterBack n (wordLeft h) = afterBack (n+1) h := by
  obtain ⟨ps,rs⟩ := h
  cases ps <;> simp [afterBack,wordLeft,List.reverse_cons,List.append_assoc]

private theorem eraseStep (n : Nat) (h : WordHead) :
    afterErase n (eraseLeft h) = afterErase (n+1) h := by
  obtain ⟨ps,rs⟩ := h
  cases ps <;> simp [afterErase,eraseLeft]

private theorem backRun (s : ReciprocalCorrectionState) (ps rs : List (Bool × Bool)) (b : Bool) :
    execute reciprocalCorrectionTick (ps.length+1) {s with phase := .back b,past := ps,rest := rs} =
      ({s with phase := .emit b,block := afterErase ps.length s.block, trial := afterBack ps.length s.trial,divisor := afterBack ps.length s.divisor, width := afterBack ps.length s.width,past := [],rest := ps.reverse++rs},[]) := by
  induction ps generalizing s rs with
  | nil =>
    cases s
    rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [reciprocalCorrectionTick,List.nil_append]
    rw [ih {s with block := eraseLeft s.block,trial := wordLeft s.trial,divisor := wordLeft s.divisor,width := wordLeft s.width}]
    simp [backStep,eraseStep,List.reverse_cons,List.append_assoc]

private theorem backAfterScan (w : Nat) (xs : List Bool) :
    afterBack w (afterScan xs w []) = ⟨[],xs⟩ := by
  have K : (xs.take w).reverse.length ≤ w := by simpa only [List.length_reverse] using List.length_take_le w xs
  simp [afterBack,afterScan,List.take_of_length_le K,List.drop_eq_nil_of_le K]

private theorem eraseAfterScan (w : Nat) (xs : List Bool) (h : xs.length = w) :
    afterErase w (afterScan xs w []) = ⟨[],[]⟩ := by
  subst w
  simp [afterErase,afterScan,List.drop_eq_nil_of_le]

private theorem emitRun (s : ReciprocalCorrectionState) (ds tail pre : List (Bool × Bool))
    (ms mr os : List Bool) (b : Bool) (H : ds.length = ms.length) :
    let bits := ds.map (selectReciprocalColumn b)
    execute reciprocalCorrectionTick (ms.length+1)
      {s with phase := .emit b,outputWidth := ⟨mr,ms⟩,past := pre,rest := ds++tail,out := ⟨os,[]⟩} =
      ({s with phase := .skip,outputWidth := ⟨ms.reverse++mr,[]⟩,past := ds.reverse++pre, rest := tail,out := ⟨bits.reverse++os,[]⟩},bits) := by
  induction ds generalizing ms mr pre os with
  | nil => cases ms <;> first | rfl | simp_all
  | cons c cs ih =>
    cases ms with
    | nil => simp at H
    | cons m ms =>
      simp only [List.length_cons,Nat.succ_inj] at H
      rw [List.length_cons,execute.eq_2]
      simp only [List.cons_append,reciprocalCorrectionTick,wordRight,WordHead.advance]
      rw [ih (c::pre) ms (m::mr) (selectReciprocalColumn b c::os) H]
      simp [List.reverse_cons,List.append_assoc]

private theorem skipRun (s : ReciprocalCorrectionState) (ps rs : List (Bool × Bool)) :
    execute reciprocalCorrectionTick (rs.length+1) {s with phase := .skip,past := ps,rest := rs} =
      ({s with phase := .erase,past := rs.reverse++ps,rest := []},[]) := by
  induction rs generalizing ps with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [reciprocalCorrectionTick,List.nil_append]
    rw [ih (c::ps)]
    simp [List.reverse_cons,List.append_assoc]

private theorem eraseRun (s : ReciprocalCorrectionState) (ps : List (Bool × Bool)) :
    execute reciprocalCorrectionTick (ps.length+1) {s with phase := .erase,past := ps} =
      ({s with phase := .ready,past := [],outputWidth := afterBack ps.length s.outputWidth},[]) := by
  induction ps generalizing s with
  | nil =>
    cases s
    rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [reciprocalCorrectionTick,List.nil_append]
    rw [ih {s with outputWidth := wordLeft s.outputWidth}]
    simp only [backStep]

def reciprocalCorrectionInput (block trial divisor width outputWidth outPast : List Bool) :
    ReciprocalCorrectionState :=
  ⟨.scan false false,⟨[],block⟩,⟨[],trial⟩,⟨[],divisor⟩,⟨[],width⟩,⟨[],outputWidth⟩,
    [],[],⟨outPast,[]⟩⟩

def reciprocalCorrectionOutput (trial divisor width outputWidth outPast bits : List Bool) :
    ReciprocalCorrectionState :=
  ⟨.ready,⟨[],[]⟩,⟨[],trial⟩,⟨[],divisor⟩,⟨[],width⟩,⟨[],outputWidth⟩,
    [],[],⟨bits.reverse++outPast,[]⟩⟩

/-- Exactly four width-sized passes and five control transitions. This
charges the fused subtraction, both trial differences, writing the
selected prefix, replenishing neither ruler, and erasing the consumed
window and the used correction strip. It neither performs nor charges
either integer product. -/
theorem reciprocalCorrectionRun (x v p w m out : List Bool) (X : x.length = w.length)
    (H : m.length ≤ w.length)
    (B : (reciprocalScan w.length x v p false false).2.1 = false) :
    let bits := (selectedReciprocalBits (reciprocalScan w.length x v p false false)).take m.length
    execute reciprocalCorrectionTick (4*w.length+5) (reciprocalCorrectionInput x v p w m out) =
      (reciprocalCorrectionOutput v p w m out bits,bits) := by
  let r := reciprocalScan w.length x v p false false
  let s := reciprocalCorrectionInput x v p w m out
  let a := {s with phase := .scan false r.2.2,block := afterScan x w.length [], trial := afterScan v w.length [],divisor := afterScan p w.length [],width := ⟨w.reverse,[]⟩, past := r.1.reverse}
  let bk := {a with phase := .back r.2.2}
  let em := {s with phase := .emit r.2.2,block := ⟨[],[]⟩,rest := r.1}
  let take := r.1.take m.length
  let tail := r.1.drop m.length
  let bits := take.map (selectReciprocalColumn r.2.2)
  let sk := {em with phase := .skip,outputWidth := ⟨m.reverse,[]⟩,past := take.reverse, rest := tail,out := ⟨bits.reverse++out,[]⟩}
  let er := {sk with phase := .erase,past := r.1.reverse,rest := []}
  have L : r.1.length = w.length := reciprocalScanLength _ _ _ _ _ _
  have K : take.length = m.length := by simp [take,L,Nat.min_eq_left H]
  have F : take++tail = r.1 := List.take_append_drop _ _
  have T : tail.length = w.length-m.length := by simp [tail,L]
  have A : execute reciprocalCorrectionTick w.length s = (a,[]) := by
    simpa [r,s,a,reciprocalCorrectionInput,B] using scanRun s x v p [] [] [] w [] false false
  have BB : reciprocalCorrectionTick a = (bk,[]) := rfl
  have C : execute reciprocalCorrectionTick (w.length+1) bk = (em,[]) := by
    have I := backRun a r.1.reverse [] r.2.2
    have W : afterBack w.length ⟨w.reverse,[]⟩ = ⟨[],w⟩ := by
      simpa [afterScan] using backAfterScan w.length w
    simpa [r,s,a,bk,em,reciprocalCorrectionInput,L,X,backAfterScan,eraseAfterScan,W] using I
  have E : execute reciprocalCorrectionTick (m.length+1) em = (sk,bits) := by
    simpa [s,em,sk,F,bits,reciprocalCorrectionInput] using emitRun em take tail [] m [] out r.2.2 K
  have S : execute reciprocalCorrectionTick (tail.length+1) sk = (er,[]) := by
    simpa [sk,er,← List.reverse_append,F] using skipRun sk take.reverse tail
  have G : execute reciprocalCorrectionTick (w.length+1) er =
      (reciprocalCorrectionOutput v p w m out bits,[]) := by
    have W : afterBack w.length ⟨m.reverse,[]⟩ = ⟨[],m⟩ := by
      have K' : m.reverse.length ≤ w.length := by simpa using H
      simp [afterBack,List.take_of_length_le K',List.drop_eq_nil_of_le K']
    simpa [L,er,sk,em,s,reciprocalCorrectionInput,reciprocalCorrectionOutput,W] using eraseRun er r.1.reverse
  have Y : bits = (selectedReciprocalBits r).take m.length := by
    simp [bits,take,selectedReciprocalBits]
  change execute reciprocalCorrectionTick _ s =
    (reciprocalCorrectionOutput v p w m out ((selectedReciprocalBits r).take m.length),
      (selectedReciprocalBits r).take m.length)
  rw [← Y]
  rw [show 4*w.length+5 =
    w.length+(((w.length+1)+((m.length+1)+((tail.length+1)+(w.length+1))))+1) by omega,
    execute_add,A]
  dsimp only
  rw [execute.eq_2,BB]
  dsimp only
  rw [execute_add,C]
  dsimp only
  rw [execute_add,E]
  dsimp only
  rw [execute_add,S]
  dsimp only
  rw [G]
  simp

/-- Physical suffix of the reducer. Only the exact value of the trial
product is required, so a real mounted multiplier can prove it directly
without introducing a pure or globally callable multiplier. -/
theorem mountedReciprocalCorrectionFromValue {p mu : Nat}
    (block trial divisor width outputWidth past : List Bool)
    (hb : block.length = width.length) (hwm : outputWidth.length+1 ≤ width.length)
    (hp : 0 < p) (hpm : p ≤ 2^outputWidth.length) (hd : represented id divisor = p)
    (cert : ReciprocalCertificate p width.length mu)
    (Q : represented id trial = (represented id block * mu / 2^width.length)*p) :
    let bits := canonicalBits outputWidth.length (represented id block % p)
    execute reciprocalCorrectionTick (4*width.length+5)
      (reciprocalCorrectionInput block trial divisor width outputWidth past) =
      (reciprocalCorrectionOutput trial divisor width outputWidth past bits,bits) := by
  have X : represented id block < 2^width.length := by simpa [hb] using represented_lt id block
  obtain ⟨L,R⟩ := reciprocalRemainder hp X cert
  have W : p < 2^width.length := Nat.lt_of_le_of_lt hpm
    (Nat.pow_lt_pow_right (by decide) (show outputWidth.length < width.length by omega))
  obtain ⟨F,V⟩ := reciprocalScanCanonical width.length outputWidth.length block trial divisor
    (by omega) (by rwa [hd]) (by rwa [hd]) (by rwa [hd]) X
    (by simpa only [Q] using L) (by simpa only [Q,hd] using R)
  have H := reciprocalCorrectionRun block trial divisor width outputWidth past hb (by omega) F
  simpa only [V,hd] using H

/-- Connect the word-level multiplication calls to the paid, physical
canonical-residue and blank-window part of `MountedResidueBound`.
The physical multiply and its input/temporary setup remain separate. -/
theorem mountedReciprocalCorrection (M : ExactWordMultiply) {p : Nat}
    (block reciprocal divisor width outputWidth past : List Bool)
    (hb : block.length = width.length) (hwm : outputWidth.length+1 ≤ width.length)
    (hp : 0 < p) (hpm : p ≤ 2^outputWidth.length) (hd : represented id divisor = p)
    (cert : ReciprocalCertificate p width.length (represented id reciprocal)) :
    let trial := reciprocalTrialProduct M width.length block reciprocal divisor
    let bits := canonicalBits outputWidth.length (represented id block % p)
    execute reciprocalCorrectionTick (4*width.length+5)
      (reciprocalCorrectionInput block trial divisor width outputWidth past) =
      (reciprocalCorrectionOutput trial divisor width outputWidth past bits,bits) := by
  exact mountedReciprocalCorrectionFromValue _ _ _ _ _ _ hb hwm hp hpm hd cert (by
    rw [reciprocalTrialProductValue,hd])

inductive ReciprocalShiftPhase where
  | skip | back | ready

structure ReciprocalShiftState where
  phase : ReciprocalShiftPhase
  product : WordHead
  width : WordHead

/-- Shift the product's physical cursor, not the product's value in a host
integer. Blank high bits do not create cells; only the ruler is restored. -/
def reciprocalShiftTick (s : ReciprocalShiftState) : ReciprocalShiftState × List Bool :=
  match s.phase with
  | .skip =>
    match s.width.rest with
    | [] => ({s with phase := .back},[])
    | _::_ => ({s with product := wordRight s.product,width := wordRight s.width},[])
  | .back =>
    match s.width.past with
    | [] => ({s with phase := .ready},[])
    | _::_ => ({s with width := wordLeft s.width},[])
  | .ready => (s,[])

private theorem shiftSkip (s w ps ws : List Bool) :
    execute reciprocalShiftTick (w.length+1) ⟨.skip,⟨ps,s⟩,⟨ws,w⟩⟩ =
      (⟨.back,afterScan s w.length ps,⟨w.reverse++ws,[]⟩⟩,[]) := by
  induction w generalizing s ps ws with
  | nil => rfl
  | cons a as ih =>
    cases s with
    | nil =>
      rw [List.length_cons,execute.eq_2]
      simp only [reciprocalShiftTick,wordRight,WordHead.advance,List.nil_append]
      rw [ih [] ps (a::ws)]
      simp [afterScan,List.reverse_cons,List.append_assoc]
    | cons b bs =>
      rw [List.length_cons,execute.eq_2]
      simp only [reciprocalShiftTick,wordRight,WordHead.advance,List.nil_append]
      rw [ih bs (b::ps) (a::ws)]
      simp [afterScan,List.reverse_cons,List.append_assoc]

private theorem shiftBack (product : WordHead) (ps rs : List Bool) :
    execute reciprocalShiftTick (ps.length+1) ⟨.back,product,⟨ps,rs⟩⟩ =
      (⟨.ready,product,⟨[],ps.reverse++rs⟩⟩,[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons a as ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [reciprocalShiftTick,wordLeft,List.nil_append]
    rw [ih (a::rs)]
    simp [List.reverse_cons,List.append_assoc]

/-- An exact paid high-word view on the actual first product. The quotient
digits are at the reached cursor, not copied onto another tape. The
discarded low prefix remains to the left of the cursor and can be
handled by a separately charged cleanup/preserving multiplier. -/
theorem mountedReciprocalShift (product width : List Bool) :
    let dst : WordHead := ⟨(product.take width.length).reverse,product.drop width.length⟩
    execute reciprocalShiftTick (2*width.length+2) ⟨.skip,⟨[],product⟩,⟨[],width⟩⟩ =
      (⟨.ready,dst,⟨[],width⟩⟩,[]) ∧
    represented id dst.rest = represented id product / 2^width.length := by
  let dst : WordHead := ⟨(product.take width.length).reverse,product.drop width.length⟩
  have S : execute reciprocalShiftTick (width.length+1) ⟨.skip,⟨[],product⟩,⟨[],width⟩⟩ =
      (⟨.back,dst,⟨width.reverse,[]⟩⟩,[]) := by
    simpa [dst,afterScan] using shiftSkip product width [] []
  have B : execute reciprocalShiftTick (width.length+1) ⟨.back,dst,⟨width.reverse,[]⟩⟩ =
      (⟨.ready,dst,⟨[],width⟩⟩,[]) := by simpa using shiftBack dst width.reverse []
  change _ ∧ represented id (product.drop width.length) = _
  refine ⟨?_,reciprocalShiftValue product width.length⟩
  rw [show 2*width.length+2 = (width.length+1)+(width.length+1) by omega,execute_add,S]
  simpa only [List.nil_append] using B

end PrimeFieldTapeLedger.ReducedAddTape
