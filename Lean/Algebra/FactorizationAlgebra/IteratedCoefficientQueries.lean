import FactorizationAlgebra.UniformCoefficientReceipts

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive IteratedCoeff where
  | boundary (s : CoefficientRecovery) (b : RetiredCoeffBank) (master : WordHead) (requests : PackedHead)
  | restart (s : CoeffRestart)
  | pass (s : SharedCoeffPass) (master : WordHead) (requests : PackedHead)
  | seal (s : CoefficientRecovery) (b : RetiredCoeffBank) (master : WordHead) (requests : PackedHead)
  | done (s : CoefficientRecovery) (b : RetiredCoeffBank) (master : WordHead) (requests : PackedHead)

private def beginPass (s : CoeffRestart) : IteratedCoeff :=
  .pass (.eval (readyAsRaw s) s.workspace.sink) s.workspace.master s.requests

private def passBoundary (s : SharedCoeffPass) (master : WordHead) (requests : PackedHead) : IteratedCoeff :=
  match s with
  | .done z b => .boundary z b master requests
  | _ => .pass s master requests

/-- Until the actual request head sees a blank, clear and reuse the sole
coefficient work bank. This machine never receives a count of the requests
or their degrees as host naturals. The final phase rewinds the common sink. -/
def iteratedCoeffTick : IteratedCoeff → IteratedCoeff × List Bool
  | .boundary s b master req =>
    match req.rest with
    | [] => (.seal s b master req,[])
    | _::_ => (.restart (restartFrom s b master req),[])
  | .restart s =>
    match s.phase with
    | .ready => (beginPass s,[])
    | _ => let t := coeffRestartTick s; (.restart t.1,t.2)
  | .pass s master req =>
    match s with
    | .done _ _ => (passBoundary s master req,[])
    | _ => let t := sharedCoeffTick s; (.pass t.1 master req,t.2)
  | .seal s b master req =>
    match s.sink.past with
    | [] => (.done s b master req,[])
    | c::cs => (.seal {s with sink := ⟨cs,c::s.sink.rest⟩} b master req,[])
  | .done s b master req => (.done s b master req,[])

private theorem untilBoundary {A B : Type} (f : A → A × List Bool) (g : B → B × List Bool)
    (start finish : A → B) (terminal : A → Bool)
    (idle : ∀ a, terminal a = true → f a = (a,[]))
    (advance : ∀ a, terminal a = false → g (start a) = (start (f a).1,(f a).2))
    (switch : ∀ a, terminal a = true → g (start a) = (finish a,[]))
    (k : Nat) (a : A) (h : terminal (execute f k a).1 = true) :
    ∃ i ≤ k+1, execute g i (start a) =
      (finish (execute f k a).1,(execute f k a).2) := by
  induction k generalizing a with
  | zero =>
    refine ⟨1,by omega,?_⟩
    rw [execute.eq_2,switch a h]
    rfl
  | succ k ih =>
    cases t : terminal a with
    | true =>
      have I (j : Nat) : execute f j a = (a,[]) := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [execute.eq_2,idle a t,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [I,execute.eq_2,switch a t]
      rfl
    | false =>
      rw [execute.eq_2] at h
      obtain ⟨i,hi,H⟩ := ih (f a).1 h
      exact ⟨i+1,by omega,by simp only [execute.eq_2,advance a t,H]⟩

private def restartDone (s : CoeffRestart) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private theorem restartBridge (s : CoeffRestart) (k : Nat)
    (h : restartDone (execute coeffRestartTick k s).1 = true) :
    ∃ i ≤ k+1, execute iteratedCoeffTick i (.restart s) =
      (beginPass (execute coeffRestartTick k s).1,(execute coeffRestartTick k s).2) := by
  apply untilBoundary coeffRestartTick iteratedCoeffTick IteratedCoeff.restart beginPass restartDone _ _ _ k s h
  all_goals
    intro t H
    cases t
    rename_i phase _ _
    cases phase <;> first | rfl | contradiction

private def passDone : SharedCoeffPass → Bool
  | .done _ _ => true
  | _ => false

private theorem passBridge (s : SharedCoeffPass) (master : WordHead) (req : PackedHead) (k : Nat)
    (h : passDone (execute sharedCoeffTick k s).1 = true) :
    ∃ i ≤ k+1, execute iteratedCoeffTick i (.pass s master req) =
      (passBoundary (execute sharedCoeffTick k s).1 master req,(execute sharedCoeffTick k s).2) := by
  apply untilBoundary sharedCoeffTick iteratedCoeffTick (fun t => .pass t master req) (fun t => passBoundary t master req)
    passDone _ _ _ k s h
  all_goals intro t H; cases t <;> first | rfl | contradiction

private theorem sealRun (r : CoefficientRecovery) (b : RetiredCoeffBank) (master : WordHead)
    (req : PackedHead) (past rest : List PackedCell) :
    execute iteratedCoeffTick (past.length+1) (.seal {r with sink := ⟨past,rest⟩} b master req) =
      (.done {r with sink := ⟨[],past.reverse++rest⟩} b master req,[]) := by
  induction past generalizing rest with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [iteratedCoeffTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

/-- All per-request work other than the erasure geometry of the actual
previous bank. Includes the native query, readback, reset seeding and
request transfer, and all outer phase switches. -/
def iterationBudget (m D k queryWidth x y : Nat) :=
  rawQueryBudget m D k queryWidth + recoveryBudget m x y + 2*(m+1)+2*queryWidth+11

private theorem oneIteration {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (m D k : Nat)
    (x y q : List Bool) (pre post out : List PackedCell)
    (r : CoefficientRecovery) (b : RetiredCoeffBank)
    (hm : 0 < m) (hp : p ≤ 2^m) (hk : k ≤ D)
    (hx : x = rawDenseWords m (ascCoeff f 0 (D+1))) (hy : y = rawDenseWords m (ascCoeff g 0 (D+1)))
    (hv : represented id q = k)
    (rx : r.sourceX = ⟨[],x⟩) (ry : r.sourceY = ⟨[],y⟩) (ro : r.sink = ⟨out,[]⟩) :
    let n := m+1
    let bits := canonicalBits n ((f*g).coeff k).val
    let master : WordHead := ⟨[],(encode n 0 0 p).map Digit.p⟩
    ∃ (i : Nat) (bank : RetiredCoeffBank) (written : List Bool), 0 < i ∧
      i ≤ iterationBudget m D k q.length x.length y.length + wipeCap (wipeRecoveredBank r b) ∧
      execute iteratedCoeffTick i (.boundary r b master ⟨pre,packet q++post⟩) =
        (.boundary ⟨.ready,⟨[],x⟩,⟨[],y⟩,⟨bits.reverse,[]⟩,⟨(packet bits).reverse++out,[]⟩⟩
          bank master ⟨(packet q).reverse++pre,post⟩,written++bits) ∧
      wipeCap (wipeRecoveredBank ⟨.ready,⟨[],x⟩,⟨[],y⟩,⟨bits.reverse,[]⟩,
          ⟨(packet bits).reverse++out,[]⟩⟩ bank) ≤ requestWipeBudget m D k q.length := by
  let n := m+1
  let bits := canonicalBits n ((f*g).coeff k).val
  let mod := (encode n 0 0 p).map Digit.p
  let master : WordHead := ⟨[],mod⟩
  let req : PackedHead := ⟨pre,packet q++post⟩
  let after : PackedHead := ⟨(packet q).reverse++pre,post⟩
  let reset := restartFrom r b master req
  have E : iteratedCoeffTick (.boundary r b master req) = (.restart reset,[]) := by
    cases q <;> rfl
  obtain ⟨u,t,hu,U,ready,mas,sink,reqs,R⟩ := reuseCoefficientBank r b x y mod q pre post rx ry
  change execute coeffRestartTick u reset = (t,[]) at U
  have width : mod.length = n := by simp [mod,encode_length]
  rw [width] at hu R
  let s := rawBinaryInput x y mod q (canonicalBits n 0)
  obtain ⟨u',hu',V⟩ := restartBridge reset u (by rw [U]; simp [restartDone,ready])
  rw [U] at V
  change execute iteratedCoeffTick u' (.restart reset) = (beginPass t,[]) at V
  have V' : execute iteratedCoeffTick u' (.restart reset) = (.pass (.eval s ⟨out,[]⟩) master after,[]) := by
    simpa only [beginPass,R,sink,ro,mas,reqs,s,master,after] using V
  obtain ⟨j,bank,w,hj,J,live⟩ := oneSharedPassWithCells f g m D k x y q out hm hp hk hx hy hv
  let endR : CoefficientRecovery := ⟨.ready,⟨[],x⟩,⟨[],y⟩,⟨bits.reverse,[]⟩,⟨(packet bits).reverse++out,[]⟩⟩
  change execute sharedCoeffTick j (.eval s ⟨out,[]⟩) = (.done endR bank,w++bits) at J
  obtain ⟨j',hj',K⟩ := passBridge (.eval s ⟨out,[]⟩) master after j (by rw [J]; rfl)
  rw [J] at K
  refine ⟨(u'+j')+1,bank,w,by omega,?_,?_,?_⟩
  · unfold iterationBudget
    omega
  · change execute iteratedCoeffTick _ (.boundary r b master req) = _
    rw [execute.eq_2,E]
    dsimp only
    rw [execute_add,V']
    dsimp only
    exact K
  · have H := wipeRecoveredUpper endR bank
    change wipeCap (wipeRecoveredBank endR bank) ≤ _
    change retiredCells bank endR.result ≤ _ at live
    unfold requestWipeBudget
    omega

/-- A proof-side relation recording the real bank at one nonempty-request
boundary of a verified execution. These receipt values are not computed
or stored by the controller. -/
def resetVisit (start : IteratedCoeff) (t cap : Nat) : Prop :=
  ∃ r b master req, (execute iteratedCoeffTick t start).1 = .boundary r b master req ∧
    req.rest ≠ [] ∧ cap = wipeCap (wipeRecoveredBank r b)

def requestStream (qs : List (Nat × List Bool)) : List PackedCell :=
  qs.flatMap (fun q => packet q.2)

noncomputable def coefficientStream {p : Nat} (f g : Polynomial (ZMod p)) (n : Nat)
    (qs : List (Nat × List Bool)) : List PackedCell :=
  qs.flatMap (fun q => packet (canonicalBits n ((f*g).coeff q.1).val))

noncomputable def iterationCharges (m D x y : Nat) (qs : List (Nat × List Bool)) :=
  (qs.map (fun q => iterationBudget m D q.1 q.2.length x y)).sum

private def recoveredAt (x y : List Bool) (res : WordHead) (sink : PackedHead) : CoefficientRecovery :=
  ⟨.ready,⟨[],x⟩,⟨[],y⟩,res,sink⟩

private def loopStart (x y src : List Bool) (res : WordHead) (out pre requests : List PackedCell)
    (bank : RetiredCoeffBank) : IteratedCoeff :=
  .boundary (recoveredAt x y res ⟨out,[]⟩) bank ⟨[],src⟩ ⟨pre,requests⟩

private theorem packetNonempty (q : List Bool) (tail : List PackedCell) : packet q++tail ≠ [] := by
  simp [packet,List.append_assoc]

private def shiftReceipt (d : Nat) (receipt : Nat × Nat) : Nat × Nat :=
  (d+receipt.1,receipt.2)

private theorem orderedShift (d : Nat) (rs : List (Nat × Nat))
    (h : rs.Pairwise (fun a b => a.1 < b.1)) :
    (rs.map (shiftReceipt d)).Pairwise (fun a b => a.1 < b.1) := by
  rw [List.pairwise_map]
  exact h.imp (fun {_ _} w => by simp only [shiftReceipt]; omega)

/-- This version also allows a previously retired bank and a nonempty
sink prefix, so the proof invariant matches the actual return boundary.
The formal receipt times are strictly ordered and each is a real visited
boundary of the same execution. -/
private theorem fromRestored {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (m D : Nat)
    (x y : List Bool) (qs : List (Nat × List Bool)) (res : WordHead)
    (out pre : List PackedCell) (oldBank : RetiredCoeffBank)
    (hm : 0 < m) (hp : p ≤ 2^m)
    (hx : x = rawDenseWords m (ascCoeff f 0 (D+1))) (hy : y = rawDenseWords m (ascCoeff g 0 (D+1)))
    (valid : ∀ q ∈ qs, q.1 ≤ D ∧ represented id q.2 = q.1)
    (cap : Nat)
    (oldCap : wipeCap (wipeRecoveredBank (recoveredAt x y res ⟨out,[]⟩) oldBank) ≤ cap)
    (rowCap : ∀ q ∈ qs, requestWipeBudget m D q.1 q.2.length ≤ cap) :
    let n := m+1
    let src := (encode n 0 0 p).map Digit.p
    let start := loopStart x y src res out pre (requestStream qs) oldBank
    let answers := coefficientStream f g n qs
    ∃ (steps : Nat) (bank : RetiredCoeffBank) (finalRes : WordHead) (written : List Bool) (receipts : List (Nat × Nat)),
      steps ≤ iterationCharges m D x.length y.length qs + (receipts.map Prod.snd).sum +
        out.length + answers.length + 2 ∧
      receipts.length = qs.length ∧ receipts.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ a ∈ receipts, a.1 < steps ∧ resetVisit start a.1 a.2) ∧
      (∀ a ∈ receipts, a.2 ≤ cap) ∧
      execute iteratedCoeffTick steps start =
        (.done (recoveredAt x y finalRes ⟨[],out.reverse++answers⟩) bank ⟨[],src⟩
          ⟨(requestStream qs).reverse++pre,[]⟩,written) := by
  let n := m+1
  let src := (encode n 0 0 p).map Digit.p
  induction qs generalizing res out pre oldBank with
  | nil =>
    refine ⟨out.length+2,oldBank,res,[],[],by simp [iterationCharges,coefficientStream],rfl,.nil,by simp,by simp,?_⟩
    · have R := sealRun (recoveredAt x y res ⟨out,[]⟩) oldBank ⟨[],src⟩ ⟨pre,[]⟩ out []
      change execute iteratedCoeffTick ((out.length+1)+1) (loopStart x y src res out pre [] oldBank) = _
      rw [execute.eq_2]
      simp only [loopStart,iteratedCoeffTick,List.nil_append]
      exact R
  | cons qr qs ih =>
    rcases qr with ⟨k,q⟩
    obtain ⟨hk,hv⟩ := valid (k,q) List.mem_cons_self
    let b := canonicalBits n ((f*g).coeff k).val
    let prior := (packet b).reverse++out
    let seen := (packet q).reverse++pre
    let r := recoveredAt x y res ⟨out,[]⟩
    let s := loopStart x y src res out pre (requestStream ((k,q)::qs)) oldBank
    let charge := wipeCap (wipeRecoveredBank r oldBank)
    obtain ⟨d,nextBank,w,hd,bd,E,newCap⟩ := oneIteration f g m D k x y q pre (requestStream qs) out r oldBank
      hm hp hk hx hy hv rfl rfl rfl
    let next := loopStart x y src ⟨b.reverse,[]⟩ prior seen (requestStream qs) nextBank
    change execute iteratedCoeffTick d s = (next,w++b) at E
    obtain ⟨k',bank',finalRes,V,led,bound,count,ordered,visits,caps,Exec⟩ := ih ⟨b.reverse,[]⟩ prior seen nextBank
      (fun z hz => valid z (List.mem_cons_of_mem _ hz))
      (Nat.le_trans newCap (rowCap (k,q) List.mem_cons_self))
      (fun z hz => rowCap z (List.mem_cons_of_mem _ hz))
    change execute iteratedCoeffTick k' next = _ at Exec
    let receipts := (0,charge)::led.map (shiftReceipt d)
    refine ⟨d+k',bank',finalRes,(w++b)++V,receipts,?_,?_,?_,?_,?_,?_⟩
    · have hcharge : (receipts.map Prod.snd).sum = charge+(led.map Prod.snd).sum := by
        simp [receipts,List.map_map,Function.comp_def,shiftReceipt]
      change _ ≤ iterationCharges m D x.length y.length ((k,q)::qs) + (receipts.map Prod.snd).sum +
        out.length + (coefficientStream f g n ((k,q)::qs)).length + 2
      rw [hcharge]
      simp only [iterationCharges,List.map_cons,List.sum_cons,coefficientStream,List.flatMap_cons,List.length_append]
      change _ ≤ iterationBudget m D k q.length x.length y.length + iterationCharges m D x.length y.length qs +
        (charge+(led.map Prod.snd).sum)+out.length+
        ((packet b).length+(coefficientStream f g n qs).length)+2
      change d ≤ iterationBudget m D k q.length x.length y.length + charge at bd
      change k' ≤ iterationCharges m D x.length y.length qs + (led.map Prod.snd).sum +
        prior.length+(coefficientStream f g n qs).length+2 at bound
      simp only [prior,List.length_append,List.length_reverse] at bound
      omega
    · simp [receipts,count]
    · apply List.pairwise_cons.mpr
      refine ⟨?_,orderedShift d led ordered⟩
      intro c hc
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hc
      simp only [shiftReceipt]
      omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · refine ⟨by omega,r,oldBank,⟨[],src⟩,⟨pre,packet q++requestStream qs⟩,rfl,packetNonempty _ _,rfl⟩
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
        obtain ⟨when,rr,bb,master,req,check,H,C⟩ := visits c hc
        refine ⟨by simp only [shiftReceipt]; omega,rr,bb,master,req,?_,H,C⟩
        change (execute iteratedCoeffTick (d+c.1) s).1 = _
        rw [execute_add,E]
        exact check
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · exact oldCap
      · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ht
        exact caps c hc
    · change execute iteratedCoeffTick _ s = _
      rw [execute_add,E]
      dsimp only
      rw [Exec]
      simp [recoveredAt,prior,seen,coefficientStream,requestStream,List.reverse_append,List.append_assoc,b,n]

/-- At first use, the single work bank is blank. The same representation
is used for subsequent iterations after actual arithmetic. -/
def blankCoefficientBank : RetiredCoeffBank :=
  ⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩,
    ⟨.abc,⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩,⟨[],[]⟩,⟨[],[]⟩,[],[]⟩,
    ⟨⟨[],[]⟩,⟨[],[]⟩,⟨[],[]⟩⟩⟩

/-- Only one master modulus and one pair of raw input tapes are supplied.
The finite request stream need not have an external length header. -/
def iteratedCoeffInput (x y src : List Bool) (requests : List PackedCell) : IteratedCoeff :=
  loopStart x y src ⟨[],[]⟩ [] [] requests blankCoefficientBank

private theorem memberLeSum (xs : List Nat) (v : Nat) (h : v ∈ xs) : v ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rcases List.mem_cons.mp h with rfl | hz
    · simp [List.sum_cons]
    · have H := ih hz
      simp only [List.sum_cons]
      omega

/-- Any finite, valid binary request stream runs on one physical bank and
emits the exact requested polynomial coefficients in order, even with
repetition. The single output is rewound, the original inputs and master
are restored, and the request tape ends at blank. Costs are the witnessed
geometry of each reset plus previously charged stages and actual output
rewind. No uniform workspace footprint or fast arithmetic is asserted. -/
theorem iteratedCoefficientQueries {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (m D : Nat)
    (x y : List Bool) (requests : List PackedCell) (qs : List (Nat × List Bool))
    (hm : 0 < m) (hp : p ≤ 2^m)
    (hx : x = rawDenseWords m (ascCoeff f 0 (D+1))) (hy : y = rawDenseWords m (ascCoeff g 0 (D+1)))
    (hr : requests = requestStream qs) (valid : ∀ q ∈ qs, q.1 ≤ D ∧ represented id q.2 = q.1) :
    let n := m+1
    let src := (encode n 0 0 p).map Digit.p
    let start := iteratedCoeffInput x y src requests
    let answers := coefficientStream f g n qs
    ∃ (steps : Nat) (bank : RetiredCoeffBank) (finalRes : WordHead) (written : List Bool) (receipts : List (Nat × Nat)),
      steps ≤ iterationCharges m D x.length y.length qs + (receipts.map Prod.snd).sum + answers.length + 2 ∧
      receipts.length = qs.length ∧ receipts.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ a ∈ receipts, a.1 < steps ∧ resetVisit start a.1 a.2) ∧
      execute iteratedCoeffTick steps start =
        (.done ⟨.ready,⟨[],x⟩,⟨[],y⟩,finalRes,⟨[],answers⟩⟩ bank ⟨[],src⟩ ⟨requests.reverse,[]⟩,written) := by
  subst requests
  let firstCap := wipeCap (wipeRecoveredBank (recoveredAt x y ⟨[],[]⟩ ⟨[],[]⟩) blankCoefficientBank)
  let budgets := qs.map (fun q => requestWipeBudget m D q.1 q.2.length)
  let cap := firstCap+budgets.sum
  have old : firstCap ≤ cap := by unfold cap; omega
  have rows (q) (h : q ∈ qs) : requestWipeBudget m D q.1 q.2.length ≤ cap := by
    have H := memberLeSum budgets _ (List.mem_map.mpr ⟨q,h,rfl⟩)
    unfold cap
    omega
  obtain ⟨steps,bank,res,w,led,H,N,O,V,_,R⟩ :=
    fromRestored f g m D x y qs ⟨[],[]⟩ [] [] blankCoefficientBank hm hp hx hy valid cap old rows
  refine ⟨steps,bank,res,w,led,?_,N,O,V,?_⟩
  · simpa only [List.length_nil,Nat.add_zero] using H
  · simpa only [iteratedCoeffInput,recoveredAt,List.reverse_nil,List.nil_append,List.append_nil] using R

/-- A supplied request stream for all coefficients from zero to the degree
cap, in their usual dense order. Its construction is outside the theorem. -/
def denseProductRequests (D queryWidth : Nat) : List (Nat × List Bool) :=
  (List.range (D+1)).map (fun k => (k,canonicalBits queryWidth k))

private theorem denseRequestsValid (D c : Nat) (hc : D < 2^c) :
    ∀ q ∈ denseProductRequests D c, q.1 ≤ D ∧ represented id q.2 = q.1 := by
  intro q hq
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
  have K : k ≤ D := Nat.le_of_lt_succ (List.mem_range.mp hk)
  refine ⟨K,?_⟩
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read c k 0 0 (K.trans_lt hc) (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- Specialization to the complete dense product: with a supplied stream
requesting all degrees through D, the result consists of exactly those
product coefficients in order. The degree condition accounts for all
unwritten higher coefficients. This is still only the schoolbook path. -/
theorem wholeDenseProductRun {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (m D c : Nat)
    (x y : List Bool) (hm : 0 < m) (hp : p ≤ 2^m) (hc : D < 2^c)
    (hdeg : (f*g).natDegree ≤ D)
    (hx : x = rawDenseWords m (ascCoeff f 0 (D+1))) (hy : y = rawDenseWords m (ascCoeff g 0 (D+1))) :
    let n := m+1
    let qs := denseProductRequests D c
    let src := (encode n 0 0 p).map Digit.p
    let requests := requestStream qs
    let start := iteratedCoeffInput x y src requests
    let answers := packNat n (ascCoeff (f*g) 0 (D+1))
    (∀ k > D, (f*g).coeff k = 0) ∧
    ∃ (steps : Nat) (bank : RetiredCoeffBank) (finalRes : WordHead) (written : List Bool)
      (receipts : List (Nat × Nat)),
      steps ≤ iterationCharges m D x.length y.length qs + (receipts.map Prod.snd).sum + answers.length + 2 ∧
      receipts.length = D+1 ∧ receipts.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ a ∈ receipts, a.1 < steps ∧ resetVisit start a.1 a.2) ∧
      execute iteratedCoeffTick steps start =
        (.done ⟨.ready,⟨[],x⟩,⟨[],y⟩,finalRes,⟨[],answers⟩⟩ bank ⟨[],src⟩ ⟨requests.reverse,[]⟩,written) := by
  let qs := denseProductRequests D c
  have L : qs.length = D+1 := by simp [qs,denseProductRequests]
  have E : coefficientStream f g (m+1) qs = packNat (m+1) (ascCoeff (f*g) 0 (D+1)) := by
    simp [coefficientStream,packNat,ascCoeff,qs,denseProductRequests,List.range_eq_range',List.flatMap_map]
  refine ⟨fun k hk => Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hk),?_⟩
  have R := iteratedCoefficientQueries f g m D x y (requestStream qs) qs hm hp hx hy rfl (denseRequestsValid D c hc)
  dsimp only at R ⊢
  rw [E,L] at R
  exact R


private theorem sumByBound (rs : List (Nat × Nat)) (B : Nat)
    (h : ∀ a ∈ rs, a.2 ≤ B) : (rs.map Prod.snd).sum ≤ rs.length*B := by
  induction rs with
  | nil => simp
  | cons a rs ih =>
    have H := h a List.mem_cons_self
    have I := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simpa only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm] using Nat.add_le_add H I

/-- Closed per-iteration stage bound, excluding erasure but including
all other transitions, when the request width is at most c. -/
def uniformIterationBudget (m D c : Nat) :=
  uniformRawBudget m D c + recoveryBudget m (m*(D+1)) (m*(D+1)) + 2*(m+1)+2*c+11

private theorem rawInputLength (m : Nat) (xs : List Nat) :
    (rawDenseWords m xs).length = m*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [rawDenseWords,List.map_cons,List.flatten_cons,List.length_append,canonicalBits_length,
      List.length_cons,Nat.mul_succ]
    change m+(rawDenseWords m xs).length = _
    rw [ih,Nat.add_comm]

private theorem uniformStages (m D c : Nat) (qs : List (Nat × List Bool))
    (valid : ∀ q ∈ qs, q.1 ≤ D) (width : ∀ q ∈ qs, q.2.length ≤ c) :
    iterationCharges m D (m*(D+1)) (m*(D+1)) qs ≤ qs.length*uniformIterationBudget m D c := by
  induction qs with
  | nil => simp [iterationCharges]
  | cons q qs ih =>
    have H := rawBudgetUniform m D q.1 q.2.length c (valid q List.mem_cons_self) (width q List.mem_cons_self)
    have W := width q List.mem_cons_self
    have Q : iterationBudget m D q.1 q.2.length (m*(D+1)) (m*(D+1)) ≤ uniformIterationBudget m D c := by
      unfold iterationBudget uniformIterationBudget
      omega
    have I := ih (fun q h => valid q (List.mem_cons_of_mem _ h)) (fun q h => width q (List.mem_cons_of_mem _ h))
    simp only [iterationCharges,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (qs.length*uniformIterationBudget m D c) (uniformIterationBudget m D c)]
    exact Nat.add_le_add Q I

private theorem answerLength {p : Nat} (f g : Polynomial (ZMod p)) (n : Nat) (qs : List (Nat × List Bool)) :
    (coefficientStream f g n qs).length = (n+1)*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change (packet (canonicalBits n ((f*g).coeff q.1).val) ++ coefficientStream f g n qs).length = _
    rw [List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp [packet,canonicalBits_length,Nat.add_comm]

/-- Uniform charge for every real reachable reset in the same iterative
schoolbook controller. Only the degree cap, coefficient width, and an
upper bound on binary request width enter the reset cap; there is no
dependence on the number of earlier queries or the length of the
already-written output. Receipts still identify the real visited
boundaries. This is not a bound for fast multiplication. -/
theorem uniformIteratedCoefficientQueries {p : Nat} [NeZero p] (f g : Polynomial (ZMod p))
    (m D c : Nat) (x y : List Bool) (requests : List PackedCell) (qs : List (Nat × List Bool))
    (hm : 0 < m) (hp : p ≤ 2^m)
    (hx : x = rawDenseWords m (ascCoeff f 0 (D+1))) (hy : y = rawDenseWords m (ascCoeff g 0 (D+1)))
    (hr : requests = requestStream qs) (valid : ∀ q ∈ qs, q.1 ≤ D ∧ represented id q.2 = q.1)
    (width : ∀ q ∈ qs, q.2.length ≤ c) :
    let n := m+1
    let src := (encode n 0 0 p).map Digit.p
    let start := iteratedCoeffInput x y src requests
    let answers := coefficientStream f g n qs
    ∃ (steps : Nat) (bank : RetiredCoeffBank) (finalRes : WordHead) (written : List Bool)
      (receipts : List (Nat × Nat)),
      steps ≤ qs.length*(uniformIterationBudget m D c + uniformWipeBudget m D c + (m+2)) + 2 ∧
      receipts.length = qs.length ∧ receipts.Pairwise (fun a b => a.1 < b.1) ∧
      (∀ a ∈ receipts, a.1 < steps ∧ resetVisit start a.1 a.2 ∧ a.2 ≤ uniformWipeBudget m D c) ∧
      execute iteratedCoeffTick steps start =
        (.done ⟨.ready,⟨[],x⟩,⟨[],y⟩,finalRes,⟨[],answers⟩⟩ bank ⟨[],src⟩ ⟨requests.reverse,[]⟩,written) := by
  subst requests
  let B := uniformWipeBudget m D c
  let initial := recoveredAt x y ⟨[],[]⟩ ⟨[],[]⟩
  have P := wipeRecoveredUpper initial blankCoefficientBank
  have Z : retiredCells blankCoefficientBank initial.result = 0 := rfl
  rw [Z] at P
  have old : wipeCap (wipeRecoveredBank initial blankCoefficientBank) ≤ B := by
    unfold B uniformWipeBudget
    omega
  have rows (q) (h : q ∈ qs) : requestWipeBudget m D q.1 q.2.length ≤ B :=
    requestWipeUniform m D q.1 q.2.length c (valid q h).1 (width q h)
  obtain ⟨steps,bank,res,w,led,H,N,O,V,C,R⟩ :=
    fromRestored f g m D x y qs ⟨[],[]⟩ [] [] blankCoefficientBank hm hp hx hy valid B old rows
  have T := sumByBound led B C
  rw [N] at T
  change (led.map Prod.snd).sum ≤ qs.length*uniformWipeBudget m D c at T
  simp only [List.length_nil,Nat.add_zero] at H
  have xl : x.length = m*(D+1) := by rw [hx,rawInputLength]; simp [ascCoeff]
  have yl : y.length = m*(D+1) := by rw [hy,rawInputLength]; simp [ascCoeff]
  rw [xl,yl,answerLength] at H
  change steps ≤ iterationCharges m D (m*(D+1)) (m*(D+1)) qs +
    (led.map Prod.snd).sum + (m+2)*qs.length + 2 at H
  have E := uniformStages m D c qs (fun q h => (valid q h).1) width
  refine ⟨steps,bank,res,w,led,?_,N,O,?_,?_⟩
  · rw [Nat.mul_add,Nat.mul_add,Nat.mul_comm qs.length (m+2)]
    omega
  · intro a ha
    exact ⟨(V a ha).1,(V a ha).2,C a ha⟩
  · simpa only [iteratedCoeffInput,recoveredAt,List.reverse_nil,List.nil_append,List.append_nil] using R

end PrimeFieldTapeLedger.ReducedAddTape
