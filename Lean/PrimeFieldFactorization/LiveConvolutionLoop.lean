import PrimeFieldFactorization.TwoConvolutionHandoff

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- On the valid input path, the selector head drives repetition. At a blank
selector the machine extracts the live accumulator, once, to its return head.
The existing handoff exit goes directly back to the reusable product phase. No fuel, packet count, or word width is read by this rule. -/
def liveConvolutionTick : TwoTermState → TwoTermState × List Bool
  | .first (.product (.halted r) fr out) =>
    match fr.selector.rest with
    | [] => (.second (.extract r fr out),[])
    | _::_ => twoTermTick (.first (.product (.halted r) fr out))
  | .back r fr out => handoffExit .first (twoTermTick (.back r fr out))
  | s => twoTermTick s

private def wrapProduct (fr : PackedFrame) (out : List Bool) (s : MultiplierState) : TwoTermState :=
  .first (.product s fr out)

/-- A component run may stutter after halting. Stop at its first terminal
state rather than crediting padded steps to the outer machine's next phase. -/
private theorem beforeExit {X S : Type} (f : X → X × List Bool) (tick : S → S × List Bool)
    (wrap : X → S) (done : X → Bool) (idle : ∀ x, done x = true → f x = (x,[]))
    (active : ∀ x, done x = false → tick (wrap x) = (wrap (f x).1,(f x).2))
    (n : Nat) (x : X) (h : done (execute f n x).1 = true) :
    ∃ k ≤ n, execute tick k (wrap x) = (wrap (execute f n x).1,(execute f n x).2) := by
  induction n generalizing x with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    cases d : done x with
    | true =>
      have F (j : Nat) : execute f j x = (x,[]) := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [execute.eq_2,idle x d,ih,List.nil_append]
      exact ⟨0,Nat.zero_le _,by rw [F]; rfl⟩
    | false =>
      rw [execute.eq_2] at h
      obtain ⟨k,hk,K⟩ := ih (f x).1 h
      exact ⟨k+1,by omega,by simp only [execute.eq_2,active x d,K]⟩

private theorem beforeHalt (fr : PackedFrame) (out : List Bool) (k : Nat)
    (s : MultiplierState) (h : productDone (execute multiplierTick k s).1 = true) :
    ∃ j ≤ k, execute liveConvolutionTick j (wrapProduct fr out s) =
      (wrapProduct fr out (execute multiplierTick k s).1,(execute multiplierTick k s).2) :=
  beforeExit multiplierTick liveConvolutionTick (wrapProduct fr out) productDone
    (by intro s d; cases s <;> first | rfl | contradiction)
    (by intro s d; cases s <;> first | rfl | contradiction) k s h

private theorem terminalCanonical (q : TapeRoles) (n a x p : Nat)
    (pa py po pm seen bits : List Bool) (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    ∃ q' x' pa' py' po', x' < p ∧
      runFramed n bits.length (cycleFrameAt q n a x p pa py po pm seen bits) =
        cycleFrameAt q' n (residueFold p bits a x) x' p pa' py' po' pm
          (bits.reverse++seen) [] := by
  induction bits generalizing q a x pa py po seen with
  | nil => exact ⟨q,x,pa,py,po,hx,rfl⟩
  | cons b bs ih =>
    let a' := (a+bitN b*x)%p
    let x' := (x+x)%p
    obtain ⟨q',z,u,v,w,hz,H⟩ := ih q.next a' x' po ((canonicalBits n a).reverse++pa)
      ((canonicalBits n x).reverse++py) (b::seen) (Nat.mod_lt _ (by omega))
      (Nat.mod_lt _ (by omega))
    refine ⟨q',z,u,v,w,hz,?_⟩
    change runFramed n bs.length (nextCycle n _) = _
    rw [framedCycleNext q n a x p pa py po pm seen b bs hp ha hx]
    simpa only [a',x',residueFold,List.reverse_cons,List.append_assoc,List.singleton_append] using H

private theorem coordY (n a x p : Nat) :
    (encode n a x p).map Digit.y = canonicalBits n x := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (low x)) (ih (a/2) (x/2) (p/2))

private theorem coordP (n a x p : Nat) :
    (encode n a x p).map Digit.p = canonicalBits n p := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (low p)) (ih (a/2) (x/2) (p/2))

private theorem newMount (q : TapeRoles) (n a old x p : Nat)
    (pa py po pm seen bits : List Bool) :
    stageFrame (cycleFrameAt q n a old p pa py po pm seen [])
      ⟨py,canonicalBits n x⟩ ⟨seen,bits⟩ [.start] =
    cycleFrameAt q n a x p pa py po pm seen bits := by
  simp only [stageFrame,selectNextTerm,cycleFrameAt,select_issue,coordY,coordP,encoded_left]

private theorem bitsValue (n y : Nat) (hy : y < 2^n) :
    represented id (canonicalBits n y) = y := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read n y 0 0 hy (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem foldValue (p : Nat) (bits : List Bool) (a x : Nat) (ha : a < p) :
    residueFold p bits a x = (a+represented id bits*x)%p := by
  induction bits generalizing a x with
  | nil => simp [residueFold,represented,Nat.mod_eq_of_lt ha]
  | cons b bs ih =>
    rw [residueFold,ih _ _ (Nat.mod_lt _ (by omega)),represented]
    simp only [id_eq,Nat.mod_add_mod]
    let t := represented id bs
    change (a+bitN b*x+t*((x+x)%p))%p = (a+(bitN b+2*t)*x)%p
    calc
      _ = (a+bitN b*x+(t*((x+x)%p))%p)%p := (Nat.add_mod_mod _ _ _).symm
      _ = (a+bitN b*x+t*(x+x))%p := by rw [Nat.mul_mod_mod,Nat.add_mod_mod]
      _ = _ := by simp [Nat.add_mul,Nat.mul_add,Nat.two_mul,Nat.add_assoc]

/-- Packed streams mounted at the current heads. Their suffixes may
contain arbitrary cells, including malformed ones: the loop never reads them. -/
def livePackets (n : Nat) (ts : List (Nat × Nat)) (seen : List Bool)
    (lx ly rx ry : List PackedCell) : PackedFrame :=
  ⟨⟨seen,List.replicate ts.length false⟩,⟨lx,pairedPrefixX n ts++rx⟩,⟨ly,pairedPrefixY n ts++ry⟩⟩

private theorem oneHandoff (q : TapeRoles) (n a old x y p : Nat)
    (pa py po pm mul sel out : List Bool) (xs ys rx ry : List PackedCell) (tail : List Bool) :
    let r := cycleFrameAt q n a old p pa py po pm mul []
    let s := cycleFrameAt q n a x p pa py po pm mul (canonicalBits n y)
    let fr : PackedFrame := ⟨⟨sel,false::tail⟩,⟨xs,packet (canonicalBits n x)++rx⟩,
      ⟨ys,packet (canonicalBits n y)++ry⟩⟩
    let fr' : PackedFrame := ⟨⟨false::sel,tail⟩,⟨(packet (canonicalBits n x)).reverse++xs,rx⟩,
      ⟨(packet (canonicalBits n y)).reverse++ys,ry⟩⟩
    execute liveConvolutionTick (2*n+3) (wrapProduct fr out (.halted r)) =
      (wrapProduct fr' out (.boundary s),[]) := by
  let r := cycleFrameAt q n a old p pa py po pm mul []
  have H := convolutionHandoffWith .first liveConvolutionTick (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) r sel tail xs ys rx ry (canonicalBits n x) (canonicalBits n y)
    (canonicalBits n old) py mul out (by simp only [canonicalBits_length])
    (by simp only [canonicalBits_length])
    (by simp only [r,cycleFrameAt,select_issue,coordY]) rfl rfl
  simpa only [canonicalBits_length,r,newMount,wrapProduct] using H

private theorem oneProduct (q : TapeRoles) (n a x y p : Nat) (pa py po pm seen out : List Bool)
    (fr : PackedFrame) (hp : p < 2^n) (ha : a < p) (hx : x < p) (hy : y < 2^n) :
    ∃ k z q' x' pa' py' po', k ≤ (12*n+20)*n+1 ∧ x' < p ∧
      execute liveConvolutionTick k
        (wrapProduct fr out (.boundary (cycleFrameAt q n a x p pa py po pm seen (canonicalBits n y)))) =
      (wrapProduct fr out (.halted (cycleFrameAt q' n ((a+y*x)%p) x' p pa' py' po' pm
        ((canonicalBits n y).reverse++seen) [])),z) := by
  let bits := canonicalBits n y
  let s := cycleFrameAt q n a x p pa py po pm seen bits
  obtain ⟨len,leLen,z,R⟩ := closedMultiplier q n a x p pa py po pm seen bits hp ha hx
  change execute multiplierTick len (.boundary s) = (.halted (runFramed n bits.length s),z) at R
  obtain ⟨k,hk,K⟩ := beforeHalt fr out len (.boundary s) (by rw [R]; rfl)
  rw [R] at K
  have B : bits.length = n := canonicalBits_length _ _
  rw [B] at leLen
  obtain ⟨q',x',pa',py',po',hx',T⟩ := terminalCanonical q n a x p pa py po pm seen bits hp ha hx
  change runFramed n bits.length s = _ at T
  rw [foldValue p bits a x ha,bitsValue n y hy] at T
  rw [T] at K
  exact ⟨k,z,q',x',pa',py',po',by omega,hx',K⟩

private theorem terminalDrain (r : CycleFrame) (fr : PackedFrame) (pre bits out : List Bool) :
    execute liveConvolutionTick (bits.length+1) (.second (.extract (issueAcc r ⟨pre,bits⟩) fr out)) =
      (.second (.finished (issueAcc r ⟨bits.reverse++pre,[]⟩) fr (bits.reverse++out)),bits) := by
  induction bits generalizing pre out with
  | nil => simp [execute,liveConvolutionTick,twoTermTick,denseAccTick,scalarIOTick,issueAcc_select]
  | cons b tail ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [liveConvolutionTick,twoTermTick,denseAccTick,scalarIOTick,issueAcc_roles,
      issueAcc_select,WordHead.advance,issueAcc_issue,ih]
    simp [List.reverse_cons,List.append_assoc]

private theorem finalDrain (r : CycleFrame) (fr : PackedFrame) (out : List Bool)
    (he : fr.selector.rest = []) :
    let h := (selectRoles r.roles r.tapes).t0
    execute liveConvolutionTick (h.rest.length+2) (wrapProduct fr out (.halted r)) =
      (.second (.finished (issueAcc r ⟨h.rest.reverse++h.past,[]⟩) fr (h.rest.reverse++out)),h.rest) := by
  let h := (selectRoles r.roles r.tapes).t0
  have E : (⟨h.past,h.rest⟩ : WordHead) = h := by cases h; rfl
  have T := terminalDrain r fr h.past h.rest out
  rw [E,physicalIssueSelect] at T
  dsimp only
  rw [execute.eq_2]
  simp only [wrapProduct,liveConvolutionTick,he,List.nil_append]
  exact T

/-- All per-term upper bounds are for transitions of the same controller:
a measured handoff/delegation and the coefficient multiplier through its
first halt, not a simulator reset between terms. -/
def liveTermCap (n : Nat) := (2*n+3)+((12*n+20)*n+1)

/-- Ordinary (unreduced) sum of products for a packed coefficient diagonal. -/
def packedDotValue (ts : List (Nat × Nat)) : Nat :=
  (ts.map (fun t => t.1*t.2)).sum

/-- Exact packed-head state after a complete traversal, including both
accumulated input prefixes and both untouched suffixes. -/
def drainedPackets (n : Nat) (ts : List (Nat × Nat)) (sel : List Bool)
    (lx ly rx ry : List PackedCell) : PackedFrame :=
  ⟨⟨List.replicate ts.length false ++ sel,[]⟩,
    ⟨(pairedPrefixX n ts).reverse++lx,rx⟩,⟨(pairedPrefixY n ts).reverse++ly,ry⟩⟩

private theorem nextPackets (q : TapeRoles) (n a old x y p : Nat)
    (ts : List (Nat × Nat)) (pa py po pm mul sel out : List Bool)
    (lx ly rx ry : List PackedCell) :
    let fr := livePackets n ((x,y)::ts) sel lx ly rx ry
    let fr' := livePackets n ts (false::sel) ((packet (canonicalBits n x)).reverse++lx)
      ((packet (canonicalBits n y)).reverse++ly) rx ry
    execute liveConvolutionTick (2*n+3)
      (.first (.product (.halted (cycleFrameAt q n a old p pa py po pm mul [])) fr out)) =
      (.first (.product (.boundary (cycleFrameAt q n a x p pa py po pm mul (canonicalBits n y))) fr' out),[]) := by
  simpa only [livePackets,pairedPrefixX,pairedPrefixY,packNat,List.map_cons,List.flatMap_cons,
    List.length_cons,List.replicate_succ,List.append_assoc,wrapProduct] using
    oneHandoff q n a old x y p pa py po pm mul sel out lx ly (pairedPrefixX n ts++rx)
      (pairedPrefixY n ts++ry) (List.replicate ts.length false)

private theorem drainedCons (n x y : Nat) (ts : List (Nat × Nat)) (sel : List Bool)
    (lx ly rx ry : List PackedCell) :
    drainedPackets n ts (false::sel) ((packet (canonicalBits n x)).reverse++lx)
      ((packet (canonicalBits n y)).reverse++ly) rx ry =
    drainedPackets n ((x,y)::ts) sel lx ly rx ry := by
  simp only [drainedPackets,List.length_cons,List.replicate_succ',List.append_assoc,
    List.singleton_append,pairedPrefixX,pairedPrefixY,packNat,List.map_cons,List.flatMap_cons,
    List.reverse_append]

private theorem foldHead (p a x y : Nat) (ts : List (Nat × Nat)) :
    ((a+y*x)%p+packedDotValue ts)%p = (a+packedDotValue ((x,y)::ts))%p := by
  simp only [Nat.mod_add_mod,packedDotValue,List.map_cons,List.sum_cons,Nat.mul_comm y x,Nat.add_assoc]

private theorem untilSwitch {X S : Type} (f : X → X × List Bool)
    (tickS : S → S × List Bool) (start finish : X → S) (done : X → Bool)
    (idle : ∀ x, done x = true → f x = (x,[]))
    (active : ∀ x, done x = false → tickS (start x) = (start (f x).1,(f x).2))
    (finishStep : ∀ x, done x = true → tickS (start x) = (finish x,[]))
    (n : Nat) (x : X) (h : done (execute f n x).1 = true) :
    ∃ k ≤ n+1, execute tickS k (start x) = (finish (execute f n x).1,(execute f n x).2) := by
  obtain ⟨k,hk,K⟩ := beforeExit f tickS start done idle active n x h
  refine ⟨k+1,by omega,?_⟩
  rw [execute_add,K]
  dsimp only
  simp only [execute.eq_2,finishStep _ h,execute.eq_1,List.append_nil]

private theorem pairIdle (s : PairLoader) (h : decide (s.mode = PairMode.ready) = true) :
    pairLoadTick s = (s,[]) := by simp [pairLoadTick,of_decide_eq_true h]

private theorem routeIdle (s : DoubleRoute) (h : decide (s.mode = HandoffMode.ready) = true) :
    doubleRouteTick s = (s,[]) := by simp [doubleRouteTick,of_decide_eq_true h]


/-- Enter the first multiply through the original packed input loader: no
spare stale power word, pre-halted multiplier, or supplied output is needed. -/
private theorem bootstrapFirst (n a p : Nat) (ps : List (Nat × Nat)) (x y : Nat) (sx sy : List Nat)
    (selectorPast tail px py z pre out pm : List Bool) (lx ly : List PackedCell) :
    let fr : PackedFrame := ⟨⟨false::(List.replicate ps.length true++selectorPast),tail⟩,
      ⟨(packet (canonicalBits n x)).reverse++(pairedPrefixX n ps).reverse++lx,packNat n sx⟩,
      ⟨(packet (canonicalBits n y)).reverse++(pairedPrefixY n ps).reverse++ly,packNat n sy⟩⟩
    ∃ k ≤ (n+2)*ps.length+2*n+6,
      execute liveConvolutionTick k
        (.first (packedAccInput n a p ps x y sx sy selectorPast tail px py z pre out pm lx ly)) =
        (.first (.product (.boundary
          (cycleFrameAt .abc n a x p z px pre pm py (canonicalBits n y))) fr out),[]) := by
  let input := pairLoadAt n ps x y sx sy selectorPast tail px py lx ly
  let xx := canonicalBits n x
  let yy := canonicalBits n y
  let ports : AccPorts := ⟨⟨pm,(encode n a x p).map Digit.p⟩,⟨z,canonicalBits n a⟩,pre,out⟩
  let fr : PackedFrame := ⟨⟨false::(List.replicate ps.length true++selectorPast),tail⟩,
    ⟨(packet xx).reverse++(pairedPrefixX n ps).reverse++lx,packNat n sx⟩,
    ⟨(packet yy).reverse++(pairedPrefixY n ps).reverse++ly,packNat n sy⟩⟩
  let ldr : PairLoader := ⟨.ready,fr.selector,fr.streamX,fr.streamY,xx.reverse++px,
    yy.reverse++py,List.replicate n (.done (zeroCell false))++[.start],[.stop]⟩
  let rr : DoubleRoute := ⟨.ready,[.start],[],⟨px,xx⟩,⟨py,yy⟩⟩
  have L : execute pairLoadTick ((n+2)*ps.length+(n+2)) input = (ldr,[]) :=
    pairLoadRun n ps x y sx sy selectorPast tail px py lx ly
  have R : execute doubleRouteTick (n+2) (pairRemount ldr) = (rr,[]) :=
    pairRemountRun n xx yy px py (canonicalBits_length _ _) (canonicalBits_length _ _)
  have Ldone : decide ((execute pairLoadTick ((n+2)*ps.length+(n+2)) input).1.mode = PairMode.ready) = true := by
    rw [L]; rfl
  obtain ⟨i,hi,E₁⟩ := untilSwitch pairLoadTick liveConvolutionTick
    (fun s => .first (.loading s ports)) (fun s => .first (.rewind (pairRemount s) (packedFrame s) ports))
    (fun s => decide (s.mode = .ready)) pairIdle (by intro s h; simp [liveConvolutionTick,twoTermTick,denseAccTick,of_decide_eq_false h])
    (by intro s h; simp [liveConvolutionTick,twoTermTick,denseAccTick,of_decide_eq_true h]) _ input Ldone
  rw [L] at E₁
  have Rdone : decide ((execute doubleRouteTick (n+2) (pairRemount ldr)).1.mode = HandoffMode.ready) = true := by
    rw [R]; rfl
  obtain ⟨j,hj,E₂⟩ := untilSwitch doubleRouteTick liveConvolutionTick
    (fun s => .first (.rewind s fr ports))
    (fun s => .first (.product (.boundary (beginAccum s ports)) fr out))
    (fun s => decide (s.mode = .ready)) routeIdle (by intro s h; simp [liveConvolutionTick,twoTermTick,denseAccTick,of_decide_eq_false h])
    (by intro s h; simp [liveConvolutionTick,twoTermTick,denseAccTick,of_decide_eq_true h,ports]) _ (pairRemount ldr) Rdone
  rw [R] at E₂

  have B : packedFrame ldr = fr := rfl
  rw [B] at E₁
  change execute liveConvolutionTick j (.first (.rewind (pairRemount ldr) fr ports)) =
    (.first (.product (.boundary (beginAccum rr ports)) fr out),[]) at E₂
  have X : xx = (encode n a x p).map Digit.y := (coordY n a x p).symm
  have A : canonicalBits n a = (encode n a x p).map Digit.x := (encoded_left n a x p).symm
  have R' : beginAccum rr ports = cycleFrameAt .abc n a x p z px pre pm py yy := by
    simp only [beginAccum,rr,ports,cycleFrameAt,issuePhysical,X,A]
  rw [R'] at E₂
  refine ⟨i+j,by omega,?_⟩
  change execute liveConvolutionTick (i+j) (.first (.loading input ports)) = _
  rw [execute_add,E₁]
  dsimp only
  rw [E₂]
  rfl


/-- Uniform continuation from a real halted multiply, or the same canonical
mounted layout. A diagonal of any length runs without extracting or remounting
its accumulator between terms. The final physical return head, exact packed
prefixes/suffixes, field value, and transition bound all concern one execution. -/
theorem liveConvolutionRun (n p : Nat) (ts : List (Nat × Nat)) (q : TapeRoles)
    (a old : Nat) (pa py po pm mul sel out : List Bool) (lx ly rx ry : List PackedCell)
    (hp : p < 2^n) (ha : a < p) (bounds : ∀ t ∈ ts, t.1 < p ∧ t.2 < 2^n) :
    let ret := canonicalBits n ((a+packedDotValue ts)%p)
    let fr := livePackets n ts sel lx ly rx ry
    let dest := drainedPackets n ts sel lx ly rx ry
    ∃ k r z, k ≤ liveTermCap n * ts.length + (n+2) ∧
      execute liveConvolutionTick k
        (.first (.product (.halted (cycleFrameAt q n a old p pa py po pm mul [])) fr out)) =
        (.second (.finished r dest (ret.reverse++out)),z++ret) ∧
      r.modulus = ⟨pm,canonicalBits n p⟩ ∧ r.left = [.start] ∧ r.here = [] := by
  induction ts generalizing q a old pa py po mul sel lx ly with
  | nil =>
    let r := cycleFrameAt q n a old p pa py po pm mul []
    let fr := livePackets n [] sel lx ly rx ry
    let w := canonicalBits n a
    refine ⟨n+2,issueAcc r ⟨w.reverse++pa,[]⟩,[],by simp,?_,?_,rfl,rfl⟩
    · have R := finalDrain r fr out rfl
      have de : drainedPackets n [] sel lx ly rx ry = livePackets n [] sel lx ly rx ry := by
        simp [drainedPackets,livePackets,pairedPrefixX,pairedPrefixY,packNat]
      simpa only [de,w,r,fr,canonicalBits,wrapProduct,cycleFrameAt,select_issue,encoded_left,
        List.length_map,encode_length,packedDotValue,List.map_nil,List.sum_nil,Nat.add_zero,
        Nat.mod_eq_of_lt ha,List.nil_append] using R
    · simp [r,issueAcc,cycleFrameAt,coordP]
  | cons t ts ih =>
    rcases t with ⟨x,y⟩
    obtain ⟨hx,hy⟩ := bounds (x,y) (by simp)
    let sx := (packet (canonicalBits n x)).reverse++lx
    let sy := (packet (canonicalBits n y)).reverse++ly
    let fr := livePackets n ts (false::sel) sx sy rx ry
    have H := nextPackets q n a old x y p ts pa py po pm mul sel out lx ly rx ry
    obtain ⟨j,z,q',x',pa',py',po',hj,_,P⟩ := oneProduct q n a x y p pa py po pm mul out fr hp ha hx hy
    obtain ⟨k,r,z',hk,K,M,L,R⟩ := ih q' ((a+y*x)%p) x' pa' py' po'
      ((canonicalBits n y).reverse++mul) (false::sel) sx sy (Nat.mod_lt _ (by omega))
      (fun t ht => bounds t (by simp [ht]))
    dsimp only at H K ⊢
    rw [foldHead p a x y ts] at K
    have D := drainedCons n x y ts sel lx ly rx ry
    change drainedPackets n ts (false::sel) sx sy rx ry = _ at D
    rw [D] at K
    simp only [wrapProduct,fr,sx,sy] at P K
    refine ⟨(2*n+3)+(j+k),r,z++z',?_,?_,M,L,R⟩
    · rw [List.length_cons,Nat.mul_succ]
      unfold liveTermCap at *
      omega
    · rw [execute_add,H]
      dsimp only
      rw [execute_add,P]
      dsimp only
      rw [K]
      simp only [List.nil_append,List.append_assoc]


/-- End-to-end scan of a nonempty coefficient diagonal, beginning at the
original packed-input loader, not a pre-computed first product. Optional
skipped pairs and untouched trailing words are accounted for. The selector,
rewinds, assembly, multiply and final drain all run under the same local
transition; input layout creation and the enclosing polynomial algorithm
are outside this bound. This is a schoolbook path, not a fast-multiply tariff. -/
theorem packedLiveConvolution (n p a : Nat) (skipped : List (Nat × Nat)) (x y : Nat)
    (ts : List (Nat × Nat)) (afterX afterY : List Nat)
    (selectorPast px py accPast spare out pm : List Bool) (lx ly : List PackedCell)
    (hp : p < 2^n) (ha : a < p) (hx : x < p) (hy : y < 2^n)
    (bounds : ∀ t ∈ ts, t.1 < p ∧ t.2 < 2^n) :
    let sel := false::(List.replicate skipped.length true++selectorPast)
    let sx := (packet (canonicalBits n x)).reverse++(pairedPrefixX n skipped).reverse++lx
    let sy := (packet (canonicalBits n y)).reverse++(pairedPrefixY n skipped).reverse++ly
    let ret := canonicalBits n ((a+packedDotValue ((x,y)::ts))%p)
    let dest := drainedPackets n ts sel sx sy (packNat n afterX) (packNat n afterY)
    let input := packedAccInput n a p skipped x y (ts.map Prod.fst++afterX) (ts.map Prod.snd++afterY)
      selectorPast (List.replicate ts.length false) px py accPast spare out pm lx ly
    ∃ k r z,
      k ≤ (n+2)*skipped.length+liveTermCap n*(ts.length+1)+(n+5) ∧
      execute liveConvolutionTick k (.first input) =
        (.second (.finished r dest (ret.reverse++out)),z++ret) ∧
      r.modulus = ⟨pm,canonicalBits n p⟩ ∧ r.left = [.start] ∧ r.here = [] ∧
      represented id ret = (a+packedDotValue ((x,y)::ts))%p := by
  let sel := false::(List.replicate skipped.length true++selectorPast)
  let sx := (packet (canonicalBits n x)).reverse++(pairedPrefixX n skipped).reverse++lx
  let sy := (packet (canonicalBits n y)).reverse++(pairedPrefixY n skipped).reverse++ly
  let fr := livePackets n ts sel sx sy (packNat n afterX) (packNat n afterY)
  let input := packedAccInput n a p skipped x y (ts.map Prod.fst++afterX) (ts.map Prod.snd++afterY)
    selectorPast (List.replicate ts.length false) px py accPast spare out pm lx ly
  obtain ⟨j,hj,J⟩ := bootstrapFirst n a p skipped x y (ts.map Prod.fst++afterX)
    (ts.map Prod.snd++afterY) selectorPast (List.replicate ts.length false)
    px py accPast spare out pm lx ly
  have B : execute liveConvolutionTick j (.first input) =
      (.first (.product (.boundary (cycleFrameAt .abc n a x p accPast px spare pm py (canonicalBits n y)))
        fr out),[]) := by
    simpa only [input,fr,livePackets,sel,sx,sy,pairedPrefixX,pairedPrefixY,packNat,List.flatMap_append] using J
  obtain ⟨i,u,q',x',pa',py',po',hi,_,P⟩ :=
    oneProduct .abc n a x y p accPast px spare pm py out fr hp ha hx hy
  obtain ⟨k,r,z,hk,K,M,L,R⟩ := liveConvolutionRun n p ts q' ((a+y*x)%p) x' pa' py' po'
    pm ((canonicalBits n y).reverse++py) sel out sx sy (packNat n afterX) (packNat n afterY)
    hp (Nat.mod_lt _ (by omega)) bounds
  dsimp only at K ⊢
  rw [foldHead p a x y ts] at K
  simp only [wrapProduct,fr,sx,sy,sel] at B P K
  refine ⟨j+(i+k),r,u++z,?_,?_,M,L,R,bitsValue _ _ (Nat.lt_trans (Nat.mod_lt _ (by omega)) hp)⟩
  · rw [Nat.mul_succ]
    unfold liveTermCap at *
    omega
  · rw [execute_add,B]
    dsimp only
    rw [execute_add,P]
    dsimp only
    rw [K]
    simp only [List.nil_append,List.append_assoc]

end PrimeFieldTapeLedger.ReducedAddTape
