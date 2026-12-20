import PrimeFieldFactorization.PackedCoeffProduct
namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Inputs held during packed traversal. The accumulator is a live read
head on a fixed tape, not a value supplied when a product is already known. -/
structure AccPorts where
  modulus : WordHead
  accumulator : WordHead
  arithmeticPast : List Bool
  returnPast : List Bool

def beginAccum (s : DoubleRoute) (u : AccPorts) : CycleFrame :=
  ⟨.abc,⟨u.accumulator,s.power,⟨u.arithmeticPast,[]⟩⟩,
    u.modulus,s.modulus,s.left,s.here⟩

inductive DenseAccState where
  | loading (s : PairLoader) (u : AccPorts)
  | rewind (s : DoubleRoute) (fr : PackedFrame) (u : AccPorts)
  | product (s : MultiplierState) (fr : PackedFrame) (out : List Bool)
  | extract (r : CycleFrame) (fr : PackedFrame) (out : List Bool)
  | finished (r : CycleFrame) (fr : PackedFrame) (out : List Bool)

def productAccReturn (s : MultiplierState) (fr : PackedFrame) (out : List Bool) : DenseAccState :=
  match s with
  | .halted r => .extract r fr out
  | _ => .product s fr out

/-- The remount already restored a blank work suffix with START just to its
left. Launch the existing multiplier with that same physical work head
and existing accumulator; no fresh zero word or product temporary. -/
def denseAccTick : DenseAccState → DenseAccState × List Bool
  | .loading s u =>
    if s.mode = .ready then (.rewind (pairRemount s) (packedFrame s) u,[]) else
      let r := pairLoadTick s
      (.loading r.1 u,r.2)
  | .rewind s fr u =>
    if s.mode = .ready then (.product (.boundary (beginAccum s u)) fr u.returnPast,[]) else
      let r := doubleRouteTick s
      (.rewind r.1 fr u,r.2)
  | .product s fr out =>
    if productDone s then (productAccReturn s fr out,[]) else
      let r := multiplierTick s
      (.product r.1 fr out,r.2)
  | .extract r fr out =>
    match scalarIOTick (.extract r out) with
    | (.extract r' out',bits) => (.extract r' fr out',bits)
    | (.finished r' out',bits) => (.finished r' fr out',bits)
    | _ => (.extract r fr out,[])
  | .finished r fr out => (.finished r fr out,[])

theorem extractionAccRun (r : CycleFrame) (fr : PackedFrame) (pre bits out : List Bool) :
    execute denseAccTick (bits.length+1) (.extract (issueAcc r ⟨pre,bits⟩) fr out) =
      (.finished (issueAcc r ⟨bits.reverse++pre,[]⟩) fr (bits.reverse++out),bits) := by
  induction bits generalizing pre out with
  | nil => simp [execute,denseAccTick,scalarIOTick,issueAcc_select]
  | cons b tail ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [denseAccTick,scalarIOTick,issueAcc_roles,issueAcc_select,WordHead.advance,issueAcc_issue,ih]
    simp [List.reverse_cons,List.append_assoc]

theorem extractAccum (r : CycleFrame) (fr : PackedFrame) (out : List Bool) :
    let h := (selectRoles r.roles r.tapes).t0
    execute denseAccTick (h.rest.length+1) (.extract r fr out) =
      (.finished (issueAcc r ⟨h.rest.reverse++h.past,[]⟩) fr (h.rest.reverse++out),h.rest) := by
  let h := (selectRoles r.roles r.tapes).t0
  have E : (⟨h.past,h.rest⟩ : WordHead) = h := by cases h; rfl
  have T := extractionAccRun r fr h.past h.rest out
  rw [E,physicalIssueSelect] at T
  exact T

private theorem untilSwitch {X S : Type} (f : X → X × List Bool)
    (tickS : S → S × List Bool) (start finish : X → S) (done : X → Bool)
    (idle : ∀ x, done x = true → f x = (x,[]))
    (active : ∀ x, done x = false → tickS (start x) = (start (f x).1,(f x).2))
    (finishStep : ∀ x, done x = true → tickS (start x) = (finish x,[]))
    (n : Nat) (x : X) (h : done (execute f n x).1 = true) :
    ∃ k ≤ n+1, execute tickS k (start x) = (finish (execute f n x).1,(execute f n x).2) := by
  induction n generalizing x with
  | zero =>
    exact ⟨1,Nat.le_refl _,by simp [execute,finishStep x h]⟩
  | succ n ih =>
    cases E : done x with
    | true =>
      have F (j : Nat) : execute f j x = (x,[]) := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [execute.eq_2,idle x E,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [F (n+1)]
      simp only [execute.eq_2,finishStep x E,execute.eq_1,List.nil_append]
    | false =>
      have P : done (execute f n (f x).1).1 = true := by
        rw [execute.eq_2] at h
        exact h
      obtain ⟨k,leK,K⟩ := ih (f x).1 P
      exact ⟨k+1,by omega,by simp only [execute.eq_2,active x E,K]⟩



private theorem pairIdle (s : PairLoader) (h : decide (s.mode = PairMode.ready) = true) :
    pairLoadTick s = (s,[]) := by simp [pairLoadTick,of_decide_eq_true h]

private theorem routeIdle (s : DoubleRoute) (h : decide (s.mode = HandoffMode.ready) = true) :
    doubleRouteTick s = (s,[]) := by simp [doubleRouteTick,of_decide_eq_true h]


private theorem productIdle (s : MultiplierState) (h : productDone s = true) :
    multiplierTick s = (s,[]) := by cases s <;> simp_all [productDone,multiplierTick]

theorem runAccumFromFrame (n a x y p : Nat) (pa py po pm seen out : List Bool) (fr : PackedFrame)
    (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    let bits := canonicalBits n y
    let s := cycleFrameAt .abc n a x p pa py po pm seen bits
    ∃ k ≤ (12*n+20)*n+n+3, ∃ r ret written,
      execute denseAccTick k (.product (.boundary s) fr out) =
        (.finished r fr (ret.reverse++out),written) ∧
        ret.length = n ∧ represented id ret = residueFold p bits a x := by
  let bits := canonicalBits n y
  let s := cycleFrameAt .abc n a x p pa py po pm seen bits
  let r := runFramed n bits.length s
  let h := (selectRoles r.roles r.tapes).t0
  have bl : bits.length = n := canonicalBits_length _ _
  obtain ⟨k,hk,v,E⟩ := closedMultiplier .abc n a x p pa py po pm seen bits hp ha hx
  change execute multiplierTick k (.boundary s) = (.halted r,v) at E
  obtain ⟨j,hj,E₁⟩ := untilSwitch multiplierTick denseAccTick
    (fun s => .product s fr out) (fun s => productAccReturn s fr out)
    productDone productIdle
    (by intro s h; simp [denseAccTick,h]) (by intro s h; simp [denseAccTick,h])
    k (.boundary s) (by rw [E]; rfl)
  rw [E] at E₁
  have Len : h.rest.length = n := finalFrameWidth .abc n a x p pa py po pm seen bits hp ha hx
  have W := extractAccum r fr out
  change execute denseAccTick (h.rest.length+1) (.extract r fr out) =
      (.finished (issueAcc r ⟨h.rest.reverse++h.past,[]⟩) fr (h.rest.reverse++out),h.rest) at W
  rw [Len] at W
  refine ⟨j+(n+1),?_,issueAcc r ⟨h.rest.reverse++h.past,[]⟩,h.rest,v++h.rest,?_,Len,?_⟩
  · rw [bl] at hk
    omega
  · change execute denseAccTick (j+(n+1)) (.product (.boundary s) fr out) =
      (.finished (issueAcc r ⟨h.rest.reverse++h.past,[]⟩) fr (h.rest.reverse++out),v++h.rest)
    simp only [execute_add,E₁,productAccReturn,W]
  · exact (runFramed_exact .abc n a x p pa py po pm seen bits hp ha hx).1

private theorem canonicalPower' (n a x p : Nat) :
    canonicalBits n x = (encode n a x p).map Digit.y := by
  unfold canonicalBits
  rw [← encoded_left n x x p,diagonalEncode]
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih =>
    exact congrArg (List.cons (low x)) (ih (a/2) (x/2) (p/2))

def packedAccInput (n a p : Nat) (ps : List (Nat × Nat)) (x y : Nat) (sx sy : List Nat)
    (selectorPast tail px py z pre out pm : List Bool) (lx ly : List PackedCell) : DenseAccState :=
  .loading (pairLoadAt n ps x y sx sy selectorPast tail px py lx ly)
    ⟨⟨pm,(encode n a x p).map Digit.p⟩,⟨z,canonicalBits n a⟩,pre,out⟩

theorem packedAccRun (n a p : Nat) (ps : List (Nat × Nat)) (x y : Nat) (sx sy : List Nat)
    (selectorPast tail px py z pre out pm : List Bool) (lx ly : List PackedCell)
    (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    ∃ (k : Nat) (r : CycleFrame) (bits written : List Bool),
      k ≤ (n+2)*ps.length+(12*n+20)*n+3*n+9 ∧
      execute denseAccTick k
        (packedAccInput n a p ps x y sx sy selectorPast tail px py z pre out pm lx ly) =
        (.finished r
          ⟨⟨false::(List.replicate ps.length true++selectorPast),tail⟩,
            ⟨(packet (canonicalBits n x)).reverse++(pairedPrefixX n ps).reverse++lx,packNat n sx⟩,
            ⟨(packet (canonicalBits n y)).reverse++(pairedPrefixY n ps).reverse++ly,packNat n sy⟩⟩
          (bits.reverse++out),written) ∧
      bits.length = n ∧ represented id bits = residueFold p (canonicalBits n y) a x := by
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
  obtain ⟨i,hi,E₁⟩ := untilSwitch pairLoadTick denseAccTick
    (fun s => .loading s ports) (fun s => .rewind (pairRemount s) (packedFrame s) ports)
    (fun s => decide (s.mode = .ready)) pairIdle (by intro s h; simp [denseAccTick,of_decide_eq_false h])
    (by intro s h; simp [denseAccTick,of_decide_eq_true h]) _ input Ldone
  rw [L] at E₁
  have Rdone : decide ((execute doubleRouteTick (n+2) (pairRemount ldr)).1.mode = HandoffMode.ready) = true := by
    rw [R]; rfl
  obtain ⟨j,hj,E₂⟩ := untilSwitch doubleRouteTick denseAccTick
    (fun s => .rewind s fr ports)
    (fun s => .product (.boundary (beginAccum s ports)) fr out)
    (fun s => decide (s.mode = .ready)) routeIdle (by intro s h; simp [denseAccTick,of_decide_eq_false h])
    (by intro s h; simp [denseAccTick,of_decide_eq_true h,ports]) _ (pairRemount ldr) Rdone
  rw [R] at E₂

  have B : packedFrame ldr = fr := rfl
  rw [B] at E₁
  change execute denseAccTick j (.rewind (pairRemount ldr) fr ports) =
    (.product (.boundary (beginAccum rr ports)) fr out,[]) at E₂
  have X : xx = (encode n a x p).map Digit.y := canonicalPower' n a x p
  have A : canonicalBits n a = (encode n a x p).map Digit.x := (encoded_left n a x p).symm
  have R' : beginAccum rr ports = cycleFrameAt .abc n a x p z px pre pm py yy := by
    simp only [beginAccum,rr,ports,cycleFrameAt,issuePhysical,X,A]
  rw [R'] at E₂
  obtain ⟨k,hk,r,bits,w,E,Lw,V⟩ := runAccumFromFrame n a x y p z px pre pm py out fr hp ha hx
  change execute denseAccTick k (.product
    (.boundary (cycleFrameAt .abc n a x p z px pre pm py yy)) fr out) =
      (.finished r fr (bits.reverse++out),w) at E
  refine ⟨i+(j+k),r,bits,w,by omega,?_,Lw,V⟩
  change execute denseAccTick (i+(j+k)) (.loading input ports) = _
  simp only [execute_add,E₁,E₂,E,List.nil_append]
  rfl


-- The nonzero accumulator matters: 1 + 1*1 = 0 over F2.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example :
    (match (execute denseAccTick 107
      (packedAccInput 2 1 2 [(0,1)] 1 1 [0] [1] [true] [false] [true] [] [false] [] [true] [] [] [])).1 with
    | .finished r fr out => decide (out = [false,false,true] ∧
        fr.selector.past = [false,true,true] ∧ fr.selector.rest = [false] ∧
        fr.streamX.rest = packNat 2 [0] ∧ fr.streamY.rest = packNat 2 [1] ∧
        r.left = [.start] ∧ r.here = [])
    | _ => false) = true := by decide

-- Odd overflow and non-palindromic output: 4 + 6*5 = 6 modulo 7.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example :
    (match (execute denseAccTick 191
      (packedAccInput 3 4 7 [(1,0)] 6 5 [] [2] [] [] [] [true] [false,true] [false] [true] [false] [] [])).1 with
    | .finished r fr out => decide (out = [true,true,false,true] ∧
        fr.streamX.rest = [] ∧ fr.streamY.rest = packNat 3 [2] ∧ r.here = [])
    | _ => false) = true := by decide

-- Zero product with a nonzero accumulator and zero skipped pairs.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
example :
    (match (execute denseAccTick 103
      (packedAccInput 2 1 2 [] 0 1 [] [] [] [] [] [] [true] [] [false] [] [] [])).1 with
    | .finished _ fr out => decide (out = [false,true,false] ∧ fr.selector.past = [false] ∧
        fr.streamX.rest = [] ∧ fr.streamY.rest = [])
    | _ => false) = true := by decide

end PrimeFieldTapeLedger.ReducedAddTape
