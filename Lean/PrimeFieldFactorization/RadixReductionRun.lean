import PrimeFieldFactorization.RadixOutputWindow

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- An explicit hook for a field residue kernel. The input scratch and
append head remain mounted, not passed as reconstructed natural numbers.
The user's implementation still has to supply its concrete local tick,
its fixed extra scratch, and the paid contract below. -/
structure MountedResidueKernel (S : Type) where
  tick : S → S × List Bool
  enter : WordHead → WordHead → S
  leave : S → Option (WordHead × WordHead)

/-- The exact external obligation. A paid run appends the canonical residue
and physically returns the input window to blank at its origin, ready to
reuse. A completed subtrace can stutter. This does not assume or assert
a tariff for an unimplemented residue kernel. -/
structure MountedResidueBound {S : Type} (R : MountedResidueKernel S) (p m w budget : Nat) : Prop where
  idle : ∀ s, (R.leave s).isSome = true → R.tick s = (s,[])
  run : ∀ (bits past : List Bool), bits.length = w →
    ∃ k ≤ budget, R.leave (execute R.tick k (R.enter ⟨[],bits⟩ ⟨past,[]⟩)).1 =
      some (⟨[],[]⟩,⟨(canonicalBits m (represented id bits % p)).reverse++past,[]⟩)

structure DecodePorts where
  product : WordHead
  width : WordHead
  count : WordHead

inductive RadixDecodeState (S : Type) where
  | choose (p : DecodePorts) (buffer out : WordHead)
  | window (s : RadixWindow) (count out : WordHead)
  | reduce (s : S) (p : DecodePorts)
  | rewind (p : DecodePorts) (buffer out : WordHead)
  | ready (p : DecodePorts) (buffer out : WordHead)
  | bad

private def windowExit {S : Type} (R : MountedResidueKernel S) (count out : WordHead)
    (s : RadixWindow) : RadixDecodeState S :=
  .reduce (R.enter s.chunk out) ⟨s.product,s.width,count⟩

private def residueExit {S : Type} (R : MountedResidueKernel S) (p : DecodePorts) (s : S) :
    RadixDecodeState S :=
  match R.leave s with
  | some (buffer,out) => .choose p buffer out
  | none => .bad

/-- One delimiter-free product head streams through the same scratch block
and reducer repeatedly. A physical Boolean count head supplies one mark
per output coefficient. The final phase rewinds the common result. -/
def radixDecodeTick {S : Type} (R : MountedResidueKernel S) : RadixDecodeState S → RadixDecodeState S × List Bool
  | .choose p buffer out =>
    match p.count.rest with
    | [] => (.rewind p buffer out,[])
    | true::rs => (.window ⟨.copy,p.product,p.width,buffer⟩ (p.count.advance true rs) out,[])
    | false::_ => (.bad,[])
  | .window s count out =>
    match s.phase with
    | .ready => (windowExit R count out s,[])
    | _ => let t := radixWindowTick s; (.window t.1 count out,t.2)
  | .reduce s p =>
    match R.leave s with
    | some _ => (residueExit R p s,[])
    | none => let t := R.tick s; (.reduce t.1 p,t.2)
  | .rewind p buffer out =>
    match out.past with
    | [] => (.ready p buffer out,[])
    | b::bs => (.rewind p buffer ⟨bs,b::out.rest⟩,[])
  | .ready p buffer out => (.ready p buffer out,[])
  | .bad => (.bad,[])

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

private def windowDone (s : RadixWindow) : Bool :=
  match s.phase with
  | .ready => true
  | _ => false

private theorem toResidue {S : Type} (R : MountedResidueKernel S) (r : RadixWindow)
    (count out : WordHead) (k : Nat) (h : windowDone (execute radixWindowTick k r).1 = true) :
    ∃ i ≤ k+1, execute (radixDecodeTick R) i (.window r count out) =
      (windowExit R count out (execute radixWindowTick k r).1,(execute radixWindowTick k r).2) := by
  apply untilBoundary radixWindowTick (radixDecodeTick R) (fun s => .window s count out)
    (windowExit R count out) windowDone _ _ _ k r h
  all_goals
    intro s H
    cases s
    rename_i phase _ _ _
    cases phase <;> first | rfl | contradiction

private theorem fromResidue {S : Type} (R : MountedResidueKernel S)
    (idle : ∀ s, (R.leave s).isSome = true → R.tick s = (s,[]))
    (p : DecodePorts) (r : S) (k : Nat)
    (h : (R.leave (execute R.tick k r).1).isSome = true) :
    ∃ i ≤ k+1, execute (radixDecodeTick R) i (.reduce r p) =
      (residueExit R p (execute R.tick k r).1,(execute R.tick k r).2) := by
  apply untilBoundary R.tick (radixDecodeTick R) (fun s => .reduce s p) (residueExit R p)
    (fun s => (R.leave s).isSome) idle _ _ k r h
  · intro s H
    cases E : R.leave s with
    | none => simp [radixDecodeTick,E]
    | some z => simp [E] at H
  · intro s H
    cases E : R.leave s with
    | none => simp [E] at H
    | some z => simp [radixDecodeTick,E]

private theorem outRewind {S : Type} (R : MountedResidueKernel S) (p : DecodePorts)
    (buffer : WordHead) (ps rs : List Bool) :
    execute (radixDecodeTick R) (ps.length+1) (.rewind p buffer ⟨ps,rs⟩) =
      (.ready p buffer ⟨[],ps.reverse++rs⟩,[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [radixDecodeTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

/-- Sequential readback specification: consume a width-w window and
write exactly one width-m residue per supplied mark. -/
def decodedRadixBits (p m w : Nat) : Nat → List Bool → List Bool
  | 0,_ => []
  | k+1,src =>
    canonicalBits m (represented id (src.take w) % p) ++
      decodedRadixBits p m w k (src.drop w)

private theorem decodedLength (p m w n : Nat) (src : List Bool) :
    (decodedRadixBits p m w n src).length = m*n := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih =>
    simp only [decodedRadixBits,List.length_append,canonicalBits_length,ih,Nat.mul_succ,Nat.add_comm]

private theorem oneBlock {S : Type} (R : MountedResidueKernel S) {p m Rcost : Nat}
    (ruler src pre seen count os : List Bool) (H : MountedResidueBound R p m ruler.length Rcost) :
    let T := 2*ruler.length+Rcost+5
    let bits := canonicalBits m (represented id (src.take ruler.length) % p)
    ∃ j trace, j ≤ T ∧
      execute (radixDecodeTick R) j
        (.choose ⟨⟨pre,src⟩,⟨[],ruler⟩,⟨seen,true::count⟩⟩ ⟨[],[]⟩ ⟨os,[]⟩) =
      (.choose ⟨⟨(src.take ruler.length).reverse++pre,src.drop ruler.length⟩,⟨[],ruler⟩,
        ⟨true::seen,count⟩⟩ ⟨[],[]⟩ ⟨bits.reverse++os,[]⟩,trace) := by
  let r : RadixWindow := ⟨.copy,⟨pre,src⟩,⟨[],ruler⟩,⟨[],[]⟩⟩
  let count' : WordHead := ⟨true::seen,count⟩
  let out : WordHead := ⟨os,[]⟩
  let block := paddedWindow ruler.length src
  let ports : DecodePorts := ⟨⟨(src.take ruler.length).reverse++pre,src.drop ruler.length⟩,
      ⟨[],ruler⟩,count'⟩
  have E := radixWindowRun ruler src pre
  change execute radixWindowTick _ r = _ at E
  obtain ⟨i,hi,I⟩ := toResidue R r count' out (2*ruler.length+2) (by rw [E]; rfl)
  rw [E] at I
  change execute (radixDecodeTick R) i (.window r count' out) = (.reduce (R.enter ⟨[],block⟩ out) ports,[]) at I
  obtain ⟨k,hk,K⟩ := H.run block os (paddedWindowLength _ _)
  rw [paddedWindowValue] at K
  change R.leave (execute R.tick k (R.enter ⟨[],block⟩ out)).1 = _ at K
  obtain ⟨j,hj,J⟩ := fromResidue R H.idle ports (R.enter ⟨[],block⟩ out) k (by rw [K]; rfl)
  have JJ : execute (radixDecodeTick R) j (.reduce (R.enter ⟨[],block⟩ out) ports) =
      (.choose ports ⟨[],[]⟩ ⟨(canonicalBits m (represented id (src.take ruler.length) % p)).reverse++os,[]⟩,
        (execute R.tick k (R.enter ⟨[],block⟩ out)).2) := by
    simpa [residueExit,K] using J
  refine ⟨(i+j)+1,(execute R.tick k (R.enter ⟨[],block⟩ out)).2,by omega,?_⟩
  rw [execute.eq_2]
  change ((execute (radixDecodeTick R) (i+j) (.window r count' out)).1,
    []++(execute (radixDecodeTick R) (i+j) (.window r count' out)).2) = _
  rw [execute_add,I]
  dsimp only
  rw [JJ]
  rfl


private theorem decodeAccumulate {S : Type} (R : MountedResidueKernel S) {p m Rcost : Nat}
    (ruler src pre seen os : List Bool) (n : Nat) (H : MountedResidueBound R p m ruler.length Rcost) :
    let ans := decodedRadixBits p m ruler.length n src
    let T := 2*ruler.length+Rcost+5
    ∃ k trace, k ≤ T*n ∧
      execute (radixDecodeTick R) k
        (.choose ⟨⟨pre,src⟩,⟨[],ruler⟩,⟨seen,List.replicate n true⟩⟩ ⟨[],[]⟩ ⟨os,[]⟩) =
      (.choose ⟨⟨(src.take (ruler.length*n)).reverse++pre,src.drop (ruler.length*n)⟩,⟨[],ruler⟩,
        ⟨List.replicate n true++seen,[]⟩⟩ ⟨[],[]⟩ ⟨ans.reverse++os,[]⟩,trace) := by
  induction n generalizing src pre seen os with
  | zero => exact ⟨0,[],by simp,rfl⟩
  | succ n ih =>
    let w := ruler.length
    let bits := canonicalBits m (represented id (src.take w) % p)
    obtain ⟨i,u,hi,E⟩ := oneBlock R ruler src pre seen (List.replicate n true) os H
    obtain ⟨j,v,hj,F⟩ := ih (src.drop w) ((src.take w).reverse++pre) (true::seen) (bits.reverse++os)
    refine ⟨i+j,u++v,?_ ,?_⟩
    · rw [Nat.mul_succ]
      omega
    · simp only [List.replicate_succ,execute_add,E]
      rw [F]
      have Q : List.replicate n true ++ true::seen = List.replicate (n+1) true++seen := by
        rw [List.replicate_succ',List.append_assoc]; rfl
      have W : ruler.length*(n+1) = w+w*n := by rw [Nat.mul_succ]; unfold w; omega
      simp only [W,List.take_add,List.drop_drop,List.reverse_append,List.append_assoc,decodedRadixBits,Q]
      rfl

/-- Both the actual product input, and the width/count heads for the
bounded output pass, are supplied as mounted initial tapes. -/
def radixDecodeInput {S : Type} (src ruler marks : List Bool) : RadixDecodeState S :=
  .choose ⟨⟨[],src⟩,⟨[],ruler⟩,⟨[],marks⟩⟩ ⟨[],[]⟩ ⟨[],[]⟩

/-- Every block goes through the same supplied real reducer. The bound
counts width traversal, scratch rewind, reducer completion, final output
rewind and all phase transitions. The reducer's paid cost Rcost is a named
premise, not a claim about a fast division implementation. -/
theorem radixReductionRun {S : Type} (R : MountedResidueKernel S) {p m Rcost : Nat}
    (ruler src : List Bool) (n : Nat) (H : MountedResidueBound R p m ruler.length Rcost) :
    let ans := decodedRadixBits p m ruler.length n src
    ∃ k trace, k ≤ (2*ruler.length+Rcost+m+5)*n+2 ∧
      execute (radixDecodeTick R) k (radixDecodeInput src ruler (List.replicate n true)) =
      (.ready ⟨⟨(src.take (ruler.length*n)).reverse,src.drop (ruler.length*n)⟩,⟨[],ruler⟩,
        ⟨List.replicate n true,[]⟩⟩ ⟨[],[]⟩ ⟨[],ans⟩,trace) := by
  let ans := decodedRadixBits p m ruler.length n src
  let ports : DecodePorts :=
    ⟨⟨(src.take (ruler.length*n)).reverse,src.drop (ruler.length*n)⟩,⟨[],ruler⟩,
      ⟨List.replicate n true,[]⟩⟩
  obtain ⟨j,u,hj,J⟩ := decodeAccumulate R ruler src [] [] [] n H
  simp only [List.append_nil] at J
  have B := outRewind R ports ⟨[],[]⟩ ans.reverse []
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at B
  have L : ans.length = m*n := decodedLength p m ruler.length n src
  refine ⟨j+((m*n+1)+1),u,?_,?_⟩
  · rw [show (2*ruler.length+Rcost+m+5)*n = (2*ruler.length+Rcost+5)*n+m*n by
      rw [← Nat.add_mul]; congr 1; omega]
    omega
  · unfold radixDecodeInput
    rw [execute_add,J]
    dsimp only
    rw [execute.eq_2]
    simp only [radixDecodeTick,List.nil_append]
    change ((execute (radixDecodeTick R) (m*n+1) (.rewind ports ⟨[],[]⟩ ⟨ans.reverse,[]⟩)).1,
      u++(execute (radixDecodeTick R) (m*n+1) (.rewind ports ⟨[],[]⟩ ⟨ans.reverse,[]⟩)).2) = _
    rw [← L,B]
    simp only [List.append_nil]
    rfl

end PrimeFieldTapeLedger.ReducedAddTape
