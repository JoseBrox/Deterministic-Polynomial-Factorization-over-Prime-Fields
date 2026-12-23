import FactorizationAlgebra.MountedToomFixedSchedule
import FactorizationAlgebra.PackedFieldProduct

namespace PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter

/-- Raw/ruler/destination/count are the four static physical pairs. -/
inductive SpreadRewind
  | ruler (copy : Bool) | raw | count | wide

inductive SpreadPhase
  | admit | choose | scan (copy : Bool) | startBack (r : SpreadRewind) | back (r : SpreadRewind) | ready | bad

private def spreadRewindCode : SpreadRewind → Fin 5
  | .ruler false => 0 | .ruler true => 1 | .raw => 2 | .count => 3 | .wide => 4

private def spreadRewindDecode (i : Fin 5) : SpreadRewind :=
  match i.val with | 0 => .ruler false | 1 => .ruler true | 2 => .raw | 3 => .count | _ => .wide

private theorem spreadRewindFinite : Finite SpreadRewind :=
  .of_injective spreadRewindCode (show Function.LeftInverse spreadRewindDecode spreadRewindCode from by
    intro p
    cases p with
    | ruler b => cases b <;> rfl
    | raw | count | wide => rfl).injective

private def spreadPhaseCode : SpreadPhase → (SpreadRewind ⊕ SpreadRewind) ⊕ Fin 6
  | .startBack r => .inl (.inl r) | .back r => .inl (.inr r)
  | .admit => .inr 0 | .choose => .inr 1 | .scan false => .inr 2 | .scan true => .inr 3
  | .ready => .inr 4 | .bad => .inr 5

private def spreadPhaseDecode : (SpreadRewind ⊕ SpreadRewind) ⊕ Fin 6 → SpreadPhase
  | .inl (.inl r) => .startBack r
  | .inl (.inr r) => .back r
  | .inr i =>
    match i.val with
    | 0 => .admit
    | 1 => .choose
    | 2 => .scan false
    | 3 => .scan true
    | 4 => .ready
    | _ => .bad

theorem spreadProductReadFinite (n : Nat) : Finite (SpreadPhase × (Fin n → Bool)) := by
  let : Finite SpreadRewind := spreadRewindFinite
  let : Finite SpreadPhase := .of_injective spreadPhaseCode
    (show Function.LeftInverse spreadPhaseDecode spreadPhaseCode from by
      intro p
      cases p with
      | scan b => cases b <;> rfl
      | admit | choose | startBack | back | ready | bad => rfl).injective
  infer_instance

private def spreadRewindLane : SpreadRewind → Fin 4
  | .ruler _ => 1 | .raw => 0 | .count => 3 | .wide => 2

private def spreadRewindNext : SpreadRewind → SpreadPhase
  | .ruler true => .scan false | .ruler false => .choose
  | .raw => .startBack .count | .count => .startBack .wide | .wide => .ready

private def spreadOne (i : Fin 4) (x : ReciprocalHighHeadAction) : Fin 4 → ReciprocalHighHeadAction :=
  Function.update (fun _ => .stay) i x

/-- One literal finite row over the four occupied/data head pairs.
Padding moves the real ruler but never advances the raw source. -/
def spreadProductPlan (rd : Fin 4 → Bool → Bool) : SpreadPhase → SpreadPhase × (Fin 4 → ReciprocalHighHeadAction)
  | .admit => (.choose,fun _ => .stay)
  | .choose =>
    if rd 3 false then
      if rd 3 true then (.scan true,spreadOne 3 (.keep .right)) else (.bad,fun _ => .stay)
    else (.startBack .raw,fun _ => .stay)
  | .scan copy =>
    if rd 1 false then
      let haveRaw := copy && rd 0 false
      (.scan copy,![if haveRaw then .keep .right else .stay,.keep .right,
        .append (haveRaw && rd 0 true),.stay])
    else (.startBack (.ruler copy),fun _ => .stay)
  | .startBack r => (.back r,spreadOne (spreadRewindLane r) (.keep .left))
  | .back r =>
    let i := spreadRewindLane r
    if rd i false then (.back r,spreadOne i (.keep .left))
    else (spreadRewindNext r,spreadOne i (.keep .right))
  | .ready => (.ready,fun _ => .stay)
  | .bad => (.bad,fun _ => .stay)

private abbrev SpreadLocal := SpreadPhase × (Fin 4 → BaseBitPair)

private def spreadProductLocal (s : SpreadLocal) : SpreadLocal × List Bool :=
  let g := spreadProductPlan (fun i v => (s.2 i v).current) s.1
  ((g.1,fun i => reciprocalHighHeadApply (g.2 i) (s.2 i)),[])

private theorem spreadStep {s t : SpreadLocal} {u : Nat} {v : SpreadLocal}
    (S : spreadProductLocal s=(t,[])) (T : execute spreadProductLocal u t=(v,[])) :
    execute spreadProductLocal (1+u) s=(v,[]) := by
  rw [Nat.add_comm,execute.eq_2,S]
  change ((execute spreadProductLocal u t).1,[]++(execute spreadProductLocal u t).2)=_
  rw [T]
  rfl

private theorem spreadJoin {s t u : SpreadLocal} {i j : Nat}
    (A : execute spreadProductLocal i s=(t,[])) (B : execute spreadProductLocal j t=(u,[])) :
    execute spreadProductLocal (i+j) s=(u,[]) := by
  rw [execute_add,A]
  change ((execute spreadProductLocal j t).1,[]++(execute spreadProductLocal j t).2)=_
  rw [B]
  rfl

private theorem spreadKeep (p : BaseBitPair) (d : ContinuationBitMove) :
    reciprocalHighHeadApply (.keep d) p=wordBitKeep p d := rfl

private theorem spreadAppend (p : BaseBitPair) (x : Bool) :
    reciprocalHighHeadApply (.append x) p=wordBitMove p (wordBitCode x) .right := rfl

private theorem spreadRewindStep {s : Fin 4 → BaseBitPair} (r : SpreadRewind) :
    spreadProductLocal (.startBack r,s)=
      ((.back r,Function.update s (spreadRewindLane r)
        (wordBitKeep (s (spreadRewindLane r)) .left)),[]) := by
  unfold spreadProductLocal
  simp only [spreadProductPlan]
  congr 2
  funext i
  by_cases E : i=spreadRewindLane r
  · subst i; simp [spreadOne,spreadKeep]
  · simp only [spreadOne,Function.update_of_ne E]; rfl

private theorem spreadBackStep {s : Fin 4 → BaseBitPair} (r : SpreadRewind) (o : Bool)
    (O : (s (spreadRewindLane r) false).current=o) :
    spreadProductLocal (.back r,s)=
      (((if o then .back r else spreadRewindNext r),Function.update s (spreadRewindLane r)
        (wordBitKeep (s (spreadRewindLane r)) (if o then .left else .right))),[]) := by
  unfold spreadProductLocal
  simp only [spreadProductPlan,O]
  cases o <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  all_goals
    congr 2
    funext i
    by_cases E : i=spreadRewindLane r
    · subst i; simp [spreadOne,spreadKeep]
    · simp only [spreadOne,Function.update_of_ne E]; rfl

private theorem spreadProbe (r : SpreadRewind) (s : Fin 4 → BaseBitPair) (past rest : List Bool) (x : Bool)
    (V : WordBitView (s (spreadRewindLane r)) ⟨past,x::rest⟩) :
    ∃ t, execute spreadProductLocal (past.length+2) (.back r,s)=((spreadRewindNext r,t),[]) ∧
      WordBitView (t (spreadRewindLane r)) ⟨[],past.reverse++x::rest⟩ ∧
      ∀ i, i≠spreadRewindLane r → t i=s i := by
  let j := spreadRewindLane r
  induction past generalizing s rest x with
  | nil =>
    let u := Function.update s j (wordBitKeep (s j) .left)
    have E := spreadBackStep (s:=s) r true (V.current false)
    have O : (u j false).current=false := by
      simp only [u,Function.update_self]
      exact congrFun (wordBitView_probeEmpty _ _ V) false
    have H := spreadBackStep (s:=u) r false O
    let t := Function.update u j (wordBitKeep (u j) .right)
    change spreadProductLocal (.back r,u)=((spreadRewindNext r,t),[]) at H
    exact ⟨t,spreadStep E (spreadStep (u:=0) H rfl),by
      simp only [t,u,j,Function.update_self,List.reverse_nil,List.nil_append]
      exact wordBitView_restoreEmpty _ _ V,fun i I => by simp only [t,u,j,Function.update_of_ne I]⟩
  | cons a past IH =>
    let u := Function.update s j (wordBitKeep (s j) .left)
    have E := spreadBackStep (s:=s) r true (V.current false)
    have U : WordBitView (u j) ⟨past,a::x::rest⟩ := by
      simp only [u,Function.update_self]
      exact wordBitView_moveLeft _ _ _ _ V
    obtain ⟨t,T,R,K⟩ := IH u (x::rest) a U
    exact ⟨t,by simpa only [List.length_cons,Nat.add_left_comm,Nat.add_comm] using spreadStep E T,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using R,
      fun i I => (K i I).trans (by simp only [u,j,Function.update_of_ne I])⟩

private theorem spreadRewindRun (r : SpreadRewind) (s : Fin 4 → BaseBitPair) (past rest : List Bool)
    (V : WordBitView (s (spreadRewindLane r)) ⟨past,rest⟩) :
    ∃ t, execute spreadProductLocal (past.length+2) (.startBack r,s)=((spreadRewindNext r,t),[]) ∧
      WordBitView (t (spreadRewindLane r)) ⟨[],past.reverse++rest⟩ ∧
      ∀ i, i≠spreadRewindLane r → t i=s i := by
  let j := spreadRewindLane r
  let u := Function.update s j (wordBitKeep (s j) .left)
  have E := spreadRewindStep (s:=s) r
  cases past with
  | nil =>
    have O : (u j false).current=false := by
      simp only [u,Function.update_self]
      exact congrFun (wordBitView_probeEmpty _ _ V) false
    have T := spreadBackStep (s:=u) r false O
    let t := Function.update u j (wordBitKeep (u j) .right)
    exact ⟨t,spreadStep E (spreadStep (u:=0) T rfl),by
      simp only [t,u,j,Function.update_self,List.reverse_nil,List.nil_append]
      exact wordBitView_restoreEmpty _ _ V,fun i I => by simp only [t,u,j,Function.update_of_ne I]⟩
  | cons a past =>
    have U : WordBitView (u j) ⟨past,a::rest⟩ := by
      simp only [u,Function.update_self]
      exact wordBitView_moveLeft _ _ _ _ V
    obtain ⟨t,T,R,K⟩ := spreadProbe r u past rest a U
    exact ⟨t,by simpa only [List.length_cons,Nat.add_left_comm,Nat.add_comm] using spreadStep E T,by simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using R,
      fun i I => (K i I).trans (by simp only [u,j,Function.update_of_ne I])⟩

/-- Padded low words are purely the expected arithmetic view. The
runtime determines each zero from the actual source occupied bit. -/
def spreadLowWindow : Nat → List Bool → List Bool
  | 0,_ => []
  | n+1,src => src.headD false :: spreadLowWindow n src.tail

private theorem spreadLowLength (n : Nat) (src : List Bool) :
    (spreadLowWindow n src).length=n := by
  induction n generalizing src with
  | zero => rfl
  | succ n IH => simp only [spreadLowWindow,List.length_cons,IH]

/-- The expected physical wide stream, including occupied high zeroes. -/
def spreadProductWords (w : Nat) : Nat → List Bool → List Bool
  | 0,_ => []
  | m+1,src => spreadLowWindow w src ++ List.replicate w false ++ spreadProductWords w m (src.drop w)

private theorem spreadLowPrefix (p t : List Bool) :
    spreadLowWindow p.length (p++t)=p := by
  induction p with
  | nil => rfl
  | cons h p IH => simp only [List.length_cons,List.cons_append,spreadLowWindow,List.headD_cons,List.tail_cons,IH]

private theorem spreadCanon (w x : Nat) (H : x<2^w) :
    canonicalBits w x++List.replicate w false=canonicalBits (2*w) x := by
  have Value (a : Nat) (h : x<2^a) : represented id (canonicalBits a x)=x := by
    unfold canonicalBits
    rw [represented_map]
    exact (encode_read a x 0 0 h (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  have Zero (bs : List Bool) (n : Nat) :
      represented id (bs++List.replicate n false)=represented id bs := by
    induction bs with
    | nil =>
      simp only [List.nil_append,represented]
      induction n with
      | zero => rfl
      | succ n IH => simp [List.replicate_succ,represented,bitN,IH]
    | cons h bs IH => simp only [List.cons_append,represented,IH]
  apply sameBits
  · simp only [List.length_append,canonicalBits_length,List.length_replicate,two_mul]
  · rw [Zero,Value w H,Value (2*w) (H.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- At the packed convolution aperture the returned wide lane is the
canonical doubled spacing of the same coefficients. Any raw occupied
tail, even a nonzero one, is outside the marked slots. -/
theorem spreadProductWords_packed (w : Nat) (xs : List Nat) (tail : List Bool)
    (Fit : ∀ x ∈ xs, x<2^w) :
    spreadProductWords w xs.length (packFixedBlocks w xs++tail)=packFixedBlocks (2*w) xs := by
  induction xs with
  | nil => rfl
  | cons x xs IH =>
    change spreadProductWords w (xs.length+1) ((canonicalBits w x++packFixedBlocks w xs)++tail)
      =canonicalBits (2*w) x++packFixedBlocks (2*w) xs
    rw [List.append_assoc,spreadProductWords]
    have L := spreadLowPrefix (canonicalBits w x) (packFixedBlocks w xs++tail)
    rw [canonicalBits_length] at L
    have D : ((canonicalBits w x)++(packFixedBlocks w xs++tail)).drop w=packFixedBlocks w xs++tail := by
      conv_lhs => arg 1; rw [←canonicalBits_length w x]
      rw [List.drop_left]
    rw [L,D,IH (fun a A => Fit a (List.mem_cons_of_mem _ A)),spreadCanon w x (Fit x List.mem_cons_self)]

private theorem spreadWordsLength (w m : Nat) (src : List Bool) :
    (spreadProductWords w m src).length=2*w*m := by
  induction m generalizing src with
  | zero => simp [spreadProductWords]
  | succ m IH =>
    simp only [spreadProductWords,List.length_append,spreadLowLength,List.length_replicate,IH,Nat.mul_succ]
    omega

private def spreadN (copy : Bool) (n : Nat) := if copy then n else 0
private def spreadPiece (copy : Bool) (n : Nat) (src : List Bool) :=
  if copy then spreadLowWindow n src else List.replicate n false

private theorem spreadOneScan (s : Fin 4 → BaseBitPair) (copy : Bool) (rp src wp wpast ks : List Bool) (a : Bool)
    (R : WordBitView (s 0) ⟨rp,src⟩) (W : WordBitView (s 1) ⟨wp,a::ks⟩)
    (X : WordBitView (s 2) ⟨wpast,[]⟩) :
    ∃ t, spreadProductLocal (.scan copy,s)=((.scan copy,t),[]) ∧
      WordBitView (t 0) ⟨(src.take (spreadN copy 1)).reverse++rp,src.drop (spreadN copy 1)⟩ ∧
      WordBitView (t 1) ⟨a::wp,ks⟩ ∧
      WordBitView (t 2) ⟨(spreadPiece copy 1 src).reverse++wpast,[]⟩ ∧ t 3=s 3 := by
  have P : (s 1 false).current=true := W.current false
  let k := copy && (s 0 false).current
  let z := k && (s 0 true).current
  let t : Fin 4 → BaseBitPair :=
    ![if k then wordBitKeep (s 0) .right else s 0,
       wordBitKeep (s 1) .right,wordBitMove (s 2) (wordBitCode z) .right,s 3]
  have E : spreadProductLocal (.scan copy,s)=((.scan copy,t),[]) := by
    unfold spreadProductLocal
    simp only [spreadProductPlan,P,ite_true]
    congr 2
    funext j
    fin_cases j
    · change reciprocalHighHeadApply (if k then .keep .right else .stay) (s 0)=_
      change reciprocalHighHeadApply (if k then .keep .right else .stay) (s 0)=
        (if k then wordBitKeep (s 0) .right else s 0)
      cases k <;> rfl
    · rfl
    · rfl
    · rfl
  have R₀ := R.current false
  have R₁ := R.current true
  refine ⟨t,E,?_,wordBitView_gather _ _ _ _ W,?_,rfl⟩
  · change WordBitView (if k then wordBitKeep (s 0) .right else s 0)
      ⟨(src.take (spreadN copy 1)).reverse++rp,src.drop (spreadN copy 1)⟩
    cases copy <;> cases src <;> simp [k,R₀,spreadN,wordBitRead]
    all_goals first | exact R | exact wordBitView_gather _ _ _ _ R
  · change WordBitView (wordBitMove (s 2) (wordBitCode z) .right)
      ⟨(spreadPiece copy 1 src).reverse++wpast,[]⟩
    have H := wordBitView_writeRight _ _ z X
    change WordBitView (wordBitMove (s 2) (wordBitCode z) .right) ⟨z::wpast,[]⟩ at H
    convert H using 2
    dsimp only [z,k]
    rw [R₀,R₁]
    cases copy <;> cases src <;> simp [spreadPiece,spreadLowWindow,wordBitRead,wordBitCode]

private theorem spreadPieceNext (copy : Bool) (w : Nat) (src : List Bool) :
    spreadPiece copy (w+1) src =
      spreadPiece copy 1 src ++ spreadPiece copy w (src.drop (spreadN copy 1)) := by
  cases copy <;> cases src <;> simp [spreadPiece,spreadN,List.replicate_succ,spreadLowWindow]

private theorem spreadNNext (copy : Bool) (w : Nat) :
    spreadN copy (w+1)=spreadN copy 1+spreadN copy w := by cases copy <;> simp [spreadN,Nat.add_comm]

private theorem spreadScanRun (s : Fin 4 → BaseBitPair) (copy : Bool) (src rp wp wide ruler : List Bool)
    (R : WordBitView (s 0) ⟨rp,src⟩) (W : WordBitView (s 1) ⟨wp,ruler⟩)
    (X : WordBitView (s 2) ⟨wide,[]⟩) :
    ∃ t, execute spreadProductLocal ruler.length (.scan copy,s)=((.scan copy,t),[]) ∧
      WordBitView (t 0) ⟨(src.take (spreadN copy ruler.length)).reverse++rp,src.drop (spreadN copy ruler.length)⟩ ∧
      WordBitView (t 1) ⟨ruler.reverse++wp,[]⟩ ∧
      WordBitView (t 2) ⟨(spreadPiece copy ruler.length src).reverse++wide,[]⟩ ∧ t 3=s 3 := by
  induction ruler generalizing s src rp wp wide with
  | nil =>
    have N : spreadN copy 0=0 := by cases copy <;> rfl
    have Y : spreadPiece copy 0 src=[] := by cases copy <;> rfl
    simp only [List.length_nil,N,Y,List.take_zero,List.reverse_nil,List.nil_append,List.drop_zero]
    exact ⟨s,rfl,R,W,X,rfl⟩
  | cons a ruler IH =>
    obtain ⟨u,T,R₁,W₁,X₁,C₁⟩ := spreadOneScan s copy rp src wp wide ruler a R W X
    obtain ⟨t,E,R₂,W₂,X₂,C₂⟩ := IH u _ _ _ _ R₁ W₁ X₁
    refine ⟨t,by simpa only [List.length_cons,Nat.add_comm] using spreadStep T E,?_,?_,?_,C₂.trans C₁⟩
    · rw [List.length_cons,spreadNNext,List.take_add,List.reverse_append,List.append_assoc]
      rw [List.drop_drop] at R₂
      exact R₂
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using W₂
    · rw [List.length_cons,spreadPieceNext,List.reverse_append,List.append_assoc]
      exact X₂

private theorem spreadHalf (s : Fin 4 → BaseBitPair) (copy : Bool) (src rp wide ruler : List Bool)
    (R : WordBitView (s 0) ⟨rp,src⟩) (W : WordBitView (s 1) ⟨[],ruler⟩)
    (X : WordBitView (s 2) ⟨wide,[]⟩) :
    ∃ t, execute spreadProductLocal (2*ruler.length+3) (.scan copy,s)=((spreadRewindNext (.ruler copy),t),[]) ∧
      WordBitView (t 0) ⟨(src.take (spreadN copy ruler.length)).reverse++rp,src.drop (spreadN copy ruler.length)⟩ ∧
      WordBitView (t 1) ⟨[],ruler⟩ ∧
      WordBitView (t 2) ⟨(spreadPiece copy ruler.length src).reverse++wide,[]⟩ ∧ t 3=s 3 := by
  obtain ⟨u,T,R₁,W₁,X₁,C₁⟩ := spreadScanRun s copy src rp [] wide ruler R W X
  have B : (u 1 false).current=false := W₁.current false
  have G : spreadProductLocal (.scan copy,u)=((.startBack (.ruler copy),u),[]) := by
    unfold spreadProductLocal
    simp only [spreadProductPlan,B,Bool.false_eq_true,ite_false]
    rfl
  have W₂ : WordBitView (u 1) ⟨ruler.reverse,[]⟩ := by simpa only [List.append_nil] using W₁
  obtain ⟨t,E,W₃,K⟩ := spreadRewindRun (.ruler copy) u ruler.reverse [] W₂
  have C : ruler.length+(1+(ruler.reverse.length+2))=2*ruler.length+3 := by
    rw [List.length_reverse]; omega
  refine ⟨t,?_,?_,?_,?_,(K 3 (by decide : (3:Fin 4)≠1)).trans C₁⟩
  · rw [←C]
    exact spreadJoin T (spreadStep G E)
  · rw [K 0 (by decide : (0:Fin 4)≠1)]
    exact R₁
  · simpa only [spreadRewindLane,List.reverse_reverse,List.append_nil] using W₃
  · rw [K 2 (by decide : (2:Fin 4)≠1)]
    exact X₁

private theorem spreadChooseOne {s : Fin 4 → BaseBitPair} (pre : List Bool) (m : Nat)
    (N : WordBitView (s 3) ⟨pre,true::List.replicate m true⟩) :
    let t := Function.update s 3 (wordBitKeep (s 3) .right)
    spreadProductLocal (.choose,s)=((.scan true,t),[]) ∧
    WordBitView (t 3) ⟨true::pre,List.replicate m true⟩ ∧
    ∀ i, i≠3 → t i=s i := by
  have O : (s 3 false).current=true := N.current false
  have B : (s 3 true).current=true := N.current true
  intro t
  refine ⟨?_,?_,fun i I => Function.update_of_ne I _ _⟩
  · unfold spreadProductLocal
    simp only [spreadProductPlan,O,B,ite_true]
    congr 2
    funext j
    by_cases J : j=3
    · subst j; simp only [spreadOne,t,Function.update_self,spreadKeep]
    · simp only [spreadOne,t,Function.update_of_ne J]; rfl
  · simp only [t,Function.update_self]
    exact wordBitView_gather _ _ _ _ N

private theorem spreadCounted (s : Fin 4 → BaseBitPair) (m : Nat) (src rp wide ruler marks : List Bool)
    (R : WordBitView (s 0) ⟨rp,src⟩) (W : WordBitView (s 1) ⟨[],ruler⟩)
    (X : WordBitView (s 2) ⟨wide,[]⟩) (N : WordBitView (s 3) ⟨marks,List.replicate m true⟩) :
    ∃ t, execute spreadProductLocal (m*(4*ruler.length+7)) (.choose,s)=((.choose,t),[]) ∧
      WordBitView (t 0) ⟨(src.take (ruler.length*m)).reverse++rp,src.drop (ruler.length*m)⟩ ∧
      WordBitView (t 1) ⟨[],ruler⟩ ∧
      WordBitView (t 2) ⟨(spreadProductWords ruler.length m src).reverse++wide,[]⟩ ∧
      WordBitView (t 3) ⟨List.replicate m true++marks,[]⟩ := by
  induction m generalizing s src rp wide marks with
  | zero =>
    simp only [Nat.zero_mul,Nat.mul_zero,List.take_zero,List.reverse_nil,List.nil_append,List.drop_zero,
      spreadProductWords,List.replicate_zero]
    exact ⟨s,rfl,R,W,X,N⟩
  | succ m IH =>
    let s₁ := Function.update s 3 (wordBitKeep (s 3) .right)
    obtain ⟨G,N₁,K⟩ := spreadChooseOne marks m (show WordBitView (s 3)
      ⟨marks,true::List.replicate m true⟩ by simpa only [List.replicate_succ] using N)
    have K' (i : Fin 4) (I : i≠3) : s₁ i=s i := K i I
    change spreadProductLocal (.choose,s)=((.scan true,s₁),[]) at G
    have R₁ : WordBitView (s₁ 0) ⟨rp,src⟩ := by rw [K' 0 (by decide)]; exact R
    have W₁ : WordBitView (s₁ 1) ⟨[],ruler⟩ := by rw [K' 1 (by decide)]; exact W
    have X₁ : WordBitView (s₁ 2) ⟨wide,[]⟩ := by rw [K' 2 (by decide)]; exact X
    obtain ⟨s₂,T₂,R₂,W₂,X₂,K₂⟩ := spreadHalf s₁ true src rp wide ruler R₁ W₁ X₁
    simp only [spreadN,spreadPiece,ite_true] at R₂ X₂
    obtain ⟨s₃,T₃,R₃,W₃,X₃,K₃⟩ := spreadHalf s₂ false _ _ _ ruler R₂ W₂ X₂
    simp only [spreadN,spreadPiece,Bool.false_eq_true,ite_false,List.take_zero,List.drop_zero,
      List.reverse_nil,List.nil_append] at R₃ X₃
    have N₃ : WordBitView (s₃ 3) ⟨true::marks,List.replicate m true⟩ := by
      rw [K₃,K₂]; exact N₁
    obtain ⟨s₄,T₄,R₄,W₄,X₄,N₄⟩ := IH s₃ _ _ _ _ R₃ W₃ X₃ N₃
    refine ⟨s₄,?_,?_,W₄,?_,?_⟩
    · have C : (m+1)*(4*ruler.length+7)=
        1+(2*ruler.length+3+((2*ruler.length+3)+m*(4*ruler.length+7))) := by
        rw [Nat.add_mul,Nat.one_mul]; omega
      rw [C]
      exact spreadStep G (spreadJoin T₂ (spreadJoin T₃ T₄))
    · rw [show ruler.length*(m+1)=ruler.length+ruler.length*m by ring,
        List.take_add,List.reverse_append,List.append_assoc]
      rw [List.drop_drop] at R₄
      exact R₄
    · rw [spreadProductWords,List.reverse_append,List.reverse_append,List.append_assoc,List.append_assoc]
      exact X₄
    · simpa only [List.replicate_succ',List.append_assoc,List.singleton_append] using N₄

private theorem spreadLocalReady (s : Fin 4 → BaseBitPair) (src ruler : List Bool) (m : Nat)
    (R : WordBitView (s 0) ⟨[],src⟩) (W : WordBitView (s 1) ⟨[],ruler⟩)
    (X : WordBitView (s 2) ⟨[],[]⟩) (N : WordBitView (s 3) ⟨[],List.replicate m true⟩) :
    ∃ (ticks : Nat) (t : Fin 4 → BaseBitPair),
      ticks≤m*(7*ruler.length+8)+7 ∧
      execute spreadProductLocal ticks (.choose,s)=((.ready,t),[]) ∧
      WordBitView (t 0) ⟨[],src⟩ ∧ WordBitView (t 1) ⟨[],ruler⟩ ∧
      WordBitView (t 2) ⟨[],spreadProductWords ruler.length m src⟩ ∧
      WordBitView (t 3) ⟨[],List.replicate m true⟩ := by
  obtain ⟨u,T,R₁,W₁,X₁,N₁⟩ := spreadCounted s m src [] [] ruler [] R W X N
  simp only [List.append_nil] at R₁ X₁ N₁
  have C : (u 3 false).current=false := N₁.current false
  have G : spreadProductLocal (.choose,u)=((.startBack .raw,u),[]) := by
    unfold spreadProductLocal
    simp only [spreadProductPlan,C,Bool.false_eq_true,ite_false]
    rfl
  obtain ⟨v,V,R₂,K₂⟩ := spreadRewindRun .raw u _ _ R₁
  have N₂ : WordBitView (v 3) ⟨List.replicate m true,[]⟩ := (K₂ 3 (by decide : (3:Fin 4)≠0)).symm ▸ N₁
  obtain ⟨a,A,N₃,K₃⟩ := spreadRewindRun .count v _ _ N₂
  have X₃ : WordBitView (a 2) ⟨(spreadProductWords ruler.length m src).reverse,[]⟩ := by
    rw [K₃ 2 (by decide : (2:Fin 4)≠3),K₂ 2 (by decide : (2:Fin 4)≠0)]
    exact X₁
  obtain ⟨t,E,X₄,K₄⟩ := spreadRewindRun .wide a _ _ X₃
  let ticks := m*(4*ruler.length+7)+
    (1+(((src.take (ruler.length*m)).reverse).length+2+
      ((List.replicate m true).length+2+((spreadProductWords ruler.length m src).reverse.length+2))))
  refine ⟨ticks,t,?_,spreadJoin T (spreadStep G (spreadJoin V (spreadJoin A E))),?_,?_,?_,?_⟩
  · dsimp only [ticks]
    simp only [List.length_reverse,List.length_replicate,spreadWordsLength,Nat.mul_add]
    have H := List.length_take_le (ruler.length*m) src
    have J : m*(7*ruler.length)=7*(ruler.length*m) := by ring
    have K : m*(4*ruler.length)=4*(ruler.length*m) := by ring
    have L : (2*ruler.length)*m=2*(ruler.length*m) := Nat.mul_assoc _ _ _
    rw [J,K,L]
    omega
  · rw [K₄ 0 (by decide : (0:Fin 4)≠2),K₃ 0 (by decide : (0:Fin 4)≠3)]
    simpa only [spreadRewindLane,List.reverse_reverse,List.take_append_drop] using R₂
  · rwa [K₄ 1 (by decide : (1:Fin 4)≠2),K₃ 1 (by decide : (1:Fin 4)≠3),K₂ 1 (by decide : (1:Fin 4)≠0)]
  · simpa only [spreadRewindLane,List.reverse_reverse,List.append_nil] using X₄
  · rw [K₄ 3 (by decide : (3:Fin 4)≠2)]
    simpa only [spreadRewindLane,List.reverse_replicate,List.append_nil] using N₃

open Turing

private def spreadPick {Lane : Type} [DecidableEq Lane] (ports : Fin 4 ↪ Lane) (j : Lane) : Option (Fin 4) :=
  if j=ports 0 then some 0 else if j=ports 1 then some 1
  else if j=ports 2 then some 2 else if j=ports 3 then some 3 else none

private theorem spreadPickHere {Lane : Type} [DecidableEq Lane] (ports : Fin 4 ↪ Lane) (i : Fin 4) :
    spreadPick ports (ports i)=some i := by
  fin_cases i <;> simp [spreadPick,ports.injective.eq_iff]

private theorem spreadPickAway {Lane : Type} [DecidableEq Lane] (ports : Fin 4 ↪ Lane) (j : Lane)
    (H : ∀ i, j≠ports i) : spreadPick ports j=none := by
  simp [spreadPick,H]

/-- Every unselected physical pair, frame-column tape and depth tape
receives a stationary no-write row. -/
def spreadParked {k : Nat} {Lane : Type} (ports : Fin 4 ↪ Lane) : ToomFixedScheduleAddr k Lane → Prop
  | .inl (j,_) => ∀ i, j≠ports i
  | .inr _ => True

abbrev SpreadFixed (n : Nat) := SpreadPhase × (Fin n → Tape Bool)

private def spreadFixedRow {k : Nat} {Lane : Type} [DecidableEq Lane]
    (ports : Fin 4 ↪ Lane) (rd : Fin 4 → Bool → Bool) (plan : Fin 4 → ReciprocalHighHeadAction) :
    ToomFixedScheduleAddr k Lane → Option (Bool × ContinuationBitMove)
  | .inl (j,v) => (spreadPick ports j).bind fun i => reciprocalHighHeadInstruction (plan i) (rd i) v
  | .inr _ => none

/-- The actual numbered head machine; the local bit zipper above is
used only to prove the tape effects of this shared plan. -/
def spreadProductFixedTick {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (s : SpreadFixed n) : SpreadFixed n × List Bool :=
  let rd := fun i v => (s.2 (number.symm (.inl (ports i,v)))).head
  let g := spreadProductPlan rd s.1
  ((g.1,toomFixedApplyRow number s.2 (spreadFixedRow ports rd g.2)),[])

private def spreadAligned {k n : Nat} {Lane : Type}
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (s : SpreadLocal) (t : SpreadFixed n) : Prop :=
  s.1=t.1 ∧ ∀ i v, t.2 (number.symm (.inl (ports i,v)))=toomStandardBitTape (s.2 i v)

private theorem spreadFixedStep {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (s : SpreadLocal) (t : SpreadFixed n) (B : spreadAligned number ports s t) :
    spreadAligned number ports (spreadProductLocal s).1 (spreadProductFixedTick number ports t).1 ∧
    ∀ a, spreadParked ports a → (spreadProductFixedTick number ports t).1.2 (number.symm a)=t.2 (number.symm a) := by
  let rd := fun i v => (s.2 i v).current
  have E : (fun i v => (t.2 (number.symm (.inl (ports i,v)))).head)=rd := by
    funext i v
    rw [B.2]
    rfl
  let g := spreadProductPlan rd s.1
  unfold spreadProductFixedTick spreadProductLocal
  simp only [E,←B.1]
  refine ⟨⟨rfl,?_⟩,?_⟩
  · intro i v
    unfold toomFixedApplyRow
    dsimp only [Prod.snd]
    rw [Equiv.apply_symm_apply, B.2]
    change _ = toomStandardBitTape (reciprocalHighHeadApply (g.2 i) (s.2 i) v)
    simp only [spreadFixedRow,spreadPickHere,Option.bind]
    unfold reciprocalHighHeadApply
    cases I : reciprocalHighHeadInstruction (g.2 i) (rd i) v with
    | none => rfl
    | some a =>
      obtain ⟨write,move⟩ := a
      exact toomStandardBitInstruction_eq (s.2 i v) write move
  · intro a H
    unfold toomFixedApplyRow
    rw [Equiv.apply_symm_apply]
    have K : spreadFixedRow ports rd g.2 a=none := by
      rcases a with ⟨j,v⟩|q
      · rw [spreadFixedRow,spreadPickAway ports j H]
        rfl
      · rfl
    rw [K]
    rfl

private theorem spreadFixedRun {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane)
    (ticks : Nat) (s : SpreadLocal) (t : SpreadFixed n) (B : spreadAligned number ports s t) :
    spreadAligned number ports (execute spreadProductLocal ticks s).1
      (execute (spreadProductFixedTick number ports) ticks t).1 ∧
    ∀ a, spreadParked ports a →
      (execute (spreadProductFixedTick number ports) ticks t).1.2 (number.symm a)=t.2 (number.symm a) := by
  induction ticks generalizing s t with
  | zero => exact ⟨B,fun _ _ => rfl⟩
  | succ ticks IH =>
    obtain ⟨E,K⟩ := spreadFixedStep number ports s t B
    obtain ⟨F,L⟩ := IH _ _ E
    exact ⟨F,fun a H => (L a H).trans (K a H)⟩

private theorem spreadFixedQuiet {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (ports : Fin 4 ↪ Lane) (ticks : Nat) (s : SpreadFixed n) :
    (execute (spreadProductFixedTick number ports) ticks s).2=[] := by
  induction ticks generalizing s with
  | zero => rfl
  | succ ticks IH =>
    rw [execute.eq_2]
    change (execute (spreadProductFixedTick number ports) ticks
      (spreadProductFixedTick number ports s).1).2=[]
    exact IH _

/-- Put the spread controller over the exact finished multiplier
tapes (and the same stack/depth). This is only a phase retag. -/
def spreadProductStart {k n : Nat} {Lane : Type} (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (s : ToomAmbientRootState k Lane) : SpreadFixed n :=
  (.admit,fun i => toomStandardBitTape (match number i with
    | .inl (j,v) => s.bank j v
    | .inr (.inl j) => s.stack j
    | .inr (.inr j) => s.depth j))

theorem spreadProductStart_tapes {k n : Nat} {Lane : Type} (hk : 0<k)
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane) (out : ToomAmbientRootState k Lane) :
    (spreadProductStart number out).2 =
      (toomFixedBatchAmbient hk number (.products (.first (.product out)))).tapes := by
  funext j
  rw [←Equiv.symm_apply_apply number j,toomFixedBatchFirstTape]
  simp only [spreadProductStart,Equiv.apply_symm_apply]
  rfl

/-- The genuine multiplier egress is the actual raw lane for the
mark-driven spread. A mounted w-ruler and true count are consumed and
rewound on their original pairs. The uncounted tail is not traversed by the
rewind. Outside the four selected pairs the standard machine keeps
the exact original tapes, including any parked reciprocal seed. -/
theorem mountedSpreadProductSlots {k n : Nat} {Lane : Type} [DecidableEq Lane]
    (number : Fin n ≃ ToomFixedScheduleAddr k Lane)
    (ports : Fin 4 ↪ Lane) (mult : ToomAmbientWires k Lane) (layout : ToomRoleLayout k)
    (out : ToomAmbientRootState k Lane) (src ruler : List Bool) (m : Nat)
    (RawAddress : ports 0=mult.wire (layout (.inl 2)))
    (Finished : toomFullAmbientRootOutput mult layout out=some (out.bank (ports 0)))
    (R : WordBitView (out.bank (ports 0)) ⟨[],src⟩)
    (W : WordBitView (out.bank (ports 1)) ⟨[],ruler⟩)
    (X : WordBitView (out.bank (ports 2)) ⟨[],[]⟩)
    (N : WordBitView (out.bank (ports 3)) ⟨[],List.replicate m true⟩) :
    ∃ (ticks : Nat) (s : Fin 4 → BaseBitPair),
      ticks≤m*(7*ruler.length+8)+8 ∧
      let start := spreadProductStart number out
      let t := execute (spreadProductFixedTick number ports) ticks start
      t.1.1=.ready ∧ t.2=[] ∧
      (∀ i v, t.1.2 (number.symm (.inl (ports i,v)))=toomStandardBitTape (s i v)) ∧
      WordBitView (s 0) ⟨[],src⟩ ∧ WordBitView (s 1) ⟨[],ruler⟩ ∧
      WordBitView (s 2) ⟨[],spreadProductWords ruler.length m src⟩ ∧
      WordBitView (s 3) ⟨[],List.replicate m true⟩ ∧
      ∀ a, spreadParked ports a → t.1.2 (number.symm a)=start.2 (number.symm a) := by
  have P : WordBitView (out.bank (mult.wire (layout (.inl 2)))) ⟨[],src⟩ := by rw [←RawAddress]; exact R
  -- Use the literal successful original outlet, not a second board.
  have V (t : BaseBitPair) (E : toomFullAmbientRootOutput mult layout out=some t) : WordBitView t ⟨[],src⟩ :=
    (Option.some.inj (E.symm.trans Finished)).symm ▸ (RawAddress.symm ▸ P)
  obtain ⟨ticks,s,T,E,R₁,W₁,X₁,N₁⟩ :=
    spreadLocalReady (fun i => out.bank (ports i)) src ruler m (V _ Finished) W X N
  let start := spreadProductStart number out
  have A : spreadAligned number ports (.admit,fun i => out.bank (ports i)) start := by
    refine ⟨rfl,fun i v => ?_⟩
    simp only [start,spreadProductStart,Equiv.apply_symm_apply]
  have Gate : spreadProductLocal (.admit,fun i => out.bank (ports i))=
      ((.choose,fun i => out.bank (ports i)),[]) := rfl
  obtain ⟨U,Keep⟩ := spreadFixedRun number ports (1+ticks) (.admit,fun i => out.bank (ports i)) start A
  rw [spreadStep Gate E] at U
  exact ⟨1+ticks,s,by omega,U.1.symm,spreadFixedQuiet number ports (1+ticks) start,U.2,R₁,W₁,X₁,N₁,Keep⟩

end PrimeFieldTapeLedger.ReducedAddTape.CSLibAdapter
