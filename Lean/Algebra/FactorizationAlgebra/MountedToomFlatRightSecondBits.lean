import FactorizationAlgebra.MountedToomFlatRightFirstBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Transports measured physical traces, without moving or remounting
a tape: only the finite view used by a tape selector is abstracted. -/
private theorem rightTraceView {S T : Type} (step : S → S × List Bool) (inner : T → T × List Bool)
    (view : S → T) (H : ∀ s, (view (step s).1,(step s).2) = inner (view s))
    (n : Nat) (s : S) :
    let t := execute step n s
    (view t.1,t.2) = execute inner n (view s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    let u := (step s).1
    have HP : view u = (inner (view s)).1 := congrArg Prod.fst (H s)
    have HQ : (step s).2 = (inner (view s)).2 := congrArg Prod.snd (H s)
    have E := ih u
    rw [HP] at E
    have P := congrArg Prod.fst E
    have Q := congrArg Prod.snd E
    dsimp only at P Q
    simp only [execute.eq_2]
    change (view (execute step n u).1,(step s).2 ++ (execute step n u).2) = _
    rw [P,Q,HQ]

private def rsWordView {k : Nat} (s : FlatOperandBitState k) : FlatOperandBitState k :=
  {s with layout := flatRightViewLayout s.layout}

private theorem rsCopyView {k : Nat} (s : FlatOperandBitState k) :
    (rsWordView (flatRightCopyTick s).1,(flatRightCopyTick s).2) = flatOperandBitTick (rsWordView s) := by
  let v := (flatOperandBitTick (rsWordView s)).1
  have E : v.layout = flatRightViewLayout s.layout := (flatOperandPreserved (rsWordView s) 1).layout
  apply Prod.ext _ rfl
  change {v with layout := flatRightViewLayout s.layout} = v
  rw [← E]

private theorem rsCopyLayout {k : Nat} (n : Nat) (s : FlatOperandBitState k) :
    (execute flatRightCopyTick n s).1.layout = s.layout := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih (flatRightCopyTick s).1).trans rfl

private def rsSiteView {k : Nat} {j : Fin k} (s : FlatLaterSites k j) : FlatLaterSites k j :=
  {s with board := rsWordView s.board}

private theorem rsInnerSiteLayout {k : Nat} {j : Fin k} (s : FlatLaterSites k j) :
    (flatLaterSitesTick s).1.board.layout = s.board.layout := by
  rcases s with ⟨stage,b⟩
  cases stage with
  | site i =>
    simp only [flatLaterSitesTick]
    split
    · split
      · cases b with
        | mk p _ _ _ _ => cases p <;> rfl
      · rfl
    · rfl
  | pass i p =>
    simp only [flatLaterSitesTick,flatLaterOperandPassTick,Bool.false_eq_true,ite_false]
    split <;> rfl

private theorem rsSitesView {k : Nat} {j : Fin k} (s : FlatLaterSites k j) :
    (rsSiteView (flatRightSitesTick s).1,(flatRightSitesTick s).2) = flatLaterSitesTick (rsSiteView s) := by
  let v := (flatLaterSitesTick (rsSiteView s)).1
  have E : v.board.layout = flatRightViewLayout s.board.layout := rsInnerSiteLayout _
  have P : rsSiteView (flatRightSitesTick s).1 = v := by
    change {v with board := {v.board with layout := flatRightViewLayout s.board.layout}} = v
    rw [← E]
  change (_,_) = (v,(flatLaterSitesTick (rsSiteView s)).2)
  exact Prod.ext P rfl

private theorem rsSitesLayout {k : Nat} {j : Fin k} (n : Nat) (s : FlatLaterSites k j) :
    (execute flatRightSitesTick n s).1.board.layout = s.board.layout := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact (ih (flatRightSitesTick s).1).trans rfl

private def rsEmpty : WordHead := ⟨[],[]⟩
private def rsDummy (k : Nat) : ToomLeftHold Unit k :=
  ⟨(),rsEmpty,fun _ => rsEmpty,fun _ => rsEmpty,⟨fun _ => rsEmpty,rsEmpty,rsEmpty,rsEmpty,rsEmpty⟩⟩

/-- The later right window starts at the advanced, already mounted
right source; the paid limb gate is included exactly once. -/
theorem mountedToomFlatRightAdvancedWindow {k : Nat} (hk : 0 < k) (s : FlatOperandBitState k)
    (j : Fin k) (ruler pre rem : List Bool) (H : s.phase = .limb)
    (X : WordBitView (s.bank (flatRightOperandRole s.layout 0)) ⟨pre,rem⟩)
    (Y : WordBitView (s.bank (flatRightOperandRole s.layout 1)) ⟨[],ruler⟩)
    (Z : WordBitView (s.bank (flatRightOperandRole s.layout 2)) ⟨[],[]⟩) :
    ∃ (out : FlatOperandBitState k),
      execute flatRightCopyTick (3*ruler.length+5) s = (out,[]) ∧
      out.phase = .site ∧ FlatRightCopyPreserved s out ∧
      (∀ i, WordBitView (out.bank (flatRightOperandRole out.layout i))
        (flatOperandWord (flatNextOperandWindow ruler pre rem) i)) := by
  let a := rsWordView s
  have IN (i : Fin 3) : flatOperandRole a.layout i = flatRightOperandRole s.layout i := flatRightViewSource _ i
  have X' : WordBitView (a.bank (flatOperandRole a.layout 0)) ⟨pre,rem⟩ := by rw [IN]; exact X
  have Y' : WordBitView (a.bank (flatOperandRole a.layout 1)) ⟨[],ruler⟩ := by rw [IN]; exact Y
  have Z' : WordBitView (a.bank (flatOperandRole a.layout 2)) ⟨[],[]⟩ := by rw [IN]; exact Z
  obtain ⟨t,E,_,Stage,Words,K⟩ := mountedToomFlatLaterOperandWindow hk a [] [] (rsDummy k) blankToomCallRails
    j (fun _ => rsEmpty) rsEmpty ruler pre rem H X' Y' Z'
  let n := 3*ruler.length+5
  let out := (execute flatRightCopyTick n s).1
  have P := rightTraceView flatRightCopyTick flatOperandBitTick rsWordView rsCopyView n s
  rw [show execute flatOperandBitTick n (rsWordView s) = (t,[]) from E] at P
  have M : rsWordView out = t := congrArg Prod.fst P
  have R : (execute flatRightCopyTick n s).2 = [] := congrArg Prod.snd P
  refine ⟨out,Prod.ext rfl R,(congrArg FlatOperandBitState.phase M).trans Stage,
    ⟨rsCopyLayout n s,(congrArg FlatOperandBitState.stack M).trans K.stack,
      (congrArg FlatOperandBitState.depth M).trans K.depth,
      fun x D => (congrArg (fun q => q.bank x) M).trans (K.other x (fun i => by rw [IN]; exact D i))⟩,?_⟩
  intro i
  have W := Words i
  rw [← M,show flatOperandRole (rsWordView out).layout i = flatRightOperandRole out.layout i from
    flatRightViewSource _ i] at W
  exact W

/-- Genuine later right site loop using authentic prefixes and i^j at
the original right point selectors, with the original layout retained. -/
theorem mountedToomFlatRightAdvancedSites {k : Nat} (hk : 0 < k) (s : FlatOperandBitState k)
    (w : Nat) (src : List Bool) (j : Fin k) (H : s.phase = .site)
    (P : ∀ i, WordBitView (s.bank (flatFanRole s.layout (.right i))) (flatLaterPointBank w k src j.val 0 i))
    (D : WordBitView (s.bank (flatOperandDelayRole s.layout)) ⟨[],[]⟩)
    (S : WordBitView (s.bank (flatRightOperandRole s.layout 2)) ⟨[],toomLimbWord w src j.val⟩) :
    let n : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩
    ∃ (out : FlatOperandBitState k),
      ChargedSegment flatRightSitesTick (⟨.site ⟨0,by omega⟩,s⟩ : FlatLaterSites k j)
        ⟨.site n,out⟩ [] (toomPointCount k*(4*toomPointWidth w k+6)) ∧
      (∀ i, WordBitView (out.bank (flatFanRole out.layout (.right i))) (flatLaterPointBank w k src j.val n.val i)) ∧
      WordBitView (out.bank (flatOperandDelayRole out.layout)) ⟨[],[]⟩ ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 2)) ⟨[],toomLimbWord w src j.val⟩ ∧
      FlatRightSitesPreserved s out := by
  intro n
  let a := rsWordView s
  have W : FlatLaterPointView a w src j.val 0 := by
    refine ⟨H,fun i => ?_,?_,?_⟩
    · change WordBitView (s.bank (flatFanRole (flatRightViewLayout s.layout) (.left i))) _
      rw [flatRightViewPoint]; exact P i
    · change WordBitView (s.bank (flatOperandDelayRole (flatRightViewLayout s.layout))) _
      rw [flatRightViewDelay]; exact D
    · change WordBitView (s.bank (flatOperandRole (flatRightViewLayout s.layout) 2)) _
      rw [flatRightViewSource]; exact S
  obtain ⟨u,⟨t,C,E⟩,_,V,K⟩ := mountedToomFlatLaterSitesSuffix hk w src j a [] [] (rsDummy k)
    blankToomCallRails ⟨rsEmpty,rsEmpty⟩ ⟨0,by omega⟩ W
  let start : FlatLaterSites k j := ⟨.site ⟨0,by omega⟩,s⟩
  let ended := (execute flatRightSitesTick t start).1
  let out := ended.board
  have Q := rightTraceView flatRightSitesTick flatLaterSitesTick rsSiteView rsSitesView t start
  rw [show execute flatLaterSitesTick t (rsSiteView start) = (⟨.site n,u⟩,[]) from E] at Q
  have EQ : rsSiteView ended = ⟨.site n,u⟩ := congrArg Prod.fst Q
  have Silence : (execute flatRightSitesTick t start).2 = [] := congrArg Prod.snd Q
  have Ph : ended.phase = .site n := congrArg FlatLaterSites.phase EQ
  have B : rsWordView out = u := congrArg FlatLaterSites.board EQ
  have K' : FlatRightSitesPreserved s out := by
    refine ⟨rsSitesLayout t start,(congrArg FlatOperandBitState.stack B).trans K.stack,
      (congrArg FlatOperandBitState.depth B).trans K.depth,fun x R D S => ?_⟩
    exact (congrArg (fun z => z.bank x) B).trans (K.other x
      (fun i => by change x ≠ flatFanRole (flatRightViewLayout s.layout) (.left i); rw [flatRightViewPoint]; exact R i)
      (by change x ≠ flatOperandDelayRole (flatRightViewLayout s.layout); rw [flatRightViewDelay]; exact D)
      (by change x ≠ flatOperandRole (flatRightViewLayout s.layout) 2; rw [flatRightViewSource]; exact S))
  have Run : execute flatRightSitesTick t start = (⟨.site n,out⟩,[]) := by
    apply Prod.ext _ Silence
    change ended = ⟨.site n,ended.board⟩
    rw [← Ph]
  refine ⟨out,⟨t,by simpa only [n,Nat.sub_zero] using C,Run⟩,fun i => ?_,?_,?_,K'⟩
  · have P := V.points i
    rw [← B,show flatFanRole (rsWordView out).layout (.left i) = flatFanRole out.layout (.right i) from
      flatRightViewPoint _ i] at P
    exact P
  · have P := V.delay
    rw [← B,show flatOperandDelayRole (rsWordView out).layout = flatOperandDelayRole out.layout from flatRightViewDelay _] at P
    exact P
  · have P := V.sample
    rw [← B,show flatOperandRole (rsWordView out).layout 2 = flatRightOperandRole out.layout 2 from
      flatRightViewSource _ 2] at P
    exact P


private def rsEraseDone (s : EraseHead Bool) : Bool :=
  match s.phase with | .ready => true | _ => false

private theorem rsEraseIdle (s : EraseHead Bool) (H : rsEraseDone s = true) :
    eraseHeadTick s = (s,[]) := by
  rcases s with ⟨p,_,_⟩
  cases p <;> first | rfl | contradiction

private def rsAfterLimb {k : Nat} (j : Fin k) : Fin (k+1) := ⟨j.val+1,by omega⟩
private def rsEndSite (k : Nat) : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩

private theorem rsEraseRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (j : Fin k) (p : ToomPoints k) (ports : ToomOperandPorts) (sample : List Bool) :
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park (.erase j ⟨.gather,[],sample⟩ p ports rsEmpty))
      (flatRightOperandRef a z marks hold park (.limb (rsAfterLimb j) p ports rsEmpty rsEmpty))
      [] (2*sample.length+3) := by
  let ref := flatRightOperandRef a z marks hold park
  let stay := fun s => ref (.erase j s p ports rsEmpty)
  let exit := fun (s : EraseHead Bool) => ref (.limb (rsAfterLimb j) p ports ⟨s.past,s.rest⟩ rsEmpty)
  have R := toomChargedRoute eraseHeadTick (toomFlatTick hk) rsEraseDone stay exit rsEraseIdle
    (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
    (by intro s H; rcases s with ⟨ph,_,_⟩; cases ph <;> first | rfl | contradiction)
    (eraseHeadRun [] sample) rfl
  simpa only [eraseCost,List.length_nil,Nat.zero_add,show 2*sample.length+2+1=2*sample.length+3 by omega,
    stay,exit,rsEmpty] using R

private def rsWindowReady (w : RadixWindow) : Bool :=
  match w.phase with | .ready => true | _ => false

private theorem rsWindowIdle (w : RadixWindow) (H : rsWindowReady w = true) :
    radixWindowTick w = (w,[]) := by
  rcases w with ⟨p,_,_,_⟩
  cases p <;> first | rfl | contradiction

private theorem rsCopyRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails) (j : Fin k)
    (p : ToomPoints k) (ruler pre rem : List Bool) :
    let w := flatNextOperandWindow ruler pre rem
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park
        (.limb ⟨j.val,by omega⟩ p ⟨⟨pre,rem⟩,⟨[],ruler⟩⟩ rsEmpty rsEmpty))
      (flatRightOperandRef a z marks hold park
        (.site j ⟨0,by omega⟩ p ⟨w.product,w.width⟩ w.chunk rsEmpty)) [] (2*ruler.length+4) := by
  intro w
  let buf : RadixWindow := ⟨.copy,⟨pre,rem⟩,⟨[],ruler⟩,rsEmpty⟩
  let ref := flatRightOperandRef a z marks hold park
  let stay := fun t => ref (.copy j t p rsEmpty)
  let exit := fun t : RadixWindow => ref (.site j ⟨0,by omega⟩ p ⟨t.product,t.width⟩ t.chunk rsEmpty)
  have Win : execute radixWindowTick (2*ruler.length+2) buf = (w,[]) := radixWindowRun ruler rem pre
  have Run : ChargedSegment (toomFlatTick hk) (stay buf) (exit w) [] (2*ruler.length+2+1) :=
    toomChargedRoute radixWindowTick (toomFlatTick hk) rsWindowReady stay exit rsWindowIdle
      (by intro t H; rcases t with ⟨p,_,_,_⟩; cases p <;> first | rfl | contradiction)
      (by intro t H; rcases t with ⟨p,_,_,_⟩; cases p <;> first | rfl | contradiction) Win rfl
  let start := ref (.limb ⟨j.val,by omega⟩ p ⟨⟨pre,rem⟩,⟨[],ruler⟩⟩ rsEmpty rsEmpty)
  have G : toomFlatTick hk start = (stay buf,[]) := by
    change (let t := toomOperandTick (.limb ⟨j.val,by omega⟩ p ⟨⟨pre,rem⟩,⟨[],ruler⟩⟩ rsEmpty rsEmpty);
      (ref t.1,t.2)) = _
    simp only [toomOperandTick,dite_eq_left j.isLt,buf,stay]
  have Gate : ChargedSegment (toomFlatTick hk) start (stay buf) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,G,List.nil_append]⟩
  obtain ⟨n,C,E⟩ := Gate.join Run
  exact ⟨n,by omega,E⟩

private theorem rsCanonicalRead (q v : Nat) (F : v < 2^q) :
    represented id (canonicalBits q v) = v := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read q v 0 0 F (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem rsCanonicalSigned (q v : Nat) (F : v < 2^(q-1)) :
    signedWordValue (canonicalBits q v) = (v : Int) := by
  let bits := canonicalBits q v
  have B : (represented id bits : Int) = (v : Int) :=
    congrArg Int.ofNat (rsCanonicalRead _ _
      (F.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))
  have L : bits.length = q := canonicalBits_length _ _
  have K : (v : Int) < (2:Int)^(q-1) := by exact_mod_cast F
  change (if (represented id bits : Int) < (2:Int)^(bits.length-1)
    then (represented id bits : Int) else (represented id bits : Int)-(2:Int)^bits.length) = _
  rw [L,B,ite_eq_left K]

private theorem rsCanonicalUnique (q v : Nat) (bits : List Bool) (F : v < 2^(q-1))
    (L : bits.length = q) (V : signedWordValue bits = (v : Int)) :
    bits = canonicalBits q v := by
  have N : 0 ≤ signedWordValue bits := by rw [V]; exact Int.natCast_nonneg _
  have R : represented id bits = v := by
    exact_mod_cast (signedWordNonnegative bits N).symm.trans V
  apply sameBits
  · rw [L,canonicalBits_length]
  · rw [R,rsCanonicalRead q v
      (F.trans_le (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))]

private theorem rsPointAdvance (w k : Nat) (src : List Bool) (j : Nat) (i : Fin (toomPointCount k)) :
    flatOperandSignedReplace (flatLaterPointBank w k src j i.val) i
        ⟨[],canonicalBits (toomPointWidth w k) (flatOperandPrefix w k src (j+1) i.val)⟩ =
      flatLaterPointBank w k src j (i.val+1) := by
  funext t
  by_cases E : t=i
  · subst t
    simp [flatOperandSignedReplace,flatLaterPointBank]
  · have N : t.val ≠ i.val := fun H => E (Fin.ext H)
    have H : t.val < i.val+1 ↔ t.val < i.val := by omega
    simp [flatOperandSignedReplace,flatLaterPointBank,E,H]

private def rsSignedReady {c : Int} (q : SignedContributionState c) : Bool :=
  match q.phase with | .ready => true | _ => false

private theorem rsSignedIdle {c : Int} (q : SignedContributionState c) (H : rsSignedReady q = true) :
    fixedContributionTick q = (q,[]) := by
  rcases q with ⟨p,_,_,_⟩
  cases p <;> first | rfl | contradiction

/-- At the original right dispatch, both accumulator range checks
follow from real raw-digit prefixes and the fixed mounted ruler. -/
theorem flatRightAdvancedSiteRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (w : Nat) (src : List Bool) (j : Fin k) (i : Fin (toomPointCount k)) (ports : ToomOperandPorts) :
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park (flatLaterPrefixSite w src j ⟨i.val,by have := i.isLt; omega⟩ ports))
      (flatRightOperandRef a z marks hold park (flatLaterPrefixSite w src j ⟨i.val+1,by have := i.isLt; omega⟩ ports))
      [] (2*toomPointWidth w k+4) := by
  let q := toomPointWidth w k
  let acc := canonicalBits q (flatOperandPrefix w k src j.val i.val)
  let new := flatOperandPrefix w k src (j.val+1) i.val
  let sample := toomLimbWord w src j.val
  let c := flatLaterOperandRate j i
  let p := flatLaterPointBank w k src j.val i.val
  let ref := flatRightOperandRef a z marks hold park
  let start := ref (flatLaterPrefixSite w src j ⟨i.val,by have := i.isLt; omega⟩ ports)
  let stay := fun s : SignedContributionState c => ref (flatLaterSignedAdd j i p ports s)
  let exit := fun s : SignedContributionState c => ref (flatLaterSignedNext j i p ports s)
  let input := fixedContributionInput c acc [] sample
  have P : p i = ⟨[],acc⟩ := by simp [p,flatLaterPointBank,acc,q]
  have Old := flatOperandPrefixFits w k src j.val i.val hk i.isLt
  have New := flatOperandPrefixFits w k src (j.val+1) i.val hk i.isLt
  have Val : signedWordValue acc+c*(represented id sample : Int)*2^(([] : List Bool).length) = (new : Int) := by
    rw [show signedWordValue acc = (flatOperandPrefix w k src j.val i.val : Int) from rsCanonicalSigned _ _ Old,
      List.length_nil,pow_zero,mul_one]
    dsimp only [c,flatLaterOperandRate,new,sample]
    exact_mod_cast (flatOperandPrefixStep w k src j.val i.val j.isLt).symm
  have AL : acc.length=q := canonicalBits_length _ _
  have Pos : 0 < acc.length := by
    rw [AL]
    unfold q toomPointWidth toomSlack
    have H : 0 < k*(2*k) := Nat.mul_pos hk (by omega)
    omega
  have Space : ([] : List Bool).length+sample.length ≤ acc.length := by
    rw [AL]; simp [sample,toomLimbWord,q,toomPointWidth]
  obtain ⟨res,Len,V,E⟩ := mountedSignedContribution c acc [] sample Pos Space
    (by rw [AL,Val]; have N : 0 < (2:Int)^(q-1) := Int.pow_pos (by decide); omega)
    (by rw [AL,Val]; exact_mod_cast New)
  rw [AL] at E Len
  have W := rsCanonicalUnique q new res New Len (V.trans Val)
  rw [W] at E
  let out : SignedContributionState c := ⟨.ready,⟨[],canonicalBits q new⟩,⟨[],[]⟩,⟨[],sample⟩⟩
  have A : toomFlatTick hk start = (stay input,[]) := by
    change (let t := toomOperandTick (.site j ⟨i.val,by have := i.isLt; omega⟩ p ports ⟨[],sample⟩ rsEmpty);
      (ref t.1,t.2)) = _
    simp only [toomOperandTick,dite_eq_left i.isLt,P,stay,flatLaterSignedAdd,input,fixedContributionInput]
    rfl
  have Gate : ChargedSegment (toomFlatTick hk) start (stay input) [] 1 :=
    ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,A,List.nil_append]⟩
  have B : ChargedSegment (toomFlatTick hk) (stay input) (exit out) [] (2*q+2+1) :=
    toomChargedRoute fixedContributionTick (toomFlatTick hk) rsSignedReady stay exit rsSignedIdle
      (by intro s H; rcases s with ⟨p,_,_,_⟩; cases p <;> first | rfl | contradiction)
      (by intro s H; rcases s with ⟨p,_,_,_⟩; cases p <;> first | rfl | contradiction) E rfl
  have End : exit out = ref (flatLaterPrefixSite w src j ⟨i.val+1,by have := i.isLt; omega⟩ ports) := by
    unfold flatLaterPrefixSite exit flatLaterSignedNext out
    change ref (.site j _ (flatOperandSignedReplace (flatLaterPointBank w k src j.val i.val) i
      ⟨[],canonicalBits q new⟩) ports ⟨[],sample⟩ rsEmpty) = _
    rw [rsPointAdvance]
    rfl
  rw [End] at B
  obtain ⟨t,C,R⟩ := Gate.join B
  exact ⟨t,by omega,R⟩

private theorem rsSitesRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails)
    (w : Nat) (src : List Bool) (j : Fin k) (ports : ToomOperandPorts)
    (m : Nat) (M : m ≤ toomPointCount k) :
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks hold park (flatLaterPrefixSite w src j ⟨0,by omega⟩ ports))
      (flatRightOperandRef a z marks hold park (flatLaterPrefixSite w src j ⟨m,by omega⟩ ports))
      [] (m*(2*toomPointWidth w k+4)) := by
  induction m with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ m ih =>
    let i : Fin (toomPointCount k) := ⟨m,by omega⟩
    have B := flatRightAdvancedSiteRef hk a z marks hold park w src j i ports
    simpa only [Nat.succ_mul,i,List.nil_append] using (ih (by omega)).join B


private def rsSecondLimb : Fin 2 := ⟨1,by decide⟩
private def rsFirstLimb : Fin 2 := ⟨0,by decide⟩
private def rsHold {B : Type} {k : Nat} (h : ToomLeftHold B k) (p : ToomPoints k) (left : WordHead) :
    ToomRightHold B k := ⟨h.workspace,left,p,h.products,h.finish⟩

private def rsSecondWindow (ruler src : List Bool) : RadixWindow :=
  let w := flatOperandPreparedWindow ruler src
  flatNextOperandWindow ruler w.product.past w.product.rest

private def rsSecondPorts (ruler src : List Bool) : ToomOperandPorts :=
  let w := rsSecondWindow ruler src
  ⟨w.product,w.width⟩

private theorem rsSecondSample (ruler src : List Bool) :
    (rsSecondWindow ruler src).chunk.rest = toomLimbWord ruler.length src rsSecondLimb.val := by
  simp only [rsSecondWindow,flatOperandPreparedWindow,flatNextOperandWindow,toomLimbWord,rsSecondLimb,Nat.mul_one]

private theorem rsFirstFinalBank (ruler src : List Bool) :
    flatLaterPointBank ruler.length 2 src rsSecondLimb.val 0 =
      flatFirstLimbPointWord (toomPointCount 2) (toomPointWidth ruler.length 2)
        (canonicalBits (toomPointWidth ruler.length 2) (represented id (paddedWindow ruler.length src))) := by
  funext i
  simp [flatLaterPointBank,rsSecondLimb,flatFirstLimbPointWord,i.isLt,
    flatRightFirstPrefixOne ruler.length 2 src (by decide)]

private theorem rsRightSecondRef {B : Type} (a : ToomRoleLayout 2) (z : ToomRoleStack 2)
    (marks : List Unit) (hold : ToomLeftHold B 2) (park : ToomCallRails)
    (p : ToomPoints 2) (left : WordHead) (ruler src : List Bool) :
    let hk : 0 < (2 : Nat) := by decide
    ChargedSegment (toomFlatTick hk)
      (flatRightFirstEraseRef hk a z marks hold park p left ruler src)
      (flatRightOperandRef a z marks (rsHold hold p left) park
        (flatLaterPrefixSite ruler.length src rsSecondLimb (rsEndSite 2) (rsSecondPorts ruler src)))
      [] (4*ruler.length+7+toomPointCount 2*(2*toomPointWidth ruler.length 2+4)) := by
  intro hk
  let prior := flatOperandPreparedWindow ruler src
  let next := rsSecondWindow ruler src
  let points := flatLaterPointBank ruler.length 2 src rsSecondLimb.val 0
  let ref := flatRightOperandRef a z marks (rsHold hold p left) park
  let limb := ref (.limb (rsAfterLimb rsFirstLimb) points ⟨prior.product,prior.width⟩ rsEmpty rsEmpty)
  have E := rsEraseRef hk a z marks (rsHold hold p left) park rsFirstLimb points
    ⟨prior.product,prior.width⟩ prior.chunk.rest
  have E' : ChargedSegment (toomFlatTick hk) (flatRightFirstEraseRef hk a z marks hold park p left ruler src)
      limb [] (2*ruler.length+3) := by
    have L : prior.chunk.rest.length=ruler.length := paddedWindowLength _ _
    rw [L] at E
    have H : ref (.erase rsFirstLimb ⟨.gather,[],prior.chunk.rest⟩ points ⟨prior.product,prior.width⟩ rsEmpty) =
        flatRightFirstEraseRef hk a z marks hold park p left ruler src := by
      unfold points
      rw [rsFirstFinalBank]
      rfl
    rw [← H]
    exact E
  have C := rsCopyRef hk a z marks (rsHold hold p left) park rsSecondLimb points ruler prior.product.past prior.product.rest
  have C' : ChargedSegment (toomFlatTick hk) limb
      (ref (flatLaterPrefixSite ruler.length src rsSecondLimb ⟨0,by decide⟩ (rsSecondPorts ruler src)))
      [] (2*ruler.length+4) := by
    have H : next.chunk = ⟨[],toomLimbWord ruler.length src rsSecondLimb.val⟩ := by
      change ((⟨[],next.chunk.rest⟩ : WordHead) = _)
      rw [rsSecondSample]
    change ChargedSegment (toomFlatTick hk) limb
      (ref (.site rsSecondLimb ⟨0,by decide⟩ points (rsSecondPorts ruler src) next.chunk rsEmpty))
      [] (2*ruler.length+4) at C
    rw [H] at C
    exact C
  have S := rsSitesRef hk a z marks (rsHold hold p left) park ruler.length src rsSecondLimb (rsSecondPorts ruler src)
    (toomPointCount 2) (Nat.le_refl _)
  obtain ⟨n,C,E⟩ := (E'.join C').join S
  exact ⟨n,by omega,E⟩

structure FlatRightSecondPreserved (s : FlatLimbEraseBitState 2) (t : FlatOperandBitState 2) : Prop where
  layout : t.layout = s.layout
  stack : t.stack = s.stack
  depth : t.depth = s.depth
  other : ∀ x, (∀ v, x ≠ flatRightOperandRole s.layout v) →
    (∀ i, x ≠ flatFanRole s.layout (.right i)) → x ≠ flatOperandDelayRole s.layout → t.bank x = s.bank x

theorem flatLeftBankAwayRight {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    (∀ v, flatFanRole a (.left i) ≠ flatRightOperandRole a v) ∧
    (∀ t, flatFanRole a (.left i) ≠ flatFanRole a (.right t)) ∧
    flatFanRole a (.left i) ≠ flatOperandDelayRole a := by
  refine ⟨fun v => ?_,flatRightPointNeLeft a i,?_⟩
  · fin_cases v
    · intro E
      have H := a.injective E
      cases H
    · exact flatFirstLimbPointAwayWindow a i 1
    · exact flatFirstLimbPointAwayWindow a i 2
  · intro E
    have H := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change i.val = toomStackSlots k+toomPointCount k+2 at H
    have := i.isLt
    omega

/-- True right second-limb run from the previously published mounted
erase state: paid physical erase, advanced padded copy and all real
i^1 signed sites. The scratch remains mounted at the final site. -/
theorem mountedToomFlatRightSecondSites {B : Type}
    (entry : FlatLimbEraseBitState 2) (Start : entry.phase = .gather)
    (ruler src : List Bool) (z : ToomRoleStack 2) (marks : List Unit)
    (hold : ToomLeftHold B 2) (park : ToomCallRails) (leftPoints : ToomPoints 2) (left : WordHead)
    (X : WordBitView (entry.bank (flatRightOperandRole entry.layout 0)) (flatOperandPreparedWindow ruler src).product)
    (Y : WordBitView (entry.bank (flatRightOperandRole entry.layout 1)) ⟨[],ruler⟩)
    (Z : WordBitView (entry.bank (flatRightOperandRole entry.layout 2)) (flatOperandPreparedWindow ruler src).chunk)
    (D : WordBitView (entry.bank (flatOperandDelayRole entry.layout)) ⟨[],[]⟩)
    (P : ∀ i, WordBitView (entry.bank (flatFanRole entry.layout (.right i)))
      ⟨[],canonicalBits (toomPointWidth ruler.length 2) (represented id (paddedWindow ruler.length src))⟩) :
    let hk : 0 < (2 : Nat) := by decide
    let j := rsSecondLimb
    let n := rsEndSite 2
    let q := toomPointWidth ruler.length 2
    ∃ (clean : FlatLimbEraseBitState 2) (staged out : FlatOperandBitState 2),
      execute flatLimbEraseBitTick (3*ruler.length+4) entry = (clean,[]) ∧
      flatLimbWindowEnter clean = some ⟨.limb,clean.layout,clean.bank,clean.stack,clean.depth⟩ ∧
      WordBitView (clean.bank (flatRightOperandRole clean.layout 2)) ⟨[],[]⟩ ∧
      execute flatRightCopyTick (3*ruler.length+5) ⟨.limb,clean.layout,clean.bank,clean.stack,clean.depth⟩ = (staged,[]) ∧
      ChargedSegment flatRightSitesTick (⟨.site ⟨0,by decide⟩,staged⟩ : FlatLaterSites 2 j)
        ⟨.site n,out⟩ [] (toomPointCount 2*(4*q+6)) ∧
      ChargedSegment (toomFlatTick hk)
        (flatRightFirstEraseRef hk entry.layout z marks hold park leftPoints left ruler src)
        (flatRightOperandRef entry.layout z marks (rsHold hold leftPoints left) park
          (flatLaterPrefixSite ruler.length src j n (rsSecondPorts ruler src)))
        [] (4*ruler.length+7+toomPointCount 2*(2*q+4)) ∧
      FlatRightSecondPreserved entry out ∧
      (∀ i, WordBitView (out.bank (flatFanRole out.layout (.right i))) (flatLaterPointBank ruler.length 2 src 1 n.val i)) ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 0)) (rsSecondPorts ruler src).source ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 1)) ⟨[],ruler⟩ ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 2)) ⟨[],toomLimbWord ruler.length src 1⟩ ∧
      WordBitView (out.bank (flatOperandDelayRole out.layout)) ⟨[],[]⟩ := by
  intro hk j n q
  let prior := flatOperandPreparedWindow ruler src
  let next := rsSecondWindow ruler src
  have Len : prior.chunk.rest.length = ruler.length := paddedWindowLength _ _
  obtain ⟨clean,Erase,EL,Blank,K0⟩ := flatLimbEraseBits entry prior.chunk.rest Start Z
  rw [Len] at Erase
  let st : FlatOperandBitState 2 := ⟨.limb,clean.layout,clean.bank,clean.stack,clean.depth⟩
  have A0 (x : ToomGlobalRole 2) (N : x ≠ flatRightOperandRole entry.layout 2) : st.bank x = entry.bank x := K0.other x N
  have L0 : st.layout = entry.layout := K0.layout
  have X' : WordBitView (st.bank (flatRightOperandRole st.layout 0)) ⟨prior.product.past,prior.product.rest⟩ := by
    rw [L0,A0 _ (flatRightOperandSourceAway entry.layout 2)]
    exact X
  have Y' : WordBitView (st.bank (flatRightOperandRole st.layout 1)) ⟨[],ruler⟩ := by
    change WordBitView (st.bank (flatOperandRole st.layout 1)) _
    rw [L0,A0 _ (fun E => (by decide : (1:Fin 3) ≠ 2) ((flatOperandRole entry.layout).injective E))]
    exact Y
  obtain ⟨staged,Copy,Stage,K1,W⟩ := mountedToomFlatRightAdvancedWindow hk st j ruler prior.product.past prior.product.rest
    rfl X' Y' Blank
  have L1 : staged.layout = entry.layout := K1.layout.trans L0
  have B1 (x : ToomGlobalRole 2) (A : ∀ v, x ≠ flatRightOperandRole entry.layout v) :
      staged.bank x = entry.bank x :=
    (K1.other x (fun v => by rw [L0]; exact A v)).trans (A0 x (A 2))
  have Apoint (i : Fin (toomPointCount 2)) (v : Fin 3) :
      flatFanRole entry.layout (.right i) ≠ flatRightOperandRole entry.layout v := by
    fin_cases v
    · intro E
      have H := entry.layout.injective E
      cases H
    · exact flatRightPointAwayWindow entry.layout i 1
    · exact flatRightPointAwayWindow entry.layout i 2
  have Adel (v : Fin 3) : flatOperandDelayRole entry.layout ≠ flatRightOperandRole entry.layout v := by
    fin_cases v
    · intro E
      have H := entry.layout.injective E
      cases H
    · exact flatOperandDelayAwayWindow entry.layout 1
    · exact flatOperandDelayAwayWindow entry.layout 2
  have P' (i : Fin (toomPointCount 2)) :
      WordBitView (staged.bank (flatFanRole staged.layout (.right i))) (flatLaterPointBank ruler.length 2 src j.val 0 i) := by
    rw [L1,B1 _ (Apoint i),show j=rsSecondLimb from rfl,rsFirstFinalBank]
    simpa only [flatFirstLimbPointWord,ite_eq_left i.isLt] using P i
  have D' : WordBitView (staged.bank (flatOperandDelayRole staged.layout)) ⟨[],[]⟩ := by
    rw [L1,B1 _ Adel]; exact D
  have Chunk : WordBitView (staged.bank (flatRightOperandRole staged.layout 2)) ⟨[],toomLimbWord ruler.length src j.val⟩ := by
    have H := W 2
    change WordBitView _ ⟨[],next.chunk.rest⟩ at H
    rw [rsSecondSample] at H
    exact H
  obtain ⟨out,S,Eval,Delay,Sample,K2⟩ :=
    mountedToomFlatRightAdvancedSites hk staged ruler.length src j Stage P' D' Chunk
  have K : FlatRightSecondPreserved entry out := ⟨K2.layout.trans L1,K2.stack.trans (K1.stack.trans K0.stack),
    K2.depth.trans (K1.depth.trans K0.depth),fun x A B D =>
      (K2.other x (by rw [L1]; exact B) (by rw [L1]; exact D) (by rw [L1]; exact A 2)).trans (B1 x A)⟩
  have XR : WordBitView (out.bank (flatRightOperandRole out.layout 0)) (rsSecondPorts ruler src).source := by
    rw [K2.layout,K2.other _ (fun i E => by have H := staged.layout.injective E; cases H)
      (by intro E; have H := staged.layout.injective E; cases H)
      (flatRightOperandSourceAway staged.layout 2)]
    exact W 0
  have YR : WordBitView (out.bank (flatRightOperandRole out.layout 1)) ⟨[],ruler⟩ := by
    change WordBitView (out.bank (flatOperandRole out.layout 1)) _
    rw [K2.layout,K2.other _ (fun i => Ne.symm (flatRightPointAwayWindow staged.layout i 1))
      (Ne.symm (flatOperandDelayAwayWindow staged.layout 1))
      (fun E => (by decide : (1:Fin 3) ≠ 2) ((flatOperandRole staged.layout).injective E))]
    exact W 1
  exact ⟨clean,staged,out,Erase,by simp only [flatLimbWindowEnter,EL],Blank,Copy,S,
    rsRightSecondRef entry.layout z marks hold park leftPoints left ruler src,K,Eval,XR,YR,Sample,Delay⟩


inductive FlatRightRestorePhase where
  | limb | restore | probe | ready

structure FlatRightRestoreBits (k : Nat) where
  phase : FlatRightRestorePhase
  board : FlatOperandBitState k

private def rsRestoreWrite {k : Nat} (p : FlatRightRestorePhase) (s : FlatOperandBitState k)
    (t : Bool → ContinuationBitTape) : FlatRightRestoreBits k :=
  ⟨p,{s with bank := fun x => if x=flatRightOperandRole s.layout 0 then t else s.bank x}⟩

/-- The selected head is the original right source. Occupied zero
commits a left probe; blank backs out. No uncharged host reset exists. -/
def flatRightRestoreTick {k : Nat} (j : Fin k) (s : FlatRightRestoreBits k) : FlatRightRestoreBits k × List Bool :=
  let b := s.board
  let t := b.bank (flatRightOperandRole b.layout 0)
  match s.phase with
  | .limb => if j.val+1=k then (⟨.restore,b⟩,[]) else (s,[])
  | .restore => (rsRestoreWrite .probe b (wordBitKeep t .left),[])
  | .probe =>
    if (t false).current then (⟨.restore,b⟩,[])
    else (rsRestoreWrite .ready b (wordBitKeep t .right),[])
  | .ready => (s,[])

structure FlatRightRewindPreserved {k : Nat} (s t : FlatOperandBitState k) : Prop where
  layout : t.layout = s.layout
  stack : t.stack = s.stack
  depth : t.depth = s.depth
  other : ∀ x, x ≠ flatRightOperandRole s.layout 0 → t.bank x = s.bank x

private theorem rsRewindTrans {k : Nat} {s t u : FlatOperandBitState k}
    (H : FlatRightRewindPreserved s t) (I : FlatRightRewindPreserved t u) : FlatRightRewindPreserved s u :=
  ⟨I.layout.trans H.layout,I.stack.trans H.stack,I.depth.trans H.depth,fun x N =>
    (I.other x (by rw [H.layout]; exact N)).trans (H.other x N)⟩

private theorem rsRewindWrite {k : Nat} (p : FlatRightRestorePhase) (s : FlatOperandBitState k)
    (t : Bool → ContinuationBitTape) : FlatRightRewindPreserved s (rsRestoreWrite p s t).board :=
  ⟨rfl,rfl,rfl,fun x N => by simp only [rsRestoreWrite,ite_eq_right N]⟩

private theorem rsRestoreRead {k : Nat} (p : FlatRightRestorePhase) (s : FlatOperandBitState k)
    (t : Bool → ContinuationBitTape) :
    (rsRestoreWrite p s t).board.bank (flatRightOperandRole (rsRestoreWrite p s t).board.layout 0) = t := by
  simp only [rsRestoreWrite,ite_true]

theorem flatRightRestoreRun {k : Nat} (j : Fin k) (s : FlatOperandBitState k)
    (past rest : List Bool) (V : WordBitView (s.bank (flatRightOperandRole s.layout 0)) ⟨past,rest⟩) :
    ∃ (out : FlatOperandBitState k),
      execute (flatRightRestoreTick j) (2*(past.length+1)) ⟨.restore,s⟩ = (⟨.ready,out⟩,[]) ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 0)) ⟨[],past.reverse++rest⟩ ∧
      FlatRightRewindPreserved s out := by
  induction past generalizing s rest with
  | nil =>
    let t := s.bank (flatRightOperandRole s.layout 0)
    let u := rsRestoreWrite .probe s (wordBitKeep t .left)
    let v := rsRestoreWrite .ready u.board (wordBitKeep (wordBitKeep t .left) .right)
    have E : flatRightRestoreTick j ⟨.restore,s⟩ = (u,[]) := rfl
    have R : u.board.bank (flatRightOperandRole u.board.layout 0) = wordBitKeep t .left := rsRestoreRead _ _ _
    have Blank : (wordBitKeep t .left false).current = false :=
      congrFun (wordBitView_probeEmpty t rest V) false
    have F : flatRightRestoreTick j u = (v,[]) := by
      have P : u.phase = .probe := rfl
      simp only [flatRightRestoreTick,P,R,Blank,Bool.false_eq_true,ite_false,v]
    refine ⟨v.board,?_,?_,rsRewindTrans (rsRewindWrite _ _ _) (rsRewindWrite _ _ _)⟩
    · simp only [List.length_nil,execute.eq_2,execute.eq_1,E,F,List.nil_append]
      rfl
    · rw [show v.board.bank (flatRightOperandRole v.board.layout 0) = wordBitKeep (wordBitKeep t .left) .right
        from rsRestoreRead _ _ _]
      exact wordBitView_restoreEmpty _ _ V
  | cons b tail ih =>
    let t := s.bank (flatRightOperandRole s.layout 0)
    let u := rsRestoreWrite .probe s (wordBitKeep t .left)
    have E : flatRightRestoreTick j ⟨.restore,s⟩ = (u,[]) := rfl
    have R : u.board.bank (flatRightOperandRole u.board.layout 0) = wordBitKeep t .left := rsRestoreRead _ _ _
    have W : WordBitView (u.board.bank (flatRightOperandRole u.board.layout 0)) ⟨tail,b::rest⟩ := by
      rw [R]; exact wordBitView_moveLeft _ _ _ _ V
    have Occ : (u.board.bank (flatRightOperandRole u.board.layout 0) false).current = true := W.current false
    have F : flatRightRestoreTick j u = (⟨.restore,u.board⟩,[]) := by
      have P : u.phase = .probe := rfl
      simp only [flatRightRestoreTick,P,Occ,ite_true]
    obtain ⟨out,A,Q,K⟩ := ih u.board (b::rest) W
    refine ⟨out,?_,?_,rsRewindTrans (rsRewindWrite _ _ _) K⟩
    · rw [show 2*((b::tail).length+1)=2*(tail.length+1)+2 by simp only [List.length_cons]; omega]
      rw [Nat.add_comm _ 2,execute_add]
      simp only [execute.eq_2,execute.eq_1,E,F,A,List.nil_append]
    · simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using Q

private def rsReadyState {k : Nat} (p : ToomPoints k) (src ruler : WordHead) : ToomOperandState k :=
  .ready p ⟨src,ruler⟩ rsEmpty rsEmpty

def flatRightSecondReadyRef {B : Type} (a : ToomRoleLayout 2) (z : ToomRoleStack 2)
    (marks : List Unit) (hold : ToomLeftHold B 2) (park : ToomCallRails)
    (leftPoints : ToomPoints 2) (left : WordHead) (ruler src : List Bool) : ToomFlatState B 2 :=
  flatRightOperandRef a z marks (rsHold hold leftPoints left) park
    (rsReadyState (flatLaterPointBank ruler.length 2 src 1 (toomPointCount 2)) ⟨[],src⟩ ⟨[],ruler⟩)

private theorem rsRestoreRef {B : Type} {k : Nat} (hk : 0 < k) (a : ToomRoleLayout k) (z : ToomRoleStack k)
    (marks : List Unit) (hold : ToomRightHold B k) (park : ToomCallRails) (p : ToomPoints k)
    (past rest : List Bool) (ruler : WordHead) :
    let ref := flatRightOperandRef a z marks hold park
    execute (toomFlatTick hk) (past.length+1) (ref (.restore p ⟨⟨past,rest⟩,ruler⟩ rsEmpty rsEmpty)) =
      (ref (rsReadyState p ⟨[],past.reverse++rest⟩ ruler),[]) := by
  intro ref
  induction past generalizing rest with
  | nil => rfl
  | cons h t ih =>
    have E : execute (toomFlatTick hk) 1 (ref (.restore p ⟨⟨h::t,rest⟩,ruler⟩ rsEmpty rsEmpty)) =
        (ref (.restore p ⟨⟨t,h::rest⟩,ruler⟩ rsEmpty rsEmpty),[]) := rfl
    rw [List.length_cons,show t.length+1+1=1+(t.length+1) by omega,execute_add]
    simp only [E,ih,List.nil_append,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem flatRightSecondSourceFull (ruler src : List Bool) (Fits : src.length ≤ 2*ruler.length) :
    (rsSecondPorts ruler src).source = ⟨src.reverse,[]⟩ := flatSecondLeftSourceFull src ruler Fits

private theorem rsRightFinishRef {B : Type} (a : ToomRoleLayout 2) (z : ToomRoleStack 2)
    (marks : List Unit) (hold : ToomLeftHold B 2) (park : ToomCallRails)
    (leftPoints : ToomPoints 2) (left : WordHead) (ruler src : List Bool) (Fits : src.length ≤ 2*ruler.length) :
    let hk : 0 < (2 : Nat) := by decide
    ChargedSegment (toomFlatTick hk)
      (flatRightOperandRef a z marks (rsHold hold leftPoints left) park
        (flatLaterPrefixSite ruler.length src rsSecondLimb (rsEndSite 2) (rsSecondPorts ruler src)))
      (flatRightSecondReadyRef a z marks hold park leftPoints left ruler src)
      [] (2*ruler.length+src.length+6) := by
  intro hk
  let j := rsSecondLimb
  let ref := flatRightOperandRef a z marks (rsHold hold leftPoints left) park
  let p := flatLaterPointBank ruler.length 2 src 1 (toomPointCount 2)
  let ports := rsSecondPorts ruler src
  let sample := toomLimbWord ruler.length src j.val
  let start := ref (flatLaterPrefixSite ruler.length src j (rsEndSite 2) ports)
  let erase := ref (.erase j ⟨.gather,[],sample⟩ p ports rsEmpty)
  let limb := ref (.limb (rsAfterLimb j) p ports rsEmpty rsEmpty)
  let restore := ref (.restore p ports rsEmpty rsEmpty)
  have A : ChargedSegment (toomFlatTick hk) start erase [] 1 := ⟨1,by omega,rfl⟩
  have E := rsEraseRef hk a z marks (rsHold hold leftPoints left) park j p ports sample
  have L : sample.length=ruler.length := paddedWindowLength _ _
  rw [L] at E
  have C : ChargedSegment (toomFlatTick hk) limb restore [] 1 := ⟨1,by omega,rfl⟩
  have Source : ports.source = ⟨src.reverse,[]⟩ := flatRightSecondSourceFull ruler src Fits
  have Width : ports.ruler=⟨[],ruler⟩ := rfl
  have R := rsRestoreRef hk a z marks (rsHold hold leftPoints left) park p ports.source.past ports.source.rest ports.ruler
  change execute (toomFlatTick hk) (ports.source.past.length+1) restore = _ at R
  rw [Source,Width,List.length_reverse,List.reverse_reverse,List.append_nil] at R
  have D : ChargedSegment (toomFlatTick hk) restore (flatRightSecondReadyRef a z marks hold park leftPoints left ruler src)
      [] (src.length+1) := ⟨_,Nat.le_refl _,R⟩
  obtain ⟨n,C,E⟩ := ((A.join E).join C).join D
  exact ⟨n,by omega,E⟩

structure FlatRightFinishPreserved {k : Nat} (s t : FlatOperandBitState k) : Prop where
  layout : t.layout = s.layout
  stack : t.stack = s.stack
  depth : t.depth = s.depth
  other : ∀ x, x ≠ flatRightOperandRole s.layout 0 → x ≠ flatRightOperandRole s.layout 2 → t.bank x = s.bank x

/-- Actual second right final site, actual shared-scratch erase and
terminal right restoration. Stops at the original right .ready,
before the global scheduler performs any child selection. -/
theorem mountedToomFlatRightSecondFinish {B : Type}
    (s : FlatOperandBitState 2) (ruler src : List Bool) (z : ToomRoleStack 2) (marks : List Unit)
    (hold : ToomLeftHold B 2) (park : ToomCallRails) (leftPoints : ToomPoints 2) (left : WordHead)
    (Fits : src.length ≤ 2*ruler.length)
    (X : WordBitView (s.bank (flatRightOperandRole s.layout 0)) (rsSecondPorts ruler src).source)
    (Y : WordBitView (s.bank (flatRightOperandRole s.layout 1)) ⟨[],ruler⟩)
    (Z : WordBitView (s.bank (flatRightOperandRole s.layout 2)) ⟨[],toomLimbWord ruler.length src 1⟩) :
    let hk : 0 < (2 : Nat) := by decide
    let j := rsSecondLimb
    let n := rsEndSite 2
    ∃ (erase clean : FlatLimbEraseBitState 2) (out : FlatOperandBitState 2),
      execute flatRightFirstFenceTick 1
        (.sites (⟨.site n,s⟩ : FlatLaterSites 2 j)) = (.eraseGather erase,[]) ∧
      execute flatLimbEraseBitTick (3*ruler.length+4) erase = (clean,[]) ∧
      execute (flatRightRestoreTick j) (2*src.length+3)
        ⟨.limb,⟨s.phase,clean.layout,clean.bank,clean.stack,clean.depth⟩⟩ = (⟨.ready,out⟩,[]) ∧
      ChargedSegment (toomFlatTick hk)
        (flatRightOperandRef s.layout z marks (rsHold hold leftPoints left) park
          (flatLaterPrefixSite ruler.length src j n (rsSecondPorts ruler src)))
        (flatRightSecondReadyRef s.layout z marks hold park leftPoints left ruler src)
        [] (2*ruler.length+src.length+6) ∧
      FlatRightFinishPreserved s out ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 0)) ⟨[],src⟩ ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 1)) ⟨[],ruler⟩ ∧
      WordBitView (out.bank (flatRightOperandRole out.layout 2)) ⟨[],[]⟩ := by
  intro hk j n
  let sample := toomLimbWord ruler.length src 1
  let erase : FlatLimbEraseBitState 2 := ⟨.gather,s.layout,s.bank,s.stack,s.depth⟩
  have Len : sample.length=ruler.length := paddedWindowLength _ _
  obtain ⟨clean,Erase,_,Blank,K0⟩ := flatLimbEraseBits erase sample rfl Z
  rw [Len] at Erase
  let st : FlatOperandBitState 2 := ⟨s.phase,clean.layout,clean.bank,clean.stack,clean.depth⟩
  have E : (rsSecondPorts ruler src).source = ⟨src.reverse,[]⟩ := flatRightSecondSourceFull ruler src Fits
  rw [E] at X
  have L0 : st.layout=s.layout := K0.layout
  have A0 (x : ToomGlobalRole 2) (N : x ≠ flatRightOperandRole s.layout 2) : st.bank x = s.bank x := K0.other x N
  have V : WordBitView (st.bank (flatRightOperandRole st.layout 0)) ⟨src.reverse,[]⟩ := by
    rw [L0,A0 _ (flatRightOperandSourceAway s.layout 2)]; exact X
  obtain ⟨out,R,Word,K⟩ := flatRightRestoreRun j st src.reverse [] V
  rw [List.length_reverse] at R
  have Gate : execute (flatRightRestoreTick j) 1 ⟨.limb,st⟩ = (⟨.restore,st⟩,[]) := rfl
  have Full : execute (flatRightRestoreTick j) (2*src.length+3) ⟨.limb,st⟩ = (⟨.ready,out⟩,[]) := by
    rw [show 2*src.length+3=1+2*(src.length+1) by omega,execute_add,Gate]
    simp only [R,List.nil_append]
  have Keep : FlatRightFinishPreserved s out := ⟨K.layout.trans L0,K.stack.trans K0.stack,K.depth.trans K0.depth,
    fun x P S => (K.other x (by rw [L0]; exact P)).trans (A0 x S)⟩
  refine ⟨erase,clean,out,rfl,Erase,Full,rsRightFinishRef s.layout z marks hold park leftPoints left ruler src Fits,
    Keep,by simpa only [List.reverse_reverse,List.append_nil] using Word,?_,?_⟩
  · change WordBitView (out.bank (flatOperandRole out.layout 1)) _
    rw [Keep.layout,Keep.other _
      (Ne.symm (flatRightOperandSourceAway s.layout 1))
      (fun E => (by decide : (1:Fin 3) ≠ 2) ((flatOperandRole s.layout).injective E))]
    exact Y
  · change WordBitView (out.bank (flatOperandRole out.layout 2)) _
    rw [K.layout,K.other _ (Ne.symm (flatRightOperandSourceAway st.layout 2))]
    exact Blank

end PrimeFieldTapeLedger.ReducedAddTape
