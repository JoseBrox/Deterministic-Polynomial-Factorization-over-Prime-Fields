import FactorizationAlgebra.MountedToomFlatOperandSignedBits

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Arity-bounded site and carry only. The terminal site issues the
original scratch eraser; no later limb or eraser arithmetic runs here. -/
inductive FlatFirstLimbBitPhase (k : Nat) where
  | site (i : Fin (toomPointCount k+1))
  | work (i : Fin (toomPointCount k)) (p : SignedBitPhase 1)
  | eraseGather

structure FlatFirstLimbBitState (k : Nat) where
  phase : FlatFirstLimbBitPhase k
  layout : ToomRoleLayout k
  bank : ToomGlobalRole k → Bool → ContinuationBitTape
  stack : ToomContinuationLane k → ContinuationBitTape
  depth : Unit → ContinuationBitTape

private def limbSite {k : Nat} (i : Fin (toomPointCount k)) : Fin (toomPointCount k+1) :=
  ⟨i.val,by have := i.isLt; omega⟩

private def limbNext {k : Nat} (i : Fin (toomPointCount k)) : Fin (toomPointCount k+1) :=
  ⟨i.val+1,by have := i.isLt; omega⟩

private def limbSignedEmbed {k : Nat} (s : FlatOperandSignedState k) : FlatFirstLimbBitState k :=
  let b := s.body
  ⟨(match s.stage with
      | .issue => .site (limbSite b.site)
      | .work => .work b.site b.phase
      | .next => .site (limbNext b.site)),b.layout,b.bank,b.stack,b.depth⟩

private def limbSignedBody {k : Nat} (s : FlatFirstLimbBitState k)
    (i : Fin (toomPointCount k)) (phase : SignedBitPhase 1) : FlatOperandSignedBody k :=
  ⟨phase,i,s.layout,s.bank,s.stack,s.depth⟩

/-- Execute the same signed transition on the same live bank at each
site. The paid return of one contribution is the next finite site
card, with no reset or extra bank between sites. -/
def flatFirstLimbBitTick {k : Nat} (s : FlatFirstLimbBitState k) : FlatFirstLimbBitState k × List Bool :=
  match s.phase with
  | .site i =>
    if h : i.val < toomPointCount k then
      let v := flatOperandSignedTick ⟨.issue,limbSignedBody s ⟨i.val,h⟩ (.scan (fixedCarryZero 1))⟩
      (limbSignedEmbed v.1,v.2)
    else (⟨.eraseGather,s.layout,s.bank,s.stack,s.depth⟩,[])
  | .work i p =>
    let v := flatOperandSignedTick ⟨.work,limbSignedBody s i p⟩
    (limbSignedEmbed v.1,v.2)
  | .eraseGather => (s,[])

def flatFirstLimbEnter {k : Nat} (s : FlatOperandBitState k) : Option (FlatFirstLimbBitState k) :=
  match s.phase with
  | .site => some ⟨.site ⟨0,by omega⟩,s.layout,s.bank,s.stack,s.depth⟩
  | _ => none

private theorem limbEmbedLive {k : Nat} (s : FlatOperandSignedState k) (H : s.stage ≠ .next) :
    flatFirstLimbBitTick (limbSignedEmbed s) =
      let q := flatOperandSignedTick s
      (limbSignedEmbed q.1,q.2) := by
  rcases s with ⟨p,⟨phase,i,a,b,z,d⟩⟩
  cases p with
  | issue =>
    simp only [limbSignedEmbed,flatFirstLimbBitTick,limbSite,dite_eq_left i.isLt,flatOperandSignedTick,
      limbSignedBody]
  | work => rfl
  | next => exact False.elim (H rfl)

/-- Stop at the first return of the one-site receipt; any idle suffix
of the local runner is not executed by the real multi-site scheduler. -/
private theorem limbLiftSigned {k : Nat} (n : Nat) (s out : FlatOperandSignedState k)
    (E : execute flatOperandSignedTick n s = (out,[])) :
    ChargedSegment flatFirstLimbBitTick (limbSignedEmbed s) (limbSignedEmbed out) [] n := by
  induction n generalizing s with
  | zero =>
    have H : s = out := congrArg Prod.fst E
    subst out
    exact ⟨0,by omega,rfl⟩
  | succ n ih =>
    by_cases H : s.stage = .next
    · have I : flatOperandSignedTick s = (s,[]) := by rcases s with ⟨p,b⟩; cases p <;> first | rfl | contradiction
      have K (m : Nat) : execute flatOperandSignedTick m s = (s,[]) := by
        induction m with
        | zero => rfl
        | succ m im => simp only [execute.eq_2,I,im,List.nil_append]
      have T : s = out := congrArg Prod.fst ((K (n+1)).symm.trans E)
      subst out
      exact ⟨0,by omega,rfl⟩
    · let u := (flatOperandSignedTick s).1
      have J : (flatOperandSignedTick s).2 = [] := by
        have K := congrArg Prod.snd E
        rw [execute.eq_2] at K
        exact (List.append_eq_nil_iff.mp K).1
      have W : execute flatOperandSignedTick n u = (out,[]) := by
        have F := congrArg Prod.fst E
        have G := congrArg Prod.snd E
        rw [execute.eq_2] at F G
        exact Prod.ext F (List.append_eq_nil_iff.mp G).2
      have A : ChargedSegment flatFirstLimbBitTick (limbSignedEmbed s) (limbSignedEmbed u) [] 1 :=
        ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,limbEmbedLive s H,u,J,List.nil_append]⟩
      obtain ⟨m,M,F⟩ := A.join (ih u W)
      exact ⟨m,by omega,F⟩

def flatFirstLimbPointWord {k : Nat} (j q : Nat) (value : List Bool) (i : Fin (toomPointCount k)) : WordHead :=
  ⟨[],if i.val < j then value else List.replicate q false⟩

structure FlatFirstLimbView {k : Nat} (s : FlatFirstLimbBitState k)
    (j : Fin (toomPointCount k+1)) (q : Nat) (sample value : List Bool) : Prop where
  phase : s.phase = .site j
  points : ∀ i, WordBitView (s.bank (flatFanRole s.layout (.left i))) (flatFirstLimbPointWord j.val q value i)
  delay : WordBitView (s.bank (flatOperandDelayRole s.layout)) ⟨[],[]⟩
  scratch : WordBitView (s.bank (flatOperandRole s.layout 2)) ⟨[],sample⟩

structure FlatFirstLimbPreserved {k : Nat} (s out : FlatFirstLimbBitState k) : Prop where
  layout : out.layout = s.layout
  stack : out.stack = s.stack
  depth : out.depth = s.depth
  other : ∀ j, (∀ i, j ≠ flatFanRole s.layout (.left i)) →
    j ≠ flatOperandDelayRole s.layout → j ≠ flatOperandRole s.layout 2 →
    out.bank j = s.bank j

private theorem limbPreserved_refl {k : Nat} (s : FlatFirstLimbBitState k) : FlatFirstLimbPreserved s s :=
  ⟨rfl,rfl,rfl,fun _ _ _ _ => rfl⟩

private theorem limbPreserved_trans {k : Nat} {s t u : FlatFirstLimbBitState k}
    (P : FlatFirstLimbPreserved s t) (Q : FlatFirstLimbPreserved t u) : FlatFirstLimbPreserved s u :=
  ⟨Q.layout.trans P.layout,Q.stack.trans P.stack,Q.depth.trans P.depth,fun j A D S =>
    (Q.other j (fun i => by rw [P.layout]; exact A i) (by rw [P.layout]; exact D)
      (by rw [P.layout]; exact S)).trans (P.other j A D S)⟩

private theorem limbPoint_ne {k : Nat} (a : ToomRoleLayout k) {i j : Fin (toomPointCount k)}
    (H : i≠j) : flatFanRole a (.left i) ≠ flatFanRole a (.left j) := by
  intro E
  have K := congrArg Fin.val (Sum.inr.inj (a.injective E))
  apply H
  exact Fin.ext K

private theorem limbPoint_ne_delay {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    flatFanRole a (.left i) ≠ flatOperandDelayRole a := by
  intro E
  have K := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change i.val = toomStackSlots k+toomPointCount k+2 at K
  have := i.isLt
  omega

private theorem limbPoint_ne_scratch {k : Nat} (a : ToomRoleLayout k) (i : Fin (toomPointCount k)) :
    flatFanRole a (.left i) ≠ flatOperandRole a 2 := by
  intro E
  have K := congrArg Fin.val (Sum.inr.inj (a.injective E))
  change i.val = toomStackSlots k+toomPointCount k+1 at K
  have := i.isLt
  omega

private theorem limbUpdatePoints {k : Nat} (q : Nat) (value : List Bool) (i : Fin (toomPointCount k)) :
    flatOperandSignedReplace (flatFirstLimbPointWord i.val q value) i ⟨[],value⟩ =
      flatFirstLimbPointWord (i.val+1) q value := by
  funext j
  by_cases H : j=i
  · subst j
    simp [flatOperandSignedReplace,flatFirstLimbPointWord]
  · have K : j.val ≠ i.val := fun E => H (Fin.ext E)
    have E : j.val < i.val+1 ↔ j.val < i.val := by omega
    simp [flatOperandSignedReplace,flatFirstLimbPointWord,H,E]

/-- Comparison state at an actual site of left limb zero. Its board
contains the one shared scratch and exactly the original point rails. -/
def flatFirstLimbSiteRef {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (ports : ToomOperandPorts)
    (i : Fin (toomPointCount k+1)) (q : Nat) (sample value : List Bool) : ToomFlatState B k :=
  flatFirstOperandRef a stack marks hold parking
    (.site ⟨0,hk⟩ i (flatFirstLimbPointWord i.val q value) ports ⟨[],sample⟩ ⟨[],[]⟩)

def flatFirstLimbEraseRef {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (ports : ToomOperandPorts)
    (q : Nat) (sample value : List Bool) : ToomFlatState B k :=
  flatFirstOperandRef a stack marks hold parking
    (.erase ⟨0,hk⟩ ⟨.gather,[],sample⟩ (flatFirstLimbPointWord (toomPointCount k) q value)
      ports ⟨[],[]⟩)

private theorem flatFirstLimbRefExit {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (hold : ToomLeftHold B k) (parking : ToomCallRails) (ports : ToomOperandPorts)
    (q : Nat) (sample value : List Bool) :
    toomFlatTick hk (flatFirstLimbSiteRef hk a stack marks hold parking ports
      ⟨toomPointCount k,by omega⟩ q sample value) =
      (flatFirstLimbEraseRef hk a stack marks hold parking ports q sample value,[]) := by
  let view := flatFirstOperandRef a stack marks hold parking
  change (let t := toomOperandTick (.site ⟨0,hk⟩ ⟨toomPointCount k,by omega⟩
    (flatFirstLimbPointWord (toomPointCount k) q value) ports ⟨[],sample⟩ ⟨[],[]⟩); (view t.1,t.2)) = _
  simp only [toomOperandTick,dite_eq_right (Nat.lt_irrefl _),flatFirstLimbEraseRef,view]


private theorem limbCanonicalValue (q : Nat) (sample result : List Bool)
    (F : sample.length ≤ q-1) (L : result.length = q)
    (V : signedWordValue result = (represented id sample : Int)) :
    result = canonicalBits q (represented id sample) := by
  have Small : represented id sample < 2^q :=
    (represented_lt id sample).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have N : 0 ≤ signedWordValue result := by rw [V]; exact Int.natCast_nonneg _
  have E : represented id result = represented id sample := by
    exact_mod_cast (signedWordNonnegative result N).symm.trans V
  apply sameBits
  · rw [L,canonicalBits_length]
  · rw [E]
    unfold canonicalBits
    rw [represented_map]
    exact (encode_read q (represented id sample) 0 0 Small (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1.symm

/-- One step of the single site-index invariant. Each unvisited point
still holds its original zero word; every completed point holds this
same scratch value. The sign-range proof is derived once from width,
rather than asking the next site for an overflow certificate. -/
theorem flatFirstLimbOneSite {B : Type} {k : Nat} (hk : 0 < k) (s : FlatFirstLimbBitState k)
    (stack : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (parking : ToomCallRails)
    (ports : ToomOperandPorts) (i : Fin (toomPointCount k)) (q : Nat) (sample : List Bool)
    (F : sample.length < q)
    (V : FlatFirstLimbView s (limbSite i) q sample (canonicalBits q (represented id sample)))
    (C : ContinuationBitView (toomContinuationCodec k) s.stack stack)
    (D : ContinuationBitView toomDepthBitCodec s.depth marks) :
    let value := canonicalBits q (represented id sample)
    ∃ out, ChargedSegment flatFirstLimbBitTick s out [] (4*q+6) ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstLimbSiteRef hk s.layout stack marks hold parking ports (limbSite i) q sample value)
        (flatFirstLimbSiteRef hk s.layout stack marks hold parking ports (limbNext i) q sample value)
        [] (2*q+4) ∧
      FlatFirstLimbView out (limbNext i) q sample value ∧ FlatFirstLimbPreserved s out ∧
      ContinuationBitView (toomContinuationCodec k) out.stack stack ∧
      ContinuationBitView toomDepthBitCodec out.depth marks := by
  intro value
  let p := flatFirstLimbPointWord (k := k) i.val q value
  let acc := List.replicate q false
  let siteBit : FlatOperandBitState k := ⟨.site,s.layout,s.bank,s.stack,s.depth⟩
  have A : p i = ⟨[],acc⟩ := by simp [p,flatFirstLimbPointWord,acc]
  have X : WordBitView (s.bank (flatOperandSignedRoles s.layout i).accumulator) ⟨[],acc⟩ := by
    have H := V.points i
    change WordBitView (s.bank (flatOperandSignedRoles s.layout i).accumulator) (p i) at H
    rw [A] at H
    exact H
  have Len : acc.length = q := List.length_replicate
  have L : 0 < acc.length := by rw [Len]; omega
  have Space : ([] : List Bool).length+sample.length ≤ acc.length := by
    rw [Len,List.length_nil,Nat.zero_add]; omega
  have Eq : signedWordValue acc+1*(represented id sample : Int)*2^(([] : List Bool).length) =
      (represented id sample : Int) := by
    simp only [acc,signedZeroBits,List.length_nil,pow_zero,Int.one_mul,Int.mul_one,Int.zero_add]
  have lo : -((2:Int)^(acc.length-1)) ≤ signedWordValue acc+1*(represented id sample : Int)*
      2^(([] : List Bool).length) := by
    rw [Eq]; have H : 0 ≤ (2:Int)^(acc.length-1) := by positivity
    exact (by omega : -((2:Int)^(acc.length-1)) ≤ 0).trans (Int.natCast_nonneg _)
  have hi : signedWordValue acc+1*(represented id sample : Int)*2^(([] : List Bool).length) <
      (2:Int)^(acc.length-1) := by
    rw [Eq,Len]
    exact_mod_cast (represented_lt id sample).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega : sample.length ≤ q-1))
  obtain ⟨start,t,res,J,_,Run,Stage,Ref,RLen,RVal,T,Keep,CS,DS⟩ :=
    mountedToomFlatOperandSignedBits hk siteBit stack marks hold parking i p ports acc [] sample
      rfl A X V.delay V.scratch C D L Space lo hi
  rw [Len] at RLen
  rw [Eq] at RVal
  rw [Len] at Run Ref
  have R : res = value := limbCanonicalValue q sample res (by omega) RLen RVal
  rw [R] at Ref T
  have Ref' : ChargedSegment (toomFlatTick hk)
      (flatFirstLimbSiteRef hk s.layout stack marks hold parking ports (limbSite i) q sample value)
      (flatFirstLimbSiteRef hk s.layout stack marks hold parking ports (limbNext i) q sample value)
      [] (2*q+4) := by
    unfold flatFirstLimbSiteRef
    rw [show (limbNext i).val = i.val+1 from rfl,← limbUpdatePoints q value i]
    exact Ref
  have Begin : start = ⟨.issue,limbSignedBody s i (.scan (fixedCarryZero 1))⟩ := by
    simpa only [flatOperandSignedEnter,siteBit,Option.some.injEq,limbSignedBody] using J.symm
  have Em : limbSignedEmbed start = s := by
    rw [Begin]
    cases s
    simp only [limbSignedEmbed,limbSignedBody]
    congr 1
    exact V.phase.symm
  obtain ⟨n,Cap,Exec⟩ := Run
  have Actual := limbLiftSigned n start t Exec
  rw [Em] at Actual
  obtain ⟨m,MC,M⟩ := Actual
  let out := limbSignedEmbed t
  have B : start.body = limbSignedBody s i (.scan (fixedCarryZero 1)) := congrArg FlatOperandSignedState.body Begin
  rw [B] at Keep
  have Layout : t.body.layout = s.layout := Keep.layout
  have Index : t.body.site = i := Keep.site
  have OLayout : out.layout = s.layout := Layout
  have P : FlatFirstLimbPreserved s out := ⟨OLayout,Keep.stack,Keep.depth,
    fun j A D S => Keep.other j (A i) D S⟩
  have EPhase : out.phase = .site (limbNext i) := by simp only [out,limbSignedEmbed,Stage,Index]
  have Delay : WordBitView (out.bank (flatOperandDelayRole out.layout)) ⟨[],[]⟩ := T.delay
  have Scratch : WordBitView (out.bank (flatOperandRole out.layout 2)) ⟨[],sample⟩ := T.sample
  have Points : ∀ j, WordBitView (out.bank (flatFanRole out.layout (.left j)))
      (flatFirstLimbPointWord (limbNext i).val q value j) := by
    intro j
    rw [show (limbNext i).val = i.val+1 from rfl,← limbUpdatePoints q value i]
    by_cases Q : j=i
    · subst j
      simp only [flatOperandSignedReplace,ite_true]
      have W := T.accumulator
      change WordBitView (t.body.bank (flatFanRole t.body.layout (.left t.body.site))) ⟨[],value⟩ at W
      rw [Index] at W
      exact W
    · simp only [flatOperandSignedReplace,ite_eq_right Q]
      rw [OLayout]
      have Pres : out.bank (flatFanRole s.layout (.left j)) = s.bank (flatFanRole s.layout (.left j)) :=
        Keep.other _ (limbPoint_ne s.layout Q) (limbPoint_ne_delay s.layout j)
          (limbPoint_ne_scratch s.layout j)
      rw [Pres]
      exact V.points j
  exact ⟨out,⟨m,by omega,M⟩,Ref',⟨EPhase,Points,Delay,Scratch⟩,P,CS,DS⟩

private theorem limbSitesSuffix {B : Type} {k : Nat} (hk : 0 < k) (s : FlatFirstLimbBitState k)
    (stack : ToomRoleStack k) (marks : List Unit) (hold : ToomLeftHold B k) (parking : ToomCallRails)
    (ports : ToomOperandPorts) (j : Fin (toomPointCount k+1)) (m q : Nat) (sample : List Bool)
    (Fit : j.val+m ≤ toomPointCount k) (F : sample.length < q)
    (V : FlatFirstLimbView s j q sample (canonicalBits q (represented id sample)))
    (C : ContinuationBitView (toomContinuationCodec k) s.stack stack)
    (D : ContinuationBitView toomDepthBitCodec s.depth marks) :
    let value := canonicalBits q (represented id sample)
    let stop : Fin (toomPointCount k+1) := ⟨j.val+m,by omega⟩
    ∃ out, ChargedSegment flatFirstLimbBitTick s out [] (m*(4*q+6)) ∧
      ChargedSegment (toomFlatTick hk)
        (flatFirstLimbSiteRef hk s.layout stack marks hold parking ports j q sample value)
        (flatFirstLimbSiteRef hk s.layout stack marks hold parking ports stop q sample value)
        [] (m*(2*q+4)) ∧
      FlatFirstLimbView out stop q sample value ∧ FlatFirstLimbPreserved s out ∧
      ContinuationBitView (toomContinuationCodec k) out.stack stack ∧
      ContinuationBitView toomDepthBitCodec out.depth marks := by
  intro value stop
  induction m generalizing j s with
  | zero =>
    have E : stop = j := by apply Fin.ext; rfl
    rw [E]
    exact ⟨s,⟨0,by omega,rfl⟩,⟨0,by omega,rfl⟩,V,limbPreserved_refl s,C,D⟩
  | succ m ih =>
    let i : Fin (toomPointCount k) := ⟨j.val,by omega⟩
    have At : limbSite i = j := by apply Fin.ext; rfl
    rw [← At] at V
    obtain ⟨u,Tape,Ref,W,P,CS,DS⟩ := flatFirstLimbOneSite hk s stack marks hold parking ports i q sample F V C D
    have J : (limbNext i).val+m ≤ toomPointCount k := by change j.val+1+m ≤ _; omega
    obtain ⟨out,T',R',Q,P',C',D'⟩ := ih u (limbNext i) J W CS DS
    have E : (⟨(limbNext i).val+m,by omega⟩ : Fin (toomPointCount k+1)) = stop := by
      apply Fin.ext
      change j.val+1+m = j.val+(m+1)
      omega
    rw [P.layout,E] at R'
    rw [E] at Q
    rw [At] at Ref
    obtain ⟨t,tL,tRun⟩ := Tape.join T'
    obtain ⟨r,rL,rRun⟩ := Ref.join R'
    exact ⟨out,⟨t,by rw [Nat.succ_mul]; omega,tRun⟩,⟨r,by rw [Nat.succ_mul]; omega,rRun⟩,Q,
      limbPreserved_trans P P',C',D'⟩


private def firstLimbHold {B : Type} {k : Nat} (right extent : WordHead) (fixed : ToomRawFixed B k)
    (w : ToomFanState (ToomRawTarget k) (toomRawBurst k)) : ToomLeftHold B k :=
  ⟨fixed.workspace,right,fun i => w.ports (.right i),fixed.products,
    ⟨fun i => w.ports (.delay i),w.ports .accumulator,extent,fixed.divScratch,fixed.output⟩⟩

def flatFirstLimbEraseEntry {B : Type} {k : Nat} (hk : 0 < k)
    (a : ToomRoleLayout k) (stack : ToomRoleStack k) (marks : List Unit)
    (src ruler : List Bool) (right extent : WordHead) (fixed : ToomRawFixed B k) : ToomFlatState B k :=
  let w := flatFanPreparedState (k := k) ruler
  let c := flatOperandPreparedWindow ruler src
  let q := toomPointWidth ruler.length k
  let sample := c.chunk.rest
  flatFirstLimbEraseRef hk a stack marks (firstLimbHold right extent fixed w) fixed.parking
    ⟨c.product,c.width⟩ q sample (canonicalBits q (represented id sample))

def flatFirstLimbBitBudget (k q : Nat) : Nat := toomPointCount k*(4*q+6)+1
def flatFirstLimbRefBudget (k q : Nat) : Nat := toomPointCount k*(2*q+4)+1

/-- Entire first global left-limb site loop on the original role bank,
then the paid, actual scratch-erase entry. The shared sample/delay are
rewound by every existing signed passage, not replaced. This endpoint
does not claim to erase scratch or to run arithmetic of later limbs. -/
theorem mountedToomFlatFirstLimbBits {B : Type} {k : Nat} (hk : 0 < k)
    (s : FlatOperandBitState k) (stack : ToomRoleStack k) (marks : List Unit)
    (src ruler : List Bool) (right extent : WordHead) (fixed : ToomRawFixed B k)
    (H : s.phase = .site) (E : fixed.opDelay = ⟨[],[]⟩)
    (A : ∀ i, WordBitView (s.bank (flatFanRole s.layout (.left i)))
      (⟨[],List.replicate (toomPointWidth ruler.length k) false⟩ : WordHead))
    (D : WordBitView (s.bank (flatOperandDelayRole s.layout)) fixed.opDelay)
    (Y : WordBitView (s.bank (flatOperandRole s.layout 2)) (flatOperandPreparedWindow ruler src).chunk)
    (S : ContinuationBitView (toomContinuationCodec k) s.stack stack)
    (U : ContinuationBitView toomDepthBitCodec s.depth marks) :
    let q := toomPointWidth ruler.length k
    let sample := (flatOperandPreparedWindow ruler src).chunk.rest
    let value := canonicalBits q (represented id sample)
    ∃ start out, flatFirstLimbEnter s = some start ∧ start.bank = s.bank ∧
      ChargedSegment flatFirstLimbBitTick start out [] (flatFirstLimbBitBudget k q) ∧
      ChargedSegment (toomFlatTick hk)
        (flatOperandFirstSiteRef hk s.layout stack marks src ruler right extent fixed)
        (flatFirstLimbEraseEntry hk s.layout stack marks src ruler right extent fixed)
        [] (flatFirstLimbRefBudget k q) ∧
      out.phase = .eraseGather ∧
      (∀ i, WordBitView (out.bank (flatFanRole out.layout (.left i))) ⟨[],value⟩) ∧
      WordBitView (out.bank (flatOperandDelayRole out.layout)) ⟨[],[]⟩ ∧
      WordBitView (out.bank (flatOperandRole out.layout 2)) ⟨[],sample⟩ ∧
      FlatFirstLimbPreserved start out ∧
      ContinuationBitView (toomContinuationCodec k) out.stack stack ∧
      ContinuationBitView toomDepthBitCodec out.depth marks := by
  intro q sample value
  let start : FlatFirstLimbBitState k := ⟨.site ⟨0,by omega⟩,s.layout,s.bank,s.stack,s.depth⟩
  let c := flatOperandPreparedWindow ruler src
  let w := flatFanPreparedState (k := k) ruler
  let hold := firstLimbHold right extent fixed w
  let ports : ToomOperandPorts := ⟨c.product,c.width⟩
  let z : Fin (toomPointCount k+1) := ⟨0,by omega⟩
  let last : Fin (toomPointCount k+1) := ⟨toomPointCount k,by omega⟩
  have P : 0 < toomSlack k := by unfold toomSlack; exact Nat.mul_pos hk (by omega)
  have SL : sample.length = ruler.length := paddedWindowLength _ _
  have F : sample.length < q := by rw [SL]; unfold q toomPointWidth; omega
  have AV : FlatFirstLimbView start z q sample value := by
    refine ⟨rfl,?_,E ▸ D,Y⟩
    intro i
    change WordBitView (s.bank (flatFanRole s.layout (.left i))) (flatFirstLimbPointWord 0 q value i)
    simp only [flatFirstLimbPointWord,Nat.not_lt_zero,ite_false]
    exact A i
  have Fit : z.val+toomPointCount k ≤ toomPointCount k := by change 0+_ ≤ _; omega
  obtain ⟨done,Tape,Ref,V,Keep,CS,DS⟩ :=
    limbSitesSuffix hk start stack marks hold fixed.parking ports z (toomPointCount k) q sample Fit F AV S U
  have EL : (⟨z.val+toomPointCount k,by omega⟩ : Fin (toomPointCount k+1)) = last := by
    apply Fin.ext
    change 0+toomPointCount k = toomPointCount k
    omega
  rw [EL] at Ref V
  have Ready : done.phase = .site last := V.phase
  let out : FlatFirstLimbBitState k := {done with phase := .eraseGather}
  have FenceBit : ChargedSegment flatFirstLimbBitTick done out [] 1 := by
    refine ⟨1,by omega,?_⟩
    have Non : ¬last.val < toomPointCount k := Nat.lt_irrefl _
    simp only [execute.eq_2,execute.eq_1,List.nil_append,flatFirstLimbBitTick,Ready,dite_eq_right Non,out]
  have Before :
      flatFirstLimbSiteRef hk s.layout stack marks hold fixed.parking ports z q sample value =
        flatOperandFirstSiteRef hk s.layout stack marks src ruler right extent fixed := by
    have Point : flatFirstLimbPointWord z.val q value = fun i => w.ports (.left i) := by
      funext i
      have W := (flatFanPreparedWidths ruler i).1
      change flatFirstLimbPointWord 0 q value i = _
      simp only [flatFirstLimbPointWord,Nat.not_lt_zero,ite_false]
      exact W.symm
    unfold flatFirstLimbSiteRef flatOperandFirstSiteRef
    change flatFirstOperandRef s.layout stack marks hold fixed.parking
        (.site ⟨0,hk⟩ z (flatFirstLimbPointWord z.val q value) ports ⟨[],sample⟩ ⟨[],[]⟩) =
      flatFirstOperandRef s.layout stack marks hold fixed.parking
        (.site ⟨0,hk⟩ z (fun i => w.ports (.left i)) ports ⟨[],sample⟩ fixed.opDelay)
    rw [Point,E]
  have FenceRef : ChargedSegment (toomFlatTick hk)
      (flatFirstLimbSiteRef hk s.layout stack marks hold fixed.parking ports last q sample value)
      (flatFirstLimbEraseEntry hk s.layout stack marks src ruler right extent fixed) [] 1 := by
    have X : toomFlatTick hk (flatFirstLimbSiteRef hk s.layout stack marks hold fixed.parking ports
      last q sample value) = (flatFirstLimbEraseEntry hk s.layout stack marks src ruler right extent fixed,[]) :=
        flatFirstLimbRefExit hk s.layout stack marks hold fixed.parking ports q sample value
    exact ⟨1,by omega,by simp only [execute.eq_2,execute.eq_1,X,List.nil_append]⟩
  change ChargedSegment (toomFlatTick hk)
    (flatFirstLimbSiteRef hk s.layout stack marks hold fixed.parking ports z q sample value)
    (flatFirstLimbSiteRef hk s.layout stack marks hold fixed.parking ports last q sample value)
    [] _ at Ref
  rw [Before] at Ref
  have Out : FlatFirstLimbPreserved start out := limbPreserved_trans Keep ⟨rfl,rfl,rfl,fun _ _ _ _ => rfl⟩
  have AP (i : Fin (toomPointCount k)) : WordBitView (out.bank (flatFanRole out.layout (.left i))) ⟨[],value⟩ := by
    have W := V.points i
    have K : i.val < last.val := i.isLt
    simpa only [flatFirstLimbPointWord,ite_eq_left K] using W
  exact ⟨start,out,by simp only [flatFirstLimbEnter,H,start],rfl,Tape.join FenceBit,Ref.join FenceRef,rfl,
    AP,V.delay,V.scratch,Out,CS,DS⟩

/-- A point is never one of the three active first-window ports, even
under a nonidentity physical permutation. -/
theorem flatFirstLimbPointAwayWindow {k : Nat} (a : ToomRoleLayout k)
    (i : Fin (toomPointCount k)) (j : Fin 3) : flatFanRole a (.left i) ≠ flatOperandRole a j := by
  fin_cases j
  · intro E
    have K := a.injective E
    change (Sum.inr (flatFanLoan (.left i)) : ToomGlobalRole k) = .inl 0 at K
    cases K
  · intro E
    have K := congrArg Fin.val (Sum.inr.inj (a.injective E))
    change i.val = toomStackSlots k+toomPointCount k+0 at K
    have := i.isLt
    omega
  · exact limbPoint_ne_scratch a i

end PrimeFieldTapeLedger.ReducedAddTape
