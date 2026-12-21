import FactorizationAlgebra.PublicHigherLeadingCapture

namespace PrimeFieldTapeLedger.ReducedAddTape.PublicHigherLeadingInverse

open PrimeFieldFactorization PublicFactorInputCodec PublicFactorOutputCodec
open PublicNonmonicPowerIngress (Banks Kept DigitPos)
open ResultReissue (PowerState powerTick exponentFold powerBudget)
open ConductorLiveAccumulation (Layout)

open PublicNonmonicPowerIngress.ModulusSeed

-- The old exponent and seeds use the same physical column transitions.
-- Here the already captured base does not take part in the ruler sweep.

structure Original where
  kept : Kept
  packed : PackedHead

inductive Mode where
  | copy (pos : DigitPos) (borrow : Bool) | restore | rewindExp | ready | bad

structure Boot where
  mode : Mode
  orig : Original
  base : WordHead
  modulus : WordHead
  banks : Banks

private def bad (s : Boot) : Boot × List Bool := ({s with mode := .bad},[])

/-- The only moving source is the original live modulus. In the first
pass its occupied bits drive p−2 and the old blank one and zero ports.
The return pass physically reverses the temporary exponent into the old
blank power exponent lane and restores modulus and operands. The
captured base and all polynomial lanes remain stationary. -/
def bootTick (s : Boot) : Boot × List Bool :=
  let z := s.banks
  match s.mode with
  | .ready | .bad => (s,[])
  | .copy pos borrow =>
    match s.modulus.rest,z.one.rest,z.zero.rest,z.scratch.rest with
    | r::rs,[],[],[] =>
      let d := column pos r borrow
      (⟨.copy (nextPos pos) d.2,s.orig,s.base,s.modulus.advance r rs,
        {z with one := ⟨firstSeed pos::z.one.past,[]⟩, zero := ⟨false::z.zero.past,[]⟩, scratch := ⟨d.1::z.scratch.past,[]⟩}⟩,[])
    | [],[],[],[] => ({s with mode := .restore},[])
    | _,_,_,_ => bad s
  | .restore =>
    match s.modulus.past,z.one.past,z.zero.past,z.scratch.past,z.exponent.rest with
    | r::rs,b::bs,c::cs,e::es,[] =>
      (⟨.restore,s.orig,s.base,⟨rs,r::s.modulus.rest⟩,
        {z with one := ⟨bs,b::z.one.rest⟩, zero := ⟨cs,c::z.zero.rest⟩, scratch := ⟨es,e::z.scratch.rest⟩, exponent := ⟨e::z.exponent.past,[]⟩}⟩,[])
    | [],[],[],[],[] => ({s with mode := .rewindExp},[])
    | _,_,_,_,_ => bad s
  | .rewindExp =>
    match z.exponent.past with
    | [] => ({s with mode := .ready},[])
    | b::bs => ({s with banks := {z with exponent := ⟨bs,b::z.exponent.rest⟩}},[])

private def tailPos (rs : List Bool) (pos : DigitPos) : DigitPos :=
  if rs.isEmpty then pos else if rs.length=1 then nextPos pos else .later

private def writeHeads (z : Banks) (o v e : List Bool) : Banks :=
  {z with one := ⟨o,[]⟩, zero := ⟨v,[]⟩, scratch := ⟨e,[]⟩}

private theorem writeRuler (s : Boot) (rs : List Bool) (pos : DigitPos) (borrow : Bool)
    (mp op zp ep : List Bool) :
    let ds := subtract rs pos borrow
    execute bootTick rs.length
      {s with mode := .copy pos borrow,modulus := ⟨mp,rs⟩,banks := writeHeads s.banks op zp ep} =
    ({s with mode := .copy (tailPos rs pos) ds.2,modulus := ⟨rs.reverse++mp,[]⟩, banks := writeHeads s.banks ((ones rs pos).reverse++op) (List.replicate rs.length false++zp) (ds.1.reverse++ep)},[]) := by
  induction rs generalizing pos borrow mp op zp ep with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons,execute.eq_2]
    change (let e := execute bootTick rs.length ({s with mode := .copy (nextPos pos) (column pos r borrow).2,modulus := ⟨r::mp,rs⟩,banks := writeHeads s.banks (firstSeed pos::op) (false::zp) ((column pos r borrow).1::ep)} : Boot); (e.1,[]++e.2)) = _
    rw [ih]
    cases rs <;> cases pos <;>
      simp [tailPos,nextPos,List.reverse_cons,List.append_assoc,List.replicate_succ'] <;> (intro _; rfl)

private def backHeads (z : Banks) (o v e or vr er el : List Bool) : Banks :=
  {z with one := ⟨o,or⟩, zero := ⟨v,vr⟩, scratch := ⟨e,er⟩, exponent := ⟨el,[]⟩}

private theorem restoreRuler (s : Boot) (rs o v e : List Bool) (mr or vr er el : List Bool)
    (ho : o.length = rs.length) (hv : v.length = rs.length) (he : e.length = rs.length) :
    execute bootTick (rs.length+1)
      {s with mode := .restore,modulus := ⟨rs,mr⟩,banks := backHeads s.banks o v e or vr er el} =
    ({s with mode := .rewindExp,modulus := ⟨[],rs.reverse++mr⟩,banks := backHeads s.banks [] [] [] (o.reverse++or) (v.reverse++vr) (e.reverse++er) (e.reverse++el)},[]) := by
  induction rs generalizing o v e mr or vr er el with
  | nil =>
    obtain rfl : o = [] := List.length_eq_zero_iff.mp ho
    obtain rfl : v = [] := List.length_eq_zero_iff.mp hv
    obtain rfl : e = [] := List.length_eq_zero_iff.mp he
    rfl
  | cons r rs ih =>
    cases o with
    | nil => simp at ho
    | cons b o =>
      cases v with
      | nil => simp at hv
      | cons c v =>
        cases e with
        | nil => simp at he
        | cons d e =>
          rw [List.length_cons,execute.eq_2]
          change (let z := execute bootTick (rs.length+1) ({s with mode := .restore,modulus := ⟨rs,r::mr⟩,banks := backHeads s.banks o v e (b::or) (c::vr) (d::er) (d::el)} : Boot); (z.1,[]++z.2)) = _
          rw [ih _ _ _ _ _ _ _ _ (by simpa using ho) (by simpa using hv) (by simpa using he)]
          simp [List.reverse_cons,List.append_assoc]

private theorem rewindExponent (s : Boot) (ps rs : List Bool) :
    execute bootTick (ps.length+1) {s with mode := .rewindExp,banks := {s.banks with exponent := ⟨ps,rs⟩}} =
      ({s with mode := .ready,banks := {s.banks with exponent := ⟨[],ps.reverse++rs⟩}},[]) := by
  induction ps generalizing rs with
  | nil => rfl
  | cons a ps ih =>
    rw [List.length_cons,execute.eq_2]
    simp only [bootTick,ih,List.nil_append]
    simp [List.reverse_cons,List.append_assoc]

def cost (n : Nat) := 3*n+3

private def readyBanks (rs : List Bool) : Banks :=
  let es := (subtract rs .first false).1
  {PublicNonmonicPowerIngress.blank with one := ⟨[],ones rs .first⟩,zero := ⟨[],List.replicate rs.length false⟩,scratch := ⟨[],es⟩,exponent := ⟨[],es.reverse⟩}

private theorem chain {s u v : Boot} {n m : Nat}
    (hn : execute bootTick n s = (u,[])) (hm : execute bootTick m u = (v,[])) :
    execute bootTick (n+m) s = (v,[]) := by simp [execute_add,hn,hm]

/-- Every arithmetic setup write and both real return sweeps are on
the pre-existing power bank, without an extra copied base. -/
theorem boot_exact (o : Original) (b : WordHead) (rs : List Bool) :
    execute bootTick (cost rs.length)
      ⟨.copy .first false,o,b,⟨[],rs⟩,PublicNonmonicPowerIngress.blank⟩ =
      (⟨.ready,o,b,⟨[],rs⟩,readyBanks rs⟩,[]) := by
  let z := PublicNonmonicPowerIngress.blank
  let s : Boot := ⟨.copy .first false,o,b,⟨[],rs⟩,z⟩
  let ds := subtract rs .first false
  let os := ones rs .first
  let zs := List.replicate rs.length false
  let fw := writeHeads z os.reverse zs ds.1.reverse
  let bw := backHeads z [] [] [] os zs ds.1 ds.1
  have H := writeRuler s rs .first false [] [] [] []
  have H₀ : execute bootTick rs.length s =
    (⟨.copy (tailPos rs .first) ds.2,o,b,⟨rs.reverse,[]⟩,fw⟩,[]) := by
    simpa only [s,z,ds,os,zs,fw,writeHeads,PublicNonmonicPowerIngress.blank,List.append_nil,List.reverse_replicate] using H
  have H₁ : execute bootTick 1 ⟨.copy (tailPos rs .first) ds.2,o,b,⟨rs.reverse,[]⟩,fw⟩ =
    (⟨.restore,o,b,⟨rs.reverse,[]⟩,fw⟩,[]) := rfl
  have H₂ := restoreRuler s rs.reverse os.reverse zs ds.1.reverse [] [] [] [] []
    (by simp [os,ones_width]) (by simp [zs]) (by simp [ds,subtract_width])
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at H₂
  have H₂' : execute bootTick (rs.length+1) ⟨.restore,o,b,⟨rs.reverse,[]⟩,fw⟩ =
    (⟨.rewindExp,o,b,⟨[],rs⟩,bw⟩,[]) := by
    simpa only [s,z,PublicNonmonicPowerIngress.blank,fw,bw,backHeads,writeHeads,zs,List.reverse_replicate] using H₂
  have H₃ := rewindExponent ({s with banks := bw} : Boot) ds.1 []
  simp only [List.append_nil] at H₃
  have H₃' : execute bootTick (rs.length+1) ⟨.rewindExp,o,b,⟨[],rs⟩,bw⟩ =
      (⟨.ready,o,b,⟨[],rs⟩,readyBanks rs⟩,[]) := by
    simpa only [s,z,bw,ds,os,zs,readyBanks,backHeads,subtract_width] using H₃
  rw [show cost rs.length = ((rs.length+1)+(rs.length+1))+(rs.length+1) by unfold cost; omega]
  exact chain (chain (chain H₀ H₁) H₂') H₃'

def issue (s : Boot) : PowerState :=
  .scan ⟨.abc,⟨s.banks.one,s.banks.zero,s.banks.append⟩,s.modulus,s.banks.multiplier,s.banks.left,s.banks.here⟩
    s.base s.banks.exponent

structure Held where
  orig : Original
  scratch : WordHead

def hold (s : Boot) : Held := ⟨s.orig,s.banks.scratch⟩

/-- Proof reuse of the checked nonmonic initializer's exact literal
power admission. The new controller transfers its captured base, rather
than writing a second base as the two-word loader did. -/
theorem issue_reuses (o : Original) (n p b : Nat) (hp : p < 2^n) (h2 : 2 ≤ p) :
    let rs := canonicalBits n p
    let bs := canonicalBits n b
    let e := (subtract rs .first false).1.reverse
    let z : Boot := ⟨.ready,o,⟨[],bs⟩,⟨[],rs⟩,readyBanks rs⟩
    issue z = .scan (cycleFrameAt .abc n 1 0 p [] [] [] [] [] []) ⟨[],bs⟩ ⟨[],e⟩ ∧
      e.length = n ∧ exponentFold e 0 = p-2 := by
  have H := PublicNonmonicPowerIngress.prepared_issue o.kept [] n p b hp h2
  obtain ⟨HI,HL,HE⟩ := H
  refine ⟨?_,HL,HE⟩
  have hL : (canonicalBits n p).length = (canonicalBits n b).length := by simp [canonicalBits_length]
  unfold issue
  simp only [readyBanks,hL]
  exact HI

inductive State where
  | input (s : PublicHigherLeadingCapture.State)
  | booting (s : Boot)
  | powering (rest : Held) (s : PowerState)

def admit : PublicHigherLeadingCapture.State → Option Boot
  | .capturing s =>
    match s.mode with
    | .ready => some ⟨.copy .first false,⟨⟨s.raw,s.degree,s.output⟩,s.packed⟩,s.leading,s.ruler,s.banks⟩
    | _ => none
  | _ => none

def tick : State → State × List Bool
  | .input s =>
    match admit s with
    | some a => (.booting a,[])
    | none =>
      let r := PublicHigherLeadingCapture.tick s
      (.input r.1,r.2)
  | .booting s =>
    match s.mode with
    | .ready => (.powering (hold s) (issue s),[])
    | _ => (.booting (bootTick s).1,[])
  | .powering rest s =>
    let r := powerTick s
    (.powering rest r.1,r.2)

def fromRaw (p : Nat) (src : List Bool) : State :=
  .input (PublicHigherLeadingCapture.fromRaw p src)

private theorem captureIdle (s : PublicHigherLeadingCapture.State) {a : Boot}
    (h : admit s = some a) (n : Nat) :
    execute PublicHigherLeadingCapture.tick n s = (s,[]) := by
  have he : PublicHigherLeadingCapture.tick s = (s,[]) := by
    cases s with
    | prior => cases h
    | capturing g =>
      unfold admit at h
      cases hg : g.mode <;> simp [hg] at h
      simp only [PublicHigherLeadingCapture.tick,PublicHigherLeadingCapture.captureTick,hg]
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,he,ih,List.nil_append]

private theorem enter (s : PublicHigherLeadingCapture.State) (a : Boot) (n : Nat)
    (h : admit (execute PublicHigherLeadingCapture.tick n s).1 = some a) :
    ∃ j ≤ n+1, execute tick j (.input s) =
      (.booting a,(execute PublicHigherLeadingCapture.tick n s).2) := by
  induction n generalizing s with
  | zero =>
    simp only [execute.eq_1] at h
    exact ⟨1,by omega,by simp [execute,tick,h]⟩
  | succ n ih =>
    cases e : admit s with
    | some b =>
      rw [captureIdle s e] at h ⊢
      rw [e] at h
      cases h
      exact ⟨1,by omega,by simp [execute,tick,e]⟩
    | none =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,H⟩ := ih (PublicHigherLeadingCapture.tick s).1 h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,tick,e,H]⟩

/-- Previously supported zero, constant, monic and nonmonic linear
paths never enter this added higher-degree setup. -/
theorem unopened (s : PublicHigherLeadingCapture.State) (n : Nat)
    (h : admit (execute PublicHigherLeadingCapture.tick n s).1 = none) :
    execute tick n (.input s) =
      (let r := execute PublicHigherLeadingCapture.tick n s; (.input r.1,r.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases e : admit s with
    | some a =>
      rw [captureIdle s e] at h
      rw [e] at h
      contradiction
    | none =>
      rw [execute.eq_2] at h
      simp only [execute.eq_2,tick,e,ih _ h]

private theorem bootIdle (s : Boot) (h : s.mode = .ready) (n : Nat) :
    execute bootTick n s = (s,[]) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,bootTick,h,ih,List.nil_append]

private theorem bootSilent (s : Boot) : (bootTick s).2 = [] := by
  cases h : s.mode <;> simp only [bootTick,h,bad] <;> repeat' first | rfl | split

private theorem toPower (s z : Boot) (n : Nat) (h : execute bootTick n s = (z,[])) (hz : z.mode = .ready) :
    ∃ j ≤ n+1, execute tick j (.booting s) = (.powering (hold z) (issue z),[]) := by
  induction n generalizing s with
  | zero =>
    change (s,([] : List Bool)) = (z,[]) at h
    have hs := congrArg Prod.fst h
    change s = z at hs
    subst s
    exact ⟨1,by omega,by simp [execute,tick,hz]⟩
  | succ n ih =>
    by_cases e : s.mode = .ready
    · rw [bootIdle s e] at h
      have hs := congrArg Prod.fst h
      change s = z at hs
      subst s
      exact ⟨1,by omega,by simp [execute,tick,hz]⟩
    · have he : tick (.booting s) = (.booting (bootTick s).1,[]) := by
        cases hh : s.mode <;> simp [tick,hh] at e ⊢
      rw [execute.eq_2] at h
      change (let t := execute bootTick n (bootTick s).1; (t.1,(bootTick s).2++t.2)) = _ at h
      rw [bootSilent] at h
      simp only [List.nil_append,Prod.eta] at h
      obtain ⟨j,hj,E⟩ := ih (bootTick s).1 h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,he,E,List.nil_append]⟩

theorem throughBoot (s old : PublicHigherLeadingCapture.State) (a z : Boot)
    (N K : Nat) (out : List Bool) (hs : ChargedSegment PublicHigherLeadingCapture.tick s old out N)
    (ha : admit old = some a) (hb : execute bootTick K a = (z,[])) (hz : z.mode = .ready) :
    ChargedSegment tick (.input s) (.powering (hold z) (issue z)) out (N+1+(K+1)) := by
  obtain ⟨n,hn,hr⟩ := hs
  have h : admit (execute PublicHigherLeadingCapture.tick n s).1 = some a := by rw [hr]; exact ha
  obtain ⟨j,hj,he⟩ := enter s a n h
  rw [hr] at he
  obtain ⟨k,hk,hz'⟩ := toPower a z K hb hz
  refine ⟨j+k,by omega,?_⟩
  rw [execute_add,he]
  change (let r := execute tick k (.booting a); (r.1,out++r.2)) = _
  rw [hz']
  simp

theorem liftPower (rest : Held) (s : PowerState) (n : Nat) :
    execute tick n (.powering rest s) = (let r := execute powerTick n s; (.powering rest r.1,r.2)) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

section Field

variable {p : Nat} [Fact p.Prime]

def original (pre : List (ZMod p)) (b : ZMod p) : Original :=
  let ws := PublicHigherLeadingCapture.words pre b
  ⟨⟨⟨ws.flatten.reverse,[]⟩,⟨[],List.replicate pre.length true⟩,⟨[],[]⟩⟩,
    ⟨[],framedWords ws⟩⟩

def readyBudget (pre : List (ZMod p)) (b : ZMod p) : Nat :=
  PublicHigherLeadingCapture.budget p (pre.map rawWord) (rawWord b)+1+
    (cost (PublicNonmonicPowerIngress.mountedWidth p)+1)

private theorem pFits (p : Nat) : p < 2^PublicNonmonicPowerIngress.mountedWidth p := by
  unfold PublicNonmonicPowerIngress.mountedWidth
  rw [Nat.pow_succ]
  have h : p ≤ 2^rawWidth p := Nat.le_pow_clog (by decide) p
  have := Nat.two_pow_pos (rawWidth p)
  omega

/-- The actual higher capture, without a second coefficient copy, enters
the existing square-and-multiply controller. Exact raw/packed/degree/
output lanes are retained while the original ruler seats the request. -/
theorem raw_ready (pre : List (ZMod p)) (b : ZMod p) (h : 2 ≤ pre.length) (hb : b ≠ 0) :
    ∃ e, exponentFold e 0 = p-2 ∧ e.length = PublicNonmonicPowerIngress.mountedWidth p ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.powering ⟨original pre b,⟨[],e.reverse⟩⟩
          (.scan (cycleFrameAt .abc (PublicNonmonicPowerIngress.mountedWidth p) 1 0 p [] [] [] [] [] [])
            ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) b.val⟩ ⟨[],e⟩))
        [] (readyBudget pre b) := by
  let n := PublicNonmonicPowerIngress.mountedWidth p
  let o := original pre b
  let rs := canonicalBits n p
  let base : WordHead := ⟨[],canonicalBits n b.val⟩
  let a : Boot := ⟨.copy .first false,o,base,⟨[],rs⟩,PublicNonmonicPowerIngress.blank⟩
  let z : Boot := ⟨.ready,o,base,⟨[],rs⟩,readyBanks rs⟩
  let e := (subtract rs .first false).1.reverse
  have C := PublicHigherLeadingCapture.raw_canonical pre b h hb
  have B := boot_exact o base rs
  rw [show rs.length = n from canonicalBits_length _ _] at B
  obtain ⟨HI,HL,HE⟩ := issue_reuses o n p b.val (pFits p) (Fact.out : p.Prime).two_le
  have T := throughBoot _ _ a z _ _ [] C rfl B rfl
  change ChargedSegment tick _ (.powering (hold z) (issue z)) [] _ at T
  rw [show issue z = .scan (cycleFrameAt .abc n 1 0 p [] [] [] [] [] []) base ⟨[],e⟩ from HI] at T
  exact ⟨e,HE,HL,by simpa only [hold,z,readyBanks,e,List.reverse_reverse,n,fromRaw,readyBudget] using T⟩

private theorem inverseValue (b : ZMod p) (hb : b ≠ 0) (e : List Bool)
    (h : exponentFold e 0 = p-2) :
    let a := ResultReissue.valueFold p b.val e 1
    a < p ∧ a = (b⁻¹).val := by
  have hp := (Fact.out : p.Prime).one_lt
  have H : b.val^0%p = 1 := by rw [pow_zero,Nat.mod_eq_of_lt hp]
  have he : ResultReissue.valueFold p b.val e 1 = b.val^(p-2)%p := by
    conv_lhs => rw [← H]
    rw [ResultReissue.valueFold_pow,h]
  rw [he]
  have hbnd := Nat.mod_lt (b.val^(p-2)) (by omega : 0 < p)
  have hc : ((b.val^(p-2)%p : Nat) : ZMod p) = b⁻¹ := by
    rw [ZMod.natCast_mod,Nat.cast_pow,ZMod.natCast_zmod_val,PublicNonmonicPowerIngress.fermat_inverse b hb]
  exact ⟨hbnd,by simpa only [ZMod.val_natCast_of_lt hbnd] using congrArg ZMod.val hc⟩

/-- The original physical power controller runs on the issued frame,
with no remount. The selected live result is the actual inverse of
the captured leading coefficient, in the same reusable bank layout.
The case p=2, with a genuine nonzero leading one, is included. -/
theorem raw_inverse (pre : List (ZMod p)) (b : ZMod p) (h : 2 ≤ pre.length) (hb : b ≠ 0) :
    ∃ (e : List Bool) (l : Layout) (out : List Bool),
      exponentFold e 0 = p-2 ∧ e.length = PublicNonmonicPowerIngress.mountedWidth p ∧
      ChargedSegment tick (fromRaw p (PublicHigherLeadingCapture.words pre b).flatten)
        (.powering ⟨original pre b,⟨[],e.reverse⟩⟩
          (.done (l.frame (PublicNonmonicPowerIngress.mountedWidth p) p (b⁻¹).val [])
            ⟨[],canonicalBits (PublicNonmonicPowerIngress.mountedWidth p) b.val⟩ ⟨e.reverse,[]⟩))
        out (readyBudget pre b+powerBudget (PublicNonmonicPowerIngress.mountedWidth p) e) := by
  let n := PublicNonmonicPowerIngress.mountedWidth p
  obtain ⟨e,hExp,hL,S⟩ := raw_ready pre b h hb
  have hp := pFits p
  have hp1 := (Fact.out : p.Prime).one_lt
  obtain ⟨rQ,rX,pa,py,po,seen,out,_,k,hk,E⟩ :=
    ResultReissue.mounted_power .abc n 1 0 p b.val [] [] [] [] [] [] [] e
      hp hp1 (by omega) (ZMod.val_lt b)
  have hval := (inverseValue b hb e hExp).2
  rw [hval,List.append_nil] at E
  let l : Layout := ⟨rQ,rX,pa,py,po,seen⟩
  refine ⟨e,l,out,hExp,hL,?_⟩
  have T : ChargedSegment tick
      (.powering ⟨original pre b,⟨[],e.reverse⟩⟩
        (.scan (cycleFrameAt .abc n 1 0 p [] [] [] [] [] []) ⟨[],canonicalBits n b.val⟩ ⟨[],e⟩))
      (.powering ⟨original pre b,⟨[],e.reverse⟩⟩
        (.done (l.frame n p (b⁻¹).val []) ⟨[],canonicalBits n b.val⟩ ⟨e.reverse,[]⟩))
      out (powerBudget n e) := by
    refine ⟨k,hk,?_⟩
    rw [liftPower,E]
    rfl
  simpa only [List.nil_append] using S.join T

end Field

end PrimeFieldTapeLedger.ReducedAddTape.PublicHigherLeadingInverse
