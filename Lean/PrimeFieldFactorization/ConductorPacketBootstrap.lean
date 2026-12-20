import PrimeFieldFactorization.ConductorRepeatedPacketClock

namespace PrimeFieldTapeLedger.ReducedAddTape.ConductorPacketBootstrap
open ConductorFixedScalarTape (affineSlot clearAffine)

inductive BankId where | affineL | affineR | powerL | powerR | residentL | residentR
  deriving DecidableEq
inductive Port where
  | rootL | rootR
  | accumulator (bank : BankId) | companion (bank : BankId) | modulus (bank : BankId)
  deriving DecidableEq

private def BankId.startsOne : BankId → Bool
  | .affineL | .affineR => false
  | _ => true

inductive Token where | column (d : Digit) | close
  deriving DecidableEq
structure Cursor where
  past : List Token
  rest : List Token

private def seedBit (p : Port) (first : Bool) (d : Digit) : Bool :=
  match p with
  | .rootL => d.x
  | .rootR => d.y
  | .modulus _ => d.p
  | .accumulator b => b.startsOne && first
  | .companion _ => false
private def row (d : Digit) : Digit := ⟨false,false,d.p⟩

structure Stroke where
  digit : Digit
  first : Bool
private def strokes (first : Bool) : List Digit → List Stroke
  | [] => []
  | d::ds => ⟨d,first⟩::strokes false ds
private def word (ss : List Stroke) (p : Port) : List Bool :=
  ss.map fun s => seedBit p s.first s.digit
private def rows (ss : List Stroke) : List Cell := ss.map fun s => .raw (row s.digit)
private def modeAfter (b : Bool) (ds : List Digit) : Bool := b && ds.isEmpty

inductive Mode where | scan (first : Bool) | back | ready
structure Work where
  mode : Mode
  cursor : Cursor
  heads : Port → WordHead
  left : List Cell
  right : List Cell

private def put (h : WordHead) (b : Bool) : WordHead := ⟨b::h.past,[]⟩
private def rewind (h : WordHead) : WordHead :=
  match h.past with
  | [] => h
  | b::bs => ⟨bs,b::h.rest⟩

/-- The finite port family has twenty data heads: two permanent root
masters and three heads for each of the six banks. On each real setup
column the controller writes one cell per port and one divisor-row cell.
It uses the actual divisor rows as its rewind guide, so there is no
external width counter, reset, nor synthesized root or modulus word. -/
def bootTick (s : Work) : Work × List Bool :=
  match s.mode with
  | .scan first =>
    match s.cursor.rest with
    | .column d::ds =>
      (⟨.scan false,⟨.column d::s.cursor.past,ds⟩,
        fun p => put (s.heads p) (seedBit p first d),.raw (row d)::s.left,s.right⟩,[])
    | .close::ds => (⟨.back,⟨.close::s.cursor.past,ds⟩,s.heads,s.left,s.right⟩,[])
    | [] => (s,[])
  | .back =>
    match s.left with
    | .raw d::ls => (⟨.back,s.cursor,fun p => rewind (s.heads p),ls,.raw d::s.right⟩,[])
    | .start::_ => ({s with mode := .ready},[])
    | _ => (s,[])
  | .ready => (s,[])

def startSetup (c : Cursor) (history : Port → List Bool) (tail : List Cell) : Work :=
  ⟨.scan true,c,fun p => ⟨history p,[]⟩,[.start],.stop::tail⟩

def columns (n q x y : Nat) : List Token := (encode n x y q).map .column

def loaded (c : Cursor) (history : Port → List Bool) (tail : List Cell) (ds : List Digit) : Work :=
  ⟨.ready,c,fun p => ⟨history p,word (strokes true ds) p⟩,[.start],rows (strokes true ds)++ .stop::tail⟩

private theorem strokes_length (b : Bool) (ds : List Digit) : (strokes b ds).length=ds.length := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih => simp only [strokes,List.length_cons,ih]

private theorem scan (ds : List Digit) (b : Bool) (p r : List Token) (hist : Port → List Bool)
    (l t : List Cell) :
    execute bootTick ds.length ⟨.scan b,⟨p,ds.map .column++r⟩,fun i => ⟨hist i,[]⟩,l,t⟩ =
      (⟨.scan (modeAfter b ds),⟨(ds.map .column).reverse++p,r⟩,
        fun i => ⟨(word (strokes b ds) i).reverse++hist i,[]⟩,(rows (strokes b ds)).reverse++l,t⟩,[]) := by
  induction ds generalizing b p hist l with
  | nil => cases b <;> rfl
  | cons d ds ih =>
    let h : Port → List Bool := fun i => seedBit i b d::hist i
    have E : bootTick ⟨.scan b,⟨p,(d::ds).map .column++r⟩,fun i => ⟨hist i,[]⟩,l,t⟩ =
      (⟨.scan false,⟨.column d::p,ds.map .column++r⟩,fun i => ⟨h i,[]⟩,.raw (row d)::l,t⟩,[]) := rfl
    rw [List.length_cons,execute.eq_2,E]
    change execute bootTick ds.length ⟨.scan false,⟨.column d::p,ds.map .column++r⟩,
      fun i => ⟨h i,[]⟩,.raw (row d)::l,t⟩ = _
    rw [ih false (.column d::p) h (.raw (row d)::l)]
    simp [modeAfter,strokes,word,rows,h,List.reverse_cons,List.append_assoc]

private theorem back (ss : List Stroke) (c : Cursor) (hist w : Port → List Bool) (t : List Cell) :
    execute bootTick (ss.length+1) ⟨.back,c,fun p => ⟨word ss p++hist p,w p⟩,rows ss++[.start],t⟩ =
      (⟨.ready,c,fun p => ⟨hist p,(word ss p).reverse++w p⟩,[.start],(rows ss).reverse++t⟩,[]) := by
  induction ss generalizing w t with
  | nil => rfl
  | cons s ss ih =>
    have E : bootTick ⟨.back,c,fun p => ⟨word (s::ss) p++hist p,w p⟩,rows (s::ss)++[.start],t⟩ =
      (⟨.back,c,fun p => ⟨word ss p++hist p,seedBit p s.first s.digit::w p⟩,
        rows ss++[.start],.raw (row s.digit)::t⟩,[]) := rfl
    rw [execute.eq_2,E]
    change execute bootTick (ss.length+1) ⟨.back,c,fun p => ⟨word ss p++hist p,seedBit p s.first s.digit::w p⟩,
      rows ss++[.start],.raw (row s.digit)::t⟩ = _
    rw [ih (fun p => seedBit p s.first s.digit::w p) (.raw (row s.digit)::t)]
    simp [word,rows,List.reverse_cons,List.append_assoc]

def bootCost (n : Nat) := (n+1)+(n+1)

/-- All two-way setup movement, including delimiter and end check, is
charged on the literal framed column reader. The suffix is untouched. -/
theorem setup_words (ds : List Digit) (p rest : List Token) (history : Port → List Bool) (tail : List Cell) :
    execute bootTick (bootCost ds.length) (startSetup ⟨p,ds.map .column++ .close::rest⟩ history tail) =
      (loaded ⟨.close::((ds.map .column).reverse++p),rest⟩ history tail ds,[]) := by
  let ss := strokes true ds
  let t := Cell.stop::tail
  let c : Cursor := ⟨.close::((ds.map .column).reverse++p),rest⟩
  have P := scan ds true p (.close::rest) history [.start] t
  have B := back ss.reverse c history (fun _ => []) t
  have W (p : Port) : word ss.reverse p=(word ss p).reverse := by simp [word,List.map_reverse]
  have Y : rows ss.reverse=(rows ss).reverse := by simp [rows,List.map_reverse]
  rw [List.length_reverse,strokes_length] at B
  simp only [W,Y,List.reverse_reverse,List.append_nil] at B
  have T : bootTick ⟨.scan (modeAfter true ds),⟨(ds.map .column).reverse++p,.close::rest⟩,
    fun i => ⟨(word ss i).reverse++history i,[]⟩,(rows ss).reverse++[.start],t⟩ =
      (⟨.back,c,fun i => ⟨(word ss i).reverse++history i,[]⟩,(rows ss).reverse++[.start],t⟩,[]) := rfl
  change execute bootTick (bootCost ds.length) ⟨.scan true,⟨p,ds.map .column++ .close::rest⟩,
    fun i => ⟨history i,[]⟩,[.start],t⟩ = _
  rw [show bootCost ds.length=ds.length+((ds.length+1)+1) by simp [bootCost]; omega,execute_add,P]
  change execute bootTick ((ds.length+1)+1) ⟨.scan (modeAfter true ds),
    ⟨(ds.map .column).reverse++p,.close::rest⟩,fun i => ⟨(word ss i).reverse++history i,[]⟩,
    (rows ss).reverse++[.start],t⟩ = _
  rw [execute.eq_2,T]
  exact B

private def target (p : Port) (first : Bool) (q x y : Nat) : Nat :=
  match p with
  | .rootL => x
  | .rootR => y
  | .modulus _ => q
  | .accumulator b => bitN (b.startsOne && first)
  | .companion _ => 0

private theorem target_low (p : Port) (b : Bool) (q x y : Nat) :
    seedBit p b ⟨low x,low y,low q⟩=low (target p b q x y) := by
  cases p with
  | accumulator k => cases k <;> cases b <;> rfl
  | _ => rfl

private theorem target_half (p : Port) (b : Bool) (q x y : Nat) :
    target p false (q/2) (x/2) (y/2)=target p b q x y/2 := by
  cases p with
  | accumulator k => cases k <;> cases b <;> simp [target,BankId.startsOne,bitN]
  | companion _ => simp [target]
  | _ => rfl

private theorem word_canonical (p : Port) (first : Bool) (n q x y : Nat) :
    word (strokes first (encode n x y q)) p=canonicalBits n (target p first q x y) := by
  induction n generalizing first q x y with
  | zero => rfl
  | succ n ih =>
    change seedBit p first ⟨low x,low y,low q⟩ :: word (strokes false (encode n (x/2) (y/2) (q/2))) p =
      low (target p first q x y) :: canonicalBits n (target p first q x y/2)
    rw [target_low,ih,target_half]

private theorem clean_rows (first : Bool) (n q x y : Nat) :
    rows (strokes first (encode n x y q))=(encode n 0 0 q).map .raw := by
  induction n generalizing first q x y with
  | zero => rfl
  | succ n ih =>
    change Cell.raw ⟨false,false,low q⟩ :: rows (strokes false (encode n (x/2) (y/2) (q/2))) =
      Cell.raw ⟨false,false,low q⟩ :: (encode n 0 0 (q/2)).map .raw
    rw [ih]

structure Park where
  roles : TapeRoles
  outPast : List Bool
  multiplierPast : List Bool

/-- These are untouched blank ports and already framed packet inputs.
In particular, the two packet exponent streams are supplied; the
setup routine does not derive or silently duplicate their bits. -/
structure Header where
  park : BankId → Park
  source : ConductorAffineIngress.Meta
  expL : ConductorPowerReclaim.Cursor
  expR : ConductorPowerReclaim.Cursor
  expPastL : List Bool
  expPastR : List Bool
  commands : ConductorRepeatedPacketClock.Commands

private def frame (s : Work) (b : BankId) (k : Park) : CycleFrame :=
  ⟨k.roles,issuePhysical k.roles ⟨s.heads (.accumulator b),s.heads (.companion b),⟨k.outPast,[]⟩⟩,
    s.heads (.modulus b),⟨k.multiplierPast,[]⟩,[.start],[]⟩

/-- This is a stationary ownership handoff: the two zero affine bases
are lent into the initial power snapshots; their former slots become
holes. The six modulus heads and two permanent roots are actual outputs
of the setup sweep, not recomputed words. -/
def arm (s : Work) (h : Header) : ConductorRepeatedPacketClock.Carry :=
  let a := frame s .affineL (h.park .affineL)
  let b := frame s .affineR (h.park .affineR)
  ⟨⟨s.heads .rootL,s.heads .rootR⟩,⟨h.source,⟨.ready .zero,[],s.left,s.right⟩⟩,
    ⟨clearAffine a,clearAffine b⟩,⟨frame s .powerL (h.park .powerL),affineSlot a,⟨h.expPastL,[]⟩⟩,
    ⟨frame s .powerR (h.park .powerR),affineSlot b,⟨h.expPastR,[]⟩⟩,
    ⟨frame s .residentL (h.park .residentL),frame s .residentR (h.park .residentR)⟩,h.expL,h.expR,h.commands⟩

private theorem eqX (n a x q : Nat) : (encode n a x q).map Digit.x=canonicalBits n a := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _
private theorem eqY (n a x q : Nat) : (encode n a x q).map Digit.y=canonicalBits n x := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _
private theorem eqQ (n a x q : Nat) : (encode n a x q).map Digit.p=canonicalBits n q := by
  induction n generalizing a x q with
  | zero => rfl
  | succ n ih => simp only [encode,canonicalBits,List.map_cons,List.cons.injEq,true_and]; exact ih _ _ _

private theorem frame_exact (c : Cursor) (history : Port → List Bool) (tail : List Cell) (n q x y : Nat)
    (b : BankId) (k : Park) :
    frame (loaded c history tail (encode n x y q)) b k =
      cycleFrameAt k.roles n (bitN b.startsOne) 0 q (history (.accumulator b))
        (history (.companion b)) k.outPast (history (.modulus b)) k.multiplierPast [] := by
  simp only [frame,loaded,word_canonical,target,Bool.and_true,cycleFrameAt,eqX,eqY,eqQ]

/-- The neutral workspace is a valid entry of the *same* repeated
clock: residents are one, initial affine slots own actual zeros, and
both exponent cursors have reached only their supplied blank heads. -/
theorem cold_stable (c : Cursor) (history : Port → List Bool) (tail : List Cell)
    (n q x y : Nat) (h : Header) (qbig : 1<q) :
    ConductorRepeatedPacketClock.Stable (arm (loaded c history tail (encode n x y q)) h) n q x y (1,1) tail
      (history (.modulus .residentL)) (history (.modulus .residentR)) := by
  let w := loaded c history tail (encode n x y q)
  let C := arm w h
  have Z : 0<q := by omega
  have R : C.source.core=ConductorUniformSignedIngress.zeroCore n q tail := by
    simp only [C,arm,w,loaded,clean_rows,ConductorUniformSignedIngress.zeroCore,ConductorRemainderTape.ready]
  have W₀ : C.masters.left.rest=canonicalBits n x := by
    exact word_canonical .rootL true n q x y
  have W₁ : C.masters.right.rest=canonicalBits n y := by
    exact word_canonical .rootR true n q x y
  have HF (b : BankId) : ConductorFixedScalarTape.HaltedAffine (frame w b (h.park b)) n q := by
    refine ⟨(h.park b).roles,bitN b.startsOne,0,history (.accumulator b),history (.companion b),(h.park b).outPast,
      history (.modulus b),(h.park b).multiplierPast,?_,Z,frame_exact c history tail n q x y b (h.park b)⟩
    cases b <;> first | exact Z | exact qbig
  have A₀ : ConductorFixedScalarTape.AffineHeld C.affine.left C.left.base n q :=
    ⟨frame w .affineL (h.park .affineL),HF .affineL,rfl,rfl⟩
  have A₁ : ConductorFixedScalarTape.AffineHeld C.affine.right C.right.base n q :=
    ⟨frame w .affineR (h.park .affineR),HF .affineR,rfl,rfl⟩
  have P₀ : ConductorFixedScalarTape.ReadyPower C.left n q := by
    obtain ⟨r,a,b,pa,pb,po,pm,seen,H,J,E⟩ := HF .powerL
    exact ⟨r,a,b,pa,pb,po,pm,seen,H,J,E,rfl⟩
  have P₁ : ConductorFixedScalarTape.ReadyPower C.right n q := by
    obtain ⟨r,a,b,pa,pb,po,pm,seen,H,J,E⟩ := HF .powerR
    exact ⟨r,a,b,pa,pb,po,pm,seen,H,J,E,rfl⟩
  let l : ConductorLiveAccumulation.Layout := ⟨(h.park .residentL).roles,0,history (.accumulator .residentL),
    history (.companion .residentL),(h.park .residentL).outPast,(h.park .residentL).multiplierPast⟩
  let r : ConductorLiveAccumulation.Layout := ⟨(h.park .residentR).roles,0,history (.accumulator .residentR),
    history (.companion .residentR),(h.park .residentR).outPast,(h.park .residentR).multiplierPast⟩
  have B₀ : C.banks.left=l.frame n q 1 (history (.modulus .residentL)) :=
    frame_exact c history tail n q x y .residentL (h.park .residentL)
  have B₁ : C.banks.right=r.frame n q 1 (history (.modulus .residentR)) :=
    frame_exact c history tail n q x y .residentR (h.park .residentR)
  exact ⟨R,W₀,W₁,A₀,A₁,P₀,P₁,⟨l,Z,B₀⟩,⟨r,Z,B₁⟩⟩

def Header.framed (h : Header) (t : ConductorRepeatedPacketClock.Tails) : Prop :=
  h.source.cursor.rest=t.raw ∧ h.expL.rest=t.left ∧ h.expR.rest=t.right ∧ h.commands.rest=t.commands

inductive State where
  | loading (s : Work) (h : Header)
  | running (s : ConductorRepeatedPacketClock.State) (unreadSetup : Cursor)

def tick : State → State × List Bool
  | .loading s h =>
    match s.mode with
    | .ready => (.running (.ready (arm s h)) s.cursor,[])
    | _ => (.loading (bootTick s).1 h,[])
  | .running s c =>
    let t := ConductorRepeatedPacketClock.tick s
    (.running t.1 c,t.2)

private def loadedFlag (w : Work) : Bool := match w.mode with | .ready => true | _ => false
private theorem relay_setup (a z : Work) (h : Header) (n : Nat)
    (E : (execute bootTick n a).1=z) (Z : loadedFlag z=true) :
    ChargedSegment tick (.loading a h) (.running (.ready (arm z h)) z.cursor) [] (n+1) := by
  have idle (w : Work) (H : loadedFlag w=true) : bootTick w=(w,[]) := by
    cases w with | mk m c lanes l r => cases m <;> first | rfl | cases H
  have go (w : Work) (H : loadedFlag w=false) : tick (.loading w h)=(.loading (bootTick w).1 h,[]) := by
    cases w with | mk m c lanes l r => cases m <;> first | rfl | cases H
  have stop (w : Work) (H : loadedFlag w=true) : tick (.loading w h)=(.running (.ready (arm w h)) w.cursor,[]) := by
    cases w with | mk m c lanes l r => cases m <;> first | rfl | cases H
  induction n generalizing a with
  | zero =>
    change a=z at E
    subst a
    exact ⟨1,Nat.le_refl _,by simp [execute,stop z Z]⟩
  | succ n ih =>
    cases K : loadedFlag a with
    | true =>
      have F (j : Nat) : execute bootTick j a=(a,[]) := by
        induction j with
        | zero => rfl
        | succ j ih' => simp only [execute.eq_2,idle a K,ih',List.nil_append]
      rw [F] at E
      change a=z at E
      subst a
      exact ⟨1,by omega,by simp [execute,stop z Z]⟩
    | false =>
      rw [execute.eq_2] at E
      have I : (execute bootTick n (bootTick a).1).1=z := E
      obtain ⟨k,hk,F⟩ := ih (bootTick a).1 I
      exact ⟨k+1,by omega,by simp only [execute.eq_2,go a K,F,List.nil_append]⟩

private theorem running_exec (s : ConductorRepeatedPacketClock.State) (c : Cursor) (n : Nat) :
    execute tick n (.running s c) =
      let t := execute ConductorRepeatedPacketClock.tick n s
      (.running t.1 c,t.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [execute.eq_2,tick,ih]

private theorem lift_running {a z : ConductorRepeatedPacketClock.State} {C : Nat} (c : Cursor)
    (E : ChargedSegment ConductorRepeatedPacketClock.tick a z [] C) :
    ChargedSegment tick (.running a c) (.running z c) [] C := by
  obtain ⟨j,hj,H⟩ := E
  exact ⟨j,hj,by rw [running_exec,H]⟩

/-- All genuine cold loading on one clock, then the actual first and
all later packets on the same banks. The named input contract is a
framed split-site root pair/modulus and framed packet/exponent tapes.
The setup suffix and packet/exponent suffixes remain untouched. -/
theorem run_from_setup (p rest : List Token) (history : Port → List Bool) (tail : List Cell)
    (n q x y : Nat) (h : Header) (ps : List ConductorRepeatedPacketClock.Packet)
    (endings : ConductorRepeatedPacketClock.Tails) (F : h.framed (endings.stream ps))
    (hq : q<2^n) (qbig : 1<q) (hx : x<q) (hy : y<q) :
    let c : Cursor := ⟨.close::((columns n q x y).reverse++p),rest⟩
    let w := loaded c history tail (encode n x y q)
    ∃ d : ConductorRepeatedPacketClock.Carry,
      ConductorRepeatedPacketClock.Stable d n q x y (ConductorRepeatedPacketClock.fold q x y ps (1,1)) tail
        (history (.modulus .residentL)) (history (.modulus .residentR)) ∧
      ConductorRepeatedPacketClock.Framed d endings ∧ d.masters=(arm w h).masters ∧
      ChargedSegment tick (.loading (startSetup ⟨p,columns n q x y++ .close::rest⟩ history tail) h)
        (.running (.ready d) c) [] ((bootCost n+1)+ConductorRepeatedPacketClock.streamCost n ps) := by
  let c : Cursor := ⟨.close::((columns n q x y).reverse++p),rest⟩
  let w := loaded c history tail (encode n x y q)
  let raw := startSetup ⟨p,columns n q x y++ .close::rest⟩ history tail
  have E := setup_words (encode n x y q) p rest history tail
  rw [encode_length] at E
  have H : execute bootTick (bootCost n) raw=(w,[]) := E
  have T := relay_setup raw w h (bootCost n) (congrArg Prod.fst H) rfl
  obtain ⟨d,D,G,M,U⟩ := ConductorRepeatedPacketClock.run_stream (arm w h) ps endings n q x y (1,1) tail
    (history (.modulus .residentL)) (history (.modulus .residentR))
    (cold_stable c history tail n q x y h qbig) F hq qbig hx hy qbig qbig
  exact ⟨d,D,G,M,T.join (lift_running c U)⟩

end PrimeFieldTapeLedger.ReducedAddTape.ConductorPacketBootstrap
