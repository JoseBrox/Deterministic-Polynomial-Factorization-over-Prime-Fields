import PrimeFieldFactorization.ConductorRemainderTape
import PrimeFieldFactorization.MultiplierResultReissue

namespace PrimeFieldTapeLedger.ReducedAddTape.EulerInit
open ResultReissue (EulerState eulerTick powerBudget)
abbrev ResidueState := ConductorRemainderTape.State

private def subColumn (d : Digit) (b : Bool) : Bool × Bool :=
  (xor3 d.p d.x b,borrowOut d.p d.x b)

private theorem local_sub (d : Digit) (b : Bool) :
    bitN (subColumn d b).1 + bitN d.x + bitN b =
      bitN d.p + 2*bitN (subColumn d b).2 := by
  obtain ⟨x,y,p⟩ := d
  cases x <;> cases y <;> cases p <;> cases b <;> decide

private def subtract : List Digit → Bool → List Bool × Bool
  | [],b => ([],b)
  | d::ds,b =>
    let a := subColumn d b
    let r := subtract ds a.2
    (a.1::r.1,r.2)

private theorem subtract_length (ds : List Digit) (b : Bool) : (subtract ds b).1.length = ds.length := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih => simp [subtract,ih]

private theorem subtract_identity (ds : List Digit) (b : Bool) :
    represented id (subtract ds b).1 + represented Digit.x ds + bitN b =
      represented Digit.p ds + 2^ds.length*bitN (subtract ds b).2 := by
  induction ds generalizing b with
  | nil => simp [subtract,represented]
  | cons d ds ih =>
    have H := ih (subColumn d b).2
    have T := local_sub d b
    simp only [subtract,represented,id_eq,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_assoc,Nat.mul_comm 2 (bitN _),← Nat.mul_assoc,Nat.mul_comm _ 2]
    omega

private theorem subtraction (ds : List Digit)
    (lt : represented Digit.x ds < represented Digit.p ds) :
    (subtract ds false).2 = false ∧
      represented id (subtract ds false).1 = represented Digit.p ds - represented Digit.x ds := by
  have B := represented_lt id (subtract ds false).1
  rw [subtract_length] at B
  have E := subtract_identity ds false
  cases h : (subtract ds false).2
  · simp [h,bitN] at E
    exact ⟨rfl,by omega⟩
  · simp [h,bitN] at E
    omega

private def seed : Bool → Nat → List Bool
  | _,0 => []
  | b,n+1 => b::seed false n

private theorem seed_length (b : Bool) (n : Nat) : (seed b n).length = n := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp [seed,ih]

private theorem seed_zero_word (n : Nat) : List.replicate n false = seed false n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seed,List.replicate_succ,ih]

private theorem seed_value_zero (n : Nat) : represented id (seed false n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [seed,represented,bitN,ih]

private theorem seed_value_one (n : Nat) (hn : 0<n) : represented id (seed true n) = 1 := by
  cases n with
  | zero => omega
  | succ n => simp [seed,represented,bitN,seed_value_zero]

structure Banks where
  negWord : WordHead
  modulus : WordHead
  oneWord : WordHead
  zeroWord : WordHead

inductive Mode where
  | copy (first borrow : Bool) | back | ready | malformed
  deriving DecidableEq

structure Work where
  m : Mode
  left : List Cell
  right : List Cell
  banks : Banks
  ruler : List Cell

/-- Write one cell under the head and advance; an empty right suffix is
blank. In the verified trace all four writes are into blank cells. -/
private def writeR (h : WordHead) (b : Bool) : WordHead := ⟨b::h.past,h.rest.tail⟩

private def banksWrite (h : Banks) (neg p first : Bool) : Banks :=
  ⟨writeR h.negWord neg,writeR h.modulus p,writeR h.oneWord first,writeR h.zeroWord false⟩

private def moveL (h : WordHead) : Option WordHead :=
  match h.past with
  | [] => none
  | a::as => some ⟨as,a::h.rest⟩

private def banksBack (h : Banks) : Option Banks :=
  match moveL h.negWord,moveL h.modulus,moveL h.oneWord,moveL h.zeroWord with
  | some a,some b,some c,some d => some ⟨a,b,c,d⟩
  | _,_,_,_ => none

/-- One rightward borrow sweep over the actual residue/modulus rows
writes four words. The same source ruler governs the leftward remount
of those four heads. At its left marker one tick writes the distinct
fresh multiplier ruler. The source residue cells are read-only. -/
def tick (s : Work) : Work × List Bool :=
  let bad := ({s with m := .malformed},[])
  match s.m with
  | .copy first b =>
    match s.right with
    | .raw d :: ds =>
      let a := subColumn d b
      (⟨.copy false a.2,.raw d::s.left,ds,banksWrite s.banks a.1 d.p first,s.ruler⟩,[])
    | .stop :: _ =>
      if b then bad
      else match s.left with
      | c::cs => (⟨.back,cs,c::s.right,s.banks,s.ruler⟩,[])
      | [] => bad
    | _ => bad
  | .back =>
    match s.right with
    | .raw _ :: _ =>
      match s.left,banksBack s.banks with
      | c::cs,some h => (⟨.back,cs,c::s.right,h,s.ruler⟩,[])
      | _,_ => bad
    | .start :: tail =>
      match s.ruler with
      | [] => (⟨.ready,.start::s.left,tail,s.banks,[.start]⟩,[])
      | _ => bad
    | _ => bad
  | .ready | .malformed => (s,[])

private theorem next {s z : Work} (h : tick s = (z,[])) (n : Nat) :
    execute tick (n+1) s = execute tick n z := by
  simp only [execute.eq_2,h,List.nil_append]

def bankHeads (a b c d ar br cr dr : List Bool) : Banks :=
  ⟨⟨a,ar⟩,⟨b,br⟩,⟨c,cr⟩,⟨d,dr⟩⟩

private theorem scanCopy (ds : List Digit) (first borrow : Bool)
    (l r ruler : List Cell) (v p a z : List Bool) :
    let b := subtract ds borrow
    execute tick ds.length
      ⟨.copy first borrow,l,ds.map .raw++r,bankHeads v p a z [] [] [] [],ruler⟩ =
      (⟨.copy (first && ds.isEmpty) b.2,ds.reverse.map .raw++l,r,
        bankHeads (b.1.reverse++v) ((ds.map Digit.p).reverse++p)
          ((seed first ds.length).reverse++a) (List.replicate ds.length false++z) [] [] [] [],ruler⟩,[]) := by
  induction ds generalizing first borrow l v p a z with
  | nil => cases first <;> rfl
  | cons d ds ih =>
    let b := subColumn d borrow
    have H : tick ⟨.copy first borrow,l,(d::ds).map .raw++r,bankHeads v p a z [] [] [] [],ruler⟩ =
        (⟨.copy false b.2,.raw d::l,ds.map .raw++r,
          bankHeads (b.1::v) (d.p::p) (first::a) (false::z) [] [] [] [],ruler⟩,[]) := rfl
    rw [List.length_cons,next H,ih]
    simp [subtract,seed,b,List.reverse_cons,List.replicate_succ',List.append_assoc]

private def backAt (ds : List Digit) (r : List Cell) (h : Banks) : Work :=
  match ds with
  | [] => ⟨.back,[],.start::r,h,[]⟩
  | d::ds => ⟨.back,ds.map .raw++[.start],.raw d::r,h,[]⟩

private theorem rewindWords (ds : List Digit) (tail : List Cell)
    (v p a z vp pp ap zp vr pr ar zr : List Bool)
    (hv : v.length=ds.length) (hp : p.length=ds.length) (ha : a.length=ds.length) (hz : z.length=ds.length) :
    execute tick (ds.length+1)
      (backAt ds tail (bankHeads (v++vp) (p++pp) (a++ap) (z++zp) vr pr ar zr)) =
      (⟨.ready,[.start],ds.reverse.map .raw++tail,
        bankHeads vp pp ap zp (v.reverse++vr) (p.reverse++pr) (a.reverse++ar) (z.reverse++zr),[.start]⟩,[]) := by
  induction ds generalizing v p a z tail vr pr ar zr with
  | nil =>
    cases v <;> cases p <;> cases a <;> cases z <;> first | rfl | simp_all
  | cons d ds ih =>
    cases v with
    | nil => simp at hv
    | cons vb vs =>
      cases p with
      | nil => simp at hp
      | cons pb ps =>
        cases a with
        | nil => simp at ha
        | cons ab as =>
          cases z with
          | nil => simp at hz
          | cons zb zs =>
            have H : tick (backAt (d::ds) tail
                (bankHeads ((vb::vs)++vp) ((pb::ps)++pp) ((ab::as)++ap) ((zb::zs)++zp) vr pr ar zr)) =
                (backAt ds (.raw d::tail)
                  (bankHeads (vs++vp) (ps++pp) (as++ap) (zs++zp) (vb::vr) (pb::pr) (ab::ar) (zb::zr)),[]) := by
              cases ds <;> rfl
            rw [List.length_cons,next H,
              ih _ _ _ _ _ _ _ _ _ (by simpa using hv) (by simpa using hp)
                (by simpa using ha) (by simpa using hz)]
            simp [List.reverse_cons,List.append_assoc]

def remountCost (n : Nat) := 2*n+2

/-- Source surface with its original delimiter and arbitrary suffix;
all four destination heads start at their own next blank. -/
def start (ds : List Digit) (tail : List Cell) (v p a z : List Bool) : Work :=
  ⟨.copy true false,[.start],ds.map .raw++ .stop::tail,bankHeads v p a z [] [] [] [],[]⟩

private theorem remount_trace (ds : List Digit) (tail : List Cell) (v p a z : List Bool)
    (lt : represented Digit.x ds < represented Digit.p ds) :
    execute tick (remountCost ds.length) (start ds tail v p a z) =
      (⟨.ready,[.start],ds.map .raw++ .stop::tail,
        bankHeads v p a z (subtract ds false).1 (ds.map Digit.p)
          (seed true ds.length) (List.replicate ds.length false),[.start]⟩,[]) := by
  let vr := (subtract ds false).1.reverse
  let pr := (ds.map Digit.p).reverse
  let ar := (seed true ds.length).reverse
  let zr := List.replicate ds.length false
  let mid : Work := ⟨.copy ds.isEmpty false,ds.reverse.map .raw++[.start],.stop::tail,
    bankHeads (vr++v) (pr++p) (ar++a) (zr++z) [] [] [] [],[]⟩
  have H := scanCopy ds true false [.start] (.stop::tail) [] v p a z
  have A : execute tick ds.length (start ds tail v p a z) = (mid,[]) := by
    simpa [start,mid,vr,pr,ar,zr,(subtraction ds lt).1] using H
  have J : tick mid = (backAt ds.reverse (.stop::tail)
    (bankHeads (vr++v) (pr++p) (ar++a) (zr++z) [] [] [] []),[]) := by
    cases t : ds.reverse <;> simp [mid,tick,backAt,t]
  have B := rewindWords ds.reverse (.stop::tail) vr pr ar zr v p a z [] [] [] []
    (by simp [vr,subtract_length]) (by simp [pr]) (by simp [ar,seed_length]) (by simp [zr])
  rw [show remountCost ds.length = ds.length+((ds.length+1)+1) by simp [remountCost]; omega,execute_add,A]
  change execute tick ((ds.length+1)+1) mid = _
  rw [next J]
  simpa [vr,pr,ar,zr,List.reverse_replicate] using B

def issue (q : TapeRoles) (s : Work) (append bit : WordHead) : CycleFrame :=
  ⟨q,issuePhysical q ⟨s.banks.oneWord,s.banks.zeroWord,append⟩,
    s.banks.modulus,bit,s.ruler,[]⟩

private theorem canonical_len (n x : Nat) : (canonicalBits n x).length = n := by
  simp [canonicalBits,encode_length]

private theorem canonical_val (n x : Nat) (hx : x < 2^n) :
    represented id (canonicalBits n x) = x := by
  simpa only [canonicalBits,represented_map,id_eq] using
    (encode_read n x 0 0 hx (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem y_projection (n a x p : Nat) : (encode n a x p).map Digit.y = canonicalBits n x := by
  induction n generalizing a x p with
  | zero => rfl
  | succ n ih =>
    simp only [canonicalBits,encode,List.map_cons,List.cons.injEq,true_and]
    exact ih _ _ _

/-- Arithmetic initialization from an actual mounted residue/modulus
word. The negative residue, one, zero and modulus are fully written
and mounted, the distinct multiplier ruler has been booted, and the
source is physically back at its original cell. -/
theorem mount_from_residue (role : TapeRoles) (ds : List Digit) (n q rho : Nat) (tail : List Cell)
    (bp pm pa py po seen : List Bool)
    (width : ds.length = n) (pval : represented Digit.p ds = q) (val : represented Digit.x ds = rho)
    (qp : 1<q) (qfit : q < 2^n) (rho0 : 0<rho) (rholt : rho<q) :
    ∃ s, execute tick (remountCost n) (start ds tail bp pm pa py) = (s,[]) ∧
      s.m = .ready ∧ s.left = [.start] ∧ s.right = ds.map .raw++ .stop::tail ∧
      s.banks.negWord = ⟨bp,canonicalBits n (q-rho)⟩ ∧
      issue role s ⟨po,[]⟩ ⟨seen,[]⟩ = cycleFrameAt role n 1 0 q pa py po pm seen [] := by
  let r := (subtract ds false).1
  let m := ds.map Digit.p
  let one := seed true n
  let zero := List.replicate n false
  let s : Work := ⟨.ready,[.start],ds.map .raw++ .stop::tail,bankHeads bp pm pa py r m one zero,[.start]⟩
  have lt : represented Digit.x ds < represented Digit.p ds := by rw [val,pval]; exact rholt
  have H := remount_trace ds tail bp pm pa py lt
  rw [width] at H
  have certR : r = canonicalBits n (q-rho) := by
    apply sameBits
    · simp [r,subtract_length,width,canonical_len]
    · have hq : q-rho < 2^n := by omega
      change represented id (subtract ds false).1 = _
      rw [(subtraction ds lt).2,pval,val,canonical_val _ _ hq]
  have certM : m = (encode n 1 0 q).map Digit.p := by
    apply sameBits
    · simp [m,width,encode_length]
    · simp only [m,represented_map,id_eq]
      rw [pval,(encode_read n 1 0 q (by omega) (Nat.two_pow_pos _) qfit).2.2]
  have hn : 0<n := by
    cases n
    · simp at qfit
      omega
    · omega
  have certA : one = (encode n 1 0 q).map Digit.x := by
    apply sameBits
    · simp [one,seed_length,encode_length]
    · simp only [one,represented_map,id_eq]
      rw [seed_value_one n hn,(encode_read n 1 0 q (by omega) (Nat.two_pow_pos _) qfit).1]
  have certZ : zero = (encode n 1 0 q).map Digit.y := by
    apply sameBits
    · simp [zero,encode_length]
    · have K : zero = seed false n := seed_zero_word n
      rw [K,seed_value_zero,represented_map]
      exact ((encode_read n 1 0 q (by omega) (Nat.two_pow_pos _) qfit).2.1).symm
  exact ⟨s,H,rfl,rfl,rfl,by simp [s,bankHeads,certR],
    by simp [s,issue,bankHeads,cycleFrameAt,certM,certA,certZ]⟩

structure Ports where
  role : TapeRoles
  init : Banks
  append : WordHead
  bit : WordHead
  exponent : WordHead

/-- Still inactive once the four blank banks have been issued to the
initializer. The earlier destination heads are not retained twice. -/
structure Inactive where
  role : TapeRoles
  append : WordHead
  bit : WordHead
  exponent : WordHead

def Ports.inactive (u : Ports) : Inactive := ⟨u.role,u.append,u.bit,u.exponent⟩

def residueEntry (s : ResidueState) (u : Ports) : Work :=
  ⟨.copy true false,s.left,s.right,u.init,[]⟩

def readyEntry (s : Work) (u : Inactive) : EulerState :=
  .power (.scan (issue u.role s u.append u.bit) s.banks.negWord u.exponent)

/-- The retained pair of source sides refers to the same read-only
remainder tape, not a duplicate set of live arithmetic heads. -/
inductive Controller where
  | reduction (s : ResidueState) (u : Ports)
  | initialization (s : Work) (u : Inactive)
  | evaluation (e : EulerState) (sourceLeft sourceRight : List Cell)
  | refused (s : ResidueState) (u : Ports)

/-- True arithmetic seam: the actual residue work head becomes the new
initializer's read head. The four destination heads become the actual
power ports without a plate-wide copy or reassignment. -/
def control : Controller → Controller × List Bool
  | .reduction s u =>
    match s.mode with
    | .done .zero => (.refused s u,[])
    | .done _ => (.initialization (residueEntry s u) u.inactive,[])
    | _ => (.reduction (ConductorRemainderTape.tick s).1 u,[])
  | .initialization s u =>
    if s.m = .ready then (.evaluation (readyEntry s u) s.left s.right,[]) else
      let z := tick s
      (.initialization z.1 u,z.2)
  | .evaluation e l r =>
    let z := eulerTick e
    (.evaluation z.1 l r,z.2)
  | s@(.refused _ _) => (s,[])

private def residueStep (s : ResidueState) : ResidueState × List Bool :=
  ((ConductorRemainderTape.tick s).1,[])

private theorem residue_projection (n : Nat) (s : ResidueState) :
    execute residueStep n s = ((execute ConductorRemainderTape.tick n s).1,[]) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [execute,residueStep,ih]

private def residueDone (s : ResidueState) : Bool :=
  match s.mode with | .done _ => true | _ => false

private def residueContinue (s : ResidueState) (u : Ports) : Controller :=
  match s.mode with
  | .done .zero => .refused s u
  | _ => .initialization (residueEntry s u) u.inactive

private theorem untilSwitch {X S : Type} (f : X → X × List Bool)
    (go : S → S × List Bool) (start finish : X → S) (done : X → Bool)
    (idle : ∀ x, done x = true → f x = (x,[]))
    (active : ∀ x, done x = false → go (start x) = (start (f x).1,(f x).2))
    (stop : ∀ x, done x = true → go (start x) = (finish x,[]))
    (n : Nat) (x : X) (h : done (execute f n x).1 = true) :
    ∃ k ≤ n+1, execute go k (start x) = (finish (execute f n x).1,(execute f n x).2) := by
  induction n generalizing x with
  | zero => exact ⟨1,Nat.le_refl _,by simp [execute,stop x h]⟩
  | succ n ih =>
    cases E : done x with
    | true =>
      have F (j : Nat) : execute f j x = (x,[]) := by
        induction j with
        | zero => rfl
        | succ j ih => simp only [execute.eq_2,idle x E,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [F (n+1)]
      simp only [execute.eq_2,stop x E,execute.eq_1,List.nil_append]
    | false =>
      have P : done (execute f n (f x).1).1 = true := by
        rw [execute.eq_2] at h
        exact h
      obtain ⟨k,leK,K⟩ := ih (f x).1 P
      exact ⟨k+1,by omega,by simp only [execute.eq_2,active x E,K]⟩

private theorem finish_reduction {s z : ResidueState} {N : Nat} {xs : List ConductorRemainderTape.Class}
    (u : Ports) (H : execute ConductorRemainderTape.tick N s = (z,xs))
    (ready : residueDone z = true) :
    ChargedSegment control (.reduction s u) (residueContinue z u) [] (N+1) := by
  have E : execute residueStep N s = (z,[]) := by rw [residue_projection,H]
  obtain ⟨k,hk,Z⟩ := untilSwitch residueStep control (.reduction · u) (residueContinue · u) residueDone
    (by intro s h; rcases s with ⟨m,bs,l,r⟩; cases m <;> simp_all [residueDone,residueStep,ConductorRemainderTape.tick])
    (by intro s h; rcases s with ⟨m,bs,l,r⟩; cases m <;> simp_all [residueDone,residueStep,control])
    (by
      intro s h
      rcases s with ⟨m,bs,l,r⟩
      cases m with
      | done c => cases c <;> rfl
      | _ => simp [residueDone] at h)
    N s (by rw [E]; exact ready)
  rw [E] at Z
  exact ⟨k,hk,Z⟩

private theorem finish_init {s z : Work} {N : Nat} (u : Inactive)
    (H : execute tick N s = (z,[])) (ready : z.m = .ready) :
    ChargedSegment control (.initialization s u)
      (.evaluation (readyEntry z u) z.left z.right) [] (N+1) := by
  obtain ⟨k,hk,Z⟩ := untilSwitch tick control (.initialization · u)
    (fun s => .evaluation (readyEntry s u) s.left s.right) (fun s => decide (s.m = .ready))
    (by intro s h; simp [tick, of_decide_eq_true h])
    (by intro s h; simp [control,of_decide_eq_false h])
    (by intro s h; simp [control,of_decide_eq_true h])
    N s (by rw [H]; exact decide_eq_true ready)
  rw [H] at Z
  exact ⟨k,hk,Z⟩

private theorem evaluation_projection (n : Nat) (s : EulerState) (l r : List Cell) :
    execute control n (.evaluation s l r) =
      let z := execute eulerTick n s
      (.evaluation z.1 l r,z.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [control,ih]

def ports (role : TapeRoles) (pa py po pm seen bp ep e : List Bool) : Ports :=
  ⟨role,bankHeads bp pm pa py [] [] [] [],⟨po,[]⟩,⟨seen,[]⟩,⟨ep,e⟩⟩

/-- Common-clock prefix from D's literal remainder computation through
negative-residue, accumulator, zero, modulus and ruler preparation.
The checked endpoint is precisely the old mount required by the Euler
controller. The already mounted exponent head does not move. -/
theorem prepared_euler (role : TapeRoles) (n w q D : Nat) (tail : List Cell)
    (pa py po pm seen bp ep e : List Bool)
    (hq : q < 2^n) (qbig : 2<q) (hD : D < 2^w) (hNZ : D%q ≠ 0) :
    let u := ports role pa py po pm seen bp ep e
    let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
    ∃ rows : List Digit,
      ChargedSegment control (.reduction (ConductorRemainderTape.start n w D q tail) u)
        (.evaluation (.power (.scan (cycleFrameAt role n 1 0 q pa py po pm seen []) base ⟨ep,e⟩))
          [.start] (rows.map .raw++ .stop::tail)) []
        ((ConductorRemainderTape.cost n w+1)+(remountCost n+1)) := by
  have qp : 0<q := by omega
  have hlt : D%q < q := Nat.mod_lt _ qp
  obtain ⟨rows,wl,mv,rv,E⟩ := ConductorRemainderTape.compute n w D q tail hD hq qp
  let cls := ConductorRemainderTape.classify (D%q)
  let r : ResidueState := {ConductorRemainderTape.ready cls [] rows tail with mode := .done cls}
  let u := ports role pa py po pm seen bp ep e
  have nz : cls ≠ .zero := fun h => hNZ ((ConductorRemainderTape.classify_zero _).mp h)
  have A := finish_reduction u E (by rfl)
  have eq : residueContinue r u = .initialization (start rows tail bp pm pa py) u.inactive := by
    have H : r.mode = .done cls := rfl
    cases t : cls with
    | zero => exact (nz t).elim
    | one =>
      rw [t] at H
      simp only [residueContinue,H]
      rfl
    | other =>
      rw [t] at H
      simp only [residueContinue,H]
      rfl
  change ChargedSegment control _ (residueContinue r u) [] _ at A
  rw [eq] at A
  obtain ⟨z,H,Z,L,R,B,I⟩ := mount_from_residue role rows n q (D%q) tail bp pm pa py po seen
    wl mv rv (by omega) hq (by omega) hlt
  have F := finish_init u.inactive H Z
  rw [L,R] at F
  have eq' : readyEntry z u.inactive = .power (.scan (cycleFrameAt role n 1 0 q pa py po pm seen [])
      ⟨bp,canonicalBits n (q-D%q)⟩ ⟨ep,e⟩) := by simp [readyEntry,u,ports,Ports.inactive,B,I]
  rw [eq'] at F
  exact ⟨rows,A.join F⟩

/-- Physically initialized Euler bit. Input includes a mounted unsigned
D tape, the q/zero residue work rows, and the shifted exponent word.
The negative base and all fresh multiplier registers are produced by
this very clock before the existing Euler test runs. -/
theorem initialized_euler (role : TapeRoles) (n w q D : Nat) (tail : List Cell)
    (pa py po pm seen bp ep : List Bool)
    (hq : q < 2^n) (qbig : 2<q) (odd : q%2=1) (hD : D < 2^w) (hNZ : D%q ≠ 0) :
    let e := (canonicalBits n (q/2)).reverse
    let u := ports role pa py po pm seen bp ep e
    let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
    let ok := decide ((q-D%q)^((q-1)/2)%q=1)
    ∃ (rows : List Digit) (r : CycleFrame) (out : List Bool), ChargedSegment control (.reduction (ConductorRemainderTape.start n w D q tail) u)
      (.evaluation (.done ok r base ⟨e.reverse++ep,[]⟩) [.start] (rows.map .raw++ .stop::tail))
      (out++[ok]) (((ConductorRemainderTape.cost n w+1)+(remountCost n+1))+
        (powerBudget n e+(n+2))) := by
  let e := (canonicalBits n (q/2)).reverse
  let base : WordHead := ⟨bp,canonicalBits n (q-D%q)⟩
  let se : EulerState := .power (.scan (cycleFrameAt role n 1 0 q pa py po pm seen []) base ⟨ep,e⟩)
  obtain ⟨rows,A⟩ := prepared_euler role n w q D tail pa py po pm seen bp ep e hq qbig hD hNZ
  obtain ⟨r,out,k,hk,E⟩ := ResultReissue.mounted_euler role n q D pa py po pm seen bp ep hq qbig odd hNZ
  have H := evaluation_projection k se [.start] (rows.map Cell.raw++ .stop::tail)
  change execute eulerTick k se = _ at E
  rw [E] at H
  exact ⟨rows,r,out, A.join ⟨k,hk,H⟩⟩

/-- A zero discriminant residue stops before any of the four destination
words is written, leaving all caller ports exactly at their initial mounts. -/
theorem zero_refused (n w q D : Nat) (tail : List Cell) (u : Ports)
    (hq : q < 2^n) (qp : 0<q) (hD : D<2^w) (h : D%q=0) :
    ∃ s, ChargedSegment control (.reduction (ConductorRemainderTape.start n w D q tail) u)
      (.refused s u) [] (ConductorRemainderTape.cost n w+1) := by
  obtain ⟨ds,_,_,_,E⟩ := ConductorRemainderTape.compute n w D q tail hD hq qp
  rw [h] at E
  let s : ResidueState := {ConductorRemainderTape.ready .zero [] ds tail with mode := .done .zero}
  have T : execute ConductorRemainderTape.tick (ConductorRemainderTape.cost n w)
      (ConductorRemainderTape.start n w D q tail) = (s,[.zero]) := E
  exact ⟨s,finish_reduction u T (by rfl)⟩

/-- Starting with the physically borrowed saved head (not a fresh
remainder packet), copy and rewind the four arithmetic banks. The next
tick hands over the exact power frame and the restored same source. -/
theorem prepare_saved_residue (role : TapeRoles) (n q rho : Nat) (rows : List Digit)
    (tail : List Cell) (pa py po pm seen bp ep : List Bool)
    (wl : rows.length=n) (mv : represented Digit.p rows=q) (rv : represented Digit.x rows=rho)
    (hq : q<2^n) (qbig : 2<q) (r0 : 0<rho) (rl : rho<q) :
    let u := ports role pa py po pm seen bp ep []
    ChargedSegment control
      (.initialization (start rows tail bp pm pa py) u.inactive)
      (.evaluation (.power (.scan (cycleFrameAt role n 1 0 q pa py po pm seen [])
        ⟨bp,canonicalBits n (q-rho)⟩ ⟨ep,[]⟩)) [.start] (rows.map .raw++ .stop::tail)) []
      (remountCost n+1) := by
  let u := ports role pa py po pm seen bp ep []
  obtain ⟨z,H,Z,L,R,B,I⟩ := mount_from_residue role rows n q rho tail bp pm pa py po seen
    wl mv rv (by omega) hq r0 rl
  have F := finish_init u.inactive H Z
  rw [L,R] at F
  have eq : readyEntry z u.inactive = .power (.scan (cycleFrameAt role n 1 0 q pa py po pm seen [])
      ⟨bp,canonicalBits n (q-rho)⟩ ⟨ep,[]⟩) := by simp [readyEntry,u,ports,Ports.inactive,B,I]
  rw [eq] at F
  exact F

end PrimeFieldTapeLedger.ReducedAddTape.EulerInit
