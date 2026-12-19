import PrimeFieldFactorization.ReducedAddTape
namespace PrimeFieldTapeLedger.ReducedAddTape

/-- One-bit gating on the work-column write, not a mapped operand tape. -/
def gateDigit (b : Bool) (d : Digit) : Digit := {d with y := b && d.y}

def gatedTick (b : Bool) (s : Mounted) : Mounted × List Bool :=
  match s.phase,s.x.rest,s.y.rest,s.p.rest,s.work.here with
  | .copy,x::xs,y::ys,p::ps,[] =>
      (⟨.copy,s.x.advance x xs,s.y.advance y ys,s.p.advance p ps,
        {s.work with left := .raw (gateDigit b ⟨x,y,p⟩) :: s.work.left}⟩,[])
  | _,_,_,_,_ => mountedTick s

theorem gateDigits_encode (b : Bool) (n x y p : Nat) :
    (encode n x y p).map (gateDigit b) = encode n x (bitN b*y) p := by
  induction n generalizing x y p with
  | zero => rfl
  | succ n ih =>
    cases b <;> simp [encode,gateDigit,low,bitN,ih]

theorem gatedCopyRun (b : Bool) (ds : List Digit)
    (xp yp pp : List Bool) (l : List Cell) (out : List Bool) :
    execute (gatedTick b) ds.length (copyFrom ds xp yp pp l out) =
      (copyFrom [] ((ds.map Digit.x).reverse ++ xp) ((ds.map Digit.y).reverse ++ yp)
        ((ds.map Digit.p).reverse ++ pp)
        (ds.reverse.map (Cell.raw ∘ gateDigit b) ++ l) out,[]) := by
  induction ds generalizing xp yp pp l with
  | nil => rfl
  | cons d ds ih =>
    have H : gatedTick b (copyFrom (d::ds) xp yp pp l out) =
        (copyFrom ds (d.x::xp) (d.y::yp) (d.p::pp) (.raw (gateDigit b d)::l) out,[]) := by
      cases d
      rfl
    simp only [List.length_cons,execute,H,List.nil_append,ih]
    simp [List.reverse_cons,List.map_append,List.append_assoc]

theorem gatedBackRun (b : Bool) (ds : List Digit) (tail : List Cell)
    (x y p : WordHead) (out : List Bool) :
    execute (gatedTick b) (ds.length+1) (loadingBack ds tail x y p out) =
      (⟨.add,x,y,p,⟨.scan false false,[.start],ds.reverse.map .raw ++ tail,out⟩⟩,[]) := by
  induction ds generalizing tail with
  | nil => rfl
  | cons d ds ih =>
    have H : gatedTick b (loadingBack (d::ds) tail x y p out) =
        (loadingBack ds (.raw d::tail) x y p out,[]) := by
      cases ds with
      | nil => rfl
      | cons _ _ => rfl
    rw [List.length_cons, show ds.length+1+1 = (ds.length+1)+1 from rfl, execute.eq_2,H]
    simp only [List.nil_append]
    rw [ih]
    simp [List.reverse_cons,List.map_append,List.append_assoc]

theorem gatedLoadRun (b : Bool) (ds : List Digit) (out : List Bool) :
    execute (gatedTick b) (2*ds.length+2) (copyFrom ds [] [] [] [.start] out) =
      (⟨.add,⟨(ds.map Digit.x).reverse,[]⟩,⟨(ds.map Digit.y).reverse,[]⟩,
        ⟨(ds.map Digit.p).reverse,[]⟩,initial (ds.map (gateDigit b)) [] out⟩,[]) := by
  let x : WordHead := ⟨(ds.map Digit.x).reverse,[]⟩
  let y : WordHead := ⟨(ds.map Digit.y).reverse,[]⟩
  let p : WordHead := ⟨(ds.map Digit.p).reverse,[]⟩
  have H := gatedCopyRun b ds [] [] [] [.start] out
  have next : gatedTick b ⟨.copy,x,y,p,⟨.scan false false,
      ds.reverse.map (Cell.raw ∘ gateDigit b) ++ [.start],[],out⟩⟩ =
      (loadingBack (ds.reverse.map (gateDigit b)) [.stop] x y p out,[]) := by
    rw [← List.map_map]
    cases ds.reverse.map (gateDigit b) <;> rfl
  rw [show 2*ds.length+2 = ds.length+((ds.length+1)+1) from by omega,execute_add,H]
  simp only [List.append_nil,List.nil_append]
  change execute (gatedTick b) ((ds.length+1)+1)
    ⟨.copy,x,y,p,⟨.scan false false,ds.reverse.map (Cell.raw ∘ gateDigit b) ++ [.start],[],out⟩⟩ = _
  rw [execute.eq_2,next]
  simp only [List.nil_append]
  have B := gatedBackRun b (ds.reverse.map (gateDigit b)) [.stop] x y p out
  simp only [List.length_map,List.length_reverse,← List.map_reverse,List.reverse_reverse] at B
  exact B

theorem gatedAddRun (b : Bool) (n : Nat) (x y p : WordHead) (work : Heads) :
    execute (gatedTick b) n ⟨.add,x,y,p,work⟩ =
      let r := execute tick n work
      (⟨.add,x,y,p,r.1⟩,r.2) := by
  induction n generalizing work with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [gatedTick,mountedTick,ih]

/-- The selected multiplier bit is carried in finite control. The multiplier's
physical head advances on the actual latch tick and stays put thereafter. -/
structure BitBlock where
  latched : Option Bool
  reader : WordHead
  adder : Mounted

def bitTick (s : BitBlock) : BitBlock × List Bool :=
  match s.latched with
  | none =>
    match s.reader.rest with
    | [] => (s,[])
    | b::tail => ({s with latched := some b,reader := s.reader.advance b tail},[])
  | some b =>
    let r := gatedTick b s.adder
    ({s with adder := r.1},r.2)

theorem latchedRun (b : Bool) (n : Nat) (w : WordHead) (s : Mounted) :
    execute bitTick n ⟨some b,w,s⟩ =
      let r := execute (gatedTick b) n s
      (⟨some b,w,r.1⟩,r.2) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute.eq_2,execute.eq_2]
    simp only [bitTick,ih]

def bitInput (n a x p : Nat) (pre seen : List Bool) (remaining : List Bool) : BitBlock :=
  ⟨none,⟨seen,remaining⟩,mountedInitial n a x p pre⟩

theorem paid_multiplierBit (n a x p : Nat) (pre seen : List Bool) (b : Bool)
    (tail : List Bool) (hp : p < 2^n) (ha : a < p) (hx : x < p) :
    let start := bitInput n a x p pre seen (b::tail)
    let r := execute bitTick (5*n+6) start
    ChargedSegment bitTick start r.1 r.2 (5*n+6) ∧ r.1.latched = some b ∧
      r.1.reader.past = b::seen ∧ r.1.reader.rest = tail ∧
      r.1.adder.work.mode = .halt ∧ r.1.adder.work.outPast = r.2.reverse ++ pre ∧
      r.1.adder.x.past.reverse = (encode n a x p).map Digit.x ∧
      r.1.adder.y.past.reverse = (encode n a x p).map Digit.y ∧
      r.1.adder.p.past.reverse = (encode n a x p).map Digit.p ∧
      r.2.length = n ∧ represented id r.2 = (a+bitN b*x)%p := by
  let ds := encode n a x p
  let xg := bitN b*x
  have h : xg < p := by
    cases b with
    | false => simpa [xg,bitN] using (show 0 < p by omega)
    | true => simpa [xg,bitN] using hx
  obtain ⟨w,bs,hw,_,halt,_,out,len,val⟩ := paid_add n a xg p hp ha h [] pre
  have H := gatedLoadRun b ds pre
  have dn : ds.length = n := encode_length _ _ _ _
  rw [dn,gateDigits_encode] at H
  have E : execute (gatedTick b) (5*n+5) (mountedInitial n a x p pre) =
      (⟨.add,⟨(ds.map Digit.x).reverse,[]⟩,⟨(ds.map Digit.y).reverse,[]⟩,
        ⟨(ds.map Digit.p).reverse,[]⟩,w⟩,bs) := by
    rw [show 5*n+5 = (2*n+2)+(3*n+3) from by omega,execute_add,mountedInitial,H]
    simp only [List.nil_append,gatedAddRun]
    have Hw : execute tick (3*n+3) (initial (encode n a (bitN b*x) p) [] pre) = (w,bs) := hw
    rw [Hw]
  have R : execute bitTick (5*n+6) (bitInput n a x p pre seen (b::tail)) =
      (⟨some b,⟨b::seen,tail⟩,⟨.add,⟨(ds.map Digit.x).reverse,[]⟩,
        ⟨(ds.map Digit.y).reverse,[]⟩,⟨(ds.map Digit.p).reverse,[]⟩,w⟩⟩,bs) := by
    rw [show 5*n+6 = (5*n+5)+1 from by omega,execute.eq_2]
    change (let r := execute bitTick (5*n+5) ⟨some b,⟨b::seen,tail⟩,
      mountedInitial n a x p pre⟩; (r.1,r.2)) = _
    rw [latchedRun,E]
  simp only [R,List.reverse_reverse]
  exact ⟨⟨5*n+6,Nat.le_refl _,R⟩,by trivial,by trivial,by trivial,halt,out,rfl,rfl,rfl,len,val⟩

example :
    let r := execute bitTick 16 (bitInput 2 1 1 2 [true] [false] [true,false])
    r.2 = [false,false] ∧ r.1.reader.past = [true,false] ∧ r.1.reader.rest = [false] ∧
      r.1.adder.work.outPast = [false,false,true] := by decide

example :
    let r := execute bitTick 21 (bitInput 3 6 6 7 [true,false] [true] [false,true])
    r.2 = [false,true,true] ∧ r.1.adder.y.past = [true,true,false] ∧
      r.1.reader.past = [false,true] ∧ r.1.reader.rest = [true] := by decide

example :
    let r := execute bitTick 21 (bitInput 3 6 6 7 [false] [] [true])
    r.2 = [true,false,true] ∧ r.1.reader.rest = [] ∧ r.1.adder.y.past = [true,true,false] := by decide

end PrimeFieldTapeLedger.ReducedAddTape
