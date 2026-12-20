import PrimeFieldFactorization.RawCoefficientFraming
import FactorizationAlgebra.BinaryCoefficientQuery

namespace PrimeFieldTapeLedger.ReducedAddTape

inductive RawQueryState where
  | left (s : RawFramer) (y query zero : WordHead)
  | right (s : RawFramer) (x : PackedHead) (rawX query zero : WordHead)
  | query (rawX rawY : WordHead) (s : BinaryQueryState)

private def beginRight (s : RawFramer) (y query zero : WordHead) : RawQueryState :=
  .right ⟨.start,y,s.ruler,⟨[],[]⟩⟩ s.output s.input query zero

private def beginRawQuery (s : RawFramer) (x : PackedHead) (rawX query zero : WordHead) : RawQueryState :=
  .query rawX s.input
    (.generate ⟨.scan false,x,query,⟨[],[]⟩,⟨[],[]⟩⟩ s.output ⟨s.ruler,zero,[],[]⟩)

/-- The same modulus head serves as ruler for both input streams and becomes
the mounted modulus in field arithmetic. Packed data pass forward on their
physical heads. The two raw source heads remain mounted and inactive. -/
def rawQueryTick : RawQueryState → RawQueryState × List Bool
  | .left s y q z =>
    match s.phase with
    | .ready => (beginRight s y q z,[])
    | _ =>
      let t := rawFramerTick s
      (.left t.1 y q z,t.2)
  | .right s x rawX q z =>
    match s.phase with
    | .ready => (beginRawQuery s x rawX q z,[])
    | _ =>
      let t := rawFramerTick s
      (.right t.1 x rawX q z,t.2)
  | .query rx ry s =>
    let t := binaryQueryTick s
    (.query rx ry t.1,t.2)

private theorem readyBridge {S : Type} (tick : S → S × List Bool)
    (start finish : RawFramer → S)
    (step : ∀ s, tick (start s) =
      match s.phase with
      | .ready => (finish s,[])
      | _ => let t := rawFramerTick s; (start t.1,t.2))
    (s : RawFramer) (k : Nat) (h : (execute rawFramerTick k s).1.phase = .ready) :
    ∃ j ≤ k+1, execute tick j (start s) =
      (finish (execute rawFramerTick k s).1,(execute rawFramerTick k s).2) := by
  induction k generalizing s with
  | zero =>
    refine ⟨1,by omega,?_⟩
    change s.phase = .ready at h
    rw [execute.eq_2,step,h]
    rfl
  | succ k ih =>
    cases e : s.phase with
    | ready =>
      have idle (i : Nat) : execute rawFramerTick i s = (s,[]) := by
        induction i with
        | zero => rfl
        | succ i ih => simp only [execute.eq_2,rawFramerTick,e,ih,List.nil_append]
      refine ⟨1,by omega,?_⟩
      rw [idle]
      simp only [execute.eq_2,execute.eq_1,step,e,List.nil_append]
    | start | copy | delimiter | rulerBack | outputBack | bad =>
      rw [execute.eq_2] at h
      obtain ⟨j,hj,H⟩ := ih (rawFramerTick s).1 h
      exact ⟨j+1,by omega,by simp only [execute.eq_2,step,e,H]⟩

private theorem liftQuery (rx ry : WordHead) (s : BinaryQueryState) (k : Nat) :
    execute rawQueryTick k (.query rx ry s) =
      let t := execute binaryQueryTick k s
      (.query rx ry t.1,t.2) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [execute.eq_2,rawQueryTick,ih]

private theorem zeroPadValue (bs : List Bool) :
    represented id (bs++[false]) = represented id bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append,represented,ih]

private theorem canonicalValue (m x : Nat) (h : x < 2^m) :
    represented id (canonicalBits m x) = x := by
  unfold canonicalBits
  rw [represented_map]
  exact (encode_read m x 0 0 h (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

private theorem padCanonical (m x : Nat) (h : x < 2^m) :
    canonicalBits m x ++ [false] = canonicalBits (m+1) x := by
  apply sameBits
  · simp [canonicalBits_length]
  · have hh : x < 2^(m+1) := by
      rw [Nat.pow_succ]
      omega
    rw [zeroPadValue,canonicalValue m x h,canonicalValue (m+1) x hh]

private theorem padFrame (m : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x < 2^m) :
    framedWords (xs.map (canonicalBits m)) = packNat (m+1) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have P := padCanonical m x (h x List.mem_cons_self)
    have Q := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change packet (canonicalBits m x++[false]) ++ framedWords (xs.map (canonicalBits m)) =
      packet (canonicalBits (m+1) x) ++ packNat (m+1) xs
    rw [P,Q]

/-- Fixed-width little-endian serialization: coefficients are contiguous,
with neither per-coefficient separators nor word addresses. -/
def rawDenseWords (m : Nat) (xs : List Nat) : List Bool :=
  (xs.map (canonicalBits m)).flatten

def rawBinaryInput (x y ruler query zero : List Bool) : RawQueryState :=
  .left (rawFramerInput x ruler) ⟨[],y⟩ ⟨[],query⟩ ⟨[],zero⟩

private theorem prepareRaw {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (m D : Nat)
    (query : List Bool) (hm : 0 < m) (hp : p ≤ 2^m) :
    let x := rawDenseWords m (ascCoeff f 0 (D+1))
    let y := rawDenseWords m (ascCoeff g 0 (D+1))
    let ruler := (encode (m+1) 0 0 p).map Digit.p
    ∃ t ≤ 2*(framingSteps m (D+1)+1),
      execute rawQueryTick t (rawBinaryInput x y ruler query (canonicalBits (m+1) 0)) =
        (.query ⟨x.reverse,[]⟩ ⟨y.reverse,[]⟩ (binaryCoefficientInput f g (m+1) D query),[]) := by
  let xf := ascCoeff f 0 (D+1)
  let yf := ascCoeff g 0 (D+1)
  let x := rawDenseWords m xf
  let y := rawDenseWords m yf
  let ruler := (encode (m+1) 0 0 p).map Digit.p
  let z : WordHead := ⟨[],canonicalBits (m+1) 0⟩
  let q : WordHead := ⟨[],query⟩
  let yt : WordHead := ⟨[],y⟩
  have rulerLen : ruler.length = m+1 := by simp [ruler,encode_length]
  have xL : (xf.map (canonicalBits m)).length = D+1 := by simp [xf,ascCoeff]
  have yL : (yf.map (canonicalBits m)).length = D+1 := by simp [yf,ascCoeff]
  have Hbits (rs : List Nat) (bs) (h : bs ∈ rs.map (canonicalBits m)) : bs.length = m := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact canonicalBits_length _ _
  have Bx := rawFramingRun m (xf.map (canonicalBits m)) ruler hm rulerLen (Hbits xf)
  have By := rawFramingRun m (yf.map (canonicalBits m)) ruler hm rulerLen (Hbits yf)
  have Hz (h : Polynomial (ZMod p)) (i) (H : i ∈ ascCoeff h 0 (D+1)) : i < 2^m := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp H
    exact (ZMod.val_lt _).trans_le hp
  rw [xL,padFrame m xf (Hz f)] at Bx
  rw [yL,padFrame m yf (Hz g)] at By
  change execute rawFramerTick (framingSteps m (D+1)) (rawFramerInput x ruler) =
    (⟨.ready,⟨x.reverse,[]⟩,⟨[],ruler⟩,⟨[],packNat (m+1) xf⟩⟩,[]) at Bx
  change execute rawFramerTick (framingSteps m (D+1)) (rawFramerInput y ruler) =
    (⟨.ready,⟨y.reverse,[]⟩,⟨[],ruler⟩,⟨[],packNat (m+1) yf⟩⟩,[]) at By
  obtain ⟨i,hi,I⟩ := readyBridge rawQueryTick (fun s => .left s yt q z) (fun s => beginRight s yt q z)
    (fun _ => rfl) (rawFramerInput x ruler) (framingSteps m (D+1)) (by rw [Bx])
  rw [Bx] at I
  let xp : PackedHead := ⟨[],packNat (m+1) xf⟩
  let rx : WordHead := ⟨x.reverse,[]⟩
  obtain ⟨j,hj,J⟩ := readyBridge rawQueryTick (fun s => .right s xp rx q z)
    (fun s => beginRawQuery s xp rx q z) (fun _ => rfl)
    (rawFramerInput y ruler) (framingSteps m (D+1)) (by rw [By])
  rw [By] at J
  have E : execute rawQueryTick i (rawBinaryInput x y ruler query (canonicalBits (m+1) 0)) =
      (.right (rawFramerInput y ruler) xp rx q z,[]) := by exact I
  refine ⟨i+j,by omega,?_⟩
  change execute rawQueryTick _ (rawBinaryInput x y ruler query (canonicalBits (m+1) 0)) = _
  rw [execute_add,E]
  dsimp only
  rw [J]
  rfl

/-- A fixed machine starts with delimiter-free, fixed-width residue records,
one binary query, its modulus word and a mounted zero accumulator. It
creates all packet marks and unary directives, positions the heads, and
returns the actual field coefficient. Public dense input size is retained:
the one extra physical bit per framed word accommodates p=2 as well.
This is the schoolbook coefficient path, not fast multiplication. -/
theorem rawBinaryCoefficientRun {p : Nat} [NeZero p] (f g : Polynomial (ZMod p)) (m D k : Nat)
    (x y query : List Bool) (hm : 0 < m) (hp : p ≤ 2^m) (hk : k ≤ D)
    (hx : x = rawDenseWords m (ascCoeff f 0 (D+1))) (hy : y = rawDenseWords m (ascCoeff g 0 (D+1)))
    (hv : represented id query = k) :
    let n := m+1
    let a : PackedHead := ⟨(packNat n (ascCoeff f 0 (D+1))).reverse,[]⟩
    let b : PackedHead := ⟨[],packNat n (ascCoeff g 0 (D+1))⟩
    let bits := canonicalBits n ((f*g).coeff k).val
    ∃ steps finalCounter seek r fr w,
      steps ≤ 2*(framingSteps m (D+1)+1) +
        (directiveSteps n query.length (D+1) k+1 +
        (forwardEncoderSteps n (D+1) (D+1)+1 +
        ((n+2)*(D-k)+1 + liveTermCap n*(k+1)+(n+5)))) ∧
      execute rawQueryTick steps (rawBinaryInput x y ((encode n 0 0 p).map Digit.p) query
        (canonicalBits n 0)) =
        (.query ⟨x.reverse,[]⟩ ⟨y.reverse,[]⟩
          (.query finalCounter (.compute a b (.run seek (.second (.finished r fr bits.reverse))))),w++bits) ∧
      represented id bits = ((f*g).coeff k).val := by
  subst x
  subst y
  have fits : p < 2^(m+1) := by rw [Nat.pow_succ]; have E := Nat.two_pow_pos m; omega
  obtain ⟨i,hi,I⟩ := prepareRaw f g m D query hm hp
  obtain ⟨j,ct,seek,r,fr,w,hj,J,_,_,V⟩ := binaryCoefficientRun f g (m+1) D k query hk fits hv
  refine ⟨i+j,ct,seek,r,fr,w,by omega,?_,V⟩
  rw [execute_add,I]
  dsimp only
  rw [liftQuery,J]
  rfl

end PrimeFieldTapeLedger.ReducedAddTape
