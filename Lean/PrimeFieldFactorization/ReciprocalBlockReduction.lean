import PrimeFieldFactorization.RadixReductionRun

namespace PrimeFieldTapeLedger.ReducedAddTape

/-- Certificate for the one constant used by all width-`w` blocks.
Division is needed to obtain a certificate, not to consume one. -/
def ReciprocalCertificate (p w mu : Nat) : Prop :=
  mu*p ≤ 2^w ∧ 2^w < (mu+1)*p

theorem floorReciprocalCertificate {p : Nat} (hp : 0 < p) (w : Nat) :
    ReciprocalCertificate p w (2^w / p) :=
  ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hp).1 (Nat.lt_succ_self _)⟩

/-- A certified width-`w` seed exists for every modulus at least two,
including characteristic two. Constructing this precomputed seed by
division is not part of the per-block reduction or its tariff. -/
theorem canonicalReciprocalCertificate {p : Nat} (hp : 1 < p) (w : Nat) :
    let seed := canonicalBits w (2^w/p)
    seed.length = w ∧ ReciprocalCertificate p w (represented id seed) := by
  let q := 2^w/p
  have B : 2^w < 2^w*p := by
    simpa using Nat.mul_lt_mul_of_pos_left hp (Nat.two_pow_pos w)
  have Q : q < 2^w := (Nat.div_lt_iff_lt_mul (by omega)).2 B
  have V : represented id (canonicalBits w q) = q := by
    unfold canonicalBits
    rw [represented_map]
    exact (encode_read w q 0 0 Q (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1
  change (canonicalBits w q).length = w ∧ _
  exact ⟨canonicalBits_length _ _, V ▸ floorReciprocalCertificate (by omega) w⟩

private theorem quotientEstimate {n p B mu : Nat} (hp : 0 < p) (hb : 0 < B)
    (hn : n < B) (lo : mu*p ≤ B) (hi : B < (mu+1)*p) :
    let q := n*mu/B
    q ≤ n/p ∧ n/p ≤ q+1 := by
  let q := n*mu/B
  have hq : q*B ≤ n*mu := Nat.div_mul_le_self _ _
  have hnq : n*mu < (q+1)*B := (Nat.div_lt_iff_lt_mul hb).1 (Nat.lt_succ_self _)
  have L : (q*p)*B ≤ n*B := calc
    (q*p)*B = (q*B)*p := Nat.mul_right_comm q p B
    _ ≤ (n*mu)*p := Nat.mul_le_mul_right p hq
    _ = n*(mu*p) := Nat.mul_assoc _ _ _
    _ ≤ n*B := Nat.mul_le_mul_left n lo
  have H₁ : n*B ≤ n*mu*p+n*p := calc
    n*B ≤ n*((mu+1)*p) := Nat.mul_le_mul_left n (Nat.le_of_lt hi)
    _ = n*mu*p+n*p := by rw [← Nat.mul_assoc,Nat.mul_add,Nat.mul_one,Nat.add_mul]
  have H₂ := Nat.mul_lt_mul_of_pos_right hnq hp
  have H₃ := Nat.mul_lt_mul_of_pos_right hn hp
  have V : (n*B) < ((q+2)*p)*B := by
    have I : ((q+2)*p)*B = ((q+1)*B)*p+B*p := by
      rw [Nat.mul_right_comm,show q+2 = (q+1)+1 by omega,Nat.add_mul,Nat.one_mul,Nat.add_mul]
    rw [I]
    omega
  have Q : n < (q+2)*p := Nat.lt_of_mul_lt_mul_right V
  change q ≤ n/p ∧ n/p ≤ q+1
  exact ⟨(Nat.le_div_iff_mul_le hp).2 (Nat.le_of_mul_le_mul_right L hb),
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hp).2 Q)⟩

/-- A proved reciprocal error bound, stated as the exact quotient-product
and remainder facts needed by the two subtractors. The tentative remainder
is the true residue or that residue plus exactly one modulus. -/
theorem reciprocalRemainder {n p w mu : Nat} (hp : 0 < p) (hn : n < 2^w)
    (hmu : ReciprocalCertificate p w mu) :
    let q := n*mu/2^w
    q*p ≤ n ∧ (n-q*p = n%p ∨ n-q*p = n%p+p) := by
  let q := n*mu/2^w
  obtain ⟨L,U⟩ := quotientEstimate hp (Nat.two_pow_pos w) hn hmu.1 hmu.2
  change q ≤ n/p at L
  change n/p ≤ q+1 at U
  have D : n%p + (n/p)*p = n := by rw [Nat.mul_comm (n/p)]; exact Nat.mod_add_div n p
  change q*p ≤ n ∧ (n-q*p = n%p ∨ n-q*p = n%p+p)
  refine ⟨(Nat.le_div_iff_mul_le hp).1 L,?_⟩
  have Q : n/p = q ∨ n/p = q+1 := by omega
  rcases Q with Q | Q
  · rw [Q] at D
    exact Or.inl (by omega)
  · rw [Q,Nat.add_mul,Nat.one_mul] at D
    exact Or.inr (by omega)

private theorem bitWeightSucc (w z : Nat) : 2^(w+1)*z = 2*(2^w*z) := by
  rw [Nat.pow_succ,Nat.mul_comm (2^w) 2,Nat.mul_assoc]

private theorem bitsSplit (xs : List Bool) (w : Nat) :
    represented id xs = represented id (xs.take w) + 2^w*represented id (xs.drop w) := by
  induction w generalizing xs with
  | zero => simp [represented]
  | succ w ih =>
    cases xs with
    | nil => simp [represented]
    | cons b bs =>
      simp only [List.take_succ_cons,List.drop_succ_cons,represented,bitWeightSucc]
      have I := ih bs
      omega

private theorem takenFits (xs : List Bool) (w : Nat) :
    represented id (xs.take w) < 2^w :=
  Nat.lt_of_lt_of_le (represented_lt id _) (Nat.pow_le_pow_right (by decide) (List.length_take_le w xs))

/-- Right shift of an actual possibly shortened LSB-first product word. -/
theorem reciprocalShiftValue (xs : List Bool) (w : Nat) :
    represented id (xs.drop w) = represented id xs / 2^w := by
  rw [bitsSplit xs w,Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
    Nat.div_eq_of_lt (takenFits xs w),Nat.zero_add]

private theorem lowValue (xs : List Bool) (w : Nat) (h : represented id xs < 2^w) :
    represented id (xs.take w) = represented id xs := by
  have H := bitsSplit xs w
  have T := reciprocalShiftValue xs w
  rw [Nat.div_eq_of_lt h] at T
  rw [T,Nat.mul_zero,Nat.add_zero] at H
  exact H.symm

/-- One local column of both trial subtractions, `x-v` and `(x-v)-p`.
Borrow is propagated independently along each of the two differences. -/
def reciprocalColumn (x v p a b : Bool) : (Bool × Bool) × (Bool × Bool) :=
  let d := xor3 x v a
  ((d,xor3 d p b),(borrowOut x v a,borrowOut d p b))

private theorem reciprocalColumnValue (x v p a b : Bool) :
    let c := reciprocalColumn x v p a b
    (bitN c.1.1 + bitN v + bitN a = bitN x + 2*bitN c.2.1) ∧
    (bitN c.1.2 + bitN p + bitN b = bitN c.1.1 + 2*bitN c.2.2) := by
  cases x <;> cases v <;> cases p <;> cases a <;> cases b <;> decide

/-- Little-endian reference view of the fused local scan. A shortened
input has implicit blank high zero bits. -/
def reciprocalScan : Nat → List Bool → List Bool → List Bool → Bool → Bool →
    List (Bool × Bool) × (Bool × Bool)
  | 0,_,_,_,a,b => ([],(a,b))
  | w+1,x,v,p,a,b =>
    let c := reciprocalColumn (x.headD false) (v.headD false) (p.headD false) a b
    let r := reciprocalScan w x.tail v.tail p.tail c.2.1 c.2.2
    (c.1::r.1,r.2)

theorem reciprocalScanLength (w : Nat) (x v p : List Bool) (a b : Bool) :
    (reciprocalScan w x v p a b).1.length = w := by
  induction w generalizing x v p a b with
  | zero => rfl
  | succ w ih => simp only [reciprocalScan,List.length_cons,ih]

private theorem paddedStep (w : Nat) (xs : List Bool) :
    represented id (paddedWindow (w+1) xs) =
      bitN (xs.headD false) + 2*represented id (paddedWindow w xs.tail) := by
  cases xs <;> rfl

private theorem scanValue (w : Nat) (x v p : List Bool) (a b : Bool) :
    let r := reciprocalScan w x v p a b
    represented Prod.fst r.1 + represented id (paddedWindow w v) + bitN a =
      represented id (paddedWindow w x) + 2^w*bitN r.2.1 ∧
    represented Prod.snd r.1 + represented id (paddedWindow w p) + bitN b =
      represented Prod.fst r.1 + 2^w*bitN r.2.2 := by
  induction w generalizing x v p a b with
  | zero => simp [reciprocalScan,paddedWindow,represented]
  | succ w ih =>
    let c := reciprocalColumn (x.headD false) (v.headD false) (p.headD false) a b
    let r := reciprocalScan w x.tail v.tail p.tail c.2.1 c.2.2
    have C := reciprocalColumnValue (x.headD false) (v.headD false) (p.headD false) a b
    change (_ = _ ∧ _ = _) at C
    have H := ih x.tail v.tail p.tail c.2.1 c.2.2
    change represented Prod.fst r.1 + _ + _ = _ + 2^w*bitN r.2.1 ∧
      represented Prod.snd r.1 + _ + _ = _ + 2^w*bitN r.2.2 at H
    change represented Prod.fst (c.1::r.1) + _ + _ = _ + 2^(w+1)*bitN r.2.1 ∧
      represented Prod.snd (c.1::r.1) + _ + _ =
        represented Prod.fst (c.1::r.1) + 2^(w+1)*bitN r.2.2
    simp only [represented,paddedStep,bitWeightSucc]
    obtain ⟨C₀,C₁⟩ := C
    obtain ⟨H₀,H₁⟩ := H
    change bitN c.1.1 + _ + _ = _ + 2*bitN c.2.1 at C₀
    change bitN c.1.2 + _ + _ = bitN c.1.1 + 2*bitN c.2.2 at C₁
    change represented Prod.snd r.1 + _ + _ = represented Prod.fst r.1 + _ at H₁
    exact ⟨by omega,by omega⟩

def selectReciprocalColumn (b : Bool) (x : Bool × Bool) : Bool :=
  if b then x.1 else x.2

def selectedReciprocalBits (r : List (Bool × Bool) × (Bool × Bool)) : List Bool :=
  r.1.map (selectReciprocalColumn r.2.2)

/-- The scan uses the first final borrow only as an invariant. The second
borrow selects the original tentative difference (underflow) or the
corrected result. There is no correction loop. -/
theorem reciprocalScanCanonical (w m : Nat) (x v pBits : List Bool) (hm : m ≤ w)
    (hp : 0 < represented id pBits) (hpm : represented id pBits ≤ 2^m)
    (hpw : represented id pBits < 2^w)
    (hx : represented id x < 2^w)
    (hv : represented id v ≤ represented id x)
    (hclose : represented id x - represented id v = represented id x % represented id pBits ∨
      represented id x - represented id v = represented id x % represented id pBits + represented id pBits) :
    let r := reciprocalScan w x v pBits false false
    r.2.1 = false ∧
      (selectedReciprocalBits r).take m = canonicalBits m (represented id x % represented id pBits) := by
  let r := reciprocalScan w x v pBits false false
  let n := represented id x
  let p := represented id pBits
  let t := represented id v
  let z := n%p
  let s := represented Prod.fst r.1
  let d := represented Prod.snd r.1
  change t ≤ n at hv
  change n-t = z ∨ n-t = z+p at hclose
  have SL := reciprocalScanLength w x v pBits false false
  change r.1.length = w at SL
  have S : s < 2^w := by simpa [s,SL] using represented_lt Prod.fst r.1
  have D : d < 2^w := by simpa [d,SL] using represented_lt Prod.snd r.1
  have H := scanValue w x v pBits false false
  change s + represented id (paddedWindow w v) + bitN false =
      represented id (paddedWindow w x) + 2^w*bitN r.2.1 ∧
    d + represented id (paddedWindow w pBits) + bitN false = s + 2^w*bitN r.2.2 at H
  rw [paddedWindowValue,paddedWindowValue,paddedWindowValue,
    lowValue v w (Nat.lt_of_le_of_lt hv hx),lowValue x w hx,lowValue pBits w hpw] at H
  change s + t + bitN false = n + 2^w*bitN r.2.1 ∧
    d + p + bitN false = s + 2^w*bitN r.2.2 at H
  have Za : z < p := Nat.mod_lt _ hp
  have Zb : z < 2^m := Nat.lt_of_lt_of_le Za hpm
  obtain ⟨H₀,H₁⟩ := H
  have B : r.2.1 = false := by
    cases E : r.2.1 with
    | false => rfl
    | true =>
      simp [E,bitN] at H₀
      omega
  have A : s = n-t := by
    simp [B,bitN] at H₀
    omega
  have L : (selectedReciprocalBits r).length = w := by
    simp [selectedReciprocalBits,SL]
  have W : represented id (selectedReciprocalBits r) = z := by
    cases E : r.2.2
    · simp [selectedReciprocalBits,selectReciprocalColumn,E,represented_map]
      change d = z
      simp [E,bitN] at H₁
      omega
    · simp [selectedReciprocalBits,selectReciprocalColumn,E,represented_map]
      change s = z
      simp [E,bitN] at H₁
      omega
  change r.2.1 = false ∧ (selectedReciprocalBits r).take m = canonicalBits m z
  refine ⟨B,sameBits ?_ ?_⟩
  · rw [List.length_take,L,canonicalBits_length,Nat.min_eq_left hm]
  · rw [lowValue _ _ (W ▸ Zb),W]
    symm
    unfold canonicalBits
    rw [represented_map]
    exact (encode_read m z 0 0 Zb (Nat.two_pow_pos _) (Nat.two_pow_pos _)).1

/-- Pure bit-word product interface: exact value and no gratuitously long
output. A physical implementation and tariff are independent obligations. -/
structure ExactWordMultiply where
  mul : List Bool → List Bool → List Bool
  value : ∀ a b, represented id (mul a b) = represented id a * represented id b
  width : ∀ a b, (mul a b).length ≤ a.length+b.length

def reciprocalEstimateBits (M : ExactWordMultiply) (w : Nat)
    (block reciprocal : List Bool) : List Bool :=
  (M.mul block reciprocal).drop w

def reciprocalTrialProduct (M : ExactWordMultiply) (w : Nat)
    (block reciprocal divisor : List Bool) : List Bool :=
  M.mul (reciprocalEstimateBits M w block reciprocal) divisor

/-- Same delimiter-free bit word and canonical residue as the mounted
output-window contract. No host call to division or mod occurs here. -/
def reciprocalBlockBits (M : ExactWordMultiply) (m w : Nat)
    (block reciprocal divisor : List Bool) : List Bool :=
  let v := reciprocalTrialProduct M w block reciprocal divisor
  (selectedReciprocalBits (reciprocalScan w block v divisor false false)).take m

/-- Both multiplier calls have bounded widths. One is width `w` by at
most `w`; the other is at most `w` by at most `m+1`. The output value
of the second call fits in `w` even if it has explicit high zero cells. -/
theorem reciprocalWordWidths (M : ExactWordMultiply) {w m : Nat}
    (block reciprocal divisor : List Bool) (hb : block.length = w)
    (hr : reciprocal.length ≤ w) (hd : divisor.length ≤ m+1) :
    (M.mul block reciprocal).length ≤ 2*w ∧
      (reciprocalEstimateBits M w block reciprocal).length ≤ w ∧
      (reciprocalTrialProduct M w block reciprocal divisor).length ≤ w+(m+1) := by
  have A := M.width block reciprocal
  have B : (M.mul block reciprocal).length ≤ 2*w := by omega
  have C : (reciprocalEstimateBits M w block reciprocal).length ≤ w := by
    unfold reciprocalEstimateBits
    rw [List.length_drop]
    omega
  have D := M.width (reciprocalEstimateBits M w block reciprocal) divisor
  exact ⟨B,C,by unfold reciprocalTrialProduct; omega⟩

theorem reciprocalTrialProductValue (M : ExactWordMultiply) (w : Nat) (x mu p : List Bool) :
    represented id (reciprocalTrialProduct M w x mu p) =
      (represented id x * represented id mu / 2^w) * represented id p := by
  simp only [reciprocalTrialProduct,reciprocalEstimateBits,M.value,reciprocalShiftValue]

/-- Consume the actual scratch bits produced by `radixWindowRun`, at
arithmetic semantics: exactly two calls to the given multiplier, a
right shift by dropping low bits, and both differences in one scan. -/
theorem reciprocalBlockExact (M : ExactWordMultiply) {w m p : Nat}
    (block reciprocal divisor : List Bool) (hb : block.length = w)
    (hwm : m+1 ≤ w) (hp : 0 < p) (hpm : p ≤ 2^m)
    (hd : represented id divisor = p)
    (H : ReciprocalCertificate p w (represented id reciprocal)) :
    reciprocalBlockBits M m w block reciprocal divisor =
      canonicalBits m (represented id block % p) := by
  have X : represented id block < 2^w := by simpa [hb] using represented_lt id block
  have PW : p < 2^w := Nat.lt_of_le_of_lt hpm
    (Nat.pow_lt_pow_right (by decide) (show m < w by omega))
  let v := reciprocalTrialProduct M w block reciprocal divisor
  obtain ⟨L,R⟩ := reciprocalRemainder hp X H
  have V : represented id v = (represented id block * represented id reciprocal / 2^w)*p := by
    rw [reciprocalTrialProductValue,hd]
  unfold reciprocalBlockBits
  have Q := reciprocalScanCanonical w m block v divisor (by omega) (by rwa [hd])
    (by rwa [hd]) (by rwa [hd]) X (by simpa only [V] using L) (by simpa only [V,hd] using R)
  simpa only [hd,v] using Q.2

end PrimeFieldTapeLedger.ReducedAddTape
