module

public import FactorizationAlgebra.RetainedDensePivotCancel
public import RetainedStreamingPivotBankF7
meta import FactorizationAlgebra.RetainedDensePivotCancel
meta import RetainedStreamingPivotBankF7
meta import Mathlib.Algebra.Field.ZMod

/-! Literal first two cancellations on the same carried bank of the nine
authentic alternate F7 products. The check is short and does not run later
products to a claimed terminal dense bank. -/

@[expose] public section

open scoped Polynomial
open Polynomial
namespace PrimeFieldFactorization.RiemannRoch.DensePivotCancelF7
open FirstMarkPositiveF7 DensePivotCancel
open StreamingPivotBankF7 (packet weights prepared prepared_key_bound)

local instance densePivotF7prime : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "J" => Fin (2+1)
local notation "S" => DensePivotCancel.State k (2+1) 20

abbrev Word := Vector (Vector k 20) (2+1)

def pack (a : Rows k (2+1) 20) : Word :=
  Vector.ofFn fun i : J => Vector.ofFn (a i)

def unpack (v : Word) : Rows k (2+1) 20 := fun i d => v[i][d]

def mount (a : Rows k (2+1) 18) : Rows k (2+1) 20 :=
  fun i d => denseCertificateRead (a i) d.val

def inputs : List (Rows k (2+1) 20) :=
  (List.ofFn fun i : J => List.ofFn fun j : J => mount (packet i j)).flatten

def inputData : List Word := inputs.map pack

theorem unpack_pack (a : Rows k (2+1) 20) : unpack (pack a) = a := by
  funext i d
  simp [unpack,pack]

theorem inputData_exact : inputData.map unpack = inputs := by
  simp [inputData,unpack_pack,Function.comp_def]

def materialize (s : S) : S :=
  let c := pack (s.cols none)
  let bank := Vector.ofFn fun i : J => pack (s.cols (some i))
  ⟨s.loaded,fun | none => unpack c | some i => unpack bank[i]⟩

theorem materialize_exact (s : S) : materialize s = s := by
  cases s with
  | mk loaded cols =>
    have H : (materialize (⟨loaded,cols⟩ : S)).cols = cols := by
      funext i
      cases i <;> simp [materialize,unpack_pack]
    exact congrArg (DensePivotCancel.State.mk loaded) H

def move (s : S) : Option S :=
  (next weights (inputData.map unpack) s).map materialize

theorem move_exact (s : S) : move s = next weights inputs s := by
  rw [move,inputData_exact,show materialize = id from funext materialize_exact]
  simp

theorem mount_exact (a : Rows k (2+1) 18) : reveal (mount a) = reveal a := by
  funext l
  ext d
  simp only [reveal,denseCertificatePolynomial_coeff]
  by_cases hd : d < 20
  · simp [denseCertificateRead,hd,mount]
  · have hd' : ¬ d < 18 := by omega
    simp [denseCertificateRead,hd,hd']

theorem inputs_exact : inputs.map reveal = prepared := by
  have H (a : Rows k (2+1) 18) : reveal (mount a) = StreamingPivotBankF7.column a :=
    mount_exact a
  simp [inputs,prepared,H]

theorem mounted_initial :
    StreamingPivotBank.WellFormed weights (3*20) (inputs.map reveal) (readState (start : S)) ∧
      ∀ a ∈ inputs, shiftedColumnKey weights (reveal a) ≤ 3*20 := by
  constructor
  · rw [read_start]
    exact StreamingPivotBank.start_wellFormed _ _ _
  · intro a ha
    apply prepared_key_bound
    rw [← inputs_exact]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩

def row3 (a : Rows k (2+1) 20) (i : J) : List ℕ :=
  [(a i 0).val,(a i 1).val,(a i 2).val]

def observe (s : S) (i : J) : List ℕ :=
  let c := s.cols none
  let b := s.cols (some i)
  [s.loaded,(pivot weights c).map Fin.val |>.getD 3,
    gap c b i,(ratio c b i).val,(leading (b i)).val, if fits c b i then 1 else 0] ++
    row3 c i ++ row3 b i

def carryMoves : Option (List (List ℕ)) := do
  let s0 : S := start
  let s1 ← move s0
  let s2 ← move s1
  let s3 ← move s2
  let s4 ← move s3
  let s5 ← move s4
  let s6 ← move s5
  pure [observe s3 2, observe s4 2, observe s5 2, row3 (s6.cols (some 1)) 2,
    row3 (s6.cols (some 2)) 2, [s6.loaded, (pivot weights (s6.cols none)).map Fin.val |>.getD 3]]

def expected : List (List ℕ) :=
  [[2,2,1,4,6,1,1,1,3,6,6,0],
   [2,2,0,2,6,1,1,5,0,6,6,0],
   [2,1,0,4,6,1,3,0,0,6,6,0],
   [3,0,0], [6,6,0], [2,3]]

#eval show IO Unit from do
  let got := carryMoves
  if got = some expected then IO.println (repr got)
  else throw (IO.userError ("same-bank F7 collision trace differed: " ++ reprStr got))

end PrimeFieldFactorization.RiemannRoch.DensePivotCancelF7
