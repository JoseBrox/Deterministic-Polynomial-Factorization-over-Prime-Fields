import FactorizationAlgebra.ConductorRayCrossKernel
import ConductorRayCrossRowKernelFixture
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

namespace ConductorRayCrossKernelFixture

open PrimeFieldFactorization CyclotomicReferenceInput ConductorRayComplement
open ConductorPrimaryProduct ConductorRayCrossKernel ConductorRayCrossRowKernelFixture
open ExactMonic NativeKernel Polynomial

set_option maxHeartbeats 160000
set_option Elab.async false
set_option maxRecDepth 8192

private instance prime17RayKernel : Fact (Nat.Prime 17) := ⟨by norm_num⟩
private instance irreducibleRayKernel : Fact (Irreducible packet.modulus) :=
  ⟨authentic_packet.irreducible⟩

private structure Data where
  t : Fin 2 → ZMod 17
  c : Case 17 packet.degree 2
  row : ConductorRayCrossRow.Row 17 packet.degree 2
  checked : ConductorRayCrossRow.run packet t 3 c.exponent c.image c.rays = some row

private def data : Data := ⟨_,⟨0,_,_⟩,_,actual_selected_row⟩
private def rows : List (Entry 17 packet.degree 2) := [(data.c,data.row)]
private def O := hilbertOps packet data.t
private def cw (a : ZMod 17) : Base 17 packet.degree := ![a,0]
private def jw : Hilbert 17 packet.degree 2 := ![cw 0,cw 1]
private def neg2j : Hilbert 17 packet.degree 2 := ![cw 0,cw (-2)]
private noncomputable def M := hilbertModel packet authentic_packet data.t
private noncomputable def J := AdjoinRoot.root (hilbertPoly packet authentic_packet data.t)

theorem gathered_actual_row : gather packet data.t 3 [data.c] = some rows := by
  change (ConductorRayCrossRow.run packet data.t 3 data.c.exponent data.c.image data.c.rays).bind _ =
    some rows
  rw [data.checked]
  rfl

private theorem cw_read (a : ZMod 17) :
    (cycloModel packet authentic_packet).read (cw a) = AdjoinRoot.of packet.modulus a := by
  have he : cw a = constantVec (baseOps (ZMod 17)) packet.degree a := by
    funext j
    fin_cases j <;> rfl
  change (packedModel (sizedModel (baseModel (ZMod 17)) packet.modulus
    (monicPoly_monic packet.tail) packet.degree (monicPoly_degree packet.tail)
    authentic_packet.positive _ (fun i => (monicPoly_coeff packet.tail i).symm))).read (cw a) = _
  rw [he]
  exact sizedModel_constant (baseModel (ZMod 17)) packet.modulus (monicPoly_monic packet.tail)
    packet.degree (monicPoly_degree packet.tail) authentic_packet.positive _
    (fun i => (monicPoly_coeff packet.tail i).symm) a

private theorem hilbert_linear (a : ZMod 17) :
    M.read (![cw 0,cw a] : Hilbert 17 packet.degree 2) =
      AdjoinRoot.of (hilbertPoly packet authentic_packet data.t) (AdjoinRoot.of packet.modulus a) * J := by
  have hh : readVector (cycloModel packet authentic_packet) (![cw 0,cw a] : Hilbert 17 packet.degree 2) =
      C (AdjoinRoot.of packet.modulus a)*X := by
    ext k
    rw [coeff_readVector,coeff_C_mul,coeff_X]
    have hn (i : Fin 2) :
        (cycloModel packet authentic_packet).read ((![cw 0,cw a] : Hilbert 17 packet.degree 2) i) =
          if i.val = 1 then AdjoinRoot.of packet.modulus a else 0 := by
      fin_cases i <;> simp [cw_read]
    by_cases hk : k < 2
    · simp [hk,hn]
    · have hne : k ≠ 1 := by omega
      simp [hk,hne]
  change (tailModel (cycloModel packet authentic_packet) (by decide : 0 < 2)
    (hilbertTail packet data.t)).read (![cw 0,cw a] : Hilbert 17 packet.degree 2) = _
  rw [tailModel_read,hh,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
  rfl

private theorem read_jw : M.read jw = J := by
  rw [jw,hilbert_linear,map_one,map_one,one_mul]

private theorem rawcols :
    data.row.columns 0 = neg2j ∧ data.row.columns 1 = O.zero := by
  have hm := hilbertModel_injective packet authentic_packet data.t
  constructor
  · apply hm
    change M.read (data.row.columns 0) = M.read neg2j
    rw [neg2j,hilbert_linear]
    have hl : M.read (data.row.columns 0) = -(2*J) := literal_columns.1
    rw [hl,map_neg,map_ofNat,map_neg,map_ofNat,neg_mul]
  · apply hm
    exact (show M.read (data.row.columns 1) = 0 from literal_columns.2).trans M.zero_spec.symm

private def compact : Matrix (Fin 4) (Fin 4) (ZMod 17) :=
  Matrix.of ![![0,0,0,0],![0,0,0,0],![-2,0,0,0],![0,-2,0,0]]

theorem native_matrix : matrix packet rows = compact := by
  have ec (j : Fin 2) : data.row.columns j = ![neg2j,O.zero] j := by
    fin_cases j
    · exact rawcols.1
    · exact rawcols.2
  have ec' :
      (fun j : Fin 2 => data.row.columns j) = ![neg2j,O.zero] := funext ec
  change matrix packet [(data.c,data.row)] = compact
  have er : data.row = ⟨data.row.numerator,data.row.denominator,![neg2j,O.zero]⟩ :=
    congrArg (fun c => ConductorRayCrossRow.Row.mk data.row.numerator data.row.denominator c) ec'
  rw [er]
  funext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Only the 4-by-4 normalized represented matrix is kernel evaluated.
    The nested ray/controller is linked via its symbolic receipt. -/
theorem first_native_column :
    ((buildFirstPassKernel compact (by decide : 0 < 4)).bind fun out =>
      if hn : 0 < 4 - out.pivots then some (out.nativeColumn ⟨0,hn⟩) else none) =
      some (![0,0,1,0] : Fin 4 → ZMod 17) := by
  decide +kernel

private theorem passes_jw : passes packet data.t rows jw = true := by
  have hn : O.eq jw O.zero = false := by
    cases he : O.eq jw O.zero with
    | false => rfl
    | true =>
      have hz := (M.eq_spec jw O.zero).mp he
      have hw : jw = O.zero := (hilbertModel_injective packet authentic_packet data.t) hz
      have hbad := congrFun (congrFun hw 1) ⟨0,authentic_packet.positive⟩
      have hh : (1 : ZMod 17) ≠ 0 := one_ne_zero
      exact False.elim (hh hbad)
  have hc : rowCheck packet data.t (data.c,data.row) jw = true := by
    let base := evalAt (cycloOps packet) (hilbertTail packet data.t) data.c.image
    let z := constantVec (cycloOps packet) 2 (fun j => packet.mark[j.val])
    change O.eq (ConductorRayCrossRow.residual O base data.row.numerator data.row.denominator
      (powerOps O z data.c.exponent) jw) O.zero = true
    have hz : powerOps O z data.c.exponent = O.one := rfl
    have hj : (fun i : Fin 2 => if i=1 then (cycloOps packet).one else (cycloOps packet).zero)
        = jw := by
      funext i
      fin_cases i
      · change (if (0 : Fin 2)=1 then (cycloOps packet).one else (cycloOps packet).zero) = cw 0
        rw [ite_eq_right (by decide)]
        funext j
        fin_cases j <;> decide +kernel
      · change (if (1 : Fin 2)=1 then (cycloOps packet).one else (cycloOps packet).zero) = cw 1
        rw [ite_eq_left rfl]
        funext j
        fin_cases j <;> decide +kernel
    have he : data.row.columns 1 =
        ConductorRayCrossRow.residual O base data.row.numerator data.row.denominator O.one
          (fun i : Fin 2 => if i=1 then (cycloOps packet).one else (cycloOps packet).zero) := rfl
    rw [hz,← hj,← he,rawcols.2]
    exact (M.eq_spec _ _).mpr rfl
  change (!O.eq jw O.zero && rows.all (fun e => rowCheck packet data.t e jw)) = true
  rw [hn]
  simp [rows,hc]

private theorem finRange_zero {n : Nat} (hn : 0 < n) :
    ∃ rest, List.finRange n = (⟨0,hn⟩ : Fin n) :: rest := by
  cases n with
  | zero => omega
  | succ k => exact ⟨_,List.finRange_succ⟩

private def expected : Fin (Width 2 packet.degree rows.length) → ZMod 17 := ![0,0,1,0]

theorem solved_word : solve packet data.t rows = some jw := by
  have hx := first_native_column
  rw [← native_matrix] at hx
  change ((buildFirstPassKernel (matrix packet rows) (width_pos _ _ _)).bind fun out =>
      if hn : 0 < Width 2 packet.degree rows.length - out.pivots
      then some (out.nativeColumn ⟨0,hn⟩) else none) = some expected at hx
  cases ho : buildFirstPassKernel (matrix packet rows) (width_pos _ _ _) with
  | none => rw [ho] at hx; contradiction
  | some out =>
    rw [ho,Option.bind_some] at hx
    by_cases hh : 0 < Width 2 packet.degree rows.length - out.pivots
    · rw [dite_eq_left hh,Option.some.injEq] at hx
      let i : Fin (Width 2 packet.degree rows.length - out.pivots) := ⟨0,hh⟩
      have hw : word (rows := rows.length) (out.nativeColumn i) = jw := by
        change word (rows := rows.length) (out.nativeColumn ⟨0,hh⟩) = jw
        rw [hx]
        funext a b
        fin_cases a <;> fin_cases b <;> decide +kernel
      have hi : firstCertifiedTest
          (fun j => passes packet data.t rows (word (rows := rows.length) (out.nativeColumn j)) = true)
          (List.finRange _) = some i := by
        obtain ⟨rest,hrest⟩ := finRange_zero hh
        rw [hrest,firstCertifiedTest,ite_eq_left (hw.symm ▸ passes_jw)]
      exact (solve_exact packet data.t rows jw).mpr ⟨out,i,ho,hi,hw.symm⟩
    · rw [dite_eq_right hh] at hx
      contradiction

theorem actual_caller : run packet data.t 3 [data.c] = some (rows,jw) :=
  (run_exact packet data.t 3 [data.c] rows jw).mpr ⟨gathered_actual_row,solved_word⟩

private theorem hpol :
    hilbertPoly packet authentic_packet data.t = X^2 - 1 := by
  have ht : readVector (cycloModel packet authentic_packet) (hilbertTail packet data.t) = -1 := by
    ext k
    rw [coeff_readVector,coeff_neg,coeff_one]
    have hc (i : Fin 2) :
        (cycloModel packet authentic_packet).read
          (hilbertTail packet data.t i) = if i.val = 0 then -1 else 0 := by
      have hi : hilbertTail packet data.t i = cw (data.t i) := by
        funext j
        fin_cases j <;> rfl
      rw [hi,cw_read]
      fin_cases i
      · change AdjoinRoot.of packet.modulus (-1) = -1
        simp
      · change AdjoinRoot.of packet.modulus 0 = 0
        simp
    by_cases hk : k < 2
    · by_cases hz : k=0 <;> simp [hk,hc,hz]
    · have hne : k ≠ 0 := by omega
      simp [hk,hne]
  change X^2 + readVector (cycloModel packet authentic_packet) (hilbertTail packet data.t) = _
  rw [ht,sub_eq_add_neg]

private theorem J2 : J^2=1 := by
  let e := eval₂RingHom (AdjoinRoot.of (hilbertPoly packet authentic_packet data.t)) J
  have h : e (hilbertPoly packet authentic_packet data.t) = 0 :=
    AdjoinRoot.eval₂_root (hilbertPoly packet authentic_packet data.t)
  have he : e (X^2-1) = 0 := (congrArg e hpol).symm.trans h
  rw [map_sub,map_pow,map_one] at he
  have hX : e X = J := by simp [e]
  rw [hX] at he
  exact sub_eq_zero.mp he

theorem output_unit : IsUnit (M.read jw) := by
  rw [read_jw]
  exact IsUnit.of_mul_eq_one J (by simpa only [pow_two] using J2)

#check gathered_actual_row
#check native_matrix
#check first_native_column
#check solved_word
#check actual_caller
#check output_unit

end ConductorRayCrossKernelFixture
