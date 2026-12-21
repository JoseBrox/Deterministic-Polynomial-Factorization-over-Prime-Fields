import FactorizationAlgebra.ConductorClassProjector
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.FinCases

namespace ConductorClassProjectorKernelFixture
open PrimeFieldFactorization ConductorClassProjector ExactMonic
open scoped BigOperators

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩
private abbrev K := ZMod 19
private abbrev G := Multiplicative (ZMod 18)

private def label (g : G) : K := (g.toAdd.val : K)
private def index (n : Fin 18) : G := Multiplicative.ofAdd (n.val : ZMod 18)
private def gs : List G := (List.finRange 18).map index

private theorem index_injective : Function.Injective index := by
  intro x y he
  apply Fin.ext
  have hh := congrArg (fun (g : G) => g.toAdd.val) he
  simpa [index,ZMod.val_natCast_of_lt x.isLt,ZMod.val_natCast_of_lt y.isLt] using hh

private theorem gsFull (g : G) : g ∈ gs := by
  have hv : g.toAdd.val < 18 := ZMod.val_lt _
  exact List.mem_map.mpr ⟨⟨g.toAdd.val,hv⟩,List.mem_finRange _,by simp [index]⟩

private theorem label_injective : Function.Injective label := by
  intro x y h
  have hx : x.toAdd.val < 18 := ZMod.val_lt _
  have hy : y.toAdd.val < 18 := ZMod.val_lt _
  have hx' : x.toAdd.val < 19 := by omega
  have hy' : y.toAdd.val < 19 := by omega
  change (x.toAdd.val : K) = (y.toAdd.val : K) at h
  have hh := congrArg (fun z : K => z.val) h
  rw [ZMod.val_natCast_of_lt hx',ZMod.val_natCast_of_lt hy'] at hh
  exact ZMod.val_injective 18 hh

private def chi : Additive G →+ ZMod 3 :=
  2 • (ZMod.castHom (by decide : 3 ∣ 18) (ZMod 3)).toAddMonoidHom

private def lam : G → K := characterValues (7 : K) chi
private theorem charOK : Character 3 lam := characterValues_auth (7 : K) (by decide) (by decide) chi

/-- Literal synthetic split quotient and its eighteen regular class
translations. The array contains monic-basis images of J; the
validator independently checks all 324 coordinate identities. -/
private def f : Word K 17 := ![0,18,1,18,1,18,1,18,1,18,1,18,1,18,1,18,1,18]

private def actionRows : Vector (Vector K 18) 18 := #v[
  #v[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
  #v[1,10,15,11,14,2,9,14,3,17,11,13,13,12,4,7,16,1],
  #v[2,3,18,3,11,15,18,4,7,15,6,14,7,7,0,14,8,3],
  #v[3,7,13,13,14,4,12,0,4,15,2,0,16,4,11,1,12,6],
  #v[4,10,17,0,6,1,2,5,0,15,18,15,10,12,14,11,7,10],
  #v[5,6,9,10,2,4,15,2,14,15,3,4,0,16,11,17,10,15],
  #v[6,16,3,10,11,10,15,12,8,15,12,10,0,7,5,17,0,2],
  #v[7,8,12,8,5,17,15,4,17,13,6,17,0,18,14,15,13,9],
  #v[8,5,9,18,9,3,9,8,9,13,9,1,9,14,9,2,9,17],
  #v[9,6,6,6,13,15,3,2,1,11,12,15,18,16,4,13,5,7],
  #v[10,12,15,6,7,6,3,8,10,11,6,6,18,3,13,13,18,17],
  #v[11,0,9,4,16,17,3,15,4,9,15,17,18,10,7,11,8,9],
  #v[12,2,1,11,12,12,16,16,18,7,0,7,8,4,4,3,11,2],
  #v[13,16,5,3,4,13,6,9,14,5,16,9,2,13,7,10,6,15],
  #v[14,10,0,10,7,3,0,11,11,3,12,2,11,14,18,2,10,10],
  #v[15,15,3,16,4,7,9,0,15,3,7,18,5,17,14,12,2,6],
  #v[16,4,18,3,18,3,18,3,18,3,18,3,18,3,18,3,18,3],
  #v[17,2,18,1,18,1,18,1,18,1,18,1,18,1,18,1,18,1]]
private def action (g : G) : Word K 17 :=
  (actionRows.get ⟨g.toAdd.val,ZMod.val_lt _⟩).get

private def projectedLiteral : Word K 17 := ![3,12,1,0,4,17,17,3,14,13,16,8,8,17,5,7,15,6]

theorem root_certificate : rootFlag (RingHom.id K) f gs label = true := by decide +kernel

theorem permutation_certificate :
    permutationFlag (RingHom.id K) gs label action = true := by decide +kernel

private theorem H : Labels (RingHom.id K) f gs label :=
  ⟨gsFull, List.Nodup.map index_injective (List.nodup_finRange 18),by simp [gs],
    label_injective,root_certificate⟩

private def c : G := Multiplicative.ofAdd (2 : ZMod 18)

theorem selected_order_nine_and_normalized :
    orderOf c = 9 ∧ lam c = 7 := by
  have h9 : c^9=1 := by decide +kernel
  have h3 : c^3≠1 := by decide +kernel
  have hd : orderOf c ∣ 3^2 := orderOf_dvd_of_pow_eq_one h9
  obtain ⟨u,hu,ho⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp hd
  have he : u=2 := by
    by_contra hn
    have hu1 : u ≤ 1 := by omega
    apply h3
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [ho]
    simpa only [pow_one] using (pow_dvd_pow 3 hu1)
  exact ⟨by simpa [he] using ho,by decide +kernel⟩

private theorem point_zero :
    labelPoint (RingHom.id K) f H 1 (read f (project f gs lam action 0)) = 0 := by
  unfold labelPoint
  rw [project_point (RingHom.id K) f gs H.nodup label lam action permutation_certificate 0 1 (gsFull 1)]
  decide +kernel

private theorem point_one :
    labelPoint (RingHom.id K) f H 1 (read f (project f gs lam action 1)) = 3 := by
  unfold labelPoint
  rw [project_point (RingHom.id K) f gs H.nodup label lam action permutation_certificate 1 1 (gsFull 1)]
  decide +kernel

private theorem rejected_zero : checkWord f (project f gs lam action 0) 3 = none := by
  have hv : project f gs lam action 0 = (ops f).zero := by
    apply label_words_ext (RingHom.id K) f gs label H
    intro g
    rw [project_eigen (RingHom.id K) f gs label lam action H charOK permutation_certificate 0 g,
      point_zero,mul_zero]
    change 0 = labelPoint (RingHom.id K) f H g ((model f).read (ops f).zero)
    rw [(model f).zero_spec,map_zero]
  rw [hv,checkWord]
  have h : (ops f).eq (ops f).zero (ops f).zero = true :=
    ((model f).eq_spec _ _).mpr rfl
  simp [h]

private theorem accepted_one : checkWord f (project f gs lam action 1) 3 = some 8 := by
  obtain ⟨hw,he⟩ := project_scalar (RingHom.id K) f gs label lam action H charOK permutation_certificate 1
  have he' : (wordPow f (project f gs lam action 1) 3) ⟨0,by decide⟩ = 8 :=
    he.trans (by rw [point_one]; decide +kernel)
  exact (checkWord_exact f _ 3 8).mpr
    ⟨fun hz => by have H1 := point_one; rw [hz,map_zero] at H1; exact (by decide : (0 : K) ≠ 3) H1,
      by simpa only [he'] using hw⟩

theorem literal_two_cycles :
    ((List.range 9).map fun n => (c^n).toAdd.val) = [0,2,4,6,8,10,12,14,16] ∧
    ((List.range 9).map fun n => (Multiplicative.ofAdd (1 : ZMod 18)*c^n).toAdd.val) =
      [1,3,5,7,9,11,13,15,17] := by
  decide +kernel

/-- All 18 original monic coefficients, not merely an isolated
evaluation or an alternative element with the same rth power. -/
theorem literal_projector_row : project f gs lam action 1 = projectedLiteral := by
  funext j
  fin_cases j <;> decide +kernel

/-- Exact first accepted result through the original computed word
and its computed scalar check, with no numerical runtime claim. -/
theorem first_actual_word :
    solve f gs lam action 3 = some (1,projectedLiteral,8) := by
  have h0 : attempt f gs lam action 3 0 = none := by
    simp [attempt,rejected_zero]
  have h1 : attempt f gs lam action 3 1 = some (1,projectedLiteral,8) := by
    change (checkWord f (project f gs lam action 1) 3).map (fun b => (1,project f gs lam action 1,b)) = _
    exact Option.map_eq_some_iff.mpr ⟨8,accepted_one,by rw [literal_projector_row]⟩
  rw [solve,show List.range 18 = [0,1] ++ List.range' 2 16 by decide]
  change ((0 :: 1 :: List.range' 2 16).findSome? (attempt f gs lam action 3)) = _
  rw [List.findSome?_cons,h0,List.findSome?_cons,h1]

theorem actual_eigen_and_unit :
    substitute f (action c) (project f gs lam action 1) =
      scale (7 : K) (project f gs lam action 1) ∧
    IsUnit (read f (project f gs lam action 1)) := by
  refine ⟨?_,?_⟩
  · rw [← selected_order_nine_and_normalized.2]
    exact project_eigen_word (RingHom.id K) f gs label lam action H charOK permutation_certificate 1 c
  · exact (solve_sound (RingHom.id K) f gs label lam action (by decide) H charOK
      permutation_certificate _ _ _ (by simpa only [literal_projector_row] using first_actual_word)).2.2.2.2.2

#check root_certificate
#check permutation_certificate
#check selected_order_nine_and_normalized
#check literal_two_cycles
#check literal_projector_row
#check first_actual_word
#check actual_eigen_and_unit
end ConductorClassProjectorKernelFixture
