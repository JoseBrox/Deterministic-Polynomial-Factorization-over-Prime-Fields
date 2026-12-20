import FactorizationAlgebra.ConductorAdaptiveCalibration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.RootsOfUnity.Basic

namespace PrimeFieldFactorization.ConductorCalibrationDimension
open ConductorCMOrder ConductorPrincipalWords ConductorFixedAssembly ConductorWitnessTransfer
  ConductorTorsionPackets ConductorTorsionBasis ConductorObservations ConductorAdaptiveCalibration
open SharedCMWitness (discriminantSize)
open scoped NumberField BigOperators

/-- Additive exponent coordinates, written multiplicatively so the
selected finite-field observation can be used without logarithms. -/
abbrev Exponents (r d : Nat) := Multiplicative (Fin d → ZMod r)

def encode (r d : Nat) (x : Exponents r d) : Vector :=
  List.ofFn (fun i : Fin d => (Multiplicative.toAdd x i).val)

theorem encode_grid (r d : Nat) [NeZero r] (x : Exponents r d) : encode r d x ∈ grid r d := by
  apply (mem_grid _ _ _).mpr
  refine ⟨by simp [encode],?_⟩
  intro j hj
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
  exact ZMod.val_lt _

theorem encode_injective (r d : Nat) [NeZero r] : Function.Injective (encode r d) := by
  intro x y he
  have hh := List.ofFn_injective he
  apply Multiplicative.toAdd.injective
  funext i
  exact (ZMod.val_injective r) (congrFun hh i)

theorem encode_surjective (r d : Nat) [NeZero r] (v : Vector) (hv : v ∈ grid r d) :
    ∃ x : Exponents r d, encode r d x = v := by
  obtain ⟨hl,hh⟩ := (mem_grid r d v).mp hv
  subst d
  refine ⟨Multiplicative.ofAdd (fun i : Fin v.length => (v.get i : ZMod r)),?_⟩
  change List.ofFn (fun i : Fin v.length => ((v.get i : Nat) : ZMod r).val) = v
  rw [show (fun i : Fin v.length => ((v.get i : Nat) : ZMod r).val) = v.get from
    funext (fun i => ZMod.val_natCast_of_lt (hh _ (List.get_mem ..))),List.ofFn_get]

/-- Row arity, actual residue characteristic, and the proved roots of
unity condition. An instance of this relation is derived from each
actual selected observation; it is not an analytical hypothesis. -/
structure ValidRow (r d : Nat) (t : Selected) : Prop where
  prime : t.prime.Prime
  width : t.values.length = d
  roots : ∀ x ∈ t.values, (x : ZMod t.prime)^r = 1

private def coeff (r d : Nat) [NeZero r] (t : Selected) (h : ValidRow r d t)
    (i : Fin d) : rootsOfUnity r (ZMod t.prime) :=
  rootsOfUnity.mkOfPowEq
    ((t.values.get (Fin.cast h.width.symm i) : Nat) : ZMod t.prime)
    (h.roots _ (List.get_mem ..))

private theorem root_pow_mod {M : Type*} [CommMonoid M] (r : Nat)
    (g : rootsOfUnity r M) (n : Nat) : g^(n%r) = g^n := by
  have hG : g^r=1 := Subtype.ext g.property
  have h := calc
    g^(n%r)*(g^r)^(n/r) = g^(n%r+r*(n/r)) := by rw [← pow_mul,← pow_add]
    _ = g^n := by rw [Nat.mod_add_div]
  simpa only [hG,one_pow,mul_one] using h

/-- Homomorphism of the genuine multiplicative observations. The prime
index is not a request for coordinates in the output group. -/
def rowHom (r d : Nat) [NeZero r] (t : Selected) (h : ValidRow r d t) :
    Exponents r d →* rootsOfUnity r (ZMod t.prime) where
  toFun x := ∏ i, (coeff r d t h i) ^ (Multiplicative.toAdd x i).val
  map_one' := by
    change (∏ i, (coeff r d t h i) ^ (0 : ZMod r).val) = _
    simp
  map_mul' x y := by
    change (∏ i, (coeff r d t h i) ^
      (Multiplicative.toAdd x i + Multiplicative.toAdd y i).val) =
        (∏ i, (coeff r d t h i) ^ (Multiplicative.toAdd x i).val) *
        (∏ i, (coeff r d t h i) ^ (Multiplicative.toAdd y i).val)
    simp only [ZMod.val_add,root_pow_mod,pow_add,Finset.prod_mul_distrib]

theorem rowHom_eval (r d : Nat) [NeZero r] (t : Selected) (h : ValidRow r d t)
    (x : Exponents r d) :
    (((rowHom r d t h x : rootsOfUnity r (ZMod t.prime)) : (ZMod t.prime)ˣ) : ZMod t.prime) =
      rowValue t (encode r d x) := by
  let W (i : Fin d) : ZMod t.prime :=
    ((t.values.get (Fin.cast h.width.symm i) : Nat) : ZMod t.prime) ^ (Multiplicative.toAdd x i).val
  have hZip : List.zipWith (fun (v n : Nat) => (v : ZMod t.prime)^n) t.values (encode r d x)
      = List.ofFn W := by
    apply List.ext_getElem
    · simp [encode,h.width]
    · intro k hL hR
      rw [List.getElem_zipWith,List.getElem_ofFn]
      simp [encode,W]
  let f := (Units.coeHom (ZMod t.prime)).comp (rootsOfUnity r (ZMod t.prime)).subtype
  change f (∏ i, (coeff r d t h i) ^ (Multiplicative.toAdd x i).val) = _
  rw [map_prod]
  change (∏ i, W i) = _
  rw [← List.prod_ofFn]
  exact congrArg List.prod hZip.symm

theorem rowHom_keeps (r d : Nat) [NeZero r] (t : Selected) (h : ValidRow r d t)
    (x : Exponents r d) :
    keeps t (encode r d x) = true ↔ rowHom r d t h x = 1 := by
  rw [keeps,decide_eq_true_eq,← rowHom_eval r d t h]
  constructor
  · intro he
    apply Subtype.ext
    apply Units.ext
    exact he
  · intro he
    rw [he]
    rfl

/-- The carrier is literally the encoded live list. All accepted rows
are authenticated characters, so this carrier is a subgroup. -/
def liveGroup (r d : Nat) [NeZero r] (s : CalState) (hA : Accounts r d s)
    (hV : ∀ t ∈ s.rows, ValidRow r d t) : Subgroup (Exponents r d) where
  carrier := {x | encode r d x ∈ s.live}
  one_mem' := by
    apply (hA _).mpr
    refine ⟨encode_grid _ _ _,?_⟩
    intro t ht
    exact (rowHom_keeps r d t (hV t ht) _).mpr (map_one _)
  mul_mem' {x y} hx hy := by
    apply (hA _).mpr
    refine ⟨encode_grid _ _ _,?_⟩
    intro t ht
    let h := hV t ht
    have hh := (rowHom_keeps r d t h x).mp (((hA _).mp hx).2 t ht)
    have hy' := (rowHom_keeps r d t h y).mp (((hA _).mp hy).2 t ht)
    apply (rowHom_keeps r d t h _).mpr
    rw [map_mul,hh,hy',one_mul]
  inv_mem' {x} hx := by
    apply (hA _).mpr
    refine ⟨encode_grid _ _ _,?_⟩
    intro t ht
    let h := hV t ht
    have hh := (rowHom_keeps r d t h x).mp ((((hA _).mp hx).2 t ht))
    apply (rowHom_keeps r d t h _).mpr
    rw [map_inv,hh,inv_one]

private theorem natCard_of_list {α : Type*} (L : List Vector) (hL : L.Nodup)
    (f : α → Vector) (hi : Function.Injective f)
    (he : ∀ v, v ∈ L ↔ ∃ x, f x = v) : Nat.card α = L.length := by
  let g : α → {v // v ∈ L} := fun x => ⟨f x,(he _).mpr ⟨x,rfl⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩
    rintro ⟨v,hv⟩
    obtain ⟨x,hx⟩ := (he v).mp hv
    exact ⟨x,Subtype.ext hx⟩
  let j : Fin L.length → {v // v ∈ L} := fun n => ⟨L.get n,List.get_mem ..⟩
  have hj : Function.Bijective j := by
    constructor
    · intro i k hh
      exact hL.get_inj_iff.mp (congrArg Subtype.val hh)
    · rintro ⟨v,hv⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hv
      exact ⟨i,Subtype.ext hi⟩
  exact (Nat.card_congr ((Equiv.ofBijective g hg).trans (Equiv.ofBijective j hj).symm)).trans (Nat.card_fin _)

theorem liveGroup_card (r d : Nat) [NeZero r] (s : CalState) (hA : Accounts r d s)
    (hV : ∀ t ∈ s.rows, ValidRow r d t) (hN : s.live.Nodup) :
    Nat.card (liveGroup r d s hA hV) = s.live.length := by
  apply natCard_of_list s.live hN (fun (x : liveGroup r d s hA hV) => encode r d x.val)
  · exact (encode_injective r d).comp Subtype.val_injective
  · intro v
    constructor
    · intro hv
      obtain ⟨x,hx⟩ := encode_surjective r d v ((hA _).mp hv).1
      exact ⟨⟨x,show encode r d x ∈ _ from hx.symm ▸ hv⟩,hx⟩
    · rintro ⟨⟨x,hx⟩,rfl⟩
      exact hx

private theorem restricted_range_card (r : Nat) [Fact r.Prime] {G : Type*} [Group G]
    (t : Selected) (hp : t.prime.Prime) (f : G →* rootsOfUnity r (ZMod t.prime))
    (x : G) (hx : f x ≠ 1) : Nat.card f.range = r := by
  let _ : Fact t.prime.Prime := ⟨hp⟩
  let z : f.range := ⟨f x,⟨x,rfl⟩⟩
  have hz : z^r=1 := by
    apply Subtype.ext
    exact Subtype.ext (f x).property
  have hNZ : z ≠ 1 := fun h => hx (congrArg Subtype.val h)
  have ho : orderOf z = r := orderOf_eq_prime hz hNZ
  have hd : r ∣ Nat.card f.range := by simpa only [ho] using orderOf_dvd_natCard z
  have hUpper : Nat.card f.range ≤ r :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (card_rootsOfUnity (ZMod t.prime) r)
  exact Nat.le_antisymm hUpper (Nat.le_of_dvd Nat.card_pos hd)

/-- Exact factor-r drop for the literal candidate filter, not an upper
bound or an assumption of independent row coordinates. -/
theorem filter_factor (r d : Nat) [Fact r.Prime] (s : CalState)
    (hA : Accounts r d s) (hV : ∀ t ∈ s.rows, ValidRow r d t) (hN : s.live.Nodup)
    (t : Selected) (ht : ValidRow r d t) (v : Vector)
    (hv : v ∈ s.live) (hn : keeps t v = false) :
    (s.live.filter (keeps t)).length*r=s.live.length := by
  let H := liveGroup r d s hA hV
  let f := (rowHom r d t ht).comp H.subtype
  obtain ⟨x,hx⟩ := encode_surjective r d v ((hA _).mp hv).1
  let xx : H := ⟨x,show encode r d x ∈ _ from hx.symm ▸ hv⟩
  have hX : f xx ≠ 1 := by
    intro h
    have hK := (rowHom_keeps r d t ht x).mpr h
    rw [hx,hn] at hK
    cases hK
  have hc : Nat.card f.range = r := restricted_range_card r t ht.prime f xx hX
  have hK : Nat.card f.ker = (s.live.filter (keeps t)).length := by
    apply natCard_of_list _ (hN.filter _) (fun (y : f.ker) => encode r d y.val.val)
    · exact (encode_injective r d).comp (Subtype.val_injective.comp Subtype.val_injective)
    · intro y
      rw [List.mem_filter]
      constructor
      · rintro ⟨hy,hk⟩
        obtain ⟨z,hz⟩ := encode_surjective r d y ((hA _).mp hy).1
        let zz : H := ⟨z,show encode r d z ∈ _ from hz.symm ▸ hy⟩
        have hZ : f zz = 1 := (rowHom_keeps r d t ht z).mp (hz.symm ▸ hk)
        exact ⟨⟨zz,hZ⟩,hz⟩
      · rintro ⟨⟨⟨z,hz⟩,hf⟩,rfl⟩
        exact ⟨hz,(rowHom_keeps r d t ht z).mpr hf⟩
  calc
    _ = Nat.card f.ker * Nat.card f.range := by rw [hK,hc]
    _ = Nat.card H := Subgroup.card_ker_mul_card_range f
    _ = _ := liveGroup_card r d s hA hV hN


theorem grid_length (r d : Nat) : (grid r d).length = r^d := by
  induction d with
  | zero => simp [grid]
  | succ d ih =>
    simp [grid,List.length_flatMap,List.map_const',ih,pow_succ,Nat.mul_comm]

variable {a : Nat} [Fact a.Prime] (ha : 3 < a)

include ha in
/-- Each row recorded by the real adaptive step has the exact width
and authenticated rth-power condition needed for the homomorphism
argument. The norm support requirement comes from the executable
guard already checked by the step. -/
theorem advance_valid (d : ConductorScan.Data) (bound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (s out : CalState) (h : advance a d es bound s = some out) :
    ∃ (v : Vector) (t : Selected), nextVector es.length s = some v ∧
      keeps t v = false ∧ out.rows = t::s.rows ∧
      out.live = s.live.filter (keeps t) ∧ ValidRow d.r es.length t := by
  obtain ⟨v,t,hV,hT,hGuard,hNot,hrows,hlive⟩ := advance_step a d es bound s out h
  have hHit := gathered_prime a (nextData d s) (packet es v) bound es t hT
  have hTN : wT a^2+(nextData d s).D = 4*wN a := hD.symm ▸ parity_parameters a
  have hE := ((ConductorFixedScan.search_first_iff (nextData d s) (wT a) (wN a)
    (packet es v) hr hTN bound t.prime).mp hHit).1
  let _ : Fact t.prime.Prime := ⟨hE.2.1⟩
  let _ : Fact (nextData d s).r.Prime := ‹Fact d.r.Prime›
  obtain ⟨u,_,zs,hGather,_,_,_,hRel,_⟩ :=
    gatherSelected_of_hit ha (nextData d s) _ bound hD hr st es he hHit
      ((supportGuard_iff a t.prime es).mp hGuard)
  have heq : t = ⟨t.prime,u,zs.map ZMod.val⟩ := Option.some.inj (hT.symm.trans hGather)
  refine ⟨v,t,hV,hNot,hrows,hlive,⟨hE.2.1,?_,?_⟩⟩
  · have hh := congrArg (fun t : Selected => t.values.length) heq
    exact hh.trans ((List.length_map _).trans hRel.length_eq.symm)
  · intro j hj
    have hh := congrArg Selected.values heq
    rw [hh] at hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
    have hi' : i.val < es.length := hRel.length_eq.symm ▸ i.isLt
    have hv : (zs.get i)^d.r = 1 := (hRel.get hi' i.isLt).2.2.2
    rw [ZMod.natCast_zmod_val,← hi]
    exact hv

include ha in
theorem advance_factor (d : ConductorScan.Data) (bound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (s out : CalState) (hA : Accounts d.r es.length s)
    (hN : s.live.Nodup) (hValid : ∀ t ∈ s.rows, ValidRow d.r es.length t)
    (h : advance a d es bound s = some out) :
    out.live.Nodup ∧ (∀ t ∈ out.rows, ValidRow d.r es.length t) ∧
      out.live.length*d.r=s.live.length := by
  obtain ⟨v,t,hV,hNot,hR,hL,ht⟩ := advance_valid ha d bound hD hr st es he s out h
  have hv : v ∈ s.live := List.mem_of_find?_eq_some hV
  refine ⟨hL.symm ▸ hN.filter _,?_,?_⟩
  · intro u hm
    rw [hR] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ht
    · exact hValid u hm
  · rw [hL]
    exact filter_factor d.r es.length s hA hValid hN t ht v hv hNot

include ha in
theorem reachable_count (d : ConductorScan.Data) (bound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (s : CalState) (hR : Reachable a d es bound s) :
    s.live.Nodup ∧ (∀ t ∈ s.rows, ValidRow d.r es.length t) ∧
      s.live.length*d.r^s.rows.length = d.r^es.length := by
  induction hR with
  | start => exact ⟨grid_nodup _ _,by simp [initial],by simp [initial,grid_length]⟩
  | @next s out hReach hStep ih =>
    obtain ⟨hN,hV,hCount⟩ := ih
    obtain ⟨hn,hv,hFactor⟩ :=
      advance_factor ha d bound hD hr st es he s out (reachable_accounts a d es bound s hReach) hN hV hStep
    obtain ⟨_,_,_,_,_,_,hrows,_⟩ := advance_step a d es bound s out hStep
    refine ⟨hn,hv,?_⟩
    rw [hrows,List.length_cons,pow_succ',← Nat.mul_assoc,hFactor,hCount]

theorem run_reachable (a : Nat) (d : ConductorScan.Data) (es : List Entry) (bound fuel : Nat)
    (s out : CalState) (hR : Reachable a d es bound s) (h : run a d es bound fuel s = some out) :
    Reachable a d es bound out := by
  induction fuel generalizing s with
  | zero =>
    cases hV : nextVector es.length s with
    | none =>
      have he : s=out := by simpa [run,hV] using h
      exact he ▸ hR
    | some v => simp [run,hV] at h
  | succ fuel ih =>
    cases hV : nextVector es.length s with
    | none =>
      have he : s=out := by simpa [run,hV] using h
      exact he ▸ hR
    | some v =>
      cases hA : advance a d es bound s with
      | none => simp [run,hV,hA] at h
      | some mid =>
        have hm : run a d es bound fuel mid = some out := by simpa [run,hV,hA] using h
        exact ih mid (.next hR hA) hm

include ha in
/-- The actual completed homogeneous loop uses exactly one fresh row
per basis coordinate. This is an exact count conditional on the
existing witnessed loop; it is not an efficient implementation claim. -/
theorem calibration_rows (d : ConductorScan.Data) (bound : Nat)
    (hD : d.D = discriminantSize a) (hr : 2 ≤ d.r) [Fact d.r.Prime]
    (st : State a) (es : List Entry) (he : basisPackets a d.r = some (st,es))
    (out : CalState) (h : calibrate a d es bound = some out) :
    out.rows.length = es.length ∧ (∀ t ∈ out.rows, ValidRow d.r es.length t) := by
  have hR : Reachable a d es bound out := run_reachable a d es bound _ _ _ .start h
  obtain ⟨_,hV,hC⟩ := reachable_count ha d bound hD hr st es he out hR
  obtain ⟨_,hZero⟩ := calibrate_sound a d es bound (by omega) out h
  rw [hZero,List.length_singleton,one_mul] at hC
  exact ⟨Nat.pow_right_injective hr hC,hV⟩


/-- Joint evaluation on the heterogeneous residue fields of the actual
recorded rows. No common cyclic coordinate is chosen. -/
def jointHom (r w : Nat) [NeZero r] (s : CalState)
    (h : ∀ t ∈ s.rows, ValidRow r w t) :
    Exponents r w →* (∀ i : Fin s.rows.length, rootsOfUnity r (ZMod (s.rows.get i).prime)) where
  toFun x i := rowHom r w (s.rows.get i) (h _ (List.get_mem ..)) x
  map_one' := funext fun _ => map_one _
  map_mul' x y := funext fun _ => map_mul _ x y

theorem joint_bijective (r w : Nat) [Fact r.Prime] (s : CalState)
    (hA : Accounts r w s) (h : ∀ t ∈ s.rows, ValidRow r w t)
    (hrows : s.rows.length = w) (hZero : s.live = [zeroVector w]) :
    Function.Bijective (jointHom r w s h) := by
  let f := jointHom r w s h
  have hOne (x : Exponents r w) (hx : f x = 1) : x = 1 := by
    have hg : encode r w x ∈ s.live := by
      apply (hA _).mpr
      refine ⟨encode_grid _ _ _,?_⟩
      intro t ht
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht
      exact (rowHom_keeps r w _ _ x).mpr (congrFun hx i)
    have hEq : encode r w x = zeroVector w := List.mem_singleton.mp (hZero ▸ hg)
    apply encode_injective r w
    exact hEq.trans (by simp [encode,zeroVector,List.ofFn_const])
  have hi : Function.Injective f := by
    intro x y he
    have hxy : f (x*y⁻¹)=1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
    exact mul_inv_eq_one.mp (hOne _ hxy)
  have hFin (i : Fin s.rows.length) : Finite (rootsOfUnity r (ZMod (s.rows.get i).prime)) := by
    let _ : Fact (s.rows.get i).prime.Prime := ⟨(h _ (List.get_mem ..)).prime⟩
    infer_instance
  let _ : ∀ i, Finite (rootsOfUnity r (ZMod (s.rows.get i).prime)) := hFin
  apply hi.bijective_of_nat_card_le
  have hD : Nat.card (Exponents r w) = r^w := by
    change Nat.card (Fin w → ZMod r) = _
    rw [Nat.card_pi]
    simp [Nat.card_eq_fintype_card,ZMod.card]
  rw [hD,Nat.card_pi]
  calc
    (∏ i : Fin s.rows.length, Nat.card (rootsOfUnity r (ZMod (s.rows.get i).prime))) ≤
        ∏ _i : Fin s.rows.length, r := by
      apply Finset.prod_le_prod
      intro i _
      let _ : Fact (s.rows.get i).prime.Prime := ⟨(h _ (List.get_mem ..)).prime⟩
      exact card_rootsOfUnity _ _
    _ = _ := by simp [hrows]

/-- Search the same finite exponent table with one multiplicative
offset per recorded row. Offset authenticity is a caller obligation;
this function does not construct an affine beta₀ observation. -/
def affineChecks (s : CalState) (offset : Fin s.rows.length → Nat) (v : Vector) : Bool :=
  (List.finRange s.rows.length).all fun i =>
    decide ((offset i : ZMod (s.rows.get i).prime) * rowValue (s.rows.get i) v = 1)

def affineSolve (r w : Nat) (s : CalState) (offset : Fin s.rows.length → Nat) : Option Vector :=
  (grid r w).find? (affineChecks s offset)

theorem affineSolve_exact (r w : Nat) [Fact r.Prime] (s : CalState)
    (hA : Accounts r w s) (h : ∀ t ∈ s.rows, ValidRow r w t)
    (hrows : s.rows.length = w) (hZero : s.live = [zeroVector w])
    (offset : Fin s.rows.length → Nat)
    (hOff : ∀ i, (offset i : ZMod (s.rows.get i).prime)^r = 1) :
    ∃ v, affineSolve r w s offset = some v ∧ v ∈ grid r w ∧
      ∀ y ∈ grid r w, (affineChecks s offset y = true ↔ y = v) := by
  let z (i : Fin s.rows.length) : rootsOfUnity r (ZMod (s.rows.get i).prime) :=
    rootsOfUnity.mkOfPowEq (offset i : ZMod (s.rows.get i).prime) (hOff i)
  let target (i : Fin s.rows.length) := (z i)⁻¹
  let f := jointHom r w s h
  have hf := joint_bijective r w s hA h hrows hZero
  obtain ⟨x,hx⟩ := hf.2 target
  have hCheck (y : Exponents r w) :
      affineChecks s offset (encode r w y) = true ↔ f y = target := by
    simp only [affineChecks,List.all_eq_true,List.mem_finRange,decide_eq_true_eq]
    constructor
    · intro he
      funext i
      have hh : z i * f y i = 1 := by
        apply Subtype.ext
        apply Units.ext
        change (((z i).val : ZMod (s.rows.get i).prime) *
          (((f y i).val) : ZMod (s.rows.get i).prime)) = 1
        rw [show ((z i).val : ZMod (s.rows.get i).prime) = offset i from
          rootsOfUnity.coe_mkOfPowEq (hOff i)]
        rw [show ((f y i).val : ZMod (s.rows.get i).prime) = rowValue (s.rows.get i) (encode r w y) from
          rowHom_eval r w (s.rows.get i) (h _ (List.get_mem ..)) y]
        exact he i trivial
      calc
        f y i = (z i)⁻¹*(z i*f y i) := by simp
        _ = target i := by rw [hh,mul_one]
    · intro he i _
      have hh : z i * f y i = 1 := by
        rw [he]
        exact mul_inv_cancel _
      have hEq := congrArg (fun u : rootsOfUnity r (ZMod (s.rows.get i).prime) =>
        (u.val : ZMod (s.rows.get i).prime)) hh
      change ((z i).val : ZMod (s.rows.get i).prime) *
        ((f y i).val : ZMod (s.rows.get i).prime) = 1 at hEq
      rw [show ((z i).val : ZMod (s.rows.get i).prime) = offset i from
          rootsOfUnity.coe_mkOfPowEq (hOff i),
        show ((f y i).val : ZMod (s.rows.get i).prime) = rowValue (s.rows.get i) (encode r w y) from
          rowHom_eval r w (s.rows.get i) (h _ (List.get_mem ..)) y] at hEq
      exact hEq
  have hUniq (y : Vector) (hy : y ∈ grid r w) :
      affineChecks s offset y = true ↔ y = encode r w x := by
    obtain ⟨yy,rfl⟩ := encode_surjective r w y hy
    rw [hCheck,← hx]
    exact ⟨fun h => congrArg (encode r w) (hf.1 h),
      fun h => congrArg f (encode_injective r w h)⟩
  have hg := encode_grid r w x
  have hxc := (hCheck x).mpr hx
  refine ⟨encode r w x,?_,hg,hUniq⟩
  cases hR : affineSolve r w s offset with
  | none => exact ((List.find?_eq_none.mp hR _ hg) hxc).elim
  | some v =>
    have hv : v ∈ grid r w := List.mem_of_find?_eq_some hR
    have hvc : affineChecks s offset v = true := List.find?_some hR
    rw [(hUniq v hv).mp hvc]

end PrimeFieldFactorization.ConductorCalibrationDimension
