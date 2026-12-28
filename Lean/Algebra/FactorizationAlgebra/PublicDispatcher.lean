module
public import FactorizationAlgebra.FullOutputJoin
public import FactorizationAlgebra.NativeBerlekampFaddeev
public import FactorizationAlgebra.PoolingIntrinsic
public import FactorizationAlgebra.SplitPivotInterpreter
public import FactorizationAlgebra.OutputValidatorBridge
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt

@[expose] public section

namespace PrimeFieldFactorization.PublicDispatcher

open Polynomial UniqueFactorizationMonoid
open scoped BigOperators
open NativeBerlekampCaller

variable {p : ℕ} [Fact p.Prime]

def sizeB (p n : ℕ) : ℕ := 20 + (n+1)*(Nat.clog 2 p+1)

def small (C₀ p n : ℕ) : Bool := decide (p ≤ C₀*(sizeB p n)^4)

theorem small_spec (C₀ p n : ℕ) : small C₀ p n = true ↔ p ≤ C₀*(sizeB p n)^4 := by
  simp [small]

example : sizeB 2 3 = 28 := by decide

structure Job (p : ℕ) [Fact p.Prime] where
  h : (ZMod p)[X]
  d : ℕ
  mult : ℕ
  multpos : 0 < mult
  monic : h.Monic
  sep : h.Separable
  pos : 0 < h.natDegree
  dpos : 0 < d
  degree : ∀ g : (ZMod p)[X], Irreducible g → g ∣ h → g.natDegree = d

noncomputable def Job.weight (j : Job p) : (ZMod p)[X] := j.h ^ j.mult

noncomputable def jobsFor (a : (ZMod p)[X] × ℕ) (hm : a.1.Monic) (hs : Squarefree a.1) (hmult : 0 < a.2) :
    List (Job p) := by
  let ds := ddf_start_correct polyModPow (fun r b e _ => polyModPow_correct r b e)
    a.1 hm (PerfectField.separable_iff_squarefree.mpr hs)
  let ls := ddfLoop polyModPow a.1.natDegree 1 a.1 (polyModPow a.1 (X %ₘ a.1) p)
  apply ls.attach.map
  intro t
  have H := ds.blocks t.val t.property
  exact ⟨t.val.2,t.val.1,a.2,hmult,H.2.1,H.2.2.1,H.2.2.2.1,H.1,H.2.2.2.2⟩

theorem jobsFor_product (a : (ZMod p)[X] × ℕ) (hm : a.1.Monic) (hs : Squarefree a.1) (hmult : 0 < a.2) :
    ((jobsFor a hm hs hmult).map Job.weight).prod = a.1 ^ a.2 := by
  let ds := ddf_start_correct polyModPow (fun r b e _ => polyModPow_correct r b e)
    a.1 hm (PerfectField.separable_iff_squarefree.mpr hs)
  let ls := ddfLoop polyModPow a.1.natDegree 1 a.1 (polyModPow a.1 (X %ₘ a.1) p)
  simp only [jobsFor, List.map_map, Function.comp_def, Job.weight,
    List.map_subtype, List.unattach_attach]
  change ((ls.map (fun x => x.2 ^ a.2))).prod = _
  have E : (ls.map (fun x => x.2 ^ a.2)).prod = ((ls.map Prod.snd).prod)^a.2 := by
    induction ls with
    | nil => simp
    | cons hd tl ih => simp [ih,mul_pow]
  exact E.trans (congrArg (· ^ a.2) ds.product_eq)

/-- Feed already emitted squarefree records directly into the degree
jobs. No squarefree procedure is called on this interface. -/
noncomputable def jobsFromRecords (rs : List ((ZMod p)[X] × ℕ))
    (spec : ∀ a ∈ rs, a.1.Monic ∧ Squarefree a.1 ∧ 0 < a.2) : List (Job p) :=
  rs.attach.flatMap fun a => jobsFor a.val
    (spec a.val a.property).1 (spec a.val a.property).2.1 (spec a.val a.property).2.2

theorem jobsFromRecords_product (rs : List ((ZMod p)[X] × ℕ))
    (spec : ∀ a ∈ rs, a.1.Monic ∧ Squarefree a.1 ∧ 0 < a.2) :
    ((jobsFromRecords rs spec).map Job.weight).prod = (rs.map (fun a => a.1^a.2)).prod := by
  let fiber : {a // a ∈ rs} → List (Job p) := fun a => jobsFor a.val
    (spec a.val a.property).1 (spec a.val a.property).2.1 (spec a.val a.property).2.2
  have H (xs : List {a // a ∈ rs}) :
      ((xs.flatMap fiber).map Job.weight).prod = (xs.map (fun a => a.val.1^a.val.2)).prod := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
      rw [ih, show ((fiber a).map Job.weight).prod = a.val.1^a.val.2 from jobsFor_product _ _ _ _]
  simpa only [jobsFromRecords,List.map_subtype,List.unattach_attach,fiber] using H rs.attach

noncomputable def jobs (h : (ZMod p)[X]) (hm : h.Monic) : List (Job p) :=
  let sf := squarefreeDecompose p h hm
  jobsFromRecords sf.factors fun a ha =>
    ⟨(sf.factor_spec a ha).1, (sf.factor_spec a ha).2.2.1, (sf.factor_spec a ha).2.2.2⟩

theorem jobs_product (h : (ZMod p)[X]) (hm : h.Monic) :
    ((jobs h hm).map Job.weight).prod = h := by
  let sf := squarefreeDecompose p h hm
  let spec : ∀ a ∈ sf.factors, a.1.Monic ∧ Squarefree a.1 ∧ 0 < a.2 := fun a ha =>
    ⟨(sf.factor_spec a ha).1, (sf.factor_spec a ha).2.2.1, (sf.factor_spec a ha).2.2.2⟩
  exact (jobsFromRecords_product sf.factors spec).trans sf.reconstruct


theorem degree_monic_mul_leading_inv {f : (ZMod p)[X]} (hf : f ≠ 0) :
    (f * C f.leadingCoeff⁻¹).natDegree = f.natDegree := by
  rw [natDegree_mul (by exact hf) (C_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf))), natDegree_C,
    add_zero]

/-- The ceiling of sqrt(p/t), computed using the integer square root of
ceil(p/t)-1. The +1 also provides a positive width on unused inputs. -/
def scalarStride (p t : ℕ) : ℕ := Nat.sqrt ((p-1)/t) + 1

theorem scalarStride_bounds (p t : ℕ) (hp : 0 < p) (ht : 0 < t) :
    (scalarStride p t - 1)^2*t < p ∧ p ≤ (scalarStride p t)^2*t := by
  have H := (Nat.le_div_iff_mul_le ht).mp (Nat.sqrt_le' ((p-1)/t))
  have U : p-1 < (Nat.sqrt ((p-1)/t)+1)^2*t := by
    simpa only [Nat.succ_eq_add_one] using
      (Nat.div_lt_iff_lt_mul ht).mp (Nat.lt_succ_sqrt' ((p-1)/t))
  unfold scalarStride
  simp only [Nat.add_sub_cancel]
  exact ⟨by omega,by omega⟩

example : scalarStride 11 2 = 3 := by
  change Nat.sqrt 5 + 1 = 3
  have H : 2 = Nat.sqrt 5 := (Nat.eq_sqrt').mpr (by decide)
  rw [← H]

noncomputable def scalarShiftProduct (l : (ZMod p)[X]) (k : ℕ) : (ZMod p)[X] :=
  ∏ j ∈ Finset.range k, l.comp (X + C (j : ZMod p))

/-- The shared small-characteristic search. Only complete blocks before p
are output; a wrapped hit can only cause extra candidates to be checked. -/
noncomputable def scalarBlockRoots (l : (ZMod p)[X]) : List (ZMod p) :=
  if l.natDegree = p then fullScalarCandidates p
  else
    let k := scalarStride p l.natDegree
    let R := scalarShiftProduct l k
    let blocks := (List.range (p/k+1)).filter (fun i =>
      decide (i*k < p ∧ R.IsRoot ((i*k : ℕ) : ZMod p)))
    let candidates := blocks.flatMap (fun i => (List.range k).map (fun j => i*k+j))
    List.map (fun (a : ℕ) => (a : ZMod p))
      (List.filter (fun a : ℕ => decide (a < p ∧ l.IsRoot (a : ZMod p))) candidates)

theorem scalarBlockRoots_correct : RetainedRootContract (scalarBlockRoots (p := p)) := by
  intro l hm hd ht x
  by_cases hfull : l.natDegree = p
  · have hXP : (X^p-X : (ZMod p)[X]).natDegree = p :=
      natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt
    have hmXP : (X^p-X : (ZMod p)[X]).Monic :=
      monic_X_pow_sub (by simpa using (Fact.out : p.Prime).one_lt)
    have he : l = (X^p-X : (ZMod p)[X]) :=
      (eq_of_monic_of_dvd_of_natDegree_le hm hmXP hd (by rw [hXP,hfull])).symm
    simp only [scalarBlockRoots,hfull,ite_true]
    exact ⟨fun _ => by rw [he]; simp [IsRoot.def, ZMod.pow_card], fun _ => fullScalarCandidates_mem x⟩
  · simp only [scalarBlockRoots,hfull,ite_false,List.mem_map,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨a,⟨_,_,ha⟩,rfl⟩
      exact ha
    · intro hx
      let k := scalarStride p l.natDegree
      let i := x.val/k
      let j := x.val%k
      have hk : 0 < k := Nat.succ_pos _
      have hleg := ZMod.val_lt x
      have hij : i*k + j = x.val := by
        simpa [i,j,Nat.mul_comm,add_comm] using Nat.mod_add_div x.val k
      have hj : j < k := Nat.mod_lt _ hk
      have hip : i*k < p := by omega
      have hir : i < p/k+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hleg.le)
      have hcast : ((i*k : ℕ) : ZMod p) + (j : ZMod p) = x := by rw [← Nat.cast_add,hij,ZMod.natCast_zmod_val]
      have hR : (scalarShiftProduct l k).IsRoot ((i*k : ℕ) : ZMod p) := by
        rw [IsRoot.def,scalarShiftProduct,eval_prod]
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hj)
        rw [eval_comp,eval_add,eval_X,eval_C,hcast]
        exact hx
      refine ⟨x.val,⟨?_,hleg,by simpa using hx⟩,ZMod.natCast_zmod_val x⟩
      apply List.mem_flatMap.mpr
      refine ⟨i,?_,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,hij⟩⟩
      exact List.mem_filter.mpr ⟨List.mem_range.mpr hir,(decide_eq_true_eq.mpr ⟨hip,hR⟩)⟩

noncomputable def Job.orbitCoeff (J : Job p) (j : ℕ) : (ZMod p)[X] :=
  AdjoinRoot.modByMonicHom J.monic ((poolingOrbit J.h J.d).coeff j)

noncomputable def Job.den (J : Job p) : (ZMod p)[X] :=
  AdjoinRoot.modByMonicHom J.monic (poolingOrbitDen J.h J.d)

noncomputable def Job.theta (J : Job p) : (ZMod p)[X] :=
  (X^(J.d-1) * extendedPivotInverse J.h J.den) %ₘ J.h

theorem Job.orbitCoeff_mk (J : Job p) (j : ℕ) :
    AdjoinRoot.mk J.h (J.orbitCoeff j) = (poolingOrbit J.h J.d).coeff j :=
  AdjoinRoot.mk_leftInverse J.monic _

theorem Job.theta_mk (J : Job p) :
    AdjoinRoot.mk J.h J.theta * poolingOrbitDen J.h J.d = AdjoinRoot.root J.h^(J.d-1) := by
  let h := J.h
  let a := J.den
  let den := poolingOrbitDen h J.d
  have ha : AdjoinRoot.mk h a = den := AdjoinRoot.mk_leftInverse J.monic _
  have hu : IsUnit den := poolingOrbit_den_isUnit h J.monic J.d (fun g _ => J.degree g)
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨v,hv⟩ := AdjoinRoot.mk_surjective y
  have H : h ∣ a*v-1 := AdjoinRoot.mk_eq_mk.mp (by rw [map_mul,ha,hv,hy,map_one])
  let G := EuclideanDomain.gcd h a
  have hG : normalize G = 1 := normalize_eq_one.mpr (isUnit_iff_dvd_one.mpr
    ((dvd_sub_right (dvd_mul_of_dvd_left (EuclideanDomain.gcd_dvd_right h a) v)).mp
      ((EuclideanDomain.gcd_dvd_left h a).trans H)))
  let q := extendedPivotInverse h a
  have hinv : (a*q-1)%ₘ h = 0 := extendedPivotInverse_valid h a J.monic hG
  have hm : AdjoinRoot.mk h a * AdjoinRoot.mk h q = 1 := by
    rw [← map_mul, ← map_one (AdjoinRoot.mk h)]
    exact AdjoinRoot.mk_eq_mk.mpr ((modByMonic_eq_zero_iff_dvd J.monic).mp hinv)
  change AdjoinRoot.mk h ((X^(J.d-1)*q)%ₘ h) * den = _
  rw [AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _), map_mul, map_pow, AdjoinRoot.mk_X,
    mul_assoc, ← ha, mul_comm (AdjoinRoot.mk h q), hm, mul_one]

def Job.count (J : Job p) : ℕ := J.h.natDegree / J.d

noncomputable def Job.moment (J : Job p) (k j : ℕ) : ZMod p :=
  poolingBlockMoment J.h J.theta (J.orbitCoeff k) j

/-- Only the proof gets factor/splitting-field certificates. Data in the
small driver come from orbit coefficient representatives and exact Bezout. -/
theorem Job.poolingData (J : Job p) :
    ∃ q : Finset (ZMod p)[X], q.card = J.count ∧ (J.h = ∏ f ∈ q, f) ∧
      (∀ f ∈ q, f.Monic ∧ Irreducible f ∧ f.natDegree = J.d) ∧
      (∀ f ∈ q, ∀ k, f ∣ J.orbitCoeff k - C (f.coeff k)) ∧
      (∀ k j, J.moment k j = poolingPowerSum (fun f : q => (f : (ZMod p)[X]).coeff k) j) := by
  classical
  obtain ⟨q,nodes,hne,hcount,hfac,hf,hnodes,hdisj,hsplit⟩ :=
    pooling_block_split_certificate J.h J.monic J.sep.squarefree J.pos (fun f _ => J.degree f)
  let F (i : q) : (ZMod p)[X] := i.val
  let φ : ZMod p →+* J.h.SplittingField := algebraMap _ _
  have hproduct : J.h = ∏ f ∈ q, f := hfac.trans (Finset.prod_attach q id)
  have hc : q.card = J.count := by
    dsimp [Job.count]
    rw [hcount,Fintype.card_coe,Nat.mul_div_cancel _ J.dpos]
  have hdiv (i : q) : F i ∣ J.h := by
    rw [hproduct]
    exact Finset.dvd_prod_of_mem id i.property
  have hblock : J.h.map φ = poolingNodal (Finset.univ.disjiUnion nodes hdisj) := by
    have Em := congrArg (Polynomial.map φ) hfac
    rw [Em, Polynomial.map_prod, poolingNodal, Finset.prod_disjiUnion]
    exact Finset.prod_congr rfl fun i _ => hsplit i
  have H (k : ℕ) (i : q) (x : J.h.SplittingField) (hx : x ∈ nodes i) :=
    poolingOrbit_representative_contracts φ J.h (F i) J.theta (J.orbitCoeff k) (hf i).1
      (hf i).2.1 (hdiv i) (nodes i) (hsplit i) k hx
      (by rw [(hf i).2.2]; exact J.theta_mk) (by rw [(hf i).2.2]; exact J.orbitCoeff_mk k)
  refine ⟨q,hc,hproduct,fun f hf' => hf ⟨f,hf'⟩, ?_, ?_⟩
  · intro f hq' k
    let i : q := ⟨f,hq'⟩
    let _ : Fact (Irreducible f) := ⟨(hf i).2.1⟩
    let x := AdjoinRoot.root f
    have hx : f.eval₂ (AdjoinRoot.of f) x = 0 := AdjoinRoot.eval₂_root f
    have hh : J.h.eval₂ (AdjoinRoot.of f) x = 0 := by
      obtain ⟨q',hq'⟩ := hdiv i
      rw [hq',eval₂_mul,hx,zero_mul]
    have E := (poolingOrbit_den_coeff_specialize (AdjoinRoot.of f) J.h f
      (hf i).1 (hf i).2.1 (hdiv i) x hx hh).2 k
    rw [(hf i).2.2, ← J.orbitCoeff_mk k, AdjoinRoot.lift_mk] at E
    have Hmk : Polynomial.eval₂RingHom (AdjoinRoot.of f) (AdjoinRoot.root f) = AdjoinRoot.mk f := by
      apply Polynomial.ringHom_ext
      · intro a
        simp [AdjoinRoot.mk_C]
      · simp [AdjoinRoot.mk_X]
    have E' : Polynomial.eval₂RingHom (AdjoinRoot.of f) (AdjoinRoot.root f) (J.orbitCoeff k) =
        AdjoinRoot.of f (f.coeff k) := E
    rw [Hmk, ← AdjoinRoot.mk_C] at E'
    exact AdjoinRoot.mk_eq_mk.mp E'
  · intro k j
    let _ : Nonempty q := ⟨⟨hne.choose,hne.choose_spec⟩⟩
    exact pooling_weighted_moment φ Finset.univ Finset.univ_nonempty nodes hdisj
      (fun i _ => hnodes i) J.h J.theta (J.orbitCoeff k) J.monic hblock
      (fun i => (F i).coeff k) (fun i _ x hx => (H k i x hx).1)
        (fun i _ x hx => (H k i x hx).2) j

/-- Compute one pooled polynomial and one ordered root list for the
whole job family, before exposing the per-block recovery closure. -/
noncomputable def solveSmallJobs (ws : List (Job p)) :
    ∀ i : Fin ws.length, CertifiedLeaves (ws.get i).h := by
  let J := ws.get
  let b := fun i => (J i).count
  let d := fun i => (J i).d
  let h := fun i => (J i).h
  let g := fun i k => (J i).orbitCoeff k
  let S := fun k : Fin ws.length × ℕ => (J k.1).moment k.2
  let slots : Finset (Fin ws.length × ℕ) :=
    Finset.univ.biUnion (fun i => (Finset.range (d i)).image (fun j => (i,j)))
  let active := retainedSearchSlots p b slots
  let P := retainedPooledPolynomial b S slots
  let roots := retainedPooledRoots scalarBlockRoots P
  let candidates := pooledSlotCandidates active (retainedSlotPolynomial b S) roots
  intro i
  let leaves := DeterministicPolynomialFactorization.refineAll (h i)
    ((List.range (d i)).map (fun j => (g i j, candidates (i,j))))
  let out := (leaves.filter (fun f => decide (f ≠ 1))).toFinset
  refine certifiedOfExactPool (h i) (J i).monic (J i).sep.squarefree out ?_
  choose q hq hprod hfac hvals hmoms using (fun i : Fin ws.length => (J i).poolingData)
  have hslots (i : Fin ws.length) (_ : b i < p) (j : ℕ) (hj : j < d i) :
      (i,j) ∈ slots := by
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨j,Finset.mem_range.mpr hj,rfl⟩⟩
  exact retained_factor_set_exact b d h q slots S g hq hprod hfac
    (fun i f hf j _ => hvals i f hf j) hslots
    (fun k _ _ j _ _ => hmoms k.1 k.2 j)
    scalarBlockRoots scalarBlockRoots_correct i

theorem jobs_degree_le (h : (ZMod p)[X]) (hm : h.Monic) (i : Fin (jobs h hm).length) :
    ((jobs h hm).get i).h.natDegree ≤ h.natDegree := by
  let ws := jobs h hm
  let j := ws.get i
  have hd : j.weight ∣ (ws.map Job.weight).prod := List.dvd_prod
    (List.mem_map.mpr ⟨j,List.get_mem ws i,rfl⟩)
  have hh : j.h ∣ h := (dvd_pow_self _ (Nat.ne_of_gt j.multpos)).trans
    ((jobs_product h hm) ▸ hd)
  exact Polynomial.natDegree_le_of_dvd hh hm.ne_zero

theorem Job.canonicalLength_le (J : Job p) :
    (canonicalFactors J.h).length ≤ J.h.natDegree := by
  let L := canonicalFactors J.h
  have hspec := canonicalFactors_spec J.h J.monic J.sep.squarefree
  have h : ∀ f ∈ L, 1 ≤ natDegree f := fun f hf =>
    ((hspec.2.2 f).mp hf).1.natDegree_pos
  have hsum : (L.map natDegree).sum = J.h.natDegree := by
    dsimp [L,canonicalFactors]
    have H := sum_natDegree_normalizedFactors J.h
    rw [← Multiset.coe_toList (normalizedFactors J.h)] at H
    exact H
  have Ho (as : List (ZMod p)[X]) (ha : ∀ f ∈ as, 1 ≤ natDegree f) :
      as.length ≤ (as.map natDegree).sum := by
    induction as with
    | nil => simp
    | cons a xs ih =>
      have hh := ha a List.mem_cons_self
      have hxs := ih (fun f hf => ha f (List.mem_cons_of_mem _ hf))
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega
  exact (Ho L h).trans_eq hsum

theorem large_cube_guard (C₀ p n b : ℕ) (hC : 1 ≤ C₀)
    (hlarge : small C₀ p n = false) (hb : b ≤ n) : b^3 < p := by
  have hthreshold : C₀ * (sizeB p n)^4 < p := by
    simpa [small] using hlarge
  have hB : n < sizeB p n := by
    have H := Nat.mul_le_mul_left (n+1) (show 1 ≤ Nat.clog 2 p+1 by omega)
    simp only [mul_one] at H
    unfold sizeB
    omega
  have hBpos : 0 < sizeB p n := by omega
  have ha : b^3 ≤ (sizeB p n)^3 := Nat.pow_le_pow_left (hb.trans hB.le) _
  have hz : (sizeB p n)^3 ≤ (sizeB p n)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hh := Nat.mul_le_mul_right ((sizeB p n)^4) hC
  simp only [one_mul] at hh
  exact (((ha.trans hz).trans hh).trans_lt hthreshold)

structure LargePreparation (p : ℕ) [Fact p.Prime] (Context : Type*)
    (splitter : BalancedSplitPort p Context) (C₀ : ℕ) where
  setup : (ZMod p)[X] → Context
  ready : ∀ (h : (ZMod p)[X]) (hm : h.Monic), 2 ≤ h.natDegree →
    small C₀ p h.natDegree = false →
    ∀ i : Fin (jobs h hm).length,
      let b := (canonicalFactors ((jobs h hm).get i).h).length
      1 < b → splitter.ready (setup h) b

noncomputable def solveLargeJob {Context : Type*} (splitter : BalancedSplitPort p Context)
    (c : Context) (J : Job p) (hN : J.h.natDegree < p)
    (hs : (canonicalFactors J.h).length^3 < p)
    (hr : 1 < (canonicalFactors J.h).length → splitter.ready c (canonicalFactors J.h).length) :
    CertifiedLeaves J.h := by
  let out := runFirstPassQuotientFL splitter c J.h J.pos J.d
  let leaves := (out.map Result.factors).getD []
  have same : out = runFirstPassFL splitter c J.h J.pos :=
    runFirstPassQuotientFL_eq splitter c J.h J.monic J.sep.squarefree J.pos hN J.d J.dpos
      (fun f _ hf hfdiv => J.degree f hf hfdiv)
  have H := runFirstPassFL_correct splitter c J.h J.monic J.sep.squarefree J.pos hs hr
  rw [← same] at H
  refine ⟨leaves, ?_, ?_⟩
  all_goals obtain ⟨r,hrun,_,_,hprod,_,hmem,_⟩ := H
  · simpa [leaves,hrun] using hprod
  · intro f hf
    have hh := (hmem f).mp (by simpa [leaves,hrun] using hf)
    exact ⟨hh.2.1,hh.1⟩

noncomputable def assembleJobs (h : (ZMod p)[X]) (hm : h.Monic)
    (solve : ∀ i : Fin (jobs h hm).length, CertifiedLeaves ((jobs h hm).get i).h) :
    CertifiedLeaves h := by
  let ws := jobs h hm
  let w := fun i : Fin ws.length => (ws.get i).weight
  have H : ((List.finRange ws.length).map w).prod = h := by
    rw [← List.ofFn_eq_map]
    have e : List.ofFn w = ws.map Job.weight := by
      exact (List.ofFn_getElem_eq_map ws Job.weight)
    rw [e,jobs_product h hm]
  exact H ▸ assembleCertified w (List.finRange ws.length)
    (fun i _ => (solve i).power (ws.get i).mult)

noncomputable def solveMonic {Context : Type*} (splitter : BalancedSplitPort p Context)
    (C₀ : ℕ) (hC : 1 ≤ C₀) (prep : LargePreparation p Context splitter C₀)
    (h : (ZMod p)[X]) (hm : h.Monic) : CertifiedLeaves h := by
  by_cases hz : h.natDegree = 0
  · have H := eq_one_of_monic_natDegree_zero hm hz
    exact ⟨[],H.symm,by simp⟩
  by_cases hone : h.natDegree = 1
  · exact ⟨[h],by simp,fun g hg => by
      have E := List.mem_singleton.mp hg
      exact E ▸ ⟨hm,irreducible_of_natDegree_eq_one hone⟩⟩
  let ws := jobs h hm
  by_cases hsmall : small C₀ p h.natDegree = true
  · exact assembleJobs h hm (solveSmallJobs ws)
  · have hlarge : small C₀ p h.natDegree = false := Bool.eq_false_iff.mpr hsmall
    have hn : 2 ≤ h.natDegree := by omega
    have hN : h.natDegree < p := by
      have E := large_cube_guard C₀ p h.natDegree h.natDegree hC hlarge le_rfl
      have H : h.natDegree^1 ≤ h.natDegree^3 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      rw [pow_one] at H
      exact H.trans_lt E
    let ctx := prep.setup h
    exact assembleJobs h hm (fun i =>
      let J := ws.get i
      have hcount : (canonicalFactors J.h).length ≤ h.natDegree :=
        J.canonicalLength_le.trans (jobs_degree_le h hm i)
      solveLargeJob splitter ctx J ((jobs_degree_le h hm i).trans_lt hN)
        (large_cube_guard C₀ p h.natDegree _ hC hlarge hcount)
        (fun hb => prep.ready h hm hn hlarge i hb))

noncomputable def factor {Context : Type*} (splitter : BalancedSplitPort p Context)
    (C₀ : ℕ) (hC : 1 ≤ C₀) (prep : LargePreparation p Context splitter C₀)
    (f : (ZMod p)[X]) : Option (PublicNonzeroOutput (ZMod p)) :=
  factorPublicComposed (solveMonic splitter C₀ hC prep) f

theorem factor_correct {Context : Type*} (splitter : BalancedSplitPort p Context)
    (C₀ : ℕ) (hC : 1 ≤ C₀) (prep : LargePreparation p Context splitter C₀)
    (f : (ZMod p)[X]) :
    (factor splitter C₀ hC prep f = none ↔ f = 0) ∧
    ∀ r, factor splitter C₀ hC prep f = some r →
      r.leading = f.leadingCoeff ∧ r.leading ≠ 0 ∧
      (∀ g, g ∈ r.factors ↔ 0 < r.multiplicity g) ∧
      (∀ g ∈ r.factors, g.Monic ∧ Irreducible g) ∧
      C r.leading * ∏ g ∈ r.factors, g ^ r.multiplicity g = f := by
  exact ⟨factorPublicComposed_zero_iff _ f,fun r h => factorPublicComposed_spec _ h⟩

/-- The arithmetic branch is indexed by the original input degree, not
by the size of any descendant job or by the field bitlength floor. -/
theorem normalized_cutoff_eq (C₀ : ℕ) {f : (ZMod p)[X]} (hf : f ≠ 0) :
    small C₀ p (f * C f.leadingCoeff⁻¹).natDegree = small C₀ p f.natDegree := by
  rw [degree_monic_mul_leading_inv hf]

theorem factor_constant {Context : Type*} (splitter : BalancedSplitPort p Context)
    (C₀ : ℕ) (hC : 1 ≤ C₀) (prep : LargePreparation p Context splitter C₀)
    (a : ZMod p) (ha : a ≠ 0) :
    factor splitter C₀ hC prep (C a) = some ⟨a,∅,fun _ => 0⟩ :=
  factorPublicComposed_constant _ a ha

theorem solveMonic_singleton {Context : Type*} (splitter : BalancedSplitPort p Context)
    (C₀ : ℕ) (hC : 1 ≤ C₀) (prep : LargePreparation p Context splitter C₀)
    (h : (ZMod p)[X]) (hm : h.Monic) (hone : h.natDegree = 1) :
    (solveMonic splitter C₀ hC prep h hm).leaves = [h] := by simp [solveMonic,hone]

theorem factor_exact_multiplicity {Context : Type*} (splitter : BalancedSplitPort p Context)
    (C₀ : ℕ) (hC : 1 ≤ C₀) (prep : LargePreparation p Context splitter C₀)
    {f : (ZMod p)[X]} {o : PublicNonzeroOutput (ZMod p)}
    (ho : factor splitter C₀ hC prep f = some o) (q : (ZMod p)[X]) :
    o.multiplicity q = (normalizedFactors f).count q := by
  obtain ⟨_, hnz, hs, hi, hprod⟩ := (factor_correct splitter C₀ hC prep f).2 o ho
  have hv : ValidFactorRecords (factorPublicRecords o) := by
    refine ⟨?_,?_⟩
    · simpa [factorPublicRecords,List.map_map,Function.comp_def] using o.factors.nodup_toList
    · intro a ha
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp ha
      have hg' := Finset.mem_toList.mp hg
      exact ⟨(hi _ hg').1,(hi _ hg').2,(hs _).mp hg'⟩
  have hp : C o.leading * factorRecordProduct (factorPublicRecords o) = f := by
    convert hprod using 2
    unfold factorPublicRecords factorRecordProduct
    rw [List.map_map, ← Finset.prod_map_val, ← Finset.coe_toList]
    rfl
  have hex := (factorRecord_reconstruction_exact f o.leading (factorPublicRecords o) hnz hv hp).2.2.2 q
  by_cases hq : q ∈ o.factors
  · exact ((hex (o.multiplicity q)).mp
      (List.mem_map.mpr ⟨q,Finset.mem_toList.mpr hq,rfl⟩)).2.symm
  · have hm : o.multiplicity q = 0 := Nat.eq_zero_of_not_pos fun h => hq ((hs q).mpr h)
    rw [hm,eq_comm]
    apply Nat.eq_zero_of_not_pos
    intro hn
    obtain ⟨g,hg,he⟩ := List.mem_map.mp ((hex _).mpr ⟨hn,rfl⟩)
    have hq' : g = q := congrArg Prod.fst he
    exact hq (hq' ▸ Finset.mem_toList.mp hg)

theorem factor_linear {Context : Type*} (splitter : BalancedSplitPort p Context)
    (C₀ : ℕ) (hC : 1 ≤ C₀) (prep : LargePreparation p Context splitter C₀)
    (f : (ZMod p)[X]) (hone : f.natDegree = 1) :
    let m := f * C f.leadingCoeff⁻¹
    factor splitter C₀ hC prep f =
      some ⟨f.leadingCoeff, {m}, fun g => if m = g then 1 else 0⟩ := by
  have hf : f ≠ 0 := by
    intro hz
    simp [hz] at hone
  have hm : (f * C f.leadingCoeff⁻¹).natDegree = 1 :=
    (degree_monic_mul_leading_inv hf).trans hone
  simp [factor,factorPublicComposed,hf,solveMonic_singleton splitter C₀ hC prep _ _ hm,
    List.count_cons]


end PrimeFieldFactorization.PublicDispatcher
