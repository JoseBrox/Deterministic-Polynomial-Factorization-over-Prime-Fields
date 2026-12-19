module
public import FactorizationAlgebra.NativeFrobeniusDiscovery
public import FactorizationAlgebra.FirstPassKernel

@[expose] public section

namespace PrimeFieldFactorization
open Polynomial
open scoped BigOperators

namespace NativeBerlekampCaller
open NativeFrobenius NativeKernel

variable {p : ℕ} [Fact p.Prime]

/-- Candidate arithmetic uses an explicit characteristic-polynomial backend.
This is semantic equality, not a division program or a bit-cost theorem. -/
structure CharpolyPort (p : ℕ) [Fact p.Prime] where
  run : {b : ℕ} → Matrix (Fin b) (Fin b) (ZMod p) → (ZMod p)[X]
  exact : ∀ {b} (M : Matrix (Fin b) (Fin b) (ZMod p)),
    b < p → run M = M.charpoly

/-- A reference semantics only. An executable Faddeev–LeVerrier
implementation must separately refine the port. -/
noncomputable def semanticCharpoly : CharpolyPort p :=
  ⟨fun M => M.charpoly, fun _ _ => rfl⟩

/-- The balanced split-polynomial stage receives the SAME fixed primary
setup on every reached subcall. Neither its program nor that setup is
constructed here. A proper factor alone does not satisfy this contract. -/
structure BalancedSplitPort (p : ℕ) [Fact p.Prime] (Context : Type*) where
  ready : Context → ℕ → Prop
  run : Context → (ZMod p)[X] → Option (List (ZMod p))
  on_reached : ∀ (c : Context) (F : (ZMod p)[X]),
    ready c F.natDegree → Odd p → 1 < F.natDegree → F.natDegree < p →
    F.Monic → F.Splits → F.Separable →
      ∃ xs, run c F = some xs ∧ xs.Nodup ∧ (∀ a, a ∈ xs ↔ F.IsRoot a)

noncomputable def nativeGcd (h v : (ZMod p)[X]) (a : ZMod p) : (ZMod p)[X] :=
  normalize (EuclideanDomain.gcd h (v - C a))

/-- A trace names the actual issued polynomial, selected native label,
and ordered splitter response. The singleton branch makes no split call. -/
structure SplitIssue (p : ℕ) where
  t : ℕ
  F : (ZMod p)[X]
  label : (ZMod p)[X]
  roots : List (ZMod p)

structure Result (p : ℕ) where
  factors : List (ZMod p)[X]
  issue : Option (SplitIssue p)

noncomputable def firstParameter (cp : CharpolyPort p) {b : ℕ}
    (M : ℕ → Matrix (Fin b) (Fin b) (ZMod p)) : Option ℕ :=
  firstCertifiedTest
    (fun t => normalize (EuclideanDomain.gcd (cp.run (M t)) (cp.run (M t)).derivative) = 1)
    (List.range (b^3+1))

theorem firstParameter_eq (cp : CharpolyPort p) {b : ℕ} (hb : b < p)
    (M : ℕ → Matrix (Fin b) (Fin b) (ZMod p)) :
    firstParameter cp M = berlekampFirstSplitParameter b M := by
  unfold firstParameter berlekampFirstSplitParameter
  simp only [cp.exact _ hb]

/-- This caller requires no witness factor or CRT coordinate at runtime.
The polynomial carrier and gcd are semantic, not dense tape implementations. -/
noncomputable def runOnTables {Context : Type*} (cp : CharpolyPort p)
    (splitter : BalancedSplitPort p Context) (c : Context) (h : (ZMod p)[X]) {b : ℕ}
    (A : Matrix (Fin h.natDegree) (Fin b) (ZMod p))
    (T : BerlekampCachedTables (ZMod p) b) : Option (Result p) :=
  if b = 0 then none
  else if b = 1 then some ⟨[h],none⟩
  else do
    let M := fun t : ℕ => evalBerlekampMomentTables T (t : ZMod p)
    let t ← firstParameter cp M
    let F := cp.run (M t)
    let v := berlekampNativeMomentLabel h A (t : ZMod p)
    let xs ← splitter.run c F
    pure ⟨xs.map (nativeGcd h v),some ⟨t,F,v,xs⟩⟩

noncomputable def run {Context : Type*} (cp : CharpolyPort p)
    (splitter : BalancedSplitPort p Context) (c : Context) (h : (ZMod p)[X])
    (hp : 0 < h.natDegree) : Option (Result p) := do
  let prepared ← prepare h.natDegree h.coeff hp
  runOnTables cp splitter c h (nativeBasisMatrix prepared.1) prepared.2

-- Mathematical guard; the code stores only the lightweight issue trace.
def ValidIssue {Context : Type*} (splitter : BalancedSplitPort p Context)
    (c : Context) (b : ℕ) (h : (ZMod p)[X]) (r : Result p) : Prop :=
  match r.issue with
  | none => b = 1 ∧ Irreducible h ∧ r.factors = [h]
  | some i =>
      1 < b ∧ i.t ≤ b^3 ∧ splitter.ready c i.F.natDegree ∧ Odd p ∧
      i.F.natDegree = b ∧ b < p ∧ i.F.Monic ∧ i.F.Splits ∧ i.F.Separable ∧
      splitter.run c i.F = some i.roots ∧ i.roots.Nodup ∧
      (∀ a, a ∈ i.roots ↔ i.F.IsRoot a) ∧ r.factors = i.roots.map (nativeGcd h i.label)

theorem orderedGcds_factor_perm {b : ℕ}
    (h v F : (ZMod p)[X]) (f : Fin b → (ZMod p)[X]) (w : Fin b → ZMod p)
    (hprod : (∏ j, f j) = h) (hfm : ∀ j, (f j).Monic)
    (hf : ∀ j, Irreducible (f j)) (hdist : Function.Injective f)
    (hw : Function.Injective w)
    (hval : ∀ j, AdjoinRoot.mk (f j) v = AdjoinRoot.of (f j) (w j))
    (hroot : ∀ a, F.IsRoot a ↔ ∃! j, w j = a ∧ nativeGcd h v a = f j)
    (xs : List (ZMod p)) (hx : xs.Nodup) (hxs : ∀ a, a ∈ xs ↔ F.IsRoot a) :
    (xs.map (nativeGcd h v)).Perm ((List.finRange b).map f) := by
  have hdvd (j : Fin b) : f j ∣ v - C (w j) :=
    AdjoinRoot.mk_eq_mk.mp ((hval j).trans (AdjoinRoot.mk_C _).symm)
  have hg (j : Fin b) : nativeGcd h v (w j) = f j :=
    berlekamp_recover_component h v f w hprod.symm hfm hf hdvd hw j
  have hwroot (j : Fin b) : F.IsRoot (w j) :=
    (hroot _).mpr ⟨j, ⟨rfl,hg j⟩, fun k hk => hw hk.1⟩
  have hmap (a : ZMod p) (ha : a ∈ xs) :
      ∃ j, w j = a ∧ nativeGcd h v a = f j :=
    ((hroot a).mp ((hxs a).mp ha)).exists
  have hnd : (xs.map (nativeGcd h v)).Nodup := by
    refine hx.map_on (fun a ha d hd E => ?_)
    obtain ⟨j,hj,hgj⟩ := hmap a ha
    obtain ⟨k,hk,hgk⟩ := hmap d hd
    exact hj.symm.trans ((congrArg w (hdist (hgj.symm.trans (E.trans hgk)))).trans hk)
  apply (List.perm_ext_iff_of_nodup hnd ((List.nodup_finRange b).map hdist)).mpr
  intro g
  constructor
  · intro hm
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
    obtain ⟨j,_,hj⟩ := hmap a ha
    exact List.mem_map.mpr ⟨j,List.mem_finRange j,hj.symm⟩
  · intro hm
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨w j, (hxs _).mpr (hwroot j), hg j⟩

theorem singleton_ref {b : ℕ} (h : (ZMod p)[X]) (f : Fin b → (ZMod p)[X])
    (hb : b = 1) (he : (∏ j, f j) = h) (hf : ∀ j, Irreducible (f j)) :
    Irreducible h ∧ ((List.finRange b).map f) = [h] := by
  subst b
  rw [Fin.prod_univ_one] at he
  exact ⟨he ▸ hf 0, by simpa [List.finRange] using congrArg (fun g => [g]) he⟩

omit [Fact p.Prime] in
theorem dimension_lt_prime {b : ℕ} (hb : 0 < b) (hs : b^3 < p) : b < p := by
  have H : b ≤ b^3 := by
    calc
      b = b * 1 := (mul_one b).symm
      _ ≤ b * b^2 := Nat.mul_le_mul_left b (Nat.succ_le_of_lt (pow_pos hb 2))
      _ = b^3 := by ring
  exact H.trans_lt hs

/-- At every reached candidate, scalar t has not wrapped and each
source division index k=1,...,b is nonzero. This is a guard, not a proof
of the Faddeev–LeVerrier recurrence or of arithmetic complexity. -/
theorem candidate_guards {b t : ℕ} (hb : 0 < b) (hs : b^3 < p) (ht : t ≤ b^3) :
    t < p ∧ ∀ k : ℕ, 0 < k → k ≤ b → (k : ZMod p) ≠ 0 := by
  refine ⟨ht.trans_lt hs, fun k hk hkb hz => ?_⟩
  have hkp : k < p := hkb.trans_lt (dimension_lt_prime hb hs)
  rw [ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hkp] at hz
  omega

/-- Full semantic caller guarantee for any actual cached native table.
The only external mathematical ports are exact characteristic polynomial
arithmetic and balanced complete roots on the declared reachable domain. -/
theorem run_table_correct {Context : Type*} (cp : CharpolyPort p)
    (splitter : BalancedSplitPort p Context) (c : Context) (h : (ZMod p)[X])
    (hm : h.Monic) (hp : 0 < h.natDegree) {b : ℕ}
    (hb : 0 < b) (hsmall : b^3 < p) (hready : 1 < b → splitter.ready c b)
    (N : letI := berlekampQuotientCharP p h hm hp
      Module.Basis (Fin b) (ZMod p) (berlekampKernel (A := AdjoinRoot h) p))
    (A : Matrix (Fin h.natDegree) (Fin b) (ZMod p))
    (hbind : ∀ j, berlekampNativeVec h (fun i => A i j) = (N j : AdjoinRoot h))
    (ρ : Fin b → Fin h.natDegree) (J : Matrix (Fin b) (Fin b) (ZMod p))
    (hJ : J * pivotMinor A ρ = 1)
    (f : Fin b → (ZMod p)[X]) (hprod : (∏ i, f i) = h)
    (hfm : ∀ i, (f i).Monic) (hf : ∀ i, Irreducible (f i)) (hdist : Function.Injective f) :
    let T := buildBerlekampMomentTables h.coeff A ρ J
    let M := fun t : ℕ => evalBerlekampMomentTables T (t : ZMod p)
    ∃ r, runOnTables cp splitter c h A T = some r ∧ ValidIssue splitter c b h r ∧
      r.factors.Perm ((List.finRange b).map f) ∧
      (∀ i, r.issue = some i →
        firstParameter cp M = some i.t ∧ i.F = cp.run (M i.t) ∧
        i.label = berlekampNativeMomentLabel h A (i.t : ZMod p)) := by
  let T := buildBerlekampMomentTables h.coeff A ρ J
  let M := fun t : ℕ => evalBerlekampMomentTables T (t : ZMod p)
  have h0 : b ≠ 0 := Nat.ne_of_gt hb
  by_cases hb1 : b = 1
  · have H := singleton_ref h f hb1 hprod hf
    let r : Result p := ⟨[h],none⟩
    refine ⟨r,?_,⟨hb1,H.1,rfl⟩,?_,?_⟩
    · simp [runOnTables, r, hb1]
    · rw [H.2]
    · intro i hi
      simp [r] at hi
  · have hmany : 1 < b := by omega
    have hbp : b < p := dimension_lt_prime hb hsmall
    have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    obtain ⟨t,ht,htbound,hsplit,hsep,w,hw,hvals,hroot⟩ :=
      berlekampNativeMoment_selection_and_recovery p hb hsmall h hm hp f hprod hfm hf
        hdist N A hbind ρ J hJ
    let F := cp.run (M t)
    let v := berlekampNativeMomentLabel h A (t : ZMod p)
    have hcp : F = (M t).charpoly := cp.exact _ hbp
    have ht' : firstParameter cp M = some t :=
      (firstParameter_eq cp hbp M).trans ht
    have hdeg : F.natDegree = b := by rw [hcp, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have hmF : F.Monic := hcp ▸ Matrix.charpoly_monic (M t)
    have hsF : F.Splits := hcp ▸ hsplit
    have hsepF : F.Separable := hcp ▸ hsep
    have hrF : splitter.ready c F.natDegree := hdeg ▸ hready hmany
    obtain ⟨xs,hcall,hnd,hxr⟩ :=
      splitter.on_reached c F hrF hodd (hdeg ▸ hmany) (hdeg ▸ hbp) hmF hsF hsepF
    let r : Result p := ⟨xs.map (nativeGcd h v),some ⟨t,F,v,xs⟩⟩
    refine ⟨r,?_,⟨hmany,htbound,hrF,hodd,hdeg,hbp,hmF,hsF,hsepF,hcall,hnd,hxr,rfl⟩,?_,?_⟩
    · simp [runOnTables, r, h0, hb1, M, T, F, v] at ht' hcall ⊢
      rw [ht']
      simp [hcall]
    · exact orderedGcds_factor_perm h v F f w hprod hfm hf hdist hw hvals
        (fun a => hcp ▸ hroot a) xs hnd hxr
    · intro i hi
      have hi' : (⟨t,F,v,xs⟩ : SplitIssue p) = i := Option.some.inj hi
      subst i
      exact ⟨ht',rfl,rfl⟩

/-- Full semantic caller guarantee after checked represented discovery.
The only external mathematical ports are exact characteristic polynomial
arithmetic and balanced complete roots on the declared reachable domain. -/
theorem run_after_discovery_correct {Context : Type*} (cp : CharpolyPort p)
    (splitter : BalancedSplitPort p Context) (c : Context) (h : (ZMod p)[X])
    (hm : h.Monic) (hp : 0 < h.natDegree)
    (o : DiscoveredKernel (ZMod p) h.natDegree)
    (ok : discover (p := p) h.natDegree h.coeff hp = some o)
    (hb : 0 < h.natDegree-o.pivots) (hsmall : (h.natDegree-o.pivots)^3 < p)
    (hready : 1 < h.natDegree-o.pivots → splitter.ready c (h.natDegree-o.pivots))
    (f : Fin (h.natDegree-o.pivots) → (ZMod p)[X]) (hprod : (∏ i, f i) = h)
    (hfm : ∀ i, (f i).Monic) (hf : ∀ i, Irreducible (f i)) (hdist : Function.Injective f) :
    let b := h.natDegree-o.pivots
    let T := precompute h.coeff o
    let M := fun t : ℕ => evalBerlekampMomentTables T (t : ZMod p)
    ∃ r, run cp splitter c h hp = some r ∧ ValidIssue splitter c b h r ∧
      r.factors.Perm ((List.finRange b).map f) ∧
      (∀ i, r.issue = some i →
        firstParameter cp M = some i.t ∧ i.F = cp.run (M i.t) ∧
        i.label = berlekampNativeMomentLabel h (nativeBasisMatrix o) (i.t : ZMod p)) := by
  let _ := berlekampQuotientCharP p h hm hp
  obtain ⟨N,hbind,hρ⟩ := discover_native_basis p h hm hp o ok
  have hJ : (1 : Matrix _ _ (ZMod p)) * pivotMinor (nativeBasisMatrix o)
      (fun k => o.colMap (.inr k)) = 1 := by rw [one_mul,hρ]
  obtain ⟨r,hr,hgood,hperm,htrace⟩ := run_table_correct cp splitter c h hm hp hb hsmall hready
    N (nativeBasisMatrix o) hbind _ 1 hJ f hprod hfm hf hdist
  exact ⟨r, by simpa [run, prepare_of_discover _ _ _ _ ok, precompute] using hr,
    hgood,hperm,htrace⟩

theorem result_reconstructs {b : ℕ} (h : (ZMod p)[X]) (f : Fin b → (ZMod p)[X])
    (hprod : (∏ i, f i) = h) (hm : ∀ i, (f i).Monic)
    (hf : ∀ i, Irreducible (f i)) (hdist : Function.Injective f)
    (r : Result p) (hr : r.factors.Perm ((List.finRange b).map f)) :
    r.factors.prod = h ∧ r.factors.length = b ∧ r.factors.Nodup ∧
      ∀ g ∈ r.factors, g.Monic ∧ Irreducible g := by
  refine ⟨?_, ?_, hr.nodup_iff.mpr ((List.nodup_finRange b).map hdist),?_⟩
  · rw [hr.prod_eq, ← List.ofFn_eq_map, List.prod_ofFn, hprod]
  · simpa using hr.length_eq
  · intro g hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp (hr.mem_iff.mp hg)
    exact ⟨hm j,hf j⟩

def firstPassMatrix {d : ℕ} (o : FirstPassKernel (ZMod p) d) :
    Matrix (Fin d) (Fin (d-o.pivots)) (ZMod p) :=
  Matrix.of fun i j => o.nativeColumn j i

def firstPassMinor {d : ℕ} (o : FirstPassKernel (ZMod p) d) :
    Fin (d-o.pivots) → Fin d := fun k => o.colMap (.inr k)

/-- Adapt the total emitter's own native columns, not a relabelled
old discovery packet or a supplied semantic basis. -/
theorem firstPass_basis (h : (ZMod p)[X]) (hm : h.Monic) (hp : 0 < h.natDegree)
    (o : FirstPassKernel (ZMod p) h.natDegree)
    (ok : buildFirstPassKernel (matrix h.natDegree h.coeff p) hp = some o) :
    letI := berlekampQuotientCharP p h hm hp
    ∃ B : Module.Basis (Fin (h.natDegree-o.pivots)) (ZMod p)
        (berlekampKernel (A := AdjoinRoot h) p),
      (∀ j, berlekampNativeVec h (fun i => firstPassMatrix o i j) = (B j : AdjoinRoot h)) ∧
      pivotMinor (firstPassMatrix o) (firstPassMinor o) = 1 := by
  classical
  let _ := berlekampQuotientCharP p h hm hp
  let A := firstPassMatrix o
  let F := matrix h.natDegree h.coeff p
  let b := h.natDegree-o.pivots
  let T := berlekampKernel (A := AdjoinRoot h) p
  obtain ⟨_,hc,hfree,_⟩ := buildFirstPassKernel_exact F hp o ok
  have E (c : Fin b → ZMod p) : A.mulVec c = ∑ j, c j • o.nativeColumn j := by
    funext i
    simp [b, A, firstPassMatrix, Matrix.mulVec_apply, Matrix.row, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm]
  have hminor : pivotMinor A (firstPassMinor o) = 1 := by
    ext i j
    change o.nativeColumn j (o.colMap (.inr i)) = _
    rw [FirstPassKernel.nativeColumn_slot o hc, hfree, Matrix.one_apply]
  have hf (c : Fin b → ZMod p) (k : Fin b) :
      A.mulVec c (firstPassMinor o k) = c k := by
    have H := congrFun (Matrix.one_mulVec c) k
    rw [← hminor] at H
    exact H
  have hclosed (c : Fin b → ZMod p) :
      berlekampNativeVec h (A.mulVec c) ∈ T := by
    have hh : F.mulVec (A.mulVec c) = 0 := by
      refine (buildFirstPassKernel_native_exact F hp o ok _).mpr ⟨c,E c,fun d hd => ?_⟩
      have H := (E d).trans hd.symm
      funext k
      simpa only [hf] using congrFun H (firstPassMinor o k)
    change berlekampNativeVec h (A.mulVec c) ∈ (berlekampKernel p : Submodule _ _)
    rw [berlekampKernel_eq_fixed]
    exact (matrix_ker_iff p h hm hp _).mp hh
  let L : (Fin b → ZMod p) →ₗ[ZMod p] T :=
    ((berlekampNativeVec h).comp A.mulVecLin).codRestrict T (fun c => hclosed c)
  have hL (c : Fin b → ZMod p) :
      (L c : AdjoinRoot h) = berlekampNativeVec h (A.mulVec c) := by
    change berlekampNativeVec h (A.mulVecLin c) = _
    rw [Matrix.mulVecLin_apply]
  have hbij : Function.Bijective L := by
    constructor
    · intro c d hcd
      have H := congrArg (fun z : T => (z : AdjoinRoot h)) hcd
      rw [hL, hL] at H
      have HH := vec_injective p h hm H
      funext k
      simpa only [hf] using congrFun HH (firstPassMinor o k)
    · intro z
      obtain ⟨x,hx⟩ := vec_surjective p h hm (z : AdjoinRoot h)
      have hxf : F.mulVec x = 0 := by
        apply (matrix_ker_iff p h hm hp x).mpr
        rw [hx]
        change (z : AdjoinRoot h) ∈ (berlekampFixed p).toSubmodule
        rw [← berlekampKernel_eq_fixed]
        exact z.property
      obtain ⟨c,he,_⟩ := (buildFirstPassKernel_native_exact F hp o ok x).mp hxf
      refine ⟨c, Subtype.ext ?_⟩
      rw [hL, ← hx, E, ← he]
  let e := LinearEquiv.ofBijective L hbij
  let B := Module.Basis.ofEquivFun e.symm
  refine ⟨B,fun j => ?_,hminor⟩
  have hB : B j = e (Pi.single j 1) := by simp [B, Module.Basis.coe_ofEquivFun]
  rw [hB]
  change _ = (L (Pi.single j 1) : AdjoinRoot h)
  rw [hL]
  congr 1
  funext i
  simp [A, Matrix.mulVec_apply, Matrix.row, dotProduct, Pi.single_apply]

noncomputable def runFirstPass {Context : Type*} (cp : CharpolyPort p)
    (splitter : BalancedSplitPort p Context) (c : Context) (h : (ZMod p)[X])
    (hp : 0 < h.natDegree) : Option (Result p) := do
  let o ← buildFirstPassKernel (matrix h.natDegree h.coeff p) hp
  let A := firstPassMatrix o
  let T := buildBerlekampMomentTables h.coeff A (firstPassMinor o) 1
  runOnTables cp splitter c h A T

/-- Proof-only factor list. No part of runFirstPass evaluates this list. -/
noncomputable def canonicalFactors (h : (ZMod p)[X]) : List (ZMod p)[X] :=
  (UniqueFactorizationMonoid.normalizedFactors h).toList

theorem canonicalFactors_spec (h : (ZMod p)[X]) (hm : h.Monic) (hs : Squarefree h) :
    let L := canonicalFactors h
    L.prod = h ∧ L.Nodup ∧ ∀ g, g ∈ L ↔ Irreducible g ∧ g.Monic ∧ g ∣ h := by
  let L := canonicalFactors h
  have H := leadingCoeff_mul_prod_normalizedFactors h
  rw [hm.leadingCoeff, map_one, one_mul] at H
  refine ⟨(Multiset.prod_toList _).trans H, ?_, ?_⟩
  · have HN := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hm.ne_zero).mp hs
    exact Multiset.coe_nodup.mp (by simpa only [L,canonicalFactors,Multiset.coe_toList] using HN)
  · intro g
    simp only [canonicalFactors,Multiset.mem_toList]
    exact Polynomial.mem_normalizedFactors_iff hm.ne_zero

/-- Total input-matrix discovery removed from the premises. A positive
monic square-free input plus the source's p>b^3 and setup hypotheses
suffices for the semantic caller. The two explicit downstream ports
still must be refined independently. -/
theorem runFirstPass_correct {Context : Type*} (cp : CharpolyPort p)
    (splitter : BalancedSplitPort p Context) (c : Context) (h : (ZMod p)[X])
    (hm : h.Monic) (hs : Squarefree h) (hp : 0 < h.natDegree)
    (hsmall : (canonicalFactors h).length^3 < p)
    (hready : 1 < (canonicalFactors h).length → splitter.ready c (canonicalFactors h).length) :
    ∃ r, runFirstPass cp splitter c h hp = some r ∧
      ValidIssue splitter c (canonicalFactors h).length h r ∧
      r.factors.Perm (canonicalFactors h) ∧ r.factors.prod = h ∧ r.factors.Nodup ∧
      (∀ g, g ∈ r.factors ↔ Irreducible g ∧ g.Monic ∧ g ∣ h) ∧
      ∃ (o : FirstPassKernel (ZMod p) h.natDegree),
        buildFirstPassKernel (matrix h.natDegree h.coeff p) hp = some o ∧
        ∀ i, r.issue = some i →
          let A := firstPassMatrix o
          let T := buildBerlekampMomentTables h.coeff A (firstPassMinor o) 1
          let M := fun t : ℕ => evalBerlekampMomentTables T (t : ZMod p)
          firstParameter cp M = some i.t ∧ i.F = cp.run (M i.t) ∧
            i.label = berlekampNativeMomentLabel h A (i.t : ZMod p) := by
  let _ := berlekampQuotientCharP p h hm hp
  let L := canonicalFactors h
  let f := L.get
  have H : L.prod = h ∧ L.Nodup ∧ ∀ g, g ∈ L ↔ Irreducible g ∧ g.Monic ∧ g ∣ h :=
    canonicalFactors_spec h hm hs
  have hhL : 0 < L.length := by
    by_contra hn
    have hz : L = [] := List.length_eq_zero_iff.mp (by omega)
    have h1 : (1 : (ZMod p)[X]) = h := by simpa [hz] using H.1
    rw [← h1, natDegree_one] at hp
    omega
  have hLprod : (∏ j, f j) = h := by
    rw [← List.prod_ofFn, List.ofFn_get, H.1]
  have hLm (j : Fin L.length) : (f j).Monic :=
    ((H.2.2 _).mp (List.get_mem L j)).2.1
  have hLi (j : Fin L.length) : Irreducible (f j) :=
    ((H.2.2 _).mp (List.get_mem L j)).1
  have hLdist : Function.Injective f := H.2.1.injective_get
  obtain ⟨o,ok⟩ := buildFirstPassKernel_total (matrix h.natDegree h.coeff p) hp
  obtain ⟨B,hbind,hρ⟩ := firstPass_basis h hm hp o ok
  let b := h.natDegree-o.pivots
  have hcount : b = L.length := by
    have E := Module.finrank_eq_card_basis B
    rw [berlekampActualKernel_finrank p h hm hp f hLprod
      (berlekamp_pairwise_coprime_of_distinct_monic p f hLm hLi hLdist) hLi,
      Fintype.card_fin,Fintype.card_fin] at E
    exact E.symm
  let e : Fin b ≃ Fin L.length := finCongr hcount
  let g := f ∘ e
  have hprod : (∏ j, g j) = h := (e.prod_comp f).trans hLprod
  have hm' (j : Fin b) : (g j).Monic := hLm (e j)
  have hi' (j : Fin b) : Irreducible (g j) := hLi (e j)
  have hd' : Function.Injective g := hLdist.comp e.injective
  have hJ : (1 : Matrix _ _ (ZMod p)) * pivotMinor (firstPassMatrix o) (firstPassMinor o) = 1 := by
    rw [one_mul,hρ]
  have hb : 0 < b := hcount ▸ hhL
  have hsmall' : b^3 < p := hcount ▸ hsmall
  have hready' : 1 < b → splitter.ready c b := hcount ▸ hready
  obtain ⟨r,hr,hguard,hperm,hissue⟩ :=
    run_table_correct cp splitter c h hm hp hb hsmall' hready' B (firstPassMatrix o)
      hbind (firstPassMinor o) 1 hJ g hprod hm' hi' hd'
  have hgL : ((List.finRange b).map g).Perm L := by
    have hd : ((List.finRange b).map g).Nodup := (List.nodup_finRange b).map hd'
    apply (List.perm_ext_iff_of_nodup hd H.2.1).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
      exact List.get_mem L (e j)
    · intro hx
      obtain ⟨k,hk⟩ := List.mem_iff_get.mp hx
      refine List.mem_map.mpr ⟨e.symm k,List.mem_finRange _,?_⟩
      change f k = x at hk
      simpa [g] using hk
  have hcanon := hperm.trans hgL
  have hguard' : ValidIssue splitter c L.length h r := hcount ▸ hguard
  refine ⟨r,?_,hguard',hcanon,hcanon.prod_eq.trans H.1,
    hcanon.nodup_iff.mpr H.2.1,fun x => hcanon.mem_iff.trans (H.2.2 x),o,ok,hissue⟩
  simp [runFirstPass,ok,hr]

theorem nativeGcd_eq_of_subdvd (h v : (ZMod p)[X]) (a : ZMod p)
    (hm : (v - C a).Monic) (hd : v - C a ∣ h) :
    nativeGcd h v a = v - C a := by
  let G := EuclideanDomain.gcd h (v - C a)
  have hg : G ≠ 0 := by
    intro hz
    exact hm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp hz).2
  exact eq_of_monic_of_associated (monic_normalize hg) hm
    (associated_of_dvd_dvd (normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _))
      (dvd_normalize_iff.mpr (EuclideanDomain.dvd_gcd hd dvd_rfl)))

section EndpointControls
private instance : Fact (Nat.Prime 11) := ⟨by decide⟩
private abbrev F11 := ZMod 11

-- Reverse order from the split caller is preserved, rather than silently sorted.
-- Same label as the native FirstPass fixture (ordinary columns 1, X²; t=1).
example :
    let a : F11[X] := X^2 - C 2
    let b : F11[X] := X^2 - C 6
    let h := a*b
    let v : F11[X] := 1+X^2
    ([7,3] : List F11).map (nativeGcd h v) = [b,a] := by
  dsimp only
  let a : F11[X] := X^2 - C 2
  let b : F11[X] := X^2 - C 6
  let v : F11[X] := 1+X^2
  have E7 : v - C 7 = b := by
    change 1 + (X : F11[X])^2 - C 7 = X^2-C 6
    have hc : (1 : F11[X]) = C 7 - C 6 := by
      rw [← map_sub, show (7: F11) - 6 = 1 by decide, map_one]
    rw [hc]
    ring
  have E3 : v - C 3 = a := by
    change 1 + (X : F11[X])^2 - C 3 = X^2-C 2
    have hc : (1 : F11[X]) = C 3 - C 2 := by
      rw [← map_sub, show (3: F11) - 2 = 1 by decide, map_one]
    rw [hc]
    ring
  have hb : (v - C 7).Monic := by
    rw [E7,show b = X^2 + C (-6) by simp [b,sub_eq_add_neg]]
    exact monic_X_pow_add_C _ (by decide)
  have ha : (v - C 3).Monic := by
    rw [E3,show a = X^2 + C (-2) by simp [a,sub_eq_add_neg]]
    exact monic_X_pow_add_C _ (by decide)
  have H7 : nativeGcd (a*b) v 7 = b :=
    (nativeGcd_eq_of_subdvd _ _ _ hb (E7.symm ▸ dvd_mul_left b a)).trans E7
  have H3 : nativeGcd (a*b) v 3 = a :=
    (nativeGcd_eq_of_subdvd _ _ _ ha (E3.symm ▸ dvd_mul_right a b)).trans E3
  exact congrArg₂ (fun x y => [x,y]) H7 H3

example {Context : Type*} (cp : CharpolyPort 11) (s : BalancedSplitPort 11 Context)
    (c : Context) (h : F11[X]) (A : Matrix (Fin h.natDegree) (Fin 1) F11)
    (T : BerlekampCachedTables F11 1) :
    runOnTables cp s c h A T = some ⟨[h],none⟩ := by simp [runOnTables]

end EndpointControls


end NativeBerlekampCaller
end PrimeFieldFactorization
