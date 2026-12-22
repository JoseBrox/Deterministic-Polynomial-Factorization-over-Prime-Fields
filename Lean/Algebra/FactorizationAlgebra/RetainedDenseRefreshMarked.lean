module

public import FactorizationAlgebra.RetainedDenseRefreshColength
public import FactorizationAlgebra.AffineFiberPrime

/-! The selected return and its adapted divisor authenticate finite
padding from the actual physical pivot degree sum. A ramified marked
power uses just the two literal factors X−t and Y^r. The next packet
is a generating family, not a separately chosen or reduced basis. -/

@[expose] public section

open scoped Polynomial BigOperators Matrix
open Polynomial Matrix IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch.DenseRefreshMarked

variable {K : Type} [Field K] [DecidableEq K] {n s u m : ℕ}
local notation "Q" => (n+1)
local notation "J" => Fin Q
local notation "φ" => denseCertificatePolynomial

/-- Literal marked base factor, in increasing X-coefficient order. -/
def linearWord (t : K) : Fin 2 → K := ![-t,1]

omit [DecidableEq K] in
theorem linearWord_exact (t : K) : φ (linearWord t) = X-C t := by
  simp [linearWord,denseCertificatePolynomial,Fin.sum_univ_two,monomial_one_one_eq_X,sub_eq_add_neg,add_comm]

abbrev width (u s : ℕ) := u+max 2 s

/-- First the base factor, then the Y^r fold; same physical pre-padding
column on both sides. Only coefficient rows are padded or folded. -/
def product (f : Fin s → K) (t : K) (r : J) (a : DensePivotCancel.Rows K Q u)
    (b : Bool) : DensePivotCancel.Rows K Q (width u s) :=
  if b then DenseOrbitStage.pad (denseAffineFoldColumn (w := u+s) f a r) _
  else fun i => DenseRefreshMod.padWord (DenseRefreshMod.convolution (a i) (linearWord t)) _

structure Packet (K : Type) (q w : ℕ) where
  power : Fin q
  columns : Bool × Fin q → DensePivotCancel.Rows K q w

/-- Numerical source for the marked stage: degree sum from this same
bank, original selected base mark, and its literal two products. -/
def build (f : Fin s → K) (t : K) (out : DensePivotRun.State K Q u) :
    Option (Packet K Q (width u s)) :=
  let r := DenseRefreshColength.paddingFromDegree Q (DenseRefreshPivot.degreeSum out)
  if hr : r < Q then
    some ⟨⟨r,hr⟩,fun i => product f t ⟨r,hr⟩ (DenseRefreshPivot.rows out i.2) i.1⟩
  else none

omit [Field K] [DecidableEq K] in
theorem padding_lt (d : ℕ) : DenseRefreshColength.paddingFromDegree Q d < Q := by
  let a' : ℤ := (d : ℤ)+(Q : ℤ)-1
  let b := (Q : ℤ)*postNormLiftPole (d : ℤ) Q-(d : ℤ)
  have hn : (0 : ℤ) < Q := by positivity
  have H := Int.mul_ediv_add_emod a' (Q : ℤ)
  have Hr := Int.emod_nonneg a' (by omega : (Q : ℤ) ≠ 0)
  have HR := Int.emod_lt_of_pos a' hn
  change (Q : ℤ)*postNormLiftPole (d : ℤ) Q+a' % (Q : ℤ) = a' at H
  have hb : 0 ≤ b ∧ b < Q := by dsimp only [a'] at H Hr HR; dsimp only [b]; omega
  change b.toNat < Q
  have hc : ((b.toNat : ℕ) : ℤ) < Q := by
    rw [Int.toNat_of_nonneg hb.1]
    exact hb.2
  exact_mod_cast hc

theorem build_exact (f : Fin s → K) (t : K) (out : DensePivotRun.State K Q u) :
    ∃ pkt, build f t out = some pkt ∧
      pkt.power.val = DenseRefreshColength.paddingFromDegree Q (DenseRefreshPivot.degreeSum out) ∧
      ∀ i, pkt.columns i = product f t pkt.power (DenseRefreshPivot.rows out i.2) i.1 := by
  unfold build
  rw [dite_eq_left (padding_lt _)]
  exact ⟨_,rfl,rfl,fun _ => rfl⟩

private theorem pair_pow_le {R : Type} [CommRing R] (p y : R) (r : ℕ) :
    (Ideal.span {p,y})^r ≤ Ideal.span {p,y^r} := by
  induction r with
  | zero =>
    rw [pow_zero,pow_zero,Ideal.one_eq_top]
    exact ((Ideal.eq_top_iff_one _).mpr (Ideal.subset_span (by simp))).ge
  | succ r ih =>
    rw [pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.span_mul_span]
    apply Ideal.span_le.mpr
    rintro z ⟨x,hx,w,hw,rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx hw
    have Hπ : p ∈ (Ideal.span {p,y^(r+1)} : Ideal R) := Ideal.subset_span (by simp)
    rcases hx with rfl | rfl <;> rcases hw with rfl | rfl
    · exact Ideal.mul_mem_right _ _ Hπ
    · exact Ideal.mul_mem_right _ _ Hπ
    · exact Ideal.mul_mem_left _ _ Hπ
    · exact Ideal.subset_span (by simp [pow_succ])

noncomputable section

variable {F : K[X]} {d : ℕ}
variable [Fact (Irreducible (coverKummerPolynomial F (n+1)))]
variable [FiniteDimensional (RatFunc K) (CoverFunctionField F (n+1))]
variable [IsGalois (RatFunc K) (CoverFunctionField F (n+1))]
variable (D : SplitKummerInfinityData F (n+1) d) (hs : F.Separable) (hq : ((n+1 : ℕ) : K) ≠ 0)
local notation "A" => K[X]
local notation "L" => CoverFunctionField F Q
local notation "B" => CoverAffineIntegral F Q
local notation "V" => SplitCoverDivisor F Q
local notation "P" => HeightOneSpectrum B
local notation "β" => affineMonomialBasis D.zeta (splitInfinity_primitive D) hq hs.squarefree
local notation "ι" => algebraMap B L
local notation "base" => algebraMap A B
local notation "dec" => DenseRefreshMod.read D hs hq
local notation "divisor" => coverPrincipalFinsupp D
local notation "deck" => coverPrincipalFinsuppDeck D
local instance refreshMarkedDedekind : IsDedekindDomain B := integralClosure.isDedekindDomain A (RatFunc K) L

/-- The selected word from the retained frames already gave the
adapted norm step. Transport its finite-divisor proof to the SAME
unit; neither the marked update nor its executable packet solves N4. -/
theorem same_issued_finite (tp : Fin m → K) (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits)
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) (o : DenseN4Refresh.Output B L V)
    (hout : DenseN4Refresh.run D hs hq tp row t input = some o)
    (hwidth : ∀ i : J × J, row.width i = (input.finite.rows i.2 i.1).2)
    (hfinite : ∀ sb i : J × J, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i)
    (hlead : input.leading = postFirstN4LeadingFrame D hs tp row) :
    ∀ j : J, postNormOrbitMaximum D (W-divisor o.unit) (.inr j) = 0 := by
  obtain ⟨⟨u,y⟩,hsel,_,_,_,_⟩ := DenseN4Refresh.run_parts D hs hq tp row t input o hout
  have H := (DenseN4Refresh.run_value D hs hq tp row t input).trans
    (DenseReducedN4Leading.solveStep_on_return D hs hq W tp hp row input t hwidth hfinite hlead u y hsel)
  rw [hout,Option.map_some] at H
  obtain ⟨next,h,_,hh,_,_,_,⟨A₀,_,_,hAf,hAd⟩,_,_,_⟩ :=
    runPostFirstNormStep_exact D hs hq tp hp ho hsp hprod hinj t row
  have hh' : h = o.unit := congrArg Prod.snd (Option.some.inj (hh.symm.trans H.symm))
  apply postNormOrbitMaximum_finite D
  intro j
  rw [← hh',hAd,sub_sub_cancel]
  change A₀ (.inr j) - deck A₀ (.inr j) = 0
  rw [coverPrincipalFinsuppDeck_apply]
  change A₀ (.inr j) - A₀ (.inr _) = 0
  rw [hAf,hAf,sub_self]

omit [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] [DecidableEq K] in
private theorem rawY_at_basis (hn : 1 < Q) :
    affinePrimeRawHom D.zeta (splitInfinity_primitive D) hq hs.squarefree (X : A[X]) =
      (β) (⟨1,hn⟩ : J) := by
  unfold affineMonomialBasis
  rw [Module.Basis.map_apply,chartMonomialBasis_pow,pow_one]
  change affineChartEquiv D.zeta (splitInfinity_primitive D) hq hs.squarefree
    (AdjoinRoot.mk (equation F Q) X) = _
  rw [AdjoinRoot.mk_X]
  rfl

omit [DecidableEq K] in
/-- Identify the original ramification place with the two literal
generators using the actual fibre factor Y and unique marked fibre. -/
theorem mark_pair (hn : 1 < Q) (t : K) (ht : F.IsRoot t) :
    (markedAffineCenter (q := Q) hs t ht).asIdeal =
      Ideal.span {base (X-C t),(β) (⟨1,hn⟩ : J)} := by
  let π : A := X-C t
  let : Fact (Irreducible π) := ⟨irreducible_X_sub_C t⟩
  have H : AdjoinRoot.mk π F = 0 := AdjoinRoot.mk_eq_zero.mpr (dvd_iff_isRoot.mpr ht)
  have hφ : (X : (AdjoinRoot π)[X]) ∣ (equation F Q).map (AdjoinRoot.mk π) := by
    change X ∣ (X^Q-C F : A[X]).map (AdjoinRoot.mk π)
    rw [Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,H,C_0,sub_zero]
    exact dvd_pow_self _ (by omega)
  obtain ⟨p,hp,hUnder⟩ := affineFiberFactor_actualPlace D.zeta (splitInfinity_primitive D)
    hq hs.squarefree π X irreducible_X hφ X (map_X _)
  have hp0 : p = markedAffineCenter (q := Q) hs t ht :=
    (markedAffineCenter_full_fibre hs t ht).2.2 p hUnder
  rw [← hp0,hp,affineFiberGenIdeal,affinePrimeRawHom_C,rawY_at_basis D hs hq hn]

omit [DecidableEq K] in
theorem mark_linear_mem_power (t : K) (ht : F.IsRoot t) (r : ℕ) (hr : r ≤ Q) :
    base (X-C t) ∈ (markedAffineCenter (q := Q) hs t ht).asIdeal^r := by
  classical
  rw [← effectiveAffineIdeal_single_exponent]
  apply (effectiveAffineIdeal_mem_iff_orders _ _).mpr
  right
  intro p
  rw [← IsScalarTower.algebraMap_apply A B L]
  change _ ≤ coverAffinePrincipalCoeff F Q (coverPolynomial F Q (X-C t)) p
  rw [markedLinear_affine_pullback hs t ht]
  by_cases hp : p = markedAffineCenter (q := Q) hs t ht
  · subst p
    simpa using (by exact_mod_cast hr : (r : ℤ) ≤ (Q : ℤ))
  · simp [hp]

omit [DecidableEq K] in
/-- At the original mark, all lower powers of the marked prime have
just two needed generators. No new local factor or uniformizer. -/
theorem mark_power_pair (hn : 1 < Q) (t : K) (ht : F.IsRoot t) (r : ℕ) (hr : r ≤ Q) :
    (markedAffineCenter (q := Q) hs t ht).asIdeal^r =
      Ideal.span {base (X-C t),(β) (⟨1,hn⟩ : J)^r} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · rw [mark_pair D hs hq hn t ht]
    exact pair_pow_le _ _ _
  · intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact mark_linear_mem_power hs t ht r hr
    · apply Ideal.pow_mem_pow _ r
      rw [mark_pair D hs hq hn t ht]
      exact Ideal.subset_span (by simp)

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem read_coord {u' : ℕ} (a : DensePivotCancel.Rows K Q u') (i : J) :
    (β).equivFun (dec a) i = φ (a i) := by
  rw [DenseRefreshMod.read,LinearEquiv.apply_symm_apply]
  rfl

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem product_linear (f : Fin s → K) (t : K) (r : J) (a : DensePivotCancel.Rows K Q u) :
    dec (product f t r a false) = base (X-C t)*dec a := by
  rw [← Algebra.smul_def]
  apply (β).equivFun.injective
  rw [LinearEquiv.map_smul]
  funext k
  rw [read_coord D hs hq,Pi.smul_apply,read_coord D hs hq,smul_eq_mul]
  change φ (DenseRefreshMod.padWord (DenseRefreshMod.convolution (a k) (linearWord t))
    (width u s)) = (X-C t)*φ (a k)
  rw [DenseRefreshMod.padWord_exact _ _ (Nat.add_le_add_left (le_max_left _ _) _),
    DenseRefreshMod.convolution_exact,linearWord_exact,mul_comm]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
theorem product_fold (f : Fin s → K) (hf : φ f = F)
    (t : K) (r : J) (a : DensePivotCancel.Rows K Q u) :
    dec (product f t r a true) = (β) r * dec a := by
  calc
    _ = dec (denseAffineFoldColumn (w := u+s) f a r) := by
      change dec (DenseOrbitStage.pad (denseAffineFoldColumn (w := u+s) f a r) (width u s)) = _
      unfold DenseRefreshMod.read
      rw [DenseOrbitStage.pad_exact _ (Nat.add_le_add_left (le_max_right _ _) _)]
    _ = _ := by
      apply (β).equivFun.injective
      unfold DenseRefreshMod.read
      rw [LinearEquiv.apply_symm_apply]
      funext k
      change φ (denseAffineFoldColumn (w := u+s) f a r k) = _
      rw [denseAffineFoldColumn_repr D.zeta (splitInfinity_primitive D) hq hs.squarefree f hf le_rfl,
        ← DenseOrbitStage.read_value D hs hq]
      rfl

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem beta_power (hn : 1 < Q) (r : J) : (β) r = (β) (⟨1,hn⟩ : J)^r.val := by
  apply IsIntegralClosure.algebraMap_injective B A L
  rw [map_pow,affineMonomialBasis_value,affineMonomialBasis_value,pow_one]

omit [DecidableEq K] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem scale_span (E : Ideal B) (a : J → B) (ha : Submodule.span A (Set.range a) = E.restrictScalars A)
    (x : B) : Submodule.span A (Set.range fun i => x*a i) = (Ideal.span {x}*E).restrictScalars A := by
  let T := LinearMap.mulLeft A x
  have H : Set.range (fun i => x*a i) = T '' Set.range a := Set.range_comp T a
  rw [H,← Submodule.map_span,ha]
  ext y
  change y ∈ Submodule.map T (E.restrictScalars A) ↔ y ∈ Ideal.span {x} * E
  rw [Submodule.mem_map,Ideal.mem_span_singleton_mul]
  rfl

omit [DecidableEq K] in
/-- Two real products of each original ordered basis column. The
literal product words have the exact K[X]-span of the marked update
even when the preceding basis is not the standard affine basis. -/
theorem products_span (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (t : K) (ht : F.IsRoot t) (r : J) (E : Ideal B) (a : J → DensePivotCancel.Rows K Q u)
    (hspan : Submodule.span A (Set.range fun i => dec (a i)) = E.restrictScalars A) :
    Submodule.span A (Set.range fun j : Bool × J => dec (product f t r (a j.2) j.1)) =
      (E*(markedAffineCenter (q := Q) hs t ht).asIdeal^r.val).restrictScalars A := by
  let π := base (X-C t)
  let Y := (β) r
  have H : Set.range (fun j : Bool × J => dec (product f t r (a j.2) j.1)) =
      Set.range (fun i => π*dec (a i)) ∪ Set.range (fun i => Y*dec (a i)) := by
    ext z
    constructor
    · rintro ⟨⟨b,i⟩,rfl⟩
      cases b
      · exact Or.inl ⟨i,(product_linear D hs hq f t r (a i)).symm⟩
      · exact Or.inr ⟨i,(product_fold D hs hq f hf t r (a i)).symm⟩
    · rintro (⟨i,rfl⟩ | ⟨i,rfl⟩)
      · exact ⟨(false,i),product_linear D hs hq f t r (a i)⟩
      · exact ⟨(true,i),product_fold D hs hq f hf t r (a i)⟩
  rw [H,Submodule.span_union,scale_span E _ hspan π,scale_span E _ hspan Y]
  rw [mark_power_pair D hs hq hn t ht r.val r.isLt.le,← beta_power D hs hq hn r]
  change _ = (E*Ideal.span {π,Y}).restrictScalars A
  rw [Ideal.span_insert,Ideal.mul_sup,Submodule.restrictScalars_sup,
    mul_comm E (Ideal.span {π}),mul_comm E (Ideal.span {Y})]

set_option maxHeartbeats 1500000 in
/-- The issued next affine ideal is the true span of the literal new
packet from the same pre-padding pivot bank. The accepted power is the
earlier chosen mark's exact rounding padding, with no second solve. -/
theorem issued_marked_span (hn : 1 < Q) (f : Fin s → K) (hf : φ f = F)
    (tp : Fin m → K) (hp : (n+1).Prime) (ho : Odd Q) (hsp : F.Splits)
    (hprod : F = ∏ j, (X-C (tp j))) (hinj : Function.Injective tp)
    {W : V} (row : PostFirstNormRows D hs tp W)
    (t : F.roots.toFinset) (input : DenseReducedN4Leading.Input K Q m s) (o : DenseN4Refresh.Output B L V)
    (hout : DenseN4Refresh.run D hs hq tp row t input = some o)
    (hwidth : ∀ i : J × J, row.width i = (input.finite.rows i.2 i.1).2)
    (hfinite : ∀ sb i : J × J, φ (input.finite.finite sb i) = postFirstN4FiniteFrame D hs tp hp row sb i)
    (hlead : input.leading = postFirstN4LeadingFrame D hs tp row)
    (out : DensePivotRun.State K Q u)
    (hspan : Submodule.span A (Set.range fun j => dec (DenseRefreshPivot.rows out j)) =
      (effectiveAffineIdeal
        (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor o.unit)))).restrictScalars A)
    (hCol : let E := effectiveAffineIdeal (roundedOrbitExponents (postNormOrbitMaximum D (W-divisor o.unit)))
      Module.Finite K (B ⧸ E) ∧ Module.finrank K (B ⧸ E) = DenseRefreshPivot.degreeSum out) :
    ∃ pkt, build f t.val out = some pkt ∧
      pkt.power.val = DenseN4Refresh.padding (postNormOrbitMaximum D (W-divisor o.unit)) ∧
      Submodule.span A (Set.range fun j => dec (pkt.columns j)) =
        (effectiveAffineIdeal (roundedOrbitExponents o.next)).restrictScalars A := by
  let Z := postNormOrbitMaximum D (W-divisor o.unit)
  let I₀ := effectiveAffineIdeal (roundedOrbitExponents Z)
  have ht := (mem_roots D.monic.ne_zero).mp (Multiset.mem_toFinset.mp t.property)
  have hZ := same_issued_finite D hs hq tp hp ho hsp hprod hinj row t input o hout hwidth hfinite hlead
  have hpad := DenseRefreshColength.padding_from_colength Z (postNormOrbitMaximum_nonnegative D _)
    hZ out hCol.1 hCol.2
  obtain ⟨pkt,hPkt,hPow,hCols⟩ := build_exact f t.val out
  have hr : pkt.power.val = DenseN4Refresh.padding Z := hPow.trans hpad
  have h := products_span D hs hq hn f hf t.val ht pkt.power I₀ (DenseRefreshPivot.rows out) hspan
  obtain ⟨_,_,_,_,_,hNext⟩ := DenseN4Refresh.run_parts D hs hq tp row t input o hout
  have hIdeal := DenseN4Refresh.nextIdeal_exact D hs hq t W o.unit
  refine ⟨pkt,hPkt,hr,?_⟩
  simp_rw [hCols]
  exact h.trans (by rw [hr,hNext]; exact congrArg (fun E : Ideal B => E.restrictScalars A) hIdeal.symm)

end
end PrimeFieldFactorization.RiemannRoch.DenseRefreshMarked
