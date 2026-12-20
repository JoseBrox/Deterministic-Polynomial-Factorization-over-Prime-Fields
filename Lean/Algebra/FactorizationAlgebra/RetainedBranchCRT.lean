module

public import FactorizationAlgebra.RetainedBranchNormalization

/-! Literal global CRT construction for normalized branch residue
columns. The branch blocks or point table are supplied: no factoring
or discovery of marks is used in this construction. -/

@[expose] public section

open scoped Polynomial BigOperators Function Matrix LaurentSeries
open Polynomial FactorizationAlgebra.CyclicCoverMarks DirectSum
namespace PrimeFieldFactorization.RiemannRoch
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]

section CRT

variable {T : Type} [Fintype T] [DecidableEq T]

/-- Normalize the actual Euclidean Bézout coefficient of g.
The gcd is a nonzero constant on the coprime branch. -/
def branchCRTInverse (g f : K[X]) : K[X] :=
  C ((EuclideanDomain.gcd g f).leadingCoeff⁻¹) * EuclideanDomain.gcdA g f

theorem branchCRTInverse_mod (g f : K[X]) (h : IsCoprime g f) :
    f ∣ g * branchCRTInverse g f - 1 := by
  let p := EuclideanDomain.gcd g f
  let r := C (p.leadingCoeff⁻¹)
  have hp : IsUnit p := EuclideanDomain.gcd_isUnit_iff.mpr h
  have he : p = C p.leadingCoeff := by
    have H := natDegree_eq_zero_of_isUnit hp
    calc
      p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero H
      _ = C p.leadingCoeff := by rw [leadingCoeff,H]
  have hr : r * p = 1 := by
    calc
      r * p = r * C p.leadingCoeff := congrArg (r * ·) he
      _ = 1 := by
        unfold r
        rw [← C_mul,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hp.ne_zero),C_1]
  have hb : r * (g * EuclideanDomain.gcdA g f + f * EuclideanDomain.gcdB g f) = 1 := by
    rw [← EuclideanDomain.gcd_eq_gcd_ab]
    exact hr
  change f ∣ g * (r * EuclideanDomain.gcdA g f) - 1
  refine ⟨-(r * EuclideanDomain.gcdB g f),?_⟩
  rw [← hb]
  ring

/-- The actual complementary product, excluding the selected block. -/
def branchCRTCofactor (blocks : T → K[X]) (i : T) : K[X] :=
  ∏ j ∈ Finset.univ.erase i, blocks j

def branchCRTWeight (blocks : T → K[X]) (i : T) : K[X] :=
  branchCRTCofactor blocks i * branchCRTInverse (branchCRTCofactor blocks i) (blocks i)

theorem branchCRTWeight_mk_same (blocks : T → K[X])
    (coprime : Pairwise (IsCoprime on blocks)) (i : T) :
    AdjoinRoot.mk (blocks i) (branchCRTWeight blocks i) = 1 := by
  rw [← map_one (AdjoinRoot.mk (blocks i)),AdjoinRoot.mk_eq_mk]
  exact branchCRTInverse_mod _ _ (IsCoprime.prod_left
    (fun j hj => coprime (Finset.mem_erase.mp hj).1))

theorem branchCRTWeight_mk_other (blocks : T → K[X]) (i j : T) (hij : j ≠ i) :
    AdjoinRoot.mk (blocks j) (branchCRTWeight blocks i) = 0 := by
  rw [AdjoinRoot.mk_eq_zero,branchCRTWeight]
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _
    (Finset.mem_erase.mpr ⟨hij,Finset.mem_univ _⟩)) _

/-- Assemble the displayed local polynomial representatives and
reduce once to the canonical range below the global modulus. -/
def branchCRTJoin (F : K[X]) (blocks residues : T → K[X]) : K[X] :=
  (∑ i, branchCRTWeight blocks i * residues i) %ₘ F

theorem branchCRTJoin_mk (F : K[X]) (blocks residues : T → K[X])
    (hF : F = ∏ i, blocks i) (coprime : Pairwise (IsCoprime on blocks)) (i : T) :
    AdjoinRoot.mk (blocks i) (branchCRTJoin F blocks residues) =
      AdjoinRoot.mk (blocks i) (residues i) := by
  let A := ∑ j : T, branchCRTWeight blocks j * residues j
  have hdiv : blocks i ∣ F := by
    rw [hF]
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
  have hm : AdjoinRoot.mk (blocks i) (A %ₘ F) = AdjoinRoot.mk (blocks i) A := by
    rw [AdjoinRoot.mk_eq_mk,modByMonic_eq_sub_mul_div,sub_sub_cancel_left]
    exact (dvd_neg).mpr (dvd_mul_of_dvd_left hdiv _)
  change AdjoinRoot.mk (blocks i) (A %ₘ F) = _
  rw [hm,show A = ∑ j : T, branchCRTWeight blocks j * residues j from rfl,map_sum]
  simp only [map_mul]
  rw [Finset.sum_eq_single i]
  · rw [branchCRTWeight_mk_same blocks coprime,one_mul]
  · intro j _ hj
    rw [branchCRTWeight_mk_other blocks j i (Ne.symm hj),zero_mul]
  · simp

theorem branchCRTJoin_degree (F : K[X]) (blocks residues : T → K[X])
    (hm : F.Monic) : (branchCRTJoin F blocks residues).degree < F.degree :=
  degree_modByMonic_lt _ hm

/-- There is no ambiguity or arbitrary choice of a residue packet:
these are the unique representatives of the prescribed degrees. -/
theorem branchCRTJoin_unique (F : K[X]) (blocks residues : T → K[X]) (p : K[X])
    (hF : F = ∏ i, blocks i) (hm : F.Monic) (coprime : Pairwise (IsCoprime on blocks))
    (hdeg : p.degree < F.degree)
    (hres : ∀ i, AdjoinRoot.mk (blocks i) p = AdjoinRoot.mk (blocks i) (residues i)) :
    branchCRTJoin F blocks residues = p := by
  have H : F ∣ branchCRTJoin F blocks residues - p := by
    rw (occs := .pos [1]) [hF]
    exact Fintype.prod_dvd_of_coprime coprime (fun i =>
      AdjoinRoot.mk_eq_mk.mp ((branchCRTJoin_mk F blocks residues hF coprime i).trans (hres i).symm))
  have hd : (branchCRTJoin F blocks residues - p).degree < F.degree :=
    (degree_sub_le _ _).trans_lt (max_lt (branchCRTJoin_degree F blocks residues hm) hdeg)
  have hzero := (modByMonic_eq_zero_iff_dvd hm).mpr H
  rw [(modByMonic_eq_self_iff hm).mpr hd,sub_eq_zero] at hzero
  exact hzero

/-- One CRT weight table serves every row and column of a local
polynomial residue packet. -/
def branchCRTFrame {R I : Type} (F : K[X]) (blocks : T → K[X])
    (residues : T → R → I → K[X]) : R → I → K[X] :=
  let weights := branchCRTWeight blocks
  fun r i => (∑ j, weights j * residues j r i) %ₘ F

theorem branchCRTFrame_mk {R I : Type} (F : K[X]) (blocks : T → K[X])
    (residues : T → R → I → K[X]) (hF : F = ∏ i, blocks i)
    (coprime : Pairwise (IsCoprime on blocks)) (j : T) (r : R) (i : I) :
    AdjoinRoot.mk (blocks j) (branchCRTFrame F blocks residues r i) =
      AdjoinRoot.mk (blocks j) (residues j r i) :=
  branchCRTJoin_mk F blocks (fun j => residues j r i) hF coprime j

theorem branchCRTFrame_degree {R I : Type} (F : K[X]) (blocks : T → K[X])
    (residues : T → R → I → K[X]) (hm : F.Monic) (r : R) (i : I) :
    (branchCRTFrame F blocks residues r i).degree < F.degree :=
  branchCRTJoin_degree F blocks (fun j => residues j r i) hm

/-- If the local data are quotient elements already, use their actual
monic remainders, not new representatives supplied by the caller. -/
def branchCRTQuotientFrame {R I : Type} (F : K[X]) (blocks : T → K[X])
    (hm : ∀ j, (blocks j).Monic) (residues : ∀ j, R → I → AdjoinRoot (blocks j)) :
    R → I → K[X] :=
  branchCRTFrame F blocks (fun j r i => (AdjoinRoot.modByMonicHom (hm j)) (residues j r i))

theorem branchCRTQuotientFrame_mk {R I : Type} (F : K[X]) (blocks : T → K[X])
    (hm : ∀ j, (blocks j).Monic) (residues : ∀ j, R → I → AdjoinRoot (blocks j))
    (hF : F = ∏ i, blocks i) (coprime : Pairwise (IsCoprime on blocks))
    (j : T) (r : R) (i : I) :
    AdjoinRoot.mk (blocks j) (branchCRTQuotientFrame F blocks hm residues r i) =
      residues j r i := by
  rw [branchCRTQuotientFrame,branchCRTFrame_mk F blocks _ hF coprime,
    AdjoinRoot.mk_leftInverse (hm j)]

end CRT

section MarkedPoints

variable {F : K[X]} {q : ℕ} [NeZero q] {G : RatFunc K} {t₀ : K}

/-- The public local inputs; neither a Hensel lift nor a normalized
residue matrix is part of this packet. -/
structure MarkedBranchSource (F : K[X]) (q : ℕ) (G : RatFunc K) (t₀ : K) where
  isRoot : F.IsRoot t₀
  w : ℤ
  denominatorRegular : (branchNormUnitPart F G w).denom.eval t₀ ≠ 0
  residueRoot : K
  rootNonzero : residueRoot ≠ 0
  rootPower : residueRoot^q =
    (branchNormUnitPart F G w).num.eval t₀ / (branchNormUnitPart F G w).denom.eval t₀

omit [DecidableEq K] in
/-- Build gamma*Y^w with the actual Hensel series of the supplied
residue root. Irreducibility is derived from the genuine mark. -/
def branchSourceScale (hp : q.Prime) (hs : F.Separable)
    (source : MarkedBranchSource F q G t₀) : BranchLocalField F q t₀ :=
  letI : Fact (Irreducible (branchLocalEquation F q t₀)) :=
    ⟨branchLocal_irreducible F hp t₀ hs source.isRoot⟩
  let v := branchNormUnitPart F G source.w
  let U := branchUnitRatio t₀ v.num v.denom source.denominatorRegular
  branchCyclicScale F q t₀ (branchHenselRoot q source.residueRoot U) source.w

omit [DecidableEq K] in
theorem branchSourceScale_norm (hp : q.Prime) (hs : F.Separable) (ho : Odd q)
    (hq : (q : K) ≠ 0) (ζ : K) (hζ : ζ^q = 1) (source : MarkedBranchSource F q G t₀) :
    letI : Fact (Irreducible (branchLocalEquation F q t₀)) :=
      ⟨branchLocal_irreducible F hp t₀ hs source.isRoot⟩
    Algebra.norm (LaurentSeries K) (branchSourceScale hp hs source) = branchRatFuncMap t₀ G := by
  let _ : Fact (Irreducible (branchLocalEquation F q t₀)) :=
    ⟨branchLocal_irreducible F hp t₀ hs source.isRoot⟩
  exact (branchHensel_normalization_of_target F q t₀ ζ hζ ho hq hs source.isRoot G source.w
    source.denominatorRegular source.residueRoot source.rootNonzero source.rootPower).2.2.2.1

variable {T I : Type} [Fintype T] [DecidableEq T]
variable (tp : T → K) (source : ∀ j, MarkedBranchSource F q G (tp j))

omit [Fintype T] [DecidableEq T] [DecidableEq K] in
/-- Read the computed branch table directly from the actual
normalized coefficient columns, not from an unverified label oracle. -/
def branchSourceResidues (hp : q.Prime) (hs : F.Separable)
    (ζ : K) (hζ : ζ^q = 1) (cols : I → Fin q → CoverFunctionField F q)
    (j : T) : (Fin q × Fin q) → I → K :=
  letI : Fact (Irreducible (branchLocalEquation F q (tp j))) :=
    ⟨branchLocal_irreducible F hp (tp j) hs (source j).isRoot⟩
  branchNormalizedResidueCols F q (tp j) ζ hζ (branchSourceScale hp hs (source j)) cols

/-- Assemble the true finite C packet from the given table of
marked points. This table is an input, not a root enumeration.
For grouped polynomial local packets use branchCRTFrame itself. -/
def branchSourceCRTFrame (hp : q.Prime) (hs : F.Separable)
    (ζ : K) (hζ : ζ^q = 1) (cols : I → Fin q → CoverFunctionField F q) :
    (Fin q × Fin q) → I → K[X] :=
  branchCRTFrame F (fun j => X - C (tp j)) (fun j s i =>
    C (branchSourceResidues tp source hp hs ζ hζ cols j s i))

theorem branchSourceCRTFrame_eval (hp : q.Prime) (hs : F.Separable)
    (ζ : K) (hζ : ζ^q = 1) (cols : I → Fin q → CoverFunctionField F q)
    (hprod : F = ∏ j, (X - C (tp j)))
    (j : T) (s : Fin q × Fin q) (i : I) :
    (branchSourceCRTFrame tp source hp hs ζ hζ cols s i).eval (tp j) =
      branchSourceResidues tp source hp hs ζ hζ cols j s i := by
  have hinj : Function.Injective tp :=
    Polynomial.separable_prod_X_sub_C_iff.mp (hprod ▸ hs)
  have H := branchCRTFrame_mk F (fun j => X - C (tp j))
    (fun j s i => C (branchSourceResidues tp source hp hs ζ hζ cols j s i)) hprod
    (pairwise_coprime_X_sub_C hinj) j s i
  have HE := (dvd_iff_isRoot).mp (AdjoinRoot.mk_eq_mk.mp H)
  unfold IsRoot at HE
  rw [eval_sub,eval_C,sub_eq_zero] at HE
  exact HE

theorem branchSourceCRTFrame_degree (hp : q.Prime) (hs : F.Separable)
    (ζ : K) (hζ : ζ^q = 1) (cols : I → Fin q → CoverFunctionField F q)
    (hm : F.Monic) (s : Fin q × Fin q) (i : I) :
    (branchSourceCRTFrame tp source hp hs ζ hζ cols s i).degree < F.degree :=
  branchCRTFrame_degree F _ _ hm s i

variable [Fintype I] [DecidableEq I] {S : Type} [Fintype S]

/-- Feed the constructed packet into the same bounded solver. At
every supplied actual mark, its returned column has regular wrapped
coefficients as soon as the genuine normalized columns are regular.
The former supplied matching equalities C(t)=C_b(t) are now proved. -/
theorem branchSourceCRTReturned_wrap_regular (hp : q.Prime) (hs : F.Separable)
    (ζ : K) (hζ : ζ^q = 1) (cols : I → Fin q → CoverFunctionField F q)
    (hprod : F = ∏ j, (X - C (tp j))) (hm : F.Monic)
    (d : I → ℕ) (u : I → K[X]) (y : N2KernelIndex q → K[X])
    (B : S → I → K) (target : S → K)
    (hrow : solveBoundedNormRelation d F (branchSourceCRTFrame tp source hp hs ζ hζ cols)
      (n2KernelCols ζ) B target = some (u,y))
    (j : T) (s k : Fin q) (hks : k.val < s.val)
    (hreg : letI : Fact (Irreducible (branchLocalEquation F q (tp j))) :=
      ⟨branchLocal_irreducible F hp (tp j) hs (source j).isRoot⟩
      ∀ b i, ∃ P : PowerSeries K,
        branchNormalizedCoeff F q (tp j) ζ hζ (branchSourceScale hp hs (source j))
          (cols i) s b = infinityPS P) :
    letI : Fact (Irreducible (branchLocalEquation F q (tp j))) :=
      ⟨branchLocal_irreducible F hp (tp j) hs (source j).isRoot⟩
    ∃ A : PowerSeries K,
      (∑ b : Fin q, infinityConst (ζ^(k.val*b.val)) *
        branchNormalizedCoeff F q (tp j) ζ hζ (branchSourceScale hp hs (source j))
          (fun l => ∑ i, coverPolynomial F q (u i) * cols i l) s b) /
        branchRatFuncMap (tp j) (coverRadicand F) = infinityPS A := by
  let _ : Fact (Irreducible (branchLocalEquation F q (tp j))) :=
    ⟨branchLocal_irreducible F hp (tp j) hs (source j).isRoot⟩
  exact branchReturned_wrap_regular F q (tp j) ζ hζ hm hs (source j).isRoot
    (branchSourceScale hp hs (source j)) cols d u y
    (branchSourceCRTFrame tp source hp hs ζ hζ cols) B target hrow
    (branchSourceCRTFrame_eval tp source hp hs ζ hζ cols hprod j) s k hks hreg

end MarkedPoints

end
end PrimeFieldFactorization.RiemannRoch
