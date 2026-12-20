module

public import FactorizationAlgebra.RetainedJointBinary
public import FactorizationAlgebra.AffinePrimeTriangular

/-! Exact dense reference generation of the corrected affine packets and
both scalar packets from represented finite places. Columns are indexed
lazily by their literal Cartesian product; this need not be compact
or fast as corrected exponents grow. -/

@[expose] public section

open scoped Polynomial BigOperators Pointwise
open Polynomial IsDedekindDomain FactorizationAlgebra.CyclicCoverMarks
namespace PrimeFieldFactorization.RiemannRoch

variable {K : Type} [Field K] {F : K[X]} {q d v : ℕ}

structure AffineScalarPacket (K : Type) where
  width : ℕ
  row : Fin width → K

def AffineScalarPacket.one : AffineScalarPacket K := ⟨1,fun _ => 1⟩

def AffineScalarPacket.mul (a b : AffineScalarPacket K) : AffineScalarPacket K :=
  ⟨a.width+b.width, fun i => denseAffineConvolution a.row b.row i.val⟩

def AffineScalarPacket.pow (a : AffineScalarPacket K) : ℕ → AffineScalarPacket K
  | 0 => .one
  | n+1 => a.mul (a.pow n)

noncomputable def AffineScalarPacket.value (a : AffineScalarPacket K) : K[X] :=
  denseCertificatePolynomial a.row

theorem AffineScalarPacket.value_one : (AffineScalarPacket.one : AffineScalarPacket K).value = 1 := by
  unfold AffineScalarPacket.one AffineScalarPacket.value denseCertificatePolynomial
  rw [Fin.sum_univ_one]
  simp

theorem AffineScalarPacket.value_mul (a b : AffineScalarPacket K) :
    (a.mul b).value = a.value * b.value := by
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro k
  change (denseCertificatePolynomial (fun i : Fin (a.width+b.width) =>
    denseAffineConvolution a.row b.row i.val)).coeff k =
    (denseCertificatePolynomial a.row * denseCertificatePolynomial b.row).coeff k
  rw [denseCertificatePolynomial_coeff,coeff_mul]
  simp only [denseCertificatePolynomial_coeff]
  by_cases hk : k<a.width+b.width
  · rw [denseCertificateRead,dite_eq_left hk]
    rfl
  · rw [denseCertificateRead,dite_eq_right hk]
    symm
    apply Finset.sum_eq_zero
    intro ij hij
    have H := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    by_cases hi : ij.1<a.width
    · have h' : ¬ ij.2<b.width := by omega
      simp [denseCertificateRead,h']
    · simp [denseCertificateRead,hi]

theorem AffineScalarPacket.value_pow (a : AffineScalarPacket K) (n : ℕ) :
    (a.pow n).value = a.value ^ n := by
  induction n with
  | zero => rw [AffineScalarPacket.pow, value_one,pow_zero]
  | succ n ih => rw [AffineScalarPacket.pow,value_mul,ih,pow_succ']

structure AffineDensePacketList (K : Type) (q : ℕ) where
  count : ℕ
  width : ℕ
  rows : Fin count → Fin q → Fin width → K

def AffineDensePacketList.one : AffineDensePacketList K q :=
  ⟨q,1,denseAffineUnitPackets⟩

/-- Literal coefficientwise product in the actual chart. The columns are
indexed, not eagerly enumerated as a list of serialized polynomials. -/
def AffineDensePacketList.mul (f : Fin v → K) (a b : AffineDensePacketList K q) :
    AffineDensePacketList K q :=
  ⟨a.count*b.count, a.width+(b.width+v), fun j =>
    let ij := finProdFinEquiv.symm j
    denseAffinePacketMul f (a.rows ij.1) (b.rows ij.2)⟩

def AffineDensePacketList.pow (f : Fin v → K) (a : AffineDensePacketList K q) :
    ℕ → AffineDensePacketList K q
  | 0 => .one
  | n+1 => AffineDensePacketList.mul f a (AffineDensePacketList.pow f a n)

/-- A finite input factor: reduced dense downstairs polynomial and the
lower coefficients of its monic residue factor. The integer signed
coefficient determines its denominator exponent while the corrected
natural exponent determines its integral-ideal power. -/
structure RetainedPrimeFactor (K : Type) (q : ℕ) where
  baseWidth : ℕ
  lowerWidth : ℕ
  degree : ℕ
  base : Fin baseWidth → K
  lower : Fin degree → Fin lowerWidth → K
  signed : ℤ
  effective : ℕ

def RetainedPrimeFactor.scalar (p : RetainedPrimeFactor K q) : AffineScalarPacket K :=
  ⟨p.baseWidth,p.base⟩

def RetainedPrimeFactor.packets (p : RetainedPrimeFactor K q) : AffineDensePacketList K q :=
  ⟨q,affinePrimeTriangularWidth p.baseWidth p.lowerWidth,
    fun j i => denseAffinePrimeTriangular p.base p.lower i j⟩

def affineGeneratedScalars (e : RetainedPrimeFactor K q → ℕ) :
    List (RetainedPrimeFactor K q) → AffineScalarPacket K
  | [] => .one
  | p :: ps => (p.scalar.pow (e p)).mul (affineGeneratedScalars e ps)

def affineGeneratedIdeal (f : Fin v → K) :
    List (RetainedPrimeFactor K q) → AffineDensePacketList K q
  | [] => .one
  | p :: ps => AffineDensePacketList.mul f (p.packets.pow f p.effective) (affineGeneratedIdeal f ps)

/-- All three packets consumed by the joint retained caller are built
by explicit finite-field operations from the same labelled input list. -/
def retainedGeneratedLevel (f : Fin v → K) (xs : List (RetainedPrimeFactor K q))
    (req : Fin q → ℤ) : RetainedJointLevel K q :=
  let g := affineGeneratedIdeal f xs
  let c := affineGeneratedScalars (fun p => p.effective) xs
  let den := affineGeneratedScalars (fun p => (-p.signed).toNat) xs
  ⟨g.count,g.width,c.width,den.width,g.rows,c.row,den.row,req⟩

theorem affineGeneratedScalars_value (e : RetainedPrimeFactor K q → ℕ)
    (xs : List (RetainedPrimeFactor K q)) :
    (affineGeneratedScalars e xs).value = (xs.map (fun p => p.scalar.value ^ e p)).prod := by
  induction xs with
  | nil => exact AffineScalarPacket.value_one
  | cons p ps ih =>
    rw [affineGeneratedScalars,AffineScalarPacket.value_mul,AffineScalarPacket.value_pow,ih,
      List.map_cons,List.prod_cons]

section Geometric

variable [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
variable (ζ : K) (hz : IsPrimitiveRoot ζ q) (hq : (q : K) ≠ 0) (hF : Squarefree F)
local notation "B" => CoverAffineIntegral F q
local notation "P" => HeightOneSpectrum (CoverAffineIntegral F q)
local notation "L" => CoverFunctionField F q

noncomputable def AffineDensePacketList.span (a : AffineDensePacketList K q) : Ideal B :=
  denseAffinePacketSpan ζ hz hq hF a.rows

theorem AffineDensePacketList.span_one :
    (AffineDensePacketList.one : AffineDensePacketList K q).span ζ hz hq hF = 1 := by
  change denseAffinePacketSpan ζ hz hq hF denseAffineUnitPackets = _
  rw [denseAffineUnitPackets_span, effectiveAffineIdeal]
  simp

theorem AffineDensePacketList.span_mul (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (a b : AffineDensePacketList K q) :
    (a.mul f b).span ζ hz hq hF = a.span ζ hz hq hF * b.span ζ hz hq hF := by
  unfold span denseAffinePacketSpan
  rw [Ideal.span_mul_span]
  congr 1
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    change Fin (a.count*b.count) at j
    change affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial
      (denseAffinePacketMul (w := a.width+(b.width+v)) f (a.rows (finProdFinEquiv.symm j).1) (b.rows (finProdFinEquiv.symm j).2))) ∈ _
    rw [denseAffinePacketMul_value ζ hz hq hF f hf le_rfl]
    exact Set.mul_mem_mul (Set.mem_range_self _) (Set.mem_range_self _)
  · intro hx
    obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,rfl⟩ := Set.mem_mul.mp hx
    refine ⟨finProdFinEquiv (i,j), ?_⟩
    change affinePresentationValue ζ hz hq hF (denseAffineRawPolynomial
      (denseAffinePacketMul (w := a.width+(b.width+v)) f (a.rows (finProdFinEquiv.symm (finProdFinEquiv (i,j))).1)
        (b.rows (finProdFinEquiv.symm (finProdFinEquiv (i,j))).2))) = _
    rw [Equiv.symm_apply_apply]
    exact denseAffinePacketMul_value ζ hz hq hF f hf le_rfl (a.rows i) (b.rows j)

theorem AffineDensePacketList.span_pow (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (a : AffineDensePacketList K q) (n : ℕ) :
    (a.pow f n).span ζ hz hq hF = (a.span ζ hz hq hF) ^ n := by
  induction n with
  | zero => exact span_one ζ hz hq hF
  | succ n ih => rw [AffineDensePacketList.pow,span_mul ζ hz hq hF f hf,ih,pow_succ']

theorem affineGeneratedIdeal_span (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (xs : List (RetainedPrimeFactor K q)) :
    (affineGeneratedIdeal f xs).span ζ hz hq hF =
      (xs.map (fun p => (p.packets.span ζ hz hq hF)^p.effective)).prod := by
  induction xs with
  | nil => exact AffineDensePacketList.span_one ζ hz hq hF
  | cons p ps ih =>
    rw [affineGeneratedIdeal, AffineDensePacketList.span_mul ζ hz hq hF f hf,
      AffineDensePacketList.span_pow ζ hz hq hF f hf, ih, List.map_cons, List.prod_cons]

variable [FiniteDimensional (RatFunc K) (CoverFunctionField F q)]
variable [IsGalois (RatFunc K) (CoverFunctionField F q)]

/-- Interpret the supplied lower coefficient rows in the actual downstairs
residue field. The leading 1 is inserted by the polynomial lift. -/
noncomputable def RetainedPrimeFactor.residueFactor (a : RetainedPrimeFactor K q) :
    (AdjoinRoot a.scalar.value)[X] :=
  (affinePrimeMonicLift a.lower).map (AdjoinRoot.mk a.scalar.value)

omit [NeZero q] [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem retainedPrimeBase_irred (p : P) : Irreducible (affinePrimeBasePolynomial p) := by
  have H := affinePrimeBasePolynomial_monic p
  have hp : (Ideal.span {affinePrimeBasePolynomial p}).IsPrime := by
    rw [affinePrimeBasePolynomial_span]
    infer_instance
  exact ((Ideal.span_singleton_prime H.ne_zero).mp hp).irreducible

/-- The input label authenticates the downstairs prime and the actual
residue map of the given monic fibre factor. It says nothing about an
output polynomial-module presentation or basis. -/
structure RetainedPrimeFactor.Authentic (a : RetainedPrimeFactor K q) (p : P)
    (W : SplitCoverDivisor F q) : Prop where
  downstairs : a.scalar.value = affinePrimeBasePolynomial p
  fibreIrreducible : Irreducible a.residueFactor
  fibreDvd : a.residueFactor ∣ (equation F q).map (AdjoinRoot.mk a.scalar.value)
  centre :
    let _ : Fact (Irreducible a.scalar.value) := ⟨by rw [downstairs]; exact retainedPrimeBase_irred p⟩
    RingHom.ker (affineFiberResidue ζ hz hq hF (AdjoinRoot.mk a.scalar.value)
      a.residueFactor fibreDvd) = p.asIdeal
  signed : a.signed = preparedPrincipalFinite W p
  effective : a.effective = correctedAffineExponent (preparedPrincipalFinite W) p

/-- Generates the prime packet's literal span from the fibre tag and its
lower dense coefficient lifts, not from externally proposed rows. -/
theorem RetainedPrimeFactor.Authentic.packets_span (a : RetainedPrimeFactor K q)
    (p : P) (W : SplitCoverDivisor F q) (h : RetainedPrimeFactor.Authentic ζ hz hq hF a p W) :
    a.packets.span ζ hz hq hF = p.asIdeal := by
  let : Fact (Irreducible (denseCertificatePolynomial a.base)) := ⟨by
    change Irreducible a.scalar.value
    rw [h.downstairs]
    exact retainedPrimeBase_irred p⟩
  have hx : (affinePrimeMonicLift a.lower).map (AdjoinRoot.mk (denseCertificatePolynomial a.base))
      = a.residueFactor := rfl
  have H := denseAffinePrimeTriangular_basis ζ hz hq hF a.base a.lower a.residueFactor hx h.fibreDvd
  have E := affineFiberPrimeGenerators_ker ζ hz hq hF (denseCertificatePolynomial a.base)
    a.residueFactor h.fibreDvd _ hx
  have hc := h.centre
  exact H.1.trans (E.symm.trans hc)

omit [NeZero q] [Fact (Irreducible (coverKummerPolynomial F q))]
  [FiniteDimensional (RatFunc K) L] [IsGalois (RatFunc K) L] in
private theorem affineGeneratedScalars_actual (ps : List P) (hn : ps.Nodup)
    (x : P → RetainedPrimeFactor K q) (e : P →₀ ℕ)
    (e₀ : RetainedPrimeFactor K q → ℕ) [DecidableEq P]
    (hs : e.support ⊆ ps.toFinset)
    (hb : ∀ p ∈ ps, (x p).scalar.value = affinePrimeBasePolynomial p)
    (he : ∀ p ∈ ps, e₀ (x p) = e p) :
    (affineGeneratedScalars e₀ (ps.map x)).value = affineBaseDenominator e := by
  classical
  rw [affineGeneratedScalars_value,List.map_map,← List.prod_toFinset _ hn]
  calc
    _ = ∏ p ∈ ps.toFinset, affinePrimeBasePolynomial p ^ e p := by
      apply Finset.prod_congr rfl
      intro p hp
      exact congrArg₂ (·^·) (hb p (List.mem_toFinset.mp hp)) (he p (List.mem_toFinset.mp hp))
    _ = _ := (Finsupp.prod_of_support_subset e hs
      (fun p (n : ℕ) => affinePrimeBasePolynomial p ^ n) (fun _ _ => pow_zero _)).symm

/-- A single duplicate-free support list accounts for both the corrected
effective exponents and the original negative part. Extra places
with zero exponents are harmless and need not be filtered at runtime. -/
theorem retainedGeneratedLevel_auth (W : SplitCoverDivisor F q)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (ps : List P) (hn : ps.Nodup) (x : P → RetainedPrimeFactor K q)
    [DecidableEq P]
    (he : (correctedAffineExponent (preparedPrincipalFinite W)).support ⊆ ps.toFinset)
    (hneg : ((preparedPrincipalFinite W).mapRange (fun z => (-z).toNat) (by simp)).support ⊆ ps.toFinset)
    (D : SplitKummerInfinityData F q d) (hzD : IsPrimitiveRoot D.zeta q)
    (ha : ∀ p ∈ ps, RetainedPrimeFactor.Authentic D.zeta hzD hq hF (x p) p W) :
    RetainedJointLevel.Authentic D hzD hq hF
      (retainedGeneratedLevel f (ps.map x) (preparedPrincipalInfinity W)) W := by
  refine ⟨?_,?_,?_,rfl⟩
  · let e := correctedAffineExponent (preparedPrincipalFinite W)
    change (affineGeneratedIdeal f (ps.map x)).span D.zeta hzD hq hF = effectiveAffineIdeal e
    rw [affineGeneratedIdeal_span D.zeta hzD hq hF f hf,List.map_map,← List.prod_toFinset _ hn]
    calc
      _ = ∏ p ∈ ps.toFinset, p.asIdeal ^ e p := by
        apply Finset.prod_congr rfl
        intro p hp
        have h := ha p (List.mem_toFinset.mp hp)
        exact congrArg₂ (·^·) (RetainedPrimeFactor.Authentic.packets_span D.zeta hzD hq hF _ p W h) h.effective
      _ = _ := (Finsupp.prod_of_support_subset e he
        (fun p (n : ℕ) => p.asIdeal ^ n) (fun _ _ => pow_zero _)).symm
  · exact affineGeneratedScalars_actual ps hn x _ _ he
      (fun p hp => (ha p hp).downstairs) (fun p hp => (ha p hp).effective)
  · apply affineGeneratedScalars_actual ps hn x _ _ hneg
    · exact fun p hp => (ha p hp).downstairs
    · intro p hp
      change (-(x p).signed).toNat = (-(preparedPrincipalFinite W p)).toNat
      rw [(ha p hp).signed]

section RetainedCaller

variable [DecidableEq K]

/-- Only legal input prime/fibre lists and the signed infinity requests
are fed to the retained search. All other level packets are generated. -/
structure RetainedGeneratedInput (K : Type) (q : ℕ) where
  primes : List (RetainedPrimeFactor K q)
  req : Fin q → ℤ

def RetainedGeneratedInput.level (A : RetainedGeneratedInput K q) (f : Fin v → K) :
    RetainedJointLevel K q := retainedGeneratedLevel f A.primes A.req

/-- Prime support, place-specific fibre labels and exact signed/corrected
exponents are explicit input conditions; no aggregate matrix, generator
span, or scalar packet is assumed. -/
def RetainedGeneratedInput.Authentic (D : SplitKummerInfinityData F q d)
    (hzD : IsPrimitiveRoot D.zeta q) (A : RetainedGeneratedInput K q)
    (W : SplitCoverDivisor F q) : Prop :=
  A.req = preparedPrincipalInfinity W ∧
  ∃ (ps : List P) (x : P → RetainedPrimeFactor K q),
    A.primes = ps.map x ∧ ps.Nodup ∧
    (∀ p ∈ (correctedAffineExponent (preparedPrincipalFinite W)).support, p ∈ ps) ∧
    (∀ p ∈ ((preparedPrincipalFinite W).mapRange (fun z => (-z).toNat) (by simp)).support, p ∈ ps) ∧
    ∀ p ∈ ps, RetainedPrimeFactor.Authentic D.zeta hzD hq hF (x p) p W

omit [DecidableEq K] in
theorem RetainedGeneratedInput.Authentic.level (D : SplitKummerInfinityData F q d)
    (hzD : IsPrimitiveRoot D.zeta q) (A : RetainedGeneratedInput K q) (W : SplitCoverDivisor F q)
    (auth : RetainedGeneratedInput.Authentic hq hF D hzD A W)
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F) :
    RetainedJointLevel.Authentic D hzD hq hF (A.level f) W := by
  classical
  obtain ⟨hr,ps,x,hx,hn,he,hneg,ha⟩ := auth
  unfold RetainedGeneratedInput.level
  rw [hr,hx]
  exact retainedGeneratedLevel_auth hq hF W f hf ps hn x
    (fun p hp => List.mem_toFinset.mpr (he p hp))
    (fun p hp => List.mem_toFinset.mpr (hneg p hp)) D hzD ha

/-- Executable reference for all legal levels, with no supplied product
generator families or scalar packets. A level can be generated when
first queried by the retained binary controller. -/
def runRetainedJointFromPrimes (d : ℕ) (ζ : K) (f : Fin v → K)
    (A : ℕ → RetainedGeneratedInput K q) (N : ℕ) :
    Option (JointRetainedSelected (fun t => (A t).level f)) :=
  runRetainedJoint d ζ f (fun t => (A t).level f) N

/-- Every checked selection and signed correction result holds directly
with only the genuine per-place inputs: no redundant proof that the
generated aggregate spans and scalar products are right is required. -/
theorem runRetainedJointFromPrimes_exact (D : SplitKummerInfinityData F q d)
    (hzD : IsPrimitiveRoot D.zeta q)
    (N : ℕ) (divisors : ℕ → SplitCoverDivisor F q) (Wlast : SplitCoverDivisor F q)
    (hW : splitCoverDivisorDegree Wlast = 0)
    (correction : ℕ → Lˣ)
    (hD : ∀ t, t+1 < N → divisors t =
       principalLambda (coverPrincipalFinsuppDeck D).toAddMonoidHom (divisors (t+1)) +
         coverPrincipalFinsupp D (correction t))
    (Cval Bval : ℕ → Lˣ) (Crows Brows : ℕ → CorrectionRows K)
    (hC : ∀ t, correctionRowValue F q (Crows t) = (Cval t : L))
    (hB : ∀ t, correctionRowValue F q (Brows t) = (Bval t : L))
    (f : Fin v → K) (hf : denseCertificatePolynomial f = F)
    (A : ℕ → RetainedGeneratedInput K q)
    (auth : ∀ t < N, RetainedGeneratedInput.Authentic hq hF D hzD (A t)
      (preparedS2Target D (retainedPrincipalTarget D N divisors Wlast) Cval Bval t)) :
    let Z := retainedPrincipalTarget D N divisors Wlast
    let T := preparedS2Target D Z Cval Bval
    let out := runRetainedJointFromPrimes d D.zeta f A N
    (out = none ↔ ∀ t < N, ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) ∧
    (∀ v, out = some v →
      let r := retainedJointRows Crows Brows v
      let p := retainedCircuitRows F q r
      v.1 < N ∧ p.num ≠ 0 ∧ p.den ≠ 0 ∧
        (∃ g h : Lˣ, correctionRowValue F q r.sectionFunction = (g : L) ∧
          coverPrincipalFinsupp D g = T v.1 ∧
          h = PrincipalCircuit.principalCorrection (Cval v.1) (Bval v.1) g ∧
          retainedCorrectionValue F q r = (h : L) ∧ coverPrincipalFinsupp D h = Z v.1) ∧
        ∀ t, v.1 < t → t < N → ¬ ∃ g : Lˣ, coverPrincipalFinsupp D g = Z t) :=
  runRetainedJointReduced_rows_exact D hzD hq hF N divisors Wlast hW correction hD Cval Bval
    Crows Brows hC hB f hf (fun t => (A t).level f)
    (fun t ht => RetainedGeneratedInput.Authentic.level hq hF D hzD (A t) _ (auth t ht) f hf)

end RetainedCaller

end Geometric

end PrimeFieldFactorization.RiemannRoch
