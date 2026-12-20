import FactorizationAlgebra.ConductorRawBetaSymbol
import FactorizationAlgebra.ConductorComputedBetaListSymbol
import PrimeFieldFactorization.ConductorUniformSignedIngress

namespace PrimeFieldFactorization.ConductorUniformSignedIngress
open PrimeFieldTapeLedger
open PrimeFieldTapeLedger.ReducedAddTape
open PrimeFieldTapeLedger.ReducedAddTape.ConductorUniformSignedIngress
open PrimeFieldFactorization.ConductorComputedBetaListSymbol (SignedPacket)
open PrimeFieldFactorization.ConductorRawBetaSymbol (signed_value)
open QuadraticConductorBatch (reduceInt)

structure RawField where
  value : Int
  width : Nat
  fits : value.natAbs<2^width

def RawField.field (a : RawField) : Field := ⟨a.width,a.value.natAbs,decide (a.value<0),a.fits⟩

def fields (as : List RawField) : List Field := as.map RawField.field

def coefficientWords (n q : Nat) (as : List RawField) : List Bool :=
  as.flatMap fun a => canonicalBits n (reduceInt q a.value)

private theorem words_exact (n q : Nat) (qp : 0<q) (as : List RawField) :
    words n q (fields as)=coefficientWords n q as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [words,fields,RawField.field,coefficientWords,signed_value q qp]
    exact ih

/-- Uniform fixed-head input bridge. Actual Euclidean coefficient words
are written on the two egress tapes in the order of the flat source.
The same authenticated q scratch is restored after every field; there
is no fresh work frame per field. Coefficient words can be taken from
the live emit boundary; this theorem does not reclaim downstream
affine/power/list workspaces. -/
theorem signed_integer_stream (n q : Nat) (tail : List Cell) (as : List RawField)
    (past rest : List Token) (sp mp : List Bool) (aux : Aux) (fit : q<2^n) (qp : 0<q) :
    ∃ qs : List Bool, qs.length=widths (fields as) ∧
      ChargedSegment ReducedAddTape.ConductorUniformSignedIngress.tick (.await ⟨past,tape (fields as)++ .stop::rest⟩ (zeroCore n q tail) sp mp aux)
        (.stopped ⟨.stop::(tape (fields as)).reverse++past,rest⟩ (zeroCore n q tail)
          (((fields as).map Field.negative).reverse++sp) ((magnitudes (fields as)).reverse++mp)
          ⟨qs++aux.qoutL,qs++aux.qoutR,(coefficientWords n q as).reverse++aux.destL,
            (coefficientWords n q as).reverse++aux.destR⟩)
        [] (streamCost n (fields as)) := by
  simpa only [words_exact n q qp as] using stream n q tail (fields as) past rest sp mp aux fit qp

/-- Select the original two signed integer fields for a beta packet.
The exponent and affine packet data remain in the prior input contract,
not erased or implicitly produced by this ingress. -/
structure RawPacket where
  packet : SignedPacket
  (widthL widthR : Nat)
  fitL : packet.word.1.natAbs<2^widthL
  fitR : packet.word.2.natAbs<2^widthR

def RawPacket.coefficients (d : RawPacket) : List RawField :=
  [⟨d.packet.word.1,d.widthL,d.fitL⟩,⟨d.packet.word.2,d.widthR,d.fitR⟩]

def betaFields (ds : List RawPacket) : List Field := fields (ds.flatMap RawPacket.coefficients)

def betaWords (n q : Nat) (ds : List RawPacket) : List Bool :=
  ds.flatMap fun d => canonicalBits n (reduceInt q d.packet.word.1)++
    canonicalBits n (reduceInt q d.packet.word.2)

private theorem beta_words (n q : Nat) (ds : List RawPacket) :
    coefficientWords n q (ds.flatMap RawPacket.coefficients)=betaWords n q ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [coefficientWords,RawPacket.coefficients,betaWords,List.append_assoc] at ih ⊢
                    exact ih

/-- This serial producer is aligned to the exact coefficient words
expected by the existing signed beta packets, in their original list
and coordinate order. The cursor, staging/egress heads, and modulus
scratch are fixed in number. No end-to-end fixed-tape affine fold,
physical site discovery, or fast cost bound is asserted. -/
theorem beta_coefficient_stream (n q : Nat) (tail : List Cell) (ds : List RawPacket)
    (past rest : List Token) (sp mp : List Bool) (aux : Aux) (fit : q<2^n) (qp : 0<q) :
    ∃ qs : List Bool, qs.length=widths (betaFields ds) ∧
      ChargedSegment ReducedAddTape.ConductorUniformSignedIngress.tick (.await ⟨past,tape (betaFields ds)++ .stop::rest⟩ (zeroCore n q tail) sp mp aux)
        (.stopped ⟨.stop::(tape (betaFields ds)).reverse++past,rest⟩ (zeroCore n q tail)
          (((betaFields ds).map Field.negative).reverse++sp) ((magnitudes (betaFields ds)).reverse++mp)
          ⟨qs++aux.qoutL,qs++aux.qoutR,(betaWords n q ds).reverse++aux.destL,
            (betaWords n q ds).reverse++aux.destR⟩)
        [] (streamCost n (betaFields ds)) := by
  have H := signed_integer_stream n q tail (ds.flatMap RawPacket.coefficients) past rest sp mp aux fit qp
  simpa only [betaFields,beta_words n q ds] using H

end PrimeFieldFactorization.ConductorUniformSignedIngress
