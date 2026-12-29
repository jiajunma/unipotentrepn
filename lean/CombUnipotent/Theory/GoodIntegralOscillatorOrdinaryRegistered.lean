import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryBilinear
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinaryWitness

/-! # The normalized pair behind the ordinary scalar test -/

noncomputable section

namespace BMSZ.Theory.GoodIntegral
open Analysis Analysis.SectionTen Analysis.SectionTen.InductionStep
open Analysis.Positive Analysis.Symplectic Analysis.Heisenberg Analysis.Symplectic.Two
open Analysis.StarExact Analysis.QuotientDual Analysis.OpenCell
open ClassicalGroup MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace OscillatorChoice.Rallis

attribute [local instance] model_poly polynormable_quotient first_quotient
  StarExact.full_smul StarExact.full_t2 dk_compact dk_count dk_right dk_finite dk_open



namespace Problem

variable (P : Problem)

/-- Choose the normalized oscillator on the two specified covers. -/
def normalizedModel : OscillatorChoice.Standard P.R P.S := by
  let h := P.r.oscillator P.s P.appears.matching
  exact ⟨h.choose,h.choose_spec.choose,h.choose_spec.choose_spec.1.some,
    P.r,P.s,h.choose_spec.choose_spec.2⟩

def howePair : GoodCoinvariant.Pair := OrdinaryPair.restricted P.normalizedModel

theorem of_bilinear (hc : P.howePair.Closed) (hh : P.howePair.Howe) : P.Ordinary :=
  ordinary_iff.mpr ⟨P.normalizedModel,OrdinaryPair.sufficient P.normalizedModel hc hh⟩

end Problem
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
