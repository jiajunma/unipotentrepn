import CombUnipotent.Analysis.NativeSmoothChains
import CombUnipotent.Theory.GoodIntegralOscillatorOrdinarySimple

/-! # Smooth quotients of the native category in the scalar application -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
open Theory.GoodIntegral.OscillatorChoice.Rallis

variable {A : ClassicalGroup}

theorem smooth_simple_quotients (d : A.CoverData) :
    OrdinaryPair.SimpleQuotients (smoothCategory d).cw :=
  fun _ h _ t _ ↦ smooth_quotient h t

end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup
