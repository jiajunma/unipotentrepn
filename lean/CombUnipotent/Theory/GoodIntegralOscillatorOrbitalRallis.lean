import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalTests
import CombUnipotent.Theory.GoodIntegralOscillatorTubeComplete
import CombUnipotent.Theory.SiegelLengthOnGroup

/-! # The quaternionic residual comparison with one ambient closed-range input -/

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

open ClassicalGroup.Family
namespace LowerFamily
variable (P : SiegelProblem) (hc : P.s = .Cstar)

theorem of_simple (hi : SiegelResidual.Simple (Z P hc)) (c : CW.ClosedAt P.R) : P.Rallis :=
  SiegelLength.by_bounds_at P c (Tube.complete_bounds P hc)
    fun _ ↦ tests_of_simple P hc hi

theorem of_simple_full (hi : SiegelResidual.Simple (Z P hc)) (c : CW.FullAt P.R) : P.Rallis :=
  Tube.complete_rallis P hc c (tests_of_simple P hc hi)

theorem exact_of_simple (hi : SiegelResidual.Simple (Z P hc)) (c : CW.ClosedRange)
    (i : Characters P.s) (r : ℕ) :
    SiegelResidual.AtMost (P.factors.series i).τ r ↔ P.xs.sum+1 ≤ r :=
  Tube.complete_exact P hc c (tests_of_simple P hc hi) i r

end LowerFamily
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
