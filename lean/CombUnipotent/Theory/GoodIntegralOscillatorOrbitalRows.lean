import CombUnipotent.Theory.GoodIntegralOscillatorOrbitalKernel
import CombUnipotent.Theory.GoodIntegralOscillatorSmaller

/-! # The actual upper and lower families of the Rallis comparison -/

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


namespace Orbital
open SiegelDistribution
open SiegelSeed ClassicalSpace CompactFrame
open scoped SchwartzMap
attribute [local instance] locally σfinite inv
open ClassicalGroup.Family
variable (P : SiegelProblem)

theorem upper (i : Cases P.s P.xs) :
    UnitaryForm (fun g ↦ residual (P.family.d i).ambient g)
      (Average.haar (P.family.d i) (SiegelVacuum.upper P.setup i P.family)) :=
  strict_of_simple _ (P.family.phase i) (nativeFrame P.factors.chart.frame.native)
    (P.family.simple i)

theorem lower (hc : P.s = .Cstar) (Z : P.family.Residue (Lower P.xs)) (j : Lower P.xs)
    (v : Z.space j) :
    Positive.Nonnegative
      (Average.haar (Z.d j) (SiegelVacuum.lower Z P.setup P.factors.k hc j) v v) :=
  haar _ (Z.phase j) (nativeFrame P.factors.chart.frame.native) v

theorem lower_strict (hc : P.s = .Cstar) (Z : P.family.Residue (Lower P.xs)) (j : Lower P.xs)
    (hi : Positive.Irreducible (trivialFull (Z.d j).ambient)) :
    UnitaryForm (fun g ↦ residual (Z.d j).ambient g)
      (Average.haar (Z.d j) (SiegelVacuum.lower Z P.setup P.factors.k hc j)) :=
  strict_of_simple _ (Z.phase j) (nativeFrame P.factors.chart.frame.native) hi

end Orbital
end OscillatorChoice.Rallis

end BMSZ.Theory.GoodIntegral
