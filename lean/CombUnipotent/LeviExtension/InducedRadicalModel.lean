import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

noncomputable section

namespace BMSZ.Theory.LeviExtension

open MeasureTheory MeasureTheory.Measure
open scoped Classical ENNReal Topology

variable {X Y L N E P : Type} [MeasurableSpace X] [MeasurableSpace Y]
  [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E]
  [Group L] [MeasurableSpace L] [MeasurableMul₂ L]
  [Group P] [MeasurableSpace P] [MeasurableMul₂ P]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
  [MeasurableSpace N] [BorelSpace N]

/-- Adjoin one additive layer whose correction depends only on lower layers. -/
def radicalLayer (B : X → X → X) (p : X → X → E) (a x : X × E) : X × E :=
  (B a.1 x.1, a.2 + p a.1 x.1 + x.2)

/-- The unnormalized positive factor for inverse coordinates on the real radical. -/
def radicalJacobian (C : N ≃ₗ[ℝ] N) : ℝ≥0∞ :=
  ENNReal.ofReal |LinearMap.det C.toLinearMap|

/-- The measure transported in Levi-first order, retaining the full Levi group. -/
def leviChartMeasure (μ : Measure L) (ν : Measure N) (q : L × N → P) : Measure P :=
  (μ.prod ν).map q

end BMSZ.Theory.LeviExtension
