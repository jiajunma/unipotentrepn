import CombUnipotent.LeviExtension.InducedRadicalProd
import CombUnipotent.LeviExtension.InducedRadicalFibre
import CombUnipotent.LeviExtension.InducedRadicalModel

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

/-- The Levi-right coordinate change scales the product by the radical determinant. -/
theorem radical_levi_right (μ : Measure L) [SFinite μ] [μ.IsMulRightInvariant] (ν : Measure N) [ν.IsAddHaarMeasure] (Z : N → N → N) (hr : ∀ a, MeasurePreserving (fun x => Z x a) ν ν) (l : L) (C : N ≃ₗ[ℝ] N) (a : N) : (μ.prod ν).map (Prod.map (fun x : L => x * l) (fun y : N => Z (C.symm y) a)) = radicalJacobian C • (μ.prod ν) := by
  have hC : Continuous (fun y : N => C.symm y) :=
    C.symm.toLinearMap.continuous_of_finiteDimensional
  have hg : Measurable (fun y : N => Z (C.symm y) a) := by
    change Measurable ((fun x : N => Z x a) ∘ (fun y : N => C.symm y))
    exact (hr a).measurable.comp hC.measurable
  exact radical_product_scale μ ν (fun x : L => x * l) (measurePreserving_mul_right μ l)
    (fun y : N => Z (C.symm y) a) hg (radicalJacobian C)
    (radical_fibre_scale ν Z hr C a)

end BMSZ.Theory.LeviExtension
