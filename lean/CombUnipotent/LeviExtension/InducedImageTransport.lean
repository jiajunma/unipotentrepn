import CombUnipotent.LeviExtension.InducedImageAdd
import CombUnipotent.LeviExtension.InducedImageMeasurable
import CombUnipotent.LeviExtension.InducedImageModel

noncomputable section

namespace BMSZ.Theory.LeviExtension.MatrixImage

open MeasureTheory MeasureTheory.Measure
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- Any ambient map acting by an additive shear fixes the pushed measure. -/
theorem radical_chart_transport (X Z : Submodule ℝ (Matrix κ κ ℂ)) [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace (Matrix κ κ ℂ)] [BorelSpace (Matrix κ κ ℂ)] (μ : Measure X) [SFinite μ] [μ.IsAddLeftInvariant] (ν : Measure Z) [SFinite ν] [ν.IsAddLeftInvariant] (T : Matrix κ κ ℂ → Matrix κ κ ℂ) (hT : Measurable T) (a : X) (t : X → Z) (ht : Measurable t) (hf : ∀ z : X × Z, T (radicalChart X Z z) = radicalChart X Z (a + z.1, t z.1 + z.2)) : ((μ.prod ν).map (radicalChart X Z)).map (T) = ((μ.prod ν).map (radicalChart X Z)) := by
  letI : MeasurableAdd₂ X := radical_subspace_addition X
  letI : MeasurableAdd₂ Z := radical_subspace_addition Z
  have h := (radical_additive_base μ a).1
  let F : X × Z → Matrix κ κ ℂ := radicalChart X Z
  let g : X × Z → X × Z := fun z => (a + z.1, t z.1 + z.2)
  have hg : MeasurePreserving g (μ.prod ν) (μ.prod ν) :=
    radical_measure_step μ ν (fun x => a + x) h t ht
  have hF : Measurable F := radical_chart_measurable X Z
  have hcomp : T ∘ F = F ∘ g := by
    funext z
    exact hf z
  change ((μ.prod ν).map F).map T = (μ.prod ν).map F
  rw [Measure.map_map hT hF, hcomp, ← Measure.map_map hF hg.measurable, hg.map_eq]

end BMSZ.Theory.LeviExtension.MatrixImage
