import CombUnipotent.LeviExtension.InducedDifferenceModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Filter
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The determinant of the forward curve tends to one. -/
theorem factor_det_limit (F : ℝ → Matrix κ κ ℂ) (h0 : F 0 = 1) (hc : ContinuousAt F 0) :
    Tendsto (fun t => (F t).det) (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
  have hF : Tendsto F (𝓝[≠] (0 : ℝ)) (𝓝 (F 0)) :=
    hc.tendsto.mono_left nhdsWithin_le_nhds
  have hdet : Tendsto (fun t => (F t).det) (𝓝[≠] (0 : ℝ))
      (𝓝 ((F 0).det)) :=
    (continuous_id.matrix_det.tendsto (F 0)).comp hF
  rw [h0, Matrix.det_one] at hdet
  exact hdet

end BMSZ.Theory.LeviExtension
