import CombUnipotent.Unitary.UFMeanTest
import CombUnipotent.Unitary.UFMeanNormScale
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Contraction of the norm passes to the normalized value. -/
theorem compact_mean_norm (w : V) (t : K → ℝ) (x : K → V) (c : ℝ) (y : V) (ht : ∀ k, 0 ≤ t k) (hc : 0 < c) (hm : compactMean t x c y) (hx : ∀ k, ‖x k‖ ≤ ‖w‖) : ‖y‖ ≤ ‖w‖ := by
  exact compact_mean_test (fun v : V => ‖v‖) continuous_norm norm_add_le
    (fun a v ha => compact_mean_norm_smul a v ha) w t x c y ht hc hm hx

end BMSZ.Theory.Paper.JAMS
