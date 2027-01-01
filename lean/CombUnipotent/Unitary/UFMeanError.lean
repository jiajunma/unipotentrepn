import CombUnipotent.Unitary.UFMeanInside
import CombUnipotent.Unitary.UFMeanOutside
import CombUnipotent.Unitary.UFMeanMass
import CombUnipotent.Unitary.UFMeanPass
import CombUnipotent.Unitary.UFMeanNormScale
import CombUnipotent.Unitary.UFMeanModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical Topology

variable {K V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A common mass bound gives a uniform approximation on all eligible vectors. -/
theorem compact_mean_error (w : V) (t : K → ℝ) (x : K → V) (c : ℝ) (y : V) (ht : ∀ k, 0 ≤ t k) (hc : 0 < c) (hm : compactMean t x c y) (O : Set K) (e : ℝ) (he : 0 ≤ e) (hsmall : 8*e ≤ c) (hoff : ∀ k, k ∉ O → t k ≤ e) (hx : ∀ k, ‖x k‖ ≤ ‖w‖) (hnear : ∀ k ∈ O, ‖x k - w‖ ≤ ‖w‖/4) : ‖y-w‖ ≤ ‖w‖/2 := by
  have hlim : ‖c • y - c • w‖ ≤ c * (‖w‖ / 4) + 2 * e * ‖w‖ :=
    compact_residual_limit (fun v : V => ‖v‖) continuous_norm
      (fun u v => norm_add_le u v)
      (fun a v ha => compact_mean_norm_smul a v ha)
      w (‖w‖ / 4) (2 * e * ‖w‖) t x c y hm
      (fun k => by
        by_cases hk : k ∈ O
        · exact compact_mean_near w (x k) (t k) e (ht k) he (hnear k hk)
        · exact compact_mean_far w (x k) (t k) e (ht k) (hoff k hk) (hx k))
  rw [← smul_sub, compact_mean_norm_smul c (y - w) hc.le] at hlim
  have hmul : c * ‖y - w‖ ≤ c * (‖w‖ / 2) :=
    hlim.trans (compact_mean_mass c e ‖w‖ hc hsmall (norm_nonneg w))
  exact (mul_le_mul_iff_right₀ hc).mp hmul

end BMSZ.Theory.Paper.JAMS
