import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Normed.Operator.Basic

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Filter Set
open scoped Topology Classical

variable {K V : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A positive power suppresses all the tails. -/
theorem compact_peak_exponent (a r N : ℝ) (ha : 0 ≤ a) (har : a < r) (hn : 0 < N) : ∃ m : ℕ, 0 < m ∧ 8 * N * a^m ≤ r^m := by
  have hr : 0 < r := lt_of_le_of_lt ha har
  have hq0 : 0 ≤ a / r := div_nonneg ha hr.le
  have hq1 : a / r < 1 := (div_lt_one hr).2 har
  have hlim : Tendsto (fun m : ℕ => (a / r) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
  have hlim' : Tendsto (fun m : ℕ => 8 * N * (a / r) ^ m) atTop (𝓝 0) := by
    simpa using hlim.const_mul (8 * N)
  have hev : ∀ᶠ m : ℕ in atTop, 8 * N * (a / r) ^ m < 1 :=
    hlim'.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨m, hm, hmpos⟩ := (hev.and (eventually_gt_atTop 0)).exists
  refine ⟨m, hmpos, ?_⟩
  have hpow : 0 < r ^ m := pow_pos hr m
  have hm' : (8 * N * a ^ m) / r ^ m < 1 := by
    have heq : (8 * N * a ^ m) / r ^ m = 8 * N * (a / r) ^ m := by
      rw [div_pow]
      ring
    rw [heq]
    exact hm
  exact ((div_lt_one hpow).mp hm').le

end BMSZ.Theory.Paper.JAMS
