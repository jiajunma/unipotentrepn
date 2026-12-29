import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! # Normalization and the second derivative test for a compact coefficient -/

noncomputable section

namespace BMSZ.Theory.Paper.JAMS.CompactTest
open Set Filter
open scoped Topology

theorem compact_peak {G : Type} [TopologicalSpace G] {K : Set G} {x : G} (hk : IsCompact K)
    (hx : x ∈ K) (f : G → ℂ) (hc : Continuous f) (hn : f x ≠ 0) :
    ∃ k ∈ K, f k ≠ 0 ∧ ∀ g ∈ K, ‖f g‖ ≤ ‖f k‖ := by
  obtain ⟨k, hkK, hmax⟩ := hk.exists_isMaxOn ⟨x, hx⟩ hc.norm.continuousOn
  have hpos : 0 < ‖f k‖ := lt_of_lt_of_le (norm_pos_iff.mpr hn) (hmax hx)
  exact ⟨k, hkK, norm_pos_iff.mp hpos, fun g hg => hmax hg⟩

theorem peak_scale {z w : ℂ} (hz : z ≠ 0) (hw : ‖w‖ ≤ ‖z‖) :
    (z⁻¹ * w).re ≤ 1 := by
  calc
    (z⁻¹ * w).re ≤ ‖z⁻¹ * w‖ := Complex.re_le_norm _
    _ = ‖z‖⁻¹ * ‖w‖ := by rw [norm_mul, norm_inv]
    _ ≤ ‖z‖⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (norm_nonneg _))
    _ = 1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)

end BMSZ.Theory.Paper.JAMS.CompactTest
