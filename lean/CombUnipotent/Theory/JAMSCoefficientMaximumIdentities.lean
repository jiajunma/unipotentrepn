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

theorem positive_derivative_interval {g : ℝ → ℝ} {z : ℝ} (hg : HasDerivAt g z 0) (hz : 0 < z)
    (h0 : g 0 = 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ Ioo 0 t, 0 < g x := by
  have hev : {x : ℝ | 0 < x⁻¹ • (g (0 + x) - g 0)} ∈ 𝓝[>] (0 : ℝ) :=
    hg.tendsto_slope_zero_right.eventually (lt_mem_nhds hz)
  obtain ⟨t, ht, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  refine ⟨t, ht, ?_⟩
  intro x hx
  have hpos : 0 < x⁻¹ • (g (0 + x) - g 0) := hsub ⟨hx.1, le_of_lt hx.2⟩
  rw [zero_add, h0, sub_zero, smul_eq_mul] at hpos
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hx.1)).mp hpos

end BMSZ.Theory.Paper.JAMS.CompactTest
