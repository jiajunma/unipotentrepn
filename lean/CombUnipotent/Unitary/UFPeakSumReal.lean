import CombUnipotent.Unitary.UFPeakExpand
import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The numerator as a sum of real matrix coefficients. -/
theorem unitaryPeak_sum_re [Fintype ι] (D : K →* (V ≃ₗᵢ[ℂ] V)) (v : ι → V) (hv : ∀ i, ‖v i‖ = 1) (k : K) : (∑ i : ι, ‖v i + D k (v i)‖ ^ 2) = 2 * (Fintype.card ι : ℝ) + 2 * (∑ i : ι, (inner ℂ (v i) (D k (v i))).re) := by
  rw [sum_sq_norm_of_add v (fun i => D k (v i))]
  simp only [(D k).norm_map, hv, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

end BMSZ.Theory.Paper.JAMS
