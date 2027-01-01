import CombUnipotent.Unitary.UFPeakModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Module
open scoped Classical InnerProductSpace Topology

variable {K V ι : Type} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A translated sum has the same norm for the inverse action. -/
theorem unitaryPeak_inverse_norm (D : K →* (V ≃ₗᵢ[ℂ] V)) (x : V) (k : K) : ‖x + D k⁻¹ x‖ = ‖x + D k x‖ := by
  have h1 : D k (D k⁻¹ x) = x := by
    have h2 : (D k * D k⁻¹) x = (1 : V ≃ₗᵢ[ℂ] V) x := by
      rw [← map_mul, mul_inv_cancel, map_one]
    exact h2
  have h3 : D k (x + D k⁻¹ x) = x + D k x := by
    rw [map_add, h1, add_comm]
  rw [← h3]
  exact ((D k).norm_map (x + D k⁻¹ x)).symm

end BMSZ.Theory.Paper.JAMS
