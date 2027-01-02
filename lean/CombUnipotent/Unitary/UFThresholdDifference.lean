import CombUnipotent.Unitary.UFThresholdCentered
import CombUnipotent.Unitary.UFRayleighEstimate
import CombUnipotent.Unitary.UFRayleighShiftForm
import CombUnipotent.Unitary.UFRayleighShiftUnit
import CombUnipotent.Unitary.UFRayleighShift
import CombUnipotent.Unitary.UFThresholdModel
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Expectations on the original and perturbed unit control the new residual. -/
theorem rayleigh_threshold_difference (T : ℕ → V →ₗ[ℝ] V) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (hs : ∀ i, N ≤ i → ∀ x y, ⟪T i x, y⟫_ℝ = ⟪x, T i y⟫_ℝ) (β : ℝ) (t : ℝ) (ht : 0 < t) (hb : t * (M + |β|) ≤ 1 / 2) (i : ℕ) (hi : N ≤ i) (v : V) (hv : ‖v‖ = 1) (ε : ℝ) (he : 0 < ε) (hlo : β - ε < ⟪T i v, v⟫_ℝ) (hup : ⟪T i (rayleighUnit (rayleighStep (rayleighShift (T i) β) t v)), (rayleighUnit (rayleighStep (rayleighShift (T i) β) t v))⟫_ℝ ≤ β + ε) : t * ‖T i v - β • v‖ ^ 2 ≤ 4 * ε := by
  rw [← rayleigh_shift (T i) β v]
  apply rayleigh_step_estimate (rayleighShift (T i) β) (M + |β|)
    (rayleigh_shift_bound (T i) β M (hT i hi))
    (rayleigh_shift_form (T i) β (hs i hi)) t ht hb v hv ε he.le
  · rw [rayleigh_shift_unit (T i) β v hv]
    linarith
  · have hu : ‖rayleighUnit (rayleighStep (rayleighShift (T i) β) t v)‖ = 1 :=
      rayleigh_threshold_centered T N M hT β t ht hb i hi v hv
    rw [rayleigh_shift_unit (T i) β _ hu]
    linarith

end BMSZ.Theory.Paper.JAMS
