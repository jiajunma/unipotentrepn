import CombUnipotent.Unitary.UFRayleighUnitStep
import CombUnipotent.Unitary.UFRayleighShiftBound
import CombUnipotent.Unitary.UFThresholdModel
import CombUnipotent.Unitary.UFRayleighModel

noncomputable section

namespace BMSZ.Theory.Paper.JAMS

open Set
open scoped Classical InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- On the specified tail the normalized correction is a unit. -/
theorem rayleigh_threshold_centered (T : ℕ → V →ₗ[ℝ] V) (N : ℕ) (M : ℝ) (hT : ∀ i, N ≤ i → ∀ v, ‖T i v‖ ≤ M * ‖v‖) (β : ℝ) (t : ℝ) (ht : 0 < t) (hb : t * (M + |β|) ≤ 1 / 2) (i : ℕ) (hi : N ≤ i) (v : V) (hv : ‖v‖ = 1) : ‖(rayleighUnit (rayleighStep (rayleighShift (T i) β) t v))‖ = 1 := by
  exact rayleigh_unit_step (rayleighShift (T i) β) (M + |β|)
    (rayleigh_shift_bound (T i) β M (hT i hi)) t ht hb v hv

end BMSZ.Theory.Paper.JAMS
