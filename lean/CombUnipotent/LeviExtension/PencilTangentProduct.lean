import CombUnipotent.LeviExtension.CayleyPathZero
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! # Apply Leibniz and then evaluate constant terms -/

noncomputable section
namespace BMSZ.Theory.LeviExtension.Effective
open Module BMSZ.Orbit.Eigenflag MvPowerSeries
open scoped TensorProduct

/-- Apply Leibniz and then evaluate constant terms. -/
theorem pencil_tangent_product (f : MvPowerSeries Unit ℂ) (g : MvPowerSeries Unit ℂ) :
    origin Unit ℂ (pderiv () (f * g)) =
      origin Unit ℂ f * origin Unit ℂ (pderiv () g) +
        origin Unit ℂ (pderiv () f) * origin Unit ℂ g := by
  have h := (pderiv ()).leibniz f g
  simp only [smul_eq_mul] at h
  rw [h]
  simp only [map_add, map_mul]
  rw [mul_comm (origin Unit ℂ g) (origin Unit ℂ (pderiv () f))]

end BMSZ.Theory.LeviExtension.Effective
