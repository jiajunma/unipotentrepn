import CombUnipotent.Howe.OrderedMatrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Right logarithmic derivative of the ordered chart

The logarithmic derivative in real coordinates is the identity at the
origin. Precomposition with a smooth cutoff gives a globally smooth
matrix agreeing with its inverse in a neighborhood of zero.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell.Compact ContinuousLinearMap Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- Extend an inverse matrix near zero without choosing a radius in the statement. -/
theorem inverse_extension (J : Box n → Box n →L[ℝ] Box n) (hj : ContDiff ℝ ∞ J)
    (h0 : J 0 = 1) :
    ∃ R : Box n → Box n →L[ℝ] Box n, ContDiff ℝ ∞ R ∧ R 0 = 1 ∧
      ∀ᶠ x in 𝓝 0, J x * R x = 1 := by
  have hu : ∀ᶠ x in 𝓝 0, IsUnit (J x) :=
    (hj.continuous.tendsto 0).eventually (Units.isOpen.eventually_mem (h0.symm ▸ isUnit_one))
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp hu
  let β : ContDiffBump (0 : Box n) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  let u (x : Box n) := J (β x • x)
  have hc : ContDiff ℝ ∞ u := hj.comp (β.contDiff.smul contDiff_id)
  have hv (x : Box n) : IsUnit (u x) := by
    by_cases hx : x ∈ Metric.ball (0 : Box n) r
    · apply hs
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg β.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) β.le_one).trans_lt hx
    simp only [u, β.zero_of_le_dist (le_of_not_gt hx), zero_smul, h0, isUnit_one]
  refine ⟨fun x ↦ Ring.inverse (u x), contDiff_iff_contDiffAt.mpr (fun x ↦ ?_), ?_, ?_⟩
  · exact (contDiffAt_ringInverse ℝ (hv x).unit).comp x hc.contDiffAt
  · simp [u, h0]
  filter_upwards [hu, β.eventuallyEq_one] with x hx he
  rw [show u x = J x by simp [u, show β x = 1 from he]]
  exact Ring.mul_inverse_cancel _ hx

namespace Coordinates

variable {G B : Type} [Group G] [TopologicalSpace G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] (c : Coordinates G B n)

theorem smooth_inverse : ContDiff ℝ ∞ (fun x ↦ c.T (c.word x)⁻¹) := by
  have := FiniteDimensional.completeSpace ℝ B
  rw [show (fun x ↦ c.T (c.word x)⁻¹) = Ring.inverse ∘ c.T ∘ c.word from
    funext fun x ↦ (Ring.inverse_unit (c.T.toHomUnits (c.word x))).symm]
  exact contDiff_iff_contDiffAt.mpr fun x ↦
    (contDiffAt_ringInverse ℝ (c.T.toHomUnits (c.word x))).comp x c.smooth.contDiffAt

def jac (x : Box n) : Box n →L[ℝ] Box n :=
  c.P.comp (((ContinuousLinearMap.mul ℝ B).flip (c.T (c.word x)⁻¹)).comp
    (fderiv ℝ (c.T ∘ c.word) x))

omit [FiniteDimensional ℝ B] in
theorem jac_apply (x v : Box n) :
    c.jac x v = c.P (fderiv ℝ (c.T ∘ c.word) x v * c.T (c.word x)⁻¹) := rfl

theorem jac_zero : c.jac 0 = 1 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [jac_apply, c.tangent.hasFDerivAt.fderiv, c.zero, inv_one, map_one, mul_one, c.left]
  rfl

theorem jac_smooth : ContDiff ℝ ∞ c.jac :=
  contDiff_const.clm_comp ((((ContinuousLinearMap.mul ℝ B).flip.contDiff.comp
    c.smooth_inverse).of_le (by simp)).clm_comp (c.smooth.fderiv_right (by simp)))

def lift := (inverse_extension c.jac c.jac_smooth c.jac_zero).choose

theorem lift_smooth : ContDiff ℝ ∞ c.lift :=
  (inverse_extension c.jac c.jac_smooth c.jac_zero).choose_spec.1

theorem lift_zero : c.lift 0 = 1 :=
  (inverse_extension c.jac c.jac_smooth c.jac_zero).choose_spec.2.1

theorem jac_lift : ∀ᶠ x in 𝓝 0, c.jac x * c.lift x = 1 :=
  (inverse_extension c.jac c.jac_smooth c.jac_zero).choose_spec.2.2

end Coordinates
end BMSZ.Howe.Scale
