import CombUnipotent.Howe.PolynomialBound

/-! # Controlling translated derivatives in a single continuous seminorm -/

noncomputable section
namespace BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
open BMSZ.Howe.Scale OpenCell OpenCell.Compact Filter Topology
open scoped Classical Matrix.Norms.Operator SchwartzMap

namespace InducedEstimate
open ContinuousLinearMap
variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B]
  [AddCommGroup E] [Module ℂ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℂ E] [SeparatingDual ℂ E]
  {π : G →* (E →L[ℂ] E)} {n : ℕ} {D : Fin n → E →L[ℂ] E}
  (c : Coordinates G B n)
  (hs : ∀ x, Continuous fun g ↦ π g x) (hd : ∀ j, Generates π (c.d j) (D j))

omit [IsTopologicalGroup G] [SeparatingDual ℂ E] in
theorem axis_sum (q : Seminorm ℂ E) (v : Box n) (x : E) (R : ℝ)
    (h : ∀ i, q (D i x) ≤ R) :
    q (derived D v x) ≤ (∑ j, ‖v j‖) * R := by
  simp only [derived,sum_apply]
  grw [Finset.map_sum_le_sum]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  change q ((v j:ℂ) • D j x) ≤ ‖v j‖ * R
  rw [map_smul_eq_mul,Complex.norm_real]
  exact mul_le_mul_of_nonneg_left
    (h j) (norm_nonneg _)

omit [FiniteDimensional ℝ B] in
theorem continuous_axis (i j : Fin n) : Continuous (fun g : G ↦ c.adjoint g⁻¹ (axis i) j) := by
  have h : Continuous (fun g : G ↦ c.adjoint g (axis i)) :=
    c.P.continuous.comp ((c.cont.mul continuous_const).mul (c.cont.comp continuous_inv))
  exact (continuous_apply j).comp (h.comp continuous_inv)

include hs hd in
theorem conjugate_axis (i : Fin n) (g : G) (x : E) :
    D i (π g x) = π g (derived D (c.adjoint g⁻¹ (axis i)) x) := by
  have h := c.covariance hs hd g⁻¹ (axis i) (π g x)
  have e : π g⁻¹ (π g x) = x := by
    rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel,map_one,one_apply_eq_self]
  rw [derived_axis,e] at h
  have he (y : E) : π g (π g⁻¹ y) = y := by
    rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]
  rw [← h,he]

end InducedEstimate
end BMSZ.Analysis.SectionTen.InductionStep.ClassicalGroup.RallisRange
