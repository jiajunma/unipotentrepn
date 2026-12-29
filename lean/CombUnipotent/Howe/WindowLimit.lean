import CombUnipotent.Howe.ScaleIntegral

/-!
# Comparison of two windows at zero scale

The majorant is independent of the input vector and of the particular
continuous linear functional dominated by the controlled seminorm.
The limit in the scale variable can therefore be pulled back through
any filter, including a nonprincipal ultrafilter.
-/

noncomputable section
namespace BMSZ.Howe.Scale
open Analysis Analysis.OpenCell.Compact MeasureTheory Filter Topology
open scoped SchwartzMap

variable {G B E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedRing B] [NormedAlgebra ℝ B] [FiniteDimensional ℝ B] {n : ℕ}
  {c : Coordinates G B n} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
  [IsUniformAddGroup E] {π : G →* (E →L[ℂ] E)}

namespace Window

variable (a : Window c) (q : Controlled π) (φ : 𝓢(Box n, ℂ))

def error (r : ℝ) (x : Box n) : ℝ :=
  ‖a.f (r • x) - a.f 0 * (unit c).f (r • x)‖ * q.cost (c.word (r • x)) * ‖φ x‖

theorem error_bound : ∃ C : ℝ, ∀ r x, ‖a.error q φ r x‖ ≤ C * ‖φ x‖ := by
  obtain ⟨C, _, hC⟩ := a.cost_bound q
  obtain ⟨D, _, hD⟩ := (unit c).cost_bound q
  refine ⟨C + ‖a.f 0‖ * D, fun r x ↦ ?_⟩
  have hp := (q.pos (c.word (r • x))).le
  unfold error
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) hp) (norm_nonneg _))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) hp).trans
  rw [add_mul, norm_mul, mul_assoc ‖a.f 0‖]
  exact add_le_add (hC _) (mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _))

theorem error_cont : Continuous fun p : ℝ × Box n ↦ a.error q φ p.1 p.2 := by
  have hf := a.smooth.continuous
  have hu := (unit c).smooth.continuous
  have hq := q.continuous
  have hw : Continuous c.word := MatrixBox.cont c.d (fun j ↦ c.dir (axis j))
  have hφ := φ.continuous
  unfold error
  fun_prop

theorem error_integrable (r : ℝ) : Integrable (a.error q φ r) := by
  obtain ⟨C, hC⟩ := a.error_bound q φ
  exact ((φ.integrable (μ := volume)).norm.const_mul C).mono'
    ((a.error_cont q φ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (.of_forall (hC r))

theorem error_limit : Tendsto (fun r ↦ ∫ x, a.error q φ r x) (𝓝 0) (𝓝 0) := by
  obtain ⟨C, hC⟩ := a.error_bound q φ
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := a.error q φ) (f := a.error q φ 0) (l := 𝓝 0) (fun x ↦ C * ‖φ x‖)
    (.of_forall fun r ↦ (a.error_integrable q φ r).aestronglyMeasurable)
    (.of_forall fun r ↦ .of_forall (hC r)) ((φ.integrable (μ := volume)).norm.const_mul C)
    (.of_forall fun x ↦ ((a.error_cont q φ).comp
      (continuous_id.prodMk (continuous_const (y := x)))).tendsto 0)
  have he : (∫ x, a.error q φ 0 x) = 0 := by simp [error, unit_zero]
  rwa [he] at h

variable [PolynormableSpace ℂ E] [FirstCountableTopology E] [CompleteSpace E]
  (hs : ∀ x, Continuous fun g ↦ π g x)

theorem error_estimate (r : ℝ) (v : E) (hv : q.p v = 1) :
    q.p (a.smear hs r φ v - (a.f 0) • (unit c).smear hs r φ v) ≤
      ∫ x, a.error q φ r x := by
  obtain ⟨L, hL, he⟩ := Analysis.OpenCell.Frechet.norming q.cont
    (a.smear hs r φ v - (a.f 0) • (unit c).smear hs r φ v)
  have h₁ := a.applied hs r φ v L
  have h₂ := (unit c).applied hs r φ v L
  rw [← he, map_sub, map_smul, smul_eq_mul, h₁.2, h₂.2, ← integral_const_mul,
    ← integral_sub h₁.1 (h₂.1.const_mul _)]
  refine norm_integral_le_of_norm_le (a.error_integrable q φ r) (.of_forall fun x ↦ ?_)
  have hb := (hL _).trans (q.bound (c.word (r • x)) v)
  rw [hv, mul_one] at hb
  unfold density error
  rw [← mul_assoc (a.f 0), ← mul_assoc (a.f 0), ← sub_mul, ← sub_mul, norm_mul, norm_mul,
    mul_right_comm _ (q.cost _)]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg _) (norm_nonneg _))

end Window
end BMSZ.Howe.Scale
