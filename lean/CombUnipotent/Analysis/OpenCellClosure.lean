import CombUnipotent.Analysis.OpenCellGeometryKernelGramModel
import CombUnipotent.Analysis.OpenCellGeometryDerivatives

/-! # From weakly twice differentiable orbit functions to strong slopes -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure


def step (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)

theorem step_pos (n) : 0 < step n := by unfold step; positivity

theorem step_le (n) : step n ≤ 1 := by
  unfold step
  exact (div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg (α := ℝ) n)])

theorem step_lim : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- Uniform first-order error for forward differences of a scalar C² function. -/
theorem scalar_estimate {f : ℝ → ℂ} (h : ContDiff ℝ 2 f) :
    ∃ C : ℝ, ∀ n,
      ‖(step n : ℂ)⁻¹ * (f (step n) - f 0) - deriv f 0‖ ≤ C * step n := by
  obtain ⟨hf,_,hd⟩ := (contDiff_succ_iff_deriv (n := 1)).mp h
  obtain ⟨C,hC⟩ := hd.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_Icc (0:ℝ) 1) isCompact_Icc
  refine ⟨C,fun n ↦ ?_⟩
  have ht := step_pos n
  let F := fun t : ℝ ↦ f t - (t : ℂ) * deriv f 0
  have h₁ (x : ℝ) : HasDerivAt F (deriv f x - deriv f 0) x := by
    simpa [F, Pi.sub_def] using (hf x).hasDerivAt.sub ((Complex.ofRealCLM.hasDerivAt).mul_const (deriv f 0))
  have h₂ (x) (hx : x ∈ Set.Icc (0:ℝ) (step n)) : ‖deriv f x - deriv f 0‖ ≤ C * step n := by
    rw [← dist_eq_norm]
    refine (hC.dist_le_mul x ⟨hx.1,hx.2.trans (step_le _)⟩ 0 ⟨le_rfl,zero_le_one⟩).trans ?_
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact mul_le_mul_of_nonneg_left hx.2 C.coe_nonneg
  have he := (convex_Icc (0:ℝ) (step n)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (h₁ x).hasDerivWithinAt) h₂ ⟨le_rfl,ht.le⟩ ⟨ht.le,le_rfl⟩
  have heq : (step n : ℂ)⁻¹ * (f (step n) - f 0) - deriv f 0 =
      (step n : ℂ)⁻¹ * (F (step n) - F 0) := by
    unfold F
    simp only [Complex.ofReal_zero,zero_mul,sub_zero]
    field_simp
    ring
  rw [heq,norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg ht.le,inv_mul_le_iff₀ ht]
  simpa only [sub_zero,Real.norm_of_nonneg ht.le,mul_comm (step n)] using he

end Closure
end BMSZ.Analysis.OpenCell
