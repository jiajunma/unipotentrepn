import CombUnipotent.Analysis.OpenCellClosureTensorConvergence

/-! # Differentiation on the second factor of a completed tensor product -/

noncomputable section
namespace BMSZ.Analysis.OpenCell
open MeasureTheory QuotientDual Filter Topology ContDiff
open scoped Classical

namespace Closure
open scoped InnerProductSpace
open UniformSpace

variable {E F : Type*} [AddCommGroup E] [Module ℂ E]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [PolynormableSpace ℂ E]
  [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [FirstCountableTopology F] [CompleteSpace F]

variable {T R : ℝ → F →L[ℂ] F}

def Smooth (T : ℝ → F →L[ℂ] F) : Prop :=
  ∀ y, ∀ L : F →L[ℂ] ℂ, ContDiff ℝ ∞ fun t ↦ L (T t y)

private theorem sm {Z : Type*} [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
      [IsTopologicalAddGroup Z] [ContinuousConstSMul ℂ Z]
      (c : ℂ) (A B : Z →L[ℂ] Z) (z) : (c • (A - B)) z = c • (A z - B z) := rfl
variable [T2Space F]

theorem Smooth.differential (h : Smooth T) :
    ∃ R : ℝ → F →L[ℂ] F, Smooth R ∧
      ∀ t y, ∀ L : F →L[ℂ] ℂ, HasDerivAt (fun u ↦ L (T u y)) (L (R t y)) t := by
  have hg (t : ℝ) : Weak (fun u ↦ T (t + u)) := by
    intro y L
    exact ((h y L).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).comp
      (contDiff_const.add contDiff_id)
  choose R hR using fun t ↦ (hg t).derivative
  have he (t y) (L : F →L[ℂ] ℂ) : deriv (fun u ↦ L (T u y)) t = L (R t y) := by
    have hl : Tendsto step atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨step_lim,Eventually.of_forall fun n ↦ (step_pos n).ne'⟩
    have hd := ((contDiff_infty_iff_deriv.mp (h y L)).1 t).hasDerivAt
    apply tendsto_nhds_unique (hd.tendsto_slope_zero.comp hl)
    simpa only [Function.comp_def,delta,map_smul,map_sub,smul_eq_mul,Complex.real_smul,
      Complex.ofReal_inv,add_zero] using (L.continuous.tendsto _).comp (hR t y)
  refine ⟨R,fun y L ↦ ?_,fun t y L ↦ ?_⟩
  · have he' : deriv (fun u ↦ L (T u y)) = fun t ↦ L (R t y) := funext fun t ↦ he t y L
    rw [← he']
    exact (contDiff_infty_iff_deriv.mp (h y L)).2
  · rw [← he]
    exact ((contDiff_infty_iff_deriv.mp (h y L)).1 t).hasDerivAt

omit [T2Space F] in
theorem right_derivative (t : ℝ)
    (h : ∀ y, ∀ L : F →L[ℂ] ℂ, HasDerivAt (fun u ↦ L (T u y)) (L (R t y)) t)
    (z : CompletedTensor E F) (L : CompletedTensor E F →L[ℂ] ℂ) :
    HasDerivAt (fun u ↦ L (right E (T u) z)) (L (right E (R t) z)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_iff_seq_tendsto]
  intro x hx
  let S (n : ℕ) := (x n : ℂ)⁻¹ • (T (t + x n) - T t)
  have he (n) : right E (S n) = (x n : ℂ)⁻¹ • (right E (T (t + x n)) - right E (T t)) := by
    apply CompletedTensor.ext
    intro a b
    simp only [right_pure,sm,S]
    change CompletedTensor.pure a ((x n : ℂ)⁻¹ • (T (t + x n) b - T t b)) = _
    rw [map_smul,map_sub]
    rfl
  have ht (y) (f : F →L[ℂ] ℂ) : Tendsto (fun n ↦ f (S n y)) atTop (𝓝 (f (R t y))) := by
    simpa only [Function.comp_def,S,sm,map_smul,map_sub,smul_eq_mul,Complex.real_smul,
      Complex.ofReal_inv] using (h y f).tendsto_slope_zero.comp hx
  simpa only [Function.comp_def,he,sm,map_smul,map_sub,smul_eq_mul,Complex.real_smul,
    Complex.ofReal_inv] using right_weak ht z L

end Closure
end BMSZ.Analysis.OpenCell
