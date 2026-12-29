import CombUnipotent.Analysis.OpenCellCompactOneParamDerivative

/-! # Differentiating a continuous character along additive rays -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {G : Type*} [Monoid G]
  [TopologicalSpace G] (e : E → G)

theorem character_ray_deriv (h₀ : e 0 = 1) (hm : ∀ v w, e (v + w) = e v * e w)
    (he : ∀ v, Continuous fun t : ℝ ↦ e (t • v)) (χ : G →* ℂ) (hχ : Continuous χ) (v : E) :
    HasDerivAt (fun t : ℝ ↦ χ (e (t • v))) (deriv (fun t : ℝ ↦ χ (e (t • v))) 0) 0 := by
  let f (t : ℝ) := χ (e (t • v))
  have hc : Continuous f := hχ.comp (he v)
  have h1 : f 0 = 1 := by simp [f, h₀]
  have h2 (r s : ℝ) : f (r + s) = f r * f s := by
    simp only [f, add_smul, hm, map_mul]
  exact (Analysis.OpenCell.Compact.OneParam.differentiable f hc h1 h2 0).hasDerivAt

end BMSZ.Counting.Symmetric.Marked.Cartan
