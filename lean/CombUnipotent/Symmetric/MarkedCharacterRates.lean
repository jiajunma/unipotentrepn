import CombUnipotent.Symmetric.MarkedRayRates
import CombUnipotent.Symmetric.MarkedRayLinear
import CombUnipotent.Symmetric.MarkedRayPrimitive

/-! # The differential on a real space of one-parameter subgroups -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {G : Type*} [Monoid G] [TopologicalSpace G] (e : E → G)

theorem linear_rate (h₀ : e 0 = 1) (hm : ∀ v w, e (v + w) = e v * e w)
    (he : ∀ v, Continuous fun t : ℝ ↦ e (t • v)) (χ : G →* ℂ) (hχ : Continuous χ) :
    ∃ D : E →ₗ[ℝ] ℂ, ∀ v, HasDerivAt (fun t : ℝ ↦ χ (e (t • v))) (D v) 0 := by
  let F (v : E) := χ (e v)
  let D (v : E) := deriv (fun t : ℝ ↦ F (t • v)) 0
  have h1 : F 0 = 1 := by simp [F, h₀]
  have ha (v w : E) : F (v + w) = F v * F w := by simp only [F, hm, map_mul]
  have hd (v : E) : HasDerivAt (fun t : ℝ ↦ F (t • v)) (D v) 0 :=
    character_ray_deriv e h₀ hm he χ hχ v
  exact ⟨⟨⟨D, rayRate_add F D h1 ha hd⟩, rayRate_smul F D hd⟩, hd⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
