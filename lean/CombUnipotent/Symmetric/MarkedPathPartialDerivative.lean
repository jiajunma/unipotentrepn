import CombUnipotent.Annihilator.HarishChandra
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Smooth dependence on the parameter of a partial derivative at zero -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff

variable {A : SmoothGroup}

theorem smooth_partial_at_zero (f : A.G → ℂ → ℝ)
    (hf : ContMDiff (𝓘(ℝ,A.E).prod 𝓘(ℝ,ℂ)) 𝓘(ℝ,ℝ) ∞ (Function.uncurry f)) :
    ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℂ →L[ℝ] ℝ) ∞ (fun g ↦ fderiv ℝ (f g) 0) := by
  intro g
  have hz : ContMDiffAt 𝓘(ℝ,A.E) 𝓘(ℝ,ℂ) ∞ (fun _ : A.G ↦ (0 : ℂ)) g :=
    contMDiffAt_const
  have h := ContMDiffAt.mfderiv f (fun _ ↦ (0 : ℂ)) (hf (g, 0)) hz (by simp)
  let F : A.G → ℂ →L[ℝ] ℝ := fun a ↦ mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) (f a) 0
  have he := inTangentCoordinates_model_space (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,ℝ))
    (fun _ : A.G ↦ (0 : ℂ)) (fun a ↦ f a 0) F g
  have hF : ContMDiffAt 𝓘(ℝ,A.E) 𝓘(ℝ,ℂ →L[ℝ] ℝ) ∞ F g := by
    rw [← he]
    exact h
  have hD : F = (fun a ↦ fderiv ℝ (f a) 0) := by
    funext a
    unfold F
    rw [mfderiv_eq_fderiv]
    rfl
  rwa [hD] at hF

end BMSZ.Counting.Symmetric.Marked.Cartan
