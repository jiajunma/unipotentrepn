import CombUnipotent.Symmetric.MarkedPathTranslation
import CombUnipotent.Symmetric.MarkedPathInvariance
import CombUnipotent.Symmetric.MarkedPathPartialDerivative

/-! # A real directional derivative as a global smooth test -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff Derivation

variable {A : SmoothGroup} (p : ℂ → A.G)
  (hp : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A.E) ∞ p)

include hp in
theorem smooth_test_velocity (t : ℂ) (u : A.Test) :
    ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℝ) ∞
      (fun g ↦ fderiv ℝ (fun z ↦ u (g * p z)) 0 t) :=
  smooth_constant_evaluation
    (smooth_partial_at_zero (A := A) _ (smooth_joint_translation p hp u)) t

/-- The translating point varies over the entire group. -/
def pathTest (hp : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A.E) ∞ p) (t : ℂ) : A.Test →ₗ[ℝ] A.Test where
  toFun u := ⟨_, smooth_test_velocity p hp t u⟩
  map_add' u v := by
    apply DFunLike.ext
    intro g
    exact test_fderiv_add (smooth_path_test p hp u g) (smooth_path_test p hp v g) t
  map_smul' r u := by
    apply DFunLike.ext
    intro g
    exact test_fderiv_scale (smooth_path_test p hp u g) r t

theorem pathTest_apply (t : ℂ) (u : A.Test) (g : A.G) :
    pathTest p hp t u g = fderiv ℝ (fun z ↦ u (g * p z)) 0 t := rfl

variable (h₀ : p 0 = 1)

include h₀ in
theorem pathTest_mul (t : ℂ) (u v : A.Test) :
    pathTest p hp t (u * v) = u • pathTest p hp t v + v • pathTest p hp t u := by
  apply DFunLike.ext
  intro g
  have h := test_fderiv_product (smooth_path_test p hp u g) (smooth_path_test p hp v g) t
  change fderiv ℝ ((fun z ↦ u (g * p z)) * (fun z ↦ v (g * p z))) 0 t =
    u (g * p 0) * _ + v (g * p 0) * _ at h
  rw [h₀, mul_one] at h
  exact h

def pathGlobal (hp : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A.E) ∞ p) (h₀ : p 0 = 1) (t : ℂ) :
    Derivation ℝ A.Test A.Test :=
  Derivation.mk' (pathTest p hp t) (pathTest_mul p hp h₀ t)

theorem pathGlobal_left (t : ℂ) (g : A.G) (u : A.Test) :
    pathGlobal p hp h₀ t (u.comp (𝑳 𝓘(ℝ,A.E) g)) 1 = pathGlobal p hp h₀ t u g := by
  change fderiv ℝ (fun z ↦ (u.comp (𝑳 𝓘(ℝ,A.E) g)) (1 * p z)) 0 t =
    fderiv ℝ (fun z ↦ u (g * p z)) 0 t
  rw [test_left_at_one]

end BMSZ.Counting.Symmetric.Marked.Cartan
