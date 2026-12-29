import CombUnipotent.Symmetric.MarkedPathTests

/-! # Every real direction of a smooth complex path gives a left invariant derivation -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff Derivation

variable {A : SmoothGroup} (p : ℂ → A.G)
  (hp : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A.E) ∞ p)
  (h₀ : p 0 = 1)

def pathDerivation (hp : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A.E) ∞ p) (h₀ : p 0 = 1) (t : ℂ) :
    A.lie where
  toDerivation := pathGlobal p hp h₀ t
  left_invariant'' := test_left_invariance _ (pathGlobal_left p hp h₀ t)

theorem pathDerivation_apply (t : ℂ) (u : A.Test) (g : A.G) :
    pathDerivation p hp h₀ t u g = fderiv ℝ (fun z ↦ u (g * p z)) 0 t := rfl

def pathDerivationLinear (hp : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,A.E) ∞ p) (h₀ : p 0 = 1) :
    ℂ →ₗ[ℝ] A.lie where
  toFun := pathDerivation p hp h₀
  map_add' t s := by
    apply LeftInvariantDerivation.ext
    intro u
    apply DFunLike.ext
    intro g
    exact map_add (fderiv ℝ (fun z ↦ u (g * p z)) 0) t s
  map_smul' r t := by
    apply LeftInvariantDerivation.ext
    intro u
    apply DFunLike.ext
    intro g
    exact map_smul (fderiv ℝ (fun z ↦ u (g * p z)) 0) r t

theorem pathDerivation_one (t : ℂ) (u : A.Test) :
    pathDerivationLinear p hp h₀ t u 1 = fderiv ℝ (fun z ↦ u (p z)) 0 t :=
  test_fderiv_at_one p u t

theorem pathDerivation_pair (u : A.Test) :
    ∃ D : ℂ →L[ℝ] ℝ, HasFDerivAt (fun z ↦ u (p z)) D 0 ∧
      D 1 = pathDerivation p hp h₀ 1 u 1 ∧
      D Complex.I = pathDerivation p hp h₀ Complex.I u 1 := by
  have hd : DifferentiableAt ℝ (fun z ↦ u (p z)) 0 := by
    simpa only [one_mul] using smooth_path_test p hp u 1
  exact ⟨_, hd.hasFDerivAt, (pathDerivation_one p hp h₀ 1 u).symm,
    (pathDerivation_one p hp h₀ Complex.I u).symm⟩

end BMSZ.Counting.Symmetric.Marked.Cartan
