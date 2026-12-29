import CombUnipotent.Annihilator.HarishChandra
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # Point derivations and real linear operations on smooth tests -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV
open scoped LieGroup Manifold ContDiff
open scoped Derivation

theorem test_fderiv_add {f k : ℂ → ℝ} (hf : DifferentiableAt ℝ f 0) (hk : DifferentiableAt ℝ k 0)
    (t : ℂ) :
    fderiv ℝ (f + k) 0 t = fderiv ℝ f 0 t + fderiv ℝ k 0 t := by
  exact congrArg (fun g : ℂ →L[ℝ] ℝ ↦ g t) (hf.hasFDerivAt.add hk.hasFDerivAt).fderiv

theorem test_left_invariance {A : SmoothGroup} (d : Derivation ℝ A.Test A.Test)
    (h : ∀ (g : A.G) (u : A.Test), d (u.comp (𝑳 𝓘(ℝ,A.E) g)) 1 = d u g) (g : A.G) :
    𝒅ₕ (smoothLeftMul_one 𝓘(ℝ,A.E) g) (Derivation.evalAt 1 d) = Derivation.evalAt g d := by
  apply DFunLike.ext
  intro u
  exact h g u

end BMSZ.Counting.Symmetric.Marked.Cartan
