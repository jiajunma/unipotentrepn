import CombUnipotent.Symmetric.MarkedScalarLieForms
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Pullback and uniqueness for the real coefficient derivatives -/

noncomputable section

namespace BMSZ.Counting.Symmetric.Marked.Cartan
open Module BMSZ.Counting.Continuation.AV BMSZ.Counting.Symmetric.Marked.Cartan
open scoped LieGroup Manifold ContDiff
attribute [local instance 100] LieRing.ofAssociativeRing

theorem smooth_coefficient_pair {A : SmoothGroup} (u v : A.Test) :
    ContMDiff 𝓘(ℝ,A.E) 𝓘(ℝ,ℂ) ∞ (fun g ↦ (u g : ℂ) + Complex.I * v g) := by
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  exact (Complex.ofRealCLM.contMDiff.comp u.contMDiff).add (L.contMDiff.comp v.contMDiff)

end BMSZ.Counting.Symmetric.Marked.Cartan
