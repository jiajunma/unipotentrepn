import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.JPowerDualEvaluation
import CombUnipotent.JInduction.JPowerDualRecover
import CombUnipotent.JInduction.JPowerDualModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The image in functions contains every homogeneous polynomial. -/
theorem symmetric_dual_image (R : B.Roots) (K : D.InvariantForm) (d : ℕ) (L : Dual ℂ ↥(Powers.space (E := B.h) ⊤ d) →ₗ[ℂ] ↥(Powers.space (E := B.h) ⊤ d)) (hL : ∀ f, (L f).val = symmetricFunctional K d f) :
    (Powers.space (E := B.h) ⊤ d) ≤ Submodule.map (Powers.space (E := B.h) ⊤ d).subtype (LinearMap.range L) := by
  classical
  have := Powers.finite (E := B.h) ⊤ d
  apply Submodule.span_le.mpr
  rintro _ ⟨μ, _, rfl⟩
  let y := R.dualElement K μ
  refine ⟨L (symmetricEvaluation d y), ⟨_, rfl⟩, ?_⟩
  change (L (symmetricEvaluation d y)).val = (⇑μ : B.h → ℂ) ^ d
  rw [hL, symmetric_dual_evaluation]
  change (⇑(symmetricCovector K y) : B.h → ℂ) ^ d = (⇑μ : B.h → ℂ) ^ d
  rw [show symmetricCovector K y = μ from symmetric_dual_recover R K μ]

end BMSZ.Counting.Continuation.AV.Flag.Roots
