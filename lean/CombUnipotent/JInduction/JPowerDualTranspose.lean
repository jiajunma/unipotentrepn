import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Transpose of the Weyl action on a dual Cartan element. -/
theorem symmetric_dual_transpose (R : B.Roots) (K : D.InvariantForm) (g : R.weyl) (μ : B.Weight) : R.transpose g (R.dualElement K μ) = R.dualElement K ((g⁻¹).val μ) := by
  apply (Module.evalEquiv ℂ B.h).injective
  apply LinearMap.ext
  intro ν
  change ν (R.transpose g (R.dualElement K μ)) = ν (R.dualElement K ((g⁻¹).val μ))
  rw [R.transpose_eval]
  have h := R.invariant_pair K g ν ((g⁻¹).val μ)
  have hμ : g.val ((g⁻¹).val μ) = μ := g.val.apply_symm_apply μ
  rw [hμ] at h
  exact h

end BMSZ.Counting.Continuation.AV.Flag.Roots
