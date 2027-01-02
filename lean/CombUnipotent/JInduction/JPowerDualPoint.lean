import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.JPowerDualModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The dual of the restricted covector recovers each Cartan element including central directions. -/
theorem symmetric_dual_point (R : B.Roots) (K : D.InvariantForm) (x : B.h) :
    R.dualElement K (symmetricCovector K x) = x := by
  apply (Module.evalEquiv ℂ B.h).injective
  apply LinearMap.ext
  intro μ
  change μ (R.dualElement K (symmetricCovector K x)) = μ x
  calc
    μ (R.dualElement K (symmetricCovector K x)) =
        K.form x.val (R.dualElement K μ).val := by
      apply R.dualElement_symm
    _ = K.form (R.dualElement K μ).val x.val := by
      apply K.symm
    _ = μ x := by
      apply R.dualElement_apply

end BMSZ.Counting.Continuation.AV.Flag.Roots
