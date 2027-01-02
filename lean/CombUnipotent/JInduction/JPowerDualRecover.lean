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

/-- The covector of the dual Cartan element is the original weight. -/
theorem symmetric_dual_recover (R : B.Roots) (K : D.InvariantForm) (μ : B.Weight) : symmetricCovector K (R.dualElement K μ) = μ := by
  apply LinearMap.ext
  intro x
  exact R.dualElement_apply K μ x

end BMSZ.Counting.Continuation.AV.Flag.Roots
