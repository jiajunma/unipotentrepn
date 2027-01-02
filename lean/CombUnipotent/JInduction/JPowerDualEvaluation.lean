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

/-- Evaluation at a point is sent to the corresponding pure power. -/
theorem symmetric_dual_evaluation (K : D.InvariantForm) (d : ℕ) (x : B.h) :
    symmetricFunctional K d (symmetricEvaluation d x) = (symmetricKernel K d x).val := by
  funext y
  change (K.form y.val x.val) ^ d = (K.form x.val y.val) ^ d
  rw [K.symm]

end BMSZ.Counting.Continuation.AV.Flag.Roots
