import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.JPowerDualPoint
import CombUnipotent.JInduction.JPowerDualTranspose
import CombUnipotent.JInduction.JPowerDualRecover
import CombUnipotent.JInduction.JPowerDualModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- The restricted covectors transform by the inverse. -/
theorem symmetric_dual_weight (R : B.Roots) (K : D.InvariantForm) (g : R.weyl) (x : B.h) : symmetricCovector K (R.transpose g x) = (g⁻¹).val (symmetricCovector K x) := by
  have h := symmetric_dual_transpose R K g (symmetricCovector K x)
  rw [symmetric_dual_point R K x] at h
  rw [h, symmetric_dual_recover R K]

end BMSZ.Counting.Continuation.AV.Flag.Roots
