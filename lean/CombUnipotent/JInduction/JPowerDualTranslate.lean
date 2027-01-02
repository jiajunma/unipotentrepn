import CombUnipotent.Annihilator.CorootComparison
import CombUnipotent.Annihilator.CartanPolynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.Character
import CombUnipotent.JInduction.JPowerDualWeight
import CombUnipotent.JInduction.JPowerDualModel

noncomputable section

namespace BMSZ.Counting.Continuation.AV.Flag.Roots

open Module
open scoped Classical

variable {D : LieData} {B : Flag D} {X : Type} [AddCommGroup X] [Module ℂ X]

/-- Action on the kernel at the matching inverse. -/
theorem symmetric_dual_translate (R : B.Roots) (K : D.InvariantForm) (d : ℕ) (g : R.weyl) (x : B.h) : (R.symmetric d) (g⁻¹) (symmetricKernel K d x) = symmetricKernel K d (R.transpose g x) := by
  have := Powers.finite (E := B.h) ⊤ d
  apply Subtype.ext
  change R.onCartan (g⁻¹) ((⇑(symmetricCovector K x) : B.h → ℂ) ^ d) =
    (⇑(symmetricCovector K (R.transpose g x)) : B.h → ℂ) ^ d
  rw [R.on_power, symmetric_dual_weight]

end BMSZ.Counting.Continuation.AV.Flag.Roots
