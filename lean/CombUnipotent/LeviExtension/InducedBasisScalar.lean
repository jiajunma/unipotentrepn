import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import CombUnipotent.Theory.InducedUnitaryHaar

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology RealInnerProductSpace
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The real inner product on one complex coordinate is the real part of the Hermitian product. -/
theorem levi_basis_scalar (a b : ℂ) : inner ℝ a b = (star a * b).re := by
  change (b * star a).re = (star a * b).re
  rw [mul_comm b (star a)]

end BMSZ.Theory.LeviExtension
