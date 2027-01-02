import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedBasisModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology RealInnerProductSpace
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- A tuple of transposed entries determines the matrix. -/
theorem levi_basis_entries (κ : Type) [Fintype κ] : Function.Injective (radicalEuclidean κ) := by
  intro A B h
  apply Matrix.ext
  intro i j
  exact congrArg (fun x : EuclideanSpace ℂ (κ × κ) => x (j, i)) h

end BMSZ.Theory.LeviExtension
