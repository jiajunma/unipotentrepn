import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import CombUnipotent.Theory.InducedUnitaryHaar
import CombUnipotent.LeviExtension.InducedBasisPull
import CombUnipotent.LeviExtension.InducedBasisEntries
import CombUnipotent.LeviExtension.InducedBasisTangent
import CombUnipotent.LeviExtension.InducedBasisTrace
import CombUnipotent.LeviExtension.InducedShearModel
import CombUnipotent.LeviExtension.InducedBasisModel
import CombUnipotent.LeviExtension.InducedFrameModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Filter MeasureTheory InducedUnitary
open scoped Matrix Classical Topology RealInnerProductSpace
variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The two actual grades have a real orthonormal matrix frame. -/
theorem levi_basis_choose (l : κ → ℤ) (X Z : Submodule ℝ (Matrix κ κ ℂ)) (hx : ∀ x : X, radicalGrade l 1 x.val) (hz : ∀ z : Z, radicalGrade l 2 z.val) : ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ (X × Z)) (N : Fin d → Matrix κ κ ℂ), (∀ i, N i = radicalTangent X Z (b i)) ∧ (∀ i j, realFrameEntry (N i) (N j) = if i = j then 1 else 0) := by
  obtain ⟨d, b, ho⟩ :=
    levi_basis_pull ((radicalEuclidean κ).comp (radicalTangent X Z))
      ((levi_basis_entries κ).comp (levi_basis_tangent l X Z hx hz))
  refine ⟨d, b, fun i => radicalTangent X Z (b i), ?_, ?_⟩
  · intro i
    rfl
  · intro i j
    rw [← levi_basis_trace]
    exact ho i j

end BMSZ.Theory.LeviExtension
