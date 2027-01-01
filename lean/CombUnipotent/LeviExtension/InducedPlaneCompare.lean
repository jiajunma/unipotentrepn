import CombUnipotent.LeviExtension.InducedPlaneAbsorb
import CombUnipotent.LeviExtension.InducedPlaneAdjoint
import CombUnipotent.LeviExtension.InducedPlaneModel

noncomputable section

namespace BMSZ.Theory.LeviExtension

open Matrix Set BMSZ.Analysis.OpenCell.Compact
open scoped Classical ComplexOrder Topology NNReal

variable {κ ι ξ J K τ : Type} [Fintype κ] [DecidableEq κ]
  [Fintype ι] [DecidableEq ι] [Fintype ξ] [DecidableEq ξ]
  [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
  [Group K] [TopologicalSpace K]
  {β : τ → Type} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]

/-- Equal planes have the same orthogonal projection for arbitrary independent frames. -/
theorem plane_project_eq (A : Matrix κ ι ℂ) (ha : Function.Injective A.mulVec) (B : Matrix κ ξ ℂ) (hb : Function.Injective B.mulVec) (h : planeRange A = planeRange B) : planeProject A = planeProject B := by
  have hAB := plane_project_absorb A ha B h.ge
  have hBA := plane_project_absorb B hb A h.le
  have hAdj := congrArg Matrix.conjTranspose hAB
  simp only [Matrix.conjTranspose_mul, plane_project_adjoint] at hAdj
  exact hBA.symm.trans hAdj

end BMSZ.Theory.LeviExtension
