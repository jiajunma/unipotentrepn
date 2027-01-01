import CombUnipotent.LeviExtension.InducedPlaneUnit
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

/-- The projection fixes every column of the original frame. -/
theorem plane_project_frame (A : Matrix κ ι ℂ) (ha : Function.Injective A.mulVec)  : planeProject A * A = A := by
  unfold planeProject
  calc
    A * (Aᴴ * A)⁻¹ * Aᴴ * A =
        A * ((Aᴴ * A)⁻¹ * (Aᴴ * A)) := by
      simp only [Matrix.mul_assoc]
    _ = A := by
      rw [Matrix.nonsing_inv_mul (Aᴴ * A) (plane_gram_unit A ha), Matrix.mul_one]

end BMSZ.Theory.LeviExtension
