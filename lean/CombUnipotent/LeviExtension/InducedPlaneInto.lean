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

/-- Every projected vector lies in the original plane. -/
theorem plane_project_mem (A : Matrix κ ι ℂ) (x : κ → ℂ) :
    (planeProject A) *ᵥ x ∈ planeRange A := by
  refine ⟨((Aᴴ * A)⁻¹ *ᵥ (Aᴴ *ᵥ x)), ?_⟩
  simp only [planeProject, Matrix.mulVec_mulVec, Matrix.mul_assoc]

end BMSZ.Theory.LeviExtension
