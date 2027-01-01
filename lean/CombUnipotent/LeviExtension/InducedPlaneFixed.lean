import CombUnipotent.LeviExtension.InducedPlaneOnFrame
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

/-- A vector in the plane is fixed pointwise by its projection. -/
theorem plane_project_fixed (A : Matrix κ ι ℂ) (ha : Function.Injective A.mulVec) (x : κ → ℂ) (hx : x ∈ planeRange A) : (planeProject A) *ᵥ x = x := by
  obtain ⟨u, hu⟩ := hx
  rw [← hu]
  change planeProject A *ᵥ (A *ᵥ u) = A *ᵥ u
  rw [Matrix.mulVec_mulVec, plane_project_frame A ha]

end BMSZ.Theory.LeviExtension
