import CombUnipotent.LeviExtension.InducedPlaneInto
import CombUnipotent.LeviExtension.InducedPlaneFixed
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

/-- Nested planes give an absorption identity. -/
theorem plane_project_absorb (A : Matrix κ ι ℂ) (ha : Function.Injective A.mulVec) (B : Matrix κ ξ ℂ) (h : planeRange B ⊆ planeRange A) : planeProject A * planeProject B = planeProject B := by
  apply Matrix.mulVecLin_injective
  apply LinearMap.ext
  intro x
  simp only [Matrix.mulVecLin_apply]
  rw [← Matrix.mulVec_mulVec]
  exact plane_project_fixed A ha ((planeProject B) *ᵥ x) (h (plane_project_mem B x))

end BMSZ.Theory.LeviExtension
