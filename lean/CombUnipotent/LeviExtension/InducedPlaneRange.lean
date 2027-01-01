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

/-- The projection and the original frame have equal ranges. -/
theorem plane_project_range (A : Matrix κ ι ℂ) (ha : Function.Injective A.mulVec) : planeRange (planeProject A) = planeRange A := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact plane_project_mem A v
  · intro hx
    exact ⟨x, plane_project_fixed A ha x hx⟩

end BMSZ.Theory.LeviExtension
