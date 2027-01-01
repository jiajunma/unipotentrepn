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

/-- The fixed space of the projection is exactly the plane. -/
theorem plane_project_fixed_iff (A : Matrix κ ι ℂ) (ha : Function.Injective A.mulVec) (x : κ → ℂ) :
    (planeProject A) *ᵥ x = x ↔ x ∈ planeRange A := by
  constructor
  · intro h
    have hx := plane_project_mem A x
    rw [h] at hx
    exact hx
  · intro hx
    exact plane_project_fixed A ha x hx

end BMSZ.Theory.LeviExtension
