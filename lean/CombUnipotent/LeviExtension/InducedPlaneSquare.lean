import CombUnipotent.LeviExtension.InducedPlaneAbsorb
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

/-- The orthogonal plane projection is idempotent. -/
theorem plane_project_idempotent (A : Matrix κ ι ℂ) (ha : Function.Injective A.mulVec) : planeProject A * planeProject A = planeProject A := by
  exact plane_project_absorb A ha A (fun _ h => h)

end BMSZ.Theory.LeviExtension
