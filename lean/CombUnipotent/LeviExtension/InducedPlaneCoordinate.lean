import CombUnipotent.LeviExtension.InducedPlaneTransport
import CombUnipotent.LeviExtension.InducedPlaneRecover
import CombUnipotent.LeviExtension.InducedPlaneStabilize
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

/-- A single moving Gram projector tests one stabilizer condition. -/
theorem plane_moving_coordinate (r : J →* Matrix κ κ ℂ) (A : Matrix κ ι ℂ)
    (ha : Function.Injective A.mulVec) (a : J) (b : J) :
    planeProject (r a⁻¹ * A) = planeProject (r b⁻¹ * A) ↔
      planeRange (r (a * b⁻¹) * A) = planeRange A := by
  exact (plane_project_eq_iff (r a⁻¹ * A) (plane_moving_injective r A ha a)
    (r b⁻¹ * A) (plane_moving_injective r A ha b)).trans
    (plane_moving_stabilizer r A a b)

end BMSZ.Theory.LeviExtension
