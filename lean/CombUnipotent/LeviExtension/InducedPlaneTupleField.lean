import CombUnipotent.LeviExtension.InducedPlaneProjectField
import CombUnipotent.LeviExtension.InducedPlaneFrameField
import CombUnipotent.LeviExtension.InducedPlaneTransport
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

/-- The actual full tuple is a continuous map on the group. -/
theorem plane_tuple_continuous (r : J →* Matrix κ κ ℂ) (E : ∀ j, Matrix κ (β j) ℂ) (he : ∀ j, Function.Injective (E j).mulVec) (hr : Continuous r)  : Continuous (movingPlanes r E) := by
  apply continuous_pi
  intro j
  change Continuous (fun g => planeProject (r g⁻¹ * E j))
  exact plane_projection_continuous (fun g => r g⁻¹ * E j)
    (plane_moving_continuous r hr (E j))
    (fun g => plane_moving_injective r (E j) (he j) g)

end BMSZ.Theory.LeviExtension
